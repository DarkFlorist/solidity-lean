"""Account for first-word scratch effects in a connected Solidity call frame."""

import re

from assembly import call, ident, n, walk, yul_expr


def bounded_reader(block):
    ops = block['AST']['statements']
    # The assembly lowerer independently checks all operand bindings, the
    # input and output windows and the optional returndata-forwarding exit.
    return (
        len(ops) in (3, 4)
        and ops[0].get('value', {}).get('functionName', {}).get('name') == 'call'
        and (len(ops) == 3 or ops[1].get('nodeType') == 'YulIf')
        and all(op.get('nodeType') == 'YulAssignment' for op in ops[-2:])
        and [yul_expr(op['value']) for op in ops[-2:]]
        == [('returndatasize',), ('mload', 0)]
    )


def tracks_scratch(block):
    ops = block['AST']['statements']
    if (
        ops
        and ops[-1].get('expression', {}).get('functionName', {}).get('name')
        == 'revert'
    ):
        return True
    if len(ops) == 1 and ops[0].get('nodeType') == 'YulExpressionStatement':
        op = ops[0]['expression']
        if (
            op.get('functionName', {}).get('name') in ('mstore', 'mstore8')
            and len(op['arguments']) == 2
        ):
            where, value = op['arguments']
            if where.get('kind') == 'number' and value.get('nodeType') in (
                'YulIdentifier',
                'YulLiteral',
            ):
                return (
                    0
                    <= int(where['value'], 0)
                    <= (32 if op['functionName']['name'] == 'mstore' else 63)
                )
    arithmetic = {
        'add',
        'sub',
        'mul',
        'div',
        'mod',
        'mulmod',
        'addmod',
        'and',
        'or',
        'xor',
        'not',
        'iszero',
        'lt',
        'gt',
        'eq',
        'shl',
        'shr',
        'byte',
    }
    return all(
        op.get('functionName', {}).get('name') in arithmetic
        for op in walk(ops)
        if op.get('nodeType') == 'YulFunctionCall'
    )


def account_for_scratch(ast, scalar_calls):
    # File-level function bodies can connect otherwise separate contract
    # components. Until they are represented as vertices, decline that case.
    if any(node.get('nodeType') == 'FunctionDefinition' for node in ast['nodes']):
        return set()
    scopes = {
        c['id']: c for c in ast['nodes'] if c.get('nodeType') == 'ContractDefinition'
    }
    owner = {
        member['id']: key
        for key, c in scopes.items()
        for member in c['nodes']
        if 'id' in member
    }
    connected = {key: set() for key in scopes}
    uncertain = set()
    readers = {}
    for key, c in scopes.items():
        # Internal library calls, inheritance, and modifiers share memory.
        # External calls and contract creation start new EVM memory frames.
        targets = {
            b['baseName'].get('referencedDeclaration')
            for b in c.get('baseContracts', [])
        }
        for node in walk(c):
            kind = node.get('nodeType')
            ty = node.get('typeDescriptions', {}).get('typeIdentifier', '')
            if kind == 'InlineAssembly':
                if node['id'] in scalar_calls or bounded_reader(node):
                    readers.setdefault(key, set()).add(node['id'])
                elif not tracks_scratch(node):
                    uncertain.add(key)
            if kind == 'ModifierInvocation':
                targets.add(
                    owner.get(node['modifierName'].get('referencedDeclaration'))
                )
            if kind in ('MemberAccess', 'Identifier') and ty.startswith(
                't_function_internal_'
            ):
                ref = node.get('referencedDeclaration')
                if ref in owner:
                    targets.add(owner[ref])
                else:
                    uncertain.add(key)
            if kind == 'FunctionTypeName' or (
                kind == 'VariableDeclaration' and ty.startswith('t_function_internal')
            ):
                uncertain.add(key)
            # Hashing a dynamic storage location can write a different word
            # at offset zero. It needs its own effect before joining this set.
            if kind == 'VariableDeclaration' and (
                node.get('stateVariable') or node.get('storageLocation') == 'storage'
            ):
                if any(
                    t in ty for t in ('t_array', 't_bytes_storage', 't_string_storage')
                ):
                    uncertain.add(key)
            if (
                kind == 'VariableDeclaration'
                and node.get('scope') in owner
                and (
                    't_array' in ty
                    or ty.startswith(('t_bytes_storage', 't_string_storage'))
                )
                and '_storage' in ty
            ):
                uncertain.add(key)
            if kind == 'FunctionCall':
                target = (
                    node['expression']
                    .get('typeDescriptions', {})
                    .get('typeIdentifier', '')
                )
                if target.startswith(
                    (
                        't_function_ecrecover',
                        't_function_sha256',
                        't_function_ripemd160',
                    )
                ):
                    uncertain.add(key)
        for other in targets:
            if other not in scopes:
                uncertain.add(key)
                continue
            connected[key].add(other)
            connected[other].add(key)
    done = set()
    certified = set()
    for scope in readers:
        if scope in done:
            continue
        component = {scope}
        pending = [scope]
        while pending:
            extra = connected[pending.pop()] - component
            component.update(extra)
            pending.extend(extra)
        done.update(component)
        if component & uncertain:
            continue
        edits = []
        for key in component:
            for node in walk(scopes[key]):
                if node.get('nodeType') != 'IndexAccess':
                    continue
                ty = (
                    node['baseExpression']
                    .get('typeDescriptions', {})
                    .get('typeIdentifier', '')
                )
                if not ty.startswith('t_mapping'):
                    continue
                match = re.match(r't_mapping\$_t_(address|uint(?:[0-9]+))_\$_', ty)
                if not match:
                    break
                edits.append((node, match.group(1)))
            else:
                continue
            break
        else:
            # Convert to the mapping's declared key width before encoding.
            # The marker returns that same value, evaluating the key once.
            for node, key_ty in edits:
                key_expr = call(
                    n(
                        'ElementaryTypeNameExpression',
                        typeName=n('ElementaryTypeName', name=key_ty),
                    ),
                    node['indexExpression'],
                )
                node['indexExpression'] = call(ident('#yul.mappingKey'), key_expr)
            for key in component:
                certified.update(readers.get(key, ()))
    return certified
