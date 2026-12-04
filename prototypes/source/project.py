"""Retain the complete target contract and its referenced library members."""

from assembly import walk


def project(ast, target):
    nodes = ast['nodes']
    (root,) = (
        n
        for n in nodes
        if n.get('nodeType') == 'ContractDefinition' and n['name'] == target
    )
    owners = {}
    units = {}
    containers = {}
    for top in nodes:
        units[top['id']] = top
        if top['nodeType'] == 'ContractDefinition':
            for member in top['nodes']:
                units[member['id']] = member
                containers[member['id']] = top
                for d in walk(member):
                    if 'id' in d:
                        owners[d['id']] = member['id']
            owners[top['id']] = top['id']
        else:
            for d in walk(top):
                if 'id' in d:
                    owners[d['id']] = top['id']

    # A qualified enum or struct names its declaring scope without executing
    # that scope. Keep the type and its container. A direct use of the
    # contract itself, its bases, or an ordinary executable member still
    # retains the complete foreign contract (including virtual dispatch).
    type_members = {
        'EnumDefinition',
        'StructDefinition',
        'UserDefinedValueTypeDefinition',
    }
    used = set()
    shells = set()
    pending = [root['id']] + [
        i['id']
        for i in nodes
        if i['nodeType'] in ('PragmaDirective', 'UsingForDirective')
    ]
    while pending:
        key = pending.pop()
        if key in used:
            continue
        used.add(key)
        node = units[key]
        if key in containers:
            owner = containers[key]
            if node['nodeType'] in type_members:
                shells.add(owner['id'])
                # Keep the original inheritance environment if present.
                for base in owner.get('baseContracts', []):
                    pending.append(base['baseName']['referencedDeclaration'])
            else:
                pending.append(owner['id'])
        if node['nodeType'] == 'ContractDefinition':
            for member in node['nodes']:
                if (
                    node is root
                    or node['contractKind'] != 'library'
                    or member['nodeType'] == 'UsingForDirective'
                ):
                    pending.append(member['id'])
            node = {k: v for k, v in node.items() if k != 'nodes'}
        for item in walk(node):
            for field in ('referencedDeclaration', 'function', 'declaration'):
                ref = item.get(field)
                if isinstance(ref, int) and ref in owners:
                    pending.append(owners[ref])
    return {
        **ast,
        'nodes': [
            {
                **node,
                'nodes': [member for member in node['nodes'] if member['id'] in used],
            }
            if node['nodeType'] == 'ContractDefinition'
            else node
            for node in nodes
            if node['id'] in used or node['id'] in shells
        ],
    }
