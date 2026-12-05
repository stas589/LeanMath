"""Build and verify layer-preserving certificates for dyadic XOR profiles."""
from collections import defaultdict
from itertools import product
from random import Random


def layers(order):
    result = []
    for a, b in zip(order, order[1:]):
        step = a ^ b
        result.append([(x, x ^ step) for x in range(len(order)) if x < (x ^ step)])
    return result


def group(items, signature):
    groups = defaultdict(list)
    for item in items:
        groups[signature(item)].append(item)
    return groups


def pair_groups(source, target):
    assert source.keys() == target.keys()
    mapping = {}
    for key in source:
        a, b = sorted(source[key]), sorted(target[key])
        assert len(a) == len(b)
        mapping.update(zip(a, b))
    return mapping


def certificate(order):
    n = len(order)
    source, target = layers(order), layers(range(n))
    if n == 2:
        return [{(0, 1): (0, 1)}]
    assert all(order[i] ^ order[i+1] == 1 for i in range(0, n, 2))
    quotient = certificate([x >> 1 for x in order[::2]])
    maps = [{} for _ in source]
    for j, lower in enumerate(quotient):
        i = 2*j+1
        def project(edge):
            return tuple(sorted(x >> 1 for x in edge))
        maps[i] = pair_groups(group(source[i], lambda edge: lower[project(edge)]),
                              group(target[i], project))
    for i in range(0, n-1, 2):
        def signature(edge, graph, translate):
            result = []
            for j in (i-1, i+1):
                if 0 <= j < n-1:
                    neighbors = [f for f in graph[j] if set(f).intersection(edge)]
                    result.append(tuple(sorted(maps[j][f] if translate else f for f in neighbors)))
            return tuple(result)
        maps[i] = pair_groups(group(source[i], lambda e: signature(e, source, True)),
                              group(target[i], lambda e: signature(e, target, False)))
    # Verify the full incidence relation independently of all grouping signatures.
    for i, mapping in enumerate(maps):
        assert set(mapping) == set(source[i])
        assert set(mapping.values()) == set(target[i]) and len(mapping) == len(target[i])
        if i:
            for a, b in product(source[i-1], source[i]):
                assert bool(set(a).intersection(b)) == bool(set(maps[i-1][a]).intersection(mapping[b]))
    return maps


def dyadic(order, swaps):
    if len(order) == 1:
        return order
    h = len(order)//2
    a, b = dyadic(order[:h], swaps), dyadic(order[h:], swaps)
    return b+a if next(swaps) else a+b


if __name__ == "__main__":
    rng = Random(20261205)
    for n in (2, 4, 8, 16, 32, 64):
        tests = (product(range(2), repeat=n-1) if n <= 8 else
                 ([rng.randrange(2) for _ in range(n-1)] for _ in range(12)))
        count = 0
        for switches in tests:
            certificate(dyadic(list(range(n)), iter(switches)))
            count += 1
        print(f"n={n}: verified {count} certificates")
