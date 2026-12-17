from itertools import combinations


identity = tuple(range(5))
generators = [(0, 2, 1, 4, 3), (0, 3, 4, 1, 2), (1, 0, 2, 4, 3)]


def multiply(left, right):
    return tuple(left[right[i]] for i in range(5))


def generated(elements):
    discovered = {identity}
    queue = [identity]
    for point in queue:
        for generator in elements:
            candidate = multiply(point, generator)
            if candidate not in discovered:
                discovered.add(candidate)
                queue.append(candidate)
    return discovered


assert all(multiply(g, g) == identity for g in generators)
whole = generated(generators)
pair_orders = [len(generated(pair)) for pair in combinations(generators, 2)]
assert len(whole) == 60 and pair_orders == [4, 6, 10]
assert all(any(multiply(h, generators[0]) == multiply(g, h) for h in whole)
           for g in generators)
print(f"Three conjugate involutions generate {len(whole)} elements.")
print(f"The pairwise generated subgroups have orders {pair_orders}.")
