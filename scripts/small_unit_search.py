"""Untrusted short-word search using cyclic coordinates and integer lattices."""

from math import gcd, isqrt, prod


def factor(n: int) -> list[tuple[int, int]]:
    result = []
    p = 2
    while p * p <= n:
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        if k:
            result.append((p, k))
        p += 1
    if n > 1:
        result.append((n, 1))
    return result


def totient(q: int) -> int:
    return prod((p - 1) * p ** (k - 1) for p, k in factor(q))


def primitive_root(q: int) -> int:
    order = totient(q)
    primes = [p for p, _ in factor(order)]
    for g in range(1, q):
        if gcd(g, q) == 1 and all(pow(g, order // p, q) != 1 for p in primes):
            return g
    raise ValueError(f"No primitive root modulo {q}")


class DiscreteLog:
    """Reusable baby-step/giant-step table for one cyclic component."""

    def __init__(self, modulus: int, generator: int, order: int):
        self.modulus = modulus
        self.order = order
        self.step = isqrt(order) + 1
        self.baby = {}
        value = 1
        for j in range(self.step):
            self.baby.setdefault(value, j)
            value = value * generator % modulus
        self.inverse_step = pow(value, -1, modulus)

    def __call__(self, value: int) -> int:
        value %= self.modulus
        for i in range(self.step):
            if value in self.baby:
                exponent = i * self.step + self.baby[value]
                if exponent < self.order:
                    return exponent
            value = value * self.inverse_step % self.modulus
        raise ValueError("Value is outside the cyclic component")


class UnitCoordinates:
    """Coordinates in odd-prime-power cyclic factors and the (-1,5) factors."""

    def __init__(self, q: int):
        self.components = []
        self.orders = []
        for p, k in factor(q):
            modulus = p**k
            if p == 2:
                if k >= 2:
                    self.components.append((modulus, "sign", None))
                    self.orders.append(2)
                if k >= 3:
                    order = 2 ** (k - 2)
                    self.components.append(
                        (modulus, "five", DiscreteLog(modulus, 5, order))
                    )
                    self.orders.append(order)
            else:
                order = totient(modulus)
                self.components.append(
                    (
                        modulus,
                        "odd",
                        DiscreteLog(modulus, primitive_root(modulus), order),
                    )
                )
                self.orders.append(order)

    def __call__(self, unit: int) -> list[int]:
        coordinates = []
        for modulus, kind, log in self.components:
            if kind == "sign":
                coordinates.append(int(unit % 4 == 3))
            else:
                value = -unit if kind == "five" and unit % 4 == 3 else unit
                assert log is not None
                coordinates.append(log(value % modulus))
        return coordinates


def bezout(a: int, b: int) -> tuple[int, int, int]:
    """Return positive gcd and its two signed coefficients."""
    x, y, xx, yy = 1, 0, 0, 1
    while b:
        quotient = a // b
        a, b = b, a - quotient * b
        x, xx = xx, x - quotient * xx
        y, yy = yy, y - quotient * yy
    return (a, x, y) if a >= 0 else (-a, -x, -y)


def lattice_basis(
    orders: list[int], generators: list[list[int]]
) -> tuple[int, list[list[int]], list[list[int]]]:
    """Triangularize generator coordinates together with the order relations.

    Column operations retain expressions in the original small generators.
    The diagonal product is the subgroup index. Lean checks the resulting
    words directly and trusts none of this lattice computation.
    """
    rank, size = len(orders), len(generators)
    columns = [[d if i == j else 0 for i in range(rank)] for j, d in enumerate(orders)]
    columns += [list(g) for g in generators]
    expressions = [[0] * size for _ in orders]
    expressions += [[int(i == j) for i in range(size)] for j in range(size)]
    for i in range(rank):
        pivot = next(j for j in range(i, len(columns)) if columns[j][i])
        columns[i], columns[pivot] = columns[pivot], columns[i]
        expressions[i], expressions[pivot] = expressions[pivot], expressions[i]
        for j in range(i + 1, len(columns)):
            a, b = columns[i][i], columns[j][i]
            if not b:
                continue
            d, x, y = bezout(a, b)
            for values in (columns, expressions):
                left, right = values[i], values[j]
                values[i] = [x * u + y * v for u, v in zip(left, right, strict=True)]
                values[j] = [
                    (-b // d) * u + (a // d) * v
                    for u, v in zip(left, right, strict=True)
                ]
    index = abs(prod(columns[i][i] for i in range(rank)))
    return index, columns[:rank], expressions[:rank]


def small_words(
    q: int, targets: tuple[int, ...], cutoff: int = 70
) -> list[list[tuple[int, int]]]:
    """Find small-unit words without enumerating all residues or units."""
    coordinates = UnitCoordinates(q)
    chosen: list[int] = []
    vectors: list[list[int]] = []
    index, columns, expressions = lattice_basis(coordinates.orders, vectors)
    for g in range(2, min(q, cutoff)):
        if index == 1:
            break
        if gcd(g, q) != 1:
            continue
        vector = coordinates(g)
        new_index, new_columns, new_expressions = lattice_basis(
            coordinates.orders, vectors + [vector]
        )
        if new_index < index:
            chosen.append(g)
            vectors.append(vector)
            index, columns, expressions = new_index, new_columns, new_expressions
    if index != 1:
        raise ValueError(
            f"Small units below {cutoff} do not generate the units for {q}"
        )
    result = []
    for target in targets:
        residual = coordinates(target)
        exponents = [0] * len(chosen)
        for i, (column, expression) in enumerate(
            zip(columns, expressions, strict=True)
        ):
            coefficient = residual[i] // column[i]
            residual = [
                r - coefficient * c for r, c in zip(residual, column, strict=True)
            ]
            exponents = [
                e + coefficient * c for e, c in zip(exponents, expression, strict=True)
            ]
        assert not any(residual)
        # The Euler exponent makes signed lattice coefficients into natural powers.
        order = prod(coordinates.orders)
        word = [
            (g, e % order) for g, e in zip(chosen, exponents, strict=True) if e % order
        ]
        assert prod(pow(g, e, q) for g, e in word) % q == target % q
        result.append(word)
    return result
