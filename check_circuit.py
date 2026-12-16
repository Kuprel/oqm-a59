"""Compare the p=1 closed form to a direct, Gaussian-averaged circuit expansion.

This small-system cross-check is independent of the Lean counterexample proof.
It needs only the Python standard library. No random samples are used.
"""

from itertools import product
from math import comb, cos, exp, fsum, sin


def closed_form(q, n, gamma, beta):
    """Forward recursion and moment in equations (56)-(57)."""
    weights = [1.0] + [0.0] * n
    for _ in range(q):
        nxt = [0.0] * (n + 1)
        for j, weight in enumerate(weights):
            if j < n:
                nxt[j + 1] += (1 - j / n) * weight
            if j:
                nxt[j - 1] += (j / n) * weight
        weights = nxt
    c, s = cos(2 * beta), sin(2 * beta)

    def moment(j):
        return sum(
            comb(j, d) * c ** (j - d) * (-1j * s) ** d
            * exp(-gamma**2 * n / q * (1 - (1 - 2 * d / n) ** q))
            for d in range(j + 1)
        )

    return -2 * gamma / q * fsum(w * moment(j).imag for j, w in enumerate(weights))


def circuit(q, n, gamma, beta):
    """Expand the bra, measured string and ket. Integrate the Gaussian phases."""
    states = list(product((-1, 1), repeat=n))
    c, s = cos(beta), -1j * sin(beta)
    mixer, cov = {}, {}
    for a, b in product(states, repeat=2):
        distance = sum(i != j for i, j in zip(a, b))
        mixer[a, b] = c ** (n - distance) * s**distance
        overlap = sum(i * j for i, j in zip(a, b)) / n
        cov[a, b] = n * overlap**q / q

    def contribution(y, bra, ket):
        # E[C(y) exp(i gamma (C(bra)-C(ket)))] by Gaussian differentiation.
        variance = cov[bra, bra] + cov[ket, ket] - 2 * cov[bra, ket]
        avg = 1j * gamma * (cov[y, bra] - cov[y, ket]) * exp(-gamma**2 * variance / 2)
        return (mixer[y, bra].conjugate() * mixer[y, ket] * avg).real

    return fsum(contribution(*triple) for triple in product(states, repeat=3)) / (n * 2**n)


def main():
    worst = 0.0
    count = 0
    for n, q, (gamma, beta) in product(
        range(1, 6), (2, 3, 4, 7, 12, 24),
        ((0.5, 0.39269908169872414), (0.7, -0.18), (-0.35, 0.72)),
    ):
        a = circuit(q, n, gamma, beta)
        b = closed_form(q, n, gamma, beta)
        error = abs(a - b)
        if not error < 1e-12:
            raise ArithmeticError((n, q, gamma, beta, a, b))
        worst = max(worst, error)
        count += 1
    print(f"{count} direct circuit checks passed. Maximum absolute difference {worst:.3g}")


if __name__ == "__main__":
    main()
