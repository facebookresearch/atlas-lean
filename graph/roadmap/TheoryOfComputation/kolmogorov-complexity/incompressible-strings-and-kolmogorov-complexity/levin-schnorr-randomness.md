# Levin–Schnorr theorem: Martin-Löf randomness via prefix-free Kolmogorov complexity

An infinite binary sequence is Martin-Löf random if and only if all of its finite initial segments are incompressible under prefix-free Kolmogorov complexity.

**Theorem (Levin–Schnorr theorem; prefix-free formulation after Levin, 1973, and Schnorr, 1973; Downey and Hirschfeldt, 2010, Theorem 6.2.3).** Let $K : \{0, 1\}^* \to \mathbb{N}$ denote prefix-free Kolmogorov complexity with respect to a fixed optimal prefix-free universal Turing machine $U$ (Levin, 1973, used monotone complexity and Schnorr, 1973, used process complexity; the prefix-free $K$-formulation below is due to Schnorr/Chaitin and fails for plain complexity $C$ by Martin-Löf's oscillation theorem). An infinite binary sequence $\omega \in \{0, 1\}^{\mathbb{N}}$ is Martin-Löf random if and only if there exists a constant $c \in \mathbb{N}$ such that for every $n \in \mathbb{N}$,

$$
K(\omega \upharpoonright n) \ge n - c,
$$

where $\omega \upharpoonright n \in \{0, 1\}^n$ is the length-$n$ prefix of $\omega$.

## Depends on

- [Prefix-free Kolmogorov complexity $K$](../prefix-free-kolmogorov-complexity.md)
- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)

## Proof depends on

- [Martin-Löf tests](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-test.md)

## Informally uses

- [Kolmogorov complexity](../k.md)

## Expansion

Add a planned proof-prerequisite page for the Kraft–Chaitin theorem (Downey and Hirschfeldt, 2010, Chapter 3: from any c.e. sequence of request pairs $(d_i, \sigma_i)$ with $\sum 2^{-d_i} \le 1$, construct a prefix-free machine giving descriptions of length $d_i$). Prove both directions of Levin–Schnorr (Downey and Hirschfeldt, 2010, Chapter 6, Theorem 6.2.3): (1) if $\omega$ is not incompressible then $U_m = \{\sigma : K(\sigma) < |\sigma| - m\}$ defines a universal Martin-Löf test covering $\omega$ (using Kraft's inequality to bound $\mu(U_m) \le 2^{-m}$); (2) conversely, given a [Martin-Löf test](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-test.md) $(V_m)$ covering $\omega$, for each $m \ge 1$ (skipping $m = 0$, since [Martin-Löf tests](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-test.md) are indexed from $0$), first pass from the open level $V_{2m}$ to a uniformly c.e. *prefix-free* cover of $V_{2m}$ (since the test bounds union measure rather than the sum over overlapping strings) and then issue Kraft–Chaitin requests compressing every string $\sigma$ in that prefix-free cover of $V_{2m}$ to length $|\sigma| - m$ (giving total weight $\sum_{m=1}^{\infty} 2^m \mu(V_{2m}) \le \sum_{m=1}^{\infty} 2^{-m} = 1$, while still forcing $K(\omega \upharpoonright n) \le n - m + O(1)$ for every $m \ge 1$).

## Sources

- L. A. Levin, "On the notion of a random sequence", *Soviet Mathematics Doklady* 14 (1973), 1413–1416.
- C.-P. Schnorr, "Process complexity and effective random tests", *Journal of Computer and System Sciences* 7(4) (1973), 376–388.
- R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Springer, 2010, Chapter 6 (Theorem 6.2.3).
