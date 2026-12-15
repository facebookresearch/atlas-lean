# Existence of a universal Martin-Löf test

There is a single Martin-Löf test that captures every sequence failing any Martin-Löf test, so Martin-Löf randomness means passing one fixed test.

**Theorem (Martin-Löf, 1966).** A *Martin-Löf test* is a sequence $(U_m)_{m \in \mathbb{N}}$ of sets of finite binary strings, uniformly computably enumerable in $m$, with $\mu([U_m]) \le 2^{-m}$ for every $m$, where $\mu$ is the fair-coin measure and $[U]$ the set of infinite binary sequences with a prefix in $U$. There is a Martin-Löf test $(\widehat{U}_m)$ such that for every Martin-Löf test $(V_m)$, $\bigcap_m [V_m] \subseteq \bigcap_m [\widehat{U}_m]$.

## Expansion

Effectively list all candidate tests $(V^e_m)$ by running the $e$-th c.e. family and enumerating a string into $V^e_m$ only while the measure of what has been enumerated stays at most $2^{-m}$; this trimming leaves genuine tests unchanged. Put $\widehat{U}_m = \bigcup_e V^e_{m+e+1}$. Then $\mu([\widehat{U}_m]) \le \sum_e 2^{-(m+e+1)} = 2^{-m}$, and for each test $(V^e_m)$, $\bigcap_m [V^e_m] \subseteq [V^e_{m+e+1}] \subseteq [\widehat{U}_m]$ for every $m$.

Key unstated prerequisites needed before this node is ready for formalization:

- Uniform enumerations of all c.e. families of sets of strings
- Measure of $\Sigma^0_1$ classes in Cantor space and its approximation from below
- Trimming an enumeration to enforce a measure bound

## Depends on

- [Martin-Löf tests](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-test.md)
- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)

## Proof depends on

- [Martin-Löf tests](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-test.md)
- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)

## Sources

- P. Martin-Löf, "The definition of random sequences", *Information and Control* 9 (1966), 602–619, [https://doi.org/10.1016/S0019-9958(66)80018-9](https://doi.org/10.1016/S0019-9958(66)80018-9) (existence of a universal sequential test).
