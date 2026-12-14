# Chaitin's halting probability is Martin-Löf random

The halting probability of a universal prefix-free machine, the probability that it halts on a program made of fair coin flips, is a left-computably-enumerable Martin-Löf random real.

**Theorem (Chaitin, 1975).** A partial computable $M : 2^{<\mathbb{N}} \rightharpoonup 2^{<\mathbb{N}}$ is *prefix-free* if its domain contains no two strings one of which is a proper prefix of the other; fix a universal prefix-free machine $U$ (for every prefix-free $M$ there is $\rho$ with $U(\rho p) = M(p)$ for all $p$) and let $K(\sigma) = \min\{|p| : U(p) = \sigma\}$ be prefix-free complexity. Let $\Omega = \sum_{p \in \operatorname{dom} U} 2^{-|p|}$. Then $0 < \Omega < 1$, the set $\{q \in \mathbb{Q} : q < \Omega\}$ is computably enumerable, and the binary expansion of $\Omega$ is Martin-Löf random; equivalently $K(\Omega \upharpoonright n) \ge n - c$ for some constant $c$ and all $n$.

## Expansion

Kraft's inequality for the prefix-free domain gives $\Omega \le 1$, and universality gives strict inequalities. Enumerating the domain approximates $\Omega$ from below. Knowing the first $n$ bits of $\Omega$ one can wait until the enumerated part of the domain has measure exceeding $0.\Omega_1 \cdots \Omega_n$; then every program of length at most $n$ that ever halts has halted, so one can output a string not of the form $U(p)$ with $|p| \le n$. Hence a prefix-free machine maps any description of $\Omega\upharpoonright n$ to a string of complexity greater than $n$, giving $K(\Omega\upharpoonright n) \ge n - O(1)$, which is equivalent to Martin-Löf randomness by the Levin–Schnorr theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Kraft's inequality for prefix-free sets of strings
- Universal prefix-free machines and the invariance theorem for prefix-free complexity
- The Levin–Schnorr characterization of Martin-Löf randomness by prefix-free complexity

## Depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Kolmogorov complexity](../k.md)
- [Kraft's inequality for prefix codes](../../../InformationTheory/source-coding/kraft-mcmillan-lengths.md)

## Proof depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Kolmogorov complexity](../k.md)
- [Kraft's inequality for prefix codes](../../../InformationTheory/source-coding/kraft-mcmillan-lengths.md)
- [Chaitin's incompleteness theorem](../upper-semicomputability-of-kolmogorov-complexity/exists-bound-of-re-pred-le-k.md)
- [Optimality (the invariance theorem)](../exists-k-le-of-partrec.md)

## Sources

- G. J. Chaitin, "A theory of program size formally identical to information theory", *Journal of the ACM* 22 (1975), 329–340, [https://doi.org/10.1145/321892.321894](https://doi.org/10.1145/321892.321894) (randomness of the halting probability $\Omega$).
