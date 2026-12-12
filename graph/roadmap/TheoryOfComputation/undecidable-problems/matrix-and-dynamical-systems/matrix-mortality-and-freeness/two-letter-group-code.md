# Encoding a free group into the free group on two letters

For every $n \ge 1$, the homomorphism $f$ from the free group $F(\{x_1, \dots, x_n\})$ to the [free group](../../../../GroupTheory/free-groups/free-group.md) $F(\{a, b\})$ with $f(x_i) = a^{i-1} b\, a^{-(i-1)}$ for $1 \le i \le n$ is injective: the words $b, aba^{-1}, \dots, a^{n-1} b\, a^{-(n-1)}$ freely generate a free subgroup of rank $n$ of $F(\{a, b\})$ (Birget and Margolis).

## Depends on

- [Free group](../../../../GroupTheory/free-groups/free-group.md)

## Proof depends on

None.

## Proof sketch

The set $\{a^i b\, a^{-i} : 0 \le i \le n - 1\}$ has the Nielsen property, so it is a free basis of the subgroup it generates.

## Sources

- J.-C. Birget and S. W. Margolis, "Two-letter group codes that preserve aperiodicity of inverse finite automata", *Semigroup Forum* 76 (2008), 159–168, doi:10.1007/s00233-007-9024-6; read in arXiv:math/0701264v1, <https://arxiv.org/abs/math/0701264v1>: Definition 1.1 (a group code is the image of a map whose extension to free groups is injective), the example "A family of finite aperiodic two-letter group codes of all sizes" ("Consider $C_n = \{a^i b a^{-i} : 0 \le i \le n-1\}$ … It is well known that this set has the Nielsen property, hence it is a group code") and Proposition 2.6.
