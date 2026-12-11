# Testing a small linear Diophantine system in linear space

Let a word equation $U=V$ be represented in $m$ bits, and let $D$ be a small linear Diophantine system relative to $U=V$. Then $D$ can be encoded in $O(m)$ bits. Whether $D$ has a solution in natural numbers can be checked nondeterministically in $O(m)$ bits of space.

The verifier guesses the low bit $b_z$ of each unknown $z$ and substitutes $2z+b_z$. It rejects if the constants on the two sides of an equality have different parities. Otherwise it halves the equalities, rounding down the constants. A constraint $z\geq 1$ becomes $z\geq 0$ precisely when the guessed bit is one. The coefficients of the unknowns do not grow from one round to the next. When all constants are zero and no positivity constraint remains, the all-zero assignment solves the residual system.

## Depends on

- [Small linear Diophantine systems for a word equation](small-block-length-systems.md)
- [Nondeterministic space classes](../../../complexity-classes/time-and-space-complexity-classes/nspace.md)

## Proof depends on

None.

## Sources

- Artur Jeż, [Recompression: a simple and powerful technique for word equations](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), Article 4 (2016); [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §4, Lemma 12 and its proof (Algorithm 8, `VerifyDiophantine`).
