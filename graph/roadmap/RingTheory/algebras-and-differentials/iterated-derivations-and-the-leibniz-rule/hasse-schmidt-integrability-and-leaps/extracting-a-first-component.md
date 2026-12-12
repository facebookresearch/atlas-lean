# Integrating an early component with control of the final operator

Let $A$ be a commutative algebra over a commutative ring of prime characteristic $p$, and let $I\subseteq A$. Assume that $I$ is an ideal and that for some $a\geq1$ the logarithmically integrable first-component modules agree at $M-1$ and $M$ for every $1<M<p^a$ which is not a power of $p$. Fix integers $e\geq1$ and $1\leq s\leq a$. Suppose $D$ has length $ep^s$, satisfies $D_i=0$ for $1\leq i<e$, and preserves $I$ through degree $ep^s-1$. There exists a length-$p^s$ integral $E$ of $D_e$, preserving $I$ through degree $p^s-1$, such that

$$E_{p^s}=D_{ep^s}+H$$

for an $I$-preserving differential operator $H$ over the base ring. Neither top component is assumed to preserve $I$.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Logarithmic subgroups and integrable first-component submodules](integrable-submodules.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

- [Series maps and the group law for higher derivations](composition.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)

## Expansion

Use Hypothesis 3.7, not an unrestricted integrability assumption at powers of $p$. The proof inducts on $s$ and adjusts components away from multiples of $e$ by composing logarithmic correcting sequences. The index bounds and successive removal lemmas of §3 are needed to keep the error at the last index ideal-preserving.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §3.2, Hypothesis 3.7, p. 16, and Theorem 3.14, pp. 18–20, in its prime-characteristic application; the theorem itself is conditional on that hypothesis. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
