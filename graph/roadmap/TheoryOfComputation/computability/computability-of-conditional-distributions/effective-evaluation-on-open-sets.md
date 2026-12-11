# Effective evaluation of measures and kernels on open sets

Two open-set tests enter the computability arguments. For a probability measure on a computable Polish space, Proposition 2.14 tests computability by whether its mass on each computably enumerable open set is a left-computably-enumerable real, uniformly in that open set. A real is left-computably-enumerable when its strict rational lower cut can be enumerated.

For a probability kernel $K$ from one computable Polish space $S$ to another $T$ and $D\subseteq S$, Lemma 4.7 tests computability of $x\mapsto K(x,\cdot)$ on $D$ by lower semicomputability on $D$ of $x\mapsto K(x,B)$, uniformly in the computably enumerable open set $B\subseteq T$.

## Expansion

Separate the test for a single measure from the test for a kernel on $D$.

## Depends on

- [Computability on a subset of a computable Polish space](computability-on-a-subset.md)
- [Computable Borel probability measures](computable-borel-probability-measures.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §2.1, §2.5 (Proposition 2.14) and §4 (Lemma 4.7).
