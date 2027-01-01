# Ideal annihilators reverse inclusion

Let $I$ and $J$ be ideals of a commutative ring $R$ with identity. Write
$\operatorname{Ann}_R(I)=\{r\in R:rx=0\text{ for every }x\in I\}$.
If $I\subseteq J$, then $\operatorname{Ann}_R(J)\subseteq\operatorname{Ann}_R(I)$.
Neither ideal has to be nonzero or proper.

## Depends on

- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [The annihilator of a semimodule](../../../local-rings/graduate-commutative-algebra/supports-and-annihilators/annihilator.md)

## Proof depends on

None.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.annihilator_mono](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L969-L970 "Submodule.annihilator_mono") for submodules, here with [ideals as submodules of the ring over itself](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Defs.lean#L39-L40 "Ideal").
- M. Behboodi and Z. Rakeei, [*The Annihilating-Ideal Graph of Commutative Rings I*](https://arxiv.org/pdf/0808.3187v2), arXiv:0808.3187v2 (23 February 2011), §1, p. 3, for the annihilator notation.
