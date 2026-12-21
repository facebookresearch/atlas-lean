# Ratliff–Rush closure as a union of colons

Let $I$ be any ideal of a commutative Noetherian ring $R$ with identity. In the colon-union convention its **Ratliff–Rush closure** is the ideal

$$
\widetilde I=\bigcup_{k\geq 1} C_k(I),\qquad C_k(I)=(I^{k+1}:I^k).
$$

The union starts at $k=1$ and does not require a non-zero-divisor in $I$.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Colons of consecutive ideal powers](successive-power-colons.md)
- [Non-zero-divisor](../../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/is-non-zero-divisor.md)

## Proof depends on

- [The successive colons form an ascending chain](ascending-successive-colons.md), for directedness of the positive-index family.
- [Underlying set of a directed supremum of submodules](directed-union-of-submodules.md), applied to ideals as submodules of the ring over itself, for closure of the union under the ideal operations.

## Sources

- Tony J. Puthenpurakal and Fahed Zulfeqarr, [*Ratliff-Rush filtrations associated with ideals and modules over a Noetherian ring*](https://arxiv.org/pdf/math/0608498v2), *Journal of Algebra* **311** (2007), 551–583, arXiv:math/0608498v2, introduction, p. 1, and §1, Remarks 1.1(a)–(b), p. 3, for the union with $M=R$ and no regularity hypothesis.
- L. J. Ratliff, Jr. and David E. Rush, [*Two Notes on Reductions of Ideals*](https://www.iumj.indiana.edu/IUMJ/FTDLOAD/1978/27/27062/pdf), *Indiana University Mathematics Journal* **27** (1978), 929–934, Theorem 2.1, p. 929, for the same indexing in the regular case and both conclusions about eventual powers; proof, pp. 929–930.
- Maria Evelina Rossi and Irena Swanson, [*Notes on the behavior of the Ratliff-Rush filtration*](https://arxiv.org/pdf/math/0209308v1), *Contemporary Mathematics* **331** (2003), 313–328, introduction, p. 1 of arXiv:math/0209308v1, for regular ideals, with the union there starting at $(I:I^0)$.
- Mathlib, [`Ideal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Defs.lean#L39-L40), for ideals as submodules of the ring.
