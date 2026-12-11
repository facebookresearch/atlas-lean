# Diagonal bases for the inclusion of a nonzero ideal

Let $R$ be a principal ideal domain, let $S$ be a commutative integral domain that is an $R$-algebra, and fix an $R$-basis of $S$ indexed by a finite set $J$. If $I$ is a nonzero ideal of $S$, there exist an $R$-basis $(v_j)_{j\in J}$ of $S$, an $R$-basis $(w_j)_{j\in J}$ of $I$, and scalars $a_j\in R$ such that the inclusion $I\hookrightarrow S$ sends

$$w_j\longmapsto a_jv_j\qquad(j\in J).$$

The two bases use the same index set. The basis $(v_j)$ need not be the initially specified basis of $S$. The assertion does not order the indices or require a divisibility chain among the $a_j$.

## Related results

- [A nonzero ideal has full rank over the base PID](nonzero-ideal-full-rank.md)
- [Aligned bases for a submodule](https://github.com/facebookresearch/atlas-lean/blob/ba980b418b7fd95412c626d4c7bd4fe30304bd93/graph/roadmap/LinearAlgebra/eigenvalues-and-canonical-forms/smith-normal-form/aligned-bases-for-a-submodule.md)
- [Smith normal form with a divisibility chain](../../../LinearAlgebra/eigenvalues-and-canonical-forms/smith-normal-form/exists-smith-normal-form-dvd-chain.md)

## Sources

- Keith Conrad, [*Modules over a PID*](https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf), Theorem 2.14, p. 6 (PDF dated 11 November 2026), for aligned bases of a nonzero submodule in a finite free module over a PID. That result allows the submodule to have smaller rank; it is not the assertion that a nonzero ideal as above has full rank.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.exists_smith_normal_form](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/PID.lean#L659 "Ideal.exists_smith_normal_form").
