# Aligned bases for a submodule

Let $R$ be a commutative ring, $M$ an $R$-module, and $N\subseteq M$ a submodule. Fix an index set $I$ and a natural number $m$, and write $J=\{0,\ldots,m-1\}$. The data of aligned bases consist of an $R$-basis $(v_i)_{i\in I}$ of $M$, an $R$-basis $(w_j)_{j\in J}$ of $N$, an injection $s:J\to I$, and coefficients $a_j\in R$ satisfying

$$
w_j=a_j v_{s(j)}\quad\text{in }M\qquad(j\in J).
$$

The ambient index set need not be finite. The data impose neither a divisibility condition nor a separate nonzero-coefficient condition; the ring is not required to be nonzero.

## Sources

- K. Conrad, [*Modules over a PID*](https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf), PDF of 11 November 2026, Definition 2.12, p. 5, for finite free modules over a PID, using nonzero diagonal entries and a suitable ordering of the two bases. The general commutative-ring definition with an arbitrary ambient index set is not in that source.
- Pinned Mathlib: [Module.Basis.SmithNormalForm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/PID.lean#L382 "Module.Basis.SmithNormalForm").
