# Submodules of a finite free PID module have finite bases

Let $M$ be a module over a principal ideal domain $R$, equipped with a basis indexed by a finite set $I$. Given any submodule $N\subseteq M$, there is a natural number $m$ for which $N$ admits an $R$-basis indexed by $\{0,\ldots,m-1\}$. This includes the empty basis when $N=0$.

## Sources

- K. Conrad, [*Modules over a PID*](https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf), PDF of 11 November 2026, Theorem 2.2, pp. 2–3, for the existence of a finite basis. The numerical bound in that theorem is a separate statement here.
- Pinned Mathlib: [Submodule.nonempty_basis_of_pid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/PID.lean#L277 "Submodule.nonempty_basis_of_pid").
