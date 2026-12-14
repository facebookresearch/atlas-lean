# Combining bases of a submodule and its quotient

Let $R$ be a commutative ring and $N$ a submodule of an $R$-module $M$. Given $R$-bases $(u_i)_{i\in I}$ of $N$ and $(v_j)_{j\in J}$ of $M/N$, there is an $R$-basis of $M$ indexed by the disjoint union $I\sqcup J$. Its $I$-part consists of the images of the $u_i$ under inclusion, and its $J$-part consists of chosen lifts of the $v_j$ under $M\to M/N$. Neither index set is required to be finite.

## Sources

- K. Conrad, [*Modules over a PID*](https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf), PDF of 11 November 2026, Corollary 2.9, p. 4, especially Step 2 of its proof, for a finite free module over a PID with torsion-free quotient. The arbitrary commutative-ring construction from two given bases is not stated there.
- Pinned Mathlib: [Module.Basis.sumQuot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Constructions.lean#L586 "Module.Basis.sumQuot").
