# Jordan–Hölder lattices

Let $X$ be a lattice with join $\vee$ and meet $\wedge$. A Jordan–Hölder lattice structure specifies a binary relation $M$ on $X$ with three laws. For all $x,y,z\in X$, $M(x,y)$ implies $x<y$; if $M(x,z)$ and $M(y,z)$ with $x\ne y$, then $x\vee y=z$; and if $M(x,x\vee y)$ and $M(y,x\vee y)$, then $M(x\wedge y,x)$.

## Sources

- Mathlib, [`JordanHolderLattice`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/JordanHolder.lean#L72 "JordanHolderLattice").
