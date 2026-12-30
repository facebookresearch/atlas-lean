# Stage representatives for filtered colimits of modules

Let $A$ be a ring with identity and let $M$ be a diagram of left $A$-modules and $A$-linear maps on a small filtered category $J$. Form the module $L$ of classes $[j,x]$ with $j$ an object of $J$ and $x\in M_j$. Two representatives define the same class when their images agree at a common stage. Addition takes place at a common stage, and $a[j,x]=[j,ax]$ for $a\in A$.

The maps $M_j\to L$, $x\mapsto [j,x]$, exhibit $L$ as a colimit in $A$-modules. Explicitly, for every left $A$-module $N$ and every family of linear maps $f_j:M_j\to N$ compatible with the arrows of $J$, there is a unique $A$-linear map $f:L\to N$ with $f([j,x])=f_j(x)$ for all $j,x$.

## Sources

- Mathlib, [`ModuleCat.FilteredColimits.colimitCoconeIsColimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/FilteredColimits.lean#L182 "ModuleCat.FilteredColimits.colimitCoconeIsColimit"), for the [module of representatives and its structure maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/FilteredColimits.lean#L45-L158).
