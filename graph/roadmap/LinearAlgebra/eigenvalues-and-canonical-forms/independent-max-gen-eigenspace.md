# Independence of maximal generalized eigenspaces

Let $R$ be a commutative integral domain and $M$ a torsion-free $R$-module: if $a\in R$ is nonzero and $ax=0$ for $x\in M$, then $x=0$. Let $T:M\to M$ be $R$-linear. For each $\lambda\in R$, its maximal generalized eigenspace is the [submodule](../../Algebra/modules/submodule.md)

$$
G_\lambda=\{x\in M:(T-\lambda I)^n x=0\text{ for some integer }n\ge 0\},
$$

where $I$ is the identity of $M$ and the zeroth power is $I$. The family is independent: for every $\lambda\in R$,

$$
G_\lambda\cap\left(\sum_{\mu\in R,\;\mu\ne\lambda} G_\mu\right)=\{0\}.
$$

The sum consists of finite sums. There is no finite generation or spanning assumption. The statement includes $M=0$ and allows zero summands.

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Module.End.independent_maxGenEigenspace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Eigenspace/Basic.lean#L732-L734), with the [module assumptions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Eigenspace/Basic.lean#L58-L65), [membership in the maximal generalized eigenspace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Eigenspace/Basic.lean#L556-L571) and [independence of an indexed family](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SupIndep.lean#L356-L357).
