# Prepending a vector to a submodule basis

Let $N$ be a submodule of a module $M$ over a ring $R$, and let $N$ have an ordered basis of length $n$. Suppose $y\in M$ satisfies two conditions: if $cy+x=0$ for $c\in R$ and $x\in N$, then $c=0$; and for every $z\in M$ some $c\in R$ has $z+cy\in N$. Prepending $y$ to the given basis vectors, regarded as vectors of $M$, gives a basis of $M$ of length $n+1$.

Source: Mathlib, [`Module.Basis.mkFinCons`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Basis/Fin.lean#L47 "Module.Basis.mkFinCons").
