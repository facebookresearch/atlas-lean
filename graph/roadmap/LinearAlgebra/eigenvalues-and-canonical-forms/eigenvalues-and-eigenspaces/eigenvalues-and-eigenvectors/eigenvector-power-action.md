# Powers of a linear endomorphism on an eigenvector

Let $R$ be a commutative ring, $M$ an $R$-module, and $f:M\to M$ an $R$-linear endomorphism. Suppose $v\in M$ is an eigenvector with eigenvalue $\mu\in R$: that is, $v\ne0$ and $f(v)=\mu v$. Then for every integer $n\ge0$,

$$
f^n(v)=\mu^n v.
$$

Here $f^n$ denotes $n$-fold composition, with $f^0$ the identity.

## Sources

- Mathlib, [powers of an endomorphism on an eigenvector](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Eigenspace/Basic.lean#L476 "Module.End.HasEigenvector.pow_apply").
