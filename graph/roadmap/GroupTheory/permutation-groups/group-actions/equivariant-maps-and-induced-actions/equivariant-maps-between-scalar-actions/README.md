# Equivariant maps between scalar actions

Let $M$ operate on a set $X$ and $N$ on a set $Y$, and let $u:M\to N$ be any function. A map equivariant along $u$ consists of a function $f:X\to Y$ such that $f(m\cdot x)=u(m)\cdot f(x)$ for every $m\in M$ and $x\in X$. No multiplication on either scalar set or multiplicativity of $u$ is required.

## Idea

For an example with different scalar sets, let the integers act on themselves by translation and act on residues through reduction modulo three. Translating an integer and then taking its residue gives the same answer as translating the residue by the reduced scalar.

Source: Mathlib, [`MulActionHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Hom.lean#L83 "MulActionHom").

## Statements

- [Maps equivariant along a map of scalars](map-respecting-scalars.md)
- [Equivariance commutes with images of translated subsets](images-of-subsets.md) — takes the same-scalar case and passes from a single point to every point of a subset.
