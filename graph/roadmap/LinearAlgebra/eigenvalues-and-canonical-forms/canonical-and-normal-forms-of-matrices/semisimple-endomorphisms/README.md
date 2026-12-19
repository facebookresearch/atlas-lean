# Semisimple endomorphisms

For an endomorphism $f$ of a module over a commutative ring $R$, semisimplicity means that the same additive group, made into an $R[X]$-module by letting $X$ act as $f$, is a semisimple module.

## Idea

An $R[X]$-submodule is an $f$-invariant submodule. A direct-sum decomposition in that category therefore respects the operator rather than merely the underlying module.

## Statements

- [Semisimplicity of the polynomial-module action](semisimplicity-of-the-polynomial-module-action.md) (`Module.End.IsSemisimple`)

## In Mathlib

- [Collapse of generalized eigenspaces under finite semisimplicity (`Module.End.IsFinitelySemisimple.genEigenspace_eq_eigenspace`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Eigenspace/Semisimple.lean#L62 "Module.End.IsFinitelySemisimple.genEigenspace_eq_eigenspace").
