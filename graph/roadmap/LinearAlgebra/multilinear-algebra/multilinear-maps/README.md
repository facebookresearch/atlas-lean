# Multilinear maps

Let $\sigma:R\to S$ be a homomorphism of semirings, let $(M_i)_{i\in I}$ be a family of $R$-modules, and let $N$ be an $S$-module. A multilinear map over $\sigma$ is a function from the tuples $\prod_{i\in I}M_i$ to $N$ that is additive in each input separately. Multiplying one input by $r\in R$, with the others held fixed, multiplies the output by $\sigma(r)$.

## Idea

For a bilinear example, changing one input at a time gives linear increments. Changing both simultaneously can also produce a mixed term.

## Statements

- [Linearity independently in each input position](linearity-independently-in-each-input-position.md) (`MultilinearMap`)

## In Mathlib

- [Testing equality of multilinear maps on tuples of basis vectors (`Module.Basis.ext_multilinear`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Multilinear/Basis.lean#L29 "Module.Basis.ext_multilinear").
- [Finite generation of the module of multilinear maps (`Module.Finite.multilinearMap`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Multilinear/FiniteDimensional.lean#L66 "Module.Finite.multilinearMap").
