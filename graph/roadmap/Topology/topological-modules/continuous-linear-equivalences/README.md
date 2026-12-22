# Continuous linear equivalences

Let $R,S$ be semirings with mutually inverse semiring homomorphisms $\sigma:R\to S$ and $\tau:S\to R$. Let $M,N$ be modules over $R,S$ respectively, each a commutative additive monoid equipped with a topology. A continuous semilinear equivalence is an additive bijection $e:M\to N$ with $e(rx)=\sigma(r)e(x)$, such that both $e$ and its inverse are continuous. Ordinary continuous linear equivalences use the identity on the scalar semiring. The definition does not require continuity of the module operations.

## Idea

Such a change of coordinates is reversible in two senses: the algebraic inverse recovers the vector and continuity in both directions preserves the topology, not just the underlying set.

## Statements

- [Bicontinuous semilinear equivalences (`ContinuousLinearEquiv`)](bicontinuous-semilinear-equivalences.md)

## In Mathlib

- [Invertibility as coming from a continuous linear equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Invertible.lean#L37 "ContinuousLinearMap.IsInvertible")
- [Applying a family of continuous linear equivalences coordinate by coordinate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Equiv/Pi.lean#L101 "ContinuousLinearEquiv.piCongrRight")
- [The product equivalence built from two continuous linear equivalences](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Equiv/Prod.lean#L37 "ContinuousLinearEquiv.prodCongr")
- [Restricting an equivalence to a submodule and its image](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Equiv/Submodule.lean#L49 "ContinuousLinearEquiv.submoduleMap")
- [Transporting the topology and module structure along an additive equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/TransferInstance.lean#L46 "AddEquiv.continuousLinearEquiv")
