# Length of modules
For direct sums and products, the following formulas distinguish a finite family of modules from an arbitrary family of copies of one module:

- [Length of a finite product of modules](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L213 "Module.length_pi_of_fintype")
- [Length of a direct sum of copies of a module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L227 "Module.length_finsupp")
- [Length of an unrestricted product of copies of a module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L244 "Module.length_pi")

Start with [Length of a module](../graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md) and [Simple module over a ring](../../../Algebra/modules/simple-module.md). For the chain-condition characterizations, see [A module has finite length iff it is both Artinian and Noetherian](../../noetherian-and-artinian-rings/artinian-rings-and-modules/finite-length-iff-artinian-noetherian.md) and [A ring is Artinian iff it has finite length as a module over itself](../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-iff-finite-length.md).

## Composition series and length formulas

- [Length zero detects the zero module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L46 "Module.length_eq_zero_iff")
- [Simple modules are exactly the modules of length one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L275 "Module.length_eq_one_iff")
- [A simple subquotient detects a step with no intermediate submodule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/Basic.lean#L122 "covBy_iff_quot_is_simple")
- [Counting the steps of a composition series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L65 "Module.length_compositionSeries")
- [A proper submodule has smaller length under both chain conditions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L157 "Submodule.length_lt")
- [Length of a vector space over a division ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L286 "Module.length_eq_rank")
- [A surjective scalar map preserves module length](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L133 "Module.length_eq_of_surjective")
- [Length under a local change of scalars and the residue-field degree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Length.lean#L54 "IsLocalRing.length_restrictScalars")
- [Length after flat local extension of scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Length.lean#L105 "IsLocalRing.length_baseChange")

For additivity along exact maps, see [Length eq range add range of exact](../../modules/euler-identities-for-finite-exact-module-chains/length-eq-range-add-range-of-exact.md).

## Further length and colength results

- [Module length identities from exact linear maps](module-length-identities-from-exact-linear-maps/README.md)
- [Local criteria for indecomposable module length](local-criteria-for-indecomposable-module-length/README.md)
- [Quotient lengths and submodules of finite colength](quotient-lengths-and-submodules-of-finite-coleng/README.md)
- [Actual finite colength inside a common fraction field](actual-finite-colength-inside-a-common-fraction/README.md)
- [Order of vanishing from the length of a principal quotient](order-from-principal-quotient-length/README.md)
- [Principal quotient lengths in finite fraction submodules](principal-quotient-lengths-in-finite-fraction-su/README.md)
- [Algebraic Constant](length-quotient-span-num-eq-den-of-integ.md)
- [Double Quotient](length-quotient-span-quotient-span-comm.md)
- [Finite Algebra Quotient](length-algebra-quotient-ne-top-of-base-q.md)
- [Finite Colength Algebra](length-quotient-span-eq-of-finite-coleng.md)
- [Nat](length-to-nat-eq-add-of-exact-of-finite.md)
- [Principal Annihilator](length-ne-top-of-is-torsion-by-non-zero.md)
- [Quotient Intersection](quotient-map-ideal-length-ne-top.md)
