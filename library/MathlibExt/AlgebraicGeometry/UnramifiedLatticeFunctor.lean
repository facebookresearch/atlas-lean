/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeWittLatticeTransport
public import MathlibExt.AlgebraicGeometry.RelativeWittLatticeMatrixAction
public import MathlibExt.AlgebraicGeometry.RelativeWittLatticeScalarExtension
public import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# The unramified Witt lattice functor

For a perfect field `k` of characteristic `p`, specialize relative lattice scalar extension to
`W(k)` with uniformizer `p`, and combine it with lattice transport and the matrix action.

## References

- [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
  (§0.5 and (0.1.2))][zhu2014affinegrassmannians] (not read; unverified).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeWittSourceComparisons

open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open MathlibExt.AlgebraicGeometry.RelativeWittUnramifiedNormalization

/-- For a prime `p` and a perfect field `k` of characteristic `p`, the Witt ring `W(k)` is a
coefficient DVR with uniformizer `p`, residue map `constantCoeff` and ramification index one. -/
public def wittCoefficients (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (perfect : Function.Bijective (fun x : k ↦ x ^ p)) :
    CoefficientData p k (WittVector p k) (p : WittVector p k) := by
  have perfectK : PerfectRing k p := ⟨perfect⟩
  have hmax : IsLocalRing.maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
    (WittVector.irreducible p).maximalIdeal_eq
  exact { perfect := perfect
          uniformizer_nonzero := WittVector.p_ne_zero p k
          maximal := hmax
          residue := (Ideal.quotEquivOfEq hmax).trans WittVector.quotientPEquiv
          residue_normalized := rfl
          ramification := 1
          ramification_positive := Nat.zero_lt_one
          ramification_ideal := (pow_one _).symm }

@[expose] public noncomputable section

/-- The unramified lattice model over a perfect field: for a prime $p$, a perfect field $k$ of
characteristic $p$ (its Frobenius $x ↦ x^p$ is bijective) and $n ∈ ℕ$, an `UnramifiedModel`: a
scalar extension, along maps of perfect $k$-algebras $R$, of the lattices in
$(W(R) ⊗_{W(k)} W(k))[1/p]^n$, a transport of these lattices to $W(R)$-lattices in $W(R)[1/p]^n$ for
it (`LatticeComparison`), and an action of the invertible $n × n$ matrices over
$(W(R) ⊗_{W(k)} W(k))[1/p]$ on these lattices, with a standard lattice (`MatrixAction`). -/
public def unramifiedLatticeFunctor
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (perfect : Function.Bijective (fun x : k ↦ x ^ p)) (n : ℕ) :
    UnramifiedModel p k n where
  extension := RelativeWittNativeGeometry.latticeScalarExtension p k (WittVector p k) p n
    (wittCoefficients p k perfect)
  comparison := unramifiedLatticeTransport p k perfect n _
  matrix := RelativeWittNativeGeometry.latticeMatrixAction p k _ _ n _
    (wittCoefficients p k perfect)

end

end WantedExt.AlgebraicGeometry.RelativeWittSourceComparisons
