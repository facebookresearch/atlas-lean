/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.NumberTheory.Padics.LocalField
import MathlibExt.AlgebraicGeometry.BrauerUnramifiedLayer

/-!
# Unramified layers of a nonarchimedean local field

The layer of degree `n` that `source_unramified_layer` constructs has a Galois group of order `n`
and an arithmetic Frobenius of order `n`. In degree one it is the base field; in degree two over
`ℚ_[p]` its Frobenius is a nontrivial involution. The normalization of a local invariant applies to
the layer of every degree.
-/

noncomputable section

namespace MathlibExtTest.BrauerUnramifiedLayer

open AlgebraicGeometry.BrauerArithmeticCompletion AlgebraicGeometry.BrauerCoefficients
open AlgebraicGeometry.BrauerLocalInvariant ValuativeRel
open WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (n : Modulus)

/-- The Galois group of the layer of degree `n` has order `n`. -/
example : Nat.card Gal((source_unramified_layer K n).E/K) = n.val := by
  rw [IsGalois.card_aut_eq_finrank, (source_unramified_layer K n).degree_eq]

/-- The arithmetic Frobenius of the layer of degree `n` has order `n`. -/
theorem orderOf_frobenius : orderOf (source_unramified_layer K n).frobenius.frobenius = n.val := by
  let F := (source_unramified_layer K n).frobenius
  have h : F.exponents F.frobenius = Multiplicative.ofAdd 1 := F.frobenius_exponent
  rw [← F.exponents.orderOf_eq, h, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one,
    (source_unramified_layer K n).degree_eq]

/-- The layer of degree one is the base field. -/
example : (source_unramified_layer K ⟨1, one_pos⟩).E = ⊥ :=
  IntermediateField.finrank_eq_one_iff.mp (source_unramified_layer K ⟨1, one_pos⟩).degree_eq

/-- The Frobenius of the unramified quadratic extension of `ℚ_[p]` is a nontrivial involution. -/
example (p : ℕ) [Fact p.Prime] :
    let φ := (source_unramified_layer ℚ_[p] ⟨2, two_pos⟩).frobenius.frobenius
    φ ≠ 1 ∧ φ ^ 2 = 1 := by
  intro φ
  have h : orderOf φ = 2 := orderOf_frobenius ℚ_[p] ⟨2, two_pos⟩
  exact ⟨fun h1 => by simp [h1] at h, orderOf_dvd_iff_pow_eq_one.mp h.dvd⟩

/-- A normalized local invariant takes the value `1 / n` on the class of a two-cocycle with the
primitive values of the layer of degree `n`. -/
example (I : NormalizedLocalInvariant K) (π : Kˣ) (hπ : valuation K (π : K) = uniformizer K)
    (c : TwoCocycles K)
    (hc : ∀ g h, inhomogeneousValue K c g h =
      primitiveValue K _ (source_unramified_layer K n).frobenius π g h) :
    I.val (cocycleClass K c) = ((1 / (n.val : ℚ) : ℚ) : InvariantTarget) := by
  rw [I.2 _ (source_unramified_layer K n).frobenius π hπ c hc,
    (source_unramified_layer K n).degree_eq]

end MathlibExtTest.BrauerUnramifiedLayer
