/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicTangent

/-!
# Controlling a derivation at a discrete valuation

For a surjective discrete valuation and a derivation preserving the valuation ring, differentiation
can lower the order by at most one. We also give criteria to check preservation before localising.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic

open WithZero IsDedekindDomain WeierstrassCurve

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Differentiation preserves the valuation ring. -/
def RegularDerivative (v : DV K) (D : Derivation k K K) : Prop :=
  ∀ z, v z ≤ 1 → v (D z) ≤ 1

/-- A bound of one for the increase of pole orders. -/
def ControlledDerivative (v : DV K) (D : Derivation k K K) : Prop :=
  ∀ z, v (D z) ≤ v z * exp (1 : ℤ)

variable {v : DV K} {D : Derivation k K K}

private theorem val_int (v : DV K) (n : ℤ) : v (n : K) ≤ 1 :=
  intCast_mem v.valuationSubring n

/-- If `v` is surjective and `D` preserves its valuation ring, then `v (D z) ≤ v z * exp 1` for
every `z`. -/
theorem RegularDerivative.controlled (h : RegularDerivative v D) (hs : Function.Surjective v) :
    ControlledDerivative v D := by
  intro z
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨π, hπ⟩ := hs (exp (-1))
  have hπ' : π ≠ 0 := (Valuation.ne_zero_iff v).mp (hπ.trans_ne exp_pos.ne')
  let n := -(v z).log
  have hv : v (π ^ n) = v z := by
    rw [map_zpow₀, hπ, ← exp_zsmul, zsmul_eq_mul, Int.cast_id, mul_neg_one,
      show -n = _ from neg_neg _,
      exp_log ((Valuation.ne_zero_iff v).mpr hz)]
  let r := z / π ^ n
  have hr : v r = 1 := by
    rw [show r = _ from rfl, v.map_div, hv, div_self ((Valuation.ne_zero_iff v).mpr hz)]
  have hdπ := h π (by rw [hπ, ← exp_zero, exp_le_exp]; decide)
  have hd : v (D (π ^ n)) ≤ v z * exp (1 : ℤ) := by
    rw [D.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, map_mul, map_mul]
    apply le_trans (mul_le_of_le_one_left' (val_int v n))
    apply le_trans (mul_le_of_le_one_right' hdπ)
    rw [zpow_sub₀ hπ', zpow_one, v.map_div, hv, hπ, div_eq_mul_inv, ← exp_neg, neg_neg]
  have he : π ^ n * r = z := mul_div_cancel₀ _ (zpow_ne_zero _ hπ')
  conv_lhs => rw [← he]
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  apply v.map_add_le
  · rw [map_mul, hv]
    exact mul_le_mul' le_rfl ((h r hr.le).trans (by rw [← exp_zero, exp_le_exp]; decide))
  · rw [map_mul, hr, one_mul]; exact hd

/-- For regular `x`, unit `y` and regular derivatives of both, `D (x/y)` is regular. -/
theorem div_regular {x y : K} (hx : v x ≤ 1) (hy : v y = 1)
    (hdx : v (D x) ≤ 1) (hdy : v (D y) ≤ 1) : v (D (x/y)) ≤ 1 := by
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_pow,
    map_inv₀, hy, inv_one, one_pow, one_mul]
  exact v.map_sub_le (by rw [map_mul, hy, one_mul]; exact hdx)
    (by rw [map_mul]; exact mul_le_one' hx hdy)

/-- A derivative bound on a Dedekind domain extends to the local ring at a finite place. -/
theorem regular_at_prime {A : Type} [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] (P : HeightOneSpectrum A)
    (hd : ∀ a, P.valuation K (D (algebraMap A K a)) ≤ 1) : RegularDerivative (P.valuation K) D := by
  intro z hz
  obtain ⟨a, b, hb⟩ := P.exists_primeCompl_mul_eq_of_integer z hz
  have hu : P.valuation K (algebraMap A K b) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact b.property
  have hne := (Valuation.ne_zero_iff _).mp (hu.trans_ne one_ne_zero)
  rw [(eq_div_iff hne).mpr hb]
  exact div_regular (P.valuation_le_one a) hu (hd a) (hd b)

/-- Elements regular together with their derivatives form a subring. -/
def regularRing (v : DV K) (D : Derivation k K K) : Subring K where
  carrier := {x | v x ≤ 1 ∧ v (D x) ≤ 1}
  add_mem' := by
    intro a b ha hb
    exact ⟨v.map_add_le ha.1 hb.1, by rw [map_add]; exact v.map_add_le ha.2 hb.2⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, ?_⟩
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact v.map_add_le (by rw [map_mul]; exact mul_le_one' ha.1 hb.2)
      (by rw [map_mul]; exact mul_le_one' hb.1 ha.2)
  neg_mem' := by
    intro a ha
    exact ⟨by rw [v.map_neg]; exact ha.1, by rw [map_neg, v.map_neg]; exact ha.2⟩
  zero_mem' := by simp
  one_mem' := by simp

/-- If `v` is trivial on `k`, base constants and their derivatives are regular. -/
theorem constant_regular (hc : TrivialOn k v) (D : Derivation k K K) (c : k) :
    algebraMap k K c ∈ regularRing v D := by
  exact ⟨Valuation.IsTrivialOn.valuation_algebraMap_le_one v c,
    by rw [D.map_algebraMap, map_zero]; exact zero_le⟩

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic
