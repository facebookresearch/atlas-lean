/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PencilParameterPlane

@[expose] public noncomputable section

/-!
# Invariant principal opens of the parameter plane
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MvPolynomial

universe u
variable {k : Type u} [Field k] {n : ℕ} {ζ : k}

private theorem polyMap_pow (h : ζ ^ n = 1) : torusPolyMap ζ ^ n = 1 := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [torusPolyMap_pow_X0]
  · simp [torusPolyMap_pow_X1, h]

-- A nonzero invariant polynomial divisible by the specified equation and the first coordinate.
theorem exists_invariant_poly (hn : 0 < n) (hz : ζ ^ n = 1) (hζ : ζ ≠ 0)
    (p : PlaneRing k) (hp : p ≠ 0) :
    ∃ d : PlaneRing k, d ≠ 0 ∧ torusPolyMap ζ d = d ∧ X 0 ∣ d ∧ p ∣ d := by
  let b := X 0 * p
  let f := fun i : ℕ ↦ (torusPolyMap ζ ^ i) b
  have h0 : b ≠ 0 := mul_ne_zero (X_ne_zero _) hp
  have hd : b ∣ ∏ i ∈ Finset.range n, f i :=
    show f 0 ∣ _ from Finset.dvd_prod_of_mem f (Finset.mem_range.mpr hn)
  refine ⟨_, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ pow_torusPolyMap_ne_zero hζ i h0), ?_,
    dvd_trans (dvd_mul_right _ _) hd, dvd_trans (dvd_mul_left _ _) hd⟩
  have h1 : f n = f 0 := by unfold f; rw [polyMap_pow hz, pow_zero]
  have h2 (i) : torusPolyMap ζ (f i) = f (i + 1) := by unfold f; rw [pow_succ', AlgHom.mul_apply]
  have he : ∏ i ∈ Finset.range (n + 1), f i = ∏ i ∈ Finset.range (n + 1), f i := rfl
  conv_lhs at he => rw [Finset.prod_range_succ]
  conv_rhs at he => rw [Finset.prod_range_succ']
  rw [h1] at he
  change torusPolyMap ζ (∏ i ∈ Finset.range n, f i) = ∏ i ∈ Finset.range n, f i
  rw [map_prod]
  refine (Finset.prod_congr rfl (fun i _ ↦ h2 i)).trans ?_
  exact mul_right_cancel₀ (show f 0 ≠ 0 from h0) he.symm

-- The endomorphism of an invariant principal open induced by the cyclic substitution.
def openMap {d : PlaneRing k} (hd : torusPolyMap ζ d = d) :
    Localization.Away d →+* Localization.Away d :=
  IsLocalization.Away.lift d (g := (algebraMap _ (Localization.Away d)).comp
    (torusPolyMap ζ).toRingHom) (by
      change IsUnit (algebraMap _ (Localization.Away d) (torusPolyMap ζ d))
      rw [hd]; exact IsLocalization.Away.algebraMap_isUnit _)

variable {d : PlaneRing k} (hd : torusPolyMap ζ d = d)

-- The endomorphism on polynomial functions.
theorem openMap_algebraMap (p : PlaneRing k) : openMap hd (algebraMap _ (Localization.Away d) p) =
    algebraMap _ (Localization.Away d) (torusPolyMap ζ p) := IsLocalization.Away.lift_eq _ _ p

-- The cyclic substitution fixes scalars.
theorem openMap_scalar (x : k) : openMap hd (algebraMap k (Localization.Away d) x) =
    algebraMap k (Localization.Away d) x := by
  rw [IsScalarTower.algebraMap_apply k (PlaneRing k), openMap_algebraMap, AlgHom.commutes]

-- Iterated substitution on polynomials.
private theorem openMap_pow (i : ℕ) (p : PlaneRing k) :
    (openMap hd ^ i) (algebraMap _ (Localization.Away d) p) =
      algebraMap _ (Localization.Away d) ((torusPolyMap ζ ^ i) p) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, openMap_algebraMap,
      pow_succ', AlgHom.mul_apply]

-- The substitution is periodic on the localisation.
theorem openMap_period (h : ζ ^ n = 1) : openMap hd ^ n = 1 := by
  apply IsLocalization.ringHom_ext (Submonoid.powers d) (S := Localization.Away d)
  apply RingHom.ext
  intro p
  rw [RingHom.comp_apply, openMap_pow, polyMap_pow h]
  rfl

-- For `n > 1` and `ζ ≠ 0`, the first coordinate is not a norm after restriction to a nonempty
-- invariant principal open.
theorem noNorm_openMap (h0 : d ≠ 0) (hz : ζ ≠ 0) (hn : 1 < n) (g : Localization.Away d) :
    ∏ i ∈ Finset.range n, (openMap hd)^[i] g ≠ algebraMap (PlaneRing k)
      (Localization.Away d) (X 0) := by
  intro h
  obtain ⟨⟨p, ⟨_, ⟨m, rfl⟩⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers d) g
  simp only at hp
  let q := d ^ m
  have hit (i : ℕ) : (openMap hd)^[i] g * algebraMap _ (Localization.Away d)
    ((torusPolyMap ζ ^ i) q) =
      algebraMap _ (Localization.Away d) ((torusPolyMap ζ ^ i) p) := by
    rw [← RingHom.coe_pow, ← openMap_pow hd, ← openMap_pow hd, ← map_mul]
    exact congrArg (openMap hd ^ i) hp
  have hprod : (∏ i ∈ Finset.range n, (openMap hd)^[i] g) *
      algebraMap _ (Localization.Away d) (∏ i ∈ Finset.range n, (torusPolyMap ζ ^ i) q) =
      algebraMap _ (Localization.Away d) (∏ i ∈ Finset.range n, (torusPolyMap ζ ^ i) p) := by
    rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hit i
  rw [h, ← map_mul] at hprod
  have heq := IsLocalization.injective (Localization.Away d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors h0) hprod
  have hq : q ≠ 0 := pow_ne_zero _ h0
  have hQ : ∏ i ∈ Finset.range n, (torusPolyMap ζ ^ i) q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_torusPolyMap_ne_zero hz i hq
  have hp0 : p ≠ 0 := by
    intro hzero
    have hne : ∏ i ∈ Finset.range n, (torusPolyMap ζ ^ i) p ≠ 0 :=
      heq ▸ mul_ne_zero (X_ne_zero 0) hQ
    exact hne (Finset.prod_eq_zero (Finset.mem_range.mpr (zero_lt_one.trans hn)) (by simp [hzero]))
  have h1 := congrArg ordX0 heq
  rw [ordX0_mul (X_ne_zero 0) hQ, ordX0_X0,
    ordX0_prod _ _ fun i _ ↦ pow_torusPolyMap_ne_zero hz i hq,
    ordX0_prod _ _ fun i _ ↦ pow_torusPolyMap_ne_zero hz i hp0] at h1
  simp only [ordX0_pow_torusPolyMap hz, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  have hdvd : n ∣ 1 := ⟨ordX0 p - ordX0 q, by rw [Nat.mul_sub, ← h1]; omega⟩
  exact hn.not_ge (Nat.le_of_dvd zero_lt_one hdvd)

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
