/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.Algebra.Group.Matrix
public import MathlibExt.GroupTheory.KazhdanPropertyT

/-!
# Relative property (T) for the special affine group of the real plane

Mathlib writes the translation factor first in a semidirect product. In these coordinates the
product is $(v,A)(w,B)=(v+Aw,AB)$, and `SemidirectProduct.inl` embeds the translations.

We use four shears. On the joint spectrum of two small translations, two sheared copies of
a continuous cutoff cannot both be positive where the first coordinate satisfies $|x-1|\le 1/100$.
There the opposite cutoff bounds their sum; elsewhere we allow an error controlled by the
small translations. Almost invariance under the shears then gives a bound on every power of
either translation. The point of least norm in the closed convex hull of the translation orbit
is therefore nonzero.
-/

namespace MathlibExt.GroupTheory.KazhdanPropertyTWanted

noncomputable section

section Cutoffs

-- At scale n the function saturates at one, vanishes outside the sector b < 2a,
-- and equals min 1 (n * a) on the narrower sector b ≤ a.
private def sector (n : ℕ) (a b : ℝ) : ℝ :=
  min 1 (n * min a (max (2 * a - b) 0))

private lemma sector_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    0 ≤ sector n a b := by
  unfold sector
  exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_min ha (le_max_right _ _)))

private lemma sector_of_le (n : ℕ) {a b : ℝ} (h : b ≤ a) :
    sector n a b = min 1 (n * a) := by
  unfold sector
  rw [min_eq_left (show a ≤ max (2 * a - b) 0 from le_max_of_le_left (by linarith))]

private lemma sector_of_outside (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (h : 2 * a ≤ b) :
    sector n a b = 0 := by
  simp [sector, max_eq_right (sub_nonpos.mpr h), min_eq_right ha]

private lemma sector_le_swapped (n : ℕ) {a b : ℝ} (h : a ≤ b) (c : ℝ) :
    sector n a c ≤ sector n b a := by
  rw [sector_of_le n h]
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans h)
    (Nat.cast_nonneg n))

private lemma chord_double {z : ℂ} (h : ‖z - 1‖ ≤ 1 / 4) :
    7 / 4 * ‖z - 1‖ ≤ ‖z ^ 2 - 1‖ := by
  have h' : 7 / 4 ≤ ‖z + 1‖ := by
    have ht := norm_sub_le (z + 1) (z - 1)
    rw [show z + 1 - (z - 1) = 2 by ring, Complex.norm_ofNat] at ht
    linarith
  rw [show z ^ 2 - 1 = (z + 1) * (z - 1) by ring, norm_mul]
  exact mul_le_mul_of_nonneg_right h' (norm_nonneg _)

private lemma shear_separation {x : ℂ} (hx : ‖x‖ = 1) (h : ‖x - 1‖ ≤ 1 / 100) :
    4 * ‖x - 1‖ ≤ ‖x ^ 8 - 1‖ ∧ 4 * ‖x - 1‖ ≤ ‖x ^ 16 - 1‖ := by
  have step (n : ℕ) (hn : (n : ℝ) ≤ 8) :
      7 / 4 * ‖x ^ n - 1‖ ≤ ‖x ^ (n * 2) - 1‖ := by
    rw [pow_mul]
    apply chord_double
    have hp : ‖x ^ n - 1‖ ≤ n * ‖x - 1‖ := by
      simpa [hx] using NormedSpace.norm_pow_sub_pow_le x 1 n
    exact hp.trans ((mul_le_mul hn h (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have h₁ := step 1 (by norm_num)
  have h₂ := step 2 (by norm_num)
  have h₄ := step 4 (by norm_num)
  have h₈ := step 8 (by norm_num)
  norm_num at h₁ h₂ h₄ h₈
  constructor <;> linarith [norm_nonneg (x - 1)]

private lemma shear_triangle {y z : ℂ} (hy : ‖y‖ = 1) :
    ‖z - 1‖ ≤ ‖z * y - 1‖ + ‖y - 1‖ := by
  have h := norm_sub_le (z * y - 1) (y - 1)
  rwa [show z * y - 1 - (y - 1) = (z - 1) * y by ring, norm_mul, hy, mul_one] at h

private lemma sector_sum (n : ℕ) {a b c d : ℝ} (ha : 0 ≤ a)
    (h : a ≤ 1 / 100 → 4 * a ≤ c + b ∧ 4 * a ≤ d + b ∧ 4 * a ≤ c + d) :
    sector n a c ^ 2 + sector n a d ^ 2 ≤ sector n b a ^ 2 + (200 * a) ^ 2 := by
  by_cases hs : a ≤ 1 / 100
  · obtain ⟨hc, hd, hcd⟩ := h hs
    refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
    by_cases hc' : 2 * a ≤ c
    · rw [sector_of_outside n ha hc', zero_pow (by decide), zero_add]
      by_cases hd' : 2 * a ≤ d
      · rw [sector_of_outside n ha hd', zero_pow (by decide)]
        exact sq_nonneg _
      exact pow_le_pow_left₀ (sector_nonneg n ha d) (sector_le_swapped n (by linarith) d) _
    rw [sector_of_outside n ha (show 2 * a ≤ d by linarith), zero_pow (by decide), add_zero]
    exact pow_le_pow_left₀ (sector_nonneg n ha c) (sector_le_swapped n (by linarith) c) _
  · have bound (e : ℝ) : sector n a e ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (sector_nonneg n ha e)
        (show sector n a e ≤ 1 from min_le_left _ _) 2
    have hh : 2 ^ 2 ≤ (200 * a) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    linarith [bound c, bound d, sq_nonneg (sector n b a)]

private lemma sector_shears (n : ℕ) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    sector n ‖x - 1‖ ‖x ^ 8 * y - 1‖ ^ 2 + sector n ‖x - 1‖ ‖x ^ 16 * y - 1‖ ^ 2 ≤
      sector n ‖y - 1‖ ‖x - 1‖ ^ 2 + (200 * ‖x - 1‖) ^ 2 := by
  apply sector_sum n (norm_nonneg _)
  intro hs
  obtain ⟨h₈, h₁₆⟩ := shear_separation hx hs
  refine ⟨h₈.trans (shear_triangle hy), h₁₆.trans (shear_triangle hy), ?_⟩
  have ht := shear_triangle (z := x ^ 8) (y := x ^ 8 * y) (by simp [hx, hy])
  rw [← mul_assoc, ← pow_add, add_comm] at ht
  exact h₈.trans ht

private lemma sector_power (n : ℕ) {x : ℂ} (hx : ‖x‖ = 1) (b : ℝ) :
    ‖x ^ n - 1‖ ^ 2 ≤ (2 * sector n ‖x - 1‖ b) ^ 2 + (2 * sector n b ‖x - 1‖) ^ 2 := by
  have h : ‖x ^ n - 1‖ ≤ 2 * min 1 (n * ‖x - 1‖) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    refine le_min ?_ ?_
    · refine (norm_sub_le _ _).trans ?_
      norm_num [norm_pow, hx]
    · have hp : ‖x ^ n - 1‖ ≤ n * ‖x - 1‖ := by
        simpa [hx] using NormedSpace.norm_pow_sub_pow_le x 1 n
      linarith [norm_nonneg (x ^ n - 1)]
  rcases le_total b ‖x - 1‖ with hb | hb
  · rw [sector_of_le n hb]
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (norm_nonneg _) h _) (sq_nonneg _)
  · rw [sector_of_le n hb]
    refine le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (h.trans ?_) _)
    gcongr

end Cutoffs

open WeakDual
open scoped ComplexOrder InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

section Spectrum

variable {A : Type} [CommCStarAlgebra A]

-- Compare sums of squared norms in a representation by checking the corresponding
-- scalar inequality at each character of the commutative algebra.
private lemma spectral_order (ρ : A →⋆ₐ[ℂ] (E →L[ℂ] E)) {a b : A}
    (h : ∀ χ : characterSpace ℂ A, χ a ≤ χ b) : ρ a ≤ ρ b := by
  let f := ρ.comp (gelfandStarTransform A).symm.toStarAlgHom
  have h' : gelfandStarTransform A a ≤ gelfandStarTransform A b := h
  simpa [f] using OrderHomClass.mono f h'

private lemma spectral_squares (ρ : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (ξ : E) (a b c d : A)
    (h : ∀ χ : characterSpace ℂ A, ‖χ a‖ ^ 2 + ‖χ b‖ ^ 2 ≤ ‖χ c‖ ^ 2 + ‖χ d‖ ^ 2) :
    ‖ρ a ξ‖ ^ 2 + ‖ρ b ξ‖ ^ 2 ≤ ‖ρ c ξ‖ ^ 2 + ‖ρ d ξ‖ ^ 2 := by
  have hs : ρ (star a * a + star b * b) ≤ ρ (star c * c + star d * d) := by
    apply spectral_order
    intro χ
    simp only [map_add, map_mul, map_star, Complex.star_def, Complex.conj_mul']
    exact_mod_cast h χ
  have hp := (ContinuousLinearMap.le_def.mp hs).re_inner_nonneg_right ξ
  simpa only [map_add, map_mul, map_star, sub_apply, add_apply, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, inner_sub_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, map_sub, inner_self_eq_norm_sq, sub_nonneg] using hp

private lemma unitary_value {x : A} (hx : x ∈ unitary A) (χ : characterSpace ℂ A) :
    ‖χ x‖ = 1 := by
  apply CStarRing.norm_of_mem_unitary
  exact ⟨by rw [← map_star, ← map_mul, hx.1, map_one],
    by rw [← map_star, ← map_mul, hx.2, map_one]⟩

private def cutoff (n : ℕ) (x y : A) : A :=
  (gelfandStarTransform A).symm
    ⟨fun χ => (sector n ‖gelfandStarTransform A x χ - 1‖ ‖gelfandStarTransform A y χ - 1‖ : ℂ),
      by unfold sector; fun_prop⟩

private lemma cutoff_value (n : ℕ) (x y : A) (χ : characterSpace ℂ A) :
    ‖χ (cutoff n x y)‖ = sector n ‖χ x - 1‖ ‖χ y - 1‖ := by
  change ‖gelfandStarTransform A (cutoff n x y) χ‖ = _
  rw [cutoff, StarAlgEquiv.apply_symm_apply]
  exact Complex.norm_of_nonneg (sector_nonneg n (norm_nonneg _) _)

private lemma cutoff_bound (n : ℕ) (x y : A) : ‖cutoff n x y‖ ≤ 1 := by
  rw [← StarAlgEquiv.norm_map (gelfandStarTransform A), ContinuousMap.norm_le _ zero_le_one]
  intro χ
  exact (cutoff_value n x y χ).le.trans (min_le_left _ _)

private lemma cutoff_sheared (n k : ℕ) {x y : A} (α : A →⋆ₐ[ℂ] A)
    (hα : α x = x) (hβ : α y = x ^ k * y) (χ : characterSpace ℂ A) :
    ‖χ (α (cutoff n x y))‖ = sector n ‖χ x - 1‖ ‖χ x ^ k * χ y - 1‖ := by
  have h : ‖χ (α (cutoff n x y))‖ = sector n ‖χ (α x) - 1‖ ‖χ (α y) - 1‖ :=
    cutoff_value n x y (CharacterSpace.compContinuousMap α χ)
  rwa [hα, hβ, map_mul, map_pow] at h

private lemma cutoff_power (ρ : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (ξ : E) (n : ℕ)
    {x : A} (hx : x ∈ unitary A) (y : A) :
    ‖(ρ x ^ n) ξ - ξ‖ ^ 2 ≤
      (2 * ‖ρ (cutoff n x y) ξ‖) ^ 2 + (2 * ‖ρ (cutoff n y x) ξ‖) ^ 2 := by
  have h := spectral_squares ρ ξ (x ^ n - 1) 0 ((2 : ℂ) • cutoff n x y)
    ((2 : ℂ) • cutoff n y x) (by
      intro χ
      simp only [map_sub, map_pow, map_one, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
        add_zero, map_smul, norm_smul, Complex.norm_ofNat, cutoff_value]
      exact sector_power n (unitary_value hx χ) _)
  simpa only [map_sub, map_pow, map_one, map_zero, sub_apply, one_apply_eq_self, zero_apply,
    norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, map_smul, smul_apply, norm_smul,
    Complex.norm_ofNat] using h

-- A shear acts by an endomorphism of the commutative algebra; its implementing
-- isometry almost fixes ξ.
private def HasShear (ρ : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (ξ : E) (x y : A) (k : ℕ) : Prop :=
  ∃ (α : A →⋆ₐ[ℂ] A) (e : E ≃ₗᵢ[ℂ] E), α x = x ∧ α y = x ^ k * y ∧
    (∀ a, ρ (α a) = e.conjStarAlgEquiv (ρ a)) ∧ ‖e ξ - ξ‖ ≤ ‖ξ‖ / 10000

private lemma contraction_move (f : E →L[ℂ] E) (ξ : E) (e : E ≃ₗᵢ[ℂ] E)
    (hf : ‖f‖ ≤ 1) (he : ‖e ξ - ξ‖ ≤ ‖ξ‖ / 10000) :
    ‖f ξ‖ ^ 2 ≤ ‖e.conjStarAlgEquiv f ξ‖ ^ 2 + ‖ξ‖ ^ 2 / 5000 := by
  have h (v : E) : ‖f v‖ ≤ ‖v‖ := (f.le_of_opNorm_le hf v).trans (one_mul _).le
  have hd : ‖f ξ‖ - ‖f (e.symm ξ)‖ ≤ ‖ξ‖ / 10000 := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    refine (h _).trans ?_
    rwa [← e.norm_map (ξ - e.symm ξ), map_sub, e.apply_symm_apply]
  have hs : ‖f ξ‖ + ‖f (e.symm ξ)‖ ≤ 2 * ‖ξ‖ := by
    rw [two_mul]
    exact add_le_add (h _) ((h _).trans (e.symm.norm_map ξ).le)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.norm_map]
  linarith only [mul_le_mul hd hs (by positivity) (by positivity)]

private lemma cutoff_compression (ρ : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (ξ : E) (n : ℕ) {x y : A}
    (hx : x ∈ unitary A) (hy : y ∈ unitary A) (h₈ : HasShear ρ ξ x y 8)
    (h₁₆ : HasShear ρ ξ x y 16) (hs : ‖ρ x ξ - ξ‖ ≤ ‖ξ‖ / 10000) :
    2 * ‖ρ (cutoff n x y) ξ‖ ^ 2 ≤ ‖ρ (cutoff n y x) ξ‖ ^ 2 + ‖ξ‖ ^ 2 / 1250 := by
  obtain ⟨α, e, hαx, hαy, heα, he⟩ := h₈
  obtain ⟨β, d, hβx, hβy, hdβ, hd⟩ := h₁₆
  have h := spectral_squares ρ ξ (α (cutoff n x y)) (β (cutoff n x y)) (cutoff n y x)
    ((200 : ℂ) • (x - 1)) (by
      intro χ
      rw [cutoff_sheared n 8 α hαx hαy, cutoff_sheared n 16 β hβx hβy,
        cutoff_value, map_smul, map_sub, map_one, norm_smul, Complex.norm_ofNat]
      exact sector_shears n (unitary_value hx χ) (unitary_value hy χ))
  rw [heα, hdβ, map_smul, map_sub, map_one, smul_apply, sub_apply, one_apply_eq_self,
    norm_smul, Complex.norm_ofNat] at h
  have hf := (NonUnitalStarAlgHom.norm_apply_le ρ _).trans (cutoff_bound n x y)
  linarith only [h, contraction_move _ ξ e hf he, contraction_move _ ξ d hf hd,
    pow_le_pow_left₀ (norm_nonneg _) hs 2]

private lemma small_powers (ρ : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (ξ : E) (n : ℕ) {x y : A}
    (hx : x ∈ unitary A) (hy : y ∈ unitary A) (h₁ : HasShear ρ ξ x y 8)
    (h₂ : HasShear ρ ξ x y 16) (h₃ : HasShear ρ ξ y x 8) (h₄ : HasShear ρ ξ y x 16)
    (hs : ‖ρ x ξ - ξ‖ ≤ ‖ξ‖ / 10000) (ht : ‖ρ y ξ - ξ‖ ≤ ‖ξ‖ / 10000) :
    ‖(ρ x ^ n) ξ - ξ‖ ≤ ‖ξ‖ / 10 := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [cutoff_power ρ ξ n hx y, cutoff_compression ρ ξ n hx hy h₁ h₂ hs,
    cutoff_compression ρ ξ n hy hx h₃ h₄ ht, sq_nonneg ‖ξ‖]

end Spectrum

section Operators

open scoped IsMulCommutative

private def ImplementsShear (ξ : E) (X Y : E →L[ℂ] E) (k : ℕ) : Prop :=
  ∃ e : E ≃ₗᵢ[ℂ] E, e.conjStarAlgEquiv X = X ∧ e.conjStarAlgEquiv Y = X ^ k * Y ∧
    ‖e ξ - ξ‖ ≤ ‖ξ‖ / 10000

-- Conjugation preserves the closed star algebra generated by the two translations:
-- the preimage is closed and contains both generators.
private lemma restrict_shear {S : StarSubalgebra ℂ (E →L[ℂ] E)}
    [hclosed : IsClosed (S : Set (E →L[ℂ] E))] [IsMulCommutative S]
    {ξ : E} {x y : S} {k : ℕ}
    (hS : S = (StarAlgebra.adjoin ℂ {(x : E →L[ℂ] E), ↑y}).topologicalClosure)
    (h : ImplementsShear ξ x y k) : HasShear S.subtype ξ x y k := by
  obtain ⟨e, hx, hy, he⟩ := h
  let f := e.conjStarAlgEquiv.toStarAlgHom
  have hmem : S ≤ S.comap f := by
    conv_lhs => rw [hS]
    apply StarSubalgebra.topologicalClosure_minimal
    · apply StarAlgebra.adjoin_le
      rintro _ (rfl | h')
      · exact show e.conjStarAlgEquiv x ∈ S from hx.symm ▸ x.property
      · rw [Set.mem_singleton_iff] at h'
        subst h'
        change e.conjStarAlgEquiv y ∈ S
        rw [hy]
        exact S.mul_mem (S.pow_mem x.property _) y.property
    · exact hclosed.preimage (StarAlgEquiv.isometry e.conjStarAlgEquiv).continuous
  let α := (f.comp S.subtype).codRestrict S (fun a => hmem a.property)
  exact ⟨α, e, Subtype.ext hx, Subtype.ext hy, fun _ => rfl, he⟩

private lemma operator_powers (ξ : E) (n : ℕ) {X Y : E →L[ℂ] E}
    (hX : X ∈ unitary (E →L[ℂ] E)) (hY : Y ∈ unitary (E →L[ℂ] E))
    (hXY : Commute X Y) (h₁ : ImplementsShear ξ X Y 8) (h₂ : ImplementsShear ξ X Y 16)
    (h₃ : ImplementsShear ξ Y X 8) (h₄ : ImplementsShear ξ Y X 16)
    (hs : ‖X ξ - ξ‖ ≤ ‖ξ‖ / 10000) (ht : ‖Y ξ - ξ‖ ≤ ‖ξ‖ / 10000) :
    ‖(X ^ n) ξ - ξ‖ ≤ ‖ξ‖ / 10 := by
  let S := (StarAlgebra.adjoin ℂ {X, Y}).topologicalClosure
  have hclosed : IsClosed (S : Set (E →L[ℂ] E)) := StarSubalgebra.isClosed_topologicalClosure _
  have hcomm := CStarAlgebra.isMulCommutative_adjoin_pair hXY
    ⟨hX.1.trans hX.2.symm⟩ ⟨hY.1.trans hY.2.symm⟩
  have hgen : {X, Y} ⊆ (S : Set (E →L[ℂ] E)) :=
    (StarAlgebra.subset_adjoin ℂ _).trans (StarSubalgebra.le_topologicalClosure _)
  let x : S := ⟨X, hgen (Set.mem_insert _ _)⟩
  let y : S := ⟨Y, hgen (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hx : x ∈ unitary S := ⟨Subtype.ext hX.1, Subtype.ext hX.2⟩
  have hy : y ∈ unitary S := ⟨Subtype.ext hY.1, Subtype.ext hY.2⟩
  have hS : S = (StarAlgebra.adjoin ℂ {Y, X}).topologicalClosure := by
    rw [Set.pair_comm]
  exact small_powers S.subtype ξ n hx hy (restrict_shear rfl h₁) (restrict_shear rfl h₂)
    (restrict_shear hS h₃) (restrict_shear hS h₄) hs ht

end Operators

section Representation

variable {G : Type} [Group G] (π : Representation ℂ G E)
  (hπ : ∀ (g : G) (v : E), ‖π g v‖ = ‖v‖)

private def repIsometry (g : G) : E ≃ₗᵢ[ℂ] E where
  toLinearMap := π g
  invFun := π g⁻¹
  left_inv := π.inv_self_apply g
  right_inv := π.self_inv_apply g
  norm_map' := hπ g

private def repOperator : G →* (E →L[ℂ] E) where
  toFun g := repIsometry π hπ g
  map_one' := by
    ext v
    change π 1 v = v
    rw [map_one, one_apply_eq_self]
  map_mul' g h := by
    ext v
    change π (g * h) v = π g (π h v)
    rw [map_mul, mul_apply_eq_comp]

private lemma repOperator_unitary (g : G) : repOperator π hπ g ∈ unitary (E →L[ℂ] E) :=
  (Unitary.linearIsometryEquiv.symm (repIsometry π hπ g)).property

private lemma repOperator_conj (g x : G) :
    (repIsometry π hπ g).conjStarAlgEquiv (repOperator π hπ x) =
      repOperator π hπ (g * x * g⁻¹) := by
  rw [map_mul, map_mul]
  rfl

private lemma repOperator_shear {x y g : G} {ξ : E} {k : ℕ} (hx : g * x * g⁻¹ = x)
    (hy : g * y * g⁻¹ = x ^ k * y) (hg : ‖π g ξ - ξ‖ ≤ ‖ξ‖ / 10000) :
    ImplementsShear ξ (repOperator π hπ x) (repOperator π hπ y) k := by
  refine ⟨repIsometry π hπ g, ?_, ?_, hg⟩
  · rw [repOperator_conj, hx]
  · rw [repOperator_conj, hy, map_mul, map_pow]

-- A small orbit has a fixed point, and when it lies in a ball missing zero
-- the fixed point of minimum norm in its closed convex hull is nonzero.
include hπ in
private lemma fixed_of_small_orbit (ξ : E) (hξ : ξ ≠ 0)
    (hb : ∀ g : G, ‖π g ξ - ξ‖ ≤ ‖ξ‖ / 2) :
    ∃ η : E, η ≠ 0 ∧ ∀ g : G, π g η = η := by
  let instReal := InnerProductSpace.rclikeToReal ℂ E
  let O := Set.range fun g : G => π g ξ
  let K := closure (convexHull ℝ O)
  have hK : Convex ℝ K := (convex_convexHull ℝ O).closure
  have hcl : IsClosed K := isClosed_closure
  have hsub : O ⊆ K := (subset_convexHull ℝ O).trans subset_closure
  have hk : K.Nonempty := (Set.range_nonempty _).mono hsub
  have hball : K ⊆ Metric.closedBall ξ (‖ξ‖ / 2) := by
    refine closure_minimal (convexHull_min ?_ (convex_closedBall _ _)) Metric.isClosed_closedBall
    rintro _ ⟨g, rfl⟩
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hb g
  obtain ⟨η, hη, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hk hcl.isComplete hK 0
  refine ⟨η, ?_, fun g => ?_⟩
  · intro he
    have h := hball hη
    rw [he, Metric.mem_closedBall, dist_zero_left] at h
    linarith [norm_pos_iff.mpr hξ]
  · have hstab : K ⊆ π g ⁻¹' K := by
      apply closure_minimal _ (hcl.preimage (repIsometry π hπ g).continuous)
      apply convexHull_min _ (hK.linear_preimage ((π g).restrictScalars ℝ))
      rintro _ ⟨t, rfl⟩
      refine hsub ⟨g * t, ?_⟩
      change π (g * t) ξ = π g (π t ξ)
      rw [map_mul, mul_apply_eq_comp]
    have hη' : π g η ∈ K := hstab hη
    have hmin' : ‖(0 : E) - π g η‖ = ⨅ w : K, ‖(0 : E) - (w : E)‖ := by
      rw [← hmin, zero_sub, zero_sub, norm_neg, norm_neg, hπ]
    have h₁ := (norm_eq_iInf_iff_real_inner_le_zero hK hη).mp hmin _ hη'
    have h₂ := (norm_eq_iInf_iff_real_inner_le_zero hK hη').mp hmin' _ hη
    rw [← neg_sub (π g η) η, inner_neg_right] at h₂
    have h₃ : ⟪π g η - η, π g η - η⟫_ℝ ≤ 0 := by
      rw [show π g η - η = (0 - η) - (0 - π g η) by abel] at *
      rw [inner_sub_left]
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm h₃ real_inner_self_nonneg))

end Representation

section PlaneAction
open Matrix.SpecialLinearGroup SemidirectProduct Filter Topology

local notation "Plane" => Fin 2 → ℝ
local notation "LinearPart" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable (φ : LinearPart →* MulAut (Multiplicative (Plane)))
  (hact : ∀ (A : LinearPart) (v : Plane), φ A (.ofAdd v) = .ofAdd (A • v))

private def axis (i : Fin 2) (s : ℝ) : SemidirectProduct _ _ φ :=
  inl (.ofAdd (s • (Pi.single i 1 : Plane)))

private def shear {i j : Fin 2} (hij : i ≠ j) (k : ℕ) : SemidirectProduct _ _ φ :=
  inr (transvection hij (k : ℝ))

private lemma axis_pow (i : Fin 2) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    axis φ i (t / n) ^ n = axis φ i t := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [axis, axis, ← map_pow, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_div_cancel₀ _ hn']

private lemma axis_commute (i j : Fin 2) (s t : ℝ) : Commute (axis φ i s) (axis φ j t) :=
  (Commute.all _ _).map (inl (φ := φ))

include hact in
private lemma shear_conj {i j : Fin 2} (hij : i ≠ j) (k : ℕ) (s : ℝ) :
    shear φ hij k * axis φ i s * (shear φ hij k)⁻¹ = axis φ i s ∧
      shear φ hij k * axis φ j s * (shear φ hij k)⁻¹ = axis φ i s ^ k * axis φ j s := by
  simp only [shear, axis, ← map_inv, ← inl_aut, hact]
  constructor
  · rw [smul_comm (transvection hij (k : ℝ)) s, transvection_smul_single_fst]
  · rw [smul_comm (transvection hij (k : ℝ)) s, transvection_smul_single_snd, smul_add,
      smul_comm s (k : ℝ), Nat.cast_smul_eq_nsmul, add_comm, ofAdd_add, ofAdd_nsmul,
      map_mul, map_pow]

variable (π : Representation ℂ (SemidirectProduct _ _ φ) E)
  (hπ : ∀ g (v : E), ‖π g v‖ = ‖v‖)

include hact in
private lemma plane_shear {ξ : E} {i j : Fin 2} (hij : i ≠ j) (k : ℕ) (s : ℝ)
    (h : ‖π (shear φ hij k) ξ - ξ‖ ≤ ‖ξ‖ / 10000) :
    ImplementsShear ξ (repOperator π hπ (axis φ i s)) (repOperator π hπ (axis φ j s)) k := by
  obtain ⟨hx, hy⟩ := shear_conj φ hact hij k s
  exact repOperator_shear π hπ hx hy h

omit [CompleteSpace E] in
private lemma axis_eventually {ξ : E} (hξ : ξ ≠ 0)
    (hc : Continuous fun v : Plane => π (inl (.ofAdd v)) ξ) (i : Fin 2) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, ‖π (axis φ i (t / n)) ξ - ξ‖ ≤ ‖ξ‖ / 10000 := by
  have ht : Tendsto (fun n : ℕ => (t / n) • (Pi.single i 1 : Plane)) atTop (𝓝 0) := by
    simpa only [zero_smul] using
      (tendsto_const_div_atTop_nhds_zero_nat t).smul_const (Pi.single i 1 : Plane)
  have hp : Tendsto (fun n : ℕ => π (axis φ i (t / n)) ξ) atTop (𝓝 ξ) := by
    simpa only [Function.comp_def, axis, ofAdd_zero, map_one, one_apply_eq_self] using
      (hc.tendsto 0).comp ht
  exact (hp.eventually (Metric.ball_mem_nhds ξ (show 0 < ‖ξ‖ / 10000 by
    exact div_pos (norm_pos_iff.mpr hξ) (by norm_num)))).mono fun n hn => by
      simpa only [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hn).le

-- Choose a common small step for the two coordinate axes, then take powers to
-- get the desired displacement on the first of them.
include hact hπ in
private lemma axis_bound {ξ : E} (hξ : ξ ≠ 0)
    (hc : Continuous fun v : Plane => π (inl (.ofAdd v)) ξ) {i j : Fin 2} (hij : i ≠ j)
    (h₁ : ‖π (shear φ hij 8) ξ - ξ‖ ≤ ‖ξ‖ / 10000)
    (h₂ : ‖π (shear φ hij 16) ξ - ξ‖ ≤ ‖ξ‖ / 10000)
    (h₃ : ‖π (shear φ hij.symm 8) ξ - ξ‖ ≤ ‖ξ‖ / 10000)
    (h₄ : ‖π (shear φ hij.symm 16) ξ - ξ‖ ≤ ‖ξ‖ / 10000) (t : ℝ) :
    ‖π (axis φ i t) ξ - ξ‖ ≤ ‖ξ‖ / 10 := by
  obtain ⟨n, hn, hx, hy⟩ := ((eventually_gt_atTop 0).and
    ((axis_eventually φ π hξ hc i t).and (axis_eventually φ π hξ hc j t))).exists
  let s := t / n
  have h := operator_powers ξ n (repOperator_unitary π hπ (axis φ i s))
    (repOperator_unitary π hπ (axis φ j s))
    ((axis_commute φ i j s s).map (repOperator π hπ))
    (plane_shear φ hact π hπ hij 8 s h₁) (plane_shear φ hact π hπ hij 16 s h₂)
    (plane_shear φ hact π hπ hij.symm 8 s h₃) (plane_shear φ hact π hπ hij.symm 16 s h₄)
    hx hy
  rw [← map_pow, axis_pow φ i t hn] at h
  exact h

private lemma axes_decompose (v : Plane) :
    inl (.ofAdd v) = axis φ 0 (v 0) * axis φ 1 (v 1) := by
  rw [axis, axis, ← map_mul, ← ofAdd_add]
  congr 2
  funext i
  fin_cases i <;> simp

include hact hπ in
private lemma translation_fixed {ξ : E} (hξ : ξ ≠ 0)
    (hc : Continuous fun v : Plane => π (inl (.ofAdd v)) ξ)
    (h₁ : ‖π (shear φ zero_ne_one 8) ξ - ξ‖ ≤ ‖ξ‖ / 10000)
    (h₂ : ‖π (shear φ zero_ne_one 16) ξ - ξ‖ ≤ ‖ξ‖ / 10000)
    (h₃ : ‖π (shear φ one_ne_zero 8) ξ - ξ‖ ≤ ‖ξ‖ / 10000)
    (h₄ : ‖π (shear φ one_ne_zero 16) ξ - ξ‖ ≤ ‖ξ‖ / 10000) :
    ∃ η : E, η ≠ 0 ∧ ∀ v : Plane, π (inl (.ofAdd v)) η = η := by
  apply fixed_of_small_orbit (π.comp (inl (φ := φ))) (fun g => hπ _) ξ hξ
  intro v
  change ‖π (inl (.ofAdd v.toAdd)) ξ - ξ‖ ≤ ‖ξ‖ / 2
  rw [axes_decompose, map_mul, mul_apply_eq_comp]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (π (axis φ 0 (v.toAdd 0)) ξ) _).trans ?_
  rw [← map_sub, hπ]
  linarith only [axis_bound φ hact π hπ hξ hc zero_ne_one h₁ h₂ h₃ h₄ (v.toAdd 0),
    axis_bound φ hact π hπ hξ hc one_ne_zero h₃ h₄ h₁ h₂ (v.toAdd 1), norm_nonneg ξ]

end PlaneAction
end

public section

/-- **Relative property (T) for the special affine group of the plane.** Let $G$ be the
semidirect product of $\mathrm{SL}_2(\mathbb R)$ with $\mathbb R^2$ for the standard matrix action,
with the product topology. There are a compact set $Q \subseteq G$ and $\varepsilon > 0$ such that
for every strongly continuous unitary representation $\pi$ of $G$ on a complex Hilbert space in
the universe of $G$, if some nonzero $\xi$ satisfies
$\|\pi(g)\xi-\xi\| < \varepsilon\|\xi\|$ for all $g \in Q$, then some nonzero vector is fixed by
all translations in $\mathbb R^2$.

Source: [D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed
subgroups* (pp. 63–65) (not read; unverified)][kazhdan1967connection].

Source: [B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*
(Chapter 1, Corollary 1.4.13) (not read; unverified)][bekka2008kazhdan]. -/
theorem relativePropertyT_sl2Real_semidirect_plane :
    let φ : Matrix.SpecialLinearGroup (Fin 2) ℝ →* MulAut (Multiplicative (Fin 2 → ℝ)) :=
      { toFun := fun A => AddEquiv.toMultiplicative A.toLin'.toAddEquiv
        map_one' := by rw [map_one]; rfl
        map_mul' := by intro A B; rw [map_mul]; rfl }
    let G := SemidirectProduct _ _ φ
    letI : TopologicalSpace G := TopologicalSpace.induced SemidirectProduct.equivProd inferInstance
    ∃ (Q : Set G) (ε : ℝ), IsCompact Q ∧ 0 < ε ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (π : Representation ℂ G E),
        (∀ (g : G) (ξ : E), ‖π g ξ‖ = ‖ξ‖) →
        (∀ ξ : E, Continuous fun g => π g ξ) →
        (∃ ξ : E, IsQEInvariantVector π Q ε ξ) →
        ∃ η : E, η ≠ 0 ∧ ∀ v : Fin 2 → ℝ, π (SemidirectProduct.inl (.ofAdd v)) η = η := by
  intro φ G
  let instTop : TopologicalSpace G :=
    TopologicalSpace.induced SemidirectProduct.equivProd inferInstance
  let Q : Set G := {shear φ zero_ne_one 8, shear φ zero_ne_one 16,
    shear φ one_ne_zero 8, shear φ one_ne_zero 16}
  refine ⟨Q, 1 / 10000, ?_, by norm_num, ?_⟩
  · exact (Set.finite_singleton _ |>.insert _ |>.insert _ |>.insert _).isCompact
  intro E instNorm instInner instComplete π hπ hcont hq
  obtain ⟨ξ, hξ, hQ⟩ := hq
  have hshear (g : G) (hg : g ∈ Q) : ‖π g ξ - ξ‖ ≤ ‖ξ‖ / 10000 := by
    linarith only [hQ g hg]
  have htrans : Continuous (fun v : Fin 2 → ℝ => (SemidirectProduct.inl (.ofAdd v) : G)) := by
    apply continuous_induced_rng.mpr
    change Continuous fun v : Fin 2 → ℝ =>
      (Multiplicative.ofAdd v, (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ))
    exact continuous_ofAdd.prodMk continuous_const
  exact translation_fixed φ (fun _ _ => rfl) π hπ hξ ((hcont ξ).comp htrans)
    (hshear _ (by simp [Q])) (hshear _ (by simp [Q]))
    (hshear _ (by simp [Q])) (hshear _ (by simp [Q]))

end

end MathlibExt.GroupTheory.KazhdanPropertyTWanted
