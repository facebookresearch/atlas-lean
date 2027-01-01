/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.RemainderFields

/-!
# Van der Waerden's conjecture: degrees four and five

The remaining polynomials of degree four or five are `O(H ^ (n - 1))`.

M. Bhargava, "Galois groups of random integer polynomials and van der Waerden's Conjecture",
Annals of Mathematics 201 (2025), no. 2.

This proof uses ideas from the works above and makes no claim of independence or priority.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter

noncomputable section

attribute [local instance] algClosureK algClosedK normalK galoisK splitK

open scoped Pointwise ComplexConjugate
open MulAction

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}
variable {t : ℕ}
variable {p' : ℤ[X]} {g' : Fin a → K[X]}

open NumberField
open scoped NumberField

attribute [local instance] nf galL

attribute [local instance] field_nf

section FourFive

open scoped NNReal IntermediateField
/-- The fields of the remainder with a bounded discriminant. -/
private def remainderT (n H : ℕ) : Set NF :=
  {E ∈ remainderFields n H | (|NumberField.discr E.val| : ℝ) ≤
    ((lightScale n H : ℝ)) ^ (2 * (n - 1))}

private lemma remainderT_finite (n H : ℕ) : (remainderT n H).Finite := by
  refine (fields_finite n ⌊((lightScale n H : ℝ)) ^ (2 * (n - 1))⌋₊).subset ?_
  rintro E ⟨⟨hd, _⟩, hD⟩
  refine ⟨?_, hd⟩
  have h1 : (|NumberField.discr E.val| : ℝ) < ⌊((lightScale n H : ℝ)) ^ (2 * (n - 1))⌋₊ + 1 :=
    hD.trans_lt (Nat.lt_floor_add_one _)
  have h2 : (|NumberField.discr E.val| : ℤ) < ⌊((lightScale n H : ℝ)) ^ (2 * (n - 1))⌋₊ + 1 := by
    exact_mod_cast h1
  omega

private lemma smallRemainder_sub_T (hn : 3 ≤ n) (H : ℕ) :
    smallRemainder n H ⊆ ⋃ E ∈ remainderT n H, fromField E.val n H := by
  intro p hp
  obtain ⟨E, ⟨hd, hprim, hsmall⟩, he⟩ := Set.mem_iUnion₂.mp (smallRemainder_sub hn hp)
  refine Set.mem_iUnion₂.mpr ⟨E, ⟨⟨hd, p, hp, he⟩, ?_⟩, he⟩
  have h1 := NNReal.coe_lt_coe.mpr hsmall
  push_cast [Real.coe_sqrt] at h1
  set B : ℝ := (lightScale n H : ℝ)
  have hB : 0 < B ^ (n - 1) := lt_of_le_of_lt (by positivity) h1
  have h2 : Real.sqrt ‖NumberField.discr E.val‖ < B ^ (n - 1) := by
    have : Real.sqrt ‖NumberField.discr E.val‖ ≤ Real.sqrt ‖NumberField.discr E.val‖ * 2 ^ n :=
      le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num))
    exact this.trans_lt h1
  have h3 := (Real.sqrt_lt' hB).mp h2
  rw [Int.norm_eq_abs, ← pow_mul, mul_comm] at h3
  exact_mod_cast h3.le

private lemma ncard_le_of_sub_T {n H : ℕ} {K : ℝ}
    (hper : ∀ E ∈ remainderT n H, ((fromField E.val n H).ncard : ℝ) ≤ K) (hn : 3 ≤ n) :
    ((smallRemainder n H).ncard : ℝ) ≤ (remainderT n H).ncard * K := by
  classical
  have hTf := remainderT_finite n H
  have hsub := smallRemainder_sub_T hn H
  have h1 : (smallRemainder n H).ncard ≤ (⋃ E ∈ hTf.toFinset, fromField E.val n H).ncard := by
    apply Set.ncard_le_ncard
    · intro p hp
      obtain ⟨E, hE, he⟩ := Set.mem_iUnion₂.mp (hsub hp)
      exact Set.mem_iUnion₂.mpr ⟨E, hTf.mem_toFinset.mpr hE, he⟩
    · exact Set.Finite.biUnion (Finset.finite_toSet _) fun E _ ↦ (box_finite n H).subset
        fun p hp ↦ hp.1.1
  have h2 := hTf.toFinset.set_ncard_biUnion_le fun E ↦ fromField E.val n H
  calc ((smallRemainder n H).ncard : ℝ) ≤ ∑ E ∈ hTf.toFinset,
    ((fromField E.val n H).ncard : ℝ) := by
        exact_mod_cast h1.trans h2
    _ ≤ ∑ E ∈ hTf.toFinset, K := Finset.sum_le_sum fun E hE ↦ hper E (hTf.mem_toFinset.mp hE)
    _ = (remainderT n H).ncard * K := by
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hTf]

private theorem remaining_five : (fun H ↦ ((smallRemainder 5 H).ncard : ℝ)) =O[atTop]
    (fun H ↦ (H ^ (5 - 1) : ℝ)) := by
  obtain ⟨Ca, hCa⟩ := remainderFields_count 5 (by norm_num) le_rfl
  set Cf : ℝ := ((↑(100 * 5 : ℕ) : ℝ) + 1) ^ 5 * (30 * ((2 * (5 + 1 : ℝ)) ^ 5 * (5 + 1)))
  refine Asymptotics.isBigO_iff.mpr ⟨max Ca 0 * Cf, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  have ha : 1 ≤ packScale 5 H := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow hH' (by positivity))
  have hat : (5 + 1 : ℝ) * H ≤ packScale 5 H ^ (100 * 5) := by
    rw [packScale, mul_pow, Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]
    push_cast
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by norm_num)) (by positivity)
  have hper : ∀ E ∈ remainderT 5 H, ((fromField E.val 5 H).ncard : ℝ) ≤
      Cf * (H : ℝ) ^ ((1 : ℝ) + 1 / 100) := by
    intro E hE
    have hd : Module.finrank ℚ E.val = 5 := hE.1.1
    refine (fromField_card E.val hd hH ha hat).trans (le_of_eq ?_)
    simp only [Cf, packScale]
    rw [Real.rpow_add hH0, Real.rpow_one]
    have e : (2 * (((5 : ℕ) : ℝ) + 1) * (H : ℝ) ^ (((100 * 5 : ℕ) : ℝ)⁻¹)) ^ 5 =
        (2 * (5 + 1 : ℝ)) ^ 5 * (H : ℝ) ^ ((1 : ℝ) / 100) := by
      rw [mul_pow, ← Real.rpow_natCast ((H : ℝ) ^ _), ← Real.rpow_mul hH0.le]; norm_num
    rw [show (2 * ((((5 : ℕ) : ℝ) + 1) * (H : ℝ) ^ (((100 * 5 : ℕ) : ℝ)⁻¹))) =
      2 * (((5 : ℕ) : ℝ) + 1) * (H : ℝ) ^ (((100 * 5 : ℕ) : ℝ)⁻¹) by ring, e]
    push_cast; ring
  set X : ℝ := (lightScale 5 H : ℝ) ^ (2 * (5 - 1))
  have hX : X = (H : ℝ) ^ ((8 : ℝ) * (1 / 4 + 1 / 2500)) := by
    simp only [X, lightScale, NNReal.coe_rpow, NNReal.coe_natCast]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]; norm_num
  have hX1 : 1 ≤ X := by rw [hX]; exact Real.one_le_rpow hH' (by norm_num)
  have hcount : ((remainderT 5 H).ncard : ℝ) ≤
      Ca * X ^ ((((5 : ℕ) : ℝ) + 2) / 4 - 1 / 2 + 1 / 1000) := hCa H X hX1
  have htot := ncard_le_of_sub_T hper (by norm_num : 3 ≤ 5)
  have hCf : 0 ≤ Cf := by positivity
  have hXa : X ^ ((((5 : ℕ) : ℝ) + 2) / 4 - 1 / 2 + 1 / 1000) * (H : ℝ) ^ ((1 : ℝ) + 1 / 100) ≤
      (H : ℝ) ^ (5 - 1 : ℕ) := by
    rw [hX, ← Real.rpow_mul hH0.le, ← Real.rpow_add hH0, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hH' (by norm_num)
  have hXa0 : 0 ≤ X ^ ((((5 : ℕ) : ℝ) + 2) / 4 - 1 / 2 + 1 / 1000) := by positivity
  calc ((smallRemainder 5 H).ncard : ℝ) ≤
      (remainderT 5 H).ncard * (Cf * (H : ℝ) ^ ((1 : ℝ) + 1 / 100)) :=
        htot
    _ ≤ (max Ca 0 * X ^ ((((5 : ℕ) : ℝ) + 2) / 4 - 1 / 2 + 1 / 1000)) *
          (Cf * (H : ℝ) ^ ((1 : ℝ) + 1 / 100)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hcount.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hXa0)
    _ = max Ca 0 * Cf * (X ^ ((((5 : ℕ) : ℝ) + 2) / 4 - 1 / 2 + 1 / 1000) *
          (H : ℝ) ^ ((1 : ℝ) + 1 / 100)) := by ring
    _ ≤ max Ca 0 * Cf * (H : ℝ) ^ (5 - 1 : ℕ) :=
        mul_le_mul_of_nonneg_left hXa (mul_nonneg (le_max_right _ _) hCf)

private lemma primitive_of_remainderT {n H : ℕ} {E : NF} (hE : E ∈ remainderT n H) :
    primitiveField E.val := by
  obtain ⟨⟨hd, p, hp, he⟩, _⟩ := hE
  exact primitiveField_of_fromField (residual_sub hp.1).2.1 he hd

private theorem remaining_four : (fun H ↦ ((smallRemainder 4 H).ncard : ℝ)) =O[atTop]
    (fun H ↦ (H ^ (4 - 1) : ℝ)) := by
  classical
  obtain ⟨Ca, hCa⟩ := remainderFields_count 4 le_rfl (by norm_num)
  obtain ⟨Cd, hCd⟩ := fromField_card_disc 4 (by norm_num)
  set a : ℝ := (((4 : ℕ) : ℝ) + 2) / 4 - 1 / 2 + 1 / 1000
  set K : ℝ := max Cd 0 * 40 ^ 4 * (2 * max Ca 0)
  refine Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with H hH
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hH' : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  set Y : ℝ := (H : ℝ) ^ ((9 : ℝ) / 5)
  have hY1 : 1 ≤ Y := Real.one_le_rpow hH1 (by norm_num)
  set X : ℝ := (lightScale 4 H : ℝ) ^ (2 * (4 - 1))
  have hX : X = (H : ℝ) ^ ((6 : ℝ) * (1 / 3 + 1 / 1600)) := by
    simp only [X, lightScale, NNReal.coe_rpow, NNReal.coe_natCast]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]; norm_num
  have hX1 : 1 ≤ X := by rw [hX]; exact Real.one_le_rpow hH1 (by norm_num)
  -- `(log H) ^ 4 ≤ 40 ^ 4 H ^ (1 / 10)`
  have hlog : Real.log H ^ 4 ≤ 40 ^ 4 * (H : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1 := Real.log_le_rpow_div hH0.le (show (0 : ℝ) < 1 / 40 by norm_num)
    have h0 : 0 ≤ Real.log H := Real.log_nonneg hH1
    have h2 : Real.log H ≤ 40 * (H : ℝ) ^ ((1 : ℝ) / 40) := by
      have : (H : ℝ) ^ ((1 : ℝ) / 40) / (1 / 40) = 40 * (H : ℝ) ^ ((1 : ℝ) / 40) := by ring
      linarith
    calc Real.log H ^ 4 ≤ (40 * (H : ℝ) ^ ((1 : ℝ) / 40)) ^ 4 := pow_le_pow_left₀ h0 h2 4
      _ = 40 ^ 4 * (H : ℝ) ^ ((1 : ℝ) / 10) := by
          rw [mul_pow, ← Real.rpow_natCast ((H : ℝ) ^ _), ← Real.rpow_mul hH0.le]; norm_num
  set M : ℝ := max Cd 0 * 40 ^ 4 * (H : ℝ) ^ ((11 : ℝ) / 10)
  have hM0 : 0 ≤ M := by positivity
  have hTf := remainderT_finite 4 H
  set g : NF → ℝ :=
    fun E ↦ if (|NumberField.discr E.val| : ℝ) ≤ Y then M else M * Y ^ (-(1 : ℝ) / 12)
  have hper : ∀ E ∈ remainderT 4 H, ((fromField E.val 4 H).ncard : ℝ) ≤ g E := by
    intro E hE
    have hd : Module.finrank ℚ E.val = 4 := hE.1.1
    have h1 := hCd H hH E (primitive_of_remainderT hE) hd
    have hD1 := one_le_abs_discr E
    have hDpos : (0 : ℝ) < (|NumberField.discr E.val| : ℝ) := by linarith
    set D : ℝ := (|NumberField.discr E.val| : ℝ)
    have hexp : ((1 : ℝ) / ((4 : ℕ) * ((4 : ℕ) - 1))) = 1 / 12 := by norm_num
    rw [hexp] at h1
    have hb : Cd * Real.log H ^ 4 * H ≤ M := by
      calc Cd * Real.log H ^ 4 * H ≤ max Cd 0 * (40 ^ 4 * (H : ℝ) ^ ((1 : ℝ) / 10)) * H := by
            apply mul_le_mul_of_nonneg_right _ hH0.le
            exact mul_le_mul (le_max_left _ _) hlog (by positivity) (le_max_right _ _)
        _ = M := by
            simp only [M]
            rw [show (11 : ℝ) / 10 = 1 / 10 + 1 by norm_num, Real.rpow_add hH0, Real.rpow_one]
            ring
    have hD12 : 1 ≤ D ^ ((1 : ℝ) / 12) := Real.one_le_rpow hD1 (by norm_num)
    simp only [g]
    split_ifs with hY
    · calc ((fromField E.val 4 H).ncard : ℝ) ≤ Cd * Real.log H ^ 4 * H / D ^ ((1 : ℝ) / 12) := h1
        _ ≤ M / 1 := by
            rcases le_or_gt 0 (Cd * Real.log H ^ 4 * H) with hc | hc
            · exact div_le_div₀ hM0 hb one_pos hD12
            · exact (div_neg_of_neg_of_pos hc (by positivity)).le.trans (by rw [div_one]; exact hM0)
        _ = M := div_one M
    · push Not at hY
      have hYD : Y ^ ((1 : ℝ) / 12) ≤ D ^ ((1 : ℝ) / 12) :=
        Real.rpow_le_rpow (by linarith) hY.le (by norm_num)
      have hY12 : 0 < Y ^ ((1 : ℝ) / 12) := by positivity
      calc ((fromField E.val 4 H).ncard : ℝ) ≤ Cd * Real.log H ^ 4 * H / D ^ ((1 : ℝ) / 12) := h1
        _ ≤ M / Y ^ ((1 : ℝ) / 12) := by
            rcases le_or_gt 0 (Cd * Real.log H ^ 4 * H) with hc | hc
            · exact div_le_div₀ hM0 hb hY12 hYD
            · exact (div_neg_of_neg_of_pos hc (by positivity)).le.trans (by positivity)
        _ = M * Y ^ (-(1 : ℝ) / 12) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith)]; ring_nf
  -- sum over the fields
  have hsub := smallRemainder_sub_T (by norm_num : 3 ≤ 4) H
  set S := hTf.toFinset
  have h1 : (smallRemainder 4 H).ncard ≤ (⋃ E ∈ S, fromField E.val 4 H).ncard := by
    apply Set.ncard_le_ncard
    · intro p hp
      obtain ⟨E, hE, he⟩ := Set.mem_iUnion₂.mp (hsub hp)
      exact Set.mem_iUnion₂.mpr ⟨E, hTf.mem_toFinset.mpr hE, he⟩
    · exact Set.Finite.biUnion (Finset.finite_toSet _) fun E _ ↦ (box_finite 4 H).subset
        fun p hp ↦ hp.1.1
  have h2 := S.set_ncard_biUnion_le fun E ↦ fromField E.val 4 H
  have hsum : ((smallRemainder 4 H).ncard : ℝ) ≤ ∑ E ∈ S, g E := by
    calc ((smallRemainder 4 H).ncard : ℝ) ≤ ∑ E ∈ S, ((fromField E.val 4 H).ncard : ℝ) := by
          exact_mod_cast h1.trans h2
      _ ≤ ∑ E ∈ S, g E := Finset.sum_le_sum fun E hE ↦ hper E (hTf.mem_toFinset.mp hE)
  have hsplit : ∑ E ∈ S, g E = (S.filter fun E ↦ (|NumberField.discr E.val| : ℝ) ≤ Y).card * M +
      (S.filter fun E ↦ ¬ (|NumberField.discr E.val| : ℝ) ≤
        Y).card * (M * Y ^ (-(1 : ℝ) / 12)) := by
    simp only [g]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc1 : ((S.filter fun E ↦ (|NumberField.discr E.val| : ℝ) ≤ Y).card : ℝ) ≤ Ca * Y ^ a := by
    have hsub1 : ((S.filter fun E ↦ (|NumberField.discr E.val| : ℝ) ≤ Y) : Set NF) ⊆
        {E ∈ remainderFields 4 H | (|NumberField.discr E.val| : ℝ) ≤ Y} := by
      intro E hE
      obtain ⟨hES, hEY⟩ := Finset.mem_filter.mp hE
      exact ⟨(hTf.mem_toFinset.mp hES).1, hEY⟩
    have hfin : ({E ∈ remainderFields 4 H | (|NumberField.discr E.val| : ℝ) ≤ Y}).Finite :=
      (fields_finite 4 ⌊Y⌋₊).subset (by
        rintro E ⟨⟨hd, _⟩, hD⟩
        refine ⟨?_, hd⟩
        have h1 : (|NumberField.discr E.val| : ℝ) < ⌊Y⌋₊ + 1 := hD.trans_lt (Nat.lt_floor_add_one _)
        have h2 : (|NumberField.discr E.val| : ℤ) < ⌊Y⌋₊ + 1 := by exact_mod_cast h1
        omega)
    have := Set.ncard_le_ncard hsub1 hfin
    rw [Set.ncard_coe_finset] at this
    exact (Nat.cast_le.mpr this).trans (hCa H Y hY1)
  have hc2 : ((S.filter fun E ↦ ¬ (|NumberField.discr E.val| : ℝ) ≤ Y).card : ℝ) ≤ Ca * X ^ a := by
    have h1 : (S.filter fun E ↦ ¬ (|NumberField.discr E.val| : ℝ) ≤ Y).card ≤ S.card :=
      Finset.card_filter_le _ _
    have h2 : (S.card : ℝ) = (remainderT 4 H).ncard := by rw [Set.ncard_eq_toFinset_card _ hTf]
    have h3 : ((remainderT 4 H).ncard : ℝ) ≤ Ca * X ^ a := hCa H X hX1
    calc _ ≤ (S.card : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2 ▸ h3
  have hYa : 0 ≤ Y ^ a := by positivity
  have hXa : 0 ≤ X ^ a := by positivity
  have hYm : 0 ≤ Y ^ (-(1 : ℝ) / 12) := by positivity
  have e1 : M * Y ^ a ≤ max Cd 0 * 40 ^ 4 * (H : ℝ) ^ ((3 : ℕ) : ℝ) := by
    simp only [M, Y]
    rw [mul_assoc, ← Real.rpow_mul hH0.le, ← Real.rpow_add hH0]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH1 ?_) (by positivity)
    simp only [a]; norm_num
  have e2 : M * Y ^ (-(1 : ℝ) / 12) * X ^ a ≤ max Cd 0 * 40 ^ 4 * (H : ℝ) ^ ((3 : ℕ) : ℝ) := by
    simp only [M, Y]
    rw [hX, mul_assoc, mul_assoc, ← Real.rpow_mul hH0.le, ← Real.rpow_mul hH0.le,
      ← Real.rpow_add hH0, ← Real.rpow_add hH0]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH1 ?_) (by positivity)
    simp only [a]; norm_num
  calc ((smallRemainder 4 H).ncard : ℝ) ≤ ∑ E ∈ S, g E := hsum
    _ = _ := hsplit
    _ ≤ (max Ca 0 * Y ^ a) * M + (max Ca 0 * X ^ a) * (M * Y ^ (-(1 : ℝ) / 12)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (hc1.trans (mul_le_mul_of_nonneg_right
            (le_max_left _ _) hYa)) hM0
        · exact mul_le_mul_of_nonneg_right (hc2.trans (mul_le_mul_of_nonneg_right
            (le_max_left _ _) hXa)) (mul_nonneg hM0 hYm)
    _ = max Ca 0 * (M * Y ^ a) + max Ca 0 * (M * Y ^ (-(1 : ℝ) / 12) * X ^ a) := by ring
    _ ≤ max Ca 0 * (max Cd 0 * 40 ^ 4 * (H : ℝ) ^ ((3 : ℕ) : ℝ)) +
          max Ca 0 * (max Cd 0 * 40 ^ 4 * (H : ℝ) ^ ((3 : ℕ) : ℝ)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left e1 (le_max_right _ _)
        · exact mul_le_mul_of_nonneg_left e2 (le_max_right _ _)
    _ = K * (H : ℝ) ^ (4 - 1) := by rw [Real.rpow_natCast]; simp only [K]; norm_num; ring

/-- For `4 ≤ n ≤ 5`, the number of polynomials in `smallRemainder n H` is `O(H ^ (n - 1))`. -/
theorem remaining_four_five (n : ℕ) (hn4 : 4 ≤ n) (hn5 : n ≤ 5) :
    (fun H ↦ ((smallRemainder n H).ncard : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  rcases (show n = 4 ∨ n = 5 by omega) with rfl | rfl
  · exact remaining_four
  · exact remaining_five

end FourFive

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
