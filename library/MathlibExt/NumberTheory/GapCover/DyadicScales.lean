/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.ScaleProduct
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!
# Dyadic scales for the shifted weights

Use coefficient `2⁻ᵘ` at logarithmic cutoff `2ᵘ b`. If the exponential mass
up to each cutoff grows proportionally to `2ᵘ`, a missing root contributes
a quadratic gain in the number of scales. For an ordinary root the mass
stays bounded and its cost moment grows at most linearly.
-/

open Finset Real

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

variable {m : ℕ}

/-- Logarithmic cutoff at level `u` with initial cutoff `b`. -/
@[expose] public def level (b : ℝ) (u : Fin m) : ℝ := 2 ^ u.val * b

/-- Coefficient of level `u`. -/
@[expose] public def levelWeight (u : Fin m) : ℝ := 1 / 2 ^ u.val

private lemma level_tail (n : ℕ) :
    ∑ u : Fin m with n ≤ u.val, levelWeight u ≤ 2 * (1 / 2 : ℝ) ^ n := by
  refine le_trans (b := ∑ i ∈ Ico n m, (1 / 2 : ℝ) ^ i) ?_ ?_
  · refine sum_le_sum_of_injOn Fin.val Fin.val_injective.injOn ?_ ?_ (fun _ _ _ => by positivity)
    · intro j hj
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hj
      exact mem_Ico.mpr ⟨(mem_filter.mp hu).2, u.isLt⟩
    · intro u _
      simp [levelWeight]
  · exact (geom_sum_Ico_le_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).trans_eq
      (by ring)

private lemma double_min (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ t : Fin m × Fin m, levelWeight t.1 * levelWeight t.2 * f (min t.1 t.2)) ≤
      4 * ∑ i, levelWeight i ^ 2 * f i := by
  let g (i j : Fin m) := if i ≤ j then levelWeight i * levelWeight j * f i else 0
  have hw (i : Fin m) : 0 ≤ levelWeight i := by unfold levelWeight; positivity
  have hg (i j : Fin m) : 0 ≤ g i j := by
    unfold g
    split
    · exact mul_nonneg (mul_nonneg (hw _) (hw _)) (hf _)
    · exact le_rfl
  have h (i : Fin m) : ∑ j, g i j ≤ 2 * (levelWeight i ^ 2 * f i) := by
    have ht : ∑ j : Fin m with i ≤ j, levelWeight j ≤ 2 * levelWeight i := by
      simpa [levelWeight] using level_tail (m := m) i.val
    unfold g
    rw [← sum_filter, ← sum_mul, ← mul_sum]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (hw _)) (hf _)).trans_eq ?_
    ring
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, (g i j + g j i) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rcases le_total i j with h | h
      · rw [min_eq_left h]
        exact le_add_of_le_of_nonneg (by simp [g, h]) (hg _ _)
      · rw [min_eq_right h, mul_comm (levelWeight i)]
        exact le_add_of_nonneg_of_le (hg _ _) (by simp [g, h])
    _ = 2 * ∑ i, ∑ j, g i j := by
      simp only [sum_add_distrib, two_mul]
      rw [sum_comm (f := fun i j => g j i)]
    _ ≤ _ := by
      have ht := sum_le_sum (s := univ) (fun i _ => h i)
      rw [← mul_sum] at ht
      linarith

variable {I : Type} [Fintype I] (r : I → ℕ) (m : ℕ) (b : ℝ)

/-- For a positive initial cutoff `b`, positive base mass `A`, constant `D ≥ 1`, and
`m > 0` scales, the exponential mass at each scale `u` lies between `2ᵘ A` and `2ᵘ D A`.
The logarithmic moment is at most `D` times that cutoff. -/
public structure LevelBounds (A D : ℝ) : Prop where
  pos : 0 < b
  base : 0 < A
  const : 1 ≤ D
  count : 0 < m
  lower : ∀ u : Fin m, 2 ^ u.val * A ≤ exp (scaleSum r (fun _ => 1) (level b u))
  upper : ∀ u : Fin m, exp (scaleSum r (fun _ => 1) (level b u)) ≤ 2 ^ u.val * D * A
  moment : ∀ u : Fin m, scaleSum r (fun i => log (r i)) (level b u) ≤ D * level b u

variable {r m b} {A D : ℝ}

private lemma level_min (hb : 0 < b) (u v : Fin m) :
    min (level b u) (level b v) = level b (min u v) := by
  have h : Monotone (level b : Fin m → ℝ) := by
    intro i j hij
    unfold level
    gcongr
    · norm_num
    · exact hij
  exact h.map_min.symm

/-- For positive base mass and cutoff and at least one scale, under `LevelBounds`,
the ordinary mass lies between `A` and `8 D A`. -/
public theorem ordinary_mass (H : LevelBounds r m b A D) :
    let w := scaleWeight r (level b : Fin m → ℝ) levelWeight false
    A ≤ ∑ t, w t ∧ ∑ t, w t ≤ 8 * D * A := by
  intro w
  let f (u : Fin m) := exp (scaleSum r (fun _ => 1) (level b u))
  have hw (t : Fin m × Fin m) : w t = levelWeight t.1 * levelWeight t.2 * f (min t.1 t.2) := by
    simp [w, f, scaleWeight, scalePair, level_min H.pos]
  have ha := H.base
  have hd : 0 < D := by linarith [H.const]
  constructor
  · let z : Fin m := ⟨0, H.count⟩
    refine le_trans ?_ (single_le_sum (f := w) (fun t _ => by
      rw [hw]; unfold levelWeight f; positivity) (mem_univ (z, z)))
    rw [hw]
    simpa [levelWeight, f, z] using H.lower z
  · simp_rw [hw]
    refine (double_min f (fun i => (exp_pos _).le)).trans ?_
    have h : ∑ i : Fin m, levelWeight i ≤ 2 := by simpa using level_tail (m := m) 0
    calc
      _ ≤ 4 * ∑ i : Fin m, levelWeight i * (D * A) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine sum_le_sum fun i _ => ?_
        refine (mul_le_mul_of_nonneg_left (H.upper i) (sq_nonneg (levelWeight i))).trans_eq ?_
        unfold levelWeight
        field_simp
      _ ≤ _ := by
        rw [← sum_mul]
        linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ D * A)]

/-- Under `LevelBounds`, the sum of the missing-root masses is at least
`(m A)²`, since both scales contribute separately. -/
public theorem missing_mass (H : LevelBounds r m b A D) :
    ((m : ℝ) * A) ^ 2 ≤ ∑ t, scaleWeight r (level b : Fin m → ℝ) levelWeight true t := by
  let f (i : Fin m) := levelWeight i * exp (scaleSum r (fun _ => 1) (level b i))
  have ha := H.base
  have hl : m * A ≤ ∑ i, f i := by
    rw [show m * A = ∑ _ : Fin m, A by simp]
    refine sum_le_sum fun i _ => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (H.lower i) (by unfold levelWeight; positivity :
      0 ≤ levelWeight i))
    unfold levelWeight
    field_simp
    exact le_rfl
  refine (pow_le_pow_left₀ (by positivity) hl 2).trans_eq ?_
  rw [sq, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [f, scaleWeight, scalePair, ite_true, exp_add]
  ring

private lemma ordinary_cost (H : LevelBounds r m b A D) :
    let w := scaleWeight r (level b : Fin m → ℝ) levelWeight false
    (∑ t, w t * scaleCost r (level b) false t) ≤
      4 * m * D ^ 2 * b * ∑ t, w t := by
  intro w
  have ha := H.base
  have hb := H.pos
  have hd : 0 < D := by linarith [H.const]
  let f (i : Fin m) := 2 ^ i.val * D * A * (D * level b i)
  have hf (i : Fin m) : 0 ≤ f i := by unfold f level; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ordinary_mass H).1
    (by positivity : 0 ≤ 4 * m * D ^ 2 * b))
  refine le_trans ?_ ((double_min f hf).trans ?_)
  · apply sum_le_sum
    rintro ⟨i, j⟩ _
    simp only [w, scaleWeight, scaleCost, scalePair, Bool.false_eq_true, ite_false,
      level_min hb, mul_assoc]
    have h := mul_le_mul_of_nonneg_left (H.moment (min i j))
      (exp_pos (scaleSum r (fun _ => 1) (level b (min i j)))).le
    apply mul_le_mul_of_nonneg_left _ (by unfold levelWeight; positivity)
    apply mul_le_mul_of_nonneg_left _ (by unfold levelWeight; positivity)
    exact h.trans (mul_le_mul_of_nonneg_right (H.upper _) (by unfold level; positivity))
  · have he (i : Fin m) : levelWeight i ^ 2 * f i = D ^ 2 * b * A := by
      unfold levelWeight f level
      field_simp
    simp_rw [he]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)

private lemma missing_cost (H : LevelBounds r m b A D) :
    let w := scaleWeight r (level b : Fin m → ℝ) levelWeight true
    (∑ t, w t * scaleCost r (level b) true t) ≤
      2 * D * (2 : ℝ) ^ m * b * ∑ t, w t := by
  intro w
  have hb := H.pos
  have hd : 0 < D := by linarith [H.const]
  have h (i : Fin m) : scaleSum r (fun i => log (r i)) (level b i) ≤ D * (2 ^ m * b) := by
    refine (H.moment i).trans ?_
    unfold level
    gcongr
    · norm_num
    · exact i.isLt.le
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [mul_comm (w t)]
  apply mul_le_mul_of_nonneg_right _ (by unfold w scaleWeight levelWeight; positivity)
  simp only [scaleCost, scalePair, ite_true]
  linarith [h t.1, h t.2]

/-- Under `LevelBounds`, the cost of a mixture with one missing root is at most
one eighth of its mass times `log R` if the total bound on the first moments,
`4 k m D² b + 2 D 2ᵐ b`, is at most `log R / 8`. -/
public theorem level_cost_le (H : LevelBounds r m b A D) {k R : ℕ} (j : Fin k)
    (hR : k * (4 * m * D ^ 2 * b) + 2 * D * (2 : ℝ) ^ m * b ≤ log R / 8) :
    let a := scaleCoeff (k := k) (levelWeight (m := m))
    let U := active r (level b : Fin m → ℝ) (k := k)
    mixCost r a U {j} ≤ mixMass r a U {j} * log R / 8 := by
  intro a U
  let X := 4 * m * D ^ 2 * b
  let Y := 2 * D * (2 : ℝ) ^ m * b
  have hb := H.pos
  let d (i : Fin k) := X + if i = j then Y else 0
  have hd : ∑ i, d i ≤ log R / 8 := by
    simpa [d, sum_add_distrib, X, Y] using hR
  have hw (i : Fin m) : 0 ≤ levelWeight i := by unfold levelWeight; positivity
  refine (mixCost_le r (level b) levelWeight {j} hw d ?_).trans ?_
  · intro i
    by_cases hi : i = j
    · simpa [hi, d] using (show
        (∑ t, scaleWeight r (level b : Fin m → ℝ) levelWeight true t *
          scaleCost r (level b) true t) ≤
          (X + Y) * ∑ t, scaleWeight r (level b : Fin m → ℝ) levelWeight true t from
        (missing_cost H).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by unfold X; positivity)) (by
            unfold scaleWeight levelWeight; positivity)))
    · simpa [hi, d, X] using ordinary_cost H
  · rw [mul_div_assoc, mul_comm (mixMass ..)]
    apply mul_le_mul_of_nonneg_right hd
    rw [mixMass_eq_prod]
    unfold scaleWeight levelWeight
    positivity

end

end MathlibExt.NumberTheory.GapCover
