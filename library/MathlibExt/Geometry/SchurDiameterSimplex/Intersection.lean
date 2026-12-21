/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Pairwise
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intersections of diameter simplices

Use `1 - dist x y ^ 2` as a slack: it is nonnegative on a set of diameter one,
and vanishes on distinct vertices of each unit simplex. Relative to a simplex of
`d` points the slacks give barycentric coordinates after subtracting their mean
excess over a total of one. Only one normal coordinate remains.
-/

open Finset
open scoped RealInnerProductSpace

namespace EuclideanGeometry.DiameterSimplex

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private def slack (x y : E) : ℝ := 1 - dist x y ^ 2

private lemma slack_self (x : E) : slack x x = 1 := by simp [slack]

private lemma slack_zero {x y : E} (h : dist x y = 1) : slack x y = 0 := by simp [slack, h]

private lemma slack_nonneg {x y : E} (h : dist x y ≤ 1) : 0 ≤ slack x y := by
  unfold slack
  nlinarith [dist_nonneg (x := x) (y := y)]

private lemma slack_lt_one {x y : E} (h : x ≠ y) : slack x y < 1 := by
  exact sub_lt_self 1 (sq_pos_of_ne_zero (dist_ne_zero.mpr h))

private lemma slack_sum {ι : Type*} (s : Finset ι) (p : ι → E) (w : ι → ℝ) (y : E) :
    ∑ i ∈ s, w i * slack (p i) y =
      (∑ i ∈ s, w i) * (1 - ‖y‖ ^ 2) - (∑ i ∈ s, w i * ‖p i‖ ^ 2) +
        2 * ⟪∑ i ∈ s, w i • p i, y⟫ := by
  simp only [sum_inner, real_inner_smul_left, sum_mul, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [slack, dist_eq_norm, norm_sub_sq_real]
  ring

variable {A B : Finset (EuclideanSpace ℝ (Fin d))}

private lemma independent (hA : (A : Set E).Pairwise fun x y => dist x y = 1) :
    AffineIndependent (V := E) (P := E) ℝ (fun i : A => (i : E)) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw h
  rw [weightedVSub_eq_linear_combination _ hw] at h
  have hc (j : A) : w j = -(∑ i : A, w i * ‖(i : E)‖ ^ 2) := by
    have e := slack_sum univ (fun i : A => (i : E)) w j
    rw [sum_eq_single_of_mem j (mem_univ _) (by
      intro i _ hij
      rw [slack_zero (hA i.prop j.prop (Subtype.coe_injective.ne hij)), mul_zero])] at e
    simpa only [slack_self, mul_one, hw, h, inner_zero_left, zero_mul, zero_sub,
      mul_zero, add_zero] using e
  intro j
  have : Nonempty A := ⟨j⟩
  have e : ∑ _i : A, w j = 0 := (sum_congr rfl fun i _ => (hc j).trans (hc i).symm).trans hw
  rw [sum_const, card_univ, nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private def excess (A : Finset E) (x : E) : ℝ := (∑ i ∈ A, slack x i) - 1

/-- Splitting the slack into its tangential and normal contributions. -/
private lemma height_formula (hd : 0 < d) (hc : A.card = d)
    (hA : (A : Set E).Pairwise fun x y => dist x y = 1) :
    ∃ h : E → ℝ, ∀ x y : E, (d : ℝ) * slack x y =
      d * (∑ i ∈ A, slack x i * slack y i) + h x * h y - excess A x * excess A y := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let V := vectorSpan (V := E) (P := E) ℝ (A : Set E)
  have : Nonempty A := (card_pos.mp (hc.symm ▸ hd : 0 < A.card)).to_subtype
  have hv : Module.finrank ℝ V + 1 = d := by
    have e := (independent hA).finrank_vectorSpan_add_one
    have hr : Set.range (fun i : A => (i : E)) = (A : Set E) := by ext; simp
    rwa [hr, Fintype.card_coe, hc] at e
  have hn : Module.finrank ℝ Vᗮ = Module.finrank ℝ ℝ := by
    have e := V.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at e
    rw [Module.finrank_self]
    omega
  let f := (stdOrthonormalBasis ℝ Vᗮ).equiv (stdOrthonormalBasis ℝ ℝ) (finCongr hn)
  let w (x i : E) := slack x i - excess A x / d
  let r (x : E) := x - ∑ i ∈ A, w x i • i
  let c (x : E) := (∑ i ∈ A, w x i * ‖i‖ ^ 2) - ‖x‖ ^ 2
  have hw (x : E) : ∑ i ∈ A, w x i = 1 := by
    simp only [w, sum_sub_distrib, sum_const, nsmul_eq_mul, hc, excess]
    field_simp
    ring
  have hr (x y : E) : 2 * ⟪r x, y⟫ = slack x y - (∑ i ∈ A, w x i * slack i y) - c x := by
    rw [slack_sum A (fun i => i) (w x), hw]
    simp only [r, c, inner_sub_left, slack, dist_eq_norm, norm_sub_sq_real]
    ring
  have hi (x : E) (i : E) (h : i ∈ A) : 2 * ⟪r x, i⟫ = excess A x / d - c x := by
    rw [hr, sum_eq_single_of_mem i h (by
      intro j hj hji
      rw [slack_zero (hA hj h hji), mul_zero]), slack_self, mul_one]
    simp [w]
  have hm (x : E) : r x ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [real_inner_comm]
    unfold V at hz
    rw [vectorSpan_def] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, hi', j, hj, rfl⟩ := Set.mem_vsub.mp hz
      rw [vsub_eq_sub, inner_sub_right]
      linarith only [hi x i hi', hi x j hj]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul a b _ hb => rw [real_inner_smul_right, hb, mul_zero]
  let u (x : E) : Vᗮ := ⟨r x, hm x⟩
  refine ⟨fun x => √(2 * d : ℝ) * f (u x), ?_⟩
  intro x y
  have hf : f (u x) * f (u y) = ⟪r x, r y⟫ := by
    rw [← Real.inner_apply, f.inner_map_map]
    rfl
  have hy : 2 * ⟪r x, r y⟫ = 2 * ⟪r x, y⟫ - (excess A x / d - c x) := by
    change 2 * ⟪r x, y - ∑ i ∈ A, w y i • i⟫ = _
    rw [inner_sub_right, mul_sub, inner_sum, mul_sum]
    congr 1
    conv_rhs => rw [← one_mul (excess A x / d - c x), ← hw y, sum_mul]
    apply sum_congr rfl
    intro i h
    rw [real_inner_smul_right, mul_left_comm, hi x i h]
  have hs : ∑ i ∈ A, w x i * slack i y = (∑ i ∈ A, slack x i * slack y i) -
      excess A x / d * (excess A y + 1) := by
    have he : excess A y + 1 = ∑ i ∈ A, slack y i := sub_add_cancel _ _
    rw [he, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [w, sub_mul, slack, dist_comm i y]
  rw [hr x y, hs] at hy
  field_simp at hy
  dsimp only
  rw [mul_mul_mul_comm (Real.sqrt _) _ _ _, ← sq, Real.sq_sqrt (by positivity), hf]
  linarith only [hy]

private lemma sum_slack (A B : Finset E) :
    (∑ x ∈ A, ∑ y ∈ B, slack x y) = (A.card : ℝ) * B.card -
      B.card * (∑ x ∈ A, ‖x‖ ^ 2) - A.card * (∑ y ∈ B, ‖y‖ ^ 2) +
      2 * ⟪∑ x ∈ A, x, ∑ y ∈ B, y⟫ := by
  rw [sum_inner]
  simp only [slack, dist_eq_norm, norm_sub_sq_real, sum_sub_distrib, sum_add_distrib,
    sum_const, nsmul_eq_mul, inner_sum, ← mul_sum]
  ring

private lemma sum_excess_nonpos (hc : A.card = B.card)
    (hA : (A : Set E).Pairwise fun x y => dist x y = 1)
    (hB : (B : Set E).Pairwise fun x y => dist x y = 1) :
    ∑ x ∈ B, excess A x ≤ 0 := by
  classical
  have diag {S : Finset E} (hS : (S : Set E).Pairwise fun x y => dist x y = 1) :
      (∑ x ∈ S, ∑ y ∈ S, slack x y) = (S.card : ℝ) := by
    calc
      _ = ∑ _x ∈ S, (1 : ℝ) := by
        apply sum_congr rfl
        intro x hx
        rw [sum_eq_single_of_mem x hx (fun y hy hyx => slack_zero (hS hx hy hyx.symm)), slack_self]
      _ = _ := by simp
  have ha := diag hA
  have hb := diag hB
  rw [sum_slack, hc, real_inner_self_eq_norm_sq] at ha
  rw [sum_slack, real_inner_self_eq_norm_sq] at hb
  simp only [excess, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_slack, hc]
  have hn := sq_nonneg ‖(∑ x ∈ B, x) - (∑ x ∈ A, x)‖
  rw [norm_sub_sq_real] at hn
  linarith

/- Cap the normalized rows at one. Each still has mass at least two: deleting
any one coordinate leaves mass at least one. -/
private lemma capped_sum {α : Type*} (s : Finset α) (f : α → ℝ) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i < 1)
    (hs : ∑ i ∈ s, f i = 1 + a) : 2 ≤ ∑ i ∈ s, min (f i / a) 1 := by
  classical
  have hn (i) (hi : i ∈ s) : 0 ≤ min (f i / a) 1 :=
    le_min (div_nonneg (hf i hi).1 ha.le) zero_le_one
  by_cases h : ∃ i ∈ s, a ≤ f i
  · obtain ⟨i, hi, hia⟩ := h
    rw [← add_sum_erase _ _ hi, min_eq_right ((one_le_div ha).mpr hia)]
    suffices 1 ≤ ∑ j ∈ s.erase i, min (f j / a) 1 by linarith
    by_cases h' : ∃ j ∈ s.erase i, a ≤ f j
    · obtain ⟨j, hj, hja⟩ := h'
      exact (le_min ((one_le_div ha).mpr hja) le_rfl).trans
        (single_le_sum (fun k hk => hn k (mem_of_mem_erase hk)) hj)
    push Not at h'
    rw [sum_congr rfl (fun j hj => min_eq_left ((div_le_one ha).mpr (h' j hj).le)),
      ← sum_div, one_le_div ha]
    linarith [add_sum_erase s f hi, (hf i hi).2]
  push Not at h
  rw [sum_congr rfl (fun j hj => min_eq_left ((div_le_one ha).mpr (h j hj).le)),
    ← sum_div, hs, le_div_iff₀ ha]
  linarith

/- `k - 1` rows of mass at least two in `k` columns must overlap. Sum the
pointwise inequality `3t - 9/4 ≤ t²` for the column totals `t`. -/
private lemma packing {α : Type*} (X Y : Finset α) (f : α → α → ℝ)
    (hc : X.card + 1 = Y.card) (hk : 3 ≤ Y.card) (hd : Y.card ≤ d)
    (hf : ∀ i ∈ X, ∀ j ∈ Y, 0 ≤ f i j ∧ f i j ≤ 1)
    (hr : ∀ i ∈ X, 2 ≤ ∑ j ∈ Y, f i j)
    (hp : ∀ i ∈ X, ∀ k ∈ X, i ≠ k → (d : ℝ) * (∑ j ∈ Y, f i j * f k j) ≤ 1) : False := by
  classical
  let t (j : α) := ∑ i ∈ X, f i j
  have hX : (X.card : ℝ) + 1 = Y.card := by exact_mod_cast hc
  have hY : (3 : ℝ) ≤ Y.card := by exact_mod_cast hk
  have hD : (Y.card : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < d := by linarith
  have low : 2 * X.card ≤ ∑ j ∈ Y, t j := by
    unfold t
    rw [sum_comm]
    simpa [nsmul_eq_mul, mul_comm] using sum_le_sum hr
  have col : 3 * (∑ j ∈ Y, t j) - Y.card * (9 / 4 : ℝ) ≤ ∑ j ∈ Y, t j ^ 2 := by
    have h := sum_le_sum (s := Y) (fun j _ => show 3 * t j - 9 / 4 ≤ t j ^ 2 by
      nlinarith [sq_nonneg (t j - 3 / 2)])
    simpa only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] using h
  have row (i) (hi : i ∈ X) :
      (d : ℝ) * (∑ j ∈ Y, f i j * t j) ≤ d * (∑ j ∈ Y, f i j) + (X.card - 1 : ℝ) := by
    simp only [t, mul_sum]
    rw [sum_comm, ← add_sum_erase X _ hi]
    apply add_le_add
    · exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (hf i hi j hj).1 (hf i hi j hj).2) hpos.le
    · have h := sum_le_sum (s := X.erase i) (fun k hk => hp i hi k (mem_of_mem_erase hk)
        (ne_of_mem_erase hk).symm)
      simpa only [mul_sum, sum_const, nsmul_eq_mul, card_erase_of_mem hi,
        Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one, mul_one] using h
  have up := sum_le_sum row
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm, sum_comm (s := X) (t := Y),
    sum_const, nsmul_eq_mul] at up
  simp only [← sum_mul, show ∀ j, (∑ i ∈ X, f i j) = t j from fun _ => rfl, ← sq] at up
  have cmp : (X.card : ℝ) * (X.card - 1) ≤ d * (X.card - 1 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have : 2 * (∑ j ∈ Y, t j) - Y.card * (9 / 4 : ℝ) ≤ X.card - 1 := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [up, cmp, mul_le_mul_of_nonneg_left col hpos.le]
  linarith

private lemma abs_mul_lt {a b x y : ℝ} (h : |a| < |x|) (k : |b| < |y|) :
    a * b < |x * y| := by
  apply (le_abs_self _).trans_lt
  rw [abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left k.le (abs_nonneg a)).trans_lt
    (mul_lt_mul_of_pos_right h ((abs_nonneg _).trans_lt k))

/- All but one row must have positive excess, and the heights of those
rows have the same sign. -/
private lemma split_rows {α : Type*} (X : Finset α) (a h : α → ℝ) (hk : 3 ≤ X.card)
    (hs : ∑ i ∈ X, a i ≤ 0)
    (hd : ∀ i ∈ X, a i ≤ 0 → |a i| < |h i|)
    (hp : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → h i * h j ≤ a i * a j) :
    ∃ z ∈ X, ∀ i ∈ X, i ≠ z → 0 < a i ∧ h z * h i < 0 := by
  classical
  have aux (i) (hi : i ∈ X) (hai : a i ≤ 0) (j) (hj : j ∈ X) (hij : i ≠ j) :
      h i * h j ≤ 0 ∧ (a i < 0 ∨ a j ≤ 0 → h i * h j < 0) := by
    have hh := hp i hi j hj hij
    rcases le_or_gt (a j) 0 with hj' | hj'
    · have hn : h i * h j < 0 := by
        by_contra! he
        have ht := abs_mul_lt (hd i hi hai) (hd j hj hj')
        rw [abs_of_nonneg he] at ht
        exact ht.not_ge hh
      exact ⟨hn.le, fun _ => hn⟩
    · exact ⟨hh.trans (mul_nonpos_of_nonpos_of_nonneg hai hj'.le), fun e =>
        hh.trans_lt (mul_neg_of_neg_of_pos (e.resolve_right hj'.not_ge) hj')⟩
  obtain ⟨z, hz, hmin⟩ := exists_min_image X a (card_pos.mp (by omega))
  have hz' : a z ≤ 0 := by
    by_contra! h
    exact hs.not_gt (sum_pos (fun i hi => h.trans_le (hmin i hi)) ⟨z, hz⟩)
  have hn (i) (hi : i ∈ X) (hi' : i ≠ z) : h z * h i < 0 := by
    apply (aux z hz hz' i hi hi'.symm).2
    by_contra! e
    exact hs.not_gt (sum_pos' (fun j hj => e.1.trans (hmin j hj)) ⟨i, hi, e.2⟩)
  refine ⟨z, hz, fun i hi hi' => ⟨?_, hn i hi hi'⟩⟩
  by_contra! hai
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < ((X.erase z).erase i).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hi', hi⟩), card_erase_of_mem hz]; omega)
  obtain ⟨hji, hj⟩ := mem_erase.mp hj
  obtain ⟨hjz, hj⟩ := mem_erase.mp hj
  have ht := mul_pos_of_neg_of_neg (hn i hi hi') (hn j hj hjz)
  rw [mul_mul_mul_comm, ← sq] at ht
  exact ht.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (aux i hi hai j hj hji.symm).1)

private lemma large_height {x : E} {t : ℝ} (hd : (0 : ℝ) < d)
    (hx : ∀ i ∈ A, 0 ≤ slack x i ∧ slack x i < 1) (he : excess A x ≤ 0)
    (ht : (d : ℝ) * slack x x = d * (∑ i ∈ A, slack x i * slack x i) +
      t * t - excess A x * excess A x) : |excess A x| < |t| := by
  have hs : ∑ i ∈ A, slack x i * slack x i < 1 := by
    by_cases h : ∃ i ∈ A, 0 < slack x i
    · have hle : ∑ i ∈ A, slack x i ≤ 1 := sub_nonpos.mp he
      refine lt_of_lt_of_le (sum_lt_sum (fun i hi =>
        mul_le_of_le_one_right (hx i hi).1 (hx i hi).2.le) ?_) hle
      obtain ⟨i, hi, h⟩ := h
      exact ⟨i, hi, mul_lt_of_lt_one_right h (hx i hi).2⟩
    push Not at h
    rw [sum_eq_zero (fun i hi => by rw [le_antisymm (h i hi) (hx i hi).1, zero_mul])]
    exact zero_lt_one
  rw [slack_self] at ht
  apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg t)
  rw [sq_abs, sq_abs]
  nlinarith only [ht, mul_lt_mul_of_pos_left hs hd]

/-- Two unit simplices on `d` vertices in a set of diameter at most one in `ℝ^d`
share all but at most two vertices. -/
public theorem card_sdiff_le_two (hA : (A : Set E).Pairwise fun x y => dist x y = 1)
    (hB : (B : Set E).Pairwise fun x y => dist x y = 1) (ha : A.card = d) (hb : B.card = d)
    (hab : ∀ x ∈ B, ∀ y ∈ A, dist x y ≤ 1) : (B \ A).card ≤ 2 := by
  classical
  by_contra! hk
  let X := B \ A
  let Y := A \ B
  have hx : 3 ≤ X.card := hk
  have hxy : X.card = Y.card := by
    have h := card_sdiff_add_card_inter A B
    rw [inter_comm] at h
    unfold X Y
    have := card_sdiff_add_card_inter B A
    omega
  have hy : Y.card ≤ d := (card_le_card sdiff_subset).trans ha.le
  have hd : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨h, hh⟩ := height_formula hd ha hA
  have hXA (x) (hX : x ∈ X) (i) (hi : i ∈ A) : 0 ≤ slack x i ∧ slack x i < 1 := by
    obtain ⟨hxb, hxa⟩ := mem_sdiff.mp hX
    exact ⟨slack_nonneg (hab x hxb i hi), slack_lt_one (ne_of_mem_of_not_mem hi hxa).symm⟩
  have cut (x) (hX : x ∈ X) (i) (hi : i ∈ A) (hi' : i ∉ Y) : slack x i = 0 := by
    have hib : i ∈ B := by by_contra e; exact hi' (mem_sdiff.mpr ⟨hi, e⟩)
    exact slack_zero (hB (mem_sdiff.mp hX).1 hib
      (ne_of_mem_of_not_mem hi (mem_sdiff.mp hX).2).symm)
  have hs : ∑ i ∈ X, excess A i ≤ 0 := by
    refine le_trans (le_of_eq (sum_subset (show X ⊆ B from sdiff_subset) ?_))
      (sum_excess_nonpos (ha.trans hb.symm) hA hB)
    intro x hxb hx'
    have hxa : x ∈ A := by by_contra e; exact hx' (mem_sdiff.mpr ⟨hxb, e⟩)
    rw [excess, sum_eq_single_of_mem x hxa (fun i hi hix => slack_zero (hA hxa hi hix.symm)),
      slack_self, sub_self]
  have hp (x) (hi : x ∈ X) (y) (hj : y ∈ X) (hij : x ≠ y) :
      d * (∑ i ∈ A, slack x i * slack y i) + h x * h y = excess A x * excess A y := by
    have e := hh x y
    rw [slack_zero (hB (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hij), mul_zero] at e
    exact sub_eq_zero.mp e.symm
  obtain ⟨z, hz, hz'⟩ := split_rows X (excess A) h hx hs
    (fun i hi he => large_height hd' (hXA i hi) he (hh i i)) (by
      intro i hi j hj hij
      rw [← hp i hi j hj hij]
      exact le_add_of_nonneg_left (mul_nonneg hd'.le (sum_nonneg (fun k hk =>
        mul_nonneg (hXA i hi k hk).1 (hXA j hj k hk).1))))
  have pos (x) (hX : x ∈ X.erase z) : 0 < excess A x :=
    (hz' x (mem_of_mem_erase hX) (ne_of_mem_erase hX)).1
  let f (x i : E) := min (slack x i / excess A x) 1
  have hf (x) (hX : x ∈ X.erase z) (i) (hi : i ∈ Y) : 0 ≤ f x i ∧ f x i ≤ 1 :=
    ⟨le_min (div_nonneg (hXA x (mem_of_mem_erase hX) i (mem_sdiff.mp hi).1).1 (pos x hX).le)
      zero_le_one, min_le_right _ _⟩
  refine packing (X.erase z) Y f (by rw [card_erase_of_mem hz]; omega) (by omega) hy hf ?_ ?_
  · intro x hX
    have hz1 : -1 ≤ excess A z := by
      unfold excess
      linarith [sum_nonneg (s := A) (fun i hi => (hXA z hz i hi).1)]
    have he : excess A x ≤ 1 := by
      have he' := single_le_sum (fun i hi => (pos i hi).le) hX
      rw [← add_sum_erase _ _ hz] at hs
      linarith
    refine capped_sum Y (slack x) (pos x hX) he
      (fun i hi => hXA x (mem_of_mem_erase hX) i (mem_sdiff.mp hi).1) ?_
    rw [sum_subset (show Y ⊆ A from sdiff_subset) (cut x (mem_of_mem_erase hX)), excess]
    ring
  · intro x hx' y hy' hne
    obtain ⟨hxz, hxi⟩ := mem_erase.mp hx'
    obtain ⟨hyz, hyi⟩ := mem_erase.mp hy'
    have e := mul_pos_of_neg_of_neg (hz' x hxi hxz).2 (hz' y hyi hyz).2
    rw [mul_mul_mul_comm, ← sq] at e
    have hpos := pos_of_mul_pos_right e (sq_nonneg _)
    have hle : (d : ℝ) * (∑ i ∈ Y, slack x i * slack y i) ≤ excess A x * excess A y := by
      rw [sum_subset (show Y ⊆ A from sdiff_subset) (by
        intro i hi hi'; rw [cut x hxi i hi hi', zero_mul]), ← hp x hxi y hyi hne]
      exact le_add_of_nonneg_right hpos.le
    calc
      _ ≤ d * ∑ i ∈ Y, (slack x i / excess A x) * (slack y i / excess A y) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) hd'.le
        exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (hf y hy' i hi).1
          ((hf x hx' i hi).1.trans (min_le_left _ _))
      _ ≤ 1 := by
        simp_rw [div_mul_div_comm]
        rw [← sum_div, ← mul_div_assoc, div_le_one (mul_pos (pos x hx') (pos y hy'))]
        exact hle

/- If all distances are at most one, replacements for different vertices lie on
the same side of the original simplex and cannot be a unit apart. -/
private lemma same_side {x y i j : E} (hd : (0 : ℝ) < d) (hi : i ∈ A) (hj : j ∈ A)
    (hij : i ≠ j) (hx : x ∉ A) (hy : y ∉ A)
    (hx' : ∀ k ∈ A, k ≠ i → dist x k = 1) (hy' : ∀ k ∈ A, k ≠ j → dist y k = 1)
    (hxi : dist x i ≤ 1) (hyj : dist y j ≤ 1) (hxy : dist x y ≤ 1) (h : E → ℝ)
    (hh : ∀ u v, (d : ℝ) * slack u v = d * (∑ k ∈ A, slack u k * slack v k) +
      h u * h v - excess A u * excess A v) : 0 < h x * h y ∧ dist x y ≠ 1 := by
  have he {u k : E} (hu : u ∉ A) (hk : k ∈ A) (hu' : ∀ l ∈ A, l ≠ k → dist u l = 1)
      (huk : dist u k ≤ 1) : excess A u < 0 ∧ |excess A u| < |h u| := by
    have he : excess A u < 0 := by
      rw [excess, sum_eq_single_of_mem k hk (fun l hl hlk => slack_zero (hu' l hl hlk))]
      exact sub_neg.mpr (slack_lt_one (ne_of_mem_of_not_mem hk hu).symm)
    refine ⟨he, large_height hd ?_ he.le (hh u u)⟩
    intro l hl
    refine ⟨slack_nonneg ?_, slack_lt_one (ne_of_mem_of_not_mem hl hu).symm⟩
    by_cases e : l = k
    · exact e.symm ▸ huk
    · exact (hu' l hl e).le
  obtain ⟨ex, ax⟩ := he hx hi hx' hxi
  obtain ⟨ey, ay⟩ := he hy hj hy' hyj
  have e := hh x y
  rw [sum_eq_zero (by
    intro k hk
    by_cases hki : k = i
    · rw [hki, slack_zero (hy' i hi hij), mul_zero]
    · rw [slack_zero (hx' k hk hki), zero_mul]), mul_zero, zero_add] at e
  have hp : 0 < h x * h y := by
    linarith only [e, mul_nonneg hd.le (slack_nonneg hxy), mul_pos_of_neg_of_neg ex ey]
  refine ⟨hp, fun h1 => ?_⟩
  have ht := abs_mul_lt ax ay
  rw [abs_of_pos hp] at ht
  rw [slack_zero h1, mul_zero] at e
  exact ht.ne (sub_eq_zero.mp e.symm).symm

/-- Let `i` and `j` be distinct vertices of a unit simplex `A` on `d` vertices in `ℝ^d`.
Suppose `x` and `y` are not vertices of `A` and are at unit distance from every vertex except
possibly `i` and `j`, respectively. If `dist x i ≤ 1` and `dist y j ≤ 1`, then `dist x y ≠ 1`.
No upper bound on `dist x y` is assumed. -/
public theorem dist_ne_one_of_replacements {x y i j : E} (hc : A.card = d)
    (hA : (A : Set E).Pairwise fun u v => dist u v = 1) (hi : i ∈ A) (hj : j ∈ A)
    (hij : i ≠ j) (hx : x ∉ A) (hy : y ∉ A)
    (hx' : ∀ k ∈ A, k ≠ i → dist x k = 1) (hy' : ∀ k ∈ A, k ≠ j → dist y k = 1)
    (hxi : dist x i ≤ 1) (hyj : dist y j ≤ 1) : dist x y ≠ 1 := by
  have hd : 0 < d := hc ▸ card_pos.mpr ⟨i, hi⟩
  obtain ⟨h, hh⟩ := height_formula hd hc hA
  intro hxy
  exact (same_side (by positivity) hi hj hij hx hy hx' hy' hxi hyj hxy.le h hh).2 hxy

private lemma slack_increases {D a b c u v : ℝ} (hd : 1 ≤ D) (ha : 0 ≤ a) (hb : b < 1)
    (hab : a ≤ b) (hu : D = D * (a * a) + u * u - (a - 1) * (a - 1))
    (hv : D = D * (b * b) + v * v - (b - 1) * (b - 1)) (hp : 0 < u * v)
    (hc : D * c = D * (a * b) + u * v - (a - 1) * (b - 1)) : a < c := by
  have hd' : 0 < D := by linarith
  have hl : v * v ≤ u * u := by
    have hsq := mul_le_mul_of_nonneg_left (show a * a ≤ b * b by nlinarith) hd'.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hb.le)]
  have hle : v * v ≤ u * v := by
    apply le_of_sq_le_sq _ hp.le
    nlinarith only [mul_le_mul_of_nonneg_right hl (mul_self_nonneg v)]
  apply lt_of_mul_lt_mul_left _ hd'.le
  have ht : 0 < (1 - b) * (D + (D - 1) * (b - a)) :=
    mul_pos (by linarith) (add_pos_of_pos_of_nonneg hd'
      (mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hab)))
  linarith only [ht, hc, hle, hv]

/-- Suppose `x` and `y` both replace `i` in a unit simplex on `d` vertices in `ℝ^d`.
If their distance is largest among `x, y, i`, then no `z` can replace another vertex
while keeping all distances at most one. -/
public theorem no_replacement_of_longest {x y z i j : E} (hc : A.card = d)
    (hA : (A : Set E).Pairwise fun u v => dist u v = 1) (hi : i ∈ A) (hj : j ∈ A)
    (hij : i ≠ j) (hx : x ∉ A) (hy : y ∉ A) (hz : z ∉ A)
    (hx' : ∀ k ∈ A, k ≠ i → dist x k = 1) (hy' : ∀ k ∈ A, k ≠ i → dist y k = 1)
    (hz' : ∀ k ∈ A, k ≠ j → dist z k = 1)
    (hxi : dist x i ≤ dist x y) (hyi : dist y i ≤ dist x y) (hxy : dist x y ≤ 1)
    (hzj : dist z j ≤ 1) (hxz : dist x z ≤ 1) (hyz : dist y z ≤ 1) : False := by
  have hd : 0 < d := hc ▸ card_pos.mpr ⟨i, hi⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨h, hh⟩ := height_formula hd hc hA
  have hp := (same_side (by positivity) hi hj hij hx hz hx' hz' (hxi.trans hxy) hzj hxz h hh).1
  have hq := (same_side (by positivity) hi hj hij hy hz hy' hz' (hyi.trans hxy) hzj hyz h hh).1
  have hpq := mul_pos hp hq
  rw [mul_mul_mul_comm] at hpq
  have huv := pos_of_mul_pos_left hpq (mul_self_nonneg _)
  have e {u v : E} (hu : ∀ k ∈ A, k ≠ i → dist u k = 1)
      (hv : ∀ k ∈ A, k ≠ i → dist v k = 1) :
      d * slack u v = d * (slack u i * slack v i) + h u * h v -
        (slack u i - 1) * (slack v i - 1) := by
    rw [hh, sum_eq_single_of_mem i hi (fun k hk hki => by rw [slack_zero (hu k hk hki), zero_mul]),
      excess, excess, sum_eq_single_of_mem i hi (fun k hk hki => slack_zero (hu k hk hki)),
      sum_eq_single_of_mem i hi (fun k hk hki => slack_zero (hv k hk hki))]
  have ex := e hx' hx'
  have ey := e hy' hy'
  rw [slack_self, mul_one] at ex ey
  rcases le_total (slack x i) (slack y i) with hle | hle
  · have hlt := slack_increases hd' (slack_nonneg (hxi.trans hxy))
      (slack_lt_one (ne_of_mem_of_not_mem hi hy).symm) hle ex ey huv (e hx' hy')
    unfold slack at hlt
    nlinarith [dist_nonneg (x := x) (y := i)]
  · have hlt := slack_increases hd' (slack_nonneg (hyi.trans hxy))
      (slack_lt_one (ne_of_mem_of_not_mem hi hx).symm) hle ey ex (by rwa [mul_comm]) (e hy' hx')
    rw [slack, slack, dist_comm y x] at hlt
    nlinarith [dist_nonneg (x := y) (y := i)]

/-- For `0 < d`, at most one point of a set of diameter at most one can complete a given
unit simplex on `d` vertices to a unit simplex on `d + 1` vertices in `ℝ^d`. -/
public theorem completion_unique {x y : E} (hd : 0 < d) (hc : A.card = d)
    (hA : (A : Set E).Pairwise fun u v => dist u v = 1)
    (hx : ∀ i ∈ A, dist x i = 1) (hy : ∀ i ∈ A, dist y i = 1) (hxy : dist x y ≤ 1) : x = y := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨h, hh⟩ := height_formula hd hc hA
  have e {u v : E} (hu : ∀ i ∈ A, dist u i = 1) (hv : ∀ i ∈ A, dist v i = 1) :
      d * slack u v = h u * h v - 1 := by
    rw [hh, sum_eq_zero (fun k hk => by rw [slack_zero (hu k hk), zero_mul]), excess, excess,
      sum_eq_zero (fun k hk => slack_zero (hu k hk)),
      sum_eq_zero (fun k hk => slack_zero (hv k hk))]
    ring
  have ex := e hx hx
  have ey := e hy hy
  rw [slack_self, mul_one] at ex ey
  have ep := e hx hy
  have hp : 0 < h x * h y := by linarith [mul_nonneg hd'.le (slack_nonneg hxy)]
  have hsq : (h x * h y) ^ 2 = ((d : ℝ) + 1) ^ 2 := by
    rw [mul_pow, sq (h x), sq (h y), show h x * h x = d + (1 : ℝ) by linarith,
      show h y * h y = d + (1 : ℝ) by linarith, sq]
  have he := (sq_eq_sq₀ hp.le (by positivity)).mp hsq
  have : slack x y = 1 := mul_left_cancel₀ hd'.ne' (by linarith)
  rw [slack] at this
  exact dist_eq_zero.mp (by nlinarith)

end

end EuclideanGeometry.DiameterSimplex
