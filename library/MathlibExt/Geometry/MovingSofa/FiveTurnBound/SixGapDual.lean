/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A dual bound for six gaps

Starting at the left endpoint of a closed interval, take running maxima
of five arbitrary real positions, clipped at the right endpoint. The six
resulting gaps, possibly of length zero, admit splits for which moving the
first pieces right and the second pieces left costs at most `237/100`.

The coefficients come from five rational rotations of a unit corridor.
The matrix of costs for pairs of pieces is upper triangular. Solve the dual
system backwards on each of the 64 possible supports and check the resulting
rational certificates by kernel reduction.
-/

namespace MovingSofa.FiveTurnBound

/-- Slope of the rising line and vertical distance to its parallel lower
bound, indexed by the six gaps. The initial pair represents the horizontal
strip of height one. -/
@[expose] public def rising : Fin 6 → ℚ × ℚ :=
  ![(0, 1), (36/77, 85/77), (3/4, 5/4), (55/48, 73/48), (15/8, 17/8), (221/60, 229/60)]

/-- Slope magnitude of the falling line and vertical distance to its parallel
lower bound, indexed by the six gaps. The final pair represents the horizontal
strip of height one. -/
@[expose] public def falling : Fin 6 → ℚ × ℚ :=
  ![(77/36, 85/36), (4/3, 5/3), (48/55, 73/55), (8/15, 17/15), (60/221, 229/221), (0, 1)]

private def cost (i j : Fin 6) : ℚ :=
  if i ≤ j then (rising i).1 + (falling j).1 else 0

private def solveAt (s : Fin 6 → Bool) (i : Fin 6) (w : Fin 6 → ℚ) : Fin 6 → ℚ :=
  let r := ((rising i).2 - ∑ j, cost i j * w j) / cost i i
  Function.update w i (if s i then r else 0)

private def weights (s : Fin 6 → Bool) : Fin 6 → ℚ :=
  ([5, 4, 3, 2, 1, 0] : List (Fin 6)).foldl (fun z i => solveAt s i z) 0

private def valid (s : Fin 6 → Bool) (w : Fin 6 → ℚ) : Prop :=
  (∑ j, (falling j).2 * w j ≤ 237 / 100) ∧ ∀ i,
    0 ≤ w i ∧ (s i = false → w i = 0) ∧ (s i = true → (rising i).2 ≤ ∑ j, cost i j * w j)

private instance (s : Fin 6 → Bool) (w : Fin 6 → ℚ) : Decidable (valid s w) := by
  unfold valid
  infer_instance

set_option maxRecDepth 8000 in
private lemma everyMask : ∀ a b c d e f : Bool,
    let s := ![a, b, c, d, e, f]
    valid s (weights s) := by
  decide +kernel

private lemma certificate (x : Fin 6 → ℝ) :
    ∃ w : Fin 6 → ℝ, (∑ j, (falling j).2 * w j ≤ 237 / 100) ∧ ∀ i,
      0 ≤ w i ∧ (x i = 0 → w i = 0) ∧ (0 < x i → (rising i).2 ≤ ∑ j, (cost i j : ℝ) * w j) := by
  let s := fun i => decide (0 < x i)
  have h : valid s (weights s) := by
    have he : s = ![s 0, s 1, s 2, s 3, s 4, s 5] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact everyMask _ _ _ _ _ _
  refine ⟨fun j => ↑(weights s j), ?_, fun i => ⟨?_, ?_, ?_⟩⟩ <;> dsimp only
  · simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).2 h.1
  · exact_mod_cast (h.2 i).1
  · intro hi
    exact_mod_cast (h.2 i).2.1 (by simp [s, hi])
  · intro hi
    exact_mod_cast (h.2 i).2.2 (by simp [s, hi])

private lemma dual (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ j, 0 < x j → ∑ i, (cost i j : ℝ) * x i ≤ (falling j).2) :
    ∑ i, (rising i).2 * x i ≤ 237 / 100 := by
  obtain ⟨w, hb, hw⟩ := certificate x
  calc
    _ ≤ ∑ i, (∑ j, (cost i j : ℝ) * w j) * x i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases (hx i).eq_or_lt with h | h
      · simp [← h]
      exact mul_le_mul_of_nonneg_right ((hw i).2.2 h) (hx i)
    _ = ∑ j, (∑ i, (cost i j : ℝ) * x i) * w j := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
    _ ≤ ∑ j, (falling j).2 * w j := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases (hx j).eq_or_lt with h | h
      · simp [(hw j).2.1 h.symm]
      exact mul_le_mul_of_nonneg_right (hc j h) (hw j).1
    _ ≤ _ := hb

private lemma splitGap (g p k : ℝ) (hg : 0 ≤ g) (hk : 0 < k) :
    let x := min g (max 0 (p / k))
    0 ≤ x ∧ x ≤ g ∧ (0 < x → k * x ≤ p) ∧ (g - x) * (p - k * x) ≤ 0 := by
  dsimp
  by_cases hp : p ≤ 0
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hp hk.le), min_eq_right hg]
    simp [hg, mul_nonpos_of_nonneg_of_nonpos hg hp]
  have hpos : 0 < p / k := div_pos (lt_of_not_ge hp) hk
  rw [max_eq_right hpos.le]
  rcases le_total g (p / k) with h | h
  · rw [min_eq_left h]
    exact ⟨hg, le_rfl, fun _ => by rw [mul_comm]; exact (le_div_iff₀ hk).mp h, by simp⟩
  · rw [min_eq_right h, mul_div_cancel₀ _ hk.ne']
    exact ⟨hpos.le, h, fun _ => le_rfl, by simp⟩

-- Each column depends only on the choices in earlier gaps.
private noncomputable def pick (d : Fin 6 → ℝ) (j : Fin 6) : ℝ :=
  let p := (falling j).2 - ∑ i, if _h : i < j then (cost i j : ℝ) * pick d i else 0
  min (d j) (max 0 (p / cost j j))
termination_by j.val
decreasing_by exact _h

private lemma column (x : Fin 6 → ℝ) (j : Fin 6) :
    ∑ i, (cost i j : ℝ) * x i =
      (∑ i, if i < j then (cost i j : ℝ) * x i else 0) + cost j j * x j := by
  have hh (i : Fin 6) : (cost i j : ℝ) * x i =
      (if i < j then (cost i j : ℝ) * x i else 0) +
      (if i = j then (cost i j : ℝ) * x i else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h.not_ge, h.ne', h.not_gt, cost]
  rw [Finset.sum_congr rfl (fun i _ => hh i), Finset.sum_add_distrib]
  simp

private lemma pick_spec (d : Fin 6 → ℝ) (hd : ∀ j, 0 ≤ d j) (j : Fin 6) :
    let x := pick d
    let p := ∑ i, (cost i j : ℝ) * x i
    0 ≤ x j ∧ x j ≤ d j ∧ (0 < x j → p ≤ (falling j).2) ∧
      (d j - x j) * ((falling j).2 - p) ≤ 0 := by
  have hk : (0 : ℝ) < cost j j := by
    have h : ∀ i, 0 < cost i i := by decide +kernel
    exact_mod_cast h j
  let t := ∑ i, if i < j then (cost i j : ℝ) * pick d i else 0
  have h := splitGap (d j) ((falling j).2 - t) (cost j j) (hd j) hk
  have hp : pick d j = min (d j) (max 0 (((falling j).2 - t) / cost j j)) := by
    rw [pick]
    simp only [dite_eq_ite, t]
  dsimp only at h ⊢
  rw [← hp] at h
  rw [column, ← sub_sub]
  exact ⟨h.1, h.2.1, fun he => (le_sub_iff_add_le'.mp (h.2.2.1 he)), h.2.2.2⟩

-- A pair contributes its combined slope precisely when the first piece
-- crosses the second one in the reordering.
private lemma packing (x y a b u v : Fin 6 → ℝ) :
    (∑ i, x i * (a i - u i * ∑ j, if i ≤ j then y j else 0)) +
    (∑ j, y j * (b j - v j * ∑ i, if i ≤ j then x i else 0)) =
    (∑ i, a i * x i) + ∑ j, y j * (b j - ∑ i, (if i ≤ j then u i + v j else 0) * x i) := by
  have h (i : Fin 6) : x i * (a i - u i * ∑ j, if i ≤ j then y j else 0) =
      a i * x i - ∑ j, if i ≤ j then y j * (u i * x i) else 0 := by
    rw [mul_sub, ← mul_assoc, Finset.mul_sum, mul_comm (x i) (a i)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  rw [sub_add_eq_add_sub, add_sub_assoc]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub, mul_sub, sub_sub, sub_right_inj]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> ring

private lemma splitLengths (d : Fin 6 → ℝ) (hd : ∀ j, 0 ≤ d j) :
    ∃ x y : Fin 6 → ℝ, (∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ x i + y i = d i) ∧
      (∑ i, x i * ((rising i).2 - (rising i).1 * ∑ j, if i ≤ j then y j else 0)) +
      (∑ j, y j * ((falling j).2 - (falling j).1 * ∑ i, if i ≤ j then x i else 0)) ≤
        237 / 100 := by
  let x := pick d
  let y := fun i => d i - x i
  have h := pick_spec d hd
  refine ⟨x, y, fun i => ⟨(h i).1, sub_nonneg.mpr (h i).2.1, add_sub_cancel _ _⟩, ?_⟩
  have he (i j : Fin 6) : (cost i j : ℝ) =
      if i ≤ j then ((rising i).1 : ℝ) + (falling j).1 else 0 := by
    simp [cost, apply_ite Rat.cast]
  rw [packing x y (fun i => ↑(rising i).2) (fun j => ↑(falling j).2)
    (fun i => ↑(rising i).1) (fun j => ↑(falling j).1)]
  simp_rw [← he]
  refine add_le_of_le_of_nonpos
    (dual x (fun i => (h i).1) (fun j => (h j).2.2.1)) (Finset.sum_nonpos fun j _ => (h j).2.2.2)

private lemma cuts (l r : ℝ) (hlr : l ≤ r) (w : Fin 5 → ℝ) :
    ∃ c : Fin 7 → ℝ, c 0 = l ∧ c (Fin.last 6) = r ∧
      (∀ j : Fin 6, c j.castSucc ≤ c j.succ ∧ c j.succ ≤ r) ∧
      ∀ i : Fin 5, c i.succ.castSucc = min r (max (c i.castSucc.castSucc) (w i)) := by
  let next := fun a b : ℝ => min r (max a b)
  let c₁ := next l (w 0)
  let c₂ := next c₁ (w 1)
  let c₃ := next c₂ (w 2)
  let c₄ := next c₃ (w 3)
  let c₅ := next c₄ (w 4)
  have h (a b : ℝ) (ha : a ≤ r) : a ≤ next a b ∧ next a b ≤ r :=
    ⟨le_min ha (le_max_left _ _), min_le_left _ _⟩
  have h₁ := h l (w 0) hlr
  have h₂ := h c₁ (w 1) h₁.2
  have h₃ := h c₂ (w 2) h₂.2
  have h₄ := h c₃ (w 3) h₃.2
  have h₅ := h c₄ (w 4) h₄.2
  refine ⟨![l, c₁, c₂, c₃, c₄, c₅, r], rfl, rfl, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact ⟨h₅.2, le_rfl⟩
  · intro i
    fin_cases i <;> rfl

/-- For any five real positions on the line and any closed interval with
`l ≤ r`, clip the running maxima starting at `l` to `r`. Each of the six gaps
between these cuts and the endpoints admits a split into nonnegative lengths
`x i` and `y i` such that the total cost below is at most `237/100`. The first
pieces move right across the second pieces of equal or higher index, and
the second pieces move left across the first pieces of equal or lower index. -/
public theorem six_gap_split (l r : ℝ) (hlr : l ≤ r) (w : Fin 5 → ℝ) :
    ∃ (c : Fin 7 → ℝ) (x y : Fin 6 → ℝ), c 0 = l ∧ c (Fin.last 6) = r ∧
      (∀ j : Fin 6, c j.succ ≤ r) ∧
      (∀ i : Fin 5, c i.succ.castSucc = min r (max (c i.castSucc.castSucc) (w i))) ∧
      (∀ i : Fin 6, 0 ≤ x i ∧ 0 ≤ y i ∧ x i + y i = c i.succ - c i.castSucc) ∧
      (∑ i, x i * ((rising i).2 - (rising i).1 * ∑ j, if i ≤ j then y j else 0)) +
      (∑ j, y j * ((falling j).2 - (falling j).1 * ∑ i, if i ≤ j then x i else 0)) ≤
        237 / 100 := by
  obtain ⟨c, h₀, h₆, hc, hw⟩ := cuts l r hlr w
  obtain ⟨x, y, hxy, h⟩ := splitLengths (fun i => c i.succ - c i.castSucc)
    (fun i => sub_nonneg.mpr (hc i).1)
  exact ⟨c, x, y, h₀, h₆, fun i => (hc i).2, hw, hxy, h⟩

end MovingSofa.FiveTurnBound
