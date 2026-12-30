/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Cuts
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Templates
import Mathlib.Data.List.Range

/-!
# Two losses in a white fragment

Number the path from the first terminal to the second by positions 1 through 65.
Positions 0 and 66 stand for the exterior neighbors at the ends. Position 67 is the
exterior neighbor of the third terminal. After any two losses each remaining internal
vertex connects to a surviving exterior neighbor. Indeed a surviving run between the
two losses either contains the third terminal or has a chord leading outside the run.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

namespace Fragment

/-- Label of a fragment vertex at position `1 ≤ i ≤ 65` in its spanning path. -/
@[expose] public def atPos (ban : Bool) (i : ℕ) : ℕ :=
  if ban ∧ i ≤ 32 then 34 - i else i + 1

/-- Position of the third terminal in the path order. -/
@[expose] public def middlePos (ban : Bool) := if ban then 25 else 33

private def chord (ban : Bool) (i : ℕ) : ℕ :=
  if ban then
    [0, 10, 7, 14, 9, 12, 23, 2, 15, 4, 1, 16, 5, 20, 3, 8, 11, 32, 27, 24, 13, 30, 29,
      6, 19, 0, 31, 18, 41, 22, 21, 26, 17, 38, 49, 40, 45, 44, 33, 48, 35, 28, 47, 60,
      37, 36, 53, 42, 39, 34, 55, 58, 63, 46, 61, 50, 65, 62, 51, 64, 43, 54, 57, 52,
      59, 56].getD i 0
  else (i + 33) % 66

/-- The path labels are precisely the numbers from 2 through 66. -/
public theorem atPos_range (ban : Bool) (p : ℕ) : inside p ↔
    ∃ i, 1 ≤ i ∧ i ≤ 65 ∧ atPos ban i = p := by
  unfold inside
  constructor
  · intro h
    cases ban with
    | false => exact ⟨p - 1, by omega, by omega, by simp [atPos]; omega⟩
    | true =>
      by_cases e : p ≤ 33
      · refine ⟨34 - p, by omega, by omega, ?_⟩
        simp only [atPos, true_and]; split <;> omega
      · refine ⟨p - 1, by omega, by omega, ?_⟩
        simp only [atPos, true_and]; split <;> omega
  · rintro ⟨i, hi, hi', rfl⟩
    unfold atPos
    split <;> omega

/-- Different positive path positions have different labels. -/
public theorem atPos_inj (ban : Bool) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : atPos ban i = atPos ban j) : i = j := by
  cases ban with
  | false => simpa [atPos] using h
  | true =>
    simp only [atPos, true_and] at h
    split_ifs at h <;> omega

/-- Consecutive internal positions are adjacent in the chosen template. -/
public theorem atPos_step (ban : Bool) {i : ℕ} (hi : 1 ≤ i) (hi' : i < 65) :
    internal ban (atPos ban i) (atPos ban (i + 1)) := by
  have check : ∀ b : Bool, ∀ j : Fin 64,
      internal b (atPos b (j.val + 1)) (atPos b (j.val + 1 + 1)) := by decide +kernel
  simpa only [Nat.sub_add_cancel hi] using check ban ⟨i - 1, by omega⟩

private theorem chord_step (ban : Bool) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 65)
    (h : i ≠ middlePos ban) : internal ban (atPos ban i) (atPos ban (chord ban i)) := by
  have check : ∀ b : Bool, ∀ j : Fin 65, j.val + 1 ≠ middlePos b →
      internal b (atPos b (j.val + 1)) (atPos b (chord b (j.val + 1))) := by decide +kernel
  specialize check ban ⟨i - 1, by omega⟩
  simp only [Nat.sub_add_cancel hi] at check
  exact check h

private def escapes (ban : Bool) (a b : ℕ) : Bool :=
  (List.range' (a + 1) (b - a - 1)).any fun i =>
    let j := chord ban i
    decide (i = middlePos ban ∨ (1 ≤ j ∧ j < a) ∨ (b < j ∧ j ≤ 65))

set_option maxHeartbeats 3500000 in
-- Check every nonempty open interval of positions against the fixed chord lists.
private theorem escape (ban : Bool) {a b : ℕ} (ha : a + 1 < b) (hb : b ≤ 66) :
    ∃ i, a < i ∧ i < b ∧ (i = middlePos ban ∨
      (1 ≤ chord ban i ∧ chord ban i < a) ∨ (b < chord ban i ∧ chord ban i ≤ 65)) := by
  have check : ∀ c : Bool, ∀ i j : Fin 67, i.val + 1 < j.val → escapes c i j = true := by
    decide +kernel
  have e : escapes ban a b = true := check ban ⟨a, by omega⟩ ⟨b, by omega⟩ ha
  obtain ⟨i, hi, hi'⟩ := List.any_eq_true.mp e
  obtain ⟨j, hj, he⟩ := List.mem_range'.mp hi
  exact ⟨i, by omega, by omega, of_decide_eq_true hi'⟩

private theorem segment {lost P : ℕ → Prop}
    (step : ∀ i, i < 66 → ¬ lost i → ¬ lost (i + 1) → (P i ↔ P (i + 1)))
    {a b : ℕ} (ha : a ≤ b) (hb : b ≤ 66) (ok : ∀ i, a ≤ i → i ≤ b → ¬ lost i) :
    P a ↔ P b := by
  induction b with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero ha; rfl
  | succ b ih =>
    by_cases eq : a = b + 1
    · rw [eq]
    have le : a ≤ b := by omega
    exact (ih le (by omega) (fun i h₁ h₂ => ok i h₁ (by omega))).trans
      (step b hb (ok _ le (by omega)) (ok _ ha le_rfl))

/-- Suppose at most two positions are lost. A predicate holds at the surviving
exterior positions 0, 66 and 67 and is preserved along the surviving path edges,
internal template edges and the link from the third terminal to 67. Then it holds
at every surviving internal position. -/
public theorem anchored (ban : Bool) {lost P : ℕ → Prop} (loss : Selector.TwoLosses lost)
    (step : ∀ i, i < 66 → ¬ lost i → ¬ lost (i + 1) → (P i ↔ P (i + 1)))
    (chords : ∀ i j, 1 ≤ i → i ≤ 65 → 1 ≤ j → j ≤ 65 →
      internal ban (atPos ban i) (atPos ban j) → ¬ lost i → ¬ lost j → (P i ↔ P j))
    (left : ¬ lost 0 → P 0) (right : ¬ lost 66 → P 66) (third : ¬ lost 67 → P 67)
    (spur : ¬ lost (middlePos ban) → ¬ lost 67 → (P (middlePos ban) ↔ P 67))
    {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 65) (live : ¬ lost r) : P r := by
  by_contra bad
  have first : ∃ a, a < r ∧ lost a := by
    by_contra no
    have ok (i) (hi : i ≤ r) : ¬ lost i := by
      rcases hi.eq_or_lt with rfl | h
      · exact live
      · exact fun d => no ⟨_, h, d⟩
    exact bad ((segment step (Nat.zero_le r) (by omega) (fun i _ => ok i)).mp
      (left (ok _ (Nat.zero_le _))))
  have last : ∃ b, r < b ∧ b ≤ 66 ∧ lost b := by
    by_contra no
    have ok (i) (hi : r ≤ i) (hi' : i ≤ 66) : ¬ lost i := by
      rcases hi.eq_or_lt with rfl | h
      · exact live
      · exact fun d => no ⟨_, h, hi', d⟩
    exact bad ((segment step (by omega : r ≤ 66) le_rfl ok).mpr
      (right (ok 66 (by omega) le_rfl)))
  obtain ⟨a, ha, da⟩ := first
  obtain ⟨b, hb, hb', db⟩ := last
  have ok (i) (hi : i ≠ a) (hi' : i ≠ b) : ¬ lost i :=
    fun d => (loss da db (by omega) d).elim hi hi'
  obtain ⟨i, hi, hi', hc⟩ := escape ban (by omega : a + 1 < b) hb'
  have li := ok i (by omega) (by omega)
  have no : ¬ P i := by
    intro h
    rcases le_total i r with e | e
    · exact bad ((segment step e (by omega) (fun z _ _ => ok z (by omega) (by omega))).mp h)
    · exact bad ((segment step e (by omega) (fun z _ _ => ok z (by omega) (by omega))).mpr h)
  by_cases mid : i = middlePos ban
  · subst i
    have l := ok 67 (by omega) (by omega)
    exact no ((spur li l).mpr (third l))
  let j := chord ban i
  have outside : (1 ≤ j ∧ j < a) ∨ (b < j ∧ j ≤ 65) := hc.resolve_left mid
  have lj := ok j (by omega) (by omega)
  apply no
  apply (chords i j (by omega) (by omega) (by omega) (by omega)
    (chord_step ban (by omega) (by omega) mid) li lj).mpr
  rcases outside with h | h
  · exact (segment step (Nat.zero_le j) (by omega)
      (fun z _ _ => ok z (by omega) (by omega))).mp (left (ok 0 (by omega) (by omega)))
  · exact (segment step (by omega : j ≤ 66) le_rfl
      (fun z _ _ => ok z (by omega) (by omega))).mpr (right (ok 66 (by omega) (by omega)))

end Fragment

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
