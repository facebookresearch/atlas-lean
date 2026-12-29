/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Tree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Visits to the arms and the resulting load constraints
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

open Finset

variable {n m b : ℕ} {w f : Fin n → ℕ}

/-- The set of values that `g` takes on `0, …, 2 * m`. -/
def visits (m : ℕ) (g : ℕ → ℕ) : Finset ℕ := (range (2 * m + 1)).image g

/-- On `0, …, 2 * m`, the function `g` increases strictly over any two steps or more. -/
def Separated (m : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ j k, j + 2 ≤ k → k ≤ 2 * m → g j < g k

/-- The value of `g` at `2 * t + 1` equals the next one if `d ≤ t`, and the previous one if not. -/
def Pairs (m : ℕ) (g : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ t < m, g (2 * t + 1) = if d ≤ t then g (2 * t + 2) else g (2 * t)

private theorem evens {g : ℕ → ℕ} (hg : Separated m g) :
    (range (m + 1)).image (fun t => g (2 * t)) ⊆ visits m g ∧
    #((range (m + 1)).image (fun t => g (2 * t))) = m + 1 := by
  constructor
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨2 * i, mem_range.mpr (by have := mem_range.mp hi; omega), rfl⟩
  · rw [card_image_of_injOn, card_range]
    intro i hi j hj he
    change g (2 * i) = g (2 * j) at he
    have := mem_range.mp hi
    have := mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd he (hg _ _ (by omega) (by omega)).ne
    · exact h
    · exact absurd he.symm (hg _ _ (by omega) (by omega)).ne

/-- A separated function takes at least `m + 1` values. -/
theorem visits_lower {g : ℕ → ℕ} (hg : Separated m g) : m + 1 ≤ #(visits m g) := by
  obtain ⟨h, e⟩ := evens hg
  exact e ▸ card_le_card h

/-- A function paired at some `d` takes at most `m + 1` values. -/
theorem visits_upper {g : ℕ → ℕ} {d : ℕ} (hd : Pairs m g d) : #(visits m g) ≤ m + 1 := by
  have hs : visits m g ⊆ (range (m + 1)).image (fun t => g (2 * t)) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have := mem_range.mp hj
    rcases show j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 by omega with he | he
    · exact mem_image.mpr ⟨j / 2, mem_range.mpr (by omega), congrArg g he.symm⟩
    · have h := hd (j / 2) (by omega)
      rw [← he] at h
      split at h
      · refine mem_image.mpr ⟨j / 2 + 1, mem_range.mpr (by omega), ?_⟩
        simpa only [Nat.mul_add, Nat.mul_one] using h.symm
      · exact mem_image.mpr ⟨j / 2, mem_range.mpr (by omega), h.symm⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_range _))

/-- A separated function with at most `m + 1` values is paired at some `d ≤ m`. -/
theorem paired_of_visits {g : ℕ → ℕ} (hg : Separated m g) (hv : #(visits m g) ≤ m + 1) :
    ∃ d ≤ m, Pairs m g d := by
  obtain ⟨hs, he⟩ := evens hg
  have hall := eq_of_subset_of_card_le hs (hv.trans_eq he.symm)
  have hchoice (t : ℕ) (ht : t < m) :
      g (2 * t + 1) = g (2 * t) ∨ g (2 * t + 1) = g (2 * t + 2) := by
    have hmem : g (2 * t + 1) ∈ visits m g :=
      mem_image.mpr ⟨_, mem_range.mpr (by omega), rfl⟩
    rw [← hall] at hmem
    obtain ⟨j, hj, heq⟩ := mem_image.mp hmem
    have := mem_range.mp hj
    have h₁ : t ≤ j := by
      by_contra! h
      exact (hg (2 * j) (2 * t + 1) (by omega) (by omega)).ne heq
    have h₂ : j ≤ t + 1 := by
      by_contra! h
      exact (hg (2 * t + 1) (2 * j) (by omega) (by omega)).ne heq.symm
    rcases show j = t ∨ j = t + 1 by omega with rfl | rfl
    · exact .inl heq.symm
    · exact .inr (by simpa only [Nat.mul_add, Nat.mul_one] using heq.symm)
  have hex : ∃ t, t = m ∨ g (2 * t + 1) = g (2 * t + 2) := ⟨m, .inl rfl⟩
  let d := Nat.find hex
  have hd : d ≤ m := Nat.find_min' hex (.inl rfl)
  refine ⟨d, hd, fun t ht => ?_⟩
  split
  · next h =>
      induction t, h using Nat.le_induction with
      | base => exact (Nat.find_spec hex).resolve_left ht.ne
      | succ t _ ih =>
        apply (hchoice (t + 1) ht).resolve_left
        intro hbad
        have hh := hg (2 * t + 1) (2 * (t + 1) + 1) (by omega) (by omega)
        rw [ih (by omega), hbad, Nat.mul_add, Nat.mul_one] at hh
        exact lt_irrefl _ hh
  · next h => exact (hchoice t ht).resolve_right (fun hr => h (Nat.find_min' hex (.inr hr)))

/-- The quadratic cost of having load `r` at a target `x` when the total load is `s`. -/
def penalty (s x r : ℕ) :=
  (s - r) ^ 2 + 2 * (1 + x) * (s - r) + (r ^ 2 + 2 * (1 + (s - x)) * r)

private theorem penalty_gap {s x r : ℕ} (hx : x ≤ s) (hr : r ≤ s) :
    penalty s x r = allowance s x + 2 * ((r - x) ^ 2 + (x - r) ^ 2) := by
  unfold penalty allowance
  rcases le_total r x with h | h
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [show r + u + v - r = u + v by omega, show r + u + v - (r + u) = v by omega,
      show r - (r + u) = 0 by omega, show r + u - r = u by omega]
    ring
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [show x + u + v - (x + u) = v by omega, show x + u + v - x = u + v by omega,
      show x + u - x = u by omega, show x - (x + u) = 0 by omega]
    ring

private theorem load_le (w f : Fin n → ℕ) (t : ℕ) : loadBefore w f t ≤ ∑ i, w i :=
  sum_le_sum fun i _ => by split <;> omega

/-- The sum of the penalties of the cumulative loads at the targets `(t + 1) * b` for `t < m`. -/
def charges (m s b : ℕ) (w f : Fin n → ℕ) :=
  ∑ t ∈ range m, penalty s ((t + 1) * b) (loadBefore w f (t + 1))

private theorem excess_eq (m s b : ℕ) :
    excess m s b = ∑ t ∈ range m, allowance s ((t + 1) * b) := by
  unfold excess
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, sum_range_succ, ih]

/-- For total load `m * b`, the charges fit the excess exactly when each load meets its target. -/
theorem charges_iff {s : ℕ} (hs : (∑ i, w i) = s) (hb : s = m * b) :
    charges m s b w f ≤ excess m s b ↔
      ∀ t < m, loadBefore w f (t + 1) = (t + 1) * b := by
  rw [charges, excess_eq]
  have hg (t : ℕ) (ht : t ∈ range m) :=
    penalty_gap ((Nat.mul_le_mul_right b (mem_range.mp ht : t + 1 ≤ m)).trans_eq hb.symm)
      ((load_le w f (t + 1)).trans_eq hs)
  have cancel (a c : ℕ) : a + c ≤ a ↔ c = 0 := by omega
  rw [sum_congr rfl hg, sum_add_distrib, cancel,
    sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_range]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  generalize loadBefore w f (t + 1) = u
  generalize t.succ * b = v
  simp [Nat.sub_eq_zero_iff_le]
  omega

/-- The excess is smaller than the terminal scale. -/
theorem excess_lt (m s b : ℕ) : excess m s b < terminalScale m s := by
  rw [excess_eq, terminalScale]
  have h : ∀ t ∈ range m, allowance s ((t + 1) * b) ≤ 8 * (s + 1) ^ 2 := by
    intro t _
    generalize (t + 1) * b = x
    unfold allowance
    by_cases hx : x ≤ s
    · have hh := Nat.mul_le_mul hx (Nat.sub_le s x)
      nlinarith
    · rw [Nat.sub_eq_zero_of_le (by omega : s ≤ x)]
      nlinarith
  have h' := sum_le_sum h
  rw [sum_const, card_range, smul_eq_mul] at h'
  nlinarith

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
