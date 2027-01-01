/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

/-!
# Routing clause witnesses across a rectangular array

Use the padded literal mask of the partial-grid dominating-set reduction. Each pair of
columns carries the two polarities of one variable. Signals may be lost but cannot arise
spontaneously, so a horizontal signal at the end of a row witnesses a satisfied literal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree

open Cslib.Complexity.DenseSAT
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

/-- The first dimension counts clauses and each variable has two consecutive columns. -/
structure Board where
  rows : ℕ
  vars : ℕ
  bits : List Bool

/-- At a crossing, `h` and `v` are outgoing signals. The left input is `x`,
the upper input is `y`, and `z` relays the upper input to the crossing. -/
structure State where
  h : Bool
  v : Bool
  x : Bool
  y : Bool
  z : Bool

namespace Board

def width (b : Board) : ℕ := 2 * b.vars

def tap (b : Board) (i c : ℕ) : Bool := b.bits.getD (i * b.width + c) false

/-- The other polarity of the same variable. -/
def mate (c : ℕ) : ℕ := if c % 2 = 0 then c + 1 else c - 1

/-- Each horizontal output needs a left input or a literal. Vertical signals only
propagate downwards. The top row forbids taking both polarities, and the right edge
requires success in every row. -/
def Runs (b : Board) (s : ℕ → ℕ → State) : Prop :=
  ∀ i c, i < b.rows → c < b.width →
    ((s i c).h → (s i c).x ∨ (b.tap i c ∧ (s i c).y)) ∧
    ((s i c).v → (s i c).z) ∧
    ((s i c).z → (s i c).y) ∧
    ((s i c).x → 0 < c ∧ (s i (c - 1)).h) ∧
    (c + 1 = b.width → (s i c).h) ∧
    ((s i c).y → if i = 0 then ¬(s i (mate c)).y else (s (i - 1) c).v)

/-- A choice of active columns uses at most one polarity per variable and hits each row. -/
def Hits (b : Board) (a : ℕ → Bool) : Prop :=
  (∀ c, c < b.width → a c → ¬a (mate c)) ∧
  ∀ i, i < b.rows → ∃ c, c < b.width ∧ b.tap i c ∧ a c

theorem mate_spec (c : ℕ) : mate c / 2 = c / 2 ∧
    (mate c % 2 = 0 ↔ c % 2 ≠ 0) ∧ mate (mate c) = c := by
  unfold mate
  split_ifs <;> omega

theorem mate_lt {b : Board} {c : ℕ} (hc : c < b.width) : mate c < b.width := by
  unfold width at *
  unfold mate
  split <;> omega

/-- On a board of positive width, routability is equivalent to a consistent set of
active columns meeting a tap in every row. -/
theorem runs_iff_hits {b : Board} (hw : 0 < b.width) :
    (∃ s, b.Runs s) ↔ ∃ a, b.Hits a := by
  classical
  constructor
  · rintro ⟨s, run⟩
    have up (i c : ℕ) (hi : i < b.rows) (hc : c < b.width)
        (hy : (s i c).y) : (s 0 c).y := by
      induction i with
      | zero => exact hy
      | succ i ih =>
        have hv := (run _ _ hi hc).2.2.2.2.2 hy
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hv
        obtain ⟨-, vz, zy, -⟩ := run i c (by omega) hc
        exact ih (by omega) (zy (vz hv))
    refine ⟨fun c ↦ decide (0 < b.rows ∧ (s 0 c).y), ?_, ?_⟩
    · intro c hc h h'
      obtain ⟨hr, hy⟩ := of_decide_eq_true h
      have := (run 0 c hr hc).2.2.2.2.2 hy
      simp only [↓reduceIte] at this
      exact this (of_decide_eq_true h').2
    · intro i hi
      have left (c : ℕ) (hc : c < b.width) (out : (s i c).h) :
          ∃ k, k < b.width ∧ b.tap i k ∧ (s 0 k).y := by
        induction c using Nat.strong_induction_on with
        | ind c ih =>
          obtain ⟨west, -, -, src, -⟩ := run i c hi hc
          rcases west out with hx | ⟨ht, hy⟩
          · obtain ⟨pos, hp⟩ := src hx
            exact ih (c - 1) (by omega) (by omega) hp
          exact ⟨c, hc, ht, up i c hi hc hy⟩
      have hc : b.width - 1 < b.width := by omega
      obtain ⟨c, h, ht, hy⟩ := left _ hc ((run _ _ hi hc).2.2.2.2.1 (by omega))
      exact ⟨c, h, ht, decide_eq_true ⟨by omega, hy⟩⟩
  · rintro ⟨a, excl, hit⟩
    let seen (i c : ℕ) := ∃ k, k < c ∧ b.tap i k ∧ a k
    refine ⟨fun i c ↦ ⟨decide (seen i (c + 1)), a c, decide (seen i c), a c, a c⟩, ?_⟩
    intro i c hi hc
    simp only [decide_eq_true_eq]
    refine ⟨?_, id, id, ?_, ?_, ?_⟩
    · rintro ⟨k, hk, h⟩
      by_cases e : k = c
      · exact .inr (e ▸ h)
      exact .inl ⟨k, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      exact ⟨by omega, k, by omega, h⟩
    · intro h
      simpa only [seen, h] using hit i hi
    · intro ha
      split
      · exact excl c hc ha
      · exact ha

/-- For any positive padding width bounding every clause length, the array admits
signals exactly when the original formula admits a finite satisfying assignment.
The literal test is `getD_paddedBits`. -/
theorem runs_iff_cnfSat {n : ℕ} (hn : 0 < n) {φ : CNF} (hφ : ∀ c ∈ φ, c.length ≤ n) :
    (∃ s, Runs ⟨φ.length, n, paddedBits n φ⟩ s) ↔ ∃ a, cnfSat φ a := by
  rw [runs_iff_hits (by simp [width, hn])]
  constructor
  · rintro ⟨a, excl, hit⟩
    refine ⟨List.ofFn (fun j : Fin n ↦ a (2 * j.val)), ?_⟩
    intro row hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨c, hc, ht, ha⟩ := hit i hi
    change c < 2 * n at hc
    refine ⟨c / 2, _, (getD_paddedBits hφ hi hc).mp ht, ?_⟩
    rw [List.getElem?_ofFn, dite_eq_left (by omega)]
    by_cases h : c % 2 = 0
    · simpa [h, show 2 * (c / 2) = c by omega] using ha
    · have no := excl c hc ha
      simpa [h, show 2 * (c / 2) = mate c by unfold mate; split <;> omega] using no
  · rintro ⟨a, sat⟩
    refine ⟨fun c ↦ decide (a[c / 2]? = some (decide (c % 2 = 0))), ?_, ?_⟩
    · intro c _ h h'
      have eq := of_decide_eq_true h
      have ne := of_decide_eq_true h'
      rw [(mate_spec c).1, eq] at ne
      simp [(mate_spec c).2.1] at ne
      omega
    · intro i hi
      obtain ⟨j, sign, hj, ha⟩ := sat φ[i] (List.getElem_mem hi)
      have le := hφ φ[i] (List.getElem_mem hi)
      have hj' := (List.getElem?_eq_some_iff.mp hj).choose
      let c := if sign then 2 * j else 2 * j + 1
      have hc : c < 2 * n := by unfold c; split <;> omega
      have div : c / 2 = j := by unfold c; split <;> omega
      have even : decide (c % 2 = 0) = sign := by cases sign <;> simp [c]
      refine ⟨c, hc, (getD_paddedBits hφ hi hc).mpr ?_, decide_eq_true ?_⟩
      · rwa [div, even]
      · rwa [div, even]

end Board

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree
