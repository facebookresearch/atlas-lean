/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

/-! # A rectangular array of literal tests -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut

open Cslib.Complexity.DenseSAT DominatingSetPartialGrid.Construction

/-- A row per clause and two columns per variable, positive first. -/
structure Board where
  m : ℕ
  n : ℕ
  bits : List Bool

/-- The incidence flag in row `i` and column `j` of a row-major board. -/
def Board.flag (b : Board) (i j : ℕ) : Bool := b.bits.getD (i * (2 * b.n) + j) false

/-- A tile forwards its north bit and conditionally adds it to the horizontal signal. -/
def Gate (a : Bool) (x : ℕ → Bool) : Prop :=
  x 2 = x 0 ∧ x 3 = (x 1 || (a && x 0))

/-- Every tile satisfies its gate. Adjacent ports agree horizontally and vertically, each row
starts false and ends true, and paired north inputs in the top row are complementary. -/
def Wired (b : Board) (x : ℕ → ℕ → ℕ → Bool) : Prop :=
  (∀ i < b.m, ∀ j < 2 * b.n, Gate (b.flag i j) (x i j)) ∧
  (∀ i < b.m, x i 0 1 = false ∧ x i (2 * b.n - 1) 3 = true) ∧
  (∀ i < b.m, ∀ j, j + 1 < 2 * b.n → x i j 3 = x i (j + 1) 1) ∧
  (∀ i, i + 1 < b.m → ∀ j < 2 * b.n, x i j 2 = x (i + 1) j 0) ∧
  (∀ k < b.n, x 0 (2 * k + 1) 0 = !x 0 (2 * k) 0)

private def rail (u : ℕ → Bool) (j : ℕ) : Bool :=
  decide (u (j / 2) = decide (j % 2 = 0))

private def scanRow (b : Board) (u : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => scanRow b u i j || (b.flag i j && rail u j)

private theorem scanRow_iff (b : Board) (u : ℕ → Bool) (i j : ℕ) :
    scanRow b u i j = true ↔ ∃ k < j, b.flag i k = true ∧ rail u k = true := by
  induction j with
  | zero => simp [scanRow]
  | succ j ih =>
    rw [scanRow, Bool.or_eq_true_iff, Bool.and_eq_true_iff, ih]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · exact .inl ⟨k, hlt, h⟩
      · exact .inr h

private theorem wired_rows (b : Board) (hn : 0 < b.n) :
    (∃ x, Wired b x) ↔ ∃ u, ∀ i < b.m, scanRow b u i (2 * b.n) = true := by
  constructor
  · rintro ⟨x, hg, he, hh, hv, hp⟩
    let u := fun k => x 0 (2 * k) 0
    have v (i : ℕ) (hi : i < b.m) (j : ℕ) (hj : j < 2 * b.n) : x i j 0 = rail u j := by
      induction i with
      | zero =>
        by_cases heven : j % 2 = 0
        · have h : 2 * (j / 2) = j := by omega
          simp [rail, u, heven, h]
        · have h : 2 * (j / 2) + 1 = j := by omega
          have h' := hp (j / 2) (by omega)
          rw [h] at h'
          simp [rail, u, heven, h']
      | succ i ih => rw [← hv i hi j hj, (hg i (by omega) j hj).1, ih (by omega)]
    refine ⟨u, fun i hi => ?_⟩
    have e (j : ℕ) (hj : j < 2 * b.n) : scanRow b u i (j + 1) = x i j 3 := by
      rw [scanRow, (hg i hi j hj).2, v i hi j hj]
      congr 2
      induction j with
      | zero => exact (he i hi).1.symm
      | succ j ih =>
        rw [← hh i hi j hj, (hg i hi j (by omega)).2, v i hi j (by omega), scanRow, ih (by omega)]
    have last := e (2 * b.n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * b.n)] at last
    exact last.trans (he i hi).2
  · rintro ⟨u, hu⟩
    let x := fun i j k => if k = 1 then scanRow b u i j else
      if k = 3 then scanRow b u i (j + 1) else rail u j
    refine ⟨x, fun _ _ _ _ => ⟨rfl, rfl⟩, fun i hi => ⟨rfl, ?_⟩,
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun k _ => ?_⟩
    · change scanRow b u i (2 * b.n - 1 + 1) = true
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * b.n)]
      exact hu i hi
    · change rail u (2 * k + 1) = !rail u (2 * k)
      simp [rail, show (2*k+1) / 2 = k by omega, show (2*k+1) % 2 = 1 by omega]

/-- If `n` is positive and each clause of `φ` has length at most `n`, the board of its padded
bits admits a wiring exactly when `φ` has a satisfying assignment. -/
theorem wired_iff {φ : CNF} {n : ℕ} (hn : 0 < n)
    (hc : ∀ c ∈ φ, c.length ≤ n) :
    (∃ x, Wired ⟨φ.length, n, paddedBits n φ⟩ x) ↔ ∃ a, cnfSat φ a := by
  rw [wired_rows _ hn]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨List.ofFn (fun k : Fin n => u k.val), fun c hm => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    obtain ⟨j, hj, hf, hr⟩ := (scanRow_iff ..).mp (hu i hi)
    refine ⟨j / 2, _, (getD_paddedBits hc hi hj).mp hf, ?_⟩
    change j < 2 * n at hj
    rw [List.getElem?_ofFn, dite_eq_left (by omega : j / 2 < n)]
    exact congrArg some (of_decide_eq_true hr)
  · rintro ⟨a, ha⟩
    refine ⟨fun k => a.getD k false, fun i hi => (scanRow_iff ..).mpr ?_⟩
    change i < φ.length at hi
    obtain ⟨k, v, hv, he⟩ := ha φ[i] (List.getElem_mem hi)
    have hk := (List.getElem?_eq_some_iff.mp hv).choose.trans_le (hc _ (List.getElem_mem hi))
    let j := 2 * k + (if v then 0 else 1)
    have hj : j < 2 * n := by unfold j; split <;> omega
    have hd : j / 2 = k := by unfold j; split <;> omega
    have hp : decide (j % 2 = 0) = v := by cases v <;> simp [j, show (2*k+1) % 2 = 1 by omega]
    refine ⟨j, hj, (getD_paddedBits hc hi hj).mpr ?_, ?_⟩
    · rwa [hd, hp]
    · simp [rail, hd, hp, he]

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut
