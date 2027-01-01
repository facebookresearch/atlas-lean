/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Grid
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

/-!
# Dense clauses as a rectangular array of tiles

Every column carries a fixed variable value. The horizontal signal before column `j` records
whether a literal among the first `j` slots has satisfied the current clause. The left and
right boundary pins thus express satisfaction, including failure on an empty clause.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Grid

open Cslib.Complexity.DenseSAT DominatingSetPartialGrid.Construction

/-- The mode at row `i`, column `j` of an array of width `n` with two bits per slot. Missing
bits count as false. -/
def mode (n : ℕ) (bits : List Bool) (i j : ℕ) : Mode :=
  let k := i * (2 * n) + 2 * j
  let neg := bits.getD (k + 1) false
  ⟨neg, bits.getD k false || neg, decide (j = 0), decide (j + 1 = n)⟩

/-- The west and north inputs respect both pins and agree across every internal seam. -/
def Signals (m n : ℕ) (bits : List Bool) (w v : ℕ → ℕ → Bool) : Prop :=
  ∀ i < m, ∀ j < n,
    (j = 0 → w i j = false) ∧
    (j + 1 = n → east (mode n bits i j) (w i j) (v i j) = true) ∧
    (j + 1 < n → east (mode n bits i j) (w i j) (v i j) = w i (j + 1)) ∧
    (i + 1 < m → v i j = v (i + 1) j)

private theorem east_iff {φ : CNF} {i j n : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n)
    (hi : i < φ.length) (hj : j < n) (w v : Bool) :
    east (mode n (paddedBits n φ) i j) w v = true ↔
      w = true ∨ φ[i][j]? = some (some v) := by
  have hp := getD_paddedBits hφ hi (k := 2 * j) (by omega)
  have hm := getD_paddedBits hφ hi (k := 2 * j + 1) (by omega)
  rw [show 2 * j / 2 = j by omega,
    show decide (2 * j % 2 = 0) = true from decide_eq_true (by omega)] at hp
  rw [show (2 * j + 1) / 2 = j by omega,
    show decide ((2 * j + 1) % 2 = 0) = false by simp [show (2 * j + 1) % 2 = 1 by omega],
    ← Nat.add_assoc] at hm
  unfold east mode
  dsimp only
  cases v <;> simp [Bool.or_eq_true] <;> grind

private def acc (n : ℕ) (bits : List Bool) (v : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => east (mode n bits i j) (acc n bits v i j) (v j)

private theorem acc_iff {φ : CNF} {i n : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n)
    (hi : i < φ.length) (v : ℕ → Bool) {k : ℕ} (hk : k ≤ n) :
    acc n (paddedBits n φ) v i k = true ↔ ∃ j < k, φ[i][j]? = some (some (v j)) := by
  induction k with
  | zero => simp [acc]
  | succ k ih =>
    rw [acc, east_iff hφ hi hk, ih (by omega)]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
      · exact Or.inl ⟨_, lt, h⟩
      · exact Or.inr h

/-- A dense formula with clauses of length at most the positive width `n` is satisfiable
if and only if the padded array has consistent horizontal and vertical signals. -/
theorem signals_iff {φ : CNF} {n : ℕ} (hn : 0 < n) (hφ : ∀ c ∈ φ, c.length ≤ n) :
    (∃ w v, Signals φ.length n (paddedBits n φ) w v) ↔ ∃ a, cnfSat φ a := by
  constructor
  · rintro ⟨w, v, h⟩
    refine ⟨(List.range n).map (v 0), ?_⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have fixed (j) (hj : j < n) : v i j = v 0 j := by
      clear hc
      induction i with
      | zero => rfl
      | succ i ih => exact (h i (by omega) j hj).2.2.2 hi |>.symm.trans (ih (by omega))
    have prefix_eq (j) (hj : j < n) : acc n (paddedBits n φ) (v 0) i j = w i j := by
      induction j with
      | zero => exact ((h i hi 0 hn).1 rfl).symm
      | succ j ih =>
        rw [acc, ih (by omega), ← fixed j (by omega)]
        exact (h i hi j (by omega)).2.2.1 hj
    have last : acc n (paddedBits n φ) (v 0) i n = true := by
      have he : n = n - 1 + 1 := by omega
      conv_lhs => arg 5; rw [he]
      rw [acc, prefix_eq _ (by omega), ← fixed _ (by omega)]
      exact (h i hi _ (by omega)).2.1 he.symm
    obtain ⟨j, hj, hv⟩ := (acc_iff hφ hi (v 0) le_rfl).mp last
    exact ⟨j, _, hv, by simp [hj]⟩
  · rintro ⟨a, ha⟩
    let v := fun j => a.getD j false
    refine ⟨acc n (paddedBits n φ) v, fun _ => v, ?_⟩
    intro i hi j hj
    refine ⟨fun h => by rw [h, acc], fun h => ?_, fun _ => rfl, fun _ => rfl⟩
    change acc n (paddedBits n φ) v i (j + 1) = true
    rw [h, acc_iff hφ hi v le_rfl]
    have hm := List.getElem_mem hi
    obtain ⟨k, b, hk, hb⟩ := ha _ hm
    have hkn : k < n := (List.getElem?_eq_some_iff.mp hk).choose.trans_le (hφ _ hm)
    exact ⟨k, hkn, by simpa [v, List.getD_eq_getElem?_getD, hb] using hk⟩

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Grid
