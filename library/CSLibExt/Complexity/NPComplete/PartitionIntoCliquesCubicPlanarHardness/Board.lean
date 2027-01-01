/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense

/-!
# The Boolean array in the reduction to clique partition

The columns in each pair represent the positive and negative occurrences of one variable.
An assertion can be lost between two tiles, but it cannot arise on a wire without a source.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness

open Cslib.Complexity.DenseSAT
open DominatingSetPartialGrid.Construction (paddedBits getD_paddedBits)

/-- Positions in the array for `m` clauses on `n` variables. -/
abbrev Site (m n : ℕ) := Fin m × Fin (2 * n)

/-- The mask at a site, with absent entries read as false. -/
def enabled {m n : ℕ} (bits : List Bool) (p : Site m n) : Bool :=
  bits.getD (p.1.val * (2 * n) + p.2.val) false

/-- An array accepts if each row can emit true from a false left input. The vertical
signals can only decrease, and the top inputs in a polarity pair cannot both be true. -/
def Accepts (m n : ℕ) (bits : List Bool) : Prop :=
  ∃ x y : Site m n → Bool,
    (∀ p q, p.1.val + 1 = q.1.val → p.2 = q.2 → x q → x p) ∧
    (∀ p q, p.1 = q.1 → p.2.val + 1 = q.2.val → y q → y p ∨ (enabled bits p ∧ x p)) ∧
    (∀ p q, p.1.val = 0 → p.1 = q.1 → p.2.val % 2 = 0 → p.2.val + 1 = q.2.val →
      x p → ¬x q) ∧
    (∀ p, p.2.val = 0 → ¬y p) ∧
    (∀ p, p.2.val + 1 = 2 * n → y p ∨ (enabled bits p ∧ x p))

/-- With positive dimensions and each clause of length at most `n`, the array on the
padded mask accepts exactly the satisfiable dense formulas. -/
theorem accepts_iff {φ : CNF} {n : ℕ} (hm : 0 < φ.length) (hn : 0 < n)
    (hφ : ∀ c ∈ φ, c.length ≤ n) :
    Accepts φ.length n (paddedBits n φ) ↔ ∃ a, cnfSat φ a := by
  classical
  let bits := paddedBits n φ
  let first : Fin φ.length := ⟨0, hm⟩
  let even (j : Fin n) : Fin (2 * n) := ⟨2 * j.val, by omega⟩
  constructor
  · rintro ⟨x, y, down, across, excl, left, right⟩
    -- A true vertical input must have been true at the top of the same column.
    have up (i : ℕ) (hi : i < φ.length) (j : Fin (2 * n))
        (hx : x (⟨i, hi⟩, j)) : x (first, j) := by
      induction i with
      | zero => exact hx
      | succ i ih =>
        have h : i < φ.length := by omega
        exact ih h (down (⟨i, h⟩, j) (⟨i + 1, hi⟩, j) rfl rfl hx)
    -- Work leftward from a true output to a column where a literal was enabled.
    have source (i : Fin φ.length) (j : ℕ) (hj : j < 2 * n)
        (hy : y (i, ⟨j, hj⟩) ∨ (enabled bits (i, ⟨j, hj⟩) ∧ x (i, ⟨j, hj⟩))) :
        ∃ c : Fin (2 * n), enabled bits (i, c) ∧ x (i, c) := by
      induction j with
      | zero => exact ⟨⟨0, hj⟩, hy.resolve_left (left _ rfl)⟩
      | succ j ih =>
        rcases hy with hy | hy
        · have h : j < 2 * n := by omega
          exact ih h (across (i, ⟨j, h⟩) (i, ⟨j + 1, hj⟩) rfl rfl hy)
        · exact ⟨⟨j + 1, hj⟩, hy⟩
    refine ⟨List.ofFn (fun j : Fin n => x (first, even j)), ?_⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hk : 2 * n - 1 < 2 * n := by omega
    obtain ⟨j, hbit, hx⟩ := source ⟨i, hi⟩ _ hk (right (⟨i, hi⟩, ⟨_, hk⟩) (by dsimp; omega))
    refine ⟨j.val / 2, decide (j.val % 2 = 0), (getD_paddedBits hφ hi j.isLt).mp hbit, ?_⟩
    have hj : j.val / 2 < n := by omega
    rw [List.getElem?_ofFn, dite_eq_left hj, Option.some.injEq]
    have htop := up i hi j hx
    by_cases he : j.val % 2 = 0
    · have eq : even ⟨j.val / 2, hj⟩ = j := Fin.ext (by dsimp [even]; omega)
      simp [he, eq, htop]
    · rw [decide_eq_false he, Bool.eq_false_iff]
      exact fun h => excl (first, even ⟨j.val / 2, hj⟩) (first, j) rfl rfl
        (by simp [even]) (by dsimp [even]; omega) h htop
  · rintro ⟨a, ha⟩
    let x (p : Site φ.length n) := decide (a[p.2.val / 2]? = some (decide (p.2.val % 2 = 0)))
    let y (p : Site φ.length n) := decide (∃ j : Fin (2 * n), j.val < p.2.val ∧
      enabled bits (p.1, j) ∧ x (p.1, j))
    refine ⟨x, y, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q _ he; simp only [x, he, imp_self]
    · intro p q hr hc hy
      obtain ⟨j, hj, hbit, hx⟩ := of_decide_eq_true hy
      rw [← hr] at hbit hx
      rcases (show j.val ≤ p.2.val by omega).eq_or_lt with h | h
      · rw [Fin.ext h] at hbit hx; exact .inr ⟨hbit, hx⟩
      · exact .inl (decide_eq_true ⟨j, h, hbit, hx⟩)
    · intro p q _ _ hp hq h h'
      have hd : q.2.val / 2 = p.2.val / 2 := by omega
      have ho : q.2.val % 2 ≠ 0 := by omega
      simp [x, hp, hd, ho] at h h'
      simp [h] at h'
    · intro p hp hy
      obtain ⟨_, hj, _⟩ := of_decide_eq_true hy
      omega
    · intro p hp
      obtain ⟨j, b, hc, hb⟩ := ha _ (List.getElem_mem p.1.isLt)
      have hj : j < n := by
        obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp hc
        exact h.trans_le (hφ _ (List.getElem_mem p.1.isLt))
      let k : Fin (2 * n) := ⟨2 * j + (if b then 0 else 1), by split <;> omega⟩
      have hdiv : k.val / 2 = j := by dsimp [k]; split <;> omega
      have hsign : decide (k.val % 2 = 0) = b := by cases b <;> simp [k]
      have hit : enabled bits (p.1, k) ∧ x (p.1, k) := by
        refine ⟨(getD_paddedBits hφ p.1.isLt k.isLt).mpr ?_, ?_⟩
        · rwa [hdiv, hsign]
        · simpa only [x, hdiv, hsign, decide_eq_true_eq] using hb
      rcases (show k.val ≤ p.2.val by omega).eq_or_lt with h | h
      · rw [Fin.ext h] at hit; exact .inr hit
      · exact .inl (decide_eq_true ⟨k, h, hit⟩)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness
