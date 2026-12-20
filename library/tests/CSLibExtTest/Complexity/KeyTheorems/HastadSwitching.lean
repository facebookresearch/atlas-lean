/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.HastadSwitching
import Mathlib.Tactic.NormNum

namespace Cslib.ExtendedSwitchingLemmaWanted

open Cslib.Logic.LegacyPL

/-! ### Exact statement signature check -/

-- Verify the exact polymorphic signature of `hastad_switching_lemma`.
example : ∀ {n k t free : ℕ} (F : CKForm) (p : ℝ),
    1 ≤ k → 1 ≤ t → F.InVars n → F.WidthLE k → 0 < p → p < 1 / 5 → p * n = free →
    let satisfies : CKForm → (ℕ → Bool) → Prop
      | .cnf φ, a => CNF.Satisfies a φ
      | .dnf ψ, a => ∃ term ∈ ψ, ∀ l ∈ term, CNFLiteral.Satisfies a l
    1 - (10 * p * k) ^ t < rhoProb n free (fun ρ =>
      ∃ (φ : CNF) (ψ : DNF),
        (∀ clause ∈ φ, clause.length ≤ t ∧ ∀ l ∈ clause, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
        (∀ term ∈ ψ, term.length ≤ t ∧ ∀ l ∈ term, ∃ h : l.1 < n, ρ ⟨l.1, h⟩ = none) ∧
        ∀ a, (satisfies (F.restrictRho ρ) a ↔ satisfies (.cnf φ) a) ∧
          (satisfies (F.restrictRho ρ) a ↔ satisfies (.dnf ψ) a)) :=
  fun F p hk ht hv hw hp hp' hf => hastad_switching_lemma F p hk ht hv hw hp hp' hf

/-! ### Degenerate zero-variable formulas (`n = 0`, `free = 0`) -/

-- Empty DNF (constant false) on zero variables with `p = 1 / 10`, `k = 1`, `t = 1`.
example :
    let satisfies : CKForm → (ℕ → Bool) → Prop
      | .cnf φ, a => CNF.Satisfies a φ
      | .dnf ψ, a => ∃ term ∈ ψ, ∀ l ∈ term, CNFLiteral.Satisfies a l
    1 - (10 * (1 / 10 : ℝ) * 1) ^ 1 < rhoProb 0 0 (fun ρ =>
      ∃ (φ : CNF) (ψ : DNF),
        (∀ clause ∈ φ, clause.length ≤ 1 ∧ ∀ l ∈ clause, ∃ h : l.1 < 0, ρ ⟨l.1, h⟩ = none) ∧
        (∀ term ∈ ψ, term.length ≤ 1 ∧ ∀ l ∈ term, ∃ h : l.1 < 0, ρ ⟨l.1, h⟩ = none) ∧
        ∀ a, (satisfies ((CKForm.dnf []).restrictRho ρ) a ↔ satisfies (.cnf φ) a) ∧
          (satisfies ((CKForm.dnf []).restrictRho ρ) a ↔ satisfies (.dnf ψ) a)) := by
  have h := hastad_switching_lemma (n := 0) (k := 1) (t := 1) (free := 0) (.dnf []) (1 / 10)
    (by decide) (by decide) (by simp [CKForm.InVars]) (by simp [CKForm.WidthLE])
    (by norm_num) (by norm_num) (by norm_num)
  rwa [Nat.cast_one] at h

-- Constant-true DNF `[[]]` on zero variables with `p = 1 / 10`, `k = 1`, `t = 1`.
example :
    let satisfies : CKForm → (ℕ → Bool) → Prop
      | .cnf φ, a => CNF.Satisfies a φ
      | .dnf ψ, a => ∃ term ∈ ψ, ∀ l ∈ term, CNFLiteral.Satisfies a l
    1 - (10 * (1 / 10 : ℝ) * 1) ^ 1 < rhoProb 0 0 (fun ρ =>
      ∃ (φ : CNF) (ψ : DNF),
        (∀ clause ∈ φ, clause.length ≤ 1 ∧ ∀ l ∈ clause, ∃ h : l.1 < 0, ρ ⟨l.1, h⟩ = none) ∧
        (∀ term ∈ ψ, term.length ≤ 1 ∧ ∀ l ∈ term, ∃ h : l.1 < 0, ρ ⟨l.1, h⟩ = none) ∧
        ∀ a, (satisfies ((CKForm.dnf [[]]).restrictRho ρ) a ↔ satisfies (.cnf φ) a) ∧
          (satisfies ((CKForm.dnf [[]]).restrictRho ρ) a ↔ satisfies (.dnf ψ) a)) := by
  have h := hastad_switching_lemma (n := 0) (k := 1) (t := 1) (free := 0) (.dnf [[]]) (1 / 10)
    (by decide) (by decide) (by simp [CKForm.InVars]) (by simp [CKForm.WidthLE])
    (by norm_num) (by norm_num) (by norm_num)
  rwa [Nat.cast_one] at h

-- Empty CNF (constant true) on zero variables with `p = 1 / 10`, `k = 1`, `t = 1`.
example :
    let satisfies : CKForm → (ℕ → Bool) → Prop
      | .cnf φ, a => CNF.Satisfies a φ
      | .dnf ψ, a => ∃ term ∈ ψ, ∀ l ∈ term, CNFLiteral.Satisfies a l
    1 - (10 * (1 / 10 : ℝ) * 1) ^ 1 < rhoProb 0 0 (fun ρ =>
      ∃ (φ : CNF) (ψ : DNF),
        (∀ clause ∈ φ, clause.length ≤ 1 ∧ ∀ l ∈ clause, ∃ h : l.1 < 0, ρ ⟨l.1, h⟩ = none) ∧
        (∀ term ∈ ψ, term.length ≤ 1 ∧ ∀ l ∈ term, ∃ h : l.1 < 0, ρ ⟨l.1, h⟩ = none) ∧
        ∀ a, (satisfies ((CKForm.cnf []).restrictRho ρ) a ↔ satisfies (.cnf φ) a) ∧
          (satisfies ((CKForm.cnf []).restrictRho ρ) a ↔ satisfies (.dnf ψ) a)) := by
  have h := hastad_switching_lemma (n := 0) (k := 1) (t := 1) (free := 0) (.cnf []) (1 / 10)
    (by decide) (by decide) (by simp [CKForm.InVars]) (by simp [CKForm.WidthLE])
    (by norm_num) (by norm_num) (by norm_num)
  rwa [Nat.cast_one] at h

-- Constant-false CNF `[[]]` on zero variables with `p = 1 / 10`, `k = 1`, `t = 1`.
example :
    let satisfies : CKForm → (ℕ → Bool) → Prop
      | .cnf φ, a => CNF.Satisfies a φ
      | .dnf ψ, a => ∃ term ∈ ψ, ∀ l ∈ term, CNFLiteral.Satisfies a l
    1 - (10 * (1 / 10 : ℝ) * 1) ^ 1 < rhoProb 0 0 (fun ρ =>
      ∃ (φ : CNF) (ψ : DNF),
        (∀ clause ∈ φ, clause.length ≤ 1 ∧ ∀ l ∈ clause, ∃ h : l.1 < 0, ρ ⟨l.1, h⟩ = none) ∧
        (∀ term ∈ ψ, term.length ≤ 1 ∧ ∀ l ∈ term, ∃ h : l.1 < 0, ρ ⟨l.1, h⟩ = none) ∧
        ∀ a, (satisfies ((CKForm.cnf [[]]).restrictRho ρ) a ↔ satisfies (.cnf φ) a) ∧
          (satisfies ((CKForm.cnf [[]]).restrictRho ρ) a ↔ satisfies (.dnf ψ) a)) := by
  have h := hastad_switching_lemma (n := 0) (k := 1) (t := 1) (free := 0) (.cnf [[]]) (1 / 10)
    (by decide) (by decide) (by simp [CKForm.InVars]) (by simp [CKForm.WidthLE])
    (by norm_num) (by norm_num) (by norm_num)
  rwa [Nat.cast_one] at h

/-! ### Non-degenerate formulas with contradictory terms, tautological clauses, and duplicates -/

-- DNF on 6 variables with a contradictory term `(x₀ ∧ ¬x₀)` and a duplicate literal `(x₁ ∧ x₁)`,
-- at `p = 1 / 6`, `free = 1`, `k = 2`, `t = 1`.
example :
    let F : CKForm := .dnf [[(0, true), (0, false)], [(1, true), (1, true)]]
    let satisfies : CKForm → (ℕ → Bool) → Prop
      | .cnf φ, a => CNF.Satisfies a φ
      | .dnf ψ, a => ∃ term ∈ ψ, ∀ l ∈ term, CNFLiteral.Satisfies a l
    1 - (10 * (1 / 6 : ℝ) * 2) ^ 1 < rhoProb 6 1 (fun ρ =>
      ∃ (φ : CNF) (ψ : DNF),
        (∀ clause ∈ φ, clause.length ≤ 1 ∧ ∀ l ∈ clause, ∃ h : l.1 < 6, ρ ⟨l.1, h⟩ = none) ∧
        (∀ term ∈ ψ, term.length ≤ 1 ∧ ∀ l ∈ term, ∃ h : l.1 < 6, ρ ⟨l.1, h⟩ = none) ∧
        ∀ a, (satisfies (F.restrictRho ρ) a ↔ satisfies (.cnf φ) a) ∧
          (satisfies (F.restrictRho ρ) a ↔ satisfies (.dnf ψ) a)) := by
  refine hastad_switching_lemma (n := 6) (k := 2) (t := 1) (free := 1)
    (.dnf [[(0, true), (0, false)], [(1, true), (1, true)]]) (1 / 6)
    (by decide) (by decide) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
  · simp [CKForm.InVars]
  · simp [CKForm.WidthLE]

-- CNF on 12 variables with a tautological clause `(x₀ ∨ ¬x₀)` and a 2-clause `(¬x₁ ∨ x₂)`,
-- at `p = 1 / 6`, `free = 2`, `k = 2`, `t = 2`.
example :
    let F : CKForm := .cnf [[(0, true), (0, false)], [(1, false), (2, true)]]
    let satisfies : CKForm → (ℕ → Bool) → Prop
      | .cnf φ, a => CNF.Satisfies a φ
      | .dnf ψ, a => ∃ term ∈ ψ, ∀ l ∈ term, CNFLiteral.Satisfies a l
    1 - (10 * (1 / 6 : ℝ) * 2) ^ 2 < rhoProb 12 2 (fun ρ =>
      ∃ (φ : CNF) (ψ : DNF),
        (∀ clause ∈ φ, clause.length ≤ 2 ∧ ∀ l ∈ clause, ∃ h : l.1 < 12, ρ ⟨l.1, h⟩ = none) ∧
        (∀ term ∈ ψ, term.length ≤ 2 ∧ ∀ l ∈ term, ∃ h : l.1 < 12, ρ ⟨l.1, h⟩ = none) ∧
        ∀ a, (satisfies (F.restrictRho ρ) a ↔ satisfies (.cnf φ) a) ∧
          (satisfies (F.restrictRho ρ) a ↔ satisfies (.dnf ψ) a)) := by
  refine hastad_switching_lemma (n := 12) (k := 2) (t := 2) (free := 2)
    (.cnf [[(0, true), (0, false)], [(1, false), (2, true)]]) (1 / 6)
    (by decide) (by decide) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
  · intro x hx
    simp only [CNF.mem_vars, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨C, rfl | rfl, b, hb⟩ <;> simp at hb <;> omega
  · simp [CKForm.WidthLE]

/-! ### Restriction and probability definitions from `ExtendedSwitchingLemmaDefs` -/

-- Restricting `(x₀ ∧ x₁) ∨ (¬x₀ ∧ x₂)` by `x₀ = true` drops the falsified second term and erases
-- `x₀` from the first.
example : dnfRestrict (0, true) [[(0, true), (1, true)], [(0, false), (2, true)]] = [[(1, true)]] :=
  rfl

-- `rhoSpace 0 0` has one restriction, while `rhoSpace 1 2` is empty and has `rhoProb = 0`.
example : (rhoSpace 0 0).card = 1 := by decide

example : (rhoSpace 1 2).card = 0 := by decide

example : rhoProb 1 2 (fun _ => True) = 0 := by
  simp [rhoProb, show (rhoSpace 1 2).card = 0 by decide]

end Cslib.ExtendedSwitchingLemmaWanted
