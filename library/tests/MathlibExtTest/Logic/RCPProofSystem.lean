/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Logic.RCPProofSystem
import Mathlib.Tactic.NormNum

/-!
# Tests for Krajíček's proof system R(CP)

In one variable $x$, with `e` the coefficient vector of $x$:

* The two disjuncts $a \cdot x \ge b$ and $a \cdot x \le b - 1$ of an integer cut are mutually
  inconsistent (`Contradictory`).
* $\{x \ge 1,\ x \le 0\}$ has a tree-like refutation by one resolution step, and an R(CP)
  refutation with three lines.
* $\{x \ge 1,\ -x \ge 1\}$ has a tree-like refutation by one resolution step.
* $\{2x \ge 1,\ 2x \le 1\}$ has a tree-like refutation.
* The integer cut needs no premise, and weakening adds a disjunct to a line.
-/

open MathlibExt.Logic.RCP

namespace MathlibExtTest.RCPProofSystem

-- The coefficient vector of the single variable `x`.
private abbrev e : Fin 1 → ℤ := fun _ => 1

-- The one-disjunct line `a · x ≥ b`, written as an insertion into the empty line.
private abbrev ineq (a : Fin 1 → ℤ) (b : ℤ) : Line 1 := insert (a, b) ∅

/-- The two disjuncts $a \cdot x \ge b$ and $a \cdot x \le b - 1$ of an integer cut are mutually
inconsistent: they form a contradictory pair. -/
example (n : ℕ) (a : Fin n → ℤ) (b : ℤ) : Contradictory (a, b) (-a, 1 - b) :=
  ⟨rfl, by omega⟩

/-- $\{x \ge 1,\ x \le 0\}$ has a tree-like refutation by one resolution step. -/
example : TreeRefutation ({ineq e 1, ineq (-e) 0} : Finset (Line 1)) :=
  (TreeProof.resolve (d₁ := (e, 1)) (d₂ := (-e, 0)) (Γ := ∅) (Δ := ∅) ⟨rfl, by norm_num⟩
    (.initial (by simp)) (.initial (by simp)) : TreeProof _ (∅ ∪ ∅))

/-- $\{x \ge 1,\ x \le 0\}$ has an R(CP) refutation with three lines. -/
example : IsRefutation ({ineq e 1, ineq (-e) 0} : Finset (Line 1))
    [ineq e 1, ineq (-e) 0, ∅] := by
  refine ⟨?_, rfl⟩
  have h₁ : IsProof ({ineq e 1, ineq (-e) 0} : Finset (Line 1)) [ineq e 1] :=
    IsProof.snoc (earlier := []) .nil (.initial (by simp))
  have h₂ : IsProof ({ineq e 1, ineq (-e) 0} : Finset (Line 1)) [ineq e 1, ineq (-e) 0] :=
    IsProof.snoc (earlier := [ineq e 1]) h₁ (.initial (by simp))
  have h₃ := IsProof.snoc (earlier := [ineq e 1, ineq (-e) 0]) h₂
    (Step.resolve (d₁ := (e, 1)) (d₂ := (-e, 0)) (Γ := ∅) (Δ := ∅) ⟨rfl, by norm_num⟩
      (by simp) (by simp))
  simpa using h₃

/-- $\{x \ge 1,\ -x \ge 1\}$ has a tree-like refutation by one resolution step. -/
example : TreeRefutation ({ineq e 1, ineq (-e) 1} : Finset (Line 1)) :=
  -- The sum of the two inequalities is `0 ≥ 2`.
  (TreeProof.resolve (d₁ := (e, 1)) (d₂ := (-e, 1)) (Γ := ∅) (Δ := ∅) ⟨rfl, by norm_num⟩
    (.initial (by simp)) (.initial (by simp)) : TreeProof _ (∅ ∪ ∅))

/-- $\{2x \ge 1,\ 2x \le 1\}$ has a tree-like refutation. -/
example : TreeRefutation ({ineq (2 • e) 1, ineq (-(2 • e)) (-1)} : Finset (Line 1)) := by
  -- Chvátal–Gomory rounding by `2` gives `x ≥ 1` and `-x ≥ 0`, and resolution removes them.
  have h₁ : TreeProof ({ineq (2 • e) 1, ineq (-(2 • e)) (-1)} : Finset (Line 1)) (ineq e 1) := by
    have h := TreeProof.round (F := {ineq (2 • e) 1, ineq (-(2 • e)) (-1)}) (Γ := ∅) (c := 2)
      (a := 2 • e) (b := 1) (by norm_num) (fun _ => by simp) (.initial (by simp))
    have ha : (fun i => (2 • e) i / 2) = e := by funext i; simp
    have hb : ⌈((1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ)⌉ = 1 := by norm_num [Int.ceil_eq_iff]
    rw [ha, hb] at h
    exact h
  have h₂ : TreeProof ({ineq (2 • e) 1, ineq (-(2 • e)) (-1)} : Finset (Line 1)) (ineq (-e) 0) := by
    have h := TreeProof.round (F := {ineq (2 • e) 1, ineq (-(2 • e)) (-1)}) (Γ := ∅) (c := 2)
      (a := -(2 • e)) (b := -1) (by norm_num) (fun _ => by simp) (.initial (by simp))
    have ha : (fun i => (-(2 • e)) i / 2) = -e := by funext i; simp
    have hb : ⌈((-1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ)⌉ = 0 := by norm_num [Int.ceil_eq_iff]
    rw [ha, hb] at h
    exact h
  exact (TreeProof.resolve (d₁ := (e, 1)) (d₂ := (-e, 0)) ⟨rfl, by norm_num⟩ h₁ h₂ :
    TreeProof _ (∅ ∪ ∅))

/-- The integer cut $(x \ge 3) \vee (x \le 2)$ needs no premise, and weakening adds the disjunct
$x \ge 0$ to it. -/
example : TreeProof (∅ : Finset (Line 1)) (insert (e, 0) {(e, 3), (-e, 1 - 3)}) :=
  .weaken (.cut e 3) (Finset.subset_insert _ _)

end MathlibExtTest.RCPProofSystem
