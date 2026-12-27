/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MixedIntegerLinearProgramming
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A binary formulation for a semicontinuous variable

For real numbers $0 < a \le b$, the statement below says that a real number $x$ lies in
$\{0\} \cup [a, b]$ exactly when some $z \in \{0, 1\}$ satisfies $a z \le x \le b z$, and that the
same set is the set of first coordinates of the feasible points of the two-variable
mixed-integer linear program with these constraints, written in the standard form of
`MathlibExt.Geometry.MixedIntegerLinearProgram`.

## References

* [MOSEK, *Modeling Cookbook*, version 3.4.0][mosek-cookbook-v3-4-0] (not read; unverified)
* [I. R. de Farias Jr., *Semi-Continuous Cuts for Mixed-Integer
  Programming*][defarias2003semicontinuous] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Geometry.MixedIntegerLinearProgram

/-- **A binary formulation for a semicontinuous variable.** Let $a$ and $b$ be real numbers with
$0 < a \le b$, and write $[a, b]$ for the closed interval of the real numbers $t$ with
$a \le t \le b$. Then the following two statements hold.

1. A real number $x$ lies in $\{0\} \cup [a, b]$ if and only if there is a real number
   $z \in \{0, 1\}$ with $a z \le x$ and $x \le b z$.
2. Let $c = (c_1, c_2)$ be any vector of $\mathbb{R}^2$, and consider the mixed-integer linear
   program that maximizes $c_1 x + c_2 z$ over pairs $(x, z)$ of real numbers subject to the
   constraints $a z - x \le 0$, $x - b z \le 0$, $z \le 1$, $x \ge 0$ and $z \ge 0$, with $z$
   required to be an integer. Its feasible points are the pairs $(x, z)$ that satisfy all of
   these conditions, and their first coordinates $x$ form exactly the set $\{0\} \cup [a, b]$.

Implementation note: the hypothesis `_hab : a ≤ b` is retained to match the frozen statement
verbatim, although the proof does not use it (when `b < a`, both `Set.Icc a b` and
`{x | a ≤ x ∧ x ≤ b}` are empty, so both sides equal `{0}`).

Source: [MOSEK, *Modeling Cookbook*, version 3.4.0 (chapter 9, §9.1.2, equation (9.4) and its
formulation)][mosek-cookbook-v3-4-0] (not read; unverified); [I. R. de Farias Jr., *Semi-Continuous
Cuts for Mixed-Integer Programming* (§1, p. 2, constraints (4) and (5), in the case where the first
interval of constraint (2) is the single point 0)][defarias2003semicontinuous]
(not read; unverified), for statement 1. The standard-form MILP projection characterization in
statement 2 is proved here from statement 1. -/
public theorem binary_formulation_semicontinuous_variable {a b : ℝ} (ha : 0 < a)
    (_hab : a ≤ b) :
    (∀ x : ℝ, x ∈ ({0} ∪ Set.Icc a b : Set ℝ) ↔
      ∃ z ∈ ({0, 1} : Set ℝ), a * z ≤ x ∧ x ≤ b * z) ∧
    ∀ c : Fin 2 → ℝ,
      (fun v : Fin 2 → ℝ ↦ v 0) ''
          ({ relaxation := { c := c, b := ![0, 0, 1], A := !![-1, a; 1, -b; 0, 1] }
             integralCoordinates := {1} } : MixedIntegerLinearProgram 2 3).feasible =
        {0} ∪ Set.Icc a b := by
  have h1 : ∀ x : ℝ, x ∈ ({0} ∪ Set.Icc a b : Set ℝ) ↔
      ∃ z ∈ ({0, 1} : Set ℝ), a * z ≤ x ∧ x ≤ b * z := by
    intro x
    constructor
    · rintro (rfl | ⟨hax, hxb⟩)
      · exact ⟨0, by simp, by simp, by simp⟩
      · exact ⟨1, by simp, by simpa, by simpa⟩
    · rintro ⟨z, rfl | rfl, hax, hxb⟩
      · left; exact le_antisymm (by simpa using hxb) (by simpa using hax)
      · right; exact ⟨by simpa using hax, by simpa using hxb⟩
  refine ⟨h1, fun c ↦ ?_⟩
  ext x
  rw [h1 x]
  constructor
  · rintro ⟨v, ⟨⟨hAv, h0v⟩, hint⟩, rfl⟩
    have hrow0 : -v 0 + a * v 1 ≤ 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hAv 0
    have hrow1 : v 0 - b * v 1 ≤ 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using hAv 1
    have hrow2 : v 1 ≤ 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hAv 2
    have hnonneg1 : 0 ≤ v 1 := h0v 1
    obtain ⟨k, hk⟩ := hint 1 (Finset.mem_singleton_self 1)
    have hk0 : 0 ≤ k := by exact_mod_cast (hk.symm ▸ hnonneg1)
    have hk1 : k ≤ 1 := by exact_mod_cast (hk.symm ▸ hrow2)
    have hz : v 1 ∈ ({0, 1} : Set ℝ) := by
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl <;> simp [← hk]
    exact ⟨v 1, hz, by linarith, by linarith⟩
  · rintro ⟨z, hz, hax, hxb⟩
    refine ⟨![x, z], ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun j hj ↦ ?_⟩, rfl⟩
    · fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
      · rcases hz with rfl | rfl <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j
      · rcases hz with rfl | rfl <;> simp at hax ⊢ <;> linarith
      · rcases hz with rfl | rfl <;> norm_num
    · have hj1 : j = 1 := Finset.mem_singleton.mp hj
      subst hj1
      rcases hz with rfl | rfl
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩

end MathlibExt.Geometry.MixedIntegerLinearProgram
