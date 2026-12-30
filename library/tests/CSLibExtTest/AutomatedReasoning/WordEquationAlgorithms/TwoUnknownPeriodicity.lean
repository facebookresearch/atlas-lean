/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.TwoUnknownPeriodicity

/-!
# Tests for the periodicity of solutions in two unknowns

Two nontrivial equations, one of which forces an empty image, and a nonperiodic substitution that
solves only trivial equations. The conclusion fails for a trivial equation and for an equation in
three unknowns.
-/

namespace Cslib.AutomatedReasoning.ConstantFreeWordEquations

-- The images under a periodic substitution commute.
private theorem append_comm_of_isPeriodicSubstitution {V α : Type*} {σ : V → List α}
    (h : IsPeriodicSubstitution σ) (x y : V) : σ x ++ σ y = σ y ++ σ x := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨m, hm⟩ := ht x
  obtain ⟨n, hn⟩ := ht y
  rw [hm, hn, ← List.flatten_append, ← List.flatten_append, ← List.replicate_add,
    ← List.replicate_add, Nat.add_comm]

-- The words `ab` and `abab` solve `x y x = y y`.
example : IsPeriodicSubstitution fun x : Fin 2 => if x = 0 then "ab".toList else "abab".toList :=
  Equation.isPeriodicSubstitution_of_satisfiedBy (e := .ofWords [0, 1, 0] [1, 1])
    (by simp [Equation.IsTrivial, Equation.ofWords]) (by simp)

-- The equation `x y = y` forces the image of `x` to be empty and allows any image of `y`.
example (w : List ℕ) : IsPeriodicSubstitution fun x : Fin 2 => if x = 0 then [] else w :=
  Equation.isPeriodicSubstitution_of_satisfiedBy (e := .ofWords [0, 1] [1])
    (by simp [Equation.IsTrivial, Equation.ofWords]) (by simp)

-- The words `ab` and `a` do not commute, so two different products of them are never equal.
example {u v : List (Fin 2)}
    (h : (u.flatMap fun x => if x = 0 then [true, false] else [true]) =
      v.flatMap fun x => if x = 0 then [true, false] else [true]) : u = v := by
  by_contra hne
  have hp := Equation.isPeriodicSubstitution_of_satisfiedBy (e := .ofWords u v)
    (fun he => hne (List.map_injective_iff.mpr Sum.inr_injective he)) (by simpa using h)
  exact absurd (append_comm_of_isPeriodicSubstitution hp 0 1) (by decide)

-- The trivial equation `x y = x y` has a nonperiodic solution.
example : (Equation.ofWords [0, 1] [0, 1] : Equation (Fin 2)).SatisfiedBy (fun x => [x]) ∧
    ¬ IsPeriodicSubstitution (fun x : Fin 2 => [x]) :=
  ⟨by simp, fun h => absurd (append_comm_of_isPeriodicSubstitution h 0 1) (by decide)⟩

-- The nontrivial equation `x y z = z y x` in three unknowns has a nonperiodic solution.
example : ∃ (e : Equation (Fin 3)) (σ : Fin 3 → List Bool),
    ¬ e.IsTrivial ∧ e.SatisfiedBy σ ∧ ¬ IsPeriodicSubstitution σ :=
  ⟨.ofWords [0, 1, 2] [2, 1, 0], fun x => [decide (x = 1)],
    by simp [Equation.IsTrivial, Equation.ofWords], by simp,
    fun h => absurd (append_comm_of_isPeriodicSubstitution h 0 1) (by decide)⟩

end Cslib.AutomatedReasoning.ConstantFreeWordEquations
