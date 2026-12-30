/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HenonWanderingDomain
import Mathlib.Tactic

@[expose] public section

open Polynomial
open MathlibExt.Analysis.SeveralComplexVariablesShared
open MathlibExt.Dynamics.HenonWanderingDomainAMR119Problem0061Wanted

namespace MathlibExtTest.Dynamics.HenonWanderingDomain

-- The quadratic map in the standard form `(x, y) ↦ (x² + c - δ y, x)` is a complex Hénon map.
example (c δ : ℂ) (hδ : δ ≠ 0) :
    IsComplexHenonMap fun z => ![z 0 ^ 2 + c - δ * z 1, z 0] :=
  ⟨X ^ 2 + C c, δ, 1, by rw [natDegree_X_pow_add_C], hδ, one_ne_zero, fun z => by simp⟩

-- An elementary map is not: its first coordinate has degree one.
example : ¬ IsComplexHenonMap fun z => ![z 0 - z 1, z 0] := by
  rintro ⟨p, a, b, hp, -, -, h⟩
  have h1 : ∀ x : ℂ, p.eval x = x := fun x => by simpa using (congrFun (h ![x, 0]) 0).symm
  have h2 : p = X := Polynomial.funext fun x => by rw [h1, eval_X]
  rw [h2, natDegree_X] at hp
  omega

-- A Hénon map is injective, so the images of a wandering domain are again pairwise disjoint.
example {F : (Fin 2 → ℂ) → Fin 2 → ℂ} (hF : IsComplexHenonMap F) : Function.Injective F := by
  obtain ⟨p, a, b, -, ha, hb, h⟩ := hF
  intro u v huv
  rw [h u, h v] at huv
  have h1 : u 0 = v 0 := by simpa [hb] using congrFun huv 1
  have h0 : u 1 = v 1 := by simpa [h1, ha] using congrFun huv 0
  ext i
  fin_cases i
  · exact h1
  · exact h0

-- Some complex Hénon map has a point of the Fatou set whose component never meets its first image.
example : ∃ F, IsComplexHenonMap F ∧ ∃ z ∈ fatouSet F,
    Disjoint (connectedComponentIn (fatouSet F) z)
      (F '' connectedComponentIn (fatouSet F) z) := by
  obtain ⟨F, hF, z, hz, h⟩ := henonWanderingDomainExists_holds
  exact ⟨F, hF, z, hz, by simpa using h 0 1 zero_ne_one⟩

end MathlibExtTest.Dynamics.HenonWanderingDomain
