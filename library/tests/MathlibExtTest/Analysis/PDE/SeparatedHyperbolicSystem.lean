/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.SeparatedHyperbolicSystem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

open MathlibExt.Analysis.PDE.SeparatedHyperbolicSystem Set

-- Both formulations are vacuous for an empty family.
example (lam α : Fin 0 → ℝ) (f V : Fin 0 → ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    SeparatedHyperbolicEquationsOn lam α f V Ω ∧ IsSeparatedHyperbolicSolutionOn lam α f V Ω :=
  ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩

-- With speed 2 and damping 4, the profile x + 3t needs forcing 5 + 4(x + 3t).
-- This distinguishes the two partials and the signs of the transport and damping terms.
example (Ω : Set (ℝ × ℝ)) :
    IsSeparatedHyperbolicSolutionOn (n := 1) (fun _ ↦ 2) (fun _ ↦ 4)
      (fun _ p ↦ 5 + 4 * (p.1 + 3 * p.2)) (fun _ p ↦ p.1 + 3 * p.2) Ω := by
  apply (isSeparatedHyperbolicSolutionOn_iff (by intro _ _ _; fun_prop)).mpr
  intro j x t _
  have ht : HasDerivAt (fun s : ℝ ↦ x + 3 * s) 3 t := by
    simpa using ((hasDerivAt_id t).const_mul 3).const_add x
  have hx : HasDerivAt (fun y : ℝ ↦ y + 3 * t) 1 x := (hasDerivAt_id x).add_const _
  dsimp
  rw [ht.deriv, hx.deriv]
  ring

-- Even a profile without any regularity is transported along the lines x - λt = c.
example {n : ℕ} (lam : Fin n → ℝ) (u : Fin n → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsSeparatedHyperbolicSolutionOn lam 0 0 (fun j p ↦ u j (p.1 - lam j * p.2)) Ω := by
  intro j c t _
  simpa using hasDerivAt_const t (u j c)

-- The foot of a characteristic lies at (x - λt, 0), even for negative time or zero speed.
example {n : ℕ} {lam α : Fin n → ℝ} {f V : Fin n → ℝ × ℝ → ℝ}
    (h : IsSeparatedHyperbolicSolutionOn lam α f V univ) {j : Fin n} (hα : α j = 0)
    (hf : f j = 0) (x t : ℝ) : V j (x, t) = V j (x - lam j * t, 0) :=
  h.apply_eq_of_sub_mul_eq hα (by simp [hf]) (by ring) (fun _ _ ↦ mem_univ _)

-- On the upper half-plane no condition is needed on the forcing at negative times.
example {n : ℕ} {lam α : Fin n → ℝ} {f V : Fin n → ℝ × ℝ → ℝ}
    (h : IsSeparatedHyperbolicSolutionOn lam α f V {p | 0 ≤ p.2}) {j : Fin n}
    (hα : α j = 0) (hf : ∀ p : ℝ × ℝ, 0 ≤ p.2 → f j p = 0) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    V j (x, t) = V j (x - lam j * t, 0) :=
  h.apply_eq_of_sub_mul_eq hα hf (by ring) fun _ hr ↦ (le_min ht le_rfl).trans hr.1
