/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.Epidemiology.SIRIncidenceFit

/-!
# Boundary cases and time changes for SIR incidence fits
-/

open MathlibExt.Biology.Epidemiology.SIR.IncidenceFit

example (ρ τ : ℝ) : ¬ IsWholeLineEpidemic ρ τ (fun _ => 1) (fun _ => 0) := by
  rintro ⟨_, ⟨t, ht⟩, _⟩
  exact ht rfl

example (f : ℝ → ℝ) (M m : ℝ) : ¬ GoodFit f M m 0 := fun h => lt_irrefl _ h.2.1

example (f : ℝ → ℝ) (m s : ℝ) : ¬ GoodFit f 0 m s := fun h => lt_irrefl _ h.1.1

example {ρ M s : ℝ} {S I : ℝ → ℝ} (h : IsWholeLineEpidemic ρ 1 S I)
    (hf : GoodFit (fun t => -deriv S t) M 0 s) :
    GoodFit (fun t => -deriv (fun u => S ((u - 3) / 2)) t) M 3 (2 * s) :=
  (incidenceSymmetries h hf.1 (by norm_num : (0 : ℝ) < 2) 3).2.2 s hf

example (ρ : Fin 0 → Fin 0 → ℝ) (τ : Fin 0 → ℝ) (S I : Fin 0 → ℝ → ℝ) :
    ¬ IsGroupEpidemic ρ τ S I := by
  rintro ⟨⟨i, _⟩, _⟩
  exact Fin.elim0 i
