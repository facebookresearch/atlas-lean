/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.CorrelatedEquilibriaSaddle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

open WantedExt.Biology.WilsonCowanStabilityWanted
open WantedExt.Biology.CorrelatedEquilibriaSaddleWanted
open scoped ContDiff

noncomputable section

private abbrev model (α I : ℝ) (f : ℝ → ℝ) :=
  momentField 1 (fun _ _ => 1) (fun _ => α) (fun _ => I) (fun _ => f)

private lemma square_deriv : deriv (fun z : ℝ => z ^ 2) = fun z => 2 * z := by
  funext x
  simp

-- For a quadratic gain there is exactly one correlation above mean one. It is a saddle.
example : (∀ Δ : ℝ, model 2 0 (fun z => z ^ 2) (state 1 Δ) = 0 ↔ Δ = 1) ∧
    (jacobian (model 2 0 (fun z => z ^ 2)) (state 1 1)).det = -4 ∧
    ¬AsymptoticallyStable (model 2 0 (fun z => z ^ 2)) (state 1 1) := by
  have h := correlated_equilibria_saddle_structure 2 1 0 (fun z => z ^ 2) (by norm_num)
    (contDiff_id.pow 2)
  have hc := (h.2.2.1 1 (by norm_num [square_deriv]) (by norm_num [square_deriv])).1
  have ht (Δ : ℝ) : model 2 0 (fun z => z ^ 2) (state 1 Δ) = 0 ↔ Δ = 1 := by
    convert hc Δ using 2
    norm_num [square_deriv]
  have hx := (ht 1).mpr rfl
  have hj := (h.2.1 1 1 hx one_ne_zero).2.2.2.2.2.2.1
  refine ⟨ht, ?_, (h.2.2.2.2.1 1 1 zero_le_one zero_lt_one hx).1⟩
  norm_num [square_deriv] at hj
  exact hj

-- The same flat gain derivative gives an entire line of equilibria at zero offset and
-- no equilibria at unit offset, despite the same critical-slope condition in both cases.
example (ν Δ : ℝ) : (model 1 0 id (state ν Δ) = 0 ∧
    (characteristic (jacobian (model 1 0 id) (state ν Δ))).IsRoot 0) ∧
    model 1 1 id (state ν Δ) ≠ 0 := by
  have flat (I : ℝ) := (correlated_equilibria_saddle_structure 1 1 I id zero_lt_one
    contDiff_id).2.2.2.1 ν (by simp) (by simp [deriv_id'])
  exact ⟨(flat 0).1 (by simp) Δ, (flat 1).2 (by simp) Δ⟩

-- The no-cycle conclusion also covers solutions on the boundary of zero correlation.
example {T : ℝ} {u : ℝ → MomentIndex 1 → ℝ} (hT : 0 < T) (hp : Function.Periodic u T)
    (hu : IsIntegralCurve u (fun _ => model 2 0 (fun z => z ^ 2)))
    (hm : ∀ t, 0 ≤ u t (.inl 0)) (hk : ∀ t, u t (.inr ⟨(0, 0), le_rfl⟩) = 0)
    (t : ℝ) : u t = u 0 := by
  have h := (correlated_equilibria_saddle_structure 2 1 0 (fun z => z ^ 2) (by norm_num)
    (contDiff_id.pow 2)).2.2.2.2.2
  have hn := h (fun s _ => by norm_num [square_deriv]) T u hT hp hu
    (fun s => ⟨hm s, (hk s).ge⟩)
  exact not_ne_iff.mp (fun hne => hn ⟨t, 0, hne⟩)
