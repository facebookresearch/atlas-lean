/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DetectionDelay
import Domains.Biology.CancerGenomics.DetectionDelay.Barrier
import Domains.Biology.CancerGenomics.DetectionDelay.BoxEstimate
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Detection delay tests

A quadratic majorant for constant input tests both conclusions, including a
strict-after-start hit at the threshold. The other examples exercise the shifted
process, a degenerate grid, and the reflected coefficients at the edge of the core.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE
open Domains.Biology.CancerGenomics.DetectionDelay
open WantedExt.Biology.CancerGenomics.BiomarkerSheddingSDEWanted

example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    (k : ℝ≥0 → ℝ → ℝ≥0∞)
    (hk : ∀ a x, x ∈ Ioc (0 : ℝ) 1 → ∀ C,
      IsSolutionFrom P F W (fun _ => 1 / 2) (1 / 2) (fun y => 1 * y) a x C →
        k a x = ∫⁻ ω, detectionDelay C a ω ∂P) :
    k 2 (1 / 2) ≤ ENNReal.ofReal (7 / 4) ∧ k 2 1 = 0 := by
  let u := fun (_ : ℝ) (x : ℝ) => (1 - x) * (3 + x)
  have hu : IsBackwardSolution (fun _ => 1 / 2) (1 / 2) 1 u := by
    refine ⟨by unfold u; fun_prop, by simp [u], fun _ _ => 0, fun _ x => -2 - 2 * x,
      fun _ _ => -2, continuousOn_const, by fun_prop, continuousOn_const, ?_⟩
    intro t _ x _
    have h := hasDerivAt_id' x
    refine ⟨(hasDerivAt_const t (u t x)).hasDerivWithinAt, ?_, ?_, ?_⟩
    · convert (h.const_sub 1).mul (h.const_add 3) using 1
      ring
    · convert (h.const_mul 2).const_sub (-2) using 1
      ring
    · ring
  have hn : ∀ t ≥ 0, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ u t x := fun _ _ x hx =>
    mul_nonneg (sub_nonneg.mpr hx.2.le) (add_nonneg (by norm_num) hx.1.le)
  have h := meanDetectionTime_minimal hW hWc hWF hInd (f := fun _ => 1 / 2) contDiff_const
    (fun _ _ => by norm_num) (η := 1 / 2) (by norm_num) (σ := 1) one_pos k hk
  obtain ⟨hf, hs⟩ := h.2 ⟨u, hu, hn⟩
  constructor
  · have e : u 2 (1 / 2) = 7 / 4 := by norm_num [u]
    rw [← e]
    exact h.1 u hu hn 2 _ (by constructor <;> norm_num)
  · have he := hs.2.1 2 (by norm_num)
    rw [← ENNReal.ofReal_toReal (hf 2 1 (right_mem_Ioc.mpr one_pos))]
    norm_num at he
    rw [he, ENNReal.ofReal_zero]

example {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    started W (fun _ => 1) 3 1 2 (1 / 2) 1 ω = 1 / 2 :=
  started_before (by norm_num) _ _ _ _ _ _

example (w : ℝ → ℝ) (j k : ℕ) : jump 0 w j k = 0 := by simp [jump, mesh]

example (b : Cylinder (fun _ => 1) 3 1 2) :
    b.H 0 (1 / 2) = -weight (fun _ => 1) 3 1 2 (-1 / 2) := by
  have h := (b.data.core 0 (by constructor <;> norm_num) (-1 / 2)
    (by constructor <;> norm_num)).1
  have ho := (b.data.symmetry 0 (-1 / 2)).1.2
  have hs := b.data.source 2 (by constructor <;> norm_num) (-1 / 2) (by constructor <;> norm_num)
  rw [sub_self, h, mul_one] at hs
  rw [hs, neg_div, neg_neg] at ho
  rw [neg_div]
  exact ho
