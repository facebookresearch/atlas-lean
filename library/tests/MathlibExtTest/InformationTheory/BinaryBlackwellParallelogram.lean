/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryBlackwellParallelogram
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open InformationTheory Set

/-- The law on `Bool` with success probability `p`. -/
private noncomputable def law (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (cond b p (1-p))) (by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
      ← ENNReal.ofReal_add hp.1 (by linarith [hp.2])]
    simp)

private lemma law_true (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) : (law p hp true).toReal = p := by
  simp [law, PMF.ofFintype_apply, ENNReal.toReal_ofReal hp.1]

/-- The public criterion, read on the laws `law p₀`, `law p₁`, `law q₀`, `law q₁`. -/
private lemma crit {p₀ p₁ q₀ q₁ : ℝ} (hp₀ : p₀ ∈ Icc (0:ℝ) 1) (hp₁ : p₁ ∈ Icc (0:ℝ) 1)
    (hq₀ : q₀ ∈ Icc (0:ℝ) 1) (hq₁ : q₁ ∈ Icc (0:ℝ) 1) (hlt : p₀ < p₁) :
    (binaryTestingRegion (law q₀ hq₀) (law q₁ hq₁) ⊆ binaryTestingRegion (law p₀ hp₀) (law p₁ hp₁)
      ↔ p₁*q₀-p₀*q₁ ∈ Icc 0 (p₁-p₀) ∧ (1-p₀)*q₁-(1-p₁)*q₀ ∈ Icc 0 (p₁-p₀)) ∧
    ∀ u v : ℝ, (u ∈ Icc (0:ℝ) 1 ∧ v ∈ Icc (0:ℝ) 1 ∧ (1-p₀)*u+p₀*v = q₀ ∧ (1-p₁)*u+p₁*v = q₁) ↔
      p₁*q₀-p₀*q₁ ∈ Icc 0 (p₁-p₀) ∧ (1-p₀)*q₁-(1-p₁)*q₀ ∈ Icc 0 (p₁-p₀) ∧
        u = (p₁*q₀-p₀*q₁)/(p₁-p₀) ∧ v = ((1-p₀)*q₁-(1-p₁)*q₀)/(p₁-p₀) := by
  have h := binary_blackwell_parallelogram (law p₀ hp₀) (law p₁ hp₁) (law q₀ hq₀) (law q₁ hq₁)
    (by rw [law_true, law_true]; exact hlt)
  simp only [law_true] at h
  exact ⟨h.1.trans h.2.1, h.2.2⟩

-- Symmetric source parameters 1/4 and 3/4 cannot produce the sharper 1/8 and 7/8.
-- The same source can produce 3/8 and 5/8, with a unique noisy postprocessing.
example : ¬ binaryTestingRegion (law (1/8) (by norm_num)) (law (7/8) (by norm_num)) ⊆
      binaryTestingRegion (law (1/4) (by norm_num)) (law (3/4) (by norm_num)) ∧
    ∀ u v : ℝ, (u ∈ Icc (0:ℝ) 1 ∧ v ∈ Icc (0:ℝ) 1 ∧
      (1-1/4)*u+(1/4)*v = 3/8 ∧ (1-3/4)*u+(3/4)*v = 5/8) ↔ u = 1/4 ∧ v = 3/4 := by
  constructor
  · intro h
    have k := (crit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.mp h
    norm_num [Set.mem_Icc] at k
  · intro u v
    have k := (crit (p₀ := 1/4) (p₁ := 3/4) (q₀ := 3/8) (q₁ := 5/8) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2 u v
    norm_num [Set.mem_Icc] at k ⊢
    exact k

-- Identity: every experiment's region contains itself, through the kernel `(0, 1)`.
example : binaryTestingRegion (law (1/4) (by norm_num)) (law (3/4) (by norm_num)) ⊆
      binaryTestingRegion (law (1/4) (by norm_num)) (law (3/4) (by norm_num)) ∧
    ∀ u v : ℝ, (u ∈ Icc (0:ℝ) 1 ∧ v ∈ Icc (0:ℝ) 1 ∧
      (1-1/4)*u+(1/4)*v = 1/4 ∧ (1-3/4)*u+(3/4)*v = 3/4) ↔ u = 0 ∧ v = 1 := by
  have h := crit (p₀ := 1/4) (p₁ := 3/4) (q₀ := 1/4) (q₁ := 3/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h.1.mpr (by norm_num), fun u v => ?_⟩
  have k := h.2 u v
  norm_num [Set.mem_Icc] at k ⊢
  exact k

-- Bit flip: the region of `(3/4, 1/4)` is contained in that of `(1/4, 3/4)`, through the
-- kernel `(1, 0)`.
example : binaryTestingRegion (law (3/4) (by norm_num)) (law (1/4) (by norm_num)) ⊆
      binaryTestingRegion (law (1/4) (by norm_num)) (law (3/4) (by norm_num)) ∧
    ∀ u v : ℝ, (u ∈ Icc (0:ℝ) 1 ∧ v ∈ Icc (0:ℝ) 1 ∧
      (1-1/4)*u+(1/4)*v = 3/4 ∧ (1-3/4)*u+(3/4)*v = 1/4) ↔ u = 1 ∧ v = 0 := by
  have h := crit (p₀ := 1/4) (p₁ := 3/4) (q₀ := 3/4) (q₁ := 1/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h.1.mpr (by norm_num), fun u v => ?_⟩
  have k := h.2 u v
  norm_num [Set.mem_Icc] at k ⊢
  exact k

-- A deterministic source `(0, 1)` produces the constant target `(1/3, 1/3)`.
example : binaryTestingRegion (law (1/3) (by norm_num)) (law (1/3) (by norm_num)) ⊆
    binaryTestingRegion (law 0 (by norm_num)) (law 1 (by norm_num)) :=
  (crit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.mpr
    (by norm_num)

-- One bound fails at a time: from `(1/4, 3/4)`, the target `(0, 1/2)` has a negative first
-- determinant and the target `(1/2, 1)` has a second determinant above `1/2`.
example : ¬ binaryTestingRegion (law 0 (by norm_num)) (law (1/2) (by norm_num)) ⊆
      binaryTestingRegion (law (1/4) (by norm_num)) (law (3/4) (by norm_num)) ∧
    ¬ binaryTestingRegion (law (1/2) (by norm_num)) (law 1 (by norm_num)) ⊆
      binaryTestingRegion (law (1/4) (by norm_num)) (law (3/4) (by norm_num)) := by
  constructor
  · intro h
    have k := (crit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.mp h
    norm_num [Set.mem_Icc] at k
  · intro h
    have k := (crit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.mp h
    norm_num [Set.mem_Icc] at k
