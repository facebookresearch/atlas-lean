/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProbabilisticLoopDistance

/-!
# Tests for distance accumulation along probabilistic loops

Examples of `totalVariationDist_foldl_comp_le` and `totalVariationDist_foldl_comp_le_mul`: loops
with identical bodies, a fixed body iterated $t$ times, and three steps with step-dependent
bounds.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.TotalVariationDistance MathlibExt.Probability.ProbabilisticLoopDistance

variable {X : Type*} [MeasurableSpace X]

-- Identical loop bodies: the two final laws are at distance at most `0`.
example {t : ℕ} (K : Fin t → Kernel X X) [∀ i, IsMarkovKernel (K i)] (μ : ProbabilityMeasure X) :
    totalVariationDist
        ((Fin.foldl t (fun (ν : ProbabilityMeasure X) i =>
          (⟨K i ∘ₘ (ν : Measure X), inferInstance⟩ : ProbabilityMeasure X)) μ :
            ProbabilityMeasure X) : Measure X)
        ((Fin.foldl t (fun (ν : ProbabilityMeasure X) i =>
          (⟨K i ∘ₘ (ν : Measure X), inferInstance⟩ : ProbabilityMeasure X)) μ :
            ProbabilityMeasure X) : Measure X) ≤
      t * 0 :=
  totalVariationDist_foldl_comp_le_mul K K (fun _ _ => totalVariationDist_self.le) μ

-- A fixed body `κ` replaced by an `ε`-close body `κ'` in a loop of `t` steps.
example {t : ℕ} (κ κ' : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κ'] {ε : ℝ}
    (h : ∀ x, totalVariationDist (κ x) (κ' x) ≤ ε) (μ : ProbabilityMeasure X) :
    totalVariationDist
        ((Fin.foldl t (fun (ν : ProbabilityMeasure X) (_ : Fin t) =>
          (⟨κ ∘ₘ (ν : Measure X), inferInstance⟩ : ProbabilityMeasure X)) μ :
            ProbabilityMeasure X) : Measure X)
        ((Fin.foldl t (fun (ν : ProbabilityMeasure X) (_ : Fin t) =>
          (⟨κ' ∘ₘ (ν : Measure X), inferInstance⟩ : ProbabilityMeasure X)) μ :
            ProbabilityMeasure X) : Measure X) ≤
      t * ε :=
  totalVariationDist_foldl_comp_le_mul (fun _ => κ) (fun _ => κ') (fun _ => h) μ

-- With step-dependent bounds `ε i` the bound is their sum.
example (K K' : Fin 3 → Kernel X X) [∀ i, IsMarkovKernel (K i)] [∀ i, IsMarkovKernel (K' i)]
    (ε : Fin 3 → ℝ) (hε : ∀ i x, totalVariationDist (K i x) (K' i x) ≤ ε i)
    (μ : ProbabilityMeasure X) :
    totalVariationDist
        ((Fin.foldl 3 (fun (ν : ProbabilityMeasure X) i =>
          (⟨K i ∘ₘ (ν : Measure X), inferInstance⟩ : ProbabilityMeasure X)) μ :
            ProbabilityMeasure X) : Measure X)
        ((Fin.foldl 3 (fun (ν : ProbabilityMeasure X) i =>
          (⟨K' i ∘ₘ (ν : Measure X), inferInstance⟩ : ProbabilityMeasure X)) μ :
            ProbabilityMeasure X) : Measure X) ≤
      ε 0 + ε 1 + ε 2 :=
  (totalVariationDist_foldl_comp_le K K' ε hε μ).trans_eq (Fin.sum_univ_three ε)
