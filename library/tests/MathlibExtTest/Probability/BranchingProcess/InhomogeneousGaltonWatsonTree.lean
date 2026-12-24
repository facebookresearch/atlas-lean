/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Probability.BranchingProcess.InhomogeneousGaltonWatsonTree

/-! # Tests for genealogies of time-inhomogeneous Bienaymé–Galton–Watson processes -/

open MeasureTheory
open MathlibExt.Probability.FellerGenealogy MathlibExt.Probability.InhomogeneousGaltonWatsonTree

-- The steps compose in their order: `f₃ (f₂ (f₁ 0))` with `f_k z = 2 z + k` is
-- `2 (2 (2 · 0 + 1) + 2) + 3 = 11`, whereas the reverse order would give `17`.
example : stepComp (fun k (z : ℕ) => 2 * z + k) 3 0 = 11 := by decide

-- The root draws its children from `g 1`, its children from `g 2`; `g 0` is never used. Two
-- children at the root and none after give a root with two childless children.
example : bgwTree (fun d => .dirac (if d = 0 then 5 else if d = 1 then 2 else 0)) 2 =
    .dirac (.cons (CutForest.tips 2) .nil) := by
  have hm : ∀ {β : Type} [MeasurableSpace β] (f : ℕ → Measure β), Measurable f :=
    fun f => measurable_of_countable f
  simp only [bgwTree, one_ne_zero, ↓reduceIte, Nat.reduceAdd, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, Measure.dirac_bind (hm _)]
  rw [forestPower, Measure.map_dirac' (measurable_of_countable _)]
  change (forestPower (.dirac (CutForest.tips 1)) 2).map (fun c => CutForest.cons c .nil) = _
  rw [forestPower_tip, Measure.map_dirac' (measurable_of_countable _)]

-- With probability offspring laws the genealogy has a probability law.
example (n : ℕ) : IsProbabilityMeasure (bgwTree (fun _ => .dirac 1) n) :=
  isProbabilityMeasure_bgwTree fun _ _ => inferInstance
