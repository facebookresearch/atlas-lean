/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.DonskerVector

/-!
# Checks for the vector-valued Donsker theorem

The coordinates of the interpolated path are the real polygonal processes, and the joint law of two
coordinates at time one converges to the law of two independent Brownian coordinates.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.DonskerWanted MathlibExt.Probability.DonskerVector
open scoped NNReal

namespace MathlibExtTest.Probability.DonskerVector

-- At time one every coordinate of the path is its normalized partial sum.
example {Ω ι : Type*} (N : ℕ) (hN : N ≠ 0) (X : ι → ℕ → Ω → ℝ) (ω : Ω) (k : ι) :
    donskerPath N X ω ⟨1, zero_le_one, le_rfl⟩ k =
      (∑ j ∈ Finset.range N, X k j ω) / Real.sqrt N := by
  change donskerProcess N (X k) ω _ = _
  simpa using donskerProcess_apply_eq N (X k) ω ⟨1, zero_le_one, le_rfl⟩ hN

-- Without steps the path is zero.
example {Ω ι : Type*} (X : ι → ℕ → Ω → ℝ) (ω : Ω) (t : Set.Icc (0 : ℝ) 1) :
    donskerPath 0 X ω t = 0 := by
  ext k
  change donskerProcess 0 (X k) ω t = 0
  simp [donskerProcess]

-- Joint convergence of two coordinates at time one, for the coordinates of a plane walk.
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (X : Fin 2 → ℕ → Ω → ℝ)
    (hMeas : ∀ k j, Measurable (X k j)) (hIndep : iIndepFun (fun j ω k => X k j ω) P)
    (hIdent : ∀ j, IdentDistrib (fun ω k => X k j ω) (fun ω k => X k 0 ω) P P)
    (hL2 : ∀ k, MemLp (X k 0) 2 P) (hMean : ∀ k, ∫ ω, X k 0 ω ∂P = 0)
    (hCov : ∀ k l, ∫ ω, X k 0 ω * X l 0 ω ∂P = if k = l then 1 else 0)
    (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (hB : ∀ k, IsBrownianReal (B k) P')
    (hBind : iIndepFun (fun k ω t => B k t ω) P') :
    TendstoInDistribution (fun N ω => ((∑ j ∈ Finset.range N, X 0 j ω) / Real.sqrt N,
      (∑ j ∈ Finset.range N, X 1 j ω) / Real.sqrt N)) atTop (fun ω => (B 0 1 ω, B 1 1 ω))
      (fun _ => P) P' := by
  obtain ⟨Z, hZ, h⟩ := exists_tendstoInDistribution_donskerPath X hMeas hIndep hIdent hL2 hMean
    hCov B hB hBind
  let e : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) → ℝ × ℝ := fun f =>
    (f ⟨1, zero_le_one, le_rfl⟩ 0, f ⟨1, zero_le_one, le_rfl⟩ 1)
  have he : Continuous e := by fun_prop
  refine (h.continuous_comp he).congr (fun N => ae_of_all _ fun ω => ?_) ?_
  · have hc : ∀ k, donskerPath N X ω ⟨1, zero_le_one, le_rfl⟩ k =
        (∑ j ∈ Finset.range N, X k j ω) / Real.sqrt N := fun k => by
      change donskerProcess N (X k) ω _ = _
      rcases eq_or_ne N 0 with rfl | hN
      · simp [donskerProcess]
      · simpa using donskerProcess_apply_eq N (X k) ω ⟨1, zero_le_one, le_rfl⟩ hN
    exact Prod.ext (hc 0) (hc 1)
  · filter_upwards [hZ] with ω hω
    exact Prod.ext (hω _ 0) (hω _ 1)

end MathlibExtTest.Probability.DonskerVector
