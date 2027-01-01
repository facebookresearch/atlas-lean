/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.RibosomeFlowRing
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Optimal total occupancy on a ring

The target concerns the equilibrium on each conserved level, the slope of the common
flux and its unique maximum.
-/

public section

namespace Biology.RibosomeFlowRing

open Filter MeasureTheory Set Topology

/-- For $n \ge 2$ sites with positive rates, the ring has exactly one equilibrium $e(s)$
in the unit cube at each total occupancy $s \in [0,n]$. Its edge fluxes all equal $R(s)$.
Every forward solution in the cube starting with total occupancy $s$ retains that total
and converges to $e(s)$. Time derivatives at zero are taken from the right.

For Lebesgue-almost every $s \in [0,n]$, $R$ has a derivative whose sign is that of
$\prod_i(1-e_i(s)) - \prod_i e_i(s)$. There is a unique maximizer $s^*$ on $[0,n]$,
and it lies in $(0,n)$. At $s^*$ the two products agree and
$R(s^*)^n = (\prod_i \lambda_i)(\prod_i e_i(s^*))^2$.

Source: ATLAS, *Optimal total density of the ribosome flow model on a ring* (model,
Propositions 5 and 1). -/
theorem_wanted optimal_total_density (n : ℕ) (hn : 2 ≤ n)
    (rates : Fin n → ℝ) (hrates : ∀ i, 0 < rates i) :
    letI : NeZero n := ⟨by omega⟩
    ∃ (e : ℝ → Fin n → ℝ) (R : ℝ → ℝ),
      (∀ s ∈ Icc (0 : ℝ) n,
        e s ∈ Icc 0 1 ∧ (∑ i, e s i) = s ∧ vectorField rates (e s) = 0 ∧
        (∀ y ∈ Icc (0 : Fin n → ℝ) 1, (∑ i, y i) = s → vectorField rates y = 0 →
          y = e s) ∧
        (∀ i, flux rates (e s) i = R s) ∧
        (∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => vectorField rates) (Ici 0) →
          (∀ t ≥ 0, x t ∈ Icc 0 1) → (∑ i, x 0 i) = s →
          (∀ t ≥ 0, (∑ i, x t i) = s) ∧ Tendsto x atTop (𝓝 (e s)))) ∧
      (∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) n), ∃ d, HasDerivAt R d s ∧
        Real.sign d = Real.sign ((∏ i, (1 - e s i)) - ∏ i, e s i)) ∧
      ∃ sOpt ∈ Ioo (0 : ℝ) n,
        (∀ s ∈ Icc (0 : ℝ) n, s ≠ sOpt → R s < R sOpt) ∧
        (∏ i, e sOpt i) = (∏ i, (1 - e sOpt i)) ∧
        R sOpt ^ n = (∏ i, rates i) * (∏ i, e sOpt i) ^ 2

end Biology.RibosomeFlowRing
