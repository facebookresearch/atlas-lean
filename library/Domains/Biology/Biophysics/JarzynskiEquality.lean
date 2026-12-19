/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Domains.Biology.Biophysics.JarzynskiEqualityMeasurePreservingFlow

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Energy balance for isolated Hamiltonian systems

`WantedExt.Biology.Biophysics.JarzynskiEqualityWanted.work` defines the work along a switched
Hamiltonian trajectory. The private lemma
`WantedExt.Biology.Biophysics.JarzynskiEqualityWanted.hamiltonianField_energy` proves that the
spatial energy derivative annihilates the Hamiltonian field. The chain rule and the fundamental
theorem of calculus then give energy balance under the standing hypotheses: joint `C²`
regularity, positive inverse temperature and switching time, a flow with surjective time slices,
and integrable endpoint Boltzmann factors.

## Main results

* `WantedExt.Biology.Biophysics.JarzynskiEqualityWanted.work_eq`: work equals the final energy
  minus the initial energy.

Sources: C. Jarzynski, "Nonequilibrium equality for free energy differences", Phys. Rev. Lett.
78 (1997) 2690–2693, Eqs. (2a), (3) and the isolated-system argument (arXiv:cond-mat/9610209).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.JarzynskiEqualityWanted

open MeasureTheory

variable {d : ℕ}

/-- The work `W(z₀) = ∫_0^{t_s} (1/t_s) ∂_λ H_{t/t_s}(φ_t z₀) dt` along the trajectory from
`z₀` (Jarzynski 1997, Eq. (3)). -/
noncomputable def work (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (z₀ : PhaseSpace d) : ℝ :=
  ∫ t in (0 : ℝ)..ts, (1 / ts) * deriv (fun l => H l (φ t z₀)) (t / ts)

private lemma hamiltonianField_energy (H : ℝ → PhaseSpace d → ℝ) (ts t : ℝ)
    (z : PhaseSpace d) (hH : DifferentiableAt ℝ (H (t / ts)) z) :
    fderiv ℝ (H (t / ts)) z (hamiltonianField H ts t z) = 0 := by
  let D := fderiv ℝ (H (t / ts)) z
  let Q := D.comp (ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin d → ℝ))
  let P := D.comp (ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ))
  have hp : ∀ i, (hamiltonianField H ts t z).1 i = P (Pi.single i 1) := by
    intro i
    have hd := hH.hasFDerivAt.comp z.2
      ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2))
    simpa [hamiltonianField, P, D, Function.comp_def] using
      congrArg (fun L => L (Pi.single i 1)) hd.fderiv
  have hq : ∀ i, (hamiltonianField H ts t z).2 i = -Q (Pi.single i 1) := by
    intro i
    have hd := hH.hasFDerivAt.comp z.1
      ((hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1))
    simpa [hamiltonianField, Q, D, Function.comp_def] using
      congrArg (fun L => -L (Pi.single i 1)) hd.fderiv
  have hsplit : ∀ v : PhaseSpace d, D v = Q v.1 + P v.2 := by
    intro v
    change D v = D (v.1, 0) + D (0, v.2)
    rw [← map_add]
    simp
  change D (hamiltonianField H ts t z) = 0
  rw [hsplit, pi_eq_sum_univ' (hamiltonianField H ts t z).1, map_sum,
    pi_eq_sum_univ' (hamiltonianField H ts t z).2, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp_rw [hp, hq, neg_mul, mul_comm (Q _) (P _)]
  rw [Finset.sum_neg_distrib]
  exact add_neg_cancel _

/-- **Energy balance** (Jarzynski 1997, isolated case). Under the standing hypotheses
(`Hypotheses`), for every initial point `z₀` the work equals the change of energy:
`W(z₀) = H_1(φ_{t_s} z₀) - H_0(z₀)`.

Source: Jarzynski (1997), isolated-system argument. -/
public theorem work_eq (H : ℝ → PhaseSpace d → ℝ) (β ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (h : Hypotheses H β ts φ) (z₀ : PhaseSpace d) :
    work H ts φ z₀ = H 1 (φ ts z₀) - H 0 z₀ := by
  let J : ℝ × PhaseSpace d → ℝ := fun x => H x.1 x.2
  have hJ : Differentiable ℝ J := h.contDiff.differentiable two_ne_zero
  have hφ : ContinuousOn (fun t => φ t z₀) (Set.Icc 0 ts) :=
    fun t ht => ((h.isFlow.1 z₀).2 t ht).continuousWithinAt
  have hc : ContinuousOn (fun t => (t / ts, φ t z₀)) (Set.Icc 0 ts) :=
    (continuous_id.div_const ts).continuousOn.prodMk hφ
  have hparam : ∀ t, HasDerivAt (fun l => H l (φ t z₀))
      (fderiv ℝ J (t / ts, φ t z₀) (1, 0)) (t / ts) := by
    intro t
    exact (hJ _).hasFDerivAt.comp_hasDerivAt (t / ts)
      ((hasDerivAt_id (t / ts)).prodMk (hasDerivAt_const (t / ts) (φ t z₀)))
  have hspace : ∀ t, HasFDerivAt (H (t / ts))
      ((fderiv ℝ J (t / ts, φ t z₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (PhaseSpace d))) (φ t z₀) := by
    intro t
    exact (hJ _).hasFDerivAt.comp (φ t z₀)
      ((hasFDerivAt_const (𝕜 := ℝ) (t / ts) (φ t z₀)).prodMk
        (hasFDerivAt_id (φ t z₀)))
  have hd : ∀ t ∈ Set.Icc 0 ts,
      HasDerivWithinAt (fun s => H (s / ts) (φ s z₀))
        ((1 / ts) * deriv (fun l => H l (φ t z₀)) (t / ts)) (Set.Icc 0 ts) t := by
    intro t ht
    have hz := hamiltonianField_energy H ts t (φ t z₀) (hspace t).differentiableAt
    rw [(hspace t).fderiv] at hz
    change fderiv ℝ J (t / ts, φ t z₀) (0, hamiltonianField H ts t (φ t z₀)) = 0 at hz
    have hpair := ((hasDerivAt_id t).div_const ts).hasDerivWithinAt.prodMk
      ((h.isFlow.1 z₀).2 t ht)
    have hchain := (hJ _).hasFDerivAt.comp_hasDerivWithinAt t hpair
    have heq : fderiv ℝ J (t / ts, φ t z₀)
        (1 / ts, hamiltonianField H ts t (φ t z₀)) =
        (1 / ts) * deriv (fun l => H l (φ t z₀)) (t / ts) := by
      calc
        _ = fderiv ℝ J (t / ts, φ t z₀)
            ((1 / ts) • (1, 0) + (0, hamiltonianField H ts t (φ t z₀))) := by simp
        _ = (1 / ts) * fderiv ℝ J (t / ts, φ t z₀) (1, 0) := by
          simp only [map_add, map_smul, smul_eq_mul]
          rw [hz, add_zero]
        _ = _ := by rw [(hparam t).deriv]
    change HasDerivWithinAt (fun s => H (s / ts) (φ s z₀))
      (fderiv ℝ J (t / ts, φ t z₀) (1 / ts, hamiltonianField H ts t (φ t z₀)))
      (Set.Icc 0 ts) t at hchain
    simpa only [heq] using hchain
  have hi : IntervalIntegrable
      (fun t => (1 / ts) * deriv (fun l => H l (φ t z₀)) (t / ts)) volume 0 ts := by
    have hcont : ContinuousOn
        (fun t => (1 / ts) * deriv (fun l => H l (φ t z₀)) (t / ts)) (Set.Icc 0 ts) := by
      simp_rw [(hparam _).deriv]
      exact continuousOn_const.mul
        (((h.contDiff.continuous_fderiv two_ne_zero).comp_continuousOn hc).clm_apply
          continuousOn_const)
    exact hcont.intervalIntegrable_of_Icc h.ts_pos.le
  have hbalance := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.ts_pos.le
    (h.contDiff.continuous.comp_continuousOn hc)
    (fun t ht => (hd t (Set.mem_Icc_of_Ioo ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)) hi
  simpa [work, h.ts_pos.ne', (h.isFlow.1 z₀).1] using hbalance

end WantedExt.Biology.Biophysics.JarzynskiEqualityWanted
