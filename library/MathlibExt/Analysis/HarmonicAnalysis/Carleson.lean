/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.Fejer
import MathlibExt.Analysis.HarmonicAnalysis.Carleson.Transfer

/-!
# Carleson's theorem

The symmetric partial sums converge almost everywhere for square-integrable periodic
functions. A finite maximal inequality on cyclic grids gives convergence on one period,
which extends to the real line by translation.
-/

open Filter Topology MeasureTheory
open MathlibExt.Analysis.FourierConvergenceWanted.Analysis

namespace MathlibExt.Analysis.HarmonicAnalysis.CarlesonWanted

private theorem lift_period {f : ℝ → ℂ} (hp : Function.Periodic f (2 * Real.pi))
    (h : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      Tendsto (fun N : ℕ => fourierPartialSum f N x) atTop (𝓝 (f x))) :
    ∀ᵐ x, Tendsto (fun N : ℕ => fourierPartialSum f N x) atTop (𝓝 (f x)) := by
  have ha := (ae_restrict_iff' measurableSet_Ioc).mp h
  have he : ∀ᵐ x ∂(volume : Measure ℝ), ∀ n : ℤ,
      x + -(n • (2 * Real.pi)) ∈ Set.Ioc 0 (2 * Real.pi) →
      Tendsto (fun N => fourierPartialSum f N (x + -(n • (2 * Real.pi)))) atTop
        (𝓝 (f (x + -(n • (2 * Real.pi))))) := by
    rw [ae_all_iff]
    exact fun n =>
      (measurePreserving_add_right volume (-(n • (2 * Real.pi)))).quasiMeasurePreserving.ae ha
  filter_upwards [he] with x hx
  let n := toIocDiv Real.two_pi_pos 0 x
  have hm : x + -(n • (2 * Real.pi)) ∈ Set.Ioc 0 (2 * Real.pi) := by
    simpa only [toIocMod, zero_add, sub_eq_add_neg, n] using toIocMod_mem_Ioc Real.two_pi_pos 0 x
  have hN (N : ℕ) : Function.Periodic (fourierPartialSum f N) (2 * Real.pi) :=
    Carleson.polynomial_periodic (fourierCoeffOn Real.two_pi_pos f) N
  simpa only [← sub_eq_add_neg, hp.sub_zsmul_eq, (hN _).sub_zsmul_eq] using hx n hm

/-- **Carleson's theorem.** For every 2π-periodic `f : ℝ → ℂ` that is square-integrable on
`(0, 2π]`, the symmetric Fourier partial sums `S_N(f)(x)` converge to `f(x)` for almost every
`x ∈ ℝ` (L. Carleson, *On convergence and growth of partial sums of Fourier series*, Acta Math.
116 (1966), 135–157, as described in L. Becker et al., *Formalizing Carleson's theorem in
Lean*, arXiv:2609.31334v1, §1.1; Theorem 2.2.1 there, formalized in Lean, is the case of
continuous `f`). -/
public theorem carleson_ae_tendsto
    {f : ℝ → ℂ} (_hperiod : Function.Periodic f (2 * Real.pi))
    (_hL2 : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))) :
    ∀ᵐ x, Tendsto (fun N : ℕ => fourierPartialSum f N x) atTop (𝓝 (f x)) :=
  lift_period _hperiod (Carleson.tendsto_on_period (Carleson.integralBound Carleson.gridBound) _hL2)

end MathlibExt.Analysis.HarmonicAnalysis.CarlesonWanted
