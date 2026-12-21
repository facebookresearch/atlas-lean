/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.TwoDimensionalPatlakKellerSegel
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mass conservation and free-energy dissipation in Keller–Segel

* `mass_conservation_and_free_energy_dissipation` proves conservation of mass and
  dissipation of free energy for positive classical solutions on the plane.
-/

@[expose] public section

namespace WantedExt.Biology.MassConservationFreeEnergyDissipationWanted

open MeasureTheory
open WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted
open Filter Set
open scoped BigOperators ContDiff Topology

/-- Keller–Segel free energy of a density `w` on the plane with sensitivity `χ`:
`F[w] = ∫ w log w + (χ / (4π)) ∫∫ w(x) log ‖x - y‖ w(y) dy dx`, with the Euclidean
norm, Lebesgue measure, and the double integral taken as an iterated integral. -/
noncomputable def freeEnergy (χ : ℝ) (w : Plane → ℝ) : ℝ :=
  (∫ x, w x * Real.log (w x) ∂volume) +
    χ / (4 * Real.pi) *
      ∫ x, ∫ y, w x * Real.log ‖x - y‖ * w y ∂volume ∂volume

/-- Chemical potential `log u - χ v` at a fixed time. -/
noncomputable def chemicalPotential (χ : ℝ) (u v : Plane → ℝ → ℝ)
    (t : ℝ) (x : Plane) : ℝ :=
  Real.log (u x t) - χ * v x t

/-- Dissipation `∫ u |∇(log u - χ v)|²`, using the prerequisite's Euclidean gradient. -/
noncomputable def dissipation (χ : ℝ) (u v : Plane → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, u x t * ‖grad (chemicalPotential χ u v t) x‖ ^ 2 ∂volume

private lemma pderiv_eq {f : Plane → ℝ} {x : Plane} (hf : DifferentiableAt ℝ f x)
    (i : Fin 2) :
    pderiv f x i = fderiv ℝ f x (EuclideanSpace.single i 1) :=
  hf.lineDeriv_eq_fderiv

private lemma contDiff_pderiv {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 2) :
    ContDiff ℝ 1 (fun x => pderiv f x i) := by
  have heq : (fun x => pderiv f x i) =
      fun x => fderiv ℝ f x (EuclideanSpace.single i 1) :=
    funext fun x => pderiv_eq (hf.differentiable (by decide) x) i
  rw [heq]
  exact (hf.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

private lemma eventually_mem_Ioo_right {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 a :=
  (show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0 from self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds (Iio_mem_nhds ha))

private lemma integral_divergence_eq_zero {J : Plane → Plane}
    (hJ : ∀ i, ContDiff ℝ 1 (fun x => J x i))
    (hJi : Integrable J volume) (hdiv : Integrable (divergence J) volume) :
    ∫ x, divergence J x ∂volume = 0 := by
  let ψ : ContDiffBump (0 : Plane) := ⟨1, 2, by norm_num, by norm_num⟩
  let cutoff (r : ℝ) (x : Plane) : ℝ := ψ (r • x)
  let L := 𝓝[>] (0 : ℝ)
  have hψ : ContDiff ℝ 2 (ψ : Plane → ℝ) := ψ.contDiff
  have hψ' : Continuous (fderiv ℝ (ψ : Plane → ℝ)) := hψ.continuous_fderiv (by decide)
  have hcut (r : ℝ) : ContDiff ℝ 2 (cutoff r) :=
    hψ.comp (contDiff_const_smul r)
  have hscale (r : ℝ) (x v : Plane) :
      fderiv ℝ (cutoff r) x v = r * fderiv ℝ (ψ : Plane → ℝ) (r • x) v := by
    let A : Plane →L[ℝ] Plane := r • ContinuousLinearMap.id ℝ Plane
    have h := (hψ.differentiable (by decide) (r • x)).hasFDerivAt.comp x A.hasFDerivAt
    change fderiv ℝ (cutoff r) x v = _
    rw [show fderiv ℝ (cutoff r) x = (fderiv ℝ (ψ : Plane → ℝ) (r • x)).comp A from h.fderiv]
    simp [A, smul_eq_mul]
  -- The cutoffs converge to one while their derivatives converge to zero.
  have hleft :
      Tendsto (fun r => ∫ x, cutoff r x * divergence J x ∂volume) L
        (𝓝 (∫ x, divergence J x ∂volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖divergence J x‖) (Eventually.of_forall fun r =>
        ((hcut r).continuous.aestronglyMeasurable.mul hdiv.aestronglyMeasurable))
      (Eventually.of_forall fun r => ae_of_all _ fun x => ?_) hdiv.norm (ae_of_all _ fun x => ?_)
    · rw [norm_mul, Real.norm_eq_abs (cutoff r x), abs_of_nonneg ψ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) ψ.le_one
    · have h := (ψ.continuous.continuousAt.comp (continuousAt_id.smul continuousAt_const :
          ContinuousAt (fun r : ℝ => r • x) 0)).tendsto.mono_left
          (show L ≤ 𝓝 0 from nhdsWithin_le_nhds)
      have hz : ψ (0 : Plane) = 1 := ψ.one_of_mem_closedBall (by simp [ψ])
      simpa [cutoff, Function.comp_def, hz] using h.mul_const (divergence J x)
  have hright (i : Fin 2) :
      Tendsto (fun r => ∫ x, fderiv ℝ (cutoff r) x (EuclideanSpace.single i 1) * J x i ∂volume)
        L (𝓝 0) := by
    let e : Plane := EuclideanSpace.single i 1
    have hd : Continuous (fun x => fderiv ℝ (ψ : Plane → ℝ) x e) :=
      hψ'.clm_apply continuous_const
    obtain ⟨C, hC⟩ := (ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) e).exists_bound_of_continuous hd
    have hint : Integrable (fun x => J x i) volume := by
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hJi
    have hlim : Tendsto (fun r => ∫ x, fderiv ℝ (cutoff r) x e * J x i ∂volume)
        L (𝓝 (∫ _ : Plane, (0 : ℝ) ∂volume)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖J x i‖)
        (Eventually.of_forall fun r =>
          (((hcut r).continuous_fderiv (by decide)).clm_apply continuous_const |>.mul
            (hJ i).continuous).aestronglyMeasurable)
        ((eventually_mem_Ioo_right zero_lt_one).mono fun r hr => ae_of_all _ fun x => ?_)
        (hint.norm.const_mul C) (ae_of_all _ fun x => ?_)
      · rw [hscale, norm_mul, norm_mul, Real.norm_eq_abs r, abs_of_pos hr.1]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans (hC (r • x))) (norm_nonneg _)
      · have h := (hd.continuousAt.comp (continuousAt_id.smul continuousAt_const :
            ContinuousAt (fun r : ℝ => r • x) 0)).tendsto.mono_left
          (show L ≤ 𝓝 0 from nhdsWithin_le_nhds)
        have hr : Tendsto (fun r : ℝ => r) L (𝓝 0) := nhdsWithin_le_nhds
        simpa [hscale, Function.comp_def] using (hr.mul h).mul_const (J x i)
    simpa [e] using hlim
  have hsum : Tendsto (fun r => -∑ i : Fin 2,
      ∫ x, fderiv ℝ (cutoff r) x (EuclideanSpace.single i 1) * J x i ∂volume) L (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ (fun i _ => hright i)).neg
  have hevent : (fun r => -∑ i : Fin 2,
      ∫ x, fderiv ℝ (cutoff r) x (EuclideanSpace.single i 1) * J x i ∂volume) =ᶠ[L]
        (fun r => ∫ x, cutoff r x * divergence J x ∂volume) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hc : HasCompactSupport (cutoff r) :=
      ψ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero r hr0)
    have hterm (i : Fin 2) : Integrable (fun x => cutoff r x *
        fderiv ℝ (fun y => J y i) x (EuclideanSpace.single i 1)) volume :=
      ((hcut r).continuous.mul (((hJ i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hc.mul_right
    have hibp (i : Fin 2) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure Plane)) (v := EuclideanSpace.single i 1)
      ((((hcut r).continuous_fderiv (by decide)).clm_apply continuous_const).mul
        (hJ i).continuous |>.integrable_of_hasCompactSupport
        (hc.fderiv_apply (𝕜 := ℝ) _).mul_right)
      (hterm i) (((hcut r).continuous.mul (hJ i).continuous).integrable_of_hasCompactSupport
        hc.mul_right)
      (fun x _ => (hcut r).differentiable (by decide) x)
      (fun x _ => (hJ i).differentiable one_ne_zero x)
    symm
    simp only [divergence, pderiv_eq ((hJ _).differentiable one_ne_zero _), Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => hterm i)]
    simpa only [← Finset.sum_neg_distrib] using Finset.sum_congr rfl (fun i _ => hibp i)
  exact tendsto_nhds_unique hleft (hsum.congr' hevent)

private lemma flux_eq {χ : ℝ} {u v : Plane → ℝ → ℝ} {t : ℝ}
    (hu : ContDiff ℝ 2 (fun x => u x t)) (hv : ContDiff ℝ 2 (fun x => v x t))
    (hp : ∀ x, 0 < u x t) (x : Plane) :
    divergence (fun y => u y t • grad (chemicalPotential χ u v t) y) x =
      laplacian (fun y => u y t) x -
        χ * chemotaxisDiv (fun y => u y t) (fun y => v y t) x := by
  have hcoord (i : Fin 2) :
      (fun y => (u y t • grad (chemicalPotential χ u v t) y) i) =
        fun y => pderiv (fun z => u z t) y i - χ * (u y t * pderiv (fun z => v z t) y i) := by
    funext y
    let e : Plane := EuclideanSpace.single i 1
    have hline : HasDerivAt (fun r : ℝ => y + r • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have hU : HasDerivAt (fun r : ℝ => u (y + r • e) t) (pderiv (fun z => u z t) y i) 0 := by
      rw [pderiv_eq (hu.differentiable (by decide) y)]
      exact (hu.differentiable (by decide) y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
        (by simp)
    have hV : HasDerivAt (fun r : ℝ => v (y + r • e) t) (pderiv (fun z => v z t) y i) 0 := by
      rw [pderiv_eq (hv.differentiable (by decide) y)]
      exact (hv.differentiable (by decide) y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
        (by simp)
    have h := ((hU.log (by simpa using (hp y).ne')).sub (hV.const_mul χ)).deriv
    change u y t * pderiv (chemicalPotential χ u v t) y i = _
    change deriv (fun r : ℝ => chemicalPotential χ u v t (y + r • e)) 0 = _ at h
    change u y t * deriv (fun r : ℝ => chemicalPotential χ u v t (y + r • e)) 0 = _
    rw [h]
    simp only [zero_smul, add_zero]
    field_simp [(hp y).ne']
  have hd (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (i : Fin 2) :
      DifferentiableAt ℝ (fun r : ℝ => f (x + r • EuclideanSpace.single i 1)) 0 :=
    (hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).differentiable one_ne_zero 0
  have heq (i : Fin 2) :
      pderiv (fun y => (u y t • grad (chemicalPotential χ u v t) y) i) x i =
        secondPartial (fun y => u y t) x i -
          χ * pderiv (fun y => u y t * pderiv (fun z => v z t) y i) x i := by
    rw [hcoord]
    have ha := hd _ (contDiff_pderiv hu i) i
    have hb := hd _ ((hu.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).mul (contDiff_pderiv hv i)) i
    exact (ha.hasDerivAt.sub (hb.hasDerivAt.const_mul χ)).deriv
  unfold laplacian chemotaxisDiv divergence
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => heq i)

private lemma divergence_weighted {q : Plane → ℝ} {J : Plane → Plane}
    (hq : Differentiable ℝ q) (hJ : ∀ i, Differentiable ℝ (fun x => J x i)) (x : Plane) :
    divergence (fun y => q y • J y) x =
      q x * divergence J x + ∑ i : Fin 2, pderiv q x i * J x i := by
  unfold divergence
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change pderiv (fun y => q y * J y i) x i = _
  have hp : DifferentiableAt ℝ (fun y => q y * J y i) x := (hq x).mul (hJ i x)
  rw [pderiv_eq hp i, pderiv_eq (hq x) i, pderiv_eq (hJ i x) i]
  rw [fderiv_fun_mul (hq x) (hJ i x)]
  simp [mul_comm]

private lemma contDiffAt_interior {f : Plane × ℝ → ℝ} {x : Plane} {T t : ℝ}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Ico 0 T)) (ht : t ∈ Ioo 0 T) :
    ContDiffAt ℝ ∞ f (x, t) :=
  (hf.mono (Set.prod_mono_right Ioo_subset_Ico_self)).contDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ht⟩)

private lemma continuous_timeDeriv {u : Plane → ℝ → ℝ} {T t : ℝ}
    (hu : ContDiffOn ℝ ∞ (fun z : Plane × ℝ => u z.1 z.2) (univ ×ˢ Ico 0 T))
    (ht : t ∈ Ioo 0 T) : Continuous (fun x => timeDeriv u x t) := by
  let U : Plane × ℝ → ℝ := fun z => u z.1 z.2
  have hs (x : Plane) : ContDiffAt ℝ ∞ U (x, t) :=
    contDiffAt_interior hu ht
  have heq (x : Plane) : timeDeriv u x t = fderiv ℝ U (x, t) (0, 1) :=
    (((hs x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv
  simp only [heq]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hp : ContinuousAt (fun y : Plane => (y, t)) x :=
    continuousAt_id.prodMk continuousAt_const
  have hd : ContinuousAt (fderiv ℝ U) (x, t) :=
    ((hs x).fderiv_right (m := 0) (by simp)).continuousAt
  exact (hd.comp_of_eq hp rfl).clm_apply continuousAt_const

private lemma interaction_integral {a w V : Plane → ℝ}
    (hV : ∀ x, V x = newtonPotential w x)
    (hi : Integrable (fun z : Plane × Plane => a z.1 * Real.log ‖z.1 - z.2‖ * w z.2)
      (volume.prod volume)) :
    Integrable (fun x => a x * V x) volume ∧
      (∫ z : Plane × Plane, a z.1 * Real.log ‖z.1 - z.2‖ * w z.2 ∂volume.prod volume) =
        -(2 * Real.pi) * ∫ x, a x * V x ∂volume := by
  have hrow (x : Plane) :
      (∫ y, a x * Real.log ‖x - y‖ * w y ∂volume) = -(2 * Real.pi) * (a x * V x) := by
    simp_rw [mul_assoc (a x), integral_const_mul, hV, newtonPotential]
    field_simp [Real.pi_ne_zero]
  have hc : IsUnit (-(2 * Real.pi)) :=
    isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  have h := hi.integral_prod_left
  simp only [hrow] at h
  exact ⟨(integrable_const_mul_iff hc _).mp h, by
    rw [integral_prod _ hi]
    simp_rw [hrow, integral_const_mul]⟩

/-- **Mass conservation and free-energy dissipation in Keller–Segel.**
For a smooth, strictly positive solution of the whole-plane two-dimensional
parabolic–elliptic Patlak–Keller–Segel system with `χ > 0`, positive initial mass,
and rapidly decaying density, at every time `0 < t < T` mass has derivative zero
and equals its initial value, the equation has flux form
`∂ₜu = ∇ · (u ∇(log u - χ v))`, and the free energy
`∫ u log u + (χ / (4π)) ∫∫ u(x) log ‖x - y‖ u(y)` equals `∫ u log u - (χ / 2) ∫ u v`
and has derivative `-∫ u |∇(log u - χ v)|² ≤ 0`.
It is nonincreasing on `[0, T)` and bounded above by the initial free energy.

Rapid spatial decay is expressed by Schwartz density slices, including at zero;
the logarithmic Newtonian potential itself need not decay. The analytic
conditions for differentiation under the integral sign and whole-plane
integration by parts are explicit: integrable entropy and logarithmic interaction,
integrable dissipation, integrable flux and chemical-potential-weighted flux,
and locally uniform integrable bounds for the time derivatives of the density,
entropy, and interaction integrands. The initial-energy trace is required in
addition to the prerequisite's `L¹` initial trace. These conditions make precise
the smoothness, decay, and finiteness needed for the source's calculation.
All derivative conclusions use `HasDerivAt`.

Sources: J. Dolbeault and B. Perthame, "Optimal critical mass in the two dimensional
Keller–Segel model in ℝ²", Comptes Rendus Mathématique 339(9) (2004), 611–616,
https://doi.org/10.1016/j.crma.2004.08.011; A. Blanchet, J. Dolbeault, and
B. Perthame, "Two-dimensional Keller–Segel model: Optimal critical mass and
qualitative properties of the solutions", Electronic Journal of Differential
Equations 2006(44) (2006), 1–33, Sec. 2,
https://ejde.math.txstate.edu/Volumes/2006/44/blanchet.pdf. -/
public theorem mass_conservation_and_free_energy_dissipation
    (χ : ℝ) (hχ : 0 < χ)
    (u₀ : Plane → ℝ) (hM : 0 < mass u₀)
    (T : ℝ) (hT : 0 < T)
    (u v : Plane → ℝ → ℝ)
    (hsol : IsPKSSolution χ u₀ T u v)
    (hsmooth_u : ContDiffOn ℝ ∞ (fun z : Plane × ℝ => u z.1 z.2)
      (Set.univ ×ˢ Set.Ico 0 T))
    (hsmooth_v : ContDiffOn ℝ ∞ (fun z : Plane × ℝ => v z.1 z.2)
      (Set.univ ×ˢ Set.Ico 0 T))
    (hpos : ∀ t ∈ Set.Ico 0 T, ∀ x, 0 < u x t)
    (hdecay : ∀ t ∈ Set.Ico 0 T, ∃ w : SchwartzMap Plane ℝ,
      ∀ x, w x = u x t)
    (hfinite : ∀ t ∈ Set.Ico 0 T,
      Integrable (fun x => u x t * Real.log (u x t)) volume ∧
      Integrable (fun z : Plane × Plane =>
        u z.1 t * Real.log ‖z.1 - z.2‖ * u z.2 t) (volume.prod volume))
    (hdiss : ∀ t ∈ Set.Ioo 0 T,
      Integrable (fun x => u x t * ‖grad (chemicalPotential χ u v t) x‖ ^ 2) volume)
    (hflux : ∀ t ∈ Set.Ioo 0 T,
      Integrable (fun x => u x t • grad (chemicalPotential χ u v t) x) volume ∧
      Integrable (fun x => (chemicalPotential χ u v t x * u x t) •
        grad (chemicalPotential χ u v t) x) volume)
    (hdom : ∀ t ∈ Set.Ioo 0 T, ∃ ε : ℝ, 0 < ε ∧
      ∃ b : Plane → ℝ, ∃ c : Plane × Plane → ℝ,
        Integrable b volume ∧ Integrable c (volume.prod volume) ∧
        ∀ s ∈ Set.Ioo 0 T, |s - t| < ε →
          (∀ x, |timeDeriv u x s| +
            |(Real.log (u x s) + 1) * timeDeriv u x s| ≤ b x) ∧
          (∀ x y, |timeDeriv u x s * Real.log ‖x - y‖ * u y s| +
            |u x s * Real.log ‖x - y‖ * timeDeriv u y s| ≤ c (x, y)))
    (henergy_trace : Filter.Tendsto (fun t => freeEnergy χ (fun x => u x t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (freeEnergy χ u₀))) :
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s => mass (fun x => u x s)) 0 t ∧
      mass (fun x => u x t) = mass u₀ ∧
      (∀ x, timeDeriv u x t =
        divergence (fun y => u y t • grad (chemicalPotential χ u v t) y) x) ∧
      freeEnergy χ (fun x => u x t) =
        (∫ x, u x t * Real.log (u x t) ∂volume) -
          χ / 2 * ∫ x, u x t * v x t ∂volume ∧
      HasDerivAt (fun s => freeEnergy χ (fun x => u x s))
        (-dissipation χ u v t) t ∧
      -dissipation χ u v t ≤ 0) ∧
    AntitoneOn (fun t => freeEnergy χ (fun x => u x t)) (Set.Ico 0 T) ∧
    (∀ t ∈ Set.Ico 0 T, freeEnergy χ (fun x => u x t) ≤ freeEnergy χ u₀)
    := by
  -- The identities hold for any sensitivity and initial mass.
  have _ := hχ
  have _ := hM
  obtain ⟨_, hinit, htrace, _, hu, _, htime, _, hnewton, _, hpde⟩ := hsol
  have hint (t : ℝ) (ht : t ∈ Ioo 0 T) : Integrable (fun x => u x t) volume := by
    obtain ⟨w, hw⟩ := hdecay t (Ioo_subset_Ico_self ht)
    exact w.integrable.congr (ae_of_all _ hw)
  have hlocal (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => mass (fun x => u x s)) 0 t ∧
      (∀ x, timeDeriv u x t =
        divergence (fun y => u y t • grad (chemicalPotential χ u v t) y) x) ∧
      freeEnergy χ (fun x => u x t) =
        (∫ x, u x t * Real.log (u x t) ∂volume) -
          χ / 2 * ∫ x, u x t * v x t ∂volume ∧
      HasDerivAt (fun s => freeEnergy χ (fun x => u x s)) (-dissipation χ u v t) t ∧
      -dissipation χ u v t ≤ 0 := by
    have hU (s : ℝ) (hs : s ∈ Ioo 0 T) : ContDiff ℝ 2 (fun x => u x s) :=
      contDiff_iff_contDiffAt.mpr (fun x => hu x s hs)
    have hV : ContDiff ℝ 2 (fun x => v x t) := by
      refine contDiff_iff_contDiffAt.mpr fun x => ?_
      have hv : ContDiffAt ℝ 2 (fun z : Plane × ℝ => v z.1 z.2) (x, t) :=
        (contDiffAt_interior hsmooth_v ht).of_le (by simp)
      exact hv.comp x (contDiffAt_id.prodMk contDiffAt_const)
    have hpositive (s : ℝ) (hs : s ∈ Ioo 0 T) (x : Plane) : 0 < u x s :=
      hpos s (Ioo_subset_Ico_self hs) x
    obtain ⟨ε, hε, b, c, hb, hc, hbound⟩ := hdom t ht
    let S := Ioo 0 T ∩ Metric.ball t ε
    have hS : S ∈ 𝓝 t := inter_mem (isOpen_Ioo.mem_nhds ht) (Metric.ball_mem_nhds _ hε)
    have hsbound {s : ℝ} (hs : s ∈ S) : |s - t| < ε := by
      simpa only [Real.dist_eq] using Metric.mem_ball.mp hs.2
    let D (s : ℝ) (x : Plane) := timeDeriv u x s
    let E (s : ℝ) (x : Plane) := u x s * Real.log (u x s)
    let E' (s : ℝ) (x : Plane) := (Real.log (u x s) + 1) * D s x
    let K (z : Plane × Plane) := Real.log ‖z.1 - z.2‖
    let A (s : ℝ) (z : Plane × Plane) := u z.1 s * K z * u z.2 s
    let B (s : ℝ) (z : Plane × Plane) := D s z.1 * K z * u z.2 s
    let C (s : ℝ) (z : Plane × Plane) := u z.1 s * K z * D s z.2
    have hK : Measurable K :=
      Real.measurable_log.comp (continuous_fst.sub continuous_snd).norm.measurable
    have hmeasU (s : ℝ) (hs : s ∈ Ioo 0 T) : Measurable (fun x => u x s) :=
      (hU s hs).continuous.measurable
    have hmeasD : Measurable (D t) := (continuous_timeDeriv hsmooth_u ht).measurable
    have hmeasE' : Measurable (E' t) :=
      ((Real.measurable_log.comp (hmeasU t ht)).add_const 1).mul hmeasD
    have hmeasB : Measurable (B t) :=
      ((hmeasD.comp measurable_fst).mul hK).mul ((hmeasU t ht).comp measurable_snd)
    have hmeasC : Measurable (C t) :=
      (((hmeasU t ht).comp measurable_fst).mul hK).mul (hmeasD.comp measurable_snd)
    have hdt (s : ℝ) (hs : s ∈ Ioo 0 T) (x : Plane) :
        HasDerivAt (fun r => u x r) (D s x) s :=
      (htime x s hs).hasDerivAt
    have hE (s : ℝ) (hs : s ∈ S) (x : Plane) : HasDerivAt (fun r => E r x) (E' s x) s := by
      have h := (hdt s hs.1 x).mul ((hdt s hs.1 x).log (hpositive s hs.1 x).ne')
      convert h using 1
      dsimp [E', D]
      field_simp [(hpositive s hs.1 x).ne']
    have hA (s : ℝ) (hs : s ∈ S) (z : Plane × Plane) :
        HasDerivAt (fun r => A r z) (B s z + C s z) s :=
      ((hdt s hs.1 z.1).mul_const (K z)).mul (hdt s hs.1 z.2)
    -- Differentiate the mass, entropy and interaction integrals using the local bounds.
    obtain ⟨hEi, hAi⟩ := hfinite t (Ioo_subset_Ico_self ht)
    obtain ⟨hDi, hm⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x => u x s) (F' := D) hS
      (mem_of_superset hS fun s hs => (hmeasU s hs.1).aestronglyMeasurable)
      (hint t ht) hmeasD.aestronglyMeasurable
      (ae_of_all _ fun x s hs => by
        rw [Real.norm_eq_abs]
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((hbound s hs.1 (hsbound hs)).1 x))
      hb (ae_of_all _ fun x s hs => hdt s hs.1 x)
    obtain ⟨hE'i, he⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := E) (F' := E') hS
      (mem_of_superset hS fun s hs =>
        ((hmeasU s hs.1).mul (Real.measurable_log.comp (hmeasU s hs.1))).aestronglyMeasurable)
      hEi hmeasE'.aestronglyMeasurable
      (ae_of_all _ fun x s hs => by
        rw [Real.norm_eq_abs]
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans ((hbound s hs.1 (hsbound hs)).1 x))
      hb (ae_of_all _ fun x s hs => hE s hs x)
    have hi := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := A) (F' := fun s z => B s z + C s z) hS
      (mem_of_superset hS fun s hs => by
        exact ((((hmeasU s hs.1).comp measurable_fst).mul hK).mul
          ((hmeasU s hs.1).comp measurable_snd)).aestronglyMeasurable)
      hAi (hmeasB.add hmeasC).aestronglyMeasurable
      (ae_of_all _ fun z s hs => by
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans ((hbound s hs.1 (hsbound hs)).2 z.1 z.2))
      hc (ae_of_all _ fun z s hs => hA s hs z)).2
    have hBbound (z : Plane × Plane) : |B t z| + |C t z| ≤ c z :=
      (hbound t ht (by simpa using hε)).2 z.1 z.2
    have hBi : Integrable (B t) (volume.prod volume) :=
      hc.mono' hmeasB.aestronglyMeasurable (ae_of_all _ fun z =>
        (le_add_of_nonneg_right (abs_nonneg _)).trans (hBbound z))
    have hCi : Integrable (C t) (volume.prod volume) :=
      hc.mono' hmeasC.aestronglyMeasurable (ae_of_all _ fun z =>
        (le_add_of_nonneg_left (abs_nonneg _)).trans (hBbound z))
    -- The two interaction derivatives have equal integrals by symmetry of the kernel.
    have hswap : (∫ z, C t z ∂volume.prod volume) = ∫ z, B t z ∂volume.prod volume := by
      rw [← integral_prod_swap (B t)]
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp [B, C, K]
      rw [norm_sub_rev z.2 z.1]
      ring
    let q := chemicalPotential χ u v t
    let J : Plane → Plane := fun x => u x t • grad q x
    have hq : ContDiff ℝ 2 q :=
      ((hU t ht).log (fun x => (hpositive t ht x).ne')).sub (contDiff_const.mul hV)
    have hJ (i : Fin 2) : ContDiff ℝ 1 (fun x => J x i) :=
      ((hU t ht).of_le (by decide)).mul (contDiff_pderiv hq i)
    have hflux_eq (x : Plane) : D t x = divergence J x :=
      (hpde x t ht).trans (flux_eq (hU t ht) hV (hpositive t ht) x).symm
    have hdiv : Integrable (divergence J) volume :=
      hDi.congr (ae_of_all _ hflux_eq)
    have hmass_zero : ∫ x, D t x ∂volume = 0 := by
      simp_rw [hflux_eq]
      exact integral_divergence_eq_zero hJ (hflux t ht).1 hdiv
    have hmass : HasDerivAt (fun s => mass (fun x => u x s)) 0 t := by
      simpa only [mass, hmass_zero] using hm
    obtain ⟨hDv, hBval⟩ := interaction_integral (a := D t) (fun x => hnewton x t ht) hBi
    have hAval := (interaction_integral (a := fun x => u x t) (fun x => hnewton x t ht) hAi).2
    have heqEnergy : freeEnergy χ (fun x => u x t) =
        (∫ x, E t x ∂volume) - χ / 2 * ∫ x, u x t * v x t ∂volume := by
      unfold freeEnergy
      change (∫ x, E t x ∂volume) + χ / (4 * Real.pi) *
        (∫ x, ∫ y, A t (x, y) ∂volume ∂volume) = _
      rw [← integral_prod _ hAi, hAval]
      field_simp [Real.pi_ne_zero]
      ring
    have heqIterated : (fun s => ∫ z, A s z ∂volume.prod volume) =ᶠ[𝓝 t]
        (fun s => ∫ x, ∫ y, A s (x, y) ∂volume ∂volume) :=
      (show ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 T from isOpen_Ioo.mem_nhds ht).mono fun s hs =>
        integral_prod _ (hfinite s (Ioo_subset_Ico_self hs)).2
    have hi' := hi.congr_of_eventuallyEq heqIterated.symm
    have henergy := he.add (hi'.const_mul (χ / (4 * Real.pi)))
    have henergy' : HasDerivAt (fun s => freeEnergy χ (fun x => u x s))
        ((∫ x, E' t x ∂volume) - χ * ∫ x, D t x * v x t ∂volume) t := by
      have hrate : (∫ x, E' t x ∂volume) +
          χ / (4 * Real.pi) * (∫ z, B t z + C t z ∂volume.prod volume) =
          (∫ x, E' t x ∂volume) - χ * ∫ x, D t x * v x t ∂volume := by
        rw [integral_add hBi hCi, hswap, hBval]
        field_simp [Real.pi_ne_zero]
        ring
      rw [← hrate]
      have hfun : (fun s => freeEnergy χ (fun x => u x s)) =
          (fun s => ∫ x, E s x ∂volume) +
            (fun s => χ / (4 * Real.pi) * ∫ x, ∫ y, A s (x, y) ∂volume ∂volume) := by
        funext s
        rfl
      rw [hfun]
      exact henergy
    have hweighted (x : Plane) :
        q x * D t x = E' t x - D t x - χ * (D t x * v x t) := by
      dsimp [q, chemicalPotential, E']
      ring
    have hqD : Integrable (fun x => q x * D t x) volume := by
      simp_rw [hweighted]
      exact (hE'i.sub hDi).sub (hDv.const_mul χ)
    have henergyD : HasDerivAt (fun s => freeEnergy χ (fun x => u x s))
        (∫ x, q x * D t x ∂volume) t := by
      simp_rw [hweighted]
      have hED : Integrable (fun x => E' t x - D t x) volume := hE'i.sub hDi
      rw [integral_sub hED (hDv.const_mul χ), integral_sub hE'i hDi,
        integral_const_mul, hmass_zero, sub_zero]
      exact henergy'
    -- The product rule for the weighted flux supplies the dissipation term.
    let W : Plane → Plane := fun x => q x • J x
    have hW (i : Fin 2) : ContDiff ℝ 1 (fun x => W x i) :=
      (hq.of_le (by decide)).mul (hJ i)
    have hWi : Integrable W volume := by
      simpa only [W, J, smul_smul, smul_eq_mul, q] using (hflux t ht).2
    have hdivW (x : Plane) :
        divergence W x = q x * D t x + u x t * ‖grad q x‖ ^ 2 := by
      rw [divergence_weighted (hq.differentiable (by decide))
        (fun i => (hJ i).differentiable one_ne_zero), ← hflux_eq, EuclideanSpace.real_norm_sq_eq,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      change pderiv q x i * (u x t * pderiv q x i) = u x t * pderiv q x i ^ 2
      ring
    have hWi' : Integrable (divergence W) volume :=
      (hqD.add (hdiss t ht)).congr (ae_of_all _ fun x => (hdivW x).symm)
    have hzero := integral_divergence_eq_zero hW hWi hWi'
    simp_rw [hdivW] at hzero
    rw [integral_add hqD (hdiss t ht)] at hzero
    have hrate : (∫ x, q x * D t x ∂volume) = -dissipation χ u v t :=
      eq_neg_of_add_eq_zero_left hzero
    refine ⟨hmass, hflux_eq, heqEnergy, hrate ▸ henergyD, neg_nonpos.mpr ?_⟩
    exact integral_nonneg (fun x => mul_nonneg (hpositive t ht x).le (sq_nonneg _))
  have hevent := eventually_mem_Ioo_right hT
  have hmass_trace : Tendsto (fun t => mass (fun x => u x t)) (𝓝[>] 0) (𝓝 (mass u₀)) :=
    tendsto_integral_of_L1' u₀ (hevent.mono hint) htrace
  have hmass_eq (t : ℝ) (ht : t ∈ Ioo 0 T) : mass (fun x => u x t) = mass u₀ := by
    let m (s : ℝ) := mass (fun x => u x s)
    have hm : (Ioo 0 T).EqOn m (fun _ => m t) :=
      isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo 0 T).isPreconnected
        (fun s hs => (hlocal s hs).1.differentiableAt.differentiableWithinAt)
        (differentiableOn_const _)
        (fun s hs => by rw [(hlocal s hs).1.deriv, deriv_const]) ht rfl
    exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hmass_trace
      (hevent.mono fun s hs => (hm hs).symm)
  let F (s : ℝ) := freeEnergy χ (fun x => u x s)
  have hanti : AntitoneOn F (Ioo 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 T)
      (fun s hs => (hlocal s hs).2.2.2.1.continuousAt.continuousWithinAt) ?_ ?_
    · rw [isOpen_Ioo.interior_eq]
      exact fun s hs => (hlocal s hs).2.2.2.1.differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro s hs
      rw [(hlocal s hs).2.2.2.1.deriv]
      exact (hlocal s hs).2.2.2.2
  have hF0 : F 0 = freeEnergy χ u₀ := congrArg (freeEnergy χ) (funext hinit)
  have hupper (t : ℝ) (ht : t ∈ Ioo 0 T) : F t ≤ freeEnergy χ u₀ := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds henergy_trace
    filter_upwards [eventually_mem_Ioo_right ht.1] with s hs
    exact hanti ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
  have hupper' (t : ℝ) (ht : t ∈ Ico 0 T) : F t ≤ freeEnergy χ u₀ := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hF0]
    · exact hupper t ⟨h, ht.2⟩
  refine ⟨fun t ht => ?_, ?_, hupper'⟩
  · obtain ⟨hm, hf, he, hd, hn⟩ := hlocal t ht
    exact ⟨hm, hmass_eq t ht, hf, he, hd, hn⟩
  · intro s hs t ht hst
    change F t ≤ F s
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hF0]
      exact hupper' t ht
    · exact hanti ⟨h, hs.2⟩ ⟨h.trans_le hst, ht.2⟩ hst

end WantedExt.Biology.MassConservationFreeEnergyDissipationWanted
