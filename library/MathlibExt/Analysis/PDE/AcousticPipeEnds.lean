/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Boundary traces in linear acoustics

For a $C^1$ solution $(v, r)$ of the linearized one-dimensional acoustic system
$\rho_0 v_t + c^2 r_x = 0$, $r_t + \rho_0 v_x = 0$ on the half-strip $[0, \infty) \times I$
(with $I \subseteq \mathbb{R}$ open and $\rho_0, c^2 > 0$), we pass the PDEs to the boundary
$x = 0$ from the right using continuity of the Fréchet derivative within $[0, \infty) \times I$.
Consequently, a closed end ($v(0, t) = 0$ on $I$) forces zero right spatial derivative of $r$,
and an open end ($c^2 r(0, t) = 0$ on $I$) forces $r(0, t) = 0$ and zero right spatial derivative
of $v$.

## Main results

- `WantedExt.Physics.acousticPipeEnd_traces`: closed-end and open-end boundary trace identities
  for linearized one-dimensional acoustics.

## References

- [V. Ivrii, *Partial Differential Equations*][ivrii2021pde]
-/

@[expose] public section

open Filter Set Topology

namespace WantedExt.Physics

private lemma hasDerivWithinAt_fst_of_contDiffOn {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0 ×ˢ I)) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun x => f (x, t))
      (fderivWithin ℝ f (Ici 0 ×ˢ I) (0, t) (1, 0)) (Ici 0) 0 := by
  have hdiff : DifferentiableWithinAt ℝ f (Ici 0 ×ˢ I) (0, t) :=
    hf.differentiableOn one_ne_zero (0, t) ⟨le_rfl, ht⟩
  have hmap : HasDerivWithinAt (fun x : ℝ => (x, t)) ((1 : ℝ), (0 : ℝ)) (Ici 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).prodMk (hasDerivWithinAt_const (0 : ℝ) (Ici 0) t)
  have hst : MapsTo (fun x : ℝ => (x, t)) (Ici 0) (Ici 0 ×ˢ I) := fun _ hx => ⟨hx, ht⟩
  exact hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt 0 hmap hst

private lemma hasDerivAt_snd_of_contDiffOn {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0 ×ˢ I)) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => f (0, s))
      (fderivWithin ℝ f (Ici 0 ×ˢ I) (0, t) (0, 1)) t := by
  have hdiff : DifferentiableWithinAt ℝ f (Ici 0 ×ˢ I) (0, t) :=
    hf.differentiableOn one_ne_zero (0, t) ⟨le_rfl, ht⟩
  have hmap : HasDerivWithinAt (fun s : ℝ => (0, s)) ((0 : ℝ), (1 : ℝ)) I t :=
    (hasDerivWithinAt_const t I (0 : ℝ)).prodMk (hasDerivWithinAt_id t I)
  have hst : MapsTo (Prod.mk (0 : ℝ)) I (Ici 0 ×ˢ I) :=
    fun _ hs => ⟨show (0 : ℝ) ∈ Ici 0 from le_rfl, hs⟩
  exact (hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt t hmap hst).hasDerivAt (hI.mem_nhds ht)

private lemma hasFDerivAt_of_pos {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0 ×ˢ I))
    {x t : ℝ} (hx : 0 < x) (ht : t ∈ I) :
    HasFDerivAt f (fderivWithin ℝ f (Ici 0 ×ˢ I) (x, t)) (x, t) := by
  have hdiff : DifferentiableWithinAt ℝ f (Ici 0 ×ˢ I) (x, t) :=
    hf.differentiableOn one_ne_zero (x, t) ⟨hx.le, ht⟩
  have hmem : Ici 0 ×ˢ I ∈ 𝓝 (x, t) :=
    Filter.mem_of_superset ((isOpen_Ioi.prod hI).mem_nhds ⟨hx, ht⟩)
      (prod_mono Ioi_subset_Ici_self Subset.rfl)
  exact hdiff.hasFDerivWithinAt.hasFDerivAt hmem

private lemma deriv_fst_eq_fderivWithin {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0 ×ˢ I))
    {x t : ℝ} (hx : 0 < x) (ht : t ∈ I) :
    deriv (fun y => f (y, t)) x = fderivWithin ℝ f (Ici 0 ×ˢ I) (x, t) (1, 0) := by
  have hmap : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact ((hasFDerivAt_of_pos hI hf hx ht).comp_hasDerivAt x hmap).deriv

private lemma deriv_snd_eq_fderivWithin {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0 ×ˢ I))
    {x t : ℝ} (hx : 0 < x) (ht : t ∈ I) :
    deriv (fun s => f (x, s)) t = fderivWithin ℝ f (Ici 0 ×ˢ I) (x, t) (0, 1) := by
  have hmap : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact ((hasFDerivAt_of_pos hI hf hx ht).comp_hasDerivAt t hmap).deriv

private lemma tendsto_fderivWithin_right {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0 ×ˢ I))
    {t : ℝ} (ht : t ∈ I) (d : ℝ × ℝ) :
    Tendsto (fun x : ℝ => fderivWithin ℝ f (Ici 0 ×ˢ I) (x, t) d) (𝓝[>] 0)
      (𝓝 (fderivWithin ℝ f (Ici 0 ×ˢ I) (0, t) d)) := by
  have huniq : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ I) :=
    (uniqueDiffOn_Ici 0).prod hI.uniqueDiffOn
  have hcont : ContinuousOn (fderivWithin ℝ f (Ici 0 ×ˢ I)) (Ici 0 ×ˢ I) :=
    hf.continuousOn_fderivWithin huniq le_rfl
  have hline : Tendsto (fun x : ℝ => (x, t)) (𝓝[>] 0) (𝓝[Ici 0 ×ˢ I] (0, t)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun x hx => ⟨hx.le, ht⟩⟩
    have hc : Continuous (fun x : ℝ => (x, t)) := continuous_id.prodMk continuous_const
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hfd : Tendsto (fun x : ℝ => fderivWithin ℝ f (Ici 0 ×ˢ I) (x, t)) (𝓝[>] 0)
      (𝓝 (fderivWithin ℝ f (Ici 0 ×ˢ I) (0, t))) :=
    (hcont (0, t) ⟨le_rfl, ht⟩).tendsto.comp hline
  exact (ContinuousLinearMap.apply ℝ ℝ d).continuous.continuousAt.tendsto.comp hfd

set_option linter.unusedVariables false in
/-- Let `v` and `r` be axial velocity and excess density for linear sound in a gas at rest
with density `ρ₀ > 0`. The pressure law `p` has positive derivative `cSq` at `ρ₀`, so the
linear excess pressure is `cSq * r`. On an open time interval `I`, both fields are C¹ up to
`x = 0` from the right and satisfy `ρ₀ vₜ + cSq rₓ = 0` and
`rₜ + ρ₀ vₓ = 0` for `x > 0`.

At the fixed left end, prescribing zero velocity throughout `I` (closed end) gives zero
velocity and zero right spatial derivative of excess density there. Prescribing zero excess
pressure throughout `I` (open end) gives zero excess density and zero right spatial derivative
of velocity.

The hypotheses `hInt`, `p`, and `hp` are unused in this proof (openness of `I`, `0 < ρ₀`,
and `0 < cSq` suffice), but are kept to preserve the original statement signature.

Source: [V. Ivrii, *Partial Differential Equations* (University of Toronto, 2021 snapshot,
Example 1.4.3, (1.4.3)–(1.4.7), pp. 16–17; §2.6.2, (A)–(D) and cases (a)–(b),
p. 77)][ivrii2021pde]. -/
@[nolint unusedArguments]
theorem acousticPipeEnd_traces (I : Set ℝ) (hI : IsOpen I) (hInt : I.OrdConnected)
    (ρ₀ cSq : ℝ) (p : ℝ → ℝ) (hρ : 0 < ρ₀)
    (hp : HasDerivAt p cSq ρ₀) (hc : 0 < cSq)
    (v r : ℝ × ℝ → ℝ) (hv : ContDiffOn ℝ 1 v (Ici 0 ×ˢ I))
    (hr : ContDiffOn ℝ 1 r (Ici 0 ×ˢ I))
    (hmom : ∀ x > 0, ∀ t ∈ I,
      ρ₀ * deriv (fun s => v (x, s)) t + cSq * deriv (fun y => r (y, t)) x = 0)
    (hmass : ∀ x > 0, ∀ t ∈ I,
      deriv (fun s => r (x, s)) t + ρ₀ * deriv (fun y => v (y, t)) x = 0) :
    ((∀ t ∈ I, v (0, t) = 0) → ∀ t ∈ I,
      v (0, t) = 0 ∧ HasDerivWithinAt (fun x => r (x, t)) 0 (Ici 0) 0) ∧
    ((∀ t ∈ I, cSq * r (0, t) = 0) → ∀ t ∈ I,
      r (0, t) = 0 ∧ HasDerivWithinAt (fun x => v (x, t)) 0 (Ici 0) 0) := by
  constructor
  · intro hv0 t ht
    refine ⟨hv0 t ht, ?_⟩
    have hvt_zero : fderivWithin ℝ v (Ici 0 ×ˢ I) (0, t) (0, 1) = 0 := by
      have h1 := hasDerivAt_snd_of_contDiffOn hI hv ht
      have h2 : HasDerivAt (fun s => v (0, s)) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (eventually_of_mem (hI.mem_nhds ht) fun s hs => hv0 s hs)
      exact h1.unique h2
    have hlim : Tendsto
        (fun x : ℝ => ρ₀ * fderivWithin ℝ v (Ici 0 ×ˢ I) (x, t) (0, 1) +
          cSq * fderivWithin ℝ r (Ici 0 ×ˢ I) (x, t) (1, 0))
        (𝓝[>] 0)
        (𝓝 (ρ₀ * fderivWithin ℝ v (Ici 0 ×ˢ I) (0, t) (0, 1) +
          cSq * fderivWithin ℝ r (Ici 0 ×ˢ I) (0, t) (1, 0))) :=
      ((tendsto_fderivWithin_right hI hv ht (0, 1)).const_mul ρ₀).add
        ((tendsto_fderivWithin_right hI hr ht (1, 0)).const_mul cSq)
    have hzero : Tendsto
        (fun x : ℝ => ρ₀ * fderivWithin ℝ v (Ici 0 ×ˢ I) (x, t) (0, 1) +
          cSq * fderivWithin ℝ r (Ici 0 ×ˢ I) (x, t) (1, 0))
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
      have hvx := deriv_snd_eq_fderivWithin hI hv hx ht
      have hrx := deriv_fst_eq_fderivWithin hI hr hx ht
      dsimp only
      rw [← hvx, ← hrx, hmom x hx t ht]
    have hbdry := tendsto_nhds_unique hlim hzero
    rw [hvt_zero, mul_zero, zero_add] at hbdry
    have hrx_zero : fderivWithin ℝ r (Ici 0 ×ˢ I) (0, t) (1, 0) = 0 :=
      (mul_eq_zero.mp hbdry).resolve_left hc.ne'
    simpa [hrx_zero] using hasDerivWithinAt_fst_of_contDiffOn hr ht
  · intro hp0 t ht
    have hr0 : ∀ s ∈ I, r (0, s) = 0 :=
      fun s hs => (mul_eq_zero.mp (hp0 s hs)).resolve_left hc.ne'
    refine ⟨hr0 t ht, ?_⟩
    have hrt_zero : fderivWithin ℝ r (Ici 0 ×ˢ I) (0, t) (0, 1) = 0 := by
      have h1 := hasDerivAt_snd_of_contDiffOn hI hr ht
      have h2 : HasDerivAt (fun s => r (0, s)) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (eventually_of_mem (hI.mem_nhds ht) fun s hs => hr0 s hs)
      exact h1.unique h2
    have hlim : Tendsto
        (fun x : ℝ => fderivWithin ℝ r (Ici 0 ×ˢ I) (x, t) (0, 1) +
          ρ₀ * fderivWithin ℝ v (Ici 0 ×ˢ I) (x, t) (1, 0))
        (𝓝[>] 0)
        (𝓝 (fderivWithin ℝ r (Ici 0 ×ˢ I) (0, t) (0, 1) +
          ρ₀ * fderivWithin ℝ v (Ici 0 ×ˢ I) (0, t) (1, 0))) :=
      (tendsto_fderivWithin_right hI hr ht (0, 1)).add
        ((tendsto_fderivWithin_right hI hv ht (1, 0)).const_mul ρ₀)
    have hzero : Tendsto
        (fun x : ℝ => fderivWithin ℝ r (Ici 0 ×ˢ I) (x, t) (0, 1) +
          ρ₀ * fderivWithin ℝ v (Ici 0 ×ˢ I) (x, t) (1, 0))
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
      have hrt := deriv_snd_eq_fderivWithin hI hr hx ht
      have hvx := deriv_fst_eq_fderivWithin hI hv hx ht
      dsimp only
      rw [← hrt, ← hvx, hmass x hx t ht]
    have hbdry := tendsto_nhds_unique hlim hzero
    rw [hrt_zero, zero_add] at hbdry
    have hvx_zero : fderivWithin ℝ v (Ici 0 ×ˢ I) (0, t) (1, 0) = 0 :=
      (mul_eq_zero.mp hbdry).resolve_left hρ.ne'
    simpa [hvx_zero] using hasDerivWithinAt_fst_of_contDiffOn hv ht

end WantedExt.Physics
