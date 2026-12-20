/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import PhyslibExt.ContinuumMechanics.ControlVolumes

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith

/-!
# Conserved combinations in multispecies transport on a box

A left-null combination of species concentrations obeys an integral balance on a
three-dimensional box.

## i. Overview

`WantedExt.EarthScience.multispecies_transport_conserved_combinations` proves the weighted
integral balance and conservation under zero total weighted outward flux on a nondegenerate
rectangular box. Joint smoothness is required only on an open neighbourhood of the space-time
box. The proof differentiates under the integral, cancels the weighted reactions, and applies
the divergence theorem for boxes.

## ii. Key results

- `WantedExt.EarthScience.multispecies_transport_conserved_combinations`.

## iii. Table of contents

- A. Weighted transport on a box

## iv. References

- OpenStax, _Calculus Volume 3_, Section 6.8, the divergence theorem (Theorem 6.20),
  `https://openstax.org/books/calculus-volume-3/pages/6-8-the-divergence-theorem`.
- J. B. Rawlings and J. G. Ekerdt, _Chemical Reactor Analysis and Design Fundamentals_,
  2nd edition, Nob Hill Publishing, freely distributed by the authors at
  `https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/`, Exercise 2.8, Equation 2.67,
  the element balance of a balanced stoichiometric matrix (pp. 58–59).
-/

public section

namespace WantedExt.EarthScience

open MeasureTheory

/-! ## A. Weighted transport on a box -/

/-- Conserved combinations in multispecies transport on a nondegenerate closed box
`Ω = Set.Icc a b = ∏ i, [a i, b i]` in `Fin 3 → ℝ` with `a i < b i`, over an open time
interval `I`: if the species concentrations `c` and fluxes `J` are continuously
differentiable on a neighbourhood of `I × Ω` and satisfy `c_t + ∇·J = S r(c)` with
stoichiometric matrix `S` and continuous rates `r`, then for every real left-null vector
`ℓ` of `S`, the rate of the `ℓ`-weighted total is minus the `ℓ`-weighted outward boundary
flux, and the total is constant on `I` when that flux vanishes at all times in `I`. The
boundary term is the face-by-face outward flux `ControlVolumes.boxOutwardFlux`, with outward
normals; per-species no-flux implies the vanishing weighted-flux hypothesis by linearity.
With molar concentrations, element-count rows of a balanced stoichiometric matrix give the
interpretation as conserved element amounts; an arbitrary left-null row need not be an
element-count row. Other domains are not covered.

Sources: OpenStax, _Calculus Volume 3_, Section 6.8, the divergence theorem (Theorem 6.20),
`https://openstax.org/books/calculus-volume-3/pages/6-8-the-divergence-theorem`; J. B. Rawlings
and J. G. Ekerdt, _Chemical Reactor Analysis and Design Fundamentals_, 2nd edition, Nob Hill
Publishing, freely distributed by the authors at
`https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/`, Exercise 2.8, Equation 2.67, the
element balance of a balanced stoichiometric matrix (pp. 58–59). -/
public theorem multispecies_transport_conserved_combinations
    (n m : ℕ) (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i)
    (I : Set ℝ) (hI : IsOpen I) (hIconv : Convex ℝ I)
    (c : ℝ → (Fin 3 → ℝ) → Fin n → ℝ)
    (J : ℝ → (Fin 3 → ℝ) → Fin n → Fin 3 → ℝ)
    (S : Fin n → Fin m → ℝ) (r : (Fin n → ℝ) → Fin m → ℝ)
    (l : Fin n → ℝ)
    (U : Set (ℝ × (Fin 3 → ℝ))) (hU : IsOpen U)
    (hsub : Set.prod I (Set.Icc a b) ⊆ U)
    (hc : ContDiffOn ℝ 1 (Function.uncurry c) U)
    (hJ : ContDiffOn ℝ 1 (Function.uncurry J) U)
    (hr : Continuous r)
    (hpde : ∀ t ∈ I, ∀ x ∈ Set.Icc a b, ∀ i,
      deriv (fun τ => c τ x i) t
        + MathlibExt.Probability.FokkerPlanck.divergence (fun y k => J t y i k) x
        = ∑ j, S i j * r (c t x) j)
    (hcons : ∀ j, ∑ i, l i * S i j = 0) :
    (∀ t ∈ I, HasDerivAt (fun τ => ∫ x in Set.Icc a b, ∑ i, l i * c τ x i)
      (-ControlVolumes.boxOutwardFlux (n := 2) a b
        (fun x k => ∑ i, l i * J t x i k)) t)
    ∧ ((∀ t ∈ I, ControlVolumes.boxOutwardFlux (n := 2) a b
          (fun x k => ∑ i, l i * J t x i k) = 0)
        → ∀ t₁ ∈ I, ∀ t₂ ∈ I,
          (∫ x in Set.Icc a b, ∑ i, l i * c t₁ x i)
            = ∫ x in Set.Icc a b, ∑ i, l i * c t₂ x i)
    := by
  classical
  have _ := hr
  let u : ℝ → (Fin 3 → ℝ) → ℝ := fun t x => ∑ i, l i * c t x i
  let q : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun t x k => ∑ i, l i * J t x i k
  have hu : ContDiffOn ℝ 1 (Function.uncurry u) U :=
    ContDiffOn.sum fun i _ => contDiffOn_const.mul (contDiffOn_pi.1 hc i)
  have hq : ContDiffOn ℝ 1 (Function.uncurry q) U :=
    contDiffOn_pi.2 fun k => ContDiffOn.sum fun i _ =>
      contDiffOn_const.mul (contDiffOn_pi.1 (contDiffOn_pi.1 hJ i) k)
  have hbalance : ∀ t ∈ I, HasDerivAt (fun τ => ∫ x in Set.Icc a b, u τ x)
      (-ControlVolumes.boxOutwardFlux (n := 2) a b (q t)) t := by
    intro t ht
    have hct : ∀ x ∈ Set.Icc a b, ∀ i, DifferentiableAt ℝ (fun τ => c τ x i) t := by
      intro x hx i
      exact (((contDiffOn_pi.1 hc i).contDiffAt
        (hU.mem_nhds (hsub ⟨ht, hx⟩))).comp t
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
    have hJx : ∀ x ∈ Set.Icc a b, ∀ i k,
        DifferentiableAt ℝ (fun y => J t y i k) x := by
      intro x hx i k
      exact (((contDiffOn_pi.1 (contDiffOn_pi.1 hJ i) k).contDiffAt
        (hU.mem_nhds (hsub ⟨ht, hx⟩))).comp x
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
    have htime : ∀ x ∈ Set.Icc a b,
        deriv (fun τ => u τ x) t = ∑ i, l i * deriv (fun τ => c τ x i) t := by
      intro x hx
      exact (HasDerivAt.fun_sum fun i _ =>
        (hct x hx i).hasDerivAt.const_mul (l i)).deriv
    have hdiv : ∀ x ∈ Set.Icc a b,
        MathlibExt.Probability.FokkerPlanck.divergence (q t) x =
          ∑ i, l i * MathlibExt.Probability.FokkerPlanck.divergence (fun y k => J t y i k) x := by
      intro x hx
      unfold MathlibExt.Probability.FokkerPlanck.divergence
        MathlibExt.Probability.FokkerPlanck.pderiv
      simp only [q, fderiv_fun_sum (fun i _ => (hJx x hx i _).const_mul (l i)),
        fderiv_const_mul (hJx x hx _ _), sum_apply,
        smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hlaw : ∀ x ∈ Set.Icc a b,
        deriv (fun τ => u τ x) t = -MathlibExt.Probability.FokkerPlanck.divergence (q t) x := by
      intro x hx
      have hreac : ∑ i, l i * (∑ j, S i j * r (c t x) j) = 0 := by
        simp only [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, hcons, zero_mul, Finset.sum_const_zero]
      have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) =>
        congrArg (fun z : ℝ => l i * z) (hpde t ht x hx i))
      rw [htime x hx, hdiv x hx]
      simp only [mul_add, Finset.sum_add_distrib] at hsum
      linarith
    have hup : ContDiffOn ℝ 1 (Function.uncurry u) (Set.prod I (Set.Icc a b)) :=
      hu.mono hsub
    have hder := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume)
      (hI.mem_nhds ht) isCompact_Icc isCompact_Icc.measure_ne_top Set.Subset.rfl hup
    have hcont : ContinuousOn
        (fun p : ℝ × (Fin 3 → ℝ) => fderiv ℝ (fun τ => u τ p.2) p.1)
        (Set.prod I (Set.Icc a b)) := (hup.fderiv_left hI (n := 0)).continuousOn
    have hint : IntegrableOn (fun x => fderiv ℝ (fun τ => u τ x) t) (Set.Icc a b) :=
      (hcont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => ⟨ht, hx⟩)).integrableOn_compact isCompact_Icc
    have hscalar : HasDerivAt (fun τ => ∫ x in Set.Icc a b, u τ x)
        (∫ x in Set.Icc a b, deriv (fun τ => u τ x) t) t := by
      simpa only [ContinuousLinearMap.integral_apply hint, deriv] using hder.hasDerivAt
    let V : Set (Fin 3 → ℝ) := (fun x => (t, x)) ⁻¹' U
    have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
    have hbox : Set.Icc a b ⊆ V := fun x hx => hsub ⟨ht, hx⟩
    have hqt : ContDiffOn ℝ 1 (q t) V :=
      hq.comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => hx)
    have hflux := ControlVolumes.integral_divergence_box hab hV hbox hqt
    have hid : (∫ x in Set.Icc a b, deriv (fun τ => u τ x) t) =
        -ControlVolumes.boxOutwardFlux (n := 2) a b (q t) := by
      rw [setIntegral_congr_fun measurableSet_Icc hlaw, integral_neg, hflux]
    rwa [hid] at hscalar
  refine ⟨hbalance, ?_⟩
  intro hzero t₁ ht₁ t₂ ht₂
  have hz : ∀ t ∈ I, HasDerivAt (fun τ => ∫ x in Set.Icc a b, u τ x) 0 t := by
    intro t ht
    simpa only [q, hzero t ht, neg_zero] using hbalance t ht
  exact hI.is_const_of_deriv_eq_zero hIconv.isPreconnected
    (fun t ht => (hz t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hz t ht).deriv) ht₁ ht₂

end WantedExt.EarthScience
