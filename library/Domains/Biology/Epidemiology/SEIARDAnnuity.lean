/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Annuity identity and level premium for SEIARD infectious-disease insurance

Infinite-horizon occupancy annuities for the SEIARD infectious-disease insurance model, with
the annuity identity and the level premium formula.

## Main definitions

* `occupancyAnnuity`: the infinite-horizon actuarial present value of the occupancy of two
  compartments at a force of interest.
* `levelPremium`: the equivalence-principle level premium, the quotient of the benefit
  annuity by the premium annuity.

## Main results

* `annuity_identity_and_level_premium`: for population-fraction trajectories (every
  compartment nonnegative and the six summing to 1 for `t ≥ 0`) solving the six SEIARD
  equations, with nonnegative rates, `p ∈ [0, 1]`, positive total population `N` and
  positive living population `NL t` for `t ≥ 0`, equal recovery and disease death rates
  in the infected compartments, no initially removed policyholders and positive force of
  interest, both discounted occupancies are integrable, the annuity identity holds, and
  when the premium annuity is positive the level premium is given in terms of the benefit
  annuity, the force of interest and the removal rate, and balances present values. The
  proof applies the fundamental theorem of calculus
  on `(0, ∞)` to `exp(-interest*t)*(r t + d t)`. Its derivative is `-interest` times the
  discounted removed occupancy plus `(γI+δI)` times the discounted infected occupancy. It
  is `0` at `t = 0` because no policyholder is initially removed, and it vanishes at
  infinity. So `interest * ∫ e^{-interest t}(r+d) = (γI+δI) * Aia`, which is combined with
  the discounted population-fraction identity.

## References

* A. Zinihi, M. Ehrhardt and M. R. Sidi Ammi, "Actuarial Analysis of an Infectious
Disease Insurance Based on an SEIARD Epidemiological Model", North American Actuarial Journal
(2026), 1–22, https://doi.org/10.1080/10920277.2026.2664588.
* ArXiv version: arXiv:2508.06580v1, https://doi.org/10.48550/arXiv.2508.06580, model (3)–(4),
normalized system (5)–(6), Proposition 1 and Corollary 1, and Section 3.1, Proposition 2 and
relation (7).
-/

@[expose] public section

namespace WantedExt.Biology.SEIARDAnnuityWanted

open MeasureTheory

/-- The infinite-horizon actuarial present value `∫₀^∞ e^(-δ t) (u(t) + v(t)) dt` of the
occupancy of two compartments `u, v` at force of interest `δ`, taken to be `0` when the integrand
is not integrable on `[0, ∞)`.

Zinihi, Ehrhardt and Sidi Ammi define these present values for the SEIARD fractions with a
discount rate `δ ≥ 0` (Section 3.1), over an infinite horizon in Proposition 2. -/
noncomputable def occupancyAnnuity (interest : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), Real.exp (-interest * t) * (u t + v t)

/-- The level premium `ā^(i+a) / ā^(s+e)` at force of interest `δ`: the quotient of the present
value `ā^(i+a)` of unit-rate benefits paid in states `i, a` by the present value `ā^(s+e)` of a
unit premium rate paid in states `s, e`, both `occupancyAnnuity` at `δ`, with the convention
`x / 0 = 0`. It is the equivalence-principle premium when both annuities are finite and the
premium annuity is positive.

Zinihi, Ehrhardt and Sidi Ammi define the level premium as `ā^(i+a) / ā^(s+e)` (Section 3.1). -/
noncomputable def levelPremium (interest : ℝ) (s e i a : ℝ → ℝ) : ℝ :=
  occupancyAnnuity interest i a / occupancyAnnuity interest s e

/-- **SEIARD annuity identity and level premium.** For global population-fraction trajectories
solving the six SEIARD equations, equal recovery and disease death rates in the infected
compartments, no initially removed policyholders, and positive force of interest, both
discounted occupancies are integrable and
`Ase + (1 + (γI + δI) / interest) * Aia = 1 / interest`.
Here `interest` is distinct from the disease death rates `δI,δA`. The hypotheses also take
nonnegative rates `β, α, κ, γI, γA, δI, δA` and `p ∈ [0, 1]` (`hparameters`), a positive total
population `N` (`hN`) and a positive living population `NL t` for `t ≥ 0` (`hNL`).

The population-fraction hypothesis records the nonnegativity and normalization supplied by
the source's well-posedness discussion; existence and uniqueness are not separate claims here.
The factor `N / NL t` retains the displayed normalization without specifying what `NL` counts
or requiring it to be constant. A constant normalization is obtained with a constant `NL`.

The premium refinement applies when `0 < Ase`: its denominator is positive, and the level
premium equals `interest * Aia / (1 - (interest + γI + δI) * Aia)` and balances present values.
This condition makes the premium meaningful and does not restrict the annuity identity;
the source's initial normalization also permits `Ase = 0` when everyone starts infected.

No sign bounds on the model parameters or `N` are needed because the infection terms cancel in
`(s + e + i + a)'`; `_hNL : ∀ t, 0 ≤ t → 0 < NL t` is retained with a leading underscore so the
denominator `NL t` in `N / NL t` is nonzero.

Sources: A. Zinihi, M. Ehrhardt and M. R. Sidi Ammi, "Actuarial Analysis of an Infectious
Disease Insurance Based on an SEIARD Epidemiological Model", North American Actuarial Journal
(2026), 1–22, https://doi.org/10.1080/10920277.2026.2664588.
ArXiv version: arXiv:2508.06580v1, https://doi.org/10.48550/arXiv.2508.06580, model (3)–(4),
normalized system (5)–(6), Proposition 1 and Corollary 1, and Section 3.1, Proposition 2 and
relation (7). -/
public theorem annuity_identity_and_level_premium
    (β α p κ γI γA δI δA N interest : ℝ) (NL s e i a r d : ℝ → ℝ)
    (_hNL : ∀ t : ℝ, 0 ≤ t → 0 < NL t)
    (hinterest : 0 < interest)
    (hs : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt s (-(β * (N / NL t) * s t * (i t + κ * a t))) t)
    (he : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt e (β * (N / NL t) * s t * (i t + κ * a t) - α * e t) t)
    (hi : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt i (p * α * e t - (γI + δI) * i t) t)
    (ha : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt a ((1 - p) * α * e t - (γA + δA) * a t) t)
    (hr : ∀ t : ℝ, 0 ≤ t → HasDerivAt r (γI * i t + γA * a t) t)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt d (δI * i t + δA * a t) t)
    (hfractions : ∀ t : ℝ, 0 ≤ t →
      0 ≤ s t ∧ 0 ≤ e t ∧ 0 ≤ i t ∧ 0 ≤ a t ∧ 0 ≤ r t ∧ 0 ≤ d t ∧
        s t + e t + i t + a t + r t + d t = 1)
    (hγ : γI = γA) (hδ : δI = δA)
    (hinitial : s 0 + e 0 + i 0 + a 0 = 1) :
    let Ase := occupancyAnnuity interest s e
    let Aia := occupancyAnnuity interest i a
    IntegrableOn (fun t : ℝ => Real.exp (-interest * t) * (s t + e t)) (Set.Ici 0) ∧
    IntegrableOn (fun t : ℝ => Real.exp (-interest * t) * (i t + a t)) (Set.Ici 0) ∧
    Ase + (1 + (γI + δI) / interest) * Aia = 1 / interest ∧
    (0 < Ase →
      0 < 1 - (interest + γI + δI) * Aia ∧
      levelPremium interest s e i a =
        interest * Aia / (1 - (interest + γI + δI) * Aia) ∧
      levelPremium interest s e i a * Ase = Aia) := by
  have hδne : interest ≠ 0 := ne_of_gt hinterest
  have hbd : ∀ t : ℝ, 0 ≤ t → 0 ≤ s t + e t ∧ s t + e t ≤ 1 ∧
      0 ≤ i t + a t ∧ i t + a t ≤ 1 ∧ 0 ≤ r t + d t ∧ r t + d t ≤ 1 := by
    intro t ht
    obtain ⟨hs0, he0, hi0, ha0, hr0, hd0, hsum⟩ := hfractions t ht
    refine ⟨add_nonneg hs0 he0, ?_, add_nonneg hi0 ha0, ?_, add_nonneg hr0 hd0, ?_⟩ <;> linarith
  have hcont_s : ContinuousOn s (Set.Ici 0) := fun x hx =>
    ((hs x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt)
  have hcont_e : ContinuousOn e (Set.Ici 0) := fun x hx =>
    ((he x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt)
  have hcont_i : ContinuousOn i (Set.Ici 0) := fun x hx =>
    ((hi x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt)
  have hcont_a : ContinuousOn a (Set.Ici 0) := fun x hx =>
    ((ha x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt)
  have hcont_r : ContinuousOn r (Set.Ici 0) := fun x hx =>
    ((hr x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt)
  have hcont_d : ContinuousOn d (Set.Ici 0) := fun x hx =>
    ((hd x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt)
  have hcont_se : ContinuousOn (fun t => s t + e t) (Set.Ici 0) := hcont_s.add hcont_e
  have hcont_ia : ContinuousOn (fun t => i t + a t) (Set.Ici 0) := hcont_i.add hcont_a
  have hcont_rd : ContinuousOn (fun t => r t + d t) (Set.Ici 0) := hcont_r.add hcont_d
  have hlin : Continuous (fun t : ℝ => -interest * t) := continuous_const.mul continuous_id
  have hcont_E : ContinuousOn (fun t : ℝ => Real.exp (-interest * t)) (Set.Ici 0) :=
    (Real.continuous_exp.comp hlin).continuousOn
  have hmeas_se : AEStronglyMeasurable (fun t => s t + e t) (volume.restrict (Set.Ioi 0)) :=
    (hcont_se.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hmeas_ia : AEStronglyMeasurable (fun t => i t + a t) (volume.restrict (Set.Ioi 0)) :=
    (hcont_ia.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hmeas_rd : AEStronglyMeasurable (fun t => r t + d t) (volume.restrict (Set.Ioi 0)) :=
    (hcont_rd.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hEint : IntegrableOn (fun t : ℝ => Real.exp (-interest * t)) (Set.Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hinterest
  have hbound_se : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖s t + e t‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨h0, h1, _, _, _, _⟩ := hbd t (le_of_lt (Set.mem_Ioi.mp ht))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hbound_ia : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖i t + a t‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨_, _, h0, h1, _, _⟩ := hbd t (le_of_lt (Set.mem_Ioi.mp ht))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hbound_rd : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖r t + d t‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨_, _, _, _, h0, h1⟩ := hbd t (le_of_lt (Set.mem_Ioi.mp ht))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hse_Ioi : IntegrableOn (fun t : ℝ => Real.exp (-interest * t) * (s t + e t))
      (Set.Ioi 0) := by
    have hfun : (fun t : ℝ => Real.exp (-interest * t) * (s t + e t))
        = (fun t : ℝ => (s t + e t) * Real.exp (-interest * t)) := by
      ext t; ring
    rw [hfun]
    exact Integrable.bdd_mul hEint hmeas_se hbound_se
  have hia_Ioi : IntegrableOn (fun t : ℝ => Real.exp (-interest * t) * (i t + a t))
      (Set.Ioi 0) := by
    have hfun : (fun t : ℝ => Real.exp (-interest * t) * (i t + a t))
        = (fun t : ℝ => (i t + a t) * Real.exp (-interest * t)) := by
      ext t; ring
    rw [hfun]
    exact Integrable.bdd_mul hEint hmeas_ia hbound_ia
  have hrd_Ioi : IntegrableOn (fun t : ℝ => Real.exp (-interest * t) * (r t + d t))
      (Set.Ioi 0) := by
    have hfun : (fun t : ℝ => Real.exp (-interest * t) * (r t + d t))
        = (fun t : ℝ => (r t + d t) * Real.exp (-interest * t)) := by
      ext t; ring
    rw [hfun]
    exact Integrable.bdd_mul hEint hmeas_rd hbound_rd
  have hse_Ici : IntegrableOn (fun t : ℝ => Real.exp (-interest * t) * (s t + e t)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hse_Ioi
  have hia_Ici : IntegrableOn (fun t : ℝ => Real.exp (-interest * t) * (i t + a t)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hia_Ioi
  have hEval : ∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) = 1 / interest := by
    have h := integral_exp_mul_Ioi (show -interest < 0 by linarith) (0 : ℝ)
    rw [h]
    have h0 : -interest * (0:ℝ) = 0 := mul_zero _
    rw [h0, Real.exp_zero]
    simp
  have hq_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t => r t + d t) ((γI + δI) * (i t + a t)) t := by
    intro t ht
    have hsum := (hr t ht).add (hd t ht)
    have hval : (γI * i t + γA * a t) + (δI * i t + δA * a t) = (γI + δI) * (i t + a t) := by
      rw [hγ, hδ]; ring
    rw [hval] at hsum
    exact hsum
  have hE_deriv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-interest * t))
      (Real.exp (-interest * t) * (-interest)) t :=
    fun t => (hasDerivAt_const_mul (-interest)).exp
  have hG_deriv : ∀ t : ℝ, t ∈ Set.Ioi (0:ℝ) → HasDerivAt
      (fun t => Real.exp (-interest * t) * (r t + d t))
      (Real.exp (-interest * t) * (-interest) * (r t + d t) +
        Real.exp (-interest * t) * ((γI + δI) * (i t + a t))) t := by
    intro t ht
    exact (hE_deriv t).mul (hq_deriv t (le_of_lt (Set.mem_Ioi.mp ht)))
  have hcont_G : ContinuousOn (fun t : ℝ => Real.exp (-interest * t) * (r t + d t)) (Set.Ici 0) :=
    hcont_E.mul hcont_rd
  have hE_lim : Filter.Tendsto (fun t : ℝ => Real.exp (-interest * t)) Filter.atTop (nhds 0) := by
    have hexp0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop hinterest Filter.tendsto_id)
    have hfun : ((fun x : ℝ => Real.exp (-x)) ∘ (fun x : ℝ => interest * id x))
        = (fun t : ℝ => Real.exp (-interest * t)) := by
      ext t
      simp [Function.comp_apply, neg_mul]
    rw [hfun] at hexp0
    exact hexp0
  have hG_lim : Filter.Tendsto (fun t : ℝ => Real.exp (-interest * t) * (r t + d t))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun t => Real.exp (-interest * t)) ?_ hE_lim
    filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    obtain ⟨_, _, _, _, h0, h1⟩ := hbd t ht
    have hq1 : ‖r t + d t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1
    calc ‖Real.exp (-interest * t) * (r t + d t)‖
        = Real.exp (-interest * t) * ‖r t + d t‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      _ ≤ Real.exp (-interest * t) * 1 :=
          mul_le_mul_of_nonneg_left hq1 (Real.exp_nonneg _)
      _ = Real.exp (-interest * t) := mul_one _
  have hG'_eq : (fun t : ℝ => Real.exp (-interest * t) * (-interest) * (r t + d t) +
        Real.exp (-interest * t) * ((γI + δI) * (i t + a t)))
      = (fun t : ℝ => -interest * (Real.exp (-interest * t) * (r t + d t)) +
        (γI + δI) * (Real.exp (-interest * t) * (i t + a t))) := by
    ext t; ring
  have hG'_int : IntegrableOn
      (fun t : ℝ => Real.exp (-interest * t) * (-interest) * (r t + d t) +
        Real.exp (-interest * t) * ((γI + δI) * (i t + a t))) (Set.Ioi 0) := by
    rw [hG'_eq]
    exact Integrable.add (Integrable.const_mul hrd_Ioi (-interest))
      (Integrable.const_mul hia_Ioi (γI + δI))
  have hFTC : ∫ t in Set.Ioi (0:ℝ), (Real.exp (-interest * t) * (-interest) * (r t + d t) +
      Real.exp (-interest * t) * ((γI + δI) * (i t + a t)))
      = 0 - (Real.exp (-interest * 0) * (r 0 + d 0)) :=
    integral_Ioi_of_hasDerivAt_of_tendsto
      (hcont_G.continuousWithinAt (Set.mem_Ici.mpr (le_refl 0))) hG_deriv hG'_int hG_lim
  have hq0 : r 0 + d 0 = 0 := by
    obtain ⟨_, _, _, _, _, _, hsum⟩ := hfractions 0 (le_refl 0)
    linarith [hinitial]
  have hsplit : ∫ t in Set.Ioi (0:ℝ), (Real.exp (-interest * t) * (-interest) * (r t + d t) +
      Real.exp (-interest * t) * ((γI + δI) * (i t + a t)))
      = -interest * (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (r t + d t)) +
        (γI + δI) * (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (i t + a t)) := by
    rw [hG'_eq, integral_add (Integrable.const_mul hrd_Ioi (-interest))
      (Integrable.const_mul hia_Ioi (γI + δI)), integral_const_mul, integral_const_mul]
  have hRD : -interest * (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (r t + d t))
      + (γI + δI) * (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (i t + a t)) = 0 := by
    rw [← hsplit, hFTC]
    simp [hq0]
  have hsum_int : ∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t)
      = (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (s t + e t))
      + (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (i t + a t))
      + (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (r t + d t)) := by
    have hcongr : Set.EqOn (fun t : ℝ => Real.exp (-interest * t))
        (fun t : ℝ => Real.exp (-interest * t) * (s t + e t) +
          Real.exp (-interest * t) * (i t + a t) + Real.exp (-interest * t) * (r t + d t))
        (Set.Ioi 0) := by
      intro t ht
      obtain ⟨_, _, _, _, _, _, hsum⟩ := hfractions t (le_of_lt (Set.mem_Ioi.mp ht))
      have hsum' : (1:ℝ) = (s t + e t) + (i t + a t) + (r t + d t) := by linarith
      have hE : Real.exp (-interest * t) * 1
          = Real.exp (-interest * t) * (s t + e t) + Real.exp (-interest * t) * (i t + a t) +
            Real.exp (-interest * t) * (r t + d t) := by
        conv_lhs => rw [hsum']
        ring
      simpa using hE
    have hseia : Integrable (fun t : ℝ => Real.exp (-interest * t) * (s t + e t) +
        Real.exp (-interest * t) * (i t + a t)) (volume.restrict (Set.Ioi 0)) :=
      Integrable.add hse_Ioi hia_Ioi
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_add hseia hrd_Ioi, integral_add hse_Ioi hia_Ioi]
  have h1 : (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (s t + e t))
      + (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (i t + a t))
      + (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (r t + d t)) = 1 / interest := by
    rw [← hsum_int, hEval]
  have hAse : occupancyAnnuity interest s e
      = ∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (s t + e t) := by
    unfold occupancyAnnuity
    rw [integral_Ici_eq_integral_Ioi]
  have hAia : occupancyAnnuity interest i a
      = ∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (i t + a t) := by
    unfold occupancyAnnuity
    rw [integral_Ici_eq_integral_Ioi]
  have hdi : interest * (1 / interest) = (1:ℝ) := by field_simp
  have hRD' : interest * (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (r t + d t))
      = (γI + δI) * (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (i t + a t)) := by
    linarith [hRD]
  have h2 : interest * (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (s t + e t)) +
      (interest + (γI + δI)) * (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (i t + a t))
      = 1 := by
    have h1δ := congrArg (fun x => interest * x) h1
    rw [mul_add, mul_add, hdi] at h1δ
    linarith [hRD']
  have hid : occupancyAnnuity interest s e +
      (1 + (γI + δI) / interest) * occupancyAnnuity interest i a = 1 / interest := by
    rw [hAse, hAia]
    have hmul : interest * ((1 + (γI + δI) / interest) *
        (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (i t + a t)))
        = (interest + (γI + δI)) *
          (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (i t + a t)) := by
      field_simp
    have key : interest * ((∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (s t + e t))
        + (1 + (γI + δI) / interest) *
          (∫ t in Set.Ioi (0:ℝ), Real.exp (-interest * t) * (i t + a t)))
        = interest * (1 / interest) := by
      rw [mul_add, hmul, hdi]
      exact h2
    exact mul_left_cancel₀ hδne key
  refine ⟨hse_Ici, hia_Ici, hid, fun hAse_pos => ?_⟩
  have hD : 1 - (interest + γI + δI) * occupancyAnnuity interest i a
      = interest * occupancyAnnuity interest s e := by
    have hmul : interest * ((1 + (γI + δI) / interest) * occupancyAnnuity interest i a)
        = (interest + γI + δI) * occupancyAnnuity interest i a := by
      field_simp
      ring
    have h1' := congrArg (fun x => interest * x) hid
    rw [mul_add, hmul, hdi] at h1'
    linarith
  have hAne : occupancyAnnuity interest s e ≠ 0 := ne_of_gt hAse_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [hD]
    exact mul_pos hinterest hAse_pos
  · unfold levelPremium
    rw [hD]
    exact (mul_div_mul_left _ _ hδne).symm
  · unfold levelPremium
    exact div_mul_cancel₀ _ hAne

end WantedExt.Biology.SEIARDAnnuityWanted
