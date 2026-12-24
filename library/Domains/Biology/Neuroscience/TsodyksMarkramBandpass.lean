/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.TsodyksMarkramMeanField
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Band-pass frequency tuning of a facilitating–depressing synapse

We derive the band-pass threshold and the peak-rate formula `fPeak U τF τD` from the continuous
mean-field equations for a synapse with both facilitation and depression. At positive rates `f`,
the derivative of per-spike efficacy is a positive factor times `fPeak U τF τD - f`. The peak
is therefore interior exactly when `τF * (1 - U) > U * τD`; at equality its rate is zero.

## References

* [M. Tsodyks, K. Pawelzik and H. Markram, *Neural networks with dynamic synapses*
  (§3, Eq. (3.1))][tsodyks1998dynamic] gives the continuous mean-field equations. Section 2
  treats steady states for periodic spike trains.
* [P. Dayan and L. F. Abbott, *Theoretical Neuroscience*
  (Ch. 5, §5.8)][dayan2001theoretical] provides background on facilitation and depression,
  treating them separately.
-/

namespace WantedExt.Biology.TsodyksMarkramBandpassWanted

open Real Set Domains.Biology.Neuroscience.TsodyksMarkramMeanField

-- The denominator after eliminating the release and resource fractions.
private noncomputable def denom (U τF τD f : ℝ) : ℝ :=
  1 + U * f * (τF + τD) + U * f ^ 2 * τF * τD

private theorem efficacy_eq {U τF τD f : ℝ} (A : ℝ) (hU : 0 < U) (hF : 0 < τF)
    (hD : 0 < τD) (hf : 0 ≤ f) :
    efficacyMf A U τF τD f = A * U * (1 + f * τF) / denom U τF τD f := by
  unfold efficacyMf xMf uMf denom
  field_simp (disch := positivity)
  ring

-- Differentiate the quotient only on positive rates, where it agrees locally with efficacy.
private theorem hasDerivAt_efficacy {U τF τD f : ℝ} (A : ℝ) (hU : 0 < U) (hF : 0 < τF)
    (hD : 0 < τD) (hf : 0 < f) :
    HasDerivAt (efficacyMf A U τF τD)
      (A * U * (τF * (1 - U) - U * τD * (1 + f * τF) ^ 2) / denom U τF τD f ^ 2) f := by
  have hid := hasDerivAt_id' f
  have hn := ((hid.mul_const τF).const_add 1).const_mul (A * U)
  have hd := (((hid.const_mul U).mul_const (τF + τD)).const_add 1).add
    ((((hasDerivAt_pow 2 f).const_mul U).mul_const τF).mul_const τD)
  have hdpos : 0 < denom U τF τD f := by unfold denom; positivity
  apply HasDerivAt.congr_of_eventuallyEq (f := fun t => A * U * (1 + t * τF) / denom U τF τD t)
  · convert! hn.fun_div hd hdpos.ne' using 1
    simp [denom]
    ring
  · filter_upwards [eventually_gt_nhds hf] with t ht
    exact efficacy_eq A hU hF hD ht.le

-- Factoring the difference of squares isolates the only factor that can change sign.
private theorem deriv_factor {A U τF τD f : ℝ} (hA : 0 < A) (hU : 0 < U) (hU1 : U < 1)
    (hF : 0 < τF) (hD : 0 < τD) (hf : 0 < f) :
    ∃ k > 0, deriv (efficacyMf A U τF τD) f = k * (fPeak U τF τD - f) := by
  let r := √(τF * (1 - U) / (U * τD))
  have hr : r ^ 2 * (U * τD) = τF * (1 - U) :=
    (eq_div_iff (mul_pos hU hD).ne').mp
      (sq_sqrt (div_nonneg (mul_nonneg hF.le (sub_nonneg.mpr hU1.le)) (mul_pos hU hD).le))
  have hshift : τF * (fPeak U τF τD - f) = r - (1 + f * τF) := by
    dsimp [fPeak, r]
    field_simp
    ring
  refine ⟨A * U * (U * τD) * (r + (1 + f * τF)) / denom U τF τD f ^ 2 * τF,
    by dsimp [r, denom]; positivity, ?_⟩
  rw [(hasDerivAt_efficacy A hU hF hD hf).deriv, mul_assoc _ τF _, hshift, ← hr]
  ring

-- Include the peak as an endpoint on each side so strict monotonicity also proves maximality.
private theorem strict_peak {E : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hc : ContinuousOn E (Ioi 0))
    (hl : ∀ f ∈ Ioo 0 p, 0 < deriv E f) (hr : ∀ f ∈ Ioi p, deriv E f < 0) :
    StrictMonoOn E (Ioo 0 p) ∧ StrictAntiOn E (Ioi p) ∧
      ∀ f > 0, f ≠ p → E f < E p := by
  have inc : StrictMonoOn E (Ioc 0 p) :=
    strictMonoOn_of_deriv_pos (convex_Ioc 0 p) (hc.mono fun _ hf => hf.1) (by
      rwa [interior_Ioc])
  have dec : StrictAntiOn E (Ici p) :=
    strictAntiOn_of_deriv_neg (convex_Ici p) (hc.mono (Ici_subset_Ioi.mpr hp)) (by
      rwa [interior_Ici])
  refine ⟨inc.mono Ioo_subset_Ioc_self, dec.mono Ioi_subset_Ici_self, ?_⟩
  intro f hf hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact inc ⟨hf, h.le⟩ ⟨hp, le_rfl⟩ h
  · exact dec le_rfl h.le h

/-- **Band-pass frequency tuning of a facilitating–depressing synapse.** In the
continuous mean-field steady-state approximation of a Tsodyks–Markram synapse with
baseline utilization `0 < U < 1`, facilitation time `τF > 0`, depression time `τD > 0`
and absolute efficacy `A > 0` driven at rate `f ≥ 0`, the steady-state release
probability is `uMf U τF f = U * (1 + f * τF) / (1 + U * f * τF)`, the available
resources are `xMf U τF τD f = 1 / (1 + uMf U τF f * f * τD)`, and the per-spike
efficacy `efficacyMf A U τF τD f = A * uMf U τF f * xMf U τF τD f` equals the closed
form `A * U * (1 + f * τF) / (1 + U * f * (τF + τD) + U * f ^ 2 * τF * τD)`. If
`τF * (1 - U) > U * τD` (facilitation dominates depression at low rates) the efficacy
is strictly unimodal on `(0, ∞)`: strictly increasing on `(0, fPeak U τF τD)` and
strictly decreasing on `(fPeak U τF τD, ∞)`, attaining its unique maximum at the
positive rate `fPeak U τF τD = (1 / τF) * (√(τF * (1 - U) / (U * τD)) - 1)`. If
`τF * (1 - U) ≤ U * τD` the derivative of the efficacy is negative at every `f > 0`,
so the synapse acts as a low-pass filter on `(0, ∞)`. Hence a unique interior
band-pass peak exists if and only if `τF * (1 - U) > U * τD`.

Sources: M. Tsodyks, K. Pawelzik and H. Markram, "Neural networks with dynamic
synapses", Neural Computation 10(4) (1998), 821–835, §2,
https://doi.org/10.1162/089976698300017502; P. Dayan and L. F. Abbott, Theoretical
Neuroscience, MIT Press, 2001, Ch. 5, §5.8,
https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/. -/
public theorem meanField_efficacy_bandpass
    (U τF τD A : ℝ) (hU0 : 0 < U) (hU1 : U < 1)
    (hτF : 0 < τF) (hτD : 0 < τD) (hA : 0 < A) :
    (∀ f : ℝ, 0 ≤ f →
      efficacyMf A U τF τD f
        = A * U * (1 + f * τF) / (1 + U * f * (τF + τD) + U * f ^ 2 * τF * τD))
    ∧ (τF * (1 - U) > U * τD →
        0 < fPeak U τF τD
        ∧ StrictMonoOn (efficacyMf A U τF τD) (Set.Ioo 0 (fPeak U τF τD))
        ∧ StrictAntiOn (efficacyMf A U τF τD) (Set.Ioi (fPeak U τF τD))
        ∧ ∀ f : ℝ, 0 < f → f ≠ fPeak U τF τD →
            efficacyMf A U τF τD f < efficacyMf A U τF τD (fPeak U τF τD))
    ∧ (τF * (1 - U) ≤ U * τD →
        ∀ f : ℝ, 0 < f → deriv (efficacyMf A U τF τD) f < 0)
    ∧ ((∃ fstar : ℝ, 0 < fstar
          ∧ StrictMonoOn (efficacyMf A U τF τD) (Set.Ioo 0 fstar)
          ∧ StrictAntiOn (efficacyMf A U τF τD) (Set.Ioi fstar)
          ∧ ∀ f : ℝ, 0 < f → f ≠ fstar →
              efficacyMf A U τF τD f < efficacyMf A U τF τD fstar)
        ↔ τF * (1 - U) > U * τD) := by
  let E := efficacyMf A U τF τD
  let p := fPeak U τF τD
  have hp : 0 < p ↔ τF * (1 - U) > U * τD := by
    dsimp [p, fPeak]
    rw [mul_pos_iff_of_pos_left (by positivity), sub_pos, Real.lt_sqrt zero_le_one,
      lt_div_iff₀ (mul_pos hU0 hτD)]
    simp
  have factor {f : ℝ} (hf : 0 < f) : ∃ k > 0, deriv E f = k * (p - f) :=
    deriv_factor hA hU0 hU1 hτF hτD hf
  have neg {f : ℝ} (hf : 0 < f) (hpf : p < f) : deriv E f < 0 := by
    obtain ⟨k, hk, he⟩ := factor hf
    rw [he]
    exact mul_neg_of_pos_of_neg hk (sub_neg.mpr hpf)
  have hc : ContinuousOn E (Ioi 0) := fun _ hf =>
    (hasDerivAt_efficacy A hU0 hτF hτD hf).continuousAt.continuousWithinAt
  have band (h : τF * (1 - U) > U * τD) := And.intro (hp.mpr h) <|
    strict_peak (hp.mpr h) hc (fun f hf => by
      obtain ⟨k, hk, he⟩ := factor hf.1
      rw [he]
      exact mul_pos hk (sub_pos.mpr hf.2)) (fun _ hf => neg ((hp.mpr h).trans hf) hf)
  have low (h : τF * (1 - U) ≤ U * τD) (f : ℝ) (hf : 0 < f) : deriv E f < 0 :=
    neg hf ((le_of_not_gt (mt hp.mp h.not_gt)).trans_lt hf)
  refine ⟨fun _ hf => efficacy_eq A hU0 hτF hτD hf, band, low, ⟨?_, fun h => ⟨p, band h⟩⟩⟩
  rintro ⟨s, hs, _, _, hmax⟩
  have hm : IsLocalMax E s := by
    filter_upwards [eventually_gt_nhds hs] with f hf
    rcases eq_or_ne f s with rfl | hne
    · exact le_rfl
    · exact (hmax f hf hne).le
  by_contra! hlow
  exact (low hlow s hs).ne hm.deriv_eq_zero

end WantedExt.Biology.TsodyksMarkramBandpassWanted
