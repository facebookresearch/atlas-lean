/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import MathlibExt.GameTheory.MixedPayoffProductMeasure
import MathlibExt.InformationTheory.CapacityKLRadius
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Blahut–Arimoto iteration for a finite input and continuous outputs

The output may have arbitrary normalized component densities on `ℝ^d`. The input update
uses extended log losses, so zero classifier probabilities need not be excluded. All entropy
estimates used for continuity concern the finite input, not the differential entropy of the
output. For a strictly positive current input `p`, let `v` be the next input and `u` any
capacity maximizer. The next gap, capacity minus `estimate f v`, is at most
`inputKL u p - inputKL u v`, even when `u` lies on the boundary of the simplex.

Changing the posterior to another measurable version on a mixture-null set leaves the fixed-prior
objective and all positive-prior row losses unchanged, but can change the loss of a zero-prior row.

## References

* [T. Jetka et al., *Information-theoretic analysis of multivariate single-cell signaling
  responses* (Methods, Eqs. (11)–(26))][jetka2019signaling].
-/

@[expose] public section

namespace WantedExt.Biology.BlahutArimotoContinuousOutputsWanted

open MeasureTheory InformationTheory
open scoped ENNReal NNReal BigOperators Topology

/-- A response vector in `ℝ^d`. -/
abbrev Response (d : ℕ) := Fin d → ℝ

/-- The entire input simplex on `m + 1` doses, including zero weights. -/
abbrev Input (m : ℕ) := Convexity.StdSimplex ℝ (Fin (m + 1))

/-- Normalize nonnegative weights; use the first point mass when every weight is zero. -/
noncomputable def normalize {m : ℕ} (w : Fin (m + 1) → ℝ≥0) : Input m := by
  classical
  let s : ℝ := ∑ i, (w i : ℝ)
  exact if hs : s = 0 then .single 0 else
    { weights := Finsupp.equivFunOnFinite.symm (fun i => (w i : ℝ) / s)
      nonneg := fun i => by
        simpa using div_nonneg (w i).coe_nonneg (Finset.sum_nonneg fun j _ => (w j).coe_nonneg)
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [← Finset.sum_div]
        exact div_self hs }

/-- Conditional response law with the specified nonnegative Lebesgue density. -/
noncomputable def responseLaw {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (i : Fin (m + 1)) : Measure (Response d) :=
  volume.withDensity (fun y => (f i y : ℝ≥0∞))

/-- The output law obtained by mixing conditional response laws using the input weights. -/
noncomputable def mixtureLaw {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (p : Input m) : Measure (Response d) :=
  ∑ i, ENNReal.ofReal (p.weights i) • responseLaw f i

/-- The posterior; on the zero-mixture-density set it is the first point mass. -/
noncomputable def posterior {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (p : Input m) (y : Response d) : Input m :=
  normalize (fun i => Real.toNNReal (p.weights i) * f i y)

/-- Expected negative log classifier probability under dose `i`; it may be infinite. -/
noncomputable def logLoss {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (Q : Response d → Input m) (i : Fin (m + 1)) : ℝ≥0∞ :=
  ∫⁻ y, (-ENNReal.log (ENNReal.ofReal ((Q y).weights i))).toENNReal ∂responseLaw f i

/-- The variational objective in nats, `J(p, Q) = -∑ᵢ pᵢ ln pᵢ - ∑ᵢ pᵢ Lᵢ(Q)`, where
`Lᵢ(Q) ∈ [0, ∞]` is the log loss of `Q` under dose `i` (`logLoss`). The first sum is real and the
second lies in `[0, ∞]` with `0 · ∞ = 0`, so a zero input weight annihilates an infinite loss and
`J` takes values in `[-∞, ∞)`. -/
noncomputable def objective {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (p : Input m) (Q : Response d → Input m) : EReal :=
  ((∑ i, Real.negMulLog (p.weights i)) : ℝ) -
    ((∑ i, ENNReal.ofReal (p.weights i) * logLoss f Q i) : ℝ≥0∞).toEReal

/-- Mutual information in nats, using Mathlib's KL divergence for each conditional law. -/
noncomputable def information {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (p : Input m) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (p.weights i) * klDiv (responseLaw f i) (mixtureLaw f p)

/-- Capacity over the full input simplex; attainment and finiteness are conclusions below. -/
noncomputable def capacity {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0) : ℝ≥0∞ :=
  ⨆ p : Input m, information f p

/-- The log score `Dᵢ(Q) = ∫ fᵢ(y) ln Qᵢ(y) dy` of `Q` under dose `i`, with the natural
logarithm (Eq. (17) of Jetka et al. (2019), in nats rather than bits). The integral is a
Bochner integral, which is `0` when the integrand is not integrable, and `ln 0` is taken as
`0`. -/
noncomputable def logScore {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (Q : Response d → Input m) (i : Fin (m + 1)) : ℝ :=
  ∫ y, (f i y : ℝ) * Real.log ((Q y).weights i)

/-- Exponentiated extended log scores: infinite loss gives zero weight. If all losses are
infinite, `normalize` selects a point mass, which also maximizes the identically `-∞` objective. -/
noncomputable def inputUpdate {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (Q : Response d → Input m) : Input m :=
  normalize (fun i => (EReal.exp (-(logLoss f Q i).toEReal)).toNNReal)

/-- Alternating posterior and input maximization, with exact response-law integrals. -/
noncomputable def inputs {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (p₀ : Input m) : ℕ → Input m
  | 0 => p₀
  | k + 1 => inputUpdate f (posterior f (inputs f p₀ k))

/-- The capacity estimate `∑ᵢ pᵢ (Dᵢ(q) - ln pᵢ)` in nats, where `q` is the posterior at `p`
(`posterior`) and `Dᵢ` the log score (`logScore`), as in Eq. (21) of Jetka et al. (2019);
`ln 0` is taken as `0`. -/
noncomputable def estimate {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (p : Input m) : ℝ :=
  ∑ i, p.weights i * (logScore f (posterior f p) i - Real.log (p.weights i))

/-- Empirical log score from cells measured at one dose; zero classifier probabilities
retain their negative-infinite contribution. Its real sample-average formula requires `n > 0`. -/
noncomputable def empiricalLogScore {m d n : ℕ} (cells : Fin n → Response d)
    (Q : Response d → Input m) (i : Fin (m + 1)) : EReal :=
  -(((∑ t, (-ENNReal.log (ENNReal.ofReal ((Q (cells t)).weights i))).toENNReal) /
    (n : ℝ≥0∞)).toEReal)

/-- Multinomial logistic probabilities with dose-specific intercepts and linear slopes. -/
noncomputable def logistic {m d : ℕ} (α : Fin (m + 1) → ℝ)
    (β : Fin (m + 1) → Fin d → ℝ) (y : Response d) : Input m :=
  normalize (fun i => ⟨Real.exp (α i + ∑ j, β i j * y j), (Real.exp_pos _).le⟩)

/-- The intercept corrected from the old prior `p` to the new prior `q`, relative to the last
dose: `αᵢ + ln(p_last / pᵢ) - ln(q_last / qᵢ)`, as in Eq. (26) of Jetka et al. (2019). Division
by `0` is `0` and `ln 0` is `0`; at the last dose the value is `α_last`. -/
noncomputable def correctedIntercept {m : ℕ} (p q : Input m)
    (α : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  α i + Real.log (p.weights (Fin.last m) / p.weights i) -
    Real.log (q.weights (Fin.last m) / q.weights i)

end WantedExt.Biology.BlahutArimotoContinuousOutputsWanted

end

namespace WantedExt.Biology.BlahutArimotoContinuousOutputsWanted

open MeasureTheory InformationTheory Finset
open scoped ENNReal NNReal BigOperators Topology

variable {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)

private lemma normalize_apply (w : Fin (m + 1) → ℝ≥0) (i : Fin (m + 1)) :
    (normalize w).weights i = if (∑ r, (w r : ℝ)) = 0 then
      (Convexity.StdSimplex.single (R := ℝ) (0 : Fin (m + 1))).weights i
    else (w i : ℝ) / ∑ r, (w r : ℝ) := by
  classical
  by_cases h : (∑ r, (w r : ℝ)) = 0 <;> simp [normalize, h]

private abbrev dens (p : Input m) (y : Response d) : ℝ := ∑ i, p.weights i * (f i y : ℝ)

private lemma dens_nonneg (p : Input m) (y : Response d) : 0 ≤ dens f p y :=
  sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (f i y).coe_nonneg

private lemma measurable_dens (hf : ∀ i, Measurable (f i)) (p : Input m) :
    Measurable (dens f p) := by unfold dens; fun_prop

private lemma posterior_apply (p : Input m) (y : Response d) (i : Fin (m + 1)) :
    (posterior f p y).weights i = if dens f p y = 0 then
      (Convexity.StdSimplex.single (R := ℝ) (0 : Fin (m + 1))).weights i
    else p.weights i * (f i y : ℝ) / dens f p y := by
  simp only [posterior, normalize_apply, NNReal.coe_mul, Real.coe_toNNReal _ (p.nonneg _), dens]

private lemma measurable_posterior (hf : ∀ i, Measurable (f i)) (p : Input m) (i : Fin (m + 1)) :
    Measurable (fun y => (posterior f p y).weights i) := by
  simp only [posterior_apply]
  exact Measurable.ite (measurableSet_eq_fun (measurable_dens f hf p) measurable_const)
    measurable_const ((measurable_const.mul (by fun_prop : Measurable (fun y => (f i y : ℝ)))).div
      (measurable_dens f hf p))

private lemma empirical_eq {n : ℕ} (cells : Fin n → Response d) (Q : Response d → Input m)
    (i : Fin (m + 1)) (hn : 0 < n) (h : ∀ t, 0 < (Q (cells t)).weights i) :
    empiricalLogScore cells Q i = ((∑ t, Real.log ((Q (cells t)).weights i)) / n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl t := Real.log_nonpos (h t).le ((Q (cells t)).weights_apply_le_one i)
  simp only [empiricalLogScore, ENNReal.log_ofReal_of_pos (h _), ← EReal.coe_neg,
    EReal.real_coe_toENNReal]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => neg_nonneg.mpr (hl t)),
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos hn',
    ← EReal.real_coe_toENNReal, EReal.coe_toENNReal (by
      exact_mod_cast div_nonneg (sum_nonneg fun t _ => neg_nonneg.mpr (hl t)) hn'.le)]
  simp [neg_div]

private noncomputable abbrev lossAt (x : ℝ) := (-ENNReal.log (ENNReal.ofReal x)).toENNReal

private lemma lossAt_pos_arg {x : ℝ} (hx : 0 < x) : lossAt x = ENNReal.ofReal (-Real.log x) := by
  simp [lossAt, ENNReal.log_ofReal_of_pos hx, ← EReal.coe_neg]

private lemma score_of_loss_ne_top (hf : ∀ i, Measurable (f i)) (Q : Response d → Input m)
    (hQ : ∀ i, Measurable fun y => (Q y).weights i) (i : Fin (m + 1)) (h : logLoss f Q i ≠ ∞) :
    (∀ᵐ y ∂responseLaw f i, 0 < (Q y).weights i) ∧
    Integrable (fun y => (f i y : ℝ) * Real.log ((Q y).weights i)) ∧
    logScore f Q i = -(logLoss f Q i).toReal := by
  let L := fun y => lossAt ((Q y).weights i)
  have hL : Measurable L := by unfold L lossAt; fun_prop
  have hlt := ae_lt_top hL h
  have hp : ∀ᵐ y ∂responseLaw f i, 0 < (Q y).weights i := by
    filter_upwards [hlt] with y hy
    by_contra! hn
    simp [L, lossAt, hn] at hy
  have he : (fun y => Real.log ((Q y).weights i)) =ᵐ[responseLaw f i] fun y => -(L y).toReal := by
    filter_upwards [hp] with y hy
    simp [L, lossAt_pos_arg hy, ENNReal.toReal_ofReal (neg_nonneg.mpr
      (Real.log_nonpos hy.le ((Q y).weights_apply_le_one i)))]
  have hi := (integrable_toReal_of_lintegral_ne_top hL.aemeasurable h).neg.congr he.symm
  refine ⟨hp, (integrable_withDensity_iff_integrable_coe_smul (hf i)).mp hi, ?_⟩
  change (∫ y, f i y • Real.log ((Q y).weights i)) = _
  rw [← integral_withDensity_eq_integral_smul (hf i)]
  change (∫ y, Real.log ((Q y).weights i) ∂responseLaw f i) = _
  rw [integral_congr_ae he, integral_neg, integral_toReal hL.aemeasurable hlt]
  rfl

private lemma raw_step_finite (Q : Response d → Input m) {i : Fin (m + 1)} (h : logLoss f Q i ≠ ∞) :
    ((EReal.exp (-(logLoss f Q i).toEReal)).toNNReal : ℝ) = Real.exp (-(logLoss f Q i).toReal) := by
  rw [← EReal.coe_ennreal_toReal h, ← EReal.coe_neg, EReal.exp_coe]
  exact Real.coe_toNNReal _ (Real.exp_pos _).le

private lemma update_softmax (hf : ∀ i, Measurable (f i)) (Q : Response d → Input m)
    (hQ : ∀ i, Measurable fun y => (Q y).weights i) (h : ∀ i, logLoss f Q i ≠ ∞) (i : Fin (m + 1)) :
    (inputUpdate f Q).weights i = Real.exp (logScore f Q i) / ∑ r, Real.exp (logScore f Q r) := by
  have e j := (score_of_loss_ne_top f hf Q hQ j (h j)).2.2
  simp only [inputUpdate, normalize_apply, raw_step_finite f Q (h _), ← e]
  rw [ite_eq_right (sum_pos (fun j _ => Real.exp_pos _) univ_nonempty).ne']

private lemma mix_density (hf : ∀ i, Measurable (f i)) (p : Input m) :
    mixtureLaw f p = volume.withDensity (fun y => ENNReal.ofReal (dens f p y)) := by
  ext s hs
  simp only [mixtureLaw, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, responseLaw, withDensity_apply _ hs, dens, ENNReal.ofReal_sum_of_nonneg
      (fun j _ => mul_nonneg (p.nonneg j) (NNReal.coe_nonneg _)),
    ENNReal.ofReal_mul (p.nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
  exact sum_congr rfl fun i _ => (lintegral_const_mul _ (by fun_prop)).symm

private lemma term_le_dens (p : Input m) (y : Response d) (i : Fin (m + 1)) :
    p.weights i * (f i y : ℝ) ≤ dens f p y :=
  single_le_sum (fun j _ => mul_nonneg (p.nonneg j) (f j y).coe_nonneg) (mem_univ i)

private lemma row_pos_ae (hf : ∀ i, Measurable (f i)) (i : Fin (m + 1)) :
    ∀ᵐ y ∂responseLaw f i, 0 < (f i y : ℝ) := by
  apply (ae_withDensity_iff (hf i).coe_nnreal_ennreal).2
  exact .of_forall fun y hy => NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (by simpa using hy))

private lemma prob_row (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1) (i : Fin (m + 1)) :
    IsProbabilityMeasure (responseLaw f i) :=
  ⟨by simp [responseLaw, withDensity_apply, hn]⟩

private lemma prob_mix (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1) (p : Input m) :
    IsProbabilityMeasure (mixtureLaw f p) := by
  have inst (i : Fin (m + 1)) := prob_row f hn i
  constructor
  simp [mixtureLaw, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => p.nonneg j)]

private lemma dens_integrable (hf : ∀ i, Measurable (f i)) (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1)
    (p : Input m) : Integrable (dens f p) := by
  apply integrable_finsetSum
  intro i _
  have hi := integrable_toReal_of_lintegral_ne_top (hf i).coe_nnreal_ennreal.aemeasurable
    (by rw [hn]; exact ENNReal.one_ne_top)
  exact hi.const_mul _

-- For an active input, its density times the posterior log loss is bounded by the
-- mixture density divided by the input weight. No row entropy is needed.
private lemma post_loss_finite (hf : ∀ i, Measurable (f i)) (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1)
    (p : Input m) (i : Fin (m + 1)) (hp : 0 < p.weights i) : logLoss f (posterior f p) i ≠ ∞ := by
  let a := fun y => (posterior f p y).weights i
  have ha := measurable_posterior f hf p i
  have hp' : ∀ᵐ y ∂responseLaw f i, 0 < a y := by
    filter_upwards [row_pos_ae f hf i] with y hy
    have ht := mul_pos hp hy
    have hd := ht.trans_le (term_le_dens f p y i)
    simp only [a, posterior_apply, ite_eq_right hd.ne']
    exact div_pos ht hd
  change (∫⁻ y, lossAt (a y) ∂responseLaw f i) ≠ ∞
  rw [lintegral_congr_ae (hp'.mono fun y hy => lossAt_pos_arg hy)]
  have hal y : 0 ≤ -Real.log (a y) := neg_nonneg.mpr
    (Real.log_nonpos ((posterior f p y).nonneg i) ((posterior f p y).weights_apply_le_one i))
  apply (lintegral_ofReal_ne_top_iff_integrable (ha.log.neg.aestronglyMeasurable)
      (.of_forall hal)).2
  apply (integrable_withDensity_iff_integrable_coe_smul (hf i)).2
  apply ((dens_integrable f hf hn p).div_const (p.weights i)).mono'
    (((hf i).coe_nnreal_real.mul ha.log.neg).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro y
  change ‖(f i y : ℝ) * -Real.log (a y)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f i y).coe_nonneg (hal y))]
  by_cases hy : (f i y : ℝ) = 0
  · simp [hy, div_nonneg (dens_nonneg f p y) hp.le]
  have ht := mul_pos hp (lt_of_le_of_ne (f i y).coe_nonneg (Ne.symm hy))
  have hd := ht.trans_le (term_le_dens f p y i)
  have he : a y = p.weights i * (f i y : ℝ) / dens f p y := by
    simp [a, posterior_apply, hd.ne']
  have hlog := neg_le_neg (Real.neg_inv_le_log ((posterior f p y).nonneg i))
  simp only [neg_neg] at hlog
  calc (f i y : ℝ) * -Real.log (a y) ≤ (f i y : ℝ) * (a y)⁻¹ :=
        mul_le_mul_of_nonneg_left hlog (f i y).coe_nonneg
     _ = dens f p y / p.weights i := by rw [he]; field_simp

private lemma post_density_mul (p : Input m) (i : Fin (m + 1)) (y : Response d) :
    dens f p y * (posterior f p y).weights i = p.weights i * (f i y : ℝ) := by
  by_cases h : dens f p y = 0
  · rw [h, zero_mul]
    exact le_antisymm (mul_nonneg (p.nonneg _) (f i y).coe_nonneg) (h ▸ term_le_dens f p y i)
  rw [posterior_apply, ite_eq_right h]
  field_simp

private lemma row_from_mix (hf : ∀ i, Measurable (f i)) (p : Input m) (i : Fin (m + 1))
    (hp : 0 < p.weights i) : responseLaw f i = (mixtureLaw f p).withDensity
        (fun y => ENNReal.ofReal ((posterior f p y).weights i / p.weights i)) := by
  rw [mix_density f hf, ← withDensity_mul _ (measurable_dens f hf p).ennreal_ofReal
    ((measurable_posterior f hf p i).div_const _).ennreal_ofReal]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (dens_nonneg f p y), mul_div_assoc', post_density_mul,
    mul_div_cancel_left₀ _ hp.ne', ENNReal.ofReal_coe_nnreal]

-- Relative to the mixture, the row has density posterior / prior on its support.
private lemma row_kl (hf : ∀ i, Measurable (f i)) (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1)
    (p : Input m) (i : Fin (m + 1)) (hp : 0 < p.weights i) :
    let r := fun y => Real.log ((posterior f p y).weights i / p.weights i)
    Integrable (fun y => (f i y : ℝ) * r y) ∧ klDiv (responseLaw f i) (mixtureLaw f p) ≠ ∞ ∧
    (klDiv (responseLaw f i) (mixtureLaw f p)).toReal =
      logScore f (posterior f p) i - Real.log (p.weights i) ∧
    (klDiv (responseLaw f i) (mixtureLaw f p)).toReal = ∫ y, (f i y : ℝ) * r y := by
  intro r
  have pr := prob_row f hn i
  have pm := prob_mix f hn p
  let a := fun y => (posterior f p y).weights i
  have m := measurable_posterior f hf p i
  obtain ⟨ha, hi, _⟩ := score_of_loss_ne_top f hf _ (measurable_posterior f hf p) i
    (post_loss_finite f hf hn p i hp)
  have he : r =ᵐ[responseLaw f i] fun y => Real.log (a y) - Real.log (p.weights i) :=
    ha.mono fun y hy => Real.log_div hy.ne' hp.ne'
  have haint : Integrable (fun y => Real.log (a y)) (responseLaw f i) :=
    (integrable_withDensity_iff_integrable_coe_smul (hf i)).2 hi
  have hr := (haint.sub (integrable_const (Real.log (p.weights i)))).congr he.symm
  have hd := row_from_mix f hf p i hp
  have hac : responseLaw f i ≪ mixtureLaw f p := hd ▸ withDensity_absolutelyContinuous _ _
  have hd' := Measure.rnDeriv_withDensity (mixtureLaw f p)
    (m.div_const (p.weights i)).ennreal_ofReal
  rw [← hd] at hd'
  have hl : llr (responseLaw f i) (mixtureLaw f p) =ᵐ[responseLaw f i] r := by
    filter_upwards [hac.ae_eq hd'] with y hy
    have hratio := div_nonneg ((posterior f p y).nonneg i) hp.le
    exact congrArg Real.log (hy ▸ ENNReal.toReal_ofReal hratio)
  refine ⟨(integrable_withDensity_iff_integrable_coe_smul (hf i)).1 hr,
    klDiv_ne_top hac (hr.congr hl.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hl]
  refine ⟨?_, integral_withDensity_eq_integral_smul (hf i) r⟩
  rw [integral_congr_ae he, integral_sub haint (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  congr 1
  exact integral_withDensity_eq_integral_smul (hf i) _

private abbrev FiniteOnSupport (p : Input m) (Q : Response d → Input m) :=
  ∀ i, 0 < p.weights i → logLoss f Q i ≠ ∞

private noncomputable abbrev realObjective (p : Input m) (Q : Response d → Input m) :=
  ∑ i, p.weights i * (logScore f Q i - Real.log (p.weights i))

private lemma obj_good (hf : ∀ i, Measurable (f i)) (p : Input m) (Q : Response d → Input m)
    (hQ : ∀ i, Measurable fun y => (Q y).weights i) (hg : FiniteOnSupport f p Q) :
    objective f p Q = (realObjective f p Q : ℝ) := by
  let b i := ENNReal.ofReal (p.weights i) * logLoss f Q i
  have hb i : b i ≠ ∞ := by
    by_cases hi : p.weights i = 0
    · simp [b, hi]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hg i ((p.nonneg i).lt_of_ne (Ne.symm hi)))
  unfold objective realObjective
  rw [← EReal.coe_ennreal_toReal (ENNReal.sum_ne_top.mpr (fun i _ => hb i)), ← EReal.coe_sub,
    ENNReal.toReal_sum (fun i _ => hb i), ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : p.weights i = 0
  · simp [b, hi]
  have hy := (score_of_loss_ne_top f hf Q hQ i (hg i ((p.nonneg i).lt_of_ne (Ne.symm hi)))).2.2
  rw [hy, Real.negMulLog_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (p.nonneg i)]
  ring

private lemma obj_bad (p : Input m) (Q : Response d → Input m) (hg : ¬ FiniteOnSupport f p Q) :
    objective f p Q = ⊥ := by
  unfold FiniteOnSupport at hg
  push Not at hg
  obtain ⟨i, hi, hL⟩ := hg
  unfold objective
  rw [ENNReal.sum_eq_top.mpr ⟨i, mem_univ _, by simp [hL, (ENNReal.ofReal_pos.mpr hi).ne']⟩]
  exact EReal.sub_top _

private lemma info_formula (hf : ∀ i, Measurable (f i)) (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1)
    (p : Input m) : (information f p).toEReal = (estimate f p : ℝ) ∧
    (information f p).toEReal = ((∑ i, if p.weights i = 0 then 0 else p.weights i *
       ∫ y, (f i y : ℝ) * Real.log ((posterior f p y).weights i / p.weights i)) : ℝ) := by
  let k i := klDiv (responseLaw f i) (mixtureLaw f p)
  have hb i : ENNReal.ofReal (p.weights i) * k i ≠ ∞ := by
    by_cases hi : p.weights i = 0
    · simp [hi]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (row_kl f hf hn p i ((p.nonneg i).lt_of_ne (Ne.symm hi))).2.1
  have hfin : information f p ≠ ∞ := ENNReal.sum_ne_top.mpr (fun i _ => hb i)
  rw [← EReal.coe_ennreal_toReal hfin, information, ENNReal.toReal_sum (fun i _ => hb i)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (p.nonneg _), EReal.coe_eq_coe_iff, estimate]
  constructor <;> apply sum_congr rfl <;> intro i _ <;> by_cases hi : p.weights i = 0
  · simp [hi]
  · exact congrArg (p.weights i * ·) (row_kl f hf hn p i ((p.nonneg i).lt_of_ne (Ne.symm hi))).2.2.1
  · simp [hi]
  · rw [ite_eq_right hi]
    exact congrArg (p.weights i * ·) (row_kl f hf hn p i ((p.nonneg i).lt_of_ne (Ne.symm hi))).2.2.2

private noncomputable abbrev inputKL (u v : Input m) :=
  ∑ i, u.weights i * Real.log (u.weights i / v.weights i)

private lemma inputKL_nonneg (u v : Input m) (hs : ∀ i, v.weights i = 0 → u.weights i = 0) :
    0 ≤ inputKL u v :=
  (Real.sum_mul_log_div_nonneg_eq_zero_iff _ _ u.nonneg v.nonneg hs (by simp)).1

private lemma inputKL_split (u v : Input m) (hs : ∀ i, v.weights i = 0 → u.weights i = 0) :
    inputKL u v = ∑ i, u.weights i * (Real.log (u.weights i) - Real.log (v.weights i)) := by
  apply sum_congr rfl
  intro i _
  by_cases h : u.weights i = 0
  · simp [h]
  rw [Real.log_div h (mt (hs i) h)]

private lemma weighted_score_integrable (hf : ∀ i, Measurable (f i)) (p : Input m)
    (Q : Response d → Input m) (hQ : ∀ i, Measurable fun y => (Q y).weights i)
    (hg : FiniteOnSupport f p Q) (i : Fin (m + 1)) :
    Integrable (fun y => p.weights i * ((f i y : ℝ) * Real.log ((Q y).weights i))) := by
  by_cases h : p.weights i = 0
  · simp [h]
  have hL := hg i ((p.nonneg _).lt_of_ne (Ne.symm h))
  exact (score_of_loss_ne_top f hf Q hQ i hL).2.1.const_mul _

private lemma val_integral (hf : ∀ i, Measurable (f i)) (p : Input m) (Q : Response d → Input m)
    (hQ : ∀ i, Measurable fun y => (Q y).weights i) (hg : FiniteOnSupport f p Q) :
    realObjective f p Q = (∫ y, ∑ i, (p.weights i * (f i y : ℝ)) * Real.log ((Q y).weights i)) -
      ∑ i, p.weights i * Real.log (p.weights i) := by
  have hi := weighted_score_integrable f hf p Q hQ hg
  simp only [realObjective, mul_sub, sum_sub_distrib, mul_assoc,
    integral_finsetSum _ (fun i _ => hi i), integral_const_mul, logScore]

-- Multiply pointwise Gibbs inequality by the mixture density and integrate.
private lemma posterior_max (hf : ∀ i, Measurable (f i)) (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1)
    (p : Input m) (Q : Response d → Input m) (hQ : ∀ i, Measurable fun y => (Q y).weights i) :
    objective f p Q ≤ objective f p (posterior f p) := by
  by_cases hg : FiniteOnSupport f p Q
  swap
  · rw [obj_bad f p Q hg]; exact bot_le
  have hm := measurable_posterior f hf p
  have hg' := post_loss_finite f hf hn p
  rw [obj_good f hf p Q hQ hg, obj_good f hf p _ hm hg', EReal.coe_le_coe_iff,
    val_integral f hf p Q hQ hg, val_integral f hf p _ hm hg', sub_le_sub_iff_right]
  have intg (R : Response d → Input m) (hR : ∀ i, Measurable fun y => (R y).weights i)
      (hG : FiniteOnSupport f p R) : Integrable (fun y => ∑ i, (p.weights i * (f i y : ℝ)) *
          Real.log ((R y).weights i)) := by
    apply integrable_finsetSum
    intro i _
    simpa only [mul_assoc] using weighted_score_integrable f hf p R hR hG i
  apply integral_mono_ae (intg Q hQ hg) (intg _ hm hg')
  have hsup i : ∀ᵐ y, (Q y).weights i = 0 → p.weights i * (f i y : ℝ) = 0 := by
    by_cases h : p.weights i = 0
    · simp [h]
    have hy := (score_of_loss_ne_top f hf Q hQ i (hg i ((p.nonneg i).lt_of_ne (Ne.symm h)))).1
    rw [responseLaw, ae_withDensity_iff (hf i).coe_nnreal_ennreal] at hy
    filter_upwards [hy] with y hy hQy
    have hfy : (f i y : ℝ≥0∞) = 0 := by_contra fun H => (hy H).ne' hQy
    simp_all
  filter_upwards [ae_all_iff.mpr hsup] with y hy
  by_cases hd : dens f p y = 0
  · simp only [← post_density_mul f p _ y, hd, zero_mul, sum_const_zero, le_refl]
  let a := posterior f p y
  have hs i (h : (Q y).weights i = 0) : a.weights i = 0 := by
    simp [a, posterior_apply, hd, hy i h]
  have hk := inputKL_nonneg a (Q y) hs
  rw [inputKL_split a (Q y) hs] at hk
  simp only [mul_sub, sum_sub_distrib, sub_nonneg] at hk
  simp only [← post_density_mul f p _ y, mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left hk (dens_nonneg f p y)

private noncomputable abbrev updateMass (Q : Response d → Input m) (i : Fin (m + 1)) : ℝ :=
  ((EReal.exp (-(logLoss f Q i).toEReal)).toNNReal : ℝ)

private noncomputable abbrev partition (Q : Response d → Input m) : ℝ := ∑ i, updateMass f Q i

private lemma raw_eq_zero (Q : Response d → Input m) {i : Fin (m + 1)} (h : logLoss f Q i = ∞) :
    updateMass f Q i = 0 := by simp [updateMass, h]

private lemma partition_pos (Q : Response d → Input m) {u : Input m}
    (hu : FiniteOnSupport f u Q) : 0 < partition f Q := by
  obtain ⟨i, hi⟩ := u.support_weights_nonempty
  have hp := (u.nonneg i).lt_of_ne (Ne.symm (Finsupp.mem_support_iff.mp hi))
  exact sum_pos' (fun j _ => NNReal.coe_nonneg _) ⟨i, mem_univ _, by
    rw [updateMass, raw_step_finite f Q (hu i hp)]; exact Real.exp_pos _⟩

private lemma step_eq (Q : Response d → Input m) (hz : 0 < partition f Q) (i : Fin (m + 1)) :
    (inputUpdate f Q).weights i = updateMass f Q i / partition f Q := by
  rw [inputUpdate, normalize_apply, ite_eq_right hz.ne']

private lemma step_good (Q : Response d → Input m) (hz : 0 < partition f Q) :
    FiniteOnSupport f (inputUpdate f Q) Q := by
  intro i hi ht
  rw [step_eq f Q hz, raw_eq_zero f Q ht, zero_div] at hi
  exact hi.false

private lemma tilt_value (hf : ∀ i, Measurable (f i)) (u : Input m) (Q : Response d → Input m)
    (hQ : ∀ i, Measurable fun y => (Q y).weights i) (hu : FiniteOnSupport f u Q) :
    realObjective f u Q = Real.log (partition f Q) - inputKL u (inputUpdate f Q) := by
  have hz := partition_pos f Q hu
  have h i : u.weights i * (logScore f Q i - Real.log (u.weights i)) =
      u.weights i * Real.log (partition f Q) -
        u.weights i * Real.log (u.weights i / (inputUpdate f Q).weights i) := by
    by_cases hi : u.weights i = 0
    · simp [hi]
    have hL := hu i ((u.nonneg i).lt_of_ne (Ne.symm hi))
    have he := (score_of_loss_ne_top f hf Q hQ i hL).2.2
    rw [step_eq f Q hz, updateMass, raw_step_finite f Q hL, ← he,
      Real.log_div hi (div_pos (Real.exp_pos _) hz).ne', Real.log_div (Real.exp_pos _).ne' hz.ne',
      Real.log_exp]; ring
  simp only [realObjective, h, sum_sub_distrib, ← sum_mul, Convexity.StdSimplex.total_of_fintype,
    one_mul, inputKL]

private lemma tilt_max (hf : ∀ i, Measurable (f i)) (Q : Response d → Input m)
    (hQ : ∀ i, Measurable fun y => (Q y).weights i) (u : Input m) :
    objective f u Q ≤ objective f (inputUpdate f Q) Q := by
  by_cases hu : FiniteOnSupport f u Q
  swap
  · rw [obj_bad f u Q hu]; exact bot_le
  have hz := partition_pos f Q hu
  have hv := step_good f Q hz
  rw [obj_good f hf _ Q hQ hu, obj_good f hf _ Q hQ hv, tilt_value f hf u Q hQ hu,
    tilt_value f hf _ Q hQ hv, EReal.coe_le_coe_iff]
  have hs i (h : (inputUpdate f Q).weights i = 0) : u.weights i = 0 := by
    by_contra hi
    have hL := hu i ((u.nonneg i).lt_of_ne (Ne.symm hi))
    rw [step_eq f Q hz, updateMass, raw_step_finite f Q hL] at h
    exact (div_pos (Real.exp_pos _) hz).ne' h
  simpa [inputKL] using (inputKL_nonneg u (inputUpdate f Q) hs)

private lemma dens_pos_of_nonzero (p q : Input m) (hp : ∀ i, 0 < p.weights i) (y : Response d)
    (hq : dens f q y ≠ 0) : 0 < dens f p y := by
  by_contra! hn
  apply hq
  apply sum_eq_zero
  intro i _
  have ht := (term_le_dens f p y i).trans hn
  have hi := nonpos_of_mul_nonpos_right ht (hp i)
  rw [le_antisymm hi (f i y).coe_nonneg, mul_zero]

private noncomputable abbrev expLogit (α : Fin (m + 1) → ℝ) (β : Fin (m + 1) → Fin d → ℝ)
    (y : Response d) (i : Fin (m + 1)) := Real.exp (α i + ∑ j, β i j * y j)

private lemma logit_apply (α : Fin (m + 1) → ℝ) (β : Fin (m + 1) → Fin d → ℝ)
    (y : Response d) (i : Fin (m + 1)) : (logistic α β y).weights i =
      expLogit α β y i / (∑ r, expLogit α β y r) := by
  let w (j : Fin (m + 1)) : ℝ≥0 := ⟨expLogit α β y j, (Real.exp_pos _).le⟩
  change (normalize w).weights i = _
  have hw : 0 < ∑ r, (w r : ℝ) := sum_pos (fun r _ => Real.exp_pos _) univ_nonempty
  rw [normalize_apply, ite_eq_right hw.ne']
  rfl

private lemma correct_logit (hf : ∀ i, Measurable (f i)) (p q : Input m) (α : Fin (m + 1) → ℝ)
    (β : Fin (m + 1) → Fin d → ℝ) (hp : ∀ i, 0 < p.weights i) (hq : ∀ i, 0 < q.weights i)
    (he : ∀ᵐ y ∂mixtureLaw f p, posterior f p y = logistic α β y) :
    ∀ᵐ y ∂mixtureLaw f q, posterior f q y = logistic (correctedIntercept p q α) β y := by
  rw [mix_density f hf, ae_withDensity_iff (measurable_dens f hf p).ennreal_ofReal] at he
  rw [mix_density f hf, ae_withDensity_iff (measurable_dens f hf q).ennreal_ofReal]
  filter_upwards [he] with y hy hden
  have hqd := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hden)
  have hpd := dens_pos_of_nonzero f p q hp y hqd.ne'
  have hy' := hy (ENNReal.ofReal_pos.mpr hpd).ne'
  let S := ∑ i, expLogit α β y i
  have hS : 0 < S := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  let c := S / dens f p y * (p.weights (Fin.last m) / q.weights (Fin.last m))
  have hc : 0 < c := mul_pos (div_pos hS hpd) (div_pos (hp _) (hq _))
  have hraw i : expLogit (correctedIntercept p q α) β y i = c * (q.weights i * (f i y : ℝ)) := by
    have heq := congrArg (fun a : Input m => a.weights i) hy'
    change (posterior f p y).weights i = (logistic α β y).weights i at heq
    rw [posterior_apply, ite_eq_right hpd.ne', logit_apply] at heq
    have ho : expLogit α β y i = (p.weights i * (f i y : ℝ) / dens f p y) * S :=
      (div_eq_iff hS.ne').mp heq.symm
    unfold expLogit correctedIntercept
    rw [show α i + Real.log (p.weights (Fin.last m) / p.weights i) -
      Real.log (q.weights (Fin.last m) / q.weights i) + (∑ j, β i j * y j) =
      (α i + ∑ j, β i j * y j) + Real.log (p.weights (Fin.last m) / p.weights i) -
      Real.log (q.weights (Fin.last m) / q.weights i) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log (div_pos (hp _) (hp _)),
      Real.exp_log (div_pos (hq _) (hq _))]
    dsimp only [expLogit] at ho
    rw [ho]
    dsimp only [c]; field_simp [(hp i).ne', (hq i).ne', (hq (Fin.last m)).ne']
  apply Convexity.StdSimplex.ext
  ext i
  rw [posterior_apply, ite_eq_right hqd.ne', logit_apply]
  simp only [hraw, ← mul_sum]
  exact (mul_div_mul_left _ _ hc.ne').symm

open ProbabilityTheory Filter

-- The actual output law minimizes expected row KL among output references.
private lemma expected_score (hf : ∀ i, Measurable (f i)) (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1)
    (p u : Input m) (hp : ∀ i, 0 < p.weights i) :
    estimate f u ≤ ∑ i, u.weights i * (logScore f (posterior f p) i - Real.log (p.weights i)) := by
  let W : Kernel (Fin (m + 1)) (Response d) := ⟨responseLaw f, .of_discrete⟩
  let P : ProbabilityMeasure (Fin (m + 1)) := ⟨u.toPMF.toMeasure, inferInstance⟩
  have : IsMarkovKernel W := ⟨prob_row f hn⟩
  have he : W ∘ₘ (P : Measure _) = mixtureLaw f u := by
    ext s hs
    rw [Measure.bind_apply hs W.measurable.aemeasurable, lintegral_fintype]
    change (∑ i, (responseLaw f i) s * u.toPMF.toMeasure {i}) =
      (∑ i, ENNReal.ofReal (u.weights i) • responseLaw f i) s
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Convexity.StdSimplex.toPMF_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have ep := (KernelChannel.expectedRowKL_min_at_output W P).2
    (⟨mixtureLaw f p, prob_mix f hn p⟩ : ProbabilityMeasure _)
  change (∫⁻ i, klDiv (responseLaw f i) (W ∘ₘ (P : Measure _)) ∂u.toPMF.toMeasure) ≤
    ∫⁻ i, klDiv (responseLaw f i) (mixtureLaw f p) ∂u.toPMF.toMeasure at ep
  simp only [he, lintegral_fintype, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Convexity.StdSimplex.toPMF_apply, mul_comm (klDiv _ _)] at ep
  have hfin i := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := u.weights i))
    (row_kl f hf hn p i (hp i)).2.1
  have er := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => hfin i) ep
  change (information f u).toReal ≤ _ at er
  have eu := congrArg EReal.toReal (info_formula f hf hn u).1
  simp only [EReal.toReal_coe_ennreal, EReal.toReal_coe] at eu
  simpa only [eu, ENNReal.toReal_sum (fun i _ => hfin i), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (u.nonneg _), (row_kl f hf hn p _ (hp _)).2.2.1] using er

private lemma step_pos (hf : ∀ i, Measurable (f i)) (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1)
    (p : Input m) (hp : ∀ i, 0 < p.weights i) (i : Fin (m + 1)) :
    0 < (inputUpdate f (posterior f p)).weights i := by
  have hL j := post_loss_finite f hf hn p j (hp j)
  rw [update_softmax f hf _ (measurable_posterior f hf p) hL]
  exact div_pos (Real.exp_pos _) (sum_pos (fun j _ => Real.exp_pos _) univ_nonempty)

private lemma telescope (hf : ∀ i, Measurable (f i)) (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1)
    (p u : Input m) (hp : ∀ i, 0 < p.weights i) :
    let v := inputUpdate f (posterior f p)
    estimate f u - estimate f v ≤ inputKL u p - inputKL u v := by
  intro v
  let Q := posterior f p
  have hQ := measurable_posterior f hf p
  have hg (w : Input m) : FiniteOnSupport f w Q := fun i _ => post_loss_finite f hf hn p i (hp i)
  have ht := tilt_value f hf u Q hQ (hg u)
  have hm := posterior_max f hf hn v Q hQ
  rw [obj_good f hf v Q hQ (hg v), obj_good f hf v _ (measurable_posterior f hf v)
      (post_loss_finite f hf hn v), EReal.coe_le_coe_iff, tilt_value f hf v Q hQ (hg v)] at hm
  have hd : inputKL v v = 0 := by simp [inputKL]
  change Real.log (partition f Q) - inputKL v v ≤ estimate f v at hm
  have eu := expected_score f hf hn p u hp
  have e : (∑ i, u.weights i * (logScore f Q i - Real.log (p.weights i))) =
      realObjective f u Q + inputKL u p := by
    rw [inputKL_split u p (fun i h => ((hp i).ne' h).elim), realObjective, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e] at eu
  change realObjective f u Q = Real.log (partition f Q) - inputKL u v at ht
  linarith

private noncomputable abbrev condEnt (p : Input m) (y : Response d) :=
  dens f p y * ∑ i, Real.negMulLog ((posterior f p y).weights i)

-- This pointwise identity, not a difference of differential entropies, extends to zero density.
private lemma condEnt_eq (p : Input m) (y : Response d) :
    condEnt f p y = (∑ i, Real.negMulLog (p.weights i * (f i y : ℝ))) -
      Real.negMulLog (dens f p y) := by
  simp only [← post_density_mul f p _ y, Real.negMulLog_mul, sum_add_distrib, ← sum_mul,
    ← mul_sum, Convexity.StdSimplex.total_of_fintype, one_mul, add_sub_cancel_left, condEnt]

private lemma estimate_ent (hf : ∀ i, Measurable (f i)) (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1)
    (p : Input m) : estimate f p = (∑ i, Real.negMulLog (p.weights i)) - ∫ y, condEnt f p y := by
  change realObjective f p (posterior f p) = _
  rw [val_integral f hf p _ (measurable_posterior f hf p) (post_loss_finite f hf hn p)]
  have e y : (∑ i, p.weights i * (f i y : ℝ) * Real.log ((posterior f p y).weights i)) =
      -condEnt f p y := by
    simp only [← post_density_mul f p _ y, condEnt, Real.negMulLog_eq_neg, mul_assoc,
      sum_neg_distrib, mul_neg, neg_neg, ← mul_sum]
  simp only [e, integral_neg, Real.negMulLog_eq_neg, sum_neg_distrib]; ring

private lemma continuous_estimate (hf : ∀ i, Measurable (f i))
    (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1) :
    Continuous (estimate f) := by
  have :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).firstCountableTopology
  rw [continuous_iff_seqContinuous]
  intro seq p hs
  have hw i := ((Convexity.StdSimplex.continuous_weights_apply ℝ i).tendsto p).comp hs
  have hi : Tendsto (fun n => ∫ y, condEnt f (seq n) y) atTop (𝓝 (∫ y, condEnt f p y)) := by
    let B (y : Response d) := ∑ i, (f i y : ℝ)
    have hB : Integrable B := integrable_finsetSum _ fun i _ =>
      integrable_toReal_of_lintegral_ne_top (hf i).coe_nnreal_ennreal.aemeasurable (by simp [hn])
    apply tendsto_integral_of_dominated_convergence
      (fun y => B y * (Fintype.card (Fin (m + 1)) : ℝ))
    · intro n
      change AEStronglyMeasurable (fun y => condEnt f (seq n) y) volume
      simp only [condEnt_eq]
      apply Measurable.aestronglyMeasurable
      unfold dens
      fun_prop
    · exact hB.mul_const _
    · intro n
      apply Filter.Eventually.of_forall; intro y
      let a := posterior f (seq n) y
      have hnml i := Real.negMulLog_nonneg (a.nonneg i) (a.weights_apply_le_one i)
      have h1 i : Real.negMulLog (a.weights i) ≤ 1 :=
        (Real.negMulLog_le_one_sub_self (a.nonneg i)).trans (sub_le_self _ (a.nonneg i))
      change ‖dens f (seq n) y * ∑ i, Real.negMulLog (a.weights i)‖ ≤ _
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (dens_nonneg f _ _) (sum_nonneg fun i _ => hnml i))]
      apply mul_le_mul _ _ (sum_nonneg fun i _ => hnml i) (sum_nonneg fun i _ => (f i y).coe_nonneg)
      · exact sum_le_sum fun i _ => mul_le_of_le_one_left (f i y).coe_nonneg
          ((seq n).weights_apply_le_one i)
      · simpa using sum_le_sum (s := univ) (fun i _ => h1 i)
    · apply Filter.Eventually.of_forall; intro y
      simp only [condEnt_eq]
      have ht i := (hw i).mul_const (f i y : ℝ)
      have hterm i := Real.continuous_negMulLog.continuousAt.tendsto.comp (ht i)
      exact (tendsto_finsetSum _ fun i _ => hterm i).sub
        (Real.continuous_negMulLog.continuousAt.tendsto.comp (tendsto_finsetSum _ fun i _ => ht i))
  simp only [Function.comp_def, estimate_ent f hf hn]
  have hterm i := Real.continuous_negMulLog.continuousAt.tendsto.comp (hw i)
  exact (tendsto_finsetSum _ fun i _ => hterm i).sub hi

open MathlibExt.InformationTheory.MeasurePinsker

private lemma coord_le_sqrt (u p : Input m) (hp : ∀ i, 0 < p.weights i) (i : Fin (m + 1)) :
    dist (p.weights i) (u.weights i) ≤ Real.sqrt (inputKL u p / 2) := by
  have hs j (h : p.toPMF j = 0) : u.toPMF j = 0 := ((ENNReal.ofReal_pos.mpr (hp j)).ne' h).elim
  have hfin : klDiv u.toMeasure p.toMeasure ≠ ∞ :=
    klDiv_ne_top (toMeasure_absolutelyContinuous hs) Integrable.of_finite
  have hk : (klDiv u.toMeasure p.toMeasure).toReal = inputKL u p := by
    simpa only [Convexity.StdSimplex.toMeasure, Convexity.StdSimplex.toReal_toPMF_apply,
      inputKL] using toReal_klDiv_toMeasure hs
  have hb := (abs_sub_le_totalVariationDist (μ := u.toMeasure) (ν := p.toMeasure)
    (measurableSet_singleton i)).trans (totalVariationDist_le_sqrt_klDiv hfin)
  simpa only [dist_comm (p.weights i), Real.dist_eq, Convexity.StdSimplex.toMeasure_real_singleton,
    hk] using hb

private lemma inputs_pos (hf : ∀ i, Measurable (f i)) (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1)
    (p₀ : Input m) (h₀ : ∀ i, 0 < p₀.weights i) (n : ℕ) : ∀ i, 0 < (inputs f p₀ n).weights i := by
  induction n with
  | zero => exact h₀
  | succ n ih => exact step_pos f hf hn _ ih

-- Summing the one-step inequality bounds n times the value gap by the initial input KL.
private lemma limit_estimate (hf : ∀ i, Measurable (f i)) (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1)
    (u p₀ : Input m) (hu : ∀ p, estimate f p ≤ estimate f u) (h₀ : ∀ i, 0 < p₀.weights i) :
    Tendsto (fun n => estimate f (inputs f p₀ n)) atTop (𝓝 (estimate f u)) := by
  let P := inputs f p₀
  let I n := estimate f (P n)
  let C := estimate f u
  have hd v n : 0 ≤ inputKL v (P n) :=
    inputKL_nonneg v _ (fun i h => ((inputs_pos f hf hn p₀ h₀ n i).ne' h).elim)
  have hs v n : estimate f v - I (n + 1) ≤ inputKL v (P n) - inputKL v (P (n + 1)) :=
    telescope f hf hn _ v (inputs_pos f hf hn p₀ h₀ n)
  have hmono : Monotone I := by
    apply monotone_nat_of_le_succ; intro n
    have e := hs (P n) n
    have h : inputKL (P n) (P n) = 0 := by simp [inputKL]
    change I n - I (n + 1) ≤ _ at e
    linarith [hd (P n) (n + 1)]
  have bound n : n * (C - I n) ≤ inputKL u p₀ - inputKL u (P n) := by
    induction n with
    | zero => simp [P, inputs]
    | succ n ih =>
      have h := hs u n
      change C - I (n + 1) ≤ _ at h
      rw [Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_left (hmono (Nat.le_succ n)) (Nat.cast_nonneg (α := ℝ) n)]
  have hgap : Tendsto (fun n => C - I n) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun n => sub_nonneg.mpr (hu _)) _
      (tendsto_const_div_atTop_nhds_zero_nat (inputKL u p₀))
    filter_upwards [eventually_gt_atTop 0] with n hn'
    exact (le_div_iff₀ (by exact_mod_cast hn' : 0 < (n : ℝ))).mpr (by
      rw [mul_comm]; exact (bound n).trans (sub_le_self _ (hd u n)))
  simpa [C, I, P] using (tendsto_const_nhds (x := C)).sub hgap

-- A cluster point attains capacity. Its KL to the iterates decreases, and vanishes
-- along the convergent subsequence. Pinsker then controls every coordinate.
private lemma limit_input (hf : ∀ i, Measurable (f i)) (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1)
    (u p₀ : Input m) (hu : ∀ p, estimate f p ≤ estimate f u) (h₀ : ∀ i, 0 < p₀.weights i) :
    ∃ v : Input m, estimate f v = estimate f u ∧
      Tendsto (fun k i => (inputs f p₀ k).weights i) atTop (𝓝 (fun i => v.weights i)) := by
  have :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).firstCountableTopology
  let P := inputs f p₀
  obtain ⟨v, k, hk, hsub⟩ := CompactSpace.tendsto_subseq P
  have he := tendsto_nhds_unique ((continuous_estimate f hf hn).continuousAt.tendsto.comp hsub)
    ((limit_estimate f hf hn u p₀ hu h₀).comp hk.tendsto_atTop)
  have hcoord i := ((Convexity.StdSimplex.continuous_weights_apply ℝ i).tendsto v).comp hsub
  have ha : Antitone (fun n => inputKL v (P n)) := by
    apply antitone_nat_of_succ_le; intro n
    have ht := telescope f hf hn (P n) v (inputs_pos f hf hn p₀ h₀ n)
    change estimate f v - estimate f (P (n + 1)) ≤ inputKL v (P n) - inputKL v (P (n + 1)) at ht
    linarith [hu (P (n + 1))]
  have hlim : Tendsto (fun n => inputKL v (P n)) atTop (𝓝 0) := by
    apply (tendsto_iff_tendsto_subseq_of_antitone ha hk.tendsto_atTop).mpr
    have self : inputKL v v = 0 := by simp [inputKL]
    rw [← self]
    apply tendsto_finsetSum
    intro i _
    by_cases h : v.weights i = 0
    · simp [h]
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.div (hcoord i) h).log (div_ne_zero h h))
  refine ⟨v, he, tendsto_pi_nhds.mpr fun i => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun n => coord_le_sqrt v (P n) (inputs_pos f hf hn p₀ h₀ n) i)
  simpa using (hlim.div_const 2).sqrt

/-- **Blahut–Arimoto capacity for continuous multivariate signaling responses.**
For a nonempty finite dose alphabet and measurable normalized nonnegative densities on `ℝ^d`,
capacity in nats is attained on the full simplex and is the double maximum of `objective`. Its
exponential is interpreted as the number of distinguishable input levels. Throughout, optimize
over classifiers `Q` with measurable coordinates, and take only measurable posterior versions. The
posterior and exponentiated expected log scores give the partial maximizers. From every strictly
positive input, the exact estimates converge to capacity and the inputs converge to an attaining
distribution. No finiteness of differential entropy is assumed.

`objective` uses extended losses rather than the totalized value `Real.log 0`. The softmax formula
with real `D_i` applies when all log losses are finite; infinite losses instead give zero weights,
with an arbitrary maximizer if every loss is infinite. Posterior values can be chosen measurably
in any way on the zero-mixture set: changes there preserve the fixed-prior objective and the
losses of the rows with positive prior, but not necessarily the losses of rows with zero prior.
Measurability and density normalization make the response laws probability measures; integrability
needed for real formulas is a conclusion.

Empirical cell averages describe estimation, without replacing exact integrals in convergence.
Under an exact multinomial-logistic posterior at a positive prior, changing to any other positive
prior needs only the stated baseline-dose intercept correction, retaining the fitted slopes.

Source: T. Jetka, K. Nienałtowski, T. Winarski, S. Błoński and M. Komorowski,
"Information-theoretic analysis of multivariate single-cell signaling responses",
PLoS Computational Biology (2019), Methods Eqs. 3–4, 11–21, 10 and 26;
S1 Text Lemmas 1, 2, 4 and 6; Box 1. https://doi.org/10.1371/journal.pcbi.1007132. -/
public theorem capacity_alternating_maximization {m d : ℕ}
    (f : Fin (m + 1) → Response d → ℝ≥0)
    (hf : ∀ i, Measurable (f i))
    (hnormalized : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1) :
    (∀ p : Input m,
      (∀ i, Measurable (fun y => (posterior f p y).weights i)) ∧
      objective f p (posterior f p) = (information f p).toEReal ∧
      (∀ Q : Response d → Input m,
        (∀ i, Measurable (fun y => (Q y).weights i)) →
        objective f p Q ≤ objective f p (posterior f p)) ∧
      (∀ y : Response d, 0 < ∑ r, p.weights r * (f r y : ℝ) →
        ∀ i, (posterior f p y).weights i =
          p.weights i * (f i y : ℝ) / (∑ r, p.weights r * (f r y : ℝ))) ∧
      (∀ i, 0 < p.weights i →
        logLoss f (posterior f p) i ≠ ∞ ∧
        (∀ᵐ y ∂responseLaw f i, 0 < (posterior f p y).weights i) ∧
        Integrable (fun y => (f i y : ℝ) * Real.log ((posterior f p y).weights i)) ∧
        Integrable (fun y => (f i y : ℝ) *
          Real.log ((posterior f p y).weights i / p.weights i))) ∧
      (information f p).toEReal =
        ((∑ i, if p.weights i = 0 then 0 else
          p.weights i * ∫ y, (f i y : ℝ) *
            Real.log ((posterior f p y).weights i / p.weights i)) : ℝ)) ∧
    (∀ Q : Response d → Input m,
      (∀ i, Measurable (fun y => (Q y).weights i)) →
      (∀ p : Input m, objective f p Q ≤ objective f (inputUpdate f Q) Q) ∧
      (∀ i, logLoss f Q i ≠ ∞ →
        (∀ᵐ y ∂responseLaw f i, 0 < (Q y).weights i) ∧
        Integrable (fun y => (f i y : ℝ) * Real.log ((Q y).weights i)) ∧
        logScore f Q i = -(logLoss f Q i).toReal) ∧
      ((∀ i, logLoss f Q i ≠ ∞) → ∀ i,
        (inputUpdate f Q).weights i =
          Real.exp (logScore f Q i) / (∑ r, Real.exp (logScore f Q r)))) ∧
    (∃ c : ℝ,
      (capacity f).toEReal = c ∧
      (∃ p : Input m, (information f p).toEReal = c) ∧
      (∀ p : Input m, ∀ Q : Response d → Input m,
        (∀ i, Measurable (fun y => (Q y).weights i)) → objective f p Q ≤ c) ∧
      (∀ p₀ : Input m, (∀ i, 0 < p₀.weights i) →
        (∀ k i, 0 < (inputs f p₀ k).weights i) ∧
        (∀ k, (estimate f (inputs f p₀ k) : EReal) =
          objective f (inputs f p₀ k) (posterior f (inputs f p₀ k))) ∧
        Filter.Tendsto (fun k => estimate f (inputs f p₀ k)) Filter.atTop (𝓝 c) ∧
        ∃ pLimit : Input m, (information f pLimit).toEReal = c ∧
          Filter.Tendsto (fun k i => (inputs f p₀ k).weights i) Filter.atTop
            (𝓝 (fun i => pLimit.weights i)))) ∧
    (∀ (n : ℕ) (cells : Fin n → Response d) (Q : Response d → Input m)
        (i : Fin (m + 1)), 0 < n → (∀ t, 0 < (Q (cells t)).weights i) →
      empiricalLogScore cells Q i = ((∑ t, Real.log ((Q (cells t)).weights i)) / n : ℝ)) ∧
    (∀ (p q : Input m) (α : Fin (m + 1) → ℝ) (β : Fin (m + 1) → Fin d → ℝ),
      (∀ i, 0 < p.weights i) → (∀ i, 0 < q.weights i) →
      (∀ᵐ y ∂mixtureLaw f p, posterior f p y = logistic α β y) →
      (∀ᵐ y ∂mixtureLaw f q,
        posterior f q y = logistic (correctedIntercept p q α) β y)) := by
  have hpost (p : Input m) : objective f p (posterior f p) = (estimate f p : ℝ) :=
    obj_good f hf p _ (measurable_posterior f hf p) (post_loss_finite f hf hnormalized p)
  refine ⟨fun p => ?_, fun Q hQ => ?_, ?_, fun n cells Q i => empirical_eq cells Q i,
    correct_logit f hf⟩
  · refine ⟨measurable_posterior f hf p, (hpost p).trans (info_formula f hf hnormalized p).1.symm,
      posterior_max f hf hnormalized p, fun y hy i => ?_, fun i hi => ?_,
      (info_formula f hf hnormalized p).2⟩
    · exact (posterior_apply f p y i).trans (ite_eq_right hy.ne')
    · have hL := post_loss_finite f hf hnormalized p i hi
      obtain ⟨hpos, hint, _⟩ :=
        score_of_loss_ne_top f hf _ (measurable_posterior f hf p) i hL
      exact ⟨hL, hpos, hint, (row_kl f hf hnormalized p i hi).1⟩
  · exact ⟨tilt_max f hf Q hQ, score_of_loss_ne_top f hf Q hQ, update_softmax f hf Q hQ⟩
  · obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMaxOn
      (Set.univ_nonempty (α := Input m)) (continuous_estimate f hf hnormalized).continuousOn
    have hmax := isMaxOn_univ_iff.mp hu
    have hI := fun p => (info_formula f hf hnormalized p).1
    have hc : capacity f = information f u := by
      refine le_antisymm (iSup_le fun p => ?_) (le_iSup (information f) u)
      apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
      rw [hI, hI, EReal.coe_le_coe_iff]
      exact hmax p
    refine ⟨estimate f u, hc ▸ hI u, ⟨u, hI u⟩, fun p Q hQ => ?_, fun p₀ h₀ => ?_⟩
    · exact (posterior_max f hf hnormalized p Q hQ).trans
        ((hpost p).le.trans (EReal.coe_le_coe_iff.mpr (hmax p)))
    · obtain ⟨v, he, hv⟩ := limit_input f hf hnormalized u p₀ hmax h₀
      exact ⟨inputs_pos f hf hnormalized p₀ h₀, fun k => (hpost _).symm,
        limit_estimate f hf hnormalized u p₀ hmax h₀, v,
        (hI v).trans (congrArg Real.toEReal he), hv⟩

end WantedExt.Biology.BlahutArimotoContinuousOutputsWanted
