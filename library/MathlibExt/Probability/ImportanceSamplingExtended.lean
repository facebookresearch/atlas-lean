/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ImportanceSampling
import Mathlib.Probability.Independence.Integration

/-! # Extended variance of importance sampling -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace ImportanceSampling

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
variable {ν : Measure α} {P : Measure Ω} {w q : α → ℝ}

/-- A proposal is a measurable nonnegative density `q` integrating to one against `ν`,
with weighted integrand `w` vanishing almost everywhere where `q` is zero. There is no
second-moment condition. For importance sampling of `f` under a nominal density `p`,
take `w = f * p` and `ν` equal to Lebesgue measure on the sampling space.

Source: [Kroese, *Monte Carlo Methods*
(§6.5, Eqs. (6.10)–(6.12), p. 113)][kroese2011montecarlo]. The formulation over an
arbitrary base measure and the a.e. support condition are derived here. -/
structure IsProposal (ν : Measure α) (w q : α → ℝ) : Prop where
  /-- Nonnegativity of the density. -/
  nonneg : 0 ≤ q
  /-- Measurability of the density. -/
  measurable : Measurable q
  /-- Integrability against the base measure. -/
  integrable : Integrable q ν
  /-- Unit mass. -/
  integral_eq_one : ∫ x, q x ∂ν = 1
  /-- The weighted integrand is supported where the density is nonzero, up to a null set. -/
  support : ∀ᵐ x ∂ν, q x = 0 → w x = 0

private lemma cancel_density (hq : IsProposal ν w q) :
    (fun x => q x * (w x / q x)) =ᵐ[ν] w := by
  filter_upwards [hq.support] with x hx
  by_cases hz : q x = 0
  · simp [hz, hx hz]
  · field_simp

private lemma weighted_integrable (hq : IsProposal ν w q) (hw : Integrable w ν) :
    Integrable (fun x => w x / q x) (ν.withDensity fun x => ENNReal.ofReal (q x)) :=
  (CDIS.integrable_withDensity_ofReal_measure_iff ν hq.measurable hq.nonneg _).2
    (hw.congr (cancel_density hq).symm)

private lemma weighted_mean (hq : IsProposal ν w q) :
    ∫ x, w x / q x ∂(ν.withDensity fun x => ENNReal.ofReal (q x)) = ∫ x, w x ∂ν := by
  rw [CDIS.integral_withDensity_ofReal_measure ν hq.measurable hq.nonneg]
  exact integral_congr_ae (cancel_density hq)

/-- For an admissible proposal density `q` (`IsProposal`) and an integrable weighted integrand `w`,
the mean of the importance-sampling estimate from `n > 0` samples with density `q` is the integral
of `w`. Identical marginal laws suffice;
independence is not needed for this equality.

Source: [Kroese, *Monte Carlo Methods*
(§6.5, Eqs. (6.11)–(6.12), p. 113)][kroese2011montecarlo]. The base-measure formulation,
which includes Lebesgue measure in arbitrary dimension, and the use of marginal laws alone
are derived here. -/
theorem integral_estimator (hq : IsProposal ν w q) (hw : Integrable w ν) {n : ℕ}
    (hn : 0 < n) {X : Fin n → Ω → α}
    (hX : ∀ i, HasLaw (X i) (ν.withDensity fun x => ENNReal.ofReal (q x)) P) :
    ∫ ω, (∑ i, w (X i ω) / q (X i ω)) / (n : ℝ) ∂P = ∫ x, w x ∂ν := by
  have hi (i : Fin n) : Integrable (fun ω => w (X i ω) / q (X i ω)) P :=
    (hX i).integrable_comp (weighted_integrable hq hw)
  have hm (i : Fin n) : ∫ ω, w (X i ω) / q (X i ω) ∂P = ∫ x, w x ∂ν :=
    ((hX i).integral_comp (weighted_integrable hq hw).aestronglyMeasurable).trans
      (weighted_mean hq)
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
  simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')

omit [MeasurableSpace α] in
private lemma density_mul_sq (x : α) :
    q x * (w x / q x) ^ 2 = w x ^ 2 / q x := by
  by_cases h : q x = 0
  · simp [h]
  · field_simp

/-- Suppose `w` is measurable and `IsProposal ν w q` holds. In particular, `w` vanishes
`ν`-almost everywhere on the set where `q = 0`. For a draw from the probability law `q · ν`,
the extended variance of the weight `w / q` is the nonnegative integral of `w² / q` against
`ν` less the square of the Bochner integral of `w` against `ν` (zero when `w` is not
integrable). The second moment may be infinite; no real-valued integral of `w² / q` is
needed in that case.

Source: [Kroese, *Monte Carlo Methods*
(§6.5, Eqs. (6.11) and (6.17), pp. 113–115)][kroese2011montecarlo]. The formula over a
general base measure and for `ℝ≥0∞`-valued variance (including infinite second moment)
is derived here. -/
theorem evariance_weight (hq : IsProposal ν w q) (hw : Measurable w) :
    evariance (fun x => w x / q x) (ν.withDensity fun x => ENNReal.ofReal (q x)) =
      (∫⁻ x, ENNReal.ofReal (w x ^ 2 / q x) ∂ν) - ENNReal.ofReal ((∫ x, w x ∂ν) ^ 2) := by
  let Q := ν.withDensity fun x => ENNReal.ofReal (q x)
  let Y := fun x => w x / q x
  change evariance Y Q = _
  have : IsProbabilityMeasure Q := CDIS.isProbabilityMeasure_withDensity_ofReal_measure ν
    hq.nonneg hq.integrable hq.integral_eq_one
  have hY : Measurable Y := hw.div hq.measurable
  have hnonneg : 0 ≤ᵐ[ν] fun x => w x ^ 2 / q x :=
    Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (hq.nonneg x)
  have hL2 : MemLp Y 2 Q ↔ Integrable (fun x => w x ^ 2 / q x) ν := by
    rw [memLp_two_iff_integrable_sq hY.aestronglyMeasurable]
    change Integrable (fun x => Y x ^ 2) (ν.withDensity fun x => ENNReal.ofReal (q x)) ↔ _
    rw [CDIS.integrable_withDensity_ofReal_measure_iff ν hq.measurable hq.nonneg]
    simp_rw [Y, density_mul_sq]
  by_cases hfin : Integrable (fun x => w x ^ 2 / q x) ν
  · rw [← ofReal_variance (hL2.2 hfin), variance_eq_sub (hL2.2 hfin)]
    change ENNReal.ofReal ((∫ x, Y x ^ 2 ∂Q) - (∫ x, Y x ∂Q) ^ 2) = _
    rw [show ∫ x, Y x ∂Q = ∫ x, w x ∂ν from weighted_mean hq]
    change ENNReal.ofReal ((∫ x, Y x ^ 2 ∂(ν.withDensity fun x => ENNReal.ofReal (q x))) - _) = _
    rw [CDIS.integral_withDensity_ofReal_measure ν hq.measurable hq.nonneg]
    simp_rw [Y, density_mul_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal hfin hnonneg, ENNReal.ofReal_sub _ (sq_nonneg _)]
  · rw [evariance_eq_top hY.aestronglyMeasurable (mt hL2.1 hfin)]
    have ht : (∫⁻ x, ENNReal.ofReal (w x ^ 2 / q x) ∂ν) = ∞ := by
      by_contra hn
      exact hfin ((lintegral_ofReal_ne_top_iff_integrable
        ((hw.pow_const 2).div hq.measurable).aestronglyMeasurable hnonneg).1 hn)
    simp [ht, ENNReal.top_sub]

private lemma sq_div_optimal (x : α) :
    w x ^ 2 / CDIS.optimalProposal ν w x = (∫ y, |w y| ∂ν) * |w x| := by
  rw [CDIS.optimalProposal, ← sq_abs]
  by_cases hx : |w x| = 0
  · simp [hx]
  · by_cases h : (∫ y, |w y| ∂ν) = 0
    · simp [h]
    · field_simp

lemma optimal_isProposal (hw : Measurable w) (hi : Integrable w ν)
    (hpos : 0 < ∫ x, |w x| ∂ν) : IsProposal ν w (CDIS.optimalProposal ν w) where
  nonneg x := div_nonneg (abs_nonneg _) hpos.le
  measurable := (show Measurable (fun x => |w x|) by fun_prop).div_const _
  integrable := hi.abs.div_const _
  integral_eq_one := by unfold CDIS.optimalProposal; rw [integral_div, div_self hpos.ne']
  support := Eventually.of_forall fun x hx => by
    exact abs_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right hpos.ne')

/-- For measurable integrable `w` with `∫ |w| > 0`, the proposal proportional to the absolute
weighted integrand has extended variance equal to the square of its normalizer less the square of
the mean. This is a finite value, and is no larger than the variance of any admissible proposal,
including proposals with infinite second moment.

Source: [Kroese, *Monte Carlo Methods*
(§6.5.1, Eqs. (6.14)–(6.17), pp. 114–115)][kroese2011montecarlo]. The optimum value,
the arbitrary-base-measure version and comparison with infinite extended variance are
derived here. -/
theorem optimal_evariance (hw : Measurable w) (hi : Integrable w ν)
    (hpos : 0 < ∫ x, |w x| ∂ν) :
    let q₀ := CDIS.optimalProposal ν w
    let V := fun g : α → ℝ => evariance (fun x => w x / g x)
      (ν.withDensity fun x => ENNReal.ofReal (g x))
    IsProposal ν w q₀ ∧
      V q₀ = ENNReal.ofReal ((∫ x, |w x| ∂ν)^2 - (∫ x, w x ∂ν)^2) ∧
      ∀ g, IsProposal ν w g → V q₀ ≤ V g := by
  dsimp only
  have hq := optimal_isProposal hw hi hpos
  have hm : (∫⁻ x, ENNReal.ofReal (w x ^ 2 / CDIS.optimalProposal ν w x) ∂ν) =
      ENNReal.ofReal ((∫ x, |w x| ∂ν) ^ 2) := by
    simp_rw [sq_div_optimal]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.abs.const_mul _) (Eventually.of_forall
      fun x => mul_nonneg hpos.le (abs_nonneg (w x))), integral_const_mul, sq]
  refine ⟨hq, ?_, ?_⟩
  · rw [evariance_weight hq hw, hm, ENNReal.ofReal_sub _ (sq_nonneg _)]
  · intro g hg
    rw [evariance_weight hq hw, evariance_weight hg hw, hm]
    apply tsub_le_tsub_right
    by_cases hfin : Integrable (fun x => w x ^ 2 / g x) ν
    · rw [← ofReal_integral_eq_lintegral_ofReal hfin (Eventually.of_forall
        fun x => div_nonneg (sq_nonneg (w x)) (hg.nonneg x))]
      apply ENNReal.ofReal_le_ofReal
      simpa only [sq_abs] using CDIS.sq_integral_le_integral_sq_div_measure
        (fun x => abs_nonneg (w x)) hg.nonneg (by fun_prop) hg.measurable hg.integrable
        hg.integral_eq_one
        (hg.support.mono fun x hx hz => by simp [hx hz]) (by simpa only [sq_abs] using hfin)
    · have ht : (∫⁻ x, ENNReal.ofReal (w x ^ 2 / g x) ∂ν) = ∞ := by
        by_contra hn
        exact hfin ((lintegral_ofReal_ne_top_iff_integrable
          ((hw.pow_const 2).div hg.measurable).aestronglyMeasurable
          (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (hg.nonneg x))).1 hn)
      rw [ht]
      exact le_top

/-- Suppose `w` is measurable, integrable and nonnegative `ν`-almost everywhere, with
finite, strictly positive integral against `ν`. The optimal proposal then agrees almost
everywhere with `w` divided by this integral. Under that proposal the importance weight
has zero extended variance.

Source: [Kroese, *Monte Carlo Methods*
(§6.5.1, Eq. (6.16), pp. 114–115)][kroese2011montecarlo] gives zero variance for a
constant sign pointwise. The a.e. identity under a.e. nonnegativity, the arbitrary
measure, and extended variance are derived here. -/
theorem optimal_ae_and_zero_variance (hw : Measurable w) (hi : Integrable w ν)
    (hn : 0 ≤ᵐ[ν] w) (hpos : 0 < ∫ x, w x ∂ν) :
    CDIS.optimalProposal ν w =ᵐ[ν] (fun x => w x / ∫ y, w y ∂ν) ∧
      evariance (fun x => w x / CDIS.optimalProposal ν w x)
        (ν.withDensity fun x => ENNReal.ofReal (CDIS.optimalProposal ν w x)) = 0 := by
  have habs : ∫ x, |w x| ∂ν = ∫ x, w x ∂ν :=
    integral_congr_ae (hn.mono fun _ h => abs_of_nonneg h)
  refine ⟨hn.mono (fun x hx => by simp [CDIS.optimalProposal, abs_of_nonneg hx, habs]), ?_⟩
  have h := (optimal_evariance hw hi (habs.symm ▸ hpos)).2.1
  simpa [habs] using h

/-- On the real line with finite second moment, the extended variance agrees with
CDIS's real-valued importance-sampling variance. -/
lemma one_dimensional_formula {f h q : ℝ → ℝ} (hq : IsProposal volume (h * f) q)
    (hfm : Measurable f) (hhm : Measurable h)
    (hi : Integrable (fun x => (h x * f x) ^ 2 / q x)) :
    evariance (fun x => (h x * f x) / q x) (volume.withDensity fun x => ENNReal.ofReal (q x)) =
      ENNReal.ofReal (variance (fun x => f x / q x * h x)
        (volume.withDensity fun x => ENNReal.ofReal (q x))) := by
  have hL := (CDIS.memLp_two_ratio_iff hfm hq.measurable hhm hq.nonneg).2 hi
  have := CDIS.isProbabilityMeasure_withDensity_ofReal hq.nonneg hq.integrable hq.integral_eq_one
  have hc : (fun x => (h x * f x) / q x) = fun x => f x / q x * h x := by
    funext x
    ring
  rw [hc, ofReal_variance hL]

private lemma memLp_of_indep_sum {ι : Type*} [Fintype ι]
    {Z : ι → Ω → ℝ} (hint : ∀ i, Integrable (Z i) P) (hindep : iIndepFun Z P)
    (hSum : MemLp (fun ω => ∑ i, Z i ω) 2 P) (i : ι) : MemLp (Z i) 2 P := by
  classical
  let rest : Ω → ℝ := fun ω => ∑ j ∈ Finset.univ.erase i, Z j ω
  have hcross : Integrable (fun ω => Z i ω * rest ω) P := by
    simp only [rest, Finset.mul_sum]
    exact integrable_finsetSum _ fun j hj =>
      IndepFun.integrable_mul (hindep.indepFun (Finset.mem_erase.mp hj).1.symm) (hint i) (hint j)
  have hdom : Integrable (fun ω => (∑ j, Z j ω) ^ 2 - 2 * (Z i ω * rest ω)) P :=
    hSum.integrable_sq.sub (hcross.const_mul 2)
  rw [memLp_two_iff_integrable_sq (hint i).aestronglyMeasurable]
  refine hdom.mono' ((hint i).aestronglyMeasurable.pow 2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hh : Z i ω + rest ω = ∑ j, Z j ω :=
    Finset.add_sum_erase Finset.univ (fun j => Z j ω) (Finset.mem_univ i)
  rw [← hh]
  nlinarith [sq_nonneg (rest ω)]

private lemma evariance_sum_of_iIndep {ι : Type*} [Fintype ι] {Z : ι → Ω → ℝ}
    (hint : ∀ i, Integrable (Z i) P) (hindep : iIndepFun Z P) [IsProbabilityMeasure P] :
    evariance (fun ω => ∑ i, Z i ω) P = ∑ i, evariance (Z i) P := by
  classical
  by_cases h : ∀ i, MemLp (Z i) 2 P
  · have hs := memLp_finsetSum Finset.univ (fun i _ => h i)
    rw [← ofReal_variance hs]
    simp_rw [← ofReal_variance (h _)]
    have hvar := IndepFun.variance_sum (s := (Finset.univ : Finset ι))
      (fun i _ => h i) (fun _ _ _ _ hij => hindep.indepFun hij)
    have hvar' : variance (fun ω => ∑ i, Z i ω) P = ∑ i, variance (Z i) P := by
      rw [show (fun ω => ∑ i, Z i ω) = ∑ i, Z i from by ext ω; simp]
      exact hvar
    rw [hvar', ENNReal.ofReal_sum_of_nonneg (fun i _ => variance_nonneg _ _)]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hSum := integrable_finsetSum Finset.univ (fun j _ => hint j)
    rw [evariance_eq_top hSum.aestronglyMeasurable
      (fun hs => hi (memLp_of_indep_sum hint hindep hs i))]
    have hTop := evariance_eq_top (hint i).aestronglyMeasurable hi
    exact (top_unique (hTop ▸ Finset.single_le_sum (f := fun j => evariance (Z j) P)
      (fun _ _ => zero_le) (Finset.mem_univ i))).symm

private lemma evariance_comp_of_hasLaw {Q : Measure α} {X : Ω → α} {Y : α → ℝ}
    (hX : HasLaw X Q P) (hY : Measurable Y) :
    evariance (Y ∘ X) P = evariance Y Q := by
  have hmean : ∫ ω, (Y ∘ X) ω ∂P = ∫ x, Y x ∂Q :=
    hX.integral_comp hY.aestronglyMeasurable
  rw [evariance_eq_lintegral_ofReal, evariance_eq_lintegral_ofReal, hmean]
  exact hX.lintegral_comp (f := fun x => ENNReal.ofReal ((Y x - ∫ y, Y y ∂Q) ^ 2))
    (by fun_prop)

/-- For `n > 0` independent samples from a common proposal, the extended variance of
the mean importance weight is the extended variance of one weight divided by `n`.
This includes infinite variance: `w` has to be measurable and integrable, but no second moment is
needed.

Source: [Kroese, *Monte Carlo Methods*
(§6.1, p. 104, and §6.5, Eq. (6.12), p. 113)][kroese2011montecarlo]. The
arbitrary-base-measure and infinite-variance cases are derived here. -/
theorem evariance_estimator [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (hq : IsProposal ν w q) (hw : Measurable w) (hint : Integrable w ν)
    {X : Fin n → Ω → α}
    (hX : ∀ i, HasLaw (X i) (ν.withDensity fun x => ENNReal.ofReal (q x)) P)
    (hInd : iIndepFun X P) :
    evariance (fun ω => (∑ i, w (X i ω) / q (X i ω)) / (n : ℝ)) P =
      evariance (fun x => w x / q x) (ν.withDensity fun x => ENNReal.ofReal (q x)) / n := by
  let Y := fun x => w x / q x
  let Z := fun i => Y ∘ X i
  let Q := ν.withDensity fun x => ENNReal.ofReal (q x)
  have hYm : Measurable Y := hw.div hq.measurable
  have hI (i) : Integrable (Z i) P := (hX i).integrable_comp (weighted_integrable hq hint)
  have hZ : iIndepFun Z P := hInd.comp (fun _ => Y) (fun _ => hYm)
  have hV (i) : evariance (Z i) P = evariance Y Q := evariance_comp_of_hasLaw (hX i) hYm
  have hcast : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    _ = ENNReal.ofReal (((n : ℝ)⁻¹) ^ 2) * evariance (fun ω => ∑ i, Z i ω) P := by
      change evariance (fun ω => (∑ i, Z i ω) / (n : ℝ)) P = _
      simp_rw [div_eq_inv_mul]
      exact evariance_mul _ _ _
    _ = ENNReal.ofReal (((n : ℝ)⁻¹) ^ 2) * ((n : ℝ≥0∞) * evariance Y Q) := by
      rw [evariance_sum_of_iIndep hI hZ]
      simp only [hV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = evariance Y Q / (n : ℝ≥0∞) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_natCast, sq, mul_assoc,
        ENNReal.inv_mul_cancel_left hcast (ENNReal.natCast_ne_top n), div_eq_mul_inv, mul_comm]

end ImportanceSampling
