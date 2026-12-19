/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.PearsonLimit
public import Domains.Biology.StatisticalGenetics.RischRecurrenceRecurrenceRatioPi
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Familial relative risk explained under a log-additive model

A biallelic locus has a counted allele of frequency `p`. A genotype is the number
`g ∈ {0, 1, 2}` of counted alleles it carries, with the Hardy–Weinberg law
`hweProb p = ((1 - p)², 2 · p · (1 - p), p²)`. Two relatives share `0`, `1` or `2` alleles
identical by descent with probabilities `k₀`, `k₁`, `k₂`, and the alleles they do not share are
independent draws: `ibdPairLaw k₀ k₁ k₂ p` is the joint law of their genotypes. Under the
log-additive (multiplicative) model the risk of genotype `g` is `c · e^(β · g)`: each counted
allele multiplies the risk by `e^β`. The familial relative risk `λ` that the locus contributes is
its recurrence-risk ratio, `logAdditiveRecurrenceRatio k₀ k₁ k₂ p β`, which does not depend on
`c ≠ 0` when `1 - p + p · e^β ≠ 0`, as when `0 ≤ p ≤ 1`
(`recurrenceRatio_hweProb_ibdPairLaw_exp`). It is then `k₀ + k₁ · r + k₂ · r²` with
`r = (1 - p + p · (e^β)²) / (1 - p + p · e^β)²` (`logAdditiveRecurrenceRatio_eq`), and
`r - 1 = p · (1 - p) · (e^β - 1)² / (1 - p + p · e^β)²`.

## Main results

* `familialRelativeRisk_explained_logAdditive`: for relatives of kinship `1/4`, as first-degree
  relatives are (a parent and child, `k = (0, 1, 0)`, or full siblings, `k = (1/4, 1/2, 1/4)`),
  that is, `k₀ + k₁ + k₂ = 1` and `k₁ + 2 · k₂ = 1` with `k₁`, `k₂` nonnegative (so that
  `k₀ = k₂`), and finitely many independent loci `i` with allele frequencies `p_i ∈ [0, 1]` and
  risks `c_i · e^(β_i · g) ≤ 1` with `c_i > 0`:
  1. the familial relative risk of the loci together is the product `∏ᵢ λ_i` of the locus ratios
     (Risch's product formula, by `recurrenceRatio_pi`);
  2. each locus has `ln λ_i = p_i · (1 - p_i) · β_i² + O(β_i³)` as `β_i → 0`;
  3. for square-integrable estimates `β̂_i` with mean `β_i` and variance `τ_i²` (standard error
     `τ_i`), all on one probability space, `β̂_i² - τ_i²` has mean `β_i²`;
  4. for every real `λ`, the estimate `λ_g = (∑ᵢ p_i · (1 - p_i) · (β̂_i² - τ_i²)) / ln λ` of
     the proportion of a familial relative risk `λ` that the loci explain has mean
     `(∑ᵢ p_i · (1 - p_i) · β_i²) / ln λ` (both are `0` when `ln λ = 0`, as `x / 0 = 0`).
* `isPairLaw_ibdPairLaw`: for `0 ≤ p ≤ 1` and nonnegative `k₀`, `k₁`, `k₂` with
  `k₀ + k₁ + k₂ = 1`, `ibdPairLaw k₀ k₁ k₂ p` is a probability law on pairs whose marginals are
  both `hweProb p`.
* `isBigO_log_logAdditiveRecurrenceRatio`: part 2 for every real `p`, given only
  `k₀ + k₁ + k₂ = 1` and `k₁ + 2 · k₂ = 1`.

## References

* E. L. Bao, S. K. Nandakumar, X. Liao, et al., *Inherited myeloproliferative neoplasm risk
  affects haematopoietic stem cells*, Nature 586 (2020), 769–775, Methods, "Contribution of
  variants to overall familial relative risk": the estimate
  `λ_g = ∑ᵢ p_i · (1 - p_i) · (β_i² - τ_i²) / ln λ` of the proportion of familial risk explained
  under a log-additive model, with `p_i` the minor allele frequency, `β_i` the log odds ratio
  estimate, `τ_i` its standard error and `λ` the overall familial relative risk;
  <https://doi.org/10.1038/s41586-020-2786-7>.
* K. Michailidou, S. Lindström, J. Dennis, et al., *Association analysis identifies 65 new
  breast cancer risk loci*, Nature 551 (2017), 92–94, Methods, "Contribution of Identified
  Variants to the Familial Relative Risk of Breast Cancer": the same estimate, which the first
  reference follows, and the frailty scale heritability `h_f² = ∑ᵢ 2 · p_i · (1 - p_i) · β_i²`
  over all variants, where "`β_i` is the true relative risk conferred by variant `i`, assuming a
  log-additive model"; <https://doi.org/10.1038/nature24284>.
* N. Risch, *Linkage strategies for genetically complex traits. I. Multilocus models*,
  Am. J. Hum. Genet. 46 (1990), 222–228: the recurrence-risk ratio of a multiplicative model is
  the product of the locus ratios (`recurrenceRatio_pi`).

Following Michailidou et al.'s `h_f²`, the model takes `β_i` as the per-allele log relative risk,
which both sources estimate by a per-allele log odds ratio. The pair law, the locus ratio, its
closed form and its second-order expansion, and the means of `β̂_i² - τ_i²` and `λ_g`, are
derived here.
-/

@[expose] public section

open Finset Filter Asymptotics MeasureTheory ProbabilityTheory
open scoped Topology
open WantedExt.Biology.StatisticalGenetics.RischRecurrenceWanted
open MathlibExt.Biology.StatisticalGenetics.PearsonLimit

namespace Domains.Biology.StatisticalGenetics.RischRecurrenceLogAdditive

/-- **Genotype law of two relatives sharing alleles identical by descent.** At a biallelic locus
whose counted allele has frequency `p`, a genotype is the number `g ∈ {0, 1, 2}` of counted
alleles, with the Hardy–Weinberg law `π = hweProb p`. Two relatives share `0`, `1` or `2` alleles
identical by descent with probabilities `k₀`, `k₁`, `k₂`, and the alleles they do not share are
independent draws. Their genotypes `(g, h)` then have the joint law
`k₀ · π(g) · π(h) + k₁ · T(g, h) + k₂ · π(g) · [g = h]`, where `T` is the law given one shared
allele: the genotypes are `a + b` and `a + c` for independent alleles `a`, `b`, `c`, each the
counted allele with probability `p`, so that, with `q = 1 - p`, the rows `g = 0, 1, 2` of `T` are
`(q³, p · q², 0)`, `(p · q², p · q, p² · q)` and `(0, p² · q, p³)`. For `0 ≤ p ≤ 1` and
nonnegative `k₀`, `k₁`, `k₂` with `k₀ + k₁ + k₂ = 1` it is a probability law on pairs with both
marginals `π` (`isPairLaw_ibdPairLaw`). Without inbreeding, `k = (0, 1, 0)` for a parent and child
and `k = (1/4, 1/2, 1/4)` for full siblings. -/
def ibdPairLaw (k₀ k₁ k₂ p : ℝ) (g h : Fin 3) : ℝ :=
  k₀ * (hweProb p g * hweProb p h) +
    k₁ * ![![(1 - p) ^ 3, p * (1 - p) ^ 2, 0], ![p * (1 - p) ^ 2, p * (1 - p), p ^ 2 * (1 - p)],
      ![0, p ^ 2 * (1 - p), p ^ 3]] g h +
    k₂ * (if g = h then hweProb p g else 0)

/-- **Familial relative risk of one locus under the log-additive model.** The recurrence-risk
ratio `λ = recurrenceRatio π J f` of a biallelic locus whose counted allele has frequency `p`, with
the Hardy–Weinberg genotype law `π = hweProb p`, the genotype law `J = ibdPairLaw k₀ k₁ k₂ p` of
two relatives sharing `0`, `1` or `2` alleles identical by descent with probabilities `k₀`, `k₁`,
`k₂`, and risk `f(g) = e^(β · g)` for `g` counted alleles. When `1 - p + p · e^β ≠ 0`, as when
`0 ≤ p ≤ 1`, a risk `c · e^(β · g)` with `c ≠ 0` has the same ratio
(`recurrenceRatio_hweProb_ibdPairLaw_exp`), so a penetrance `c · e^(β · g)` with `c > 0` and
values at most `1` has it too, and the ratio is `k₀ + k₁ · r + k₂ · r²` with
`r = (1 - p + p · (e^β)²) / (1 - p + p · e^β)²` (`logAdditiveRecurrenceRatio_eq`). -/
noncomputable def logAdditiveRecurrenceRatio (k₀ k₁ k₂ p β : ℝ) : ℝ :=
  recurrenceRatio (hweProb p) (ibdPairLaw k₀ k₁ k₂ p) fun g => Real.exp (β * (g : ℕ))

/-! ### The pair law -/

private theorem hweProb_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (g : Fin 3) :
    0 ≤ hweProb p g := by
  have hq : 0 ≤ 1 - p := by linarith
  fin_cases g <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, hweProb_zero, hweProb_one,
      hweProb_two] <;>
    positivity

theorem isPairLaw_ibdPairLaw {k₀ k₁ k₂ p : ℝ} (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hk : k₀ + k₁ + k₂ = 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsPairLaw (hweProb p) (ibdPairLaw k₀ k₁ k₂ p) := by
  have hq : 0 ≤ 1 - p := by linarith
  refine ⟨hweProb_nonneg hp₀ hp₁, sum_hweProb p, ?_, ?_, ?_⟩
  · intro g h
    have hπ := hweProb_nonneg hp₀ hp₁
    -- `ibdPairLaw 0 1 0 p` is the law given one shared allele.
    have hT : 0 ≤ ibdPairLaw 0 1 0 p g h := by
      fin_cases g <;> fin_cases h <;>
        simp only [ibdPairLaw, zero_mul, one_mul, zero_add, add_zero, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        positivity
    have hsplit : ibdPairLaw k₀ k₁ k₂ p g h = k₀ * (hweProb p g * hweProb p h) +
        k₁ * ibdPairLaw 0 1 0 p g h + k₂ * (if g = h then hweProb p g else 0) := by
      simp only [ibdPairLaw, zero_mul, one_mul, zero_add, add_zero]
    have hd : 0 ≤ if g = h then hweProb p g else 0 := by
      split_ifs
      exacts [hπ g, le_rfl]
    rw [hsplit]
    exact add_nonneg (add_nonneg (mul_nonneg hk₀ (mul_nonneg (hπ g) (hπ h))) (mul_nonneg hk₁ hT))
      (mul_nonneg hk₂ hd)
  · intro g
    fin_cases g <;> simp [ibdPairLaw, Fin.sum_univ_three]
    · linear_combination (1 - p) ^ 2 * hk
    · linear_combination 2 * p * (1 - p) * hk
    · linear_combination p ^ 2 * hk
  · intro h
    fin_cases h <;> simp [ibdPairLaw, Fin.sum_univ_three]
    · linear_combination (1 - p) ^ 2 * hk
    · linear_combination 2 * p * (1 - p) * hk
    · linear_combination p ^ 2 * hk

/-! ### The locus ratio in closed form -/

private theorem exp_mul_fin_zero (β : ℝ) : Real.exp (β * ((0 : Fin 3) : ℕ)) = 1 := by simp

private theorem exp_mul_fin_one (β : ℝ) : Real.exp (β * ((1 : Fin 3) : ℕ)) = Real.exp β := by
  simp

private theorem exp_mul_fin_two (β : ℝ) :
    Real.exp (β * ((2 : Fin 3) : ℕ)) = Real.exp β ^ 2 := by
  rw [show (((2 : Fin 3) : ℕ) : ℝ) = 2 by norm_num, mul_two, Real.exp_add, sq]

private theorem prevalence_exp (p β c : ℝ) :
    prevalence (hweProb p) (fun g : Fin 3 => c * Real.exp (β * (g : ℕ))) =
      c * (1 - p + p * Real.exp β) ^ 2 := by
  simp only [prevalence, Fin.sum_univ_three, exp_mul_fin_zero, exp_mul_fin_one, exp_mul_fin_two,
    hweProb_zero, hweProb_one, hweProb_two]
  ring

private theorem pairAffected_exp (k₀ k₁ k₂ p β c : ℝ) :
    pairAffected (ibdPairLaw k₀ k₁ k₂ p) (fun g : Fin 3 => c * Real.exp (β * (g : ℕ))) =
      c ^ 2 * (k₀ * (1 - p + p * Real.exp β) ^ 4 +
        k₁ * ((1 - p + p * Real.exp β ^ 2) * (1 - p + p * Real.exp β) ^ 2) +
        k₂ * (1 - p + p * Real.exp β ^ 2) ^ 2) := by
  simp only [pairAffected, Fin.sum_univ_three, exp_mul_fin_zero, exp_mul_fin_one, exp_mul_fin_two]
  simp [ibdPairLaw]
  ring

private theorem recurrenceRatio_exp_eq {k₀ k₁ k₂ p β c : ℝ} (hc : c ≠ 0)
    (hD : 1 - p + p * Real.exp β ≠ 0) :
    recurrenceRatio (hweProb p) (ibdPairLaw k₀ k₁ k₂ p)
        (fun g : Fin 3 => c * Real.exp (β * (g : ℕ))) =
      k₀ + k₁ * ((1 - p + p * Real.exp β ^ 2) / (1 - p + p * Real.exp β) ^ 2) +
        k₂ * ((1 - p + p * Real.exp β ^ 2) / (1 - p + p * Real.exp β) ^ 2) ^ 2 := by
  rw [recurrenceRatio, pairAffected_exp, prevalence_exp]
  field_simp

theorem logAdditiveRecurrenceRatio_eq {k₀ k₁ k₂ p β : ℝ} (hD : 1 - p + p * Real.exp β ≠ 0) :
    logAdditiveRecurrenceRatio k₀ k₁ k₂ p β =
      k₀ + k₁ * ((1 - p + p * Real.exp β ^ 2) / (1 - p + p * Real.exp β) ^ 2) +
        k₂ * ((1 - p + p * Real.exp β ^ 2) / (1 - p + p * Real.exp β) ^ 2) ^ 2 := by
  unfold logAdditiveRecurrenceRatio
  simpa only [one_mul] using
    recurrenceRatio_exp_eq (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) one_ne_zero hD

theorem recurrenceRatio_hweProb_ibdPairLaw_exp {k₀ k₁ k₂ p β c : ℝ} (hc : c ≠ 0)
    (hD : 1 - p + p * Real.exp β ≠ 0) :
    recurrenceRatio (hweProb p) (ibdPairLaw k₀ k₁ k₂ p)
        (fun g : Fin 3 => c * Real.exp (β * (g : ℕ))) =
      logAdditiveRecurrenceRatio k₀ k₁ k₂ p β := by
  rw [recurrenceRatio_exp_eq hc hD, logAdditiveRecurrenceRatio_eq hD]

private theorem one_sub_add_mul_exp_pos {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (β : ℝ) :
    0 < 1 - p + p * Real.exp β := by
  rcases hp₀.eq_or_lt with rfl | hp
  · simp
  · have := mul_pos hp (Real.exp_pos β)
    linarith

private theorem ratio_sub_one {p x : ℝ} (hD : 1 - p + p * x ≠ 0) :
    (1 - p + p * x ^ 2) / (1 - p + p * x) ^ 2 - 1 =
      p * (1 - p) * (x - 1) ^ 2 / (1 - p + p * x) ^ 2 := by
  field_simp
  ring

/-! ### Second-order expansion of the log locus ratio -/

private theorem isBigO_log_one_add_sub_self :
    (fun y : ℝ => Real.log (1 + y) - y) =O[𝓝 0] fun y => y ^ 2 := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
  obtain ⟨hy₁, hy₂⟩ := hy
  have h₁ : 0 < 1 + y := by linarith
  have hup : Real.log (1 + y) ≤ y := by
    have := Real.log_le_sub_one_of_pos h₁
    linarith
  have hlow : 1 - (1 + y)⁻¹ ≤ Real.log (1 + y) := Real.one_sub_inv_le_log_of_pos h₁
  have key : y - (1 - (1 + y)⁻¹) = y ^ 2 / (1 + y) := by
    field_simp
    ring
  have hb : y ^ 2 / (1 + y) ≤ 2 * y ^ 2 := by
    rw [div_le_iff₀ h₁]
    nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ 1 + 2 * y)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y),
    abs_of_nonpos (by linarith)]
  linarith

theorem isBigO_log_logAdditiveRecurrenceRatio {k₀ k₁ k₂ : ℝ} (hk : k₀ + k₁ + k₂ = 1)
    (hfirst : k₁ + 2 * k₂ = 1) (p : ℝ) :
    (fun b => Real.log (logAdditiveRecurrenceRatio k₀ k₁ k₂ p b) - p * (1 - p) * b ^ 2)
      =O[𝓝 0] fun b => b ^ 3 := by
  set D : ℝ → ℝ := fun b => 1 - p + p * Real.exp b with hD
  set s : ℝ → ℝ := fun b => p * (1 - p) * (Real.exp b - 1) ^ 2 * (D b)⁻¹ ^ 2 with hs
  set y : ℝ → ℝ := fun b => logAdditiveRecurrenceRatio k₀ k₁ k₂ p b - 1 with hy
  have he₁ : (fun b : ℝ => Real.exp b - 1) =O[𝓝 0] fun b => b := by
    simpa using Real.exp_sub_sum_range_isBigO_pow 1
  have he₂ : (fun b : ℝ => Real.exp b - 1 - b) =O[𝓝 0] fun b => b ^ 2 := by
    simpa [Finset.sum_range_succ, sub_sub] using Real.exp_sub_sum_range_isBigO_pow 2
  have hDlim : Tendsto D (𝓝 0) (𝓝 1) := by
    have hcont : Continuous D := by fun_prop
    simpa [D] using hcont.tendsto 0
  have hDne : ∀ᶠ b in 𝓝 (0 : ℝ), D b ≠ 0 := hDlim.eventually_ne one_ne_zero
  have hDinv : (fun b => (D b)⁻¹) =O[𝓝 0] fun _ => (1 : ℝ) :=
    (hDlim.inv₀ one_ne_zero).isBigO_one ℝ
  have hDO : D =O[𝓝 0] fun _ => (1 : ℝ) := hDlim.isBigO_one ℝ
  -- `y = s + k₂ · s²` near `0`.
  have hy_eq : ∀ᶠ b in 𝓝 (0 : ℝ), y b = s b + k₂ * s b ^ 2 := by
    filter_upwards [hDne] with b hb
    have hr : (1 - p + p * Real.exp b ^ 2) / (1 - p + p * Real.exp b) ^ 2 = 1 + s b := by
      rw [← sub_eq_iff_eq_add', ratio_sub_one hb]
      simp only [s, D, inv_pow, div_eq_mul_inv]
    simp only [y, logAdditiveRecurrenceRatio_eq hb, hr]
    linear_combination hk + s b * hfirst
  -- `s = O(b²)` and `s - p · (1 - p) · b² = O(b³)`.
  have hsO : s =O[𝓝 0] fun b => b ^ 2 := by
    have h := ((he₁.pow 2).mul (hDinv.pow 2)).const_mul_left (p * (1 - p))
    refine h.congr (fun b => ?_) (fun b => ?_)
    · simp only [s]
      ring
    · simp
  have hgm : (fun b => Real.exp b - 1 - b * D b) =O[𝓝 0] fun b => b ^ 2 := by
    have hbe : (fun b : ℝ => p * (b * (Real.exp b - 1))) =O[𝓝 0] fun b => b ^ 2 :=
      (((isBigO_refl (fun b : ℝ => b) (𝓝 0)).mul he₁).const_mul_left
        p).congr_right fun b => (sq b).symm
    have h := he₂.sub hbe
    refine h.congr (fun b => ?_) (fun b => ?_)
    · simp only [D]
      ring
    · ring
  have hgp : (fun b => Real.exp b - 1 + b * D b) =O[𝓝 0] fun b => b := by
    have hbD : (fun b => b * D b) =O[𝓝 0] fun b => b :=
      ((isBigO_refl (fun b : ℝ => b) (𝓝 0)).mul hDO).congr_right fun b => mul_one b
    exact he₁.add hbD
  have hslin : (fun b => s b - p * (1 - p) * b ^ 2) =O[𝓝 0] fun b => b ^ 3 := by
    have h := ((hgm.mul hgp).mul (hDinv.pow 2)).const_mul_left (p * (1 - p))
    refine (h.congr' ?_ (Eventually.of_forall fun b => ?_))
    · filter_upwards [hDne] with b hb
      simp only [s]
      field_simp
      ring
    · simp only [one_pow, mul_one]
      ring
  -- `y = O(b²)`, `y - p · (1 - p) · b² = O(b³)` and `y → 0`.
  have hs2 : (fun b => s b ^ 2) =O[𝓝 0] fun b => b ^ 4 :=
    (hsO.pow 2).congr_right fun b => by ring
  have h43 : (fun b : ℝ => b ^ 4) =O[𝓝 0] fun b => b ^ 3 :=
    (isLittleO_pow_pow (by norm_num)).isBigO
  have h42 : (fun b : ℝ => b ^ 4) =O[𝓝 0] fun b => b ^ 2 :=
    (isLittleO_pow_pow (by norm_num)).isBigO
  have hyO : y =O[𝓝 0] fun b => b ^ 2 := by
    have h := hsO.add ((hs2.trans h42).const_mul_left k₂)
    exact h.congr' (hy_eq.mono fun b hb => hb.symm) (Eventually.of_forall fun b => rfl)
  have hylin : (fun b => y b - p * (1 - p) * b ^ 2) =O[𝓝 0] fun b => b ^ 3 := by
    have h := hslin.add ((hs2.trans h43).const_mul_left k₂)
    refine h.congr' ?_ (Eventually.of_forall fun b => rfl)
    filter_upwards [hy_eq] with b hb
    rw [hb]
    ring
  have hylim : Tendsto y (𝓝 0) (𝓝 0) := by
    refine hyO.trans_tendsto ?_
    simpa using ((continuous_pow 2).tendsto (0 : ℝ) : Tendsto (fun b : ℝ => b ^ 2) _ _)
  -- `ln λ - y = O(y²) = O(b⁴)`.
  have hlog : (fun b => Real.log (1 + y b) - y b) =O[𝓝 0] fun b => b ^ 3 :=
    ((isBigO_log_one_add_sub_self.comp_tendsto hylim).trans
      ((hyO.pow 2).congr_right fun b => by ring)).trans h43
  refine (hlog.add hylin).congr (fun b => ?_) (fun b => rfl)
  simp only [y]
  ring_nf

/-! ### The estimate of the proportion explained -/

private theorem integral_sq_sub_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {m τ : ℝ} (hX : MemLp X 2 μ) (hm : μ[X] = m)
    (hv : variance X μ = τ ^ 2) :
    μ[fun ω => X ω ^ 2 - τ ^ 2] = m ^ 2 := by
  have h2 : μ[X ^ 2] = τ ^ 2 + m ^ 2 := by
    have := variance_eq_sub hX
    rw [hv, hm] at this
    linarith
  rw [integral_sub hX.integrable_sq (integrable_const _), integral_const]
  simp only [Pi.pow_apply] at h2
  simp [h2]

/-! ### The main theorem -/

/-- **Familial relative risk explained under a log-additive model.** Let finitely many loci `i`
have counted alleles of frequencies `p_i ∈ [0, 1]`, Hardy–Weinberg genotype laws `hweProb (p i)`
and risks `c_i · e^(β_i · g)` for `g` counted alleles, with `c_i > 0` and `c_i · e^(β_i · g) ≤ 1`
for `g = 0, 1, 2`, so that each counted allele multiplies the risk by `e^(β_i)` (`β_i` is the
per-allele log relative risk). Let two relatives share `0`, `1` or `2` alleles identical by
descent at each locus with probabilities `k₀`, `k₁`, `k₂`, where `k₀ + k₁ + k₂ = 1` and `k₁`, `k₂`
are nonnegative, and let them have kinship `1/4`, `k₁ + 2 · k₂ = 1`, as first-degree relatives
do: a parent and child, `k = (0, 1, 0)`, or full siblings, `k = (1/4, 1/2, 1/4)` (then
`k₀ = k₂`). Take the loci independent: the multilocus model has genotype law
`∏ᵢ hweProb (p i) (g_i)`, pair law `∏ᵢ ibdPairLaw k₀ k₁ k₂ (p i) (g_i) (h_i)` and risk
`∏ᵢ c_i · e^(β_i · g_i)`, log-additive in the loci. Write
`λ_i = logAdditiveRecurrenceRatio k₀ k₁ k₂ (p i) (β i)` for the familial relative risk of locus
`i`. Then:
1. the familial relative risk of the loci, the recurrence-risk ratio of the multilocus model, is
   the product `∏ᵢ λ_i`;
2. each locus has `ln λ_i = p_i · (1 - p_i) · β_i² + O(β_i³)` as `β_i → 0`: the function
   `b ↦ ln (logAdditiveRecurrenceRatio k₀ k₁ k₂ (p i) b) - p_i · (1 - p_i) · b²` is `O(b³)`
   at `0`;
3. for estimates `β̂_i` of the `β_i`, square-integrable random variables on one probability
   space with mean `β_i` and variance `τ_i²` (standard error `τ_i`), `β̂_i² - τ_i²` has mean
   `β_i²`;
4. for every real `λ`, the estimate `λ_g = (∑ᵢ p_i · (1 - p_i) · (β̂_i² - τ_i²)) / ln λ` of the
   proportion of a familial relative risk `λ` that the loci explain has mean
   `(∑ᵢ p_i · (1 - p_i) · β_i²) / ln λ` (both are `0` when `ln λ = 0`, as `x / 0 = 0`).

Sources: part 1 is the product formula of N. Risch, Am. J. Hum. Genet. 46 (1990), for a
multiplicative model with independent loci, here by `recurrenceRatio_pi`. E. L. Bao et al.,
Nature 586 (2020), Methods, "Contribution of variants to overall familial relative risk",
following K. Michailidou et al., Nature 551 (2017), Methods, state the estimate `λ_g` under a
log-additive model, with `p_i` the minor allele frequency and `β_i` a log odds ratio estimate of
standard error `τ_i`; Michailidou et al. also define the frailty scale heritability
`∑ᵢ 2 · p_i · (1 - p_i) · β_i²`, where "`β_i` is the true relative risk conferred by variant `i`,
assuming a log-additive model", which is the reading of `β_i` taken here. Parts 2 to 4 are
derived here. -/
theorem familialRelativeRisk_explained_logAdditive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k₀ k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk : k₀ + k₁ + k₂ = 1)
    (hfirst : k₁ + 2 * k₂ = 1) {p β c : ι → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (hc : ∀ i, 0 < c i) (hf : ∀ i (g : Fin 3), c i * Real.exp (β i * (g : ℕ)) ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {βhat : ι → Ω → ℝ} {τ : ι → ℝ} (hβhat : ∀ i, MemLp (βhat i) 2 μ)
    (hmean : ∀ i, μ[βhat i] = β i) (hvar : ∀ i, variance (βhat i) μ = τ i ^ 2) (lam : ℝ) :
    recurrenceRatio (fun g : ι → Fin 3 => ∏ i, hweProb (p i) (g i))
        (fun g h : ι → Fin 3 => ∏ i, ibdPairLaw k₀ k₁ k₂ (p i) (g i) (h i))
        (fun g => ∏ i, c i * Real.exp (β i * (g i : ℕ))) =
      ∏ i, logAdditiveRecurrenceRatio k₀ k₁ k₂ (p i) (β i) ∧
    (∀ i, (fun b => Real.log (logAdditiveRecurrenceRatio k₀ k₁ k₂ (p i) b) -
        p i * (1 - p i) * b ^ 2) =O[𝓝 0] fun b => b ^ 3) ∧
    (∀ i, μ[fun ω => βhat i ω ^ 2 - τ i ^ 2] = β i ^ 2) ∧
    μ[fun ω => (∑ i, p i * (1 - p i) * (βhat i ω ^ 2 - τ i ^ 2)) / Real.log lam] =
      (∑ i, p i * (1 - p i) * β i ^ 2) / Real.log lam := by
  have hk₀ : 0 ≤ k₀ := by linarith
  have hD : ∀ i, 0 < 1 - p i + p i * Real.exp (β i) :=
    fun i => one_sub_add_mul_exp_pos (hp₀ i) (hp₁ i) (β i)
  have hunb : ∀ i, μ[fun ω => βhat i ω ^ 2 - τ i ^ 2] = β i ^ 2 :=
    fun i => integral_sq_sub_sq (hβhat i) (hmean i) (hvar i)
  refine ⟨?_, fun i => isBigO_log_logAdditiveRecurrenceRatio hk hfirst (p i), hunb, ?_⟩
  · refine (recurrenceRatio_pi (G := fun _ : ι => Fin 3) (fun i => hweProb (p i))
      (fun i => ibdPairLaw k₀ k₁ k₂ (p i)) (fun i (g : Fin 3) => c i * Real.exp (β i * (g : ℕ)))
      (fun i => isPairLaw_ibdPairLaw hk₀ hk₁ hk₂ hk (hp₀ i) (hp₁ i))
      (fun i g => ⟨(mul_pos (hc i) (Real.exp_pos _)).le, hf i g⟩) (fun i => ?_)).trans ?_
    · rw [prevalence_exp]
      exact mul_pos (hc i) (pow_pos (hD i) 2)
    · refine Finset.prod_congr rfl fun i _ => ?_
      exact recurrenceRatio_hweProb_ibdPairLaw_exp (hc i).ne' (hD i).ne'
  · have hint : ∀ i ∈ (univ : Finset ι),
        Integrable (fun ω => p i * (1 - p i) * (βhat i ω ^ 2 - τ i ^ 2)) μ :=
      fun i _ => ((hβhat i).integrable_sq.sub (integrable_const _)).const_mul _
    rw [integral_div, integral_finsetSum _ hint]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, hunb i]

end Domains.Biology.StatisticalGenetics.RischRecurrenceLogAdditive
