/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence
import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
import MathlibExt.InformationTheory.FiniteEntropy

/-! # Direction and reference length for two nonconstant three-leaf laws

The cut is `log 2`, the recent size is one, and the two older sizes are two and three.
This cut makes the two- and three-lineage survival factors rational. The checks start from
the time-changed occupation integrals and do not use a wanted representation theorem.
-/

public noncomputable section

open Finset MeasureTheory InformationTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open VariableSFS KingmanBlockCounting
open Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
open Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra (admissible_sizeFn)
open Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.SFSDivergenceDirection

/-- Unit size through time `log 2`; the older epoch has size two or three. -/
@[expose] def family : BottleneckFamily 1 1 where
  recent_pos := by decide
  older_pos := by decide
  start j := if j = 0 then 0 else Real.log 2
  start_zero := by simp
  start_lt j hj := by
    have : j = 0 := by omega
    subst j
    simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)
  recentSize _ := 1
  size_pos _ _ := zero_lt_one
  smallest _ _ := le_rfl
  height := 2
  above := by norm_num
  delta := 1
  delta_pos := zero_lt_one

/-- Either member of the two-epoch test family. -/
abbrev model (b : Bool) := family.history (fun _ => b)
local notation "η" => PiecewiseHistory.sizeFn (model false)
local notation "ζ" => PiecewiseHistory.sizeFn (model true)

private theorem clock (b : Bool) : cumRate (model b).sizeFn (family.start 1) = Real.log 2 := by
  simpa [model, family, BottleneckFamily.duration, BottleneckFamily.epsilon, cumRate] using
    family.cumRate_start_eq_add_duration_div (fun _ => b)

private theorem waits (b : Bool) (m : ℕ) (hm : 2 ≤ m) :
    (m.choose 2 : ℝ) * firstCoalMean (model b).sizeFn m = 1 +
      (1 + (b.toNat : ℝ)) * Real.exp (-(m.choose 2 : ℝ) * Real.log 2) := by
  have e := (model b).choose_two_mul_firstCoalMean (by decide) hm
  rw [show Ico 1 (1+1) = {1} by decide, sum_singleton] at e
  change _ = (model b).size 0 + ((model b).size 1 - (model b).size (1 - 1)) *
    Real.exp (-(m.choose 2 : ℝ) * cumRate (model b).sizeFn (family.start 1)) at e
  rw [clock] at e
  cases b <;>
    norm_num [model, family, BottleneckFamily.history, BottleneckFamily.jumpsThrough] at e ⊢ <;>
    exact e

private theorem waits_values : firstCoalMean η 2 = 3 / 2 ∧ firstCoalMean η 3 = 3 / 8 ∧
    firstCoalMean ζ 2 = 2 ∧ firstCoalMean ζ 3 = 5 / 12 := by
  have e1 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have e3 : Real.exp (-(3 * Real.log 2)) = 1 / 8 := by
    rw [show -(3 * Real.log 2) = (3 : ℕ) * (-Real.log 2) by push_cast; ring,
      Real.exp_nat_mul, e1]
    norm_num
  have a := waits false 2 (by decide)
  have b := waits false 3 (by decide)
  have c := waits true 2 (by decide)
  have d := waits true 3 (by decide)
  norm_num [Nat.choose, e1, e3] at a b c d
  exact ⟨a, by linarith, c, by linarith⟩

private theorem three_epochs {f : ℝ → ℝ} (h : Admissible f) :
    epochMean f 3 3 = firstCoalMean f 3 ∧
    epochMean f 3 2 = 3 / 2 * (firstCoalMean f 2 - firstCoalMean f 3) := by
  let R := cumRate f
  have Rpos {t : ℝ} (ht : 0 ≤ t) : 0 ≤ R t :=
    intervalIntegral.integral_nonneg ht (fun s hs => inv_nonneg.mpr (h.pos s hs.1).le)
  have cubic (t : ℝ) : Real.exp (-3 * R t) = Real.exp (-R t) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : IntegrableOn (fun t => Real.exp (-3 * R t)) (Set.Ioi 0) := by
    apply h.pairSurvival.mono'
    · simp_rw [cubic]
      exact h.pairSurvival.aestronglyMeasurable.pow 3
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by change -3 * R t ≤ -R t; linarith [Rpos (le_of_lt ht)])
  have h22 : firstCoalMean f 2 = ∫ t in Set.Ioi 0, Real.exp (-R t) := by
    norm_num [firstCoalMean_eq_integral, Nat.choose, R]
  have h33 : firstCoalMean f 3 = ∫ t in Set.Ioi 0, Real.exp (-3 * R t) := by
    norm_num [firstCoalMean_eq_integral, Nat.choose, R]
  constructor
  · rw [epochMean, h33]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    norm_num [tavareProb, Nat.descFactorial, Nat.ascFactorial, Nat.factorial, R]
    ring_nf
  · rw [h22, h33, ← integral_sub h.pairSurvival h3, ← integral_const_mul, epochMean]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    change tavareProb 3 2 (R t) = 3 / 2 * (Real.exp (-R t) - Real.exp (-3 * R t))
    rw [tavareProb, show (Icc 2 3 : Finset ℕ) = {2, 3} by decide, sum_pair (by decide)]
    norm_num [Nat.ascFactorial, Nat.descFactorial, Nat.factorial, R]
    ring_nf

private theorem lengths (b : Bool) :
    classLength (model b).sizeFn 3 1 = 3 / 2 *
      (firstCoalMean (model b).sizeFn 2 + firstCoalMean (model b).sizeFn 3) ∧
    classLength (model b).sizeFn 3 2 = 3 / 2 *
      (firstCoalMean (model b).sizeFn 2 - firstCoalMean (model b).sizeFn 3) := by
  obtain ⟨h3, h2⟩ := three_epochs (admissible_sizeFn (model b) (by decide))
  constructor <;> rw [classLength, variableSFS, show (Icc 2 3 : Finset ℕ) = {2, 3} by decide,
    sum_pair (by decide), h2, h3] <;> norm_num [sfsKernel, Nat.choose]
  ring

private theorem exact_lengths : classLength η 3 1 = 45 / 16 ∧ classLength η 3 2 = 27 / 16 ∧
    classLength ζ 3 1 = 29 / 8 ∧ classLength ζ 3 2 = 19 / 8 := by
  obtain ⟨a,b,c,d⟩ := waits_values
  obtain ⟨p,q⟩ := lengths false
  obtain ⟨r,s⟩ := lengths true
  change firstCoalMean (model false).sizeFn 2 = _ at a
  change firstCoalMean (model false).sizeFn 3 = _ at b
  change firstCoalMean (model true).sizeFn 2 = _ at c
  change firstCoalMean (model true).sizeFn 3 = _ at d
  rw [a,b] at p q
  rw [c,d] at r s
  exact ⟨by norm_num at p; exact p, by norm_num at q; exact q,
    by norm_num at r; exact r, by norm_num at s; exact s⟩

private theorem totals : totalLength η 3 = 9 / 2 ∧ totalLength ζ 3 = 6 := by
  obtain ⟨a,b,c,d⟩ := exact_lengths
  constructor <;> norm_num [totalLength, Fin.sum_univ_succ, a,b,c,d]

private theorem masses : siteMass η 3 0 = 5 / 8 ∧ siteMass η 3 1 = 3 / 8 ∧
    siteMass ζ 3 0 = 29 / 48 ∧ siteMass ζ 3 1 = 19 / 48 := by
  obtain ⟨a,b,c,d⟩ := exact_lengths
  norm_num [siteMass, a,b,c,d,totals.1,totals.2]

private theorem lengths_pos (b : Bool) (i : Fin (3 - 1)) :
    0 < classLength (model b).sizeFn 3 (i.val + 1) := by
  obtain ⟨a,b',c,d⟩ := exact_lengths
  cases b <;> fin_cases i <;> norm_num [← a, ← b', ← c, ← d] at * <;> linarith

private theorem divergence_three (x y : Bool) :
    siteDivergence (model x).sizeFn (model y).sizeFn 3 =
      ((∑ i : Fin (3 - 1), siteMass (model x).sizeFn 3 i *
        Real.log (siteMass (model x).sizeFn 3 i / siteMass (model y).sizeFn 3 i) : ℝ) : EReal) := by
  let P (b : Bool) := siteLaw (model b).sizeFn 3
  have prob (b : Bool) : IsProbabilityMeasure (P b) :=
    isProbabilityMeasure_siteLaw_of_pos (by decide) (lengths_pos b)
  have mass_pos (b : Bool) (i : Fin (3 - 1)) : 0 < siteMass (model b).sizeFn 3 i := by
    have ht : 0 < totalLength (model b).sizeFn 3 :=
      sum_pos' (fun j _ => (lengths_pos b j).le) ⟨i, mem_univ i, lengths_pos b i⟩
    exact div_pos (lengths_pos b i) ht
  have ac : P x ≪ P y := by
    intro s hs
    have empty : s = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hz : P y {i} = 0 := le_antisymm
        ((measure_mono (Set.singleton_subset_iff.mpr hi)).trans hs.le) bot_le
      exact (ENNReal.ofReal_pos.mpr (mass_pos y i)).ne' ((siteLaw_singleton _ _ i).symm.trans hz)
    simp [empty]
  have eval (b : Bool) (i : Fin (3 - 1)) : (P b).real {i} = siteMass (model b).sizeFn 3 i := by
    rw [measureReal_def, show P b {i} = _ from siteLaw_singleton _ _ i,
      ENNReal.toReal_ofReal (mass_pos b i).le]
  change (klDiv (P x) (P y)).toEReal = _
  rw [← EReal.coe_ennreal_toReal (klDiv_ne_top ac Integrable.of_finite),
    toReal_klDiv_eq_sum ac (by simp)]
  simp only [eval]

/-- On the two nonconstant size histories, the forward and reverse divergences are the two
ordered log sums given by their normalized singleton and doubleton lengths. -/
theorem two_tail_directed_kl :
    siteDivergence η ζ 3 = ((5/8 * Real.log (30/29) + 3/8 * Real.log (18/19) : ℝ) : EReal) ∧
    siteDivergence ζ η 3 = ((29/48 * Real.log (29/30) + 19/48 * Real.log (19/18) : ℝ) : EReal) := by
  obtain ⟨p,q,r,s⟩ := masses
  constructor
  · rw [divergence_three false true]
    change ((∑ i : Fin 2, siteMass η 3 i * Real.log (siteMass η 3 i / siteMass ζ 3 i) : ℝ) :
      EReal) = _
    rw [Fin.sum_univ_two, p, q, r, s]
    norm_num
  · rw [divergence_three true false]
    change ((∑ i : Fin 2, siteMass ζ 3 i * Real.log (siteMass ζ 3 i / siteMass η 3 i) : ℝ) :
      EReal) = _
    rw [Fin.sum_univ_two, p, q, r, s]
    norm_num

/-- The forward divergence is strictly smaller than the reverse for these histories.
Multiplying the log-sum difference by 48 reduces its sign to a rational power comparison. -/
theorem two_tail_direction_lt : siteDivergence η ζ 3 < siteDivergence ζ η 3 := by
  rw [two_tail_directed_kl.1, two_tail_directed_kl.2, EReal.coe_lt_coe_iff]
  have h : Real.log ((30 / 29 : ℝ) ^ 59) < Real.log ((19 / 18 : ℝ) ^ 37) := by
    apply Real.strictMonoOn_log (by norm_num [Set.mem_Ioi]) (by norm_num [Set.mem_Ioi])
    norm_num
  rw [Real.log_pow, Real.log_pow] at h
  have inv₁ : Real.log (29/30) = -Real.log (30/29) := by
    rw [← Real.log_inv]; norm_num
  have inv₂ : Real.log (18/19) = -Real.log (19/18) := by
    rw [← Real.log_inv]; norm_num
  rw [inv₁, inv₂]
  linarith

/-- The first reference tree has expected total length `9/2`, the second `6`. The positive
increment `3/2` divided by the first is `1/3` rather than `1/4`. -/
theorem two_tail_relative_length : relativeFirstWaitLength η ζ 3 = 1 / 3 := by
  obtain ⟨a,b,c,d⟩ := waits_values
  norm_num [relativeFirstWaitLength, totals.1, pairSum, treeWeight, classWeight, Fin.sum_univ_succ,
    sfsKernel, blockCountingRightEigen, blockCountingLeftEigen, Matrix.of_apply, Nat.choose,
    Nat.ascFactorial, Nat.descFactorial, Nat.factorial, a,b,c,d]

end DomainsTest.Biology.PopulationGenetics.Coalescent.SFSDivergenceDirection
