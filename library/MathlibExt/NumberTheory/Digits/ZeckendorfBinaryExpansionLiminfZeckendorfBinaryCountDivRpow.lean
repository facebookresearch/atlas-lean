/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.Digits.BinaryFundamentalSequence
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryRank
public import MathlibExt.NumberTheory.Digits.ZeckendorfBlockCountRecurrence
public import MathlibExt.NumberTheory.Digits.ZeckendorfFundamentalSequence
public import MathlibExt.NumberTheory.Digits.ZeckendorfMaxBlockScaling
public import MathlibExt.NumberTheory.Digits.ZeckendorfPeriodicBlocks
public import MathlibExt.NumberTheory.Digits.ZeckendorfProperBlockCount
public import MathlibExt.NumberTheory.Digits.ZeckendorfProperBlockLex
public import MathlibExt.NumberTheory.Digits.ZeckendorfSubcollection
public import MathlibExt.NumberTheory.Digits.ZeckendorfClosureUnitReduction
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionZeckendorfCollectionSubsetIff
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionLimsupZeckendorfBinaryCountDivRpow
public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsPrefixEqOfLStarNear

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Bitwise

/-!
# Liminf of the count of binary expansions without adjacent ones

In `liminf_zeckendorfBinaryCount_div_rpow`, the binary rank formula and subadditivity of
the normalizing power give a lower bound. The cutoffs at powers of two attain the limit.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open scoped goldenRatio

private noncomputable abbrev gamma : ℝ := Real.logb 2 φ

private theorem gamma_pos : 0 < gamma :=
  Real.logb_pos (by norm_num) Real.one_lt_goldenRatio

private theorem gamma_lt_one : gamma < 1 := by
  rw [gamma, Real.logb_lt_iff_lt_rpow (by norm_num) Real.goldenRatio_pos]
  simpa using Real.goldenRatio_lt_two

private theorem two_pow_rpow (k : ℕ) : ((2 : ℝ) ^ k) ^ gamma = φ ^ k := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) Real.goldenRatio_pos]

private noncomputable abbrev limitConstant : ℝ := φ ^ 2 / Real.sqrt 5

private theorem sqrt_five_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

private theorem limitConstant_eq : limitConstant = (3 * φ + 1) / 5 := by
  change φ ^ 2 / Real.sqrt 5 = _
  rw [Real.goldenRatio_sq, Real.goldenRatio]
  field_simp [sqrt_five_pos.ne']
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private noncomputable def count (x : ℝ) : ℕ :=
  {n : ℕ | (n : ℝ) < x ∧ n &&& (n >>> 1) = 0}.ncard

private noncomputable def normalizedCount (x : ℝ) : ℝ := (count x : ℝ) / x ^ gamma

private theorem count_at_nat (m : ℕ) :
    count m = ((Finset.range m).filter (fun n => n &&& (n >>> 1) = 0)).card := by
  unfold count
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp

private theorem count_at_support (s : Finset ℕ) (hs : ∀ i ∈ s, i + 1 ∉ s) :
    count ((∑ i ∈ s, (2 : ℕ) ^ i : ℕ) : ℝ) = ∑ i ∈ s, Nat.fib (i + 2) := by
  rw [count_at_nat]
  have hfilter : s.filter (fun i => i + 1 ∈ s) = ∅ := Finset.filter_eq_empty_iff.mpr hs
  simpa [hfilter] using card_zeckendorfBinary_lt_sum_two_pow s

private theorem count_at_two_pow (k : ℕ) : count ((2 : ℝ) ^ k) = Nat.fib (k + 2) := by
  have h := count_at_support {k} (by simp)
  simpa using h

private theorem two_pow_admissible (k : ℕ) : (2 ^ k : ℕ) &&& (2 ^ k >>> 1) = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro i
  rw [Nat.testBit_land, Nat.testBit_shiftRight, Nat.add_comm 1 i, Nat.testBit_two_pow,
    Nat.testBit_two_pow]
  by_cases hi : k = i
  · simp [hi]
  · simp [hi]

private theorem two_pow_tendsto :
    Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ k) Filter.atTop Filter.atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

-- The least admissible integer at or above the cutoff gives the same strict count.
private theorem exists_admissible_cutoff (x : ℝ) :
    ∃ m : ℕ, x ≤ m ∧ m &&& (m >>> 1) = 0 ∧ count x = count m := by
  classical
  obtain ⟨k, hk⟩ := (two_pow_tendsto.eventually (Filter.eventually_ge_atTop x)).exists
  have hex : ∃ m : ℕ, x ≤ m ∧ m &&& (m >>> 1) = 0 :=
    ⟨2 ^ k, by exact_mod_cast hk, two_pow_admissible k⟩
  obtain ⟨hm, hb⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hm, hb, ?_⟩
  unfold count
  congr 1
  ext n
  change ((n : ℝ) < x ∧ _) ↔ ((n : ℝ) < (Nat.find hex : ℝ) ∧ _)
  refine ⟨fun hn => ⟨hn.1.trans_le hm, hn.2⟩, fun hn => ⟨?_, hn.2⟩⟩
  exact lt_of_not_ge fun h => Nat.find_min hex (by exact_mod_cast hn.1) ⟨h, hn.2⟩

private theorem count_at_admissible {m : ℕ} (hm : m &&& (m >>> 1) = 0) :
    count m = ∑ i ∈ m.bitIndices.toFinset, Nat.fib (i + 2) := by
  have hg : ∀ i ∈ m.bitIndices.toFinset, i + 1 ∉ m.bitIndices.toFinset := by
    intro i hi hj
    simp only [List.mem_toFinset, Nat.mem_bitIndices] at hi hj
    have h := congrArg (fun n : ℕ => n.testBit i) hm
    simp [Nat.testBit_shiftRight, Nat.add_comm, hi, hj] at h
  have h := count_at_support _ hg
  rwa [Finset.sum_toFinset_bitIndices_two_pow] at h

private theorem rpow_sum_le_sum_rpow (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ gamma ≤ ∑ i ∈ s, f i ^ gamma := by
  let total := ∑ i ∈ s, f i
  have htotal : 0 ≤ total := Finset.sum_nonneg fun i _ => hf i
  rcases htotal.eq_or_lt with hzero | hpos
  · rw [show (∑ i ∈ s, f i) = 0 from hzero.symm, Real.zero_rpow gamma_pos.ne']
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _
  · have h : 1 ≤ (∑ i ∈ s, f i ^ gamma) / total ^ gamma := by
      rw [Finset.sum_div]
      calc
        1 = ∑ i ∈ s, f i / total := by
          rw [← Finset.sum_div, div_self hpos.ne']
        _ ≤ _ := Finset.sum_le_sum fun i hi => by
          rw [← Real.div_rpow (hf i) htotal]
          exact Real.self_le_rpow_of_le_one (div_nonneg (hf i) htotal)
            ((div_le_one hpos).mpr (Finset.single_le_sum (fun j _ => hf j) hi)) gamma_lt_one.le
    simpa only [one_mul] using (le_div_iff₀ (Real.rpow_pos_of_pos hpos gamma)).mp h

private theorem abs_goldenConj_lt_one : |ψ| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩

private noncomputable abbrev binetError : ℝ := (1 - |ψ|)⁻¹ / Real.sqrt 5

private theorem fibonacci_sum_lower (s : Finset ℕ) :
    limitConstant * (∑ i ∈ s, φ ^ i) - binetError ≤
      ∑ i ∈ s, (Nat.fib (i + 2) : ℝ) := by
  have hgeom := hasSum_geometric_of_abs_lt_one
    (by simpa only [abs_abs] using abs_goldenConj_lt_one : |(|ψ| : ℝ)| < 1)
  have hsum : ∑ i ∈ s, |ψ| ^ i ≤ (1 - |ψ|)⁻¹ := by
    rw [← hgeom.tsum_eq]
    exact hgeom.summable.sum_le_tsum s (fun i _ => pow_nonneg (abs_nonneg _) i)
  calc
    _ ≤ limitConstant * (∑ i ∈ s, φ ^ i) - (∑ i ∈ s, |ψ| ^ i) / Real.sqrt 5 :=
      sub_le_sub_left (div_le_div_of_nonneg_right hsum sqrt_five_pos.le) _
    _ = ∑ i ∈ s, (limitConstant * φ ^ i - |ψ| ^ i / Real.sqrt 5) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      have hconj : ψ ^ (i + 2) ≤ |ψ| ^ i := calc
        _ ≤ |ψ ^ (i + 2)| := le_abs_self _
        _ = |ψ| ^ (i + 2) := abs_pow _ _
        _ ≤ _ := pow_le_pow_of_le_one (abs_nonneg _) abs_goldenConj_lt_one.le (by omega)
      rw [Real.coe_fib_eq, pow_add φ, sub_div, mul_comm (φ ^ i), mul_div_assoc (φ ^ 2)]
      convert sub_le_sub_left (div_le_div_of_nonneg_right hconj sqrt_five_pos.le)
        (limitConstant * φ ^ i) using 1
      ring

private theorem count_lower (x : ℝ) (hx : 0 < x) :
    limitConstant * x ^ gamma - binetError ≤ (count x : ℝ) := by
  obtain ⟨m, hxm, hm, hc⟩ := exists_admissible_cutoff x
  have hsum : ∑ i ∈ m.bitIndices.toFinset, (2 : ℝ) ^ i = (m : ℝ) := by
    exact_mod_cast Finset.sum_toFinset_bitIndices_two_pow m
  have hpow := rpow_sum_le_sum_rpow m.bitIndices.toFinset (fun i => (2 : ℝ) ^ i)
    (fun _ => by positivity)
  simp_rw [hsum, two_pow_rpow] at hpow
  have hle := (Real.rpow_le_rpow hx.le hxm gamma_pos.le).trans hpow
  rw [hc, count_at_admissible hm, Nat.cast_sum]
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hle (by positivity)) _).trans
    (fibonacci_sum_lower _)

private theorem normalizedCount_bdd :
    Filter.atTop.IsBoundedUnder (· ≥ ·) normalizedCount :=
  Filter.isBoundedUnder_of_eventually_ge (a := 0) <|
    (Filter.eventually_gt_atTop (0 : ℝ)).mono fun x hx =>
      div_nonneg (Nat.cast_nonneg (count x)) (Real.rpow_nonneg hx.le _)

private theorem limitConstant_le_liminf
    (hcb : Filter.atTop.IsCoboundedUnder (· ≥ ·) normalizedCount) :
    limitConstant ≤ Filter.liminf normalizedCount Filter.atTop := by
  have hsmall : Filter.Tendsto (fun x : ℝ => binetError / x ^ gamma) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop gamma_pos)
  have henv : Filter.Tendsto (fun x : ℝ => limitConstant - binetError / x ^ gamma)
      Filter.atTop (nhds limitConstant) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hsmall
  have hle : ∀ᶠ x : ℝ in Filter.atTop,
      limitConstant - binetError / x ^ gamma ≤ normalizedCount x := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    have hd := Real.rpow_pos_of_pos hx gamma
    rw [← mul_div_cancel_right₀ limitConstant hd.ne', ← sub_div]
    exact div_le_div_of_nonneg_right (count_lower x hx) hd.le
  rw [← henv.liminf_eq]
  exact Filter.liminf_le_liminf hle henv.isBoundedUnder_ge hcb

private theorem normalizedCount_two_pow_tendsto :
    Filter.Tendsto (fun k : ℕ => normalizedCount ((2 : ℝ) ^ k)) Filter.atTop
      (nhds limitConstant) := by
  have hratio : |ψ / φ| < 1 := by
    rw [abs_div, abs_of_pos Real.goldenRatio_pos, div_lt_one Real.goldenRatio_pos]
    exact abs_goldenConj_lt_one.trans Real.one_lt_goldenRatio
  have heq (k : ℕ) : normalizedCount ((2 : ℝ) ^ k) =
      (φ ^ 2 - ψ ^ 2 * (ψ / φ) ^ k) / Real.sqrt 5 := by
    rw [normalizedCount, count_at_two_pow, two_pow_rpow, Real.coe_fib_eq,
      pow_add φ, pow_add ψ, div_pow ψ φ k]
    have hpow : φ ^ k ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
    generalize φ ^ k = a at hpow ⊢
    generalize ψ ^ k = b
    generalize φ ^ 2 = c
    generalize ψ ^ 2 = d
    field_simp [hpow, sqrt_five_pos.ne']
  simp_rw [heq]
  have hzero := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hratio
  simpa only [mul_zero, sub_zero] using
    (tendsto_const_nhds.sub (hzero.const_mul (ψ ^ 2))).div_const (Real.sqrt 5)

private theorem count_liminf : Filter.liminf normalizedCount Filter.atTop = limitConstant := by
  have hcb : (Filter.map (fun k : ℕ => (2 : ℝ) ^ k) Filter.atTop).IsCoboundedUnder
      (· ≥ ·) normalizedCount := normalizedCount_two_pow_tendsto.isCoboundedUnder_ge
  refine le_antisymm ?_ (limitConstant_le_liminf (Filter.IsCobounded.mono
    (Filter.map_mono two_pow_tendsto) hcb))
  rw [← normalizedCount_two_pow_tendsto.liminf_eq]
  exact two_pow_tendsto.liminf_le_liminf_comp hcb normalizedCount_bdd

end Helpers

/-- **Liminf of the count of binary expansions without adjacent ones.** For real $x$ let $z(x)$
be the number of natural numbers $n < x$ (including $0$) whose binary expansion has no two
adjacent $1$s, let $\varphi$ be the golden ratio and let $\gamma = \log_2 \varphi$. Then
$\liminf_{x \to \infty} z(x) / x^{\gamma} = (3\varphi + 1) / 5$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 1, Equation (1) (`integers-2025-A25-thm-1`; arXiv:2308.12872v1, Section 1). -/
public theorem liminf_zeckendorfBinaryCount_div_rpow :
    Filter.liminf (fun x : ℝ =>
      ({n : ℕ | (n : ℝ) < x ∧ n &&& (n >>> 1) = 0}.ncard : ℝ) /
        x ^ Real.logb 2 Real.goldenRatio) Filter.atTop =
      (3 * Real.goldenRatio + 1) / 5
    := by
  change Filter.liminf normalizedCount Filter.atTop = _
  rw [count_liminf, limitConstant_eq]

end

end MetaMathlibExt
