/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.NumberTheory.InitialRepetitionsC3
public import MathlibExt.NumberTheory.InitialRepetitionsC8
public import MathlibExt.NumberTheory.InitialRepetitionsC8Prime
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import MathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct
import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import MathlibExt.NumberTheory.SquaresModTwoPow

/-!
# Parity results and Andrews dissections for partitions with initial repetitions

This module proves the remaining theorems from John Greene and James A. Sellers,
*Extending Recent Parity Results of Nyirenda and Mugwangwavari for Partitions with Initial
Repetitions*, INTEGERS 25 (2025), Article A32.
-/

namespace MetaMathlibExt

@[expose] public section

/-! ### Theorem 1: `card_initialRepetitions_eq_card_not_dvd_eq_card_count_le` -/

private lemma multiset_sum_eq_sum_Icc {n : ℕ} (p : Nat.Partition n) :
    ∑ a ∈ Finset.Icc 1 n, a * p.parts.count a = n := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := by
    intro a ha
    rw [Multiset.mem_toFinset] at ha
    exact Finset.mem_Icc.mpr ⟨p.parts_pos ha, p.le_of_mem_parts ha⟩
  rw [← Finset.sum_subset hsub]
  · calc ∑ a ∈ p.parts.toFinset, a * p.parts.count a
        = ∑ a ∈ p.parts.toFinset, p.parts.count a * a :=
          Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = p.parts.sum := by
          simp_rw [← smul_eq_mul]
          exact (Finset.sum_multiset_count p.parts).symm
      _ = n := p.parts_sum
  · intro a _ ha
    rw [Multiset.mem_toFinset] at ha
    simp [Multiset.count_eq_zero.mpr ha]

private lemma count_sum_replicate (s : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (∑ a ∈ s, Multiset.replicate (f a) a).count x = if x ∈ s then f x else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    rw [Finset.sum_cons, Multiset.count_add, Multiset.count_replicate, ih]
    by_cases hxb : b = x
    · subst hxb
      simp [hb]
    · simp [hxb, Ne.symm hxb]

private lemma sum_sum_replicate (s : Finset ℕ) (f : ℕ → ℕ) :
    (∑ a ∈ s, Multiset.replicate (f a) a).sum = ∑ a ∈ s, a * f a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    rw [Finset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm,
      Finset.sum_cons, ih]

/-! ### Definition of `initialRepetitionsC2` and small values -/

/-- **The partition function $c_2$ of Nyirenda and Mugwangwavari.** For an integer $n \ge 0$,
$c_2(n)$ is the number of partitions of $n$ for which there is an integer $j$ with
$1 \le j \le n$ such that $j$ appears exactly $j$ times, every part other than $j$ is at least
$2j + 1$, and every even part that is at least $2j + 2$ appears only once.

Odd parts that are at least $2j + 1$ may appear any number of times.

Source: John Greene and James A. Sellers, *Extending Recent Parity Results of Nyirenda and
Mugwangwavari for Partitions with Initial Repetitions*, INTEGERS 25 (2025), Article A32,
Section 3 (definition of `c₂`, from Nyirenda and Mugwangwavari). -/
public def initialRepetitionsC2 (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter fun p =>
    ∃ j ∈ Finset.Icc 1 n, p.parts.count j = j ∧ (∀ a ∈ p.parts, a = j ∨ 2 * j + 1 ≤ a) ∧
      ∀ a ∈ p.parts, Even a → 2 * j + 2 ≤ a → p.parts.count a = 1).card

/-- **Small values of the partition functions $c_2$, $c_3$, $c_8$ and $c_8'$.** We have
$c_2(0) = 0$, $c_2(1) = 1$, $c_3(1) = 1$, $c_8(0) = c_8(1) = 1$, $c_8'(0) = 1$ and $c_8'(1) = 0$.

Source: John Greene and James A. Sellers, *Extending Recent Parity Results of Nyirenda and
Mugwangwavari for Partitions with Initial Repetitions*, INTEGERS 25 (2025), Article A32,
Sections 3 and 4 (definitions of `c₂`, `c₃`, `c₈`, `c₈'`). -/
public theorem initialRepetitions_values_zero_one :
    initialRepetitionsC2 0 = 0 ∧ initialRepetitionsC2 1 = 1 ∧ initialRepetitionsC3 1 = 1 ∧
      initialRepetitionsC8 0 = 1 ∧ initialRepetitionsC8 1 = 1 ∧
      initialRepetitionsC8Prime 0 = 1 ∧ initialRepetitionsC8Prime 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [initialRepetitionsC2, initialRepetitionsC3, initialRepetitionsC8,
      initialRepetitionsC8Prime, Finset.univ_unique, Finset.filter_singleton]
  all_goals decide

/-! ### Analytic q-series toolkit (Euler identities, `ψ(q)`, and `O(q^{N+1})` bridge) -/

private noncomputable def qPochFinC (q : ℂ) (m : ℕ) : ℂ :=
  ∏ i ∈ Finset.range m, (1 - q ^ (i + 1))

private lemma qPochFinC_zero (q : ℂ) : qPochFinC q 0 = 1 := by simp [qPochFinC]

private lemma qPochFinC_succ (q : ℂ) (m : ℕ) :
    qPochFinC q (m + 1) = qPochFinC q m * (1 - q ^ (m + 1)) := by
  simp [qPochFinC, Finset.prod_range_succ]

private lemma qPochFinC_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) : qPochFinC q m ≠ 0 := by
  unfold qPochFinC
  rw [Finset.prod_ne_zero_iff]
  intro i _ h0
  have h1 : q ^ (i + 1) = 1 := sub_eq_zero.mp h0 |>.symm
  have hnorm : ‖q ^ (i + 1)‖ = 1 := by rw [h1, norm_one]
  rw [norm_pow] at hnorm
  have hlt : ‖q‖ ^ (i + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero i)
  linarith

private lemma one_sub_sum_le_prod_one_sub {s : Finset ℕ} {f : ℕ → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have hsum0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hmul := mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr ha1)
    nlinarith

private lemma exists_pos_le_norm_qPochFinC {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, c ≤ ‖qPochFinC q m‖ := by
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  have h1mr : 0 < 1 - r := sub_pos.mpr hq
  -- Choose `M` large enough so `r^(M+1) / (1 - r) ≤ 1 / 2`.
  have htend : Filter.Tendsto (fun M : ℕ => r ^ (M + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hq).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend ((1 - r) / 2) (by positivity)
  have hM' : r ^ (M + 1) ≤ (1 - r) / 2 := by
    have := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr0 _)] at this
    exact this.le
  let c₀ : ℝ := ∏ i ∈ Finset.range M, (1 - r ^ (i + 1))
  have hc₀ : 0 < c₀ := Finset.prod_pos fun i _ =>
    sub_pos.mpr (pow_lt_one₀ hr0 hq (Nat.succ_ne_zero i))
  refine ⟨c₀ / 2, by positivity, fun m => ?_⟩
  have hnorm : ∏ i ∈ Finset.range m, (1 - r ^ (i + 1)) ≤ ‖qPochFinC q m‖ := by
    unfold qPochFinC
    rw [norm_prod]
    gcongr with i _
    · exact fun i _ => sub_nonneg.mpr (pow_le_one₀ hr0 hq.le)
    · have := norm_sub_norm_le (1 : ℂ) (q ^ (i + 1))
      rw [norm_one, norm_pow] at this
      exact this
  refine le_trans ?_ hnorm
  by_cases hm : m ≤ M
  · have hge : c₀ ≤ ∏ i ∈ Finset.range m, (1 - r ^ (i + 1)) := by
      have hsub : Finset.range m ⊆ Finset.range M := Finset.range_mono hm
      have hsplit : c₀ = (∏ i ∈ Finset.range m, (1 - r ^ (i + 1))) *
          ∏ i ∈ Finset.range M \ Finset.range m, (1 - r ^ (i + 1)) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
      rw [hsplit]
      have hle1 : ∏ i ∈ Finset.range M \ Finset.range m, (1 - r ^ (i + 1)) ≤ 1 := by
        calc ∏ i ∈ Finset.range M \ Finset.range m, (1 - r ^ (i + 1))
            ≤ ∏ _i ∈ Finset.range M \ Finset.range m, (1 : ℝ) := by
              gcongr with i _
              · exact fun i _ => sub_nonneg.mpr (pow_le_one₀ hr0 hq.le)
              · exact sub_le_self 1 (pow_nonneg hr0 _)
          _ = 1 := by simp
      have hnn : 0 ≤ ∏ i ∈ Finset.range m, (1 - r ^ (i + 1)) :=
        Finset.prod_nonneg fun i _ => sub_nonneg.mpr (pow_le_one₀ hr0 hq.le)
      nlinarith
    linarith
  · push Not at hm
    have hsplit : ∏ i ∈ Finset.range m, (1 - r ^ (i + 1)) =
        c₀ * ∏ i ∈ Finset.Ico M m, (1 - r ^ (i + 1)) := by
      have hu : Finset.range m = Finset.range M ∪ Finset.Ico M m := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range M) (Finset.Ico M m) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hu, Finset.prod_union hd]
    rw [hsplit]
    have htail : (1 : ℝ) / 2 ≤ ∏ i ∈ Finset.Ico M m, (1 - r ^ (i + 1)) := by
      have h1 := one_sub_sum_le_prod_one_sub (s := Finset.Ico M m) (f := fun i => r ^ (i + 1))
        (fun i _ => pow_nonneg hr0 _) (fun i _ => pow_le_one₀ hr0 hq.le)
      have hsum : ∑ i ∈ Finset.Ico M m, r ^ (i + 1) ≤ r ^ (M + 1) / (1 - r) := by
        have hre : ∑ i ∈ Finset.Ico M m, r ^ (i + 1) =
            r ^ (M + 1) * ∑ t ∈ Finset.range (m - M), r ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun i hi => i - M)
            (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega))
            (fun i1 h1 i2 h2 heq => by
              have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
            (fun t ht => ⟨M + t, Finset.mem_Ico.mpr ⟨by omega, by
              have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
            (fun i hi => by
              have := Finset.mem_Ico.mp hi
              rw [← pow_add, show M + 1 + (i - M) = i + 1 by omega])
        rw [hre, geom_sum_eq (ne_of_lt hq), div_eq_mul_inv]
        have hle : (r ^ (m - M) - 1) / (r - 1) ≤ (1 - r)⁻¹ := by
          rw [← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
          have h1m : 1 - r ^ (m - M) ≤ 1 := sub_le_self 1 (pow_nonneg hr0 _)
          exact mul_le_of_le_one_left (inv_nonneg.mpr h1mr.le) h1m
        exact mul_le_mul_of_nonneg_left hle (pow_nonneg hr0 _)
      have hhalf : r ^ (M + 1) / (1 - r) ≤ 1 / 2 := by
        rw [div_le_iff₀ h1mr]; linarith
      linarith
    nlinarith

private lemma qPochhammerInf_succ (a q : ℂ) (hq : ‖q‖ < 1) :
    QPochhammer.qPochhammerInf a q hq = (1 - a) * QPochhammer.qPochhammerInf (a * q) q hq := by
  have h1 := (QPochhammer.hasProd_qPochhammerInf a q hq).tendsto_prod_nat.comp
    (Filter.tendsto_add_atTop_nat 1)
  have h2 := ((QPochhammer.hasProd_qPochhammerInf (a * q) q hq).tendsto_prod_nat).const_mul (1 - a)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [Finset.prod_range_succ', mul_comm]
  simp [pow_succ', mul_assoc]

private lemma qPochhammerInf_mul_fin (a q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    (∏ i ∈ Finset.range m, (1 - a * q ^ i)) * QPochhammer.qPochhammerInf (a * q ^ m) q hq =
      QPochhammer.qPochhammerInf a q hq := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_assoc, pow_succ, ← mul_assoc a,
      ← qPochhammerInf_succ (a * q ^ m) q hq, ih]

private lemma euler_one_mul (q z : ℂ) (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    QPochhammer.qPochhammerInf z q hq * (∑' m : ℕ, z ^ m / qPochFinC q m) = 1 := by
  obtain ⟨c, hc, hcb⟩ := exists_pos_le_norm_qPochFinC hq
  have hsum : ∀ w : ℂ, ‖w‖ < 1 → Summable (fun m : ℕ => w ^ m / qPochFinC q m) := by
    intro w hw
    refine Summable.of_norm_bounded (g := fun m : ℕ => ‖w‖ ^ m / c)
      ((summable_geometric_of_lt_one (norm_nonneg w) hw).div_const c) fun m => ?_
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg w) m) hc (hcb m)
  let F (w : ℂ) : ℂ := ∑' m : ℕ, w ^ m / qPochFinC q m
  have hstep : ∀ w : ℂ, ‖w‖ < 1 → (1 - w) * F w = F (w * q) := by
    intro w hw
    have hwq : ‖w * q‖ < 1 := by
      rw [norm_mul]
      calc ‖w‖ * ‖q‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hq.le (norm_nonneg w)
        _ < 1 := by linarith
    have hdiff : F w - F (w * q) = w * F w := by
      dsimp only [F]
      rw [← (hsum w hw).tsum_sub (hsum (w * q) hwq)]
      have h0 : w ^ 0 / qPochFinC q 0 - (w * q) ^ 0 / qPochFinC q 0 = 0 := by simp
      have hterm : ∀ m : ℕ, w ^ (m + 1) / qPochFinC q (m + 1) -
          (w * q) ^ (m + 1) / qPochFinC q (m + 1) = w * (w ^ m / qPochFinC q m) := by
        intro m
        have hne1 : 1 - q ^ (m + 1) ≠ 0 := by
          intro h1
          have hnorm : ‖q ^ (m + 1)‖ = 1 := by rw [← sub_eq_zero.mp h1, norm_one]
          rw [norm_pow] at hnorm
          have hlt := pow_lt_one₀ (norm_nonneg q) hq (by omega : m + 1 ≠ 0)
          linarith
        have hne2 : qPochFinC q m ≠ 0 := qPochFinC_ne_zero hq m
        rw [qPochFinC_succ, mul_pow]
        field_simp [hne1, hne2]
        rw [pow_succ']
      rw [((hsum w hw).sub (hsum (w * q) hwq)).tsum_eq_zero_add, h0, zero_add]
      simp_rw [hterm, tsum_mul_left]
    linear_combination hdiff
  have hind : ∀ N : ℕ, (∏ i ∈ Finset.range N, (1 - z * q ^ i)) * F z = F (z * q ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range N, _) _, mul_assoc, ih]
      have hzq : ‖z * q ^ N‖ < 1 := by
        rw [norm_mul, norm_pow]
        calc ‖z‖ * ‖q‖ ^ N ≤ ‖z‖ * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg z)
          _ < 1 := by linarith
      rw [hstep (z * q ^ N) hzq, pow_succ, ← mul_assoc]
  have hLHS : Filter.Tendsto (fun N : ℕ => (∏ i ∈ Finset.range N, (1 - z * q ^ i)) * F z)
      Filter.atTop (nhds (QPochhammer.qPochhammerInf z q hq * F z)) :=
    ((QPochhammer.hasProd_qPochhammerInf z q hq).tendsto_prod_nat).mul_const (F z)
  have hRHS : Filter.Tendsto (fun N : ℕ => F (z * q ^ N)) Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hqN : Filter.Tendsto (fun N : ℕ => ‖z‖ * ‖q‖ ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul ‖z‖
    have hδ : 0 < min (1 / 2) (ε * c / 2) := by positivity
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hqN (min (1 / 2) (ε * c / 2)) hδ
    refine ⟨N₀, fun N hN => ?_⟩
    have hsmall := hN₀ N hN
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg z) (pow_nonneg (norm_nonneg q) N))] at hsmall
    have hzq1 : ‖z * q ^ N‖ < 1 / 2 := by
      rw [norm_mul, norm_pow]; exact lt_of_lt_of_le hsmall (min_le_left _ _)
    have hzq2 : ‖z * q ^ N‖ < ε * c / 2 := by
      rw [norm_mul, norm_pow]; exact lt_of_lt_of_le hsmall (min_le_right _ _)
    have hzq : ‖z * q ^ N‖ < 1 := by linarith
    rw [dist_eq_norm]
    have hsplit : F (z * q ^ N) - 1 =
        ∑' k : ℕ, (z * q ^ N) ^ (k + 1) / qPochFinC q (k + 1) := by
      dsimp only [F]
      rw [(hsum (z * q ^ N) hzq).tsum_eq_zero_add]
      simp [qPochFinC_zero]
    rw [hsplit]
    have hbd : ‖∑' k : ℕ, (z * q ^ N) ^ (k + 1) / qPochFinC q (k + 1)‖ ≤
        ∑' k : ℕ, ‖z * q ^ N‖ ^ (k + 1) / c := by
      have hs : Summable (fun k : ℕ => ‖z * q ^ N‖ ^ (k + 1) / c) := by
        have := (summable_geometric_of_lt_one (norm_nonneg (z * q ^ N)) hzq).mul_left ‖z * q ^ N‖
        simpa [pow_succ'] using this.div_const c
      have hterm_le : ∀ k : ℕ,
          ‖(z * q ^ N) ^ (k + 1) / qPochFinC q (k + 1)‖ ≤ ‖z * q ^ N‖ ^ (k + 1) / c := fun k => by
        rw [norm_div, norm_pow]
        exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) hc (hcb _)
      have hsn : Summable (fun k : ℕ => ‖(z * q ^ N) ^ (k + 1) / qPochFinC q (k + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hs
      exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm_le hs)
    have hgeom : ∑' k : ℕ, ‖z * q ^ N‖ ^ (k + 1) / c =
        ‖z * q ^ N‖ / (c * (1 - ‖z * q ^ N‖)) := by
      simp_rw [pow_succ', mul_div_assoc, tsum_mul_left, tsum_div_const,
        tsum_geometric_of_lt_one (norm_nonneg _) hzq]
      field_simp [hc.ne', (sub_pos.mpr hzq).ne']
    rw [hgeom] at hbd
    have hden : c / 2 ≤ c * (1 - ‖z * q ^ N‖) := by nlinarith
    calc ‖∑' k : ℕ, (z * q ^ N) ^ (k + 1) / qPochFinC q (k + 1)‖
        ≤ ‖z * q ^ N‖ / (c * (1 - ‖z * q ^ N‖)) := hbd
      _ ≤ ‖z * q ^ N‖ / (c / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
      _ < (ε * c / 2) / (c / 2) := div_lt_div_of_pos_right hzq2 (by positivity)
      _ = ε := by field_simp [hc.ne']
  exact tendsto_nhds_unique hLHS (by simpa [hind] using hRHS)

private lemma qPochhammerInf_ne_zero_of_norm_lt_one {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) :
    QPochhammer.qPochhammerInf a q hq ≠ 0 :=
  left_ne_zero_of_mul_eq_one (euler_one_mul q a hq ha)

private lemma qPochhammerInf_ne_zero {a q : ℂ} (hq : ‖q‖ < 1) (hne : ∀ n : ℕ, 1 - a * q ^ n ≠ 0) :
    QPochhammer.qPochhammerInf a q hq ≠ 0 := by
  have htend : Filter.Tendsto (fun N : ℕ => ‖a‖ * ‖q‖ ^ N) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul ‖a‖
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  have haN : ‖a * q ^ N‖ < 1 := by
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg a) (pow_nonneg (norm_nonneg q) N))] at this
    rwa [norm_mul, norm_pow]
  rw [← qPochhammerInf_mul_fin a q hq N]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hne i)
    (qPochhammerInf_ne_zero_of_norm_lt_one hq haN)

private lemma euler_one (q z : ℂ) (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    ∑' m : ℕ, z ^ m / qPochFinC q m = (QPochhammer.qPochhammerInf z q hq)⁻¹ := by
  have hne := qPochhammerInf_ne_zero_of_norm_lt_one hq hz
  exact eq_inv_of_mul_eq_one_right (euler_one_mul q z hq hz)

private lemma euler_two (q z : ℂ) (hq : ‖q‖ < 1) :
    ∑' j : ℕ, (-1 : ℂ) ^ j * q ^ (j * (j - 1) / 2) * z ^ j / qPochFinC q j =
      QPochhammer.qPochhammerInf z q hq := by
  obtain ⟨c, hc, hcb⟩ := exists_pos_le_norm_qPochFinC hq
  have hsum : ∀ w : ℂ, Summable (fun j : ℕ =>
      (-1 : ℂ) ^ j * q ^ (j * (j - 1) / 2) * w ^ j / qPochFinC q j) := by
    intro w
    by_cases hw0 : ‖w‖ = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
      have hj0 : j ≠ 0 := by simpa using hj
      rw [norm_eq_zero.mp hw0, zero_pow hj0, mul_zero, zero_div]
    · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      have htend : Filter.Tendsto (fun j : ℕ => ‖q‖ ^ j) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend ((2 * ‖w‖)⁻¹) (by positivity)
      have hM' : ∀ j : ℕ, M ≤ j → ‖q‖ ^ j * ‖w‖ ≤ 1 / 2 := by
        intro j hj
        have := hM j hj
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg q) j)] at this
        have hle : ‖q‖ ^ j ≤ (2 * ‖w‖)⁻¹ := this.le
        calc ‖q‖ ^ j * ‖w‖ ≤ (2 * ‖w‖)⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_right hle hwpos.le
          _ = 1 / 2 := by field_simp [hwpos.ne']
      -- Bound for `j ≥ 2 * M + 2`: `j*(j-1)/2 ≥ M*j`, so `‖q‖^(j*(j-1)/2) * ‖w‖^j ≤ (1/2)^j`.
      rw [← summable_nat_add_iff (2 * M + 2)]
      refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / 2 : ℝ) ^ (k + (2 * M + 2)) / c)
        (((summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
          (add_left_injective (2 * M + 2))).div_const c) fun k => ?_
      set j := k + (2 * M + 2)
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
      refine div_le_div₀ (by positivity) ?_ hc (hcb j)
      have hexp : M * j ≤ j * (j - 1) / 2 := by
        have : 2 * M ≤ j - 1 := by omega
        have h1 : 2 * (M * j) ≤ j * (j - 1) := by nlinarith
        omega
      calc ‖q‖ ^ (j * (j - 1) / 2) * ‖w‖ ^ j
          ≤ ‖q‖ ^ (M * j) * ‖w‖ ^ j :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp)
              (pow_nonneg (norm_nonneg w) j)
        _ = (‖q‖ ^ M * ‖w‖) ^ j := by rw [mul_pow, pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) (hM' M le_rfl) j
  let G (w : ℂ) : ℂ := ∑' j : ℕ, (-1 : ℂ) ^ j * q ^ (j * (j - 1) / 2) * w ^ j / qPochFinC q j
  have hstep : ∀ w : ℂ, G w = (1 - w) * G (w * q) := by
    intro w
    have hdiff : G w - G (w * q) = -w * G (w * q) := by
      dsimp only [G]
      rw [← (hsum w).tsum_sub (hsum (w * q))]
      have h0 : (-1 : ℂ) ^ 0 * q ^ (0 * (0 - 1) / 2) * w ^ 0 / qPochFinC q 0 -
          (-1 : ℂ) ^ 0 * q ^ (0 * (0 - 1) / 2) * (w * q) ^ 0 / qPochFinC q 0 = 0 := by simp
      have hterm : ∀ k : ℕ,
          (-1 : ℂ) ^ (k + 1) * q ^ ((k + 1) * k / 2) * w ^ (k + 1) / qPochFinC q (k + 1) -
          (-1 : ℂ) ^ (k + 1) * q ^ ((k + 1) * k / 2) * (w * q) ^ (k + 1) / qPochFinC q (k + 1) =
          -w * ((-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * (w * q) ^ k / qPochFinC q k) := by
        intro k
        have hexp : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
          cases k with
          | zero => simp
          | succ m =>
            have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
            rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        rw [qPochFinC_succ, pow_succ, pow_succ', mul_pow, mul_pow, hexp, pow_add]
        have hne1 : 1 - q ^ (k + 1) ≠ 0 := by
          intro h1
          have hnorm : ‖q ^ (k + 1)‖ = 1 := by rw [← sub_eq_zero.mp h1, norm_one]
          rw [norm_pow] at hnorm
          have hlt := pow_lt_one₀ (norm_nonneg q) hq (by omega : k + 1 ≠ 0)
          linarith
        have hne2 : qPochFinC q k ≠ 0 := qPochFinC_ne_zero hq k
        field_simp [hne1, hne2]; ring
      rw [((hsum w).sub (hsum (w * q))).tsum_eq_zero_add, h0, zero_add]
      simp only [Nat.add_sub_cancel]
      simp_rw [hterm, tsum_mul_left]
    linear_combination hdiff
  have hind : ∀ N : ℕ, G z = (∏ i ∈ Finset.range N, (1 - z * q ^ i)) * G (z * q ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, mul_assoc, pow_succ, ← mul_assoc z, ← hstep (z * q ^ N), ih]
  have hG1 : Filter.Tendsto (fun N : ℕ => G (z * q ^ N)) Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hqN : Filter.Tendsto (fun N : ℕ => ‖z‖ * ‖q‖ ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul ‖z‖
    have hδ : 0 < min (1 / 2) (ε * c / 2) := by positivity
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hqN (min (1 / 2) (ε * c / 2)) hδ
    refine ⟨N₀, fun N hN => ?_⟩
    have hsmall := hN₀ N hN
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg z) (pow_nonneg (norm_nonneg q) N))] at hsmall
    have hzq1 : ‖z * q ^ N‖ < 1 / 2 := by
      rw [norm_mul, norm_pow]; exact lt_of_lt_of_le hsmall (min_le_left _ _)
    have hzq2 : ‖z * q ^ N‖ < ε * c / 2 := by
      rw [norm_mul, norm_pow]; exact lt_of_lt_of_le hsmall (min_le_right _ _)
    have hzq : ‖z * q ^ N‖ < 1 := by linarith
    rw [dist_eq_norm]
    have hsplit : G (z * q ^ N) - 1 =
        ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * q ^ ((k + 1) * k / 2) * (z * q ^ N) ^ (k + 1) /
          qPochFinC q (k + 1) := by
      dsimp only [G]
      rw [(hsum (z * q ^ N)).tsum_eq_zero_add]
      simp [qPochFinC_zero]
    rw [hsplit]
    have hbd : ‖∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * q ^ ((k + 1) * k / 2) * (z * q ^ N) ^ (k + 1) /
          qPochFinC q (k + 1)‖ ≤ ∑' k : ℕ, ‖z * q ^ N‖ ^ (k + 1) / c := by
      have hs : Summable (fun k : ℕ => ‖z * q ^ N‖ ^ (k + 1) / c) := by
        have := (summable_geometric_of_lt_one (norm_nonneg (z * q ^ N)) hzq).mul_left ‖z * q ^ N‖
        simpa [pow_succ'] using this.div_const c
      have hterm_le : ∀ k : ℕ,
          ‖(-1 : ℂ) ^ (k + 1) * q ^ ((k + 1) * k / 2) * (z * q ^ N) ^ (k + 1) /
            qPochFinC q (k + 1)‖ ≤ ‖z * q ^ N‖ ^ (k + 1) / c := fun k => by
        rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_one,
          one_pow, one_mul]
        have hqle1 : ‖q‖ ^ ((k + 1) * k / 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        calc ‖q‖ ^ ((k + 1) * k / 2) * ‖z * q ^ N‖ ^ (k + 1) / ‖qPochFinC q (k + 1)‖
            ≤ 1 * ‖z * q ^ N‖ ^ (k + 1) / c :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right hqle1 (pow_nonneg (norm_nonneg _) _)) hc (hcb _)
          _ = ‖z * q ^ N‖ ^ (k + 1) / c := by rw [one_mul]
      have hsn : Summable (fun k : ℕ =>
          ‖(-1 : ℂ) ^ (k + 1) * q ^ ((k + 1) * k / 2) * (z * q ^ N) ^ (k + 1) /
            qPochFinC q (k + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hs
      exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm_le hs)
    have hgeom : ∑' k : ℕ, ‖z * q ^ N‖ ^ (k + 1) / c =
        ‖z * q ^ N‖ / (c * (1 - ‖z * q ^ N‖)) := by
      simp_rw [pow_succ', mul_div_assoc, tsum_mul_left, tsum_div_const,
        tsum_geometric_of_lt_one (norm_nonneg _) hzq]
      field_simp [hc.ne', (sub_pos.mpr hzq).ne']
    rw [hgeom] at hbd
    have hden : c / 2 ≤ c * (1 - ‖z * q ^ N‖) := by nlinarith
    calc ‖∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * q ^ ((k + 1) * k / 2) * (z * q ^ N) ^ (k + 1) /
          qPochFinC q (k + 1)‖
        ≤ ‖z * q ^ N‖ / (c * (1 - ‖z * q ^ N‖)) := hbd
      _ ≤ ‖z * q ^ N‖ / (c / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
      _ < (ε * c / 2) / (c / 2) := div_lt_div_of_pos_right hzq2 (by positivity)
      _ = ε := by field_simp [hc.ne']
  have hRHS := ((QPochhammer.hasProd_qPochhammerInf z q hq).tendsto_prod_nat).mul hG1
  rw [mul_one] at hRHS
  have hLHS : Filter.Tendsto
      (fun N : ℕ => (∏ i ∈ Finset.range N, (1 - z * q ^ i)) * G (z * q ^ N))
      Filter.atTop (nhds (G z)) := by
    simpa only [← hind] using tendsto_const_nhds (x := G z)
  exact tendsto_nhds_unique hLHS hRHS

private lemma qPochhammerInf_split_two (a q : ℂ) (hq : ‖q‖ < 1) :
    QPochhammer.qPochhammerInf a q hq =
      QPochhammer.qPochhammerInf a (q ^ 2)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) *
      QPochhammer.qPochhammerInf (a * q) (q ^ 2)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) := by
  have h := QPochhammer.qPochhammerInfRaw_split a q hq 2
  simpa [QPochhammer.qPochhammerInf, Fin.prod_univ_two] using h

private lemma qPochhammerInf_mul_neg (a q : ℂ) (hq : ‖q‖ < 1) :
    QPochhammer.qPochhammerInf a q hq * QPochhammer.qPochhammerInf (-a) q hq =
      QPochhammer.qPochhammerInf (a ^ 2) (q ^ 2)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) := by
  have hp1 := QPochhammer.hasProd_qPochhammerInf a q hq
  have hp2 := QPochhammer.hasProd_qPochhammerInf (-a) q hq
  have hp3 := QPochhammer.hasProd_qPochhammerInf (a ^ 2) (q ^ 2)
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero)
  refine (hp1.mul hp2).unique (hp3.congr_fun fun n => ?_)
  ring

private lemma euler_odd_distinct (q : ℂ) (hq : ‖q‖ < 1) :
    QPochhammer.qPochhammerInf (-q) q hq *
      QPochhammer.qPochhammerInf q (q ^ 2)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) = 1 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h1 := qPochhammerInf_mul_neg q q hq
  have h2 := qPochhammerInf_split_two q q hq
  have hne1 : QPochhammer.qPochhammerInf q q hq ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne2 : QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hmul : QPochhammer.qPochhammerInf q q hq * QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 *
      (QPochhammer.qPochhammerInf (-q) q hq * QPochhammer.qPochhammerInf q (q ^ 2) hq2) =
      QPochhammer.qPochhammerInf q q hq * QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 * 1 := by
    calc QPochhammer.qPochhammerInf q q hq * QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 *
          (QPochhammer.qPochhammerInf (-q) q hq * QPochhammer.qPochhammerInf q (q ^ 2) hq2)
        = (QPochhammer.qPochhammerInf q q hq * QPochhammer.qPochhammerInf (-q) q hq) *
          (QPochhammer.qPochhammerInf q (q ^ 2) hq2 *
            QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2) := by ring
      _ = QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 *
          QPochhammer.qPochhammerInf q q hq := by
            rw [h1]; congr 1
            simpa [sq] using h2.symm
      _ = QPochhammer.qPochhammerInf q q hq *
          QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 * 1 := by ring
  exact mul_left_cancel₀ (mul_ne_zero hne1 hne2) hmul

private lemma psi_eq_tsum (q : ℂ) (hq : ‖q‖ < 1) :
    QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) /
      QPochhammer.qPochhammerInf q (q ^ 2)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) =
      ∑' t : ℕ, q ^ (t * (t + 1) / 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  by_cases hq0 : q = 0
  · subst hq0
    have hsum : ∑' t : ℕ, (0 : ℂ) ^ (t * (t + 1) / 2) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro t ht
        have hpos : 0 < t * (t + 1) / 2 := by
          cases t with
          | zero => contradiction
          | succ m =>
            have : 2 ≤ (m + 1) * (m + 1 + 1) := by nlinarith
            omega
        exact zero_pow (by omega)
    simp [QPochhammer.qPochhammerInf_zero_left, hsum]
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq q (by decide : 0 < 2)
    have hx_ne : x ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hx; exact hq0 hx.symm
    have hx_norm : ‖x‖ < 1 := by
      have hsq : ‖x‖ ^ 2 < 1 := by rw [← norm_pow, hx]; exact hq
      nlinarith [norm_nonneg x]
    have hjtp := MetaMathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct.jacobi_triple_product
      x x hx_ne hx_norm
    -- LHS of JTP = 2 * ∑' t : ℕ, q^(t*(t+1)/2)
    have hsum_tri : Summable (fun t : ℕ => q ^ (t * (t + 1) / 2)) := by
      refine Summable.of_norm_bounded (g := fun t : ℕ => ‖q‖ ^ t)
        (summable_geometric_of_lt_one (norm_nonneg q) hq) fun t => ?_
      rw [norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by
        cases t with
        | zero => simp
        | succ m =>
          have : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by nlinarith
          omega)
    have hLHS : ∑' n : ℤ, x ^ n * x ^ (n * n).toNat = 2 * ∑' t : ℕ, q ^ (t * (t + 1) / 2) := by
      have hterm_pos : ∀ t : ℕ, x ^ (t : ℤ) * x ^ ((t : ℤ) * t).toNat = q ^ (t * (t + 1) / 2) := by
        intro t
        rw [zpow_natCast, ← pow_add,
          show ((t : ℤ) * t).toNat = t * t by exact_mod_cast Int.toNat_natCast (t * t)]
        rw [← hx, ← pow_mul]
        congr 1
        have heven : 2 ∣ t * (t + 1) := Nat.even_mul_succ_self t |>.two_dvd
        have hmul := Nat.mul_div_cancel' heven
        linarith
      have hterm_neg : ∀ t : ℕ,
          x ^ (-((t : ℤ) + 1)) * x ^ ((-((t : ℤ) + 1)) * (-((t : ℤ) + 1))).toNat =
            q ^ (t * (t + 1) / 2) := by
        intro t
        have hsqn : ((-((t : ℤ) + 1)) * (-((t : ℤ) + 1))).toNat = (t + 1) * (t + 1) := by
          have : (-((t : ℤ) + 1)) * (-((t : ℤ) + 1)) = (((t + 1) * (t + 1) : ℕ) : ℤ) := by
            push_cast; ring
          rw [this, Int.toNat_natCast]
        rw [hsqn, show (-((t : ℤ) + 1)) = -((t + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hx_ne), ← hx, ← pow_mul,
          ← pow_add]
        congr 1
        have heven : 2 ∣ t * (t + 1) := Nat.even_mul_succ_self t |>.two_dvd
        have hmul := Nat.mul_div_cancel' heven
        linarith
      let tf (n : ℤ) : ℂ := x ^ n * x ^ (n * n).toNat
      have h1 : HasSum (fun t : ℕ => tf (t : ℤ))
          (∑' t : ℕ, q ^ (t * (t + 1) / 2)) := by
        simpa only [tf, hterm_pos] using hsum_tri.hasSum
      have h2 : HasSum (fun t : ℕ => tf (-((t : ℤ) + 1)))
          (∑' t : ℕ, q ^ (t * (t + 1) / 2)) := by
        simpa only [tf, hterm_neg] using hsum_tri.hasSum
      change ∑' n : ℤ, tf n = _
      rw [(HasSum.of_nat_of_neg_add_one (f := tf) h1 h2).tsum_eq]
      ring
    -- RHS of JTP = 2 * (q^2; q^2)_∞ / (q; q^2)_∞
    have hRHS : (∏' n : ℕ, (1 - x ^ (2 * n + 2)) * (1 + x * x ^ (2 * n + 1)) *
        (1 + x⁻¹ * x ^ (2 * n + 1))) =
        2 * (QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 /
          QPochhammer.qPochhammerInf q (q ^ 2) hq2) := by
      have hp1 := QPochhammer.hasProd_qPochhammerInf q q hq
      have hp2 := QPochhammer.hasProd_qPochhammerInf (-q) q hq
      have hp3 := QPochhammer.hasProd_qPochhammerInf (-1) q hq
      have hp123 : HasProd (fun n : ℕ => (1 - x ^ (2 * n + 2)) * (1 + x * x ^ (2 * n + 1)) *
          (1 + x⁻¹ * x ^ (2 * n + 1)))
          (QPochhammer.qPochhammerInf q q hq * QPochhammer.qPochhammerInf (-q) q hq *
            QPochhammer.qPochhammerInf (-1) q hq) := by
        refine ((hp1.mul hp2).mul hp3).congr_fun fun n => ?_
        have hx2n : x ^ (2 * n) = q ^ n := by rw [pow_mul, hx]
        have hx2n2 : x ^ (2 * n + 2) = q * q ^ n := by rw [pow_add, hx2n, hx, mul_comm]
        have hx2n1 : x * x ^ (2 * n + 1) = q * q ^ n := by
          rw [← pow_succ', show 2 * n + 1 + 1 = 2 * n + 2 by omega, hx2n2]
        have hxinv : x⁻¹ * x ^ (2 * n + 1) = q ^ n := by
          rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hx_ne, one_mul, hx2n]
        rw [hx2n2, hx2n1, hxinv]
        ring
      rw [hp123.tprod_eq, qPochhammerInf_succ (-1) q hq, neg_one_mul, qPochhammerInf_mul_neg q q hq]
      have hodd := euler_odd_distinct q hq
      have hne : QPochhammer.qPochhammerInf q (q ^ 2) hq2 ≠ 0 :=
        qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
      have hinv : QPochhammer.qPochhammerInf (-q) q hq =
          (QPochhammer.qPochhammerInf q (q ^ 2) hq2)⁻¹ := by
        rw [mul_comm] at hodd
        exact eq_inv_of_mul_eq_one_right hodd
      rw [hinv]
      field_simp [hne]; ring
    rw [hLHS, hRHS] at hjtp
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hjtp.2.2.symm

private lemma poly_eq_of_isBigO_pow {N : ℕ} (a b : ℕ → ℂ)
    (h : ∃ C : ℝ, ∃ r : ℝ, 0 < r ∧ ∀ q : ℂ, ‖q‖ < r →
      ‖(∑ n ∈ Finset.range (N + 1), a n * q ^ n) -
        (∑ n ∈ Finset.range (N + 1), b n * q ^ n)‖ ≤ C * ‖q‖ ^ (N + 1)) :
    ∀ n ≤ N, a n = b n := by
  obtain ⟨C, r, hr, hbd⟩ := h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hdiff : ∀ q : ℂ, ‖q‖ < r →
        ‖∑ m ∈ Finset.Ico n (N + 1), (a m - b m) * q ^ m‖ ≤ C * ‖q‖ ^ (N + 1) := by
      intro q hq
      have heq : (∑ m ∈ Finset.range (N + 1), a m * q ^ m) -
          (∑ m ∈ Finset.range (N + 1), b m * q ^ m) =
          ∑ m ∈ Finset.Ico n (N + 1), (a m - b m) * q ^ m := by
        rw [← Finset.sum_sub_distrib]
        have hu : Finset.range (N + 1) = Finset.range n ∪ Finset.Ico n (N + 1) := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hd : Disjoint (Finset.range n) (Finset.Ico n (N + 1)) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hu, Finset.sum_union hd]
        have h0 : ∑ m ∈ Finset.range n, (a m * q ^ m - b m * q ^ m) = 0 :=
          Finset.sum_eq_zero fun m hm => by
            have hmn : m < n := Finset.mem_range.mp hm
            rw [ih m hmn (by omega), sub_self]
        rw [h0, zero_add]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [← heq]
      exact hbd q hq
    -- Evaluate at `q = min r 1 / (k + 2)` and send `k → ∞`.
    let r' : ℝ := min r 1
    have hr'_pos : 0 < r' := lt_min hr zero_lt_one
    have hr'_le_r : r' ≤ r := min_le_left r 1
    have hr'_le_one : r' ≤ 1 := min_le_right r 1
    let B : ℝ := ∑ m ∈ Finset.Ico (n + 1) (N + 1), ‖a m - b m‖
    have hstep : ∀ k : ℕ, ‖a n - b n‖ ≤ (B + max C 0) * (r' / (k + 2)) := by
      intro k
      set t : ℝ := r' / (k + 2)
      have ht_pos : 0 < t := by positivity
      have ht_lt_r' : t < r' := by
        dsimp only [t]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < k + 2)]
        nlinarith
      have ht_lt : t < r := lt_of_lt_of_le ht_lt_r' hr'_le_r
      have ht_le_one : t ≤ 1 := ht_lt_r'.le.trans hr'_le_one
      have ht_norm : ‖(t : ℂ)‖ < r := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; exact ht_lt
      have h1 := hdiff (t : ℂ) ht_norm
      rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at h1
      have hsplit : Finset.Ico n (N + 1) = insert n (Finset.Ico (n + 1) (N + 1)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)] at h1
      have hfac : (a n - b n) * (t : ℂ) ^ n +
          ∑ m ∈ Finset.Ico (n + 1) (N + 1), (a m - b m) * (t : ℂ) ^ m =
          (t : ℂ) ^ n * ((a n - b n) +
            ∑ m ∈ Finset.Ico (n + 1) (N + 1), (a m - b m) * (t : ℂ) ^ (m - n)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hmn : n ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
          rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hmn]
      rw [hfac, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at h1
      have hdiv : ‖(a n - b n) +
          ∑ m ∈ Finset.Ico (n + 1) (N + 1), (a m - b m) * (t : ℂ) ^ (m - n)‖ ≤
          C * t ^ (N + 1 - n) := by
        have hpow : t ^ (N + 1) = t ^ n * t ^ (N + 1 - n) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow] at h1
        have htn : 0 < t ^ n := pow_pos ht_pos n
        nlinarith
      have htri : ‖a n - b n‖ ≤
          ‖(a n - b n) + ∑ m ∈ Finset.Ico (n + 1) (N + 1), (a m - b m) * (t : ℂ) ^ (m - n)‖ +
          ‖∑ m ∈ Finset.Ico (n + 1) (N + 1), (a m - b m) * (t : ℂ) ^ (m - n)‖ := by
        simpa using norm_sub_le ((a n - b n) +
          ∑ m ∈ Finset.Ico (n + 1) (N + 1), (a m - b m) * (t : ℂ) ^ (m - n))
          (∑ m ∈ Finset.Ico (n + 1) (N + 1), (a m - b m) * (t : ℂ) ^ (m - n))
      have htail : ‖∑ m ∈ Finset.Ico (n + 1) (N + 1), (a m - b m) * (t : ℂ) ^ (m - n)‖ ≤
          B * t := by
        calc ‖∑ m ∈ Finset.Ico (n + 1) (N + 1), (a m - b m) * (t : ℂ) ^ (m - n)‖
            ≤ ∑ m ∈ Finset.Ico (n + 1) (N + 1), ‖(a m - b m) * (t : ℂ) ^ (m - n)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.Ico (n + 1) (N + 1), ‖a m - b m‖ * t := by
              refine Finset.sum_le_sum fun m hm => ?_
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
              have hge1 : 1 ≤ m - n := by have := (Finset.mem_Ico.mp hm).1; omega
              have htp : t ^ (m - n) ≤ t := by
                simpa using pow_le_pow_of_le_one ht_pos.le ht_le_one hge1
              exact mul_le_mul_of_nonneg_left htp (norm_nonneg _)
          _ = B * t := by rw [Finset.sum_mul]
      have hCbd : C * t ^ (N + 1 - n) ≤ max C 0 * t := by
        have htp : t ^ (N + 1 - n) ≤ t := by
          simpa using pow_le_pow_of_le_one ht_pos.le ht_le_one (by omega : 1 ≤ N + 1 - n)
        calc C * t ^ (N + 1 - n) ≤ max C 0 * t ^ (N + 1 - n) :=
              mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg ht_pos.le _)
          _ ≤ max C 0 * t := mul_le_mul_of_nonneg_left htp (le_max_right C 0)
      linarith
    have h0 : ‖a n - b n‖ ≤ 0 := by
      have htend : Filter.Tendsto (fun k : ℕ => (B + max C 0) * (r' / (k + 2)))
          Filter.atTop (nhds 0) := by
        have hinv : Filter.Tendsto (fun k : ℕ => r' / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have := tendsto_const_nhds (x := r').div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
          simpa using this
        simpa using hinv.const_mul (B + max C 0)
      exact ge_of_tendsto htend (Filter.Eventually.of_forall hstep)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

private lemma c2_analytic_identity (q : ℂ) (hq : ‖q‖ < 1) :
    ∑' j : ℕ, (-1 : ℂ) ^ j * q ^ (j ^ 2) *
        QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) /
        QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) =
      ∑' k : ℤ, q ^ (4 * k ^ 2 + k).toNat := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  obtain ⟨c2, hc2, hc2b⟩ := exists_pos_le_norm_qPochFinC hq2
  -- Rewrite each `j`-term using `qPochhammerInf_mul_fin` and `euler_one`.
  have hterm_j : ∀ j : ℕ,
      (-1 : ℂ) ^ j * q ^ (j ^ 2) *
          QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2 /
          QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2 =
        QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 *
          ∑' m : ℕ, ((-1 : ℂ) ^ j * q ^ (j ^ 2) / qPochFinC (q ^ 2) j) *
            ((q ^ (2 * j + 1)) ^ m / qPochFinC (q ^ 2) m) := by
    intro j
    have hfin := qPochhammerInf_mul_fin (q ^ 2) (q ^ 2) hq2 j
    have hprod_eq : ∏ i ∈ Finset.range j, (1 - q ^ 2 * (q ^ 2) ^ i) = qPochFinC (q ^ 2) j := by
      unfold qPochFinC
      exact Finset.prod_congr rfl fun i _ => by rw [← pow_succ']
    have hexp_eq : q ^ 2 * (q ^ 2) ^ j = q ^ (2 * j + 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hprod_eq, hexp_eq] at hfin
    have hq2j1 : ‖q ^ (2 * j + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have he1 := euler_one (q ^ 2) (q ^ (2 * j + 1)) hq2 hq2j1
    rw [tsum_mul_left, he1, div_eq_mul_inv, ← hfin]
    have hne := qPochFinC_ne_zero hq2 j
    field_simp [hne]
  simp_rw [hterm_j]
  -- Swap `j` and `m` via `tsum_comm'`.
  let f (j m : ℕ) : ℂ :=
    ((-1 : ℂ) ^ j * q ^ (j ^ 2) / qPochFinC (q ^ 2) j) *
      ((q ^ (2 * j + 1)) ^ m / qPochFinC (q ^ 2) m)
  have hnorm_f : ∀ j m : ℕ, ‖f j m‖ ≤ (‖q‖ ^ j / c2) * (‖q‖ ^ m / c2) := by
    intro j m
    dsimp only [f]
    rw [norm_mul, norm_div, norm_div, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
    have h1 : ‖q‖ ^ (j ^ 2) / ‖qPochFinC (q ^ 2) j‖ ≤ ‖q‖ ^ j / c2 :=
      div_le_div₀ (pow_nonneg (norm_nonneg q) j)
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_self_pow two_ne_zero j)) hc2 (hc2b j)
    have h2 : (‖q‖ ^ (2 * j + 1)) ^ m / ‖qPochFinC (q ^ 2) m‖ ≤ ‖q‖ ^ m / c2 := by
      rw [← pow_mul]
      exact div_le_div₀ (pow_nonneg (norm_nonneg q) m)
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_left m (by omega)))
        hc2 (hc2b m)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hgeom_c2 : Summable (fun k : ℕ => ‖q‖ ^ k / c2) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).div_const c2
  have hsum_f : Summable (Function.uncurry f) := by
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => (‖q‖ ^ p.1 / c2) * (‖q‖ ^ p.2 / c2))
      (hgeom_c2.mul_of_nonneg hgeom_c2 (fun _ => by positivity) (fun _ => by positivity))
      fun ⟨j, m⟩ => hnorm_f j m
  have hswap : (∑' j : ℕ, QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 * ∑' m : ℕ, f j m) =
      QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 * ∑' m : ℕ, ∑' j : ℕ, f j m := by
    rw [tsum_mul_left, Summable.tsum_comm hsum_f]
  rw [hswap]
  -- Evaluate the inner `j`-sum via `euler_two`.
  have hinner : ∀ m : ℕ, ∑' j : ℕ, f j m =
      q ^ m * QPochhammer.qPochhammerInf (q ^ (2 * m + 1)) (q ^ 2) hq2 / qPochFinC (q ^ 2) m := by
    intro m
    have hre : ∀ j : ℕ, f j m =
        (q ^ m / qPochFinC (q ^ 2) m) *
          ((-1 : ℂ) ^ j * (q ^ 2) ^ (j * (j - 1) / 2) * (q ^ (2 * m + 1)) ^ j /
            qPochFinC (q ^ 2) j) := by
      intro j
      dsimp only [f]
      have hexp : 2 * (j * (j - 1) / 2) + (2 * m + 1) * j + m = j ^ 2 + (2 * j + 1) * m := by
        have heven : 2 ∣ j * (j - 1) := by
          cases j with
          | zero => simp
          | succ r =>
            rw [Nat.add_sub_cancel, mul_comm]
            exact (Nat.even_mul_succ_self r).two_dvd
        have hmul := Nat.mul_div_cancel' heven
        cases j with
        | zero => simp
        | succ r =>
          rw [Nat.add_sub_cancel] at hmul ⊢
          nlinarith
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      have hpow : q ^ (2 * (j * (j - 1) / 2)) * q ^ ((2 * m + 1) * j) * q ^ m =
          q ^ (j ^ 2) * q ^ ((2 * j + 1) * m) := by
        rw [← pow_add, ← pow_add, ← pow_add, hexp]
      calc (-1 : ℂ) ^ j * q ^ (j ^ 2) / qPochFinC (q ^ 2) j *
            (q ^ ((2 * j + 1) * m) / qPochFinC (q ^ 2) m)
          = (-1 : ℂ) ^ j * (q ^ (j ^ 2) * q ^ ((2 * j + 1) * m)) /
            (qPochFinC (q ^ 2) j * qPochFinC (q ^ 2) m) := by ring
        _ = (-1 : ℂ) ^ j * (q ^ (2 * (j * (j - 1) / 2)) * q ^ ((2 * m + 1) * j) * q ^ m) /
            (qPochFinC (q ^ 2) j * qPochFinC (q ^ 2) m) := by rw [hpow]
        _ = q ^ m / qPochFinC (q ^ 2) m *
            ((-1 : ℂ) ^ j * q ^ (2 * (j * (j - 1) / 2)) * q ^ ((2 * m + 1) * j) /
              qPochFinC (q ^ 2) j) := by ring
    simp_rw [hre, tsum_mul_left, euler_two (q ^ 2) (q ^ (2 * m + 1)) hq2]
    ring
  -- Simplify `QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) * ∑' m, (q^(2m+1); q^2)_∞ / (q^2; q^2)_m`
  -- to `QPochhammer.qPochhammerInf q q * ∑' m, q ^ m / qPochFinC q (2 * m)`.
  have hmid : QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 *
      ∑' m : ℕ, (q ^ m * QPochhammer.qPochhammerInf (q ^ (2 * m + 1)) (q ^ 2) hq2 /
        qPochFinC (q ^ 2) m) =
      QPochhammer.qPochhammerInf q q hq * ∑' m : ℕ, q ^ m / qPochFinC q (2 * m) := by
    have hsplit_q : QPochhammer.qPochhammerInf q q hq =
        QPochhammer.qPochhammerInf q (q ^ 2) hq2 *
          QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 := by
      simpa [sq] using qPochhammerInf_split_two q q hq
    have hm_eq : ∀ m : ℕ,
        q ^ m * QPochhammer.qPochhammerInf (q ^ (2 * m + 1)) (q ^ 2) hq2 / qPochFinC (q ^ 2) m =
          QPochhammer.qPochhammerInf q (q ^ 2) hq2 * (q ^ m / qPochFinC q (2 * m)) := by
      intro m
      have hfin := qPochhammerInf_mul_fin q (q ^ 2) hq2 m
      have hexp : q * (q ^ 2) ^ m = q ^ (2 * m + 1) := by
        rw [← pow_mul, ← pow_succ']
      rw [hexp] at hfin
      have hprod_2m : qPochFinC q (2 * m) =
          qPochFinC (q ^ 2) m * ∏ i ∈ Finset.range m, (1 - q * (q ^ 2) ^ i) := by
        clear hfin hexp
        induction m with
        | zero => simp [qPochFinC]
        | succ m ih =>
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, qPochFinC_succ, qPochFinC_succ, ih,
            qPochFinC_succ, Finset.prod_range_succ]
          have h1 : q ^ (2 * m + 1) = q * (q ^ 2) ^ m := by
            rw [← pow_mul, ← pow_succ']
          have h2 : q ^ (2 * m + 1 + 1) = (q ^ 2) ^ (m + 1) := by
            rw [← pow_mul]; ring
          rw [h1, h2]; ring
      have hne1 : qPochFinC (q ^ 2) m ≠ 0 := qPochFinC_ne_zero hq2 m
      have hne2 : ∏ i ∈ Finset.range m, (1 - q * (q ^ 2) ^ i) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _ h0
        have h1 : q ^ (2 * i + 1) = 1 := by
          have : q * (q ^ 2) ^ i = 1 := (sub_eq_zero.mp h0).symm
          rwa [← pow_mul, ← pow_succ', show 2 * i + 1 = 2 * i + 1 by rfl] at this
        have hnorm : ‖q‖ ^ (2 * i + 1) = 1 := by rw [← norm_pow, h1, norm_one]
        have hlt := pow_lt_one₀ (norm_nonneg q) hq (by omega : 2 * i + 1 ≠ 0)
        linarith
      rw [hprod_2m, ← hfin]
      field_simp [hne1, hne2]
    simp_rw [hm_eq, tsum_mul_left, hsplit_q]
    ring
  simp_rw [hinner, hmid]
  -- Evaluate `(q; q)_∞ * ∑' m, q ^ m / (q; q)_{2m} = (ψ(x) + ψ(-x)) / 2 = ∑_{k ∈ ℤ} q^(4k^2+k)`.
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq q (by decide : 0 < 2)
  have hx_norm : ‖x‖ < 1 := by
    have hsq : ‖x‖ ^ 2 < 1 := by rw [← norm_pow, hx]; exact hq
    nlinarith [norm_nonneg x]
  have hnx_norm : ‖-x‖ < 1 := by rwa [norm_neg]
  obtain ⟨c, hc, hcb⟩ := exists_pos_le_norm_qPochFinC hq
  have hsum_x : Summable (fun n : ℕ => x ^ n / qPochFinC q n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖x‖ ^ n / c)
      ((summable_geometric_of_lt_one (norm_nonneg x) hx_norm).div_const c) fun n => ?_
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg x) n) hc (hcb n)
  have hsum_nx : Summable (fun n : ℕ => (-x) ^ n / qPochFinC q n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖x‖ ^ n / c)
      ((summable_geometric_of_lt_one (norm_nonneg x) hx_norm).div_const c) fun n => ?_
    rw [norm_div, norm_pow, norm_neg]
    exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg x) n) hc (hcb n)
  have heven_part : (∑' m : ℕ, q ^ m / qPochFinC q (2 * m)) =
      ((∑' n : ℕ, x ^ n / qPochFinC q n) + (∑' n : ℕ, (-x) ^ n / qPochFinC q n)) / 2 := by
    rw [← hsum_x.tsum_add hsum_nx]
    let u (n : ℕ) : ℂ := x ^ n / qPochFinC q n + (-x) ^ n / qPochFinC q n
    have hsu : Summable u := hsum_x.add hsum_nx
    have hev : ∀ m : ℕ, u (2 * m) = 2 * (q ^ m / qPochFinC q (2 * m)) := by
      intro m; dsimp only [u]
      rw [pow_mul, pow_mul, neg_sq, hx]; ring
    have hodd : ∀ m : ℕ, u (2 * m + 1) = 0 := by
      intro m; dsimp only [u]
      rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]; ring
    have hsum_ev : Summable (fun m : ℕ => u (2 * m)) :=
      hsu.comp_injective (fun a b h => by omega)
    have hsum_odd : Summable (fun m : ℕ => u (2 * m + 1)) :=
      hsu.comp_injective (fun a b h => by omega)
    change _ = (∑' n : ℕ, u n) / 2
    rw [← tsum_even_add_odd hsum_ev hsum_odd]
    simp_rw [hev, hodd, tsum_zero, add_zero, tsum_mul_left]
    ring
  rw [heven_part, euler_one q x hq hx_norm, euler_one q (-x) hq hnx_norm]
  have hpsi_x : QPochhammer.qPochhammerInf q q hq * (QPochhammer.qPochhammerInf x q hq)⁻¹ =
      ∑' t : ℕ, x ^ (t * (t + 1) / 2) := by
    rw [← div_eq_mul_inv]
    simpa only [hx] using psi_eq_tsum x hx_norm
  have hpsi_nx : QPochhammer.qPochhammerInf q q hq * (QPochhammer.qPochhammerInf (-x) q hq)⁻¹ =
      ∑' t : ℕ, (-x) ^ (t * (t + 1) / 2) := by
    rw [← div_eq_mul_inv]
    simpa only [neg_sq, hx] using psi_eq_tsum (-x) hnx_norm
  have hcomb : QPochhammer.qPochhammerInf q q hq *
      ((QPochhammer.qPochhammerInf x q hq)⁻¹ + (QPochhammer.qPochhammerInf (-x) q hq)⁻¹) / 2 =
      ((∑' t : ℕ, x ^ (t * (t + 1) / 2)) + (∑' t : ℕ, (-x) ^ (t * (t + 1) / 2))) / 2 := by
    rw [mul_add, hpsi_x, hpsi_nx]
  rw [← mul_div_assoc, hcomb]
  have hsum_tx : Summable (fun t : ℕ => x ^ (t * (t + 1) / 2)) := by
    refine Summable.of_norm_bounded (g := fun t : ℕ => ‖x‖ ^ t)
      (summable_geometric_of_lt_one (norm_nonneg x) hx_norm) fun t => ?_
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg x) hx_norm.le (by
      cases t with
      | zero => simp
      | succ m =>
        have : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by nlinarith
        omega)
  have hsum_tnx : Summable (fun t : ℕ => (-x) ^ (t * (t + 1) / 2)) := by
    refine Summable.of_norm_bounded (g := fun t : ℕ => ‖x‖ ^ t)
      (summable_geometric_of_lt_one (norm_nonneg x) hx_norm) fun t => ?_
    rw [norm_pow, norm_neg]
    exact pow_le_pow_of_le_one (norm_nonneg x) hx_norm.le (by
      cases t with
      | zero => simp
      | succ m =>
        have : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by nlinarith
        omega)
  rw [← hsum_tx.tsum_add hsum_tnx]
  -- Split `t` mod 4: `t = 4k` gives `2*(4k^2+k)`, `t = 4k+3` gives `2*(4(k+1)^2-(k+1))`,
  -- while `t = 4k+1` and `t = 4k+2` have odd triangular numbers and cancel!
  have hmod4 : ((∑' t : ℕ, (x ^ (t * (t + 1) / 2) + (-x) ^ (t * (t + 1) / 2))) / 2) =
      (∑' k : ℕ, q ^ (4 * k ^ 2 + k)) + ∑' k : ℕ, q ^ (4 * (k + 1) ^ 2 - (k + 1)) := by
    let g (t : ℕ) : ℂ := x ^ (t * (t + 1) / 2) + (-x) ^ (t * (t + 1) / 2)
    have hsg : Summable g := hsum_tx.add hsum_tnx
    let g0 (m : ℕ) : ℂ := g (2 * m)
    let g1 (m : ℕ) : ℂ := g (2 * m + 1)
    have hsg0 : Summable g0 := hsg.comp_injective (fun a b h => by omega)
    have hsg1 : Summable g1 := hsg.comp_injective (fun a b h => by omega)
    have hsplit1 := tsum_even_add_odd (f := g) hsg0 hsg1
    have hsplit0 := tsum_even_add_odd (f := g0)
      (hsg0.comp_injective (fun a b h => by omega))
      (hsg0.comp_injective (fun a b h => by omega))
    have hsplit2 := tsum_even_add_odd (f := g1)
      (hsg1.comp_injective (fun a b h => by omega))
      (hsg1.comp_injective (fun a b h => by omega))
    have h0 : ∀ k : ℕ, g0 (2 * k) = 2 * q ^ (4 * k ^ 2 + k) := by
      intro k
      have he : (2 * (2 * k)) * (2 * (2 * k) + 1) / 2 = 2 * (4 * k ^ 2 + k) := by
        have : (2 * (2 * k)) * (2 * (2 * k) + 1) = 2 * (2 * (4 * k ^ 2 + k)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      dsimp only [g0, g]
      rw [he, pow_mul, pow_mul, neg_sq, hx]; ring
    have h1 : ∀ k : ℕ, g0 (2 * k + 1) = 0 := by
      intro k
      have he : (2 * (2 * k + 1)) * (2 * (2 * k + 1) + 1) / 2 =
          2 * (4 * k ^ 2 + 5 * k + 1) + 1 := by
        have : (2 * (2 * k + 1)) * (2 * (2 * k + 1) + 1) =
            2 * (2 * (4 * k ^ 2 + 5 * k + 1) + 1) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      dsimp only [g0, g]
      rw [he, pow_succ x, pow_succ (-x), pow_mul, pow_mul, neg_sq]; ring
    have h2 : ∀ k : ℕ, g1 (2 * k) = 0 := by
      intro k
      have he : (2 * (2 * k) + 1) * (2 * (2 * k) + 1 + 1) / 2 =
          2 * (4 * k ^ 2 + 3 * k) + 1 := by
        have : (2 * (2 * k) + 1) * (2 * (2 * k) + 1 + 1) =
            2 * (2 * (4 * k ^ 2 + 3 * k) + 1) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      dsimp only [g1, g]
      rw [he, pow_succ x, pow_succ (-x), pow_mul, pow_mul, neg_sq]; ring
    have h3 : ∀ k : ℕ, g1 (2 * k + 1) = 2 * q ^ (4 * (k + 1) ^ 2 - (k + 1)) := by
      intro k
      have he : (2 * (2 * k + 1) + 1) * (2 * (2 * k + 1) + 1 + 1) / 2 =
          2 * (4 * (k + 1) ^ 2 - (k + 1)) := by
        have hsub : 4 * (k + 1) ^ 2 - (k + 1) = 4 * k ^ 2 + 7 * k + 3 := by
          have : 4 * (k + 1) ^ 2 = (4 * k ^ 2 + 7 * k + 3) + (k + 1) := by ring
          omega
        rw [hsub]
        have : (2 * (2 * k + 1) + 1) * (2 * (2 * k + 1) + 1 + 1) =
            2 * (2 * (4 * k ^ 2 + 7 * k + 3)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      dsimp only [g1, g]
      rw [he, pow_mul, pow_mul, neg_sq, hx]; ring
    change (∑' t : ℕ, g t) / 2 = _
    rw [← hsplit1, ← hsplit0, ← hsplit2]
    simp_rw [h0, h1, h2, h3, tsum_zero, add_zero, zero_add, tsum_mul_left]
    ring
  rw [hmod4]
  -- Match with `∑' k : ℤ, q ^ (4 * k ^ 2 + k).toNat`.
  have hsum_pos : Summable (fun k : ℕ => q ^ (4 * k ^ 2 + k)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => ‖q‖ ^ k)
      (summable_geometric_of_lt_one (norm_nonneg q) hq) fun k => ?_
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have hsum_neg : Summable (fun k : ℕ => q ^ (4 * (k + 1) ^ 2 - (k + 1))) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => ‖q‖ ^ k)
      (summable_geometric_of_lt_one (norm_nonneg q) hq) fun k => ?_
    rw [norm_pow]
    have hle : k ≤ 4 * (k + 1) ^ 2 - (k + 1) := by
      have : k + (k + 1) ≤ 4 * (k + 1) ^ 2 := by nlinarith
      omega
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle
  have htoNat_pos : ∀ k : ℕ, (4 * (k : ℤ) ^ 2 + k).toNat = 4 * k ^ 2 + k := fun k => by
    exact_mod_cast Int.toNat_natCast (4 * k ^ 2 + k)
  have htoNat_neg : ∀ k : ℕ, (4 * (-((k : ℤ) + 1)) ^ 2 + -((k : ℤ) + 1)).toNat =
      4 * (k + 1) ^ 2 - (k + 1) := by
    intro k
    have h1 : 4 * (-((k : ℤ) + 1)) ^ 2 + -((k : ℤ) + 1) =
        ((4 * (k + 1) ^ 2 - (k + 1) : ℕ) : ℤ) := by
      have hle : k + 1 ≤ 4 * (k + 1) ^ 2 := by nlinarith
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [h1, Int.toNat_natCast]
  let qf (k : ℤ) : ℂ := q ^ (4 * k ^ 2 + k).toNat
  have h1 : HasSum (fun k : ℕ => qf (k : ℤ))
      (∑' k : ℕ, q ^ (4 * k ^ 2 + k)) := by
    simpa only [qf, htoNat_pos] using hsum_pos.hasSum
  have h2 : HasSum (fun k : ℕ => qf (-((k : ℤ) + 1)))
      (∑' k : ℕ, q ^ (4 * (k + 1) ^ 2 - (k + 1))) := by
    simpa only [qf, htoNat_neg] using hsum_neg.hasSum
  exact (HasSum.of_nat_of_neg_add_one (f := qf) h1 h2).tsum_eq.symm

/-! ### Stage 2: Parity of `c₂(pn + r)` and `c₂(5n + 2)` -/

private lemma weierstrass_prod_ge (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (n : ℕ) :
    1 - ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 - x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hxn := hx n
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range n, (1 - x i) :=
      Finset.prod_nonneg fun i _ => by linarith [(hx i).2]
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range n, x i :=
      Finset.sum_nonneg fun i _ => (hx i).1
    nlinarith

private lemma norm_qPochFinC_ge_two_thirds {r : ℂ} (hr : ‖r‖ ≤ 1 / 4) (n : ℕ) :
    (2 : ℝ) / 3 ≤ ‖qPochFinC r n‖ := by
  have h1 : ∏ i ∈ Finset.range n, (1 - ((1 : ℝ) / 4) ^ (i + 1)) ≤ ‖qPochFinC r n‖ := by
    rw [qPochFinC, norm_prod]
    gcongr with i _
    · exact fun i _ => by
        have : ((1 : ℝ) / 4) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
    · have hpow : ‖r ^ (i + 1)‖ ≤ ((1 : ℝ) / 4) ^ (i + 1) := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg r) hr _
      have htri := norm_sub_norm_le (1 : ℂ) (r ^ (i + 1))
      rw [norm_one] at htri
      linarith
  have h2 : 1 - ∑ i ∈ Finset.range n, ((1 : ℝ) / 4) ^ (i + 1) ≤
      ∏ i ∈ Finset.range n, (1 - ((1 : ℝ) / 4) ^ (i + 1)) :=
    weierstrass_prod_ge (fun i => ((1 : ℝ) / 4) ^ (i + 1))
      (fun i => ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩) n
  have hsum : ∑ i ∈ Finset.range n, ((1 : ℝ) / 4) ^ (i + 1) ≤ 1 / 3 := by
    have hgeom : ∑ i ∈ Finset.range n, ((1 : ℝ) / 4) ^ (i + 1) =
        (1 / 4) * ∑ i ∈ Finset.range n, ((1 : ℝ) / 4) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']
    rw [hgeom, geom_sum_eq (by norm_num : (1 : ℝ) / 4 ≠ 1)]
    have hnn : 0 ≤ ((1 : ℝ) / 4) ^ n := pow_nonneg (by norm_num) n
    have heq : (1 : ℝ) / 4 * (((1 : ℝ) / 4) ^ n - 1) / (1 / 4 - 1) =
        (1 - ((1 : ℝ) / 4) ^ n) / 3 := by ring
    rw [← mul_div_assoc, heq]
    linarith
  linarith

private lemma norm_qPochhammerInf_sub_one_le {a r : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hr : ‖r‖ ≤ 1 / 4)
    (hr1 : ‖r‖ < 1) :
    ‖QPochhammer.qPochhammerInf a r hr1 - 1‖ ≤ 3 * ‖a‖ := by
  rw [← euler_two r a hr1]
  let f (n : ℕ) : ℂ := (-1) ^ n * r ^ (n * (n - 1) / 2) * a ^ n / qPochFinC r n
  have hbound : ∀ n : ℕ, ‖f n‖ ≤ (3 / 2) * ‖a‖ ^ n := by
    intro n
    dsimp only [f]
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, norm_pow]
    have hden : (2 : ℝ) / 3 ≤ ‖qPochFinC r n‖ := norm_qPochFinC_ge_two_thirds hr n
    have hpowr : ‖r‖ ^ (n * (n - 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg r) hr1.le
    calc ‖r‖ ^ (n * (n - 1) / 2) * ‖a‖ ^ n / ‖qPochFinC r n‖
        ≤ 1 * ‖a‖ ^ n / ((2 : ℝ) / 3) := by gcongr
      _ = (3 / 2) * ‖a‖ ^ n := by ring
  have hsf : Summable f :=
    Summable.of_norm_bounded (g := fun n => (3 / 2) * ‖a‖ ^ n)
      ((summable_geometric_of_lt_one (norm_nonneg a) (by linarith)).mul_left _) hbound
  have hf0 : f 0 = 1 := by simp [f, qPochFinC_zero]
  have htail : (∑' n : ℕ, f n) - 1 = ∑' n : ℕ, f (n + 1) := by
    rw [hsf.tsum_eq_zero_add, hf0, add_sub_cancel_left]
  change ‖(∑' n : ℕ, f n) - 1‖ ≤ 3 * ‖a‖
  rw [htail]
  have hsg : Summable (fun n : ℕ => (3 / 2) * ‖a‖ * ((1 : ℝ) / 2) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ‖∑' n : ℕ, f (n + 1)‖
      ≤ ∑' n : ℕ, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm (hsf.comp_injective Nat.succ_injective).norm
    _ ≤ ∑' n : ℕ, (3 / 2) * ‖a‖ * ((1 : ℝ) / 2) ^ n := by
        refine Summable.tsum_le_tsum (fun n => ?_)
          (hsf.comp_injective Nat.succ_injective).norm hsg
        calc ‖f (n + 1)‖
            ≤ (3 / 2) * ‖a‖ ^ (n + 1) := hbound (n + 1)
          _ = (3 / 2) * ‖a‖ * ‖a‖ ^ n := by rw [pow_succ']; ring
          _ ≤ (3 / 2) * ‖a‖ * ((1 : ℝ) / 2) ^ n := by gcongr
    _ = (3 / 2) * ‖a‖ * (1 - (1 : ℝ) / 2)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 3 * ‖a‖ := by ring

private lemma norm_qPochhammerInf_inv_sub_one_le {a r : ℂ} (ha : ‖a‖ ≤ 1 / 6) (hr : ‖r‖ ≤ 1 / 4)
    (hr1 : ‖r‖ < 1) :
    ‖(QPochhammer.qPochhammerInf a r hr1)⁻¹ - 1‖ ≤ 6 * ‖a‖ := by
  have h1 := norm_qPochhammerInf_sub_one_le (by linarith : ‖a‖ ≤ 1 / 2) hr hr1
  have hge : (1 : ℝ) / 2 ≤ ‖QPochhammer.qPochhammerInf a r hr1‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (1 - QPochhammer.qPochhammerInf a r hr1)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri
    linarith
  have hne : QPochhammer.qPochhammerInf a r hr1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hge; linarith
  have heq : (QPochhammer.qPochhammerInf a r hr1)⁻¹ - 1 =
      -(QPochhammer.qPochhammerInf a r hr1 - 1) / QPochhammer.qPochhammerInf a r hr1 := by
    field_simp [hne]; ring
  rw [heq, norm_div, norm_neg]
  calc ‖QPochhammer.qPochhammerInf a r hr1 - 1‖ / ‖QPochhammer.qPochhammerInf a r hr1‖
      ≤ (3 * ‖a‖) / ((1 : ℝ) / 2) := by gcongr
    _ = 6 * ‖a‖ := by ring

private noncomputable def c2PolyPos (N j : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ (j ^ 2) *
    (∏ i ∈ Finset.Ico j (N + 1), (1 + Polynomial.X ^ (2 * i + 2))) *
    (∏ i ∈ Finset.Ico j (N + 1),
      ∑ m ∈ Finset.range (N + 1), Polynomial.X ^ (m * (2 * i + 1)))

private noncomputable def c2PolyNeg (N j : ℕ) : Polynomial ℤ :=
  (-1 : Polynomial ℤ) ^ j * Polynomial.X ^ (j ^ 2) *
    (∏ i ∈ Finset.Ico j (N + 1), (1 - Polynomial.X ^ (2 * i + 2))) *
    (∏ i ∈ Finset.Ico j (N + 1),
      ∑ m ∈ Finset.range (N + 1), Polynomial.X ^ (m * (2 * i + 1)))

private lemma c2PolyPos_map_zmod2 (N j : ℕ) :
    (c2PolyPos N j).map (Int.castRingHom (ZMod 2)) =
      (c2PolyNeg N j).map (Int.castRingHom (ZMod 2)) := by
  have hneg1 : (-1 : Polynomial (ZMod 2)) = 1 := by
    ext n; simp only [Polynomial.coeff_neg, Polynomial.coeff_one]; split_ifs <;> decide
  have hsub_eq_add : ∀ k : ℕ,
      (1 : Polynomial (ZMod 2)) + Polynomial.X ^ k = 1 - Polynomial.X ^ k := by
    intro k
    ext n
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow]
    split_ifs <;> decide
  simp only [c2PolyPos, c2PolyNeg, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_prod, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_sum, hneg1, one_pow, one_mul]
  congr 2
  refine Finset.prod_congr rfl fun i _ => hsub_eq_add (2 * i + 2)

private lemma c2PolyPos_coeff_eq_card (N j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
    (c2PolyPos N j).coeff N =
      (((Finset.univ : Finset (Nat.Partition N)).filter fun p =>
        p.parts.count j = j ∧ (∀ a ∈ p.parts, a = j ∨ 2 * j + 1 ≤ a) ∧
          ∀ a ∈ p.parts, Even a → 2 * j + 2 ≤ a → p.parts.count a = 1).card : ℤ) := by
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
  let I := Finset.Ico j (N + 1)
  have hprod1 : ∏ i ∈ I, ((1 : Polynomial ℤ) + Polynomial.X ^ (2 * i + 2)) =
      ∑ S ∈ I.powerset, Polynomial.X ^ (∑ i ∈ S, (2 * i + 2)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  have hprod2 : ∏ i ∈ I, (∑ m ∈ Finset.range (N + 1),
        (Polynomial.X : Polynomial ℤ) ^ (m * (2 * i + 1))) =
      ∑ f ∈ Fintype.piFinset (fun _ : I => Finset.range (N + 1)),
        Polynomial.X ^ (∑ i : I, f i * (2 * (i : ℕ) + 1)) := by
    rw [← Finset.prod_coe_sort I]
    have hinner : ∀ i : I, ∑ m ∈ Finset.range (N + 1),
        (Polynomial.X : Polynomial ℤ) ^ (m * (2 * (i : ℕ) + 1)) =
        ∑ m : Finset.range (N + 1), (Polynomial.X : Polynomial ℤ) ^ ((m : ℕ) * (2 * (i : ℕ) + 1)) :=
      fun i => (Finset.sum_coe_sort (Finset.range (N + 1)) _).symm
    simp_rw [hinner, Fintype.prod_sum]
    refine Finset.sum_bij (fun (g : (i : I) → Finset.range (N + 1)) _ i => (g i : ℕ)) ?_ ?_ ?_ ?_
    · intro g _
      exact Fintype.mem_piFinset.mpr fun i => (g i).2
    · intro g1 _ g2 _ h
      funext i
      exact Subtype.ext (congrFun h i)
    · intro f hf
      refine ⟨fun i => ⟨f i, Fintype.mem_piFinset.mp hf i⟩, Finset.mem_univ _, rfl⟩
    · intro g _
      rw [Finset.prod_pow_eq_pow_sum]
  have hexpand : c2PolyPos N j =
      ∑ p ∈ I.powerset ×ˢ Fintype.piFinset (fun _ : I => Finset.range (N + 1)),
        (Polynomial.X : Polynomial ℤ) ^
          (j ^ 2 + (∑ i ∈ p.1, (2 * i + 2)) + ∑ i : I, p.2 i * (2 * (i : ℕ) + 1)) := by
    unfold c2PolyPos
    change Polynomial.X ^ (j ^ 2) * (∏ i ∈ I, (1 + Polynomial.X ^ (2 * i + 2))) *
      (∏ i ∈ I, ∑ m ∈ Finset.range (N + 1), Polynomial.X ^ (m * (2 * i + 1))) = _
    rw [hprod1, hprod2, Finset.sum_product]
    rw [Finset.mul_sum (a := (Polynomial.X : Polynomial ℤ) ^ (j ^ 2)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← pow_add, ← pow_add]
  rw [hexpand]
  change Polynomial.lcoeff ℤ N _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  norm_cast
  -- Bijection between valid `(S, f)` with total sum `N` and `Nat.Partition N` satisfying `validC2`.
  refine Finset.card_bij
    (fun (sf : Finset ℕ × (I → ℕ)) hsf =>
      { parts := Multiset.replicate j j +
          (∑ i ∈ sf.1, Multiset.replicate 1 (2 * i + 2)) +
          (∑ i : I, Multiset.replicate (sf.2 i) (2 * (i : ℕ) + 1))
        parts_pos := by
          intro a ha
          simp only [Multiset.mem_add] at ha
          rcases ha with (ha | ha) | ha
          · rw [Multiset.mem_replicate] at ha; omega
          · have hpos : 0 < (∑ i ∈ sf.1, Multiset.replicate 1 (2 * i + 2)).count a :=
              Multiset.count_pos.mpr ha
            rw [Multiset.count_sum'] at hpos
            obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
            have him : a ∈ Multiset.replicate 1 (2 * i + 2) :=
              Multiset.count_pos.mp (Nat.pos_of_ne_zero hi)
            rw [Multiset.mem_replicate] at him; omega
          · have hpos : 0 < (∑ i : I, Multiset.replicate (sf.2 i) (2 * (i : ℕ) + 1)).count a :=
              Multiset.count_pos.mpr ha
            rw [Multiset.count_sum'] at hpos
            obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
            have him : a ∈ Multiset.replicate (sf.2 i) (2 * (i : ℕ) + 1) :=
              Multiset.count_pos.mp (Nat.pos_of_ne_zero hi)
            rw [Multiset.mem_replicate] at him; omega
        parts_sum := by
          have hsum := (Finset.mem_filter.mp hsf).2
          have hsum_even : (∑ i ∈ sf.1, Multiset.replicate 1 (2 * i + 2)).sum =
              ∑ i ∈ sf.1, (2 * i + 2) := by
            rw [Multiset.sum_sum]
            refine Finset.sum_congr rfl fun i _ => by simp
          have hsum2 : (∑ i : I, Multiset.replicate (sf.2 i) (2 * (i : ℕ) + 1)).sum =
              ∑ i : I, sf.2 i * (2 * (i : ℕ) + 1) := by
            rw [Multiset.sum_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [Multiset.sum_replicate, smul_eq_mul]
          rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
            hsum_even, hsum2, ← sq]
          exact hsum.symm }) ?_ ?_ ?_
  · -- Maps into target set
    intro sf hsf
    have hmem := (Finset.mem_filter.mp hsf).1
    have hS : sf.1 ⊆ I := Finset.mem_powerset.mp (Finset.mem_product.mp hmem).1
    have hcnt : ∀ a : ℕ,
        (Multiset.replicate j j +
          (∑ i ∈ sf.1, Multiset.replicate 1 (2 * i + 2)) +
          (∑ i : I, Multiset.replicate (sf.2 i) (2 * (i : ℕ) + 1))).count a =
        (if a = j then j else 0) +
        (if ∃ i ∈ sf.1, 2 * i + 2 = a then 1 else 0) +
        (if h : ∃ i : I, 2 * (i : ℕ) + 1 = a then sf.2 h.choose else 0) := by
      intro a
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate]
      congr 1
      · congr 1
        · by_cases haj : a = j
          · subst haj; simp
          · simp [haj, Ne.symm haj]
        · rw [Multiset.count_sum']
          by_cases he : ∃ i ∈ sf.1, 2 * i + 2 = a
          · obtain ⟨i0, hi0, rfl⟩ := he
            rw [ite_eq_left ⟨i0, hi0, rfl⟩, Finset.sum_eq_single i0]
            · simp
            · intro b _ hne
              rw [Multiset.count_replicate, ite_eq_right (by omega)]
            · intro h; exact absurd hi0 h
          · rw [ite_eq_right he]
            refine Finset.sum_eq_zero fun b hb => ?_
            rw [Multiset.count_replicate, ite_eq_right]
            intro heq; exact he ⟨b, hb, heq⟩
      · rw [Multiset.count_sum']
        by_cases ho : ∃ i : I, 2 * (i : ℕ) + 1 = a
        · rw [dite_eq_left ho]
          have hch : 2 * (ho.choose : ℕ) + 1 = a := ho.choose_spec
          rw [Finset.sum_eq_single ho.choose]
          · rw [Multiset.count_replicate, ite_eq_left hch]
          · intro b _ hne
            rw [Multiset.count_replicate, ite_eq_right]
            intro heq
            apply hne
            ext; omega
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right ho]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [Multiset.count_replicate, ite_eq_right]
          intro heq; exact ho ⟨b, heq⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · rw [hcnt j]
      have hne1 : ¬ ∃ i ∈ sf.1, 2 * i + 2 = j := by
        rintro ⟨i, hi, heq⟩
        have := (Finset.mem_Ico.mp (hS hi)).1; omega
      have hne2 : ¬ ∃ i : I, 2 * (i : ℕ) + 1 = j := by
        rintro ⟨i, heq⟩
        have := (Finset.mem_Ico.mp i.2).1; omega
      simp [hne1, hne2]
    · intro a ha
      have hpos : 0 < (Multiset.replicate j j +
          (∑ i ∈ sf.1, Multiset.replicate 1 (2 * i + 2)) +
          (∑ i : I, Multiset.replicate (sf.2 i) (2 * (i : ℕ) + 1))).count a :=
        Multiset.count_pos.mpr ha
      rw [hcnt a] at hpos
      by_cases haj : a = j
      · exact Or.inl haj
      · right
        by_cases he : ∃ i ∈ sf.1, 2 * i + 2 = a
        · obtain ⟨i, hi, rfl⟩ := he
          have := (Finset.mem_Ico.mp (hS hi)).1; omega
        · by_cases ho : ∃ i : I, 2 * (i : ℕ) + 1 = a
          · obtain ⟨i, rfl⟩ := ho
            have := (Finset.mem_Ico.mp i.2).1; omega
          · simp [haj, he, ho] at hpos
    · intro a ha heven ha2
      have hpos : 0 < (Multiset.replicate j j +
          (∑ i ∈ sf.1, Multiset.replicate 1 (2 * i + 2)) +
          (∑ i : I, Multiset.replicate (sf.2 i) (2 * (i : ℕ) + 1))).count a :=
        Multiset.count_pos.mpr ha
      rw [hcnt a] at hpos ⊢
      have haj : a ≠ j := by omega
      have ho : ¬ ∃ i : I, 2 * (i : ℕ) + 1 = a := by
        rintro ⟨i, rfl⟩
        obtain ⟨k, hk⟩ := heven; omega
      simp only [haj, ↓reduceIte, zero_add, dite_eq_right ho, add_zero] at hpos ⊢
      by_cases he : ∃ i ∈ sf.1, 2 * i + 2 = a
      · simp [he]
      · simp [he] at hpos
  · -- Injectivity
    intro sf1 hsf1 sf2 hsf2 heq
    have hS1 : sf1.1 ⊆ I :=
      Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hsf1).1).1
    have hS2 : sf2.1 ⊆ I :=
      Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hsf2).1).1
    have hparts : Multiset.replicate j j +
        (∑ i ∈ sf1.1, Multiset.replicate 1 (2 * i + 2)) +
        (∑ i : I, Multiset.replicate (sf1.2 i) (2 * (i : ℕ) + 1)) =
      Multiset.replicate j j +
        (∑ i ∈ sf2.1, Multiset.replicate 1 (2 * i + 2)) +
        (∑ i : I, Multiset.replicate (sf2.2 i) (2 * (i : ℕ) + 1)) :=
      congrArg Nat.Partition.parts heq
    have hcnt_eq : ∀ a,
        (∑ i ∈ sf1.1, Multiset.replicate 1 (2 * i + 2)).count a +
          (∑ i : I, Multiset.replicate (sf1.2 i) (2 * (i : ℕ) + 1)).count a =
        (∑ i ∈ sf2.1, Multiset.replicate 1 (2 * i + 2)).count a +
          (∑ i : I, Multiset.replicate (sf2.2 i) (2 * (i : ℕ) + 1)).count a := by
      intro a
      have h := congrArg (fun m => Multiset.count a m) hparts
      simp only [Multiset.count_add] at h
      omega
    ext1
    · ext i
      have h := hcnt_eq (2 * i + 2)
      have ho1 : (∑ k : I, Multiset.replicate (sf1.2 k) (2 * (k : ℕ) + 1)).count
          (2 * i + 2) = 0 := by
        rw [Multiset.count_sum']
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Multiset.count_replicate, ite_eq_right (by omega)]
      have ho2 : (∑ k : I, Multiset.replicate (sf2.2 k) (2 * (k : ℕ) + 1)).count
          (2 * i + 2) = 0 := by
        rw [Multiset.count_sum']
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Multiset.count_replicate, ite_eq_right (by omega)]
      have he1 : (∑ k ∈ sf1.1, Multiset.replicate 1 (2 * k + 2)).count (2 * i + 2) =
          if i ∈ sf1.1 then 1 else 0 := by
        rw [Multiset.count_sum']
        by_cases hi : i ∈ sf1.1
        · rw [ite_eq_left hi, Finset.sum_eq_single i]
          · simp
          · intro b _ hne; rw [Multiset.count_replicate, ite_eq_right (by omega)]
          · intro h; exact absurd hi h
        · rw [ite_eq_right hi]
          refine Finset.sum_eq_zero fun b hb => ?_
          rw [Multiset.count_replicate,
            ite_eq_right (by intro heq; apply hi; convert hb using 1; omega)]
      have he2 : (∑ k ∈ sf2.1, Multiset.replicate 1 (2 * k + 2)).count (2 * i + 2) =
          if i ∈ sf2.1 then 1 else 0 := by
        rw [Multiset.count_sum']
        by_cases hi : i ∈ sf2.1
        · rw [ite_eq_left hi, Finset.sum_eq_single i]
          · simp
          · intro b _ hne; rw [Multiset.count_replicate, ite_eq_right (by omega)]
          · intro h; exact absurd hi h
        · rw [ite_eq_right hi]
          refine Finset.sum_eq_zero fun b hb => ?_
          rw [Multiset.count_replicate,
            ite_eq_right (by intro heq; apply hi; convert hb using 1; omega)]
      rw [ho1, ho2, he1, he2] at h
      split_ifs at h <;> simp_all
    · funext i
      have h := hcnt_eq (2 * (i : ℕ) + 1)
      have he1 : (∑ k ∈ sf1.1, Multiset.replicate 1 (2 * k + 2)).count (2 * (i : ℕ) + 1) = 0 := by
        rw [Multiset.count_sum']
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Multiset.count_replicate, ite_eq_right (by omega)]
      have he2 : (∑ k ∈ sf2.1, Multiset.replicate 1 (2 * k + 2)).count (2 * (i : ℕ) + 1) = 0 := by
        rw [Multiset.count_sum']
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Multiset.count_replicate, ite_eq_right (by omega)]
      have ho1 : (∑ k : I, Multiset.replicate (sf1.2 k) (2 * (k : ℕ) + 1)).count
          (2 * (i : ℕ) + 1) = sf1.2 i := by
        rw [Multiset.count_sum', Finset.sum_eq_single i]
        · simp
        · intro b _ hne
          rw [Multiset.count_replicate, ite_eq_right (by intro heq; apply hne; ext; omega)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have ho2 : (∑ k : I, Multiset.replicate (sf2.2 k) (2 * (k : ℕ) + 1)).count
          (2 * (i : ℕ) + 1) = sf2.2 i := by
        rw [Multiset.count_sum', Finset.sum_eq_single i]
        · simp
        · intro b _ hne
          rw [Multiset.count_replicate, ite_eq_right (by intro heq; apply hne; ext; omega)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [he1, he2, ho1, ho2] at h; omega
  · -- Surjectivity
    intro p hp
    obtain ⟨hcj, hall, heven⟩ := (Finset.mem_filter.mp hp).2
    let S : Finset ℕ := I.filter (fun i => 2 * i + 2 ∈ p.parts)
    let f : I → ℕ := fun i => p.parts.count (2 * (i : ℕ) + 1)
    have hparts_eq : Multiset.replicate j j +
        (∑ i ∈ S, Multiset.replicate 1 (2 * i + 2)) +
        (∑ i : I, Multiset.replicate (f i) (2 * (i : ℕ) + 1)) = p.parts := by
      apply Multiset.ext.mpr
      intro a
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate]
      by_cases haj : a = j
      · subst haj
        have h1 : (∑ i ∈ S, Multiset.replicate 1 (2 * i + 2)).count a = 0 := by
          rw [Multiset.count_sum']
          refine Finset.sum_eq_zero fun i hi => ?_
          have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
          rw [Multiset.count_replicate, ite_eq_right (by omega)]
        have h2 : (∑ i : I, Multiset.replicate (f i) (2 * (i : ℕ) + 1)).count a = 0 := by
          rw [Multiset.count_sum']
          refine Finset.sum_eq_zero fun i _ => ?_
          have := (Finset.mem_Ico.mp i.2).1
          rw [Multiset.count_replicate, ite_eq_right (by omega)]
        rw [ite_eq_left rfl, h1, h2, add_zero, add_zero, hcj]
      · rw [ite_eq_right (Ne.symm haj), zero_add]
        by_cases ha : a ∈ p.parts
        · have hge : 2 * j + 1 ≤ a := (hall a ha).resolve_left haj
          have hle : a ≤ N := p.le_of_mem_parts ha
          rcases Nat.even_or_odd a with hev | hodd
          · have hi_mem : (a / 2 - 1) ∈ I := by
              rw [Finset.mem_Ico]; obtain ⟨k, hk⟩ := hev; omega
            have ha_eq : 2 * (a / 2 - 1) + 2 = a := by obtain ⟨k, hk⟩ := hev; omega
            have hiS : (a / 2 - 1) ∈ S := Finset.mem_filter.mpr ⟨hi_mem, by rwa [ha_eq]⟩
            have h1 : (∑ i ∈ S, Multiset.replicate 1 (2 * i + 2)).count a = 1 := by
              rw [Multiset.count_sum', Finset.sum_eq_single (a / 2 - 1)]
              · rw [ha_eq]; simp
              · intro b _ hne; rw [Multiset.count_replicate, ite_eq_right (by omega)]
              · intro h; exact absurd hiS h
            have h2 : (∑ i : I, Multiset.replicate (f i) (2 * (i : ℕ) + 1)).count a = 0 := by
              rw [Multiset.count_sum']
              refine Finset.sum_eq_zero fun i _ => ?_
              obtain ⟨k, hk⟩ := hev
              rw [Multiset.count_replicate, ite_eq_right (by omega)]
            rw [h1, h2, add_zero, heven a ha hev (by obtain ⟨k, hk⟩ := hev; omega)]
          · have hi_mem : (a / 2) ∈ I := by
              rw [Finset.mem_Ico]; obtain ⟨k, hk⟩ := hodd; omega
            have ha_eq : 2 * (a / 2) + 1 = a := by obtain ⟨k, hk⟩ := hodd; omega
            have h1 : (∑ i ∈ S, Multiset.replicate 1 (2 * i + 2)).count a = 0 := by
              rw [Multiset.count_sum']
              refine Finset.sum_eq_zero fun i _ => ?_
              obtain ⟨k, hk⟩ := hodd
              rw [Multiset.count_replicate, ite_eq_right (by omega)]
            have h2 : (∑ i : I, Multiset.replicate (f i) (2 * (i : ℕ) + 1)).count a =
                p.parts.count a := by
              rw [Multiset.count_sum', Finset.sum_eq_single ⟨a / 2, hi_mem⟩]
              · simp [f, ha_eq]
              · intro b _ hne
                rw [Multiset.count_replicate, ite_eq_right]
                intro heq; apply hne; ext; dsimp only; omega
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, h2, zero_add]
        · have h1 : (∑ i ∈ S, Multiset.replicate 1 (2 * i + 2)).count a = 0 := by
            rw [Multiset.count_sum']
            refine Finset.sum_eq_zero fun i hi => ?_
            have him : 2 * i + 2 ∈ p.parts := (Finset.mem_filter.mp hi).2
            rw [Multiset.count_replicate, ite_eq_right (by intro heq; subst heq; exact ha him)]
          have h2 : (∑ i : I, Multiset.replicate (f i) (2 * (i : ℕ) + 1)).count a = 0 := by
            rw [Multiset.count_sum']
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [Multiset.count_replicate]
            split_ifs with heq
            · subst heq; exact Multiset.count_eq_zero.mpr ha
            · rfl
          rw [h1, h2, add_zero, (Multiset.count_eq_zero.mpr ha).symm]
    refine ⟨(S, f), ?_, by ext1; exact hparts_eq⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_⟩, ?_⟩
    · have hmul : (2 * (i : ℕ) + 1) * f i ≤ N := by
        have hsub : Multiset.replicate (f i) (2 * (i : ℕ) + 1) ≤ p.parts :=
          Multiset.le_iff_count.mpr fun a => by
            rw [Multiset.count_replicate]
            split_ifs with h
            · subst h; exact le_rfl
            · exact Nat.zero_le _
        obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hsub
        have hle : (Multiset.replicate (f i) (2 * (i : ℕ) + 1)).sum ≤ p.parts.sum := by
          rw [ht, Multiset.sum_add]; exact Nat.le_add_right _ _
        rw [Multiset.sum_replicate, smul_eq_mul, p.parts_sum, mul_comm] at hle
        exact hle
      have hpos : 1 ≤ 2 * (i : ℕ) + 1 := by omega
      have hle : f i ≤ (2 * (i : ℕ) + 1) * f i := Nat.le_mul_of_pos_left _ hpos
      dsimp only
      omega
    · have hsum := congrArg Multiset.sum hparts_eq
      rw [p.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
        ← sq, Multiset.sum_sum, Multiset.sum_sum] at hsum
      have hse : ∑ i ∈ S, (Multiset.replicate 1 (2 * i + 2)).sum = ∑ i ∈ S, (2 * i + 2) :=
        Finset.sum_congr rfl fun i _ => by simp
      have hso : ∑ i : I, (Multiset.replicate (f i) (2 * (i : ℕ) + 1)).sum =
          ∑ i : I, f i * (2 * (i : ℕ) + 1) :=
        Finset.sum_congr rfl fun i _ => by rw [Multiset.sum_replicate, smul_eq_mul]
      rw [hse, hso] at hsum
      exact hsum.symm

private lemma c2_eq_sum_c2PolyPos_coeff (N : ℕ) :
    (initialRepetitionsC2 N : ℤ) = ∑ j ∈ Finset.Icc 1 N, (c2PolyPos N j).coeff N := by
  have hdisj : ((Finset.univ : Finset (Nat.Partition N)).filter fun p =>
      ∃ j ∈ Finset.Icc 1 N, p.parts.count j = j ∧ (∀ a ∈ p.parts, a = j ∨ 2 * j + 1 ≤ a) ∧
        ∀ a ∈ p.parts, Even a → 2 * j + 2 ≤ a → p.parts.count a = 1) =
      (Finset.Icc 1 N).biUnion fun j =>
        (Finset.univ : Finset (Nat.Partition N)).filter fun p =>
          p.parts.count j = j ∧ (∀ a ∈ p.parts, a = j ∨ 2 * j + 1 ≤ a) ∧
            ∀ a ∈ p.parts, Even a → 2 * j + 2 ≤ a → p.parts.count a = 1 := by
    ext p; simp
  have hpw : ((Finset.Icc 1 N : Finset ℕ) : Set ℕ).PairwiseDisjoint fun j =>
      (Finset.univ : Finset (Nat.Partition N)).filter fun p =>
        p.parts.count j = j ∧ (∀ a ∈ p.parts, a = j ∨ 2 * j + 1 ≤ a) ∧
          ∀ a ∈ p.parts, Even a → 2 * j + 2 ≤ a → p.parts.count a = 1 := by
    intro j1 hj1 j2 hj2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have hj1pos : 1 ≤ j1 := (Finset.mem_Icc.mp hj1).1
    have hj2pos : 1 ≤ j2 := (Finset.mem_Icc.mp hj2).1
    have hmem1 : j1 ∈ p.parts := Multiset.count_pos.mp (by omega)
    have hmem2 : j2 ∈ p.parts := Multiset.count_pos.mp (by omega)
    rcases h1.2.1 j2 hmem2 with rfl | hle1
    · exact hne rfl
    · rcases h2.2.1 j1 hmem1 with rfl | hle2
      · exact hne rfl
      · omega
  unfold initialRepetitionsC2
  rw [hdisj, Finset.card_biUnion hpw, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j hj => (c2PolyPos_coeff_eq_card N j hj).symm

private lemma norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hf : ∀ i ∈ s, ‖f i - 1‖ ≤ r) :
    ‖(∏ i ∈ s, f i) - 1‖ ≤ (3 ^ s.card) * r := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, sub_self, norm_zero, Finset.card_empty, pow_zero, one_mul]
    exact hr
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    have hfa : ‖f a - 1‖ ≤ r := hf a (Finset.mem_cons_self a s)
    have hfa_norm : ‖f a‖ ≤ 2 := by
      have := norm_sub_norm_le (f a) 1
      rw [norm_one] at this; linarith
    have hs : ‖(∏ i ∈ s, f i) - 1‖ ≤ 3 ^ s.card * r :=
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have heq : f a * (∏ i ∈ s, f i) - 1 = f a * ((∏ i ∈ s, f i) - 1) + (f a - 1) := by ring
    rw [heq]
    calc ‖f a * ((∏ i ∈ s, f i) - 1) + (f a - 1)‖
        ≤ ‖f a‖ * ‖(∏ i ∈ s, f i) - 1‖ + ‖f a - 1‖ := by
          exact (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 2 * (3 ^ s.card * r) + r := by gcongr
      _ ≤ 3 ^ (s.card + 1) * r := by
          rw [pow_succ']
          have h1 : (1 : ℝ) ≤ 3 ^ s.card := one_le_pow₀ (by norm_num)
          nlinarith

private lemma c2PolyNeg_eval_approx (N j : ℕ) (hj : j ≤ N) :
    ∃ C : ℝ, ∀ q : ℂ, (hq6 : ‖q‖ < 1 / 6) →
      ‖Polynomial.eval₂ (Int.castRingHom ℂ) q (c2PolyNeg N j) -
        (-1) ^ j * q ^ (j ^ 2) *
          QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2)
            (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) (by linarith) two_ne_zero) /
          QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2)
            (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) (by linarith) two_ne_zero)‖ ≤
        C * ‖q‖ ^ (N + 1) := by
  refine ⟨4 * (4 * (3 : ℝ) ^ (N + 1) + 3) * 6, fun q hq6 => ?_⟩
  have hq : ‖q‖ < 1 := by linarith
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq2_le : ‖q ^ 2‖ ≤ 1 / 4 := by
    rw [norm_pow]; nlinarith [norm_nonneg q]
  let I := Finset.Ico j (N + 1)
  have heval : Polynomial.eval₂ (Int.castRingHom ℂ) q (c2PolyNeg N j) =
      (-1) ^ j * q ^ (j ^ 2) *
        (∏ i ∈ I, (1 - q ^ (2 * i + 2))) *
        (∏ i ∈ I, ∑ m ∈ Finset.range (N + 1), q ^ (m * (2 * i + 1))) := by
    change Polynomial.eval₂RingHom (Int.castRingHom ℂ) q (c2PolyNeg N j) = _
    simp only [c2PolyNeg, map_mul, map_pow, map_neg, map_one, map_prod, map_sub, map_sum,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rfl
  rw [heval]
  -- Relate finite products to infinite q-Pochhammer ratios.
  have hE_split : QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2 =
      (∏ i ∈ I, (1 - q ^ (2 * i + 2))) *
        QPochhammer.qPochhammerInf (q ^ (2 * N + 4)) (q ^ 2) hq2 := by
    have h := (qPochhammerInf_mul_fin (q ^ (2 * j + 2)) (q ^ 2) hq2 (N + 1 - j)).symm
    have harg : q ^ (2 * j + 2) * (q ^ 2) ^ (N + 1 - j) = q ^ (2 * N + 4) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [harg] at h
    rw [h]
    congr 1
    refine Finset.prod_bij (fun k _ => j + k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
    · intro a _ b _ hab; omega
    · intro i hi; rw [Finset.mem_Ico] at hi
      exact ⟨i - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      congr 1
      rw [← pow_mul, ← pow_add]; congr 1; omega
  have hO_split : QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2 =
      (∏ i ∈ I, (1 - q ^ (2 * i + 1))) *
        QPochhammer.qPochhammerInf (q ^ (2 * N + 3)) (q ^ 2) hq2 := by
    have h := (qPochhammerInf_mul_fin (q ^ (2 * j + 1)) (q ^ 2) hq2 (N + 1 - j)).symm
    have harg : q ^ (2 * j + 1) * (q ^ 2) ^ (N + 1 - j) = q ^ (2 * N + 3) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [harg] at h
    rw [h]
    congr 1
    refine Finset.prod_bij (fun k _ => j + k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
    · intro a _ b _ hab; omega
    · intro i hi; rw [Finset.mem_Ico] at hi
      exact ⟨i - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      congr 1
      rw [← pow_mul, ← pow_add]; congr 1; omega
  have hgeom : ∀ i ∈ I,
      (∑ m ∈ Finset.range (N + 1), q ^ (m * (2 * i + 1))) * (1 - q ^ (2 * i + 1)) =
        1 - q ^ ((N + 1) * (2 * i + 1)) := by
    intro i _
    have hsum : ∑ m ∈ Finset.range (N + 1), q ^ (m * (2 * i + 1)) =
        ∑ m ∈ Finset.range (N + 1), (q ^ (2 * i + 1)) ^ m :=
      Finset.sum_congr rfl fun m _ => by rw [← pow_mul, mul_comm]
    rw [hsum, geom_sum_mul_neg, ← pow_mul, mul_comm]
  have hO_ne : ∏ i ∈ I, (1 - q ^ (2 * i + 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ h0
    have h1 : q ^ (2 * i + 1) = 1 := (sub_eq_zero.mp h0).symm
    have hlt := pow_lt_one₀ (norm_nonneg q) hq (by omega : 2 * i + 1 ≠ 0)
    rw [← norm_pow, h1, norm_one] at hlt; linarith
  have hinf24_ne : QPochhammer.qPochhammerInf (q ^ (2 * N + 4)) (q ^ 2) hq2 ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega))
  have hinf23_ne : QPochhammer.qPochhammerInf (q ^ (2 * N + 3)) (q ^ 2) hq2 ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega))
  let R : ℂ := QPochhammer.qPochhammerInf (q ^ (2 * N + 3)) (q ^ 2) hq2 *
      (QPochhammer.qPochhammerInf (q ^ (2 * N + 4)) (q ^ 2) hq2)⁻¹ *
      ∏ i ∈ I, (1 - q ^ ((N + 1) * (2 * i + 1)))
  have hfactor : (-1) ^ j * q ^ (j ^ 2) * (∏ i ∈ I, (1 - q ^ (2 * i + 2))) *
        (∏ i ∈ I, ∑ m ∈ Finset.range (N + 1), q ^ (m * (2 * i + 1))) =
      ((-1) ^ j * q ^ (j ^ 2) *
        QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2 /
        QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2) * R := by
    have hO_prod : (∏ i ∈ I, ∑ m ∈ Finset.range (N + 1), q ^ (m * (2 * i + 1))) *
        (∏ i ∈ I, (1 - q ^ (2 * i + 1))) = ∏ i ∈ I, (1 - q ^ ((N + 1) * (2 * i + 1))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl hgeom
    dsimp only [R]
    rw [hE_split, hO_split]
    have hO_eq : (∏ i ∈ I, ∑ m ∈ Finset.range (N + 1), q ^ (m * (2 * i + 1))) =
        (∏ i ∈ I, (1 - q ^ ((N + 1) * (2 * i + 1)))) / (∏ i ∈ I, (1 - q ^ (2 * i + 1))) :=
      eq_div_of_mul_eq hO_ne hO_prod
    rw [hO_eq]
    field_simp [hO_ne, hinf24_ne, hinf23_ne]
  rw [hfactor]
  have hsub : ((-1) ^ j * q ^ (j ^ 2) *
        QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2 /
        QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2) * R -
      (-1) ^ j * q ^ (j ^ 2) *
        QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2 /
        QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2 =
      ((-1) ^ j * q ^ (j ^ 2) *
        QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2 /
        QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2) * (R - 1) := by ring
  rw [hsub, norm_mul]
  -- Bound the main factor by 4:
  have hmain_le : ‖(-1) ^ j * q ^ (j ^ 2) *
        QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2 /
        QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2‖ ≤ 4 := by
    have ha2 : ‖q ^ (2 * j + 2)‖ ≤ 1 / 6 := by
      rw [norm_pow]
      exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : 1 ≤ 2 * j + 2)).trans
        (by rw [pow_one]; linarith)
    have ha1 : ‖q ^ (2 * j + 1)‖ ≤ 1 / 6 := by
      rw [norm_pow]
      exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : 1 ≤ 2 * j + 1)).trans
        (by rw [pow_one]; linarith)
    have hnum : ‖QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2‖ ≤ 2 := by
      have h1 := norm_qPochhammerInf_sub_one_le (by linarith : ‖q ^ (2 * j + 2)‖ ≤ 1 / 2) hq2_le hq2
      have htri := norm_sub_norm_le (QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2) 1
      rw [norm_one] at htri; linarith
    have hden : (1 : ℝ) / 2 ≤ ‖QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2‖ := by
      have h1 := norm_qPochhammerInf_sub_one_le (by linarith : ‖q ^ (2 * j + 1)‖ ≤ 1 / 2) hq2_le hq2
      have htri := norm_sub_norm_le (1 : ℂ)
        (1 - QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri; linarith
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have hqj : ‖q‖ ^ (j ^ 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    calc ‖q‖ ^ (j ^ 2) * ‖QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2‖ /
          ‖QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2‖
        ≤ 1 * 2 / ((1 : ℝ) / 2) := by gcongr
      _ = 4 := by ring
  -- Bound `‖R - 1‖ ≤ (4 * 3^(N+1) + 3) * (6 * ‖q‖^(N+1))`:
  have hR_le : ‖R - 1‖ ≤ (4 * (3 : ℝ) ^ (N + 1) + 3) * (6 * ‖q‖ ^ (N + 1)) := by
    have h23 : ‖QPochhammer.qPochhammerInf (q ^ (2 * N + 3)) (q ^ 2) hq2 - 1‖ ≤
        6 * ‖q‖ ^ (N + 1) := by
      have ha : ‖q ^ (2 * N + 3)‖ ≤ ‖q‖ ^ (N + 1) := by
        rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      have ha2 : ‖q ^ (2 * N + 3)‖ ≤ 1 / 2 :=
        ha.trans ((pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : 1 ≤ N + 1)).trans
          (by rw [pow_one]; linarith))
      have h1 := norm_qPochhammerInf_sub_one_le ha2 hq2_le hq2
      have hnn : 0 ≤ ‖q‖ ^ (N + 1) := pow_nonneg (norm_nonneg q) _
      linarith
    have h24 : ‖(QPochhammer.qPochhammerInf (q ^ (2 * N + 4)) (q ^ 2) hq2)⁻¹ - 1‖ ≤
        6 * ‖q‖ ^ (N + 1) := by
      have ha : ‖q ^ (2 * N + 4)‖ ≤ ‖q‖ ^ (N + 1) := by
        rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      have ha6 : ‖q ^ (2 * N + 4)‖ ≤ 1 / 6 :=
        ha.trans ((pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : 1 ≤ N + 1)).trans
          (by rw [pow_one]; linarith))
      have h1 := norm_qPochhammerInf_inv_sub_one_le ha6 hq2_le hq2
      linarith
    have hr_le1 : 6 * ‖q‖ ^ (N + 1) ≤ 1 := by
      have : ‖q‖ ^ (N + 1) ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      rw [pow_one] at this; linarith
    have hprod_le : ‖(∏ i ∈ I, (1 - q ^ ((N + 1) * (2 * i + 1)))) - 1‖ ≤
        3 ^ I.card * (6 * ‖q‖ ^ (N + 1)) := by
      refine norm_prod_sub_one_le I _ (by positivity) hr_le1 fun i _ => ?_
      rw [sub_sub_cancel_left, norm_neg, norm_pow]
      have hle : ‖q‖ ^ ((N + 1) * (2 * i + 1)) ≤ ‖q‖ ^ (N + 1) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right _ (by omega))
      have hnn : 0 ≤ ‖q‖ ^ (N + 1) := pow_nonneg (norm_nonneg q) _
      linarith
    let A := QPochhammer.qPochhammerInf (q ^ (2 * N + 3)) (q ^ 2) hq2
    let B := (QPochhammer.qPochhammerInf (q ^ (2 * N + 4)) (q ^ 2) hq2)⁻¹
    let P := ∏ i ∈ I, (1 - q ^ ((N + 1) * (2 * i + 1)))
    have hA2 : ‖A‖ ≤ 2 := by
      have := norm_sub_norm_le A 1; rw [norm_one] at this; linarith
    have hB2 : ‖B‖ ≤ 2 := by
      have := norm_sub_norm_le B 1; rw [norm_one] at this; linarith
    have hR_eq : R - 1 = A * B * (P - 1) + A * (B - 1) + (A - 1) := by dsimp [R, A, B, P]; ring
    rw [hR_eq]
    have hcard : I.card ≤ N + 1 := by simp only [I, Nat.card_Ico]; omega
    have hpow_le : (3 : ℝ) ^ I.card ≤ 3 ^ (N + 1) :=
      pow_le_pow_right₀ (by norm_num) hcard
    calc ‖A * B * (P - 1) + A * (B - 1) + (A - 1)‖
        ≤ ‖A * B * (P - 1)‖ + ‖A * (B - 1)‖ + ‖A - 1‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ = ‖A‖ * ‖B‖ * ‖P - 1‖ + ‖A‖ * ‖B - 1‖ + ‖A - 1‖ := by
          simp only [norm_mul]
      _ ≤ 2 * 2 * (3 ^ I.card * (6 * ‖q‖ ^ (N + 1))) + 2 * (6 * ‖q‖ ^ (N + 1)) +
            (6 * ‖q‖ ^ (N + 1)) := by gcongr
      _ ≤ (4 * 3 ^ (N + 1) + 3) * (6 * ‖q‖ ^ (N + 1)) := by
          have : 0 ≤ 6 * ‖q‖ ^ (N + 1) := by positivity
          nlinarith
  calc ‖(-1) ^ j * q ^ (j ^ 2) *
        QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2 /
        QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2‖ * ‖R - 1‖
      ≤ 4 * ((4 * (3 : ℝ) ^ (N + 1) + 3) * (6 * ‖q‖ ^ (N + 1))) := by gcongr
    _ = 4 * (4 * (3 : ℝ) ^ (N + 1) + 3) * 6 * ‖q‖ ^ (N + 1) := by ring

private lemma poly_eval_trunc_error (P : Polynomial ℤ) (N : ℕ) :
    ∃ C : ℝ, ∀ q : ℂ, ‖q‖ < 1 / 2 →
      ‖Polynomial.eval₂ (Int.castRingHom ℂ) q P -
        ∑ n ∈ Finset.range (N + 1), (P.coeff n : ℂ) * q ^ n‖ ≤ C * ‖q‖ ^ (N + 1) := by
  let S := Finset.Ico (N + 1) (P.natDegree + 1)
  refine ⟨∑ n ∈ S, ‖(P.coeff n : ℂ)‖, fun q hq => ?_⟩
  have heval : Polynomial.eval₂ (Int.castRingHom ℂ) q P =
      ∑ n ∈ Finset.range (max (N + 1) (P.natDegree + 1)), (P.coeff n : ℂ) * q ^ n := by
    rw [Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun n _ hnot => ?_
    rw [Finset.mem_range, not_lt] at hnot
    have : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [this]
  rw [heval]
  have hsplit : ∑ n ∈ Finset.range (max (N + 1) (P.natDegree + 1)), (P.coeff n : ℂ) * q ^ n -
      ∑ n ∈ Finset.range (N + 1), (P.coeff n : ℂ) * q ^ n =
      ∑ n ∈ S, (P.coeff n : ℂ) * q ^ n := by
    by_cases hle : N + 1 ≤ P.natDegree + 1
    · rw [max_eq_right hle, ← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
    · have hS0 : S = ∅ := Finset.Ico_eq_empty (by omega)
      rw [max_eq_left (by omega), sub_self, hS0, Finset.sum_empty]
  rw [hsplit]
  calc ‖∑ n ∈ S, (P.coeff n : ℂ) * q ^ n‖
      ≤ ∑ n ∈ S, ‖(P.coeff n : ℂ) * q ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S, ‖(P.coeff n : ℂ)‖ * ‖q‖ ^ (N + 1) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg q) (by linarith) (Finset.mem_Ico.mp hn).1)
          (norm_nonneg _)
    _ = (∑ n ∈ S, ‖(P.coeff n : ℂ)‖) * ‖q‖ ^ (N + 1) := (Finset.sum_mul _ _ _).symm

open scoped Classical in
private lemma c2PolyNeg_zero_coeff (N : ℕ) :
    (c2PolyNeg N 0).coeff N = if ∃ t : ℕ, t * (t + 1) / 2 = N then 1 else 0 := by
  let a (n : ℕ) : ℂ := ((c2PolyNeg N 0).coeff n : ℂ)
  let b (n : ℕ) : ℂ := if ∃ t : ℕ, t * (t + 1) / 2 = n then 1 else 0
  have heq : a N = b N := by
    refine poly_eq_of_isBigO_pow a b ?_ N le_rfl
    obtain ⟨C1, hC1⟩ := poly_eval_trunc_error (c2PolyNeg N 0) N
    obtain ⟨C2, hC2⟩ := c2PolyNeg_eval_approx N 0 (Nat.zero_le N)
    refine ⟨C1 + C2 + (N + 3 : ℝ), 1 / 6, by norm_num, fun q hq6 => ?_⟩
    have hq : ‖q‖ < 1 := by linarith
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have h1 := hC1 q (by linarith)
    have h2 := hC2 q hq6
    simp only [pow_zero, one_mul, mul_zero, zero_add, pow_one] at h2
    have hpsi := psi_eq_tsum q hq
    have hsum_t : Summable (fun t : ℕ => q ^ (t * (t + 1) / 2)) := by
      refine Summable.of_norm_bounded (g := fun t => ‖q‖ ^ t)
        (summable_geometric_of_lt_one (norm_nonneg q) hq) fun t => ?_
      rw [norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by
        cases t with
        | zero => simp
        | succ m =>
          have h1 : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by nlinarith
          have h2 := Nat.div_le_div_right (c := 2) h1
          rwa [Nat.mul_div_cancel_left _ (by decide)] at h2)
    have htrunc_b : ∑ n ∈ Finset.range (N + 1), b n * q ^ n =
        ∑ t ∈ (Finset.range (N + 1)).filter (fun t => t * (t + 1) / 2 ≤ N),
          q ^ (t * (t + 1) / 2) := by
      have hinj : Function.Injective (fun t : ℕ => t * (t + 1) / 2) := by
        intro t1 t2 h
        dsimp only at h
        have he1 : 2 * (t1 * (t1 + 1) / 2) = t1 * (t1 + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self t1).two_dvd
        have he2 : 2 * (t2 * (t2 + 1) / 2) = t2 * (t2 + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self t2).two_dvd
        have : t1 * (t1 + 1) = t2 * (t2 + 1) := by omega
        nlinarith
      symm
      calc ∑ t ∈ (Finset.range (N + 1)).filter (fun t => t * (t + 1) / 2 ≤ N),
              q ^ (t * (t + 1) / 2)
          = ∑ n ∈ ((Finset.range (N + 1)).filter (fun t => t * (t + 1) / 2 ≤ N)).image
              (fun t => t * (t + 1) / 2), q ^ n := by
            rw [Finset.sum_image (fun x _ y _ h => hinj h)]
        _ = ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ∃ t : ℕ, t * (t + 1) / 2 = n),
              q ^ n := by
            congr 1; ext n
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨t, ⟨_, hle⟩, rfl⟩; exact ⟨by omega, t, rfl⟩
            · rintro ⟨hn, t, rfl⟩
              have ht : t ≤ t * (t + 1) / 2 := by
                cases t with
                | zero => simp
                | succ m =>
                  have h1 : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) := by nlinarith
                  have h2 := Nat.div_le_div_right (c := 2) h1
                  rwa [Nat.mul_div_cancel_left _ (by decide)] at h2
              exact ⟨t, ⟨by omega, by omega⟩, rfl⟩
        _ = ∑ n ∈ Finset.range (N + 1), b n * q ^ n := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => by simp [b]
    have htail_t : ‖(∑' t : ℕ, q ^ (t * (t + 1) / 2)) -
        ∑ n ∈ Finset.range (N + 1), b n * q ^ n‖ ≤ (N + 3 : ℝ) * ‖q‖ ^ (N + 1) := by
      rw [htrunc_b]
      have hsplit := hsum_t.sum_add_tsum_nat_add (N + 1)
      have hsub1 : (∑' t : ℕ, q ^ (t * (t + 1) / 2)) -
          ∑ t ∈ (Finset.range (N + 1)).filter (fun t => t * (t + 1) / 2 ≤ N),
            q ^ (t * (t + 1) / 2) =
          (∑ t ∈ (Finset.range (N + 1)).filter (fun t => ¬ t * (t + 1) / 2 ≤ N),
            q ^ (t * (t + 1) / 2)) +
          ∑' t : ℕ, q ^ ((t + (N + 1)) * (t + (N + 1) + 1) / 2) := by
        rw [← hsplit, ← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1))
          (fun t => t * (t + 1) / 2 ≤ N)]
        ring
      rw [hsub1]
      have h1_le : ‖∑ t ∈ (Finset.range (N + 1)).filter (fun t => ¬ t * (t + 1) / 2 ≤ N),
          q ^ (t * (t + 1) / 2)‖ ≤ (N + 1 : ℝ) * ‖q‖ ^ (N + 1) := by
        calc ‖∑ t ∈ (Finset.range (N + 1)).filter (fun t => ¬ t * (t + 1) / 2 ≤ N),
              q ^ (t * (t + 1) / 2)‖
            ≤ ∑ t ∈ (Finset.range (N + 1)).filter (fun t => ¬ t * (t + 1) / 2 ≤ N),
                ‖q ^ (t * (t + 1) / 2)‖ := norm_sum_le _ _
          _ ≤ ∑ _t ∈ (Finset.range (N + 1)).filter (fun t => ¬ t * (t + 1) / 2 ≤ N),
                ‖q‖ ^ (N + 1) := by
              refine Finset.sum_le_sum fun t ht => ?_
              rw [norm_pow]
              have := (Finset.mem_filter.mp ht).2
              exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
          _ ≤ (N + 1 : ℝ) * ‖q‖ ^ (N + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              gcongr
              exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have h2_le : ‖∑' t : ℕ, q ^ ((t + (N + 1)) * (t + (N + 1) + 1) / 2)‖ ≤
          2 * ‖q‖ ^ (N + 1) := by
        have hst : Summable (fun t : ℕ => q ^ ((t + (N + 1)) * (t + (N + 1) + 1) / 2)) :=
          hsum_t.comp_injective (fun a b h => by omega)
        have hsg : Summable (fun t : ℕ => ‖q‖ ^ (N + 1) * ((1 : ℝ) / 2) ^ t) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        calc ‖∑' t : ℕ, q ^ ((t + (N + 1)) * (t + (N + 1) + 1) / 2)‖
            ≤ ∑' t : ℕ, ‖q ^ ((t + (N + 1)) * (t + (N + 1) + 1) / 2)‖ :=
              norm_tsum_le_tsum_norm hst.norm
          _ ≤ ∑' t : ℕ, ‖q‖ ^ (N + 1) * ((1 : ℝ) / 2) ^ t := by
              refine Summable.tsum_le_tsum (fun t => ?_) hst.norm hsg
              rw [norm_pow]
              have hge : N + 1 + t ≤ (t + (N + 1)) * (t + (N + 1) + 1) / 2 := by
                have h1 : 2 * (N + 1 + t) ≤ (t + (N + 1)) * (t + (N + 1) + 1) := by nlinarith
                have h2 := Nat.div_le_div_right (c := 2) h1
                rwa [Nat.mul_div_cancel_left _ (by decide)] at h2
              calc ‖q‖ ^ ((t + (N + 1)) * (t + (N + 1) + 1) / 2)
                  ≤ ‖q‖ ^ (N + 1 + t) := pow_le_pow_of_le_one (norm_nonneg q) hq.le hge
                _ = ‖q‖ ^ (N + 1) * ‖q‖ ^ t := pow_add _ _ _
                _ ≤ ‖q‖ ^ (N + 1) * ((1 : ℝ) / 2) ^ t := by
                    gcongr; linarith
          _ = 2 * ‖q‖ ^ (N + 1) := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      exact (norm_add_le _ _).trans (by linarith [h1_le, h2_le])
    have htri : (∑ n ∈ Finset.range (N + 1), a n * q ^ n) -
        (∑ n ∈ Finset.range (N + 1), b n * q ^ n) =
        -(Polynomial.eval₂ (Int.castRingHom ℂ) q (c2PolyNeg N 0) -
          ∑ n ∈ Finset.range (N + 1), a n * q ^ n) +
        (Polynomial.eval₂ (Int.castRingHom ℂ) q (c2PolyNeg N 0) -
          QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 /
            QPochhammer.qPochhammerInf q (q ^ 2) hq2) +
        ((∑' t : ℕ, q ^ (t * (t + 1) / 2)) - ∑ n ∈ Finset.range (N + 1), b n * q ^ n) := by
      rw [← hpsi]; ring
    rw [htri]
    calc ‖-(Polynomial.eval₂ (Int.castRingHom ℂ) q (c2PolyNeg N 0) -
            ∑ n ∈ Finset.range (N + 1), a n * q ^ n) +
          (Polynomial.eval₂ (Int.castRingHom ℂ) q (c2PolyNeg N 0) -
            QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 /
              QPochhammer.qPochhammerInf q (q ^ 2) hq2) +
          ((∑' t : ℕ, q ^ (t * (t + 1) / 2)) - ∑ n ∈ Finset.range (N + 1), b n * q ^ n)‖
        ≤ ‖Polynomial.eval₂ (Int.castRingHom ℂ) q (c2PolyNeg N 0) -
            ∑ n ∈ Finset.range (N + 1), a n * q ^ n‖ +
          ‖Polynomial.eval₂ (Int.castRingHom ℂ) q (c2PolyNeg N 0) -
            QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 /
              QPochhammer.qPochhammerInf q (q ^ 2) hq2‖ +
          ‖(∑' t : ℕ, q ^ (t * (t + 1) / 2)) - ∑ n ∈ Finset.range (N + 1), b n * q ^ n‖ := by
          refine (norm_add_le _ _).trans (by
            gcongr; exact (norm_add_le _ _).trans (by rw [norm_neg]))
      _ ≤ C1 * ‖q‖ ^ (N + 1) + C2 * ‖q‖ ^ (N + 1) + (N + 3 : ℝ) * ‖q‖ ^ (N + 1) := by
          have h2' : ‖Polynomial.eval₂ (Int.castRingHom ℂ) q (c2PolyNeg N 0) -
              QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 /
                QPochhammer.qPochhammerInf q (q ^ 2) hq2‖ ≤ C2 * ‖q‖ ^ (N + 1) := by
            simpa only [zero_pow two_ne_zero, pow_zero, one_mul, mul_zero, zero_add, pow_one]
              using h2
          gcongr
      _ = (C1 + C2 + (N + 3 : ℝ)) * ‖q‖ ^ (N + 1) := by ring
  dsimp only [a, b] at heq
  by_cases h : ∃ t : ℕ, t * (t + 1) / 2 = N
  · simp only [h, ↓reduceIte] at heq ⊢; exact_mod_cast heq
  · simp only [h, ↓reduceIte] at heq ⊢; exact_mod_cast heq

open scoped Classical in
private lemma c2_quad_tail_bound (N : ℕ) (q : ℂ) (hq6 : ‖q‖ < 1 / 6) :
    ‖(∑' k : ℤ, q ^ (4 * k ^ 2 + k).toNat) -
      ∑ n ∈ Finset.range (N + 1),
        (if ∃ k : ℤ, 4 * k ^ 2 + k = n then (1 : ℂ) else 0) * q ^ n‖ ≤
      (2 * N + 7 : ℝ) * ‖q‖ ^ (N + 1) := by
  have hq : ‖q‖ < 1 := by linarith
  have hinj : Function.Injective (fun k : ℤ => (4 * k ^ 2 + k).toNat) := by
    intro k1 k2 h
    dsimp only at h
    have hnn1 : 0 ≤ 4 * k1 ^ 2 + k1 := by nlinarith [sq_nonneg (2 * k1 + 1)]
    have hnn2 : 0 ≤ 4 * k2 ^ 2 + k2 := by nlinarith [sq_nonneg (2 * k2 + 1)]
    have heq_z : 4 * k1 ^ 2 + k1 = 4 * k2 ^ 2 + k2 := by
      have := congrArg (Nat.cast (R := ℤ)) h
      rwa [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2] at this
    have hfac : (k1 - k2) * (4 * (k1 + k2) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> omega
  let qf (k : ℤ) : ℂ := q ^ (4 * k ^ 2 + k).toNat
  have htrunc : ∑ n ∈ Finset.range (N + 1),
      (if ∃ k : ℤ, 4 * k ^ 2 + k = n then (1 : ℂ) else 0) * q ^ n =
      ∑ k ∈ (Finset.Icc (-(N + 1 : ℤ)) (N + 1)).filter
        (fun k : ℤ => (4 * k ^ 2 + k).toNat ≤ N), qf k := by
    symm
    calc ∑ k ∈ (Finset.Icc (-(N + 1 : ℤ)) (N + 1)).filter
          (fun k : ℤ => (4 * k ^ 2 + k).toNat ≤ N), qf k
        = ∑ n ∈ ((Finset.Icc (-(N + 1 : ℤ)) (N + 1)).filter
            (fun k : ℤ => (4 * k ^ 2 + k).toNat ≤ N)).image
            (fun k : ℤ => (4 * k ^ 2 + k).toNat), q ^ n := by
          rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      _ = ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => ∃ k : ℤ, 4 * k ^ 2 + k = n),
            q ^ n := by
          congr 1; ext n
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
          constructor
          · rintro ⟨k, ⟨_, hle⟩, rfl⟩
            have hnn : 0 ≤ 4 * k ^ 2 + k := by nlinarith [sq_nonneg (2 * k + 1)]
            exact ⟨by omega, k, (Int.toNat_of_nonneg hnn).symm⟩
          · rintro ⟨hn, k, hk⟩
            have htoNat : (4 * k ^ 2 + k).toNat = n := by rw [hk, Int.toNat_natCast]
            have hbd : -(N + 1 : ℤ) ≤ k ∧ k ≤ N + 1 := by constructor <;> nlinarith
            exact ⟨k, ⟨hbd, by omega⟩, htoNat⟩
      _ = ∑ n ∈ Finset.range (N + 1),
            (if ∃ k : ℤ, 4 * k ^ 2 + k = (n : ℤ) then (1 : ℂ) else 0) * q ^ n := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
  rw [htrunc]
  have hpos_s : Summable (fun k : ℕ => qf (k : ℤ)) := by
    refine Summable.of_norm_bounded (g := fun k => ‖q‖ ^ k)
      (summable_geometric_of_lt_one (norm_nonneg q) hq) fun k => ?_
    dsimp only [qf]; rw [norm_pow]
    have hto : (4 * (k : ℤ) ^ 2 + k).toNat = 4 * k ^ 2 + k := by
      exact_mod_cast Int.toNat_natCast (4 * k ^ 2 + k)
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have hneg_s : Summable (fun k : ℕ => qf (-((k : ℤ) + 1))) := by
    refine Summable.of_norm_bounded (g := fun k => ‖q‖ ^ k)
      (summable_geometric_of_lt_one (norm_nonneg q) hq) fun k => ?_
    dsimp only [qf]; rw [norm_pow]
    have h1 : 4 * (-((k : ℤ) + 1)) ^ 2 + -((k : ℤ) + 1) =
        ((4 * (k + 1) ^ 2 - (k + 1) : ℕ) : ℤ) := by
      have hle : k + 1 ≤ 4 * (k + 1) ^ 2 := by nlinarith
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [h1, Int.toNat_natCast]
    have hge : k ≤ 4 * (k + 1) ^ 2 - (k + 1) := by
      have : k + (k + 1) ≤ 4 * (k + 1) ^ 2 := by nlinarith
      exact Nat.le_sub_of_add_le this
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hge
  have hz_sum : ∑' k : ℤ, qf k =
      (∑' k : ℕ, qf (k : ℤ)) + ∑' k : ℕ, qf (-((k : ℤ) + 1)) :=
    (HasSum.of_nat_of_neg_add_one (f := qf) hpos_s.hasSum hneg_s.hasSum).tsum_eq
  have hIcc_eq : ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1), qf k =
      (∑ k ∈ Finset.range (N + 2), qf (k : ℤ)) +
      ∑ k ∈ Finset.range (N + 1), qf (-((k : ℤ) + 1)) := by
    have hsplit : Finset.Icc (-(N + 1 : ℤ)) (N + 1) =
        (Finset.range (N + 2)).image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.range (N + 1)).image (fun k : ℕ => -((k : ℤ) + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hx : 0 ≤ x
        · exact Or.inl ⟨x.toNat, by omega, Int.toNat_of_nonneg hx⟩
        · exact Or.inr ⟨(-x - 1).toNat, by omega, by omega⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_union]
    · rw [Finset.sum_image (fun a _ b _ h => by omega),
        Finset.sum_image (fun a _ b _ h => by omega)]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      obtain ⟨a, _, rfl⟩ := hx1; obtain ⟨b, _, hb⟩ := hx2; omega
  let sLe := (Finset.Icc (-(N + 1 : ℤ)) (N + 1)).filter
    (fun k : ℤ => (4 * k ^ 2 + k).toNat ≤ N)
  let sNot := Finset.Icc (-(N + 1 : ℤ)) (N + 1) \ sLe
  have hdiff : (∑' k : ℤ, qf k) - ∑ k ∈ sLe, qf k =
      (∑ k ∈ sNot, qf k) +
      (∑' k : ℕ, qf ((k + (N + 2) : ℕ) : ℤ)) +
      (∑' k : ℕ, qf (-(((k + (N + 1) : ℕ) : ℤ) + 1))) := by
    have hfil : ∑ k ∈ sNot, qf k + ∑ k ∈ sLe, qf k =
        ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1), qf k :=
      Finset.sum_sdiff (Finset.filter_subset _ _)
    rw [hIcc_eq] at hfil
    have h1 := hpos_s.sum_add_tsum_nat_add (N + 2)
    have h2 := hneg_s.sum_add_tsum_nat_add (N + 1)
    rw [hz_sum, ← h1, ← h2]
    have hlin : ∀ (a b s1 s2 t1 t2 : ℂ), b + a = s1 + s2 →
        s1 + t1 + (s2 + t2) - a = b + t1 + t2 := fun _ _ _ _ _ _ h => by linear_combination -h
    exact hlin _ _ _ _ _ _ hfil
  change ‖(∑' k : ℤ, qf k) - ∑ k ∈ sLe, qf k‖ ≤ _
  rw [hdiff]
  have hb1 : ‖∑ k ∈ sNot, qf k‖ ≤ (2 * N + 3 : ℝ) * ‖q‖ ^ (N + 1) := by
    calc ‖∑ k ∈ sNot, qf k‖
        ≤ ∑ k ∈ sNot, ‖qf k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ sNot, ‖q‖ ^ (N + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          dsimp only [qf]; rw [norm_pow]
          have hmem := Finset.mem_sdiff.mp hk
          have hnot : ¬ (4 * k ^ 2 + k).toNat ≤ N := fun hle =>
            hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hle⟩)
          exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      _ ≤ (2 * N + 3 : ℝ) * ‖q‖ ^ (N + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          have hcard : sNot.card ≤ 2 * N + 3 := by
            refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
            rw [Int.card_Icc]; omega
          exact_mod_cast hcard
  have hb2 : ‖∑' k : ℕ, qf ((k + (N + 2) : ℕ) : ℤ)‖ ≤ 2 * ‖q‖ ^ (N + 1) := by
    have hst : Summable (fun k : ℕ => qf ((k + (N + 2) : ℕ) : ℤ)) :=
      hpos_s.comp_injective (fun a b h => by omega)
    have hsg : Summable (fun k : ℕ => ‖q‖ ^ (N + 1) * ((1 : ℝ) / 2) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc ‖∑' k : ℕ, qf ((k + (N + 2) : ℕ) : ℤ)‖
        ≤ ∑' k : ℕ, ‖qf ((k + (N + 2) : ℕ) : ℤ)‖ := norm_tsum_le_tsum_norm hst.norm
      _ ≤ ∑' k : ℕ, ‖q‖ ^ (N + 1) * ((1 : ℝ) / 2) ^ k := by
          refine Summable.tsum_le_tsum (fun k => ?_) hst.norm hsg
          dsimp only [qf]; rw [norm_pow]
          have hge : N + 1 + k ≤ (4 * ((k + (N + 2) : ℕ) : ℤ) ^ 2 + (k + (N + 2) : ℕ)).toNat := by
            have : (4 * ((k + (N + 2) : ℕ) : ℤ) ^ 2 + (k + (N + 2) : ℕ)).toNat =
                4 * (k + (N + 2)) ^ 2 + (k + (N + 2)) := by
              exact_mod_cast Int.toNat_natCast (4 * (k + (N + 2)) ^ 2 + (k + (N + 2)))
            omega
          calc ‖q‖ ^ (4 * ((k + (N + 2) : ℕ) : ℤ) ^ 2 + (k + (N + 2) : ℕ)).toNat
              ≤ ‖q‖ ^ (N + 1 + k) := pow_le_pow_of_le_one (norm_nonneg q) hq.le hge
            _ = ‖q‖ ^ (N + 1) * ‖q‖ ^ k := pow_add _ _ _
            _ ≤ ‖q‖ ^ (N + 1) * ((1 : ℝ) / 2) ^ k := by gcongr; linarith
      _ = 2 * ‖q‖ ^ (N + 1) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hb3 : ‖∑' k : ℕ, qf (-(((k + (N + 1) : ℕ) : ℤ) + 1))‖ ≤ 2 * ‖q‖ ^ (N + 1) := by
    have hst : Summable (fun k : ℕ => qf (-(((k + (N + 1) : ℕ) : ℤ) + 1))) :=
      hneg_s.comp_injective (fun a b h => by omega)
    have hsg : Summable (fun k : ℕ => ‖q‖ ^ (N + 1) * ((1 : ℝ) / 2) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc ‖∑' k : ℕ, qf (-(((k + (N + 1) : ℕ) : ℤ) + 1))‖
        ≤ ∑' k : ℕ, ‖qf (-(((k + (N + 1) : ℕ) : ℤ) + 1))‖ := norm_tsum_le_tsum_norm hst.norm
      _ ≤ ∑' k : ℕ, ‖q‖ ^ (N + 1) * ((1 : ℝ) / 2) ^ k := by
          refine Summable.tsum_le_tsum (fun k => ?_) hst.norm hsg
          dsimp only [qf]; rw [norm_pow]
          have h1 : 4 * (-(((k + (N + 1) : ℕ) : ℤ) + 1)) ^ 2 +
                -(((k + (N + 1) : ℕ) : ℤ) + 1) =
              ((4 * (k + N + 2) ^ 2 - (k + N + 2) : ℕ) : ℤ) := by
            have hle : k + N + 2 ≤ 4 * (k + N + 2) ^ 2 := by nlinarith
            rw [Nat.cast_sub hle]; push_cast; ring
          rw [h1, Int.toNat_natCast]
          have hge : N + 1 + k ≤ 4 * (k + N + 2) ^ 2 - (k + N + 2) := by
            have : (N + 1 + k) + (k + N + 2) ≤ 4 * (k + N + 2) ^ 2 := by nlinarith
            exact Nat.le_sub_of_add_le this
          calc ‖q‖ ^ (4 * (k + N + 2) ^ 2 - (k + N + 2))
              ≤ ‖q‖ ^ (N + 1 + k) := pow_le_pow_of_le_one (norm_nonneg q) hq.le hge
            _ = ‖q‖ ^ (N + 1) * ‖q‖ ^ k := pow_add _ _ _
            _ ≤ ‖q‖ ^ (N + 1) * ((1 : ℝ) / 2) ^ k := by gcongr; linarith
      _ = 2 * ‖q‖ ^ (N + 1) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  calc ‖∑ k ∈ sNot, qf k + ∑' k : ℕ, qf ((k + (N + 2) : ℕ) : ℤ) +
        ∑' k : ℕ, qf (-(((k + (N + 1) : ℕ) : ℤ) + 1))‖
      ≤ ‖∑ k ∈ sNot, qf k‖ + ‖∑' k : ℕ, qf ((k + (N + 2) : ℕ) : ℤ)‖ +
          ‖∑' k : ℕ, qf (-(((k + (N + 1) : ℕ) : ℤ) + 1))‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ (2 * N + 3 : ℝ) * ‖q‖ ^ (N + 1) + 2 * ‖q‖ ^ (N + 1) + 2 * ‖q‖ ^ (N + 1) := by gcongr
    _ = (2 * N + 7 : ℝ) * ‖q‖ ^ (N + 1) := by ring

open scoped Classical in
private lemma c2PolyNeg_sum_coeff (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), c2PolyNeg N j).coeff N =
      if ∃ k : ℤ, 4 * k ^ 2 + k = N then 1 else 0 := by
  let P : Polynomial ℤ := ∑ j ∈ Finset.range (N + 1), c2PolyNeg N j
  let a (n : ℕ) : ℂ := (P.coeff n : ℂ)
  let b (n : ℕ) : ℂ := if ∃ k : ℤ, 4 * k ^ 2 + k = n then 1 else 0
  have heq : a N = b N := by
    refine poly_eq_of_isBigO_pow a b ?_ N le_rfl
    obtain ⟨C1, hC1⟩ := poly_eval_trunc_error P N
    have hC2_ex : ∀ j ∈ Finset.range (N + 1), ∃ C : ℝ, ∀ q : ℂ, (hq6 : ‖q‖ < 1 / 6) →
        ‖Polynomial.eval₂ (Int.castRingHom ℂ) q (c2PolyNeg N j) -
          (-1) ^ j * q ^ (j ^ 2) *
            QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2)
              (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) (by linarith) two_ne_zero) /
            QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2)
              (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) (by linarith) two_ne_zero)‖ ≤
          C * ‖q‖ ^ (N + 1) :=
      fun j hj => c2PolyNeg_eval_approx N j (by have := Finset.mem_range.mp hj; omega)
    choose C2f hC2f using hC2_ex
    let C2 : ℝ := ∑ j ∈ (Finset.range (N + 1)).attach, C2f j.1 j.2
    refine ⟨C1 + C2 + 8 + (2 * N + 7 : ℝ), 1 / 6, by norm_num, fun q hq6 => ?_⟩
    have hq : ‖q‖ < 1 := by linarith
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hq2_le : ‖q ^ 2‖ ≤ 1 / 4 := by rw [norm_pow]; nlinarith [norm_nonneg q]
    have h1 := hC1 q (by linarith)
    let term (j : ℕ) : ℂ := (-1) ^ j * q ^ (j ^ 2) *
      QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2 /
      QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2
    have hterm_norm : ∀ j : ℕ, ‖term j‖ ≤ 4 * ‖q‖ ^ (j ^ 2) := by
      intro j
      dsimp only [term]
      have ha2 : ‖q ^ (2 * j + 2)‖ ≤ 1 / 6 := by
        rw [norm_pow]
        exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : 1 ≤ 2 * j + 2)).trans
          (by rw [pow_one]; linarith)
      have ha1 : ‖q ^ (2 * j + 1)‖ ≤ 1 / 6 := by
        rw [norm_pow]
        exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : 1 ≤ 2 * j + 1)).trans
          (by rw [pow_one]; linarith)
      have hnum : ‖QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2‖ ≤ 2 := by
        have h := norm_qPochhammerInf_sub_one_le
          (by linarith : ‖q ^ (2 * j + 2)‖ ≤ 1 / 2) hq2_le hq2
        have htri := norm_sub_norm_le (QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2) 1
        rw [norm_one] at htri; linarith
      have hden : (1 : ℝ) / 2 ≤ ‖QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2‖ := by
        have h := norm_qPochhammerInf_sub_one_le
          (by linarith : ‖q ^ (2 * j + 1)‖ ≤ 1 / 2) hq2_le hq2
        have htri := norm_sub_norm_le (1 : ℂ)
          (1 - QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2)
        rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri; linarith
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      calc ‖q‖ ^ (j ^ 2) * ‖QPochhammer.qPochhammerInf (q ^ (2 * j + 2)) (q ^ 2) hq2‖ /
            ‖QPochhammer.qPochhammerInf (q ^ (2 * j + 1)) (q ^ 2) hq2‖
          ≤ ‖q‖ ^ (j ^ 2) * 2 / ((1 : ℝ) / 2) := by gcongr
        _ = 4 * ‖q‖ ^ (j ^ 2) := by ring
    have hsum_term : Summable term :=
      Summable.of_norm_bounded (g := fun j => 4 * ‖q‖ ^ j)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 4) fun j =>
          (hterm_norm j).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)) (by norm_num))
    have h2 : ‖Polynomial.eval₂ (Int.castRingHom ℂ) q P - ∑ j ∈ Finset.range (N + 1), term j‖ ≤
        C2 * ‖q‖ ^ (N + 1) := by
      have hev : Polynomial.eval₂ (Int.castRingHom ℂ) q P =
          ∑ j ∈ Finset.range (N + 1), Polynomial.eval₂ (Int.castRingHom ℂ) q (c2PolyNeg N j) := by
        change Polynomial.eval₂RingHom (Int.castRingHom ℂ) q P = _
        rw [map_sum]; rfl
      rw [hev, ← Finset.sum_sub_distrib, ← Finset.sum_attach (Finset.range (N + 1))]
      calc ‖∑ j ∈ (Finset.range (N + 1)).attach,
            (Polynomial.eval₂ (Int.castRingHom ℂ) q (c2PolyNeg N j.1) - term j.1)‖
          ≤ ∑ j ∈ (Finset.range (N + 1)).attach,
              ‖Polynomial.eval₂ (Int.castRingHom ℂ) q (c2PolyNeg N j.1) - term j.1‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ (Finset.range (N + 1)).attach, C2f j.1 j.2 * ‖q‖ ^ (N + 1) :=
            Finset.sum_le_sum fun j _ => hC2f j.1 j.2 q hq6
        _ = C2 * ‖q‖ ^ (N + 1) := (Finset.sum_mul _ _ _).symm
    have h3 : ‖(∑' j : ℕ, term j) - ∑ j ∈ Finset.range (N + 1), term j‖ ≤
        8 * ‖q‖ ^ (N + 1) := by
      rw [← hsum_term.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
      have hst : Summable (fun j : ℕ => term (j + (N + 1))) :=
        hsum_term.comp_injective (fun a b h => by omega)
      have hsg : Summable (fun j : ℕ => 4 * ‖q‖ ^ (N + 1) * ((1 : ℝ) / 2) ^ j) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      calc ‖∑' j : ℕ, term (j + (N + 1))‖
          ≤ ∑' j : ℕ, ‖term (j + (N + 1))‖ := norm_tsum_le_tsum_norm hst.norm
        _ ≤ ∑' j : ℕ, 4 * ‖q‖ ^ (N + 1) * ((1 : ℝ) / 2) ^ j := by
            refine Summable.tsum_le_tsum (fun j => ?_) hst.norm hsg
            calc ‖term (j + (N + 1))‖
                ≤ 4 * ‖q‖ ^ ((j + (N + 1)) ^ 2) := hterm_norm _
              _ ≤ 4 * ‖q‖ ^ (N + 1 + j) :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)) (by norm_num)
              _ = 4 * ‖q‖ ^ (N + 1) * ‖q‖ ^ j := by rw [pow_add]; ring
              _ ≤ 4 * ‖q‖ ^ (N + 1) * ((1 : ℝ) / 2) ^ j :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg q) (by linarith) j) (by positivity)
        _ = 8 * ‖q‖ ^ (N + 1) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hid := c2_analytic_identity q hq
    have h4 := c2_quad_tail_bound N q hq6
    have htri : (∑ n ∈ Finset.range (N + 1), a n * q ^ n) -
        (∑ n ∈ Finset.range (N + 1), b n * q ^ n) =
        -(Polynomial.eval₂ (Int.castRingHom ℂ) q P - ∑ n ∈ Finset.range (N + 1), a n * q ^ n) +
        (Polynomial.eval₂ (Int.castRingHom ℂ) q P - ∑ j ∈ Finset.range (N + 1), term j) -
        ((∑' j : ℕ, term j) - ∑ j ∈ Finset.range (N + 1), term j) +
        ((∑' k : ℤ, q ^ (4 * k ^ 2 + k).toNat) - ∑ n ∈ Finset.range (N + 1), b n * q ^ n) := by
      have hid' : ∑' j : ℕ, term j = ∑' k : ℤ, q ^ (4 * k ^ 2 + k).toNat := hid
      rw [hid']; ring
    rw [htri]
    calc ‖-(Polynomial.eval₂ (Int.castRingHom ℂ) q P - ∑ n ∈ Finset.range (N + 1), a n * q ^ n) +
          (Polynomial.eval₂ (Int.castRingHom ℂ) q P - ∑ j ∈ Finset.range (N + 1), term j) -
          ((∑' j : ℕ, term j) - ∑ j ∈ Finset.range (N + 1), term j) +
          ((∑' k : ℤ, q ^ (4 * k ^ 2 + k).toNat) - ∑ n ∈ Finset.range (N + 1), b n * q ^ n)‖
        ≤ ‖Polynomial.eval₂ (Int.castRingHom ℂ) q P - ∑ n ∈ Finset.range (N + 1), a n * q ^ n‖ +
          ‖Polynomial.eval₂ (Int.castRingHom ℂ) q P - ∑ j ∈ Finset.range (N + 1), term j‖ +
          ‖(∑' j : ℕ, term j) - ∑ j ∈ Finset.range (N + 1), term j‖ +
          ‖(∑' k : ℤ, q ^ (4 * k ^ 2 + k).toNat) - ∑ n ∈ Finset.range (N + 1), b n * q ^ n‖ := by
          refine (norm_add_le _ _).trans (by
            gcongr
            exact (norm_sub_le _ _).trans (by
              gcongr
              exact (norm_add_le _ _).trans (by rw [norm_neg])))
      _ ≤ C1 * ‖q‖ ^ (N + 1) + C2 * ‖q‖ ^ (N + 1) + 8 * ‖q‖ ^ (N + 1) +
            (2 * N + 7 : ℝ) * ‖q‖ ^ (N + 1) := by gcongr
      _ = (C1 + C2 + 8 + (2 * N + 7 : ℝ)) * ‖q‖ ^ (N + 1) := by ring
  dsimp only [a, b, P] at heq
  by_cases h : ∃ k : ℤ, 4 * k ^ 2 + k = N
  · simp only [h, ↓reduceIte] at heq ⊢; exact_mod_cast heq
  · simp only [h, ↓reduceIte] at heq ⊢; exact_mod_cast heq

/-- **Parity of $c_2(pn + r)$ for primes $p \ge 5$.** Let $c_2(m)$ be the number of partitions of
$m$ for which there is an integer $j$ with $1 \le j \le m$ such that $j$ appears exactly $j$
times, every part other than $j$ is at least $2j + 1$, and every even part that is at least
$2j + 2$ appears only once. Let $p \ge 5$ be a prime and let $r$ be an integer with
$1 \le r \le p - 1$ such that neither $16r + 1$ nor $8r + 1$ is a square modulo $p$. Then
$c_2(pn + r)$ is even for every integer $n \ge 0$.

Here $0$ counts as a square modulo $p$, so the hypothesis says that $16r + 1$ and $8r + 1$ are
quadratic nonresidues modulo $p$.

Source: John Greene and James A. Sellers, *Extending Recent Parity Results of Nyirenda and
Mugwangwavari for Partitions with Initial Repetitions*, INTEGERS 25 (2025), Article A32,
Theorem 4 (`integers-2025-A32-thm-4`). -/
public theorem initialRepetitionsC2_prime_mul_add_even (p r n : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hr : r ∈ Finset.Icc 1 (p - 1))
    (h16 : ¬ IsSquare ((16 * r + 1 : ℕ) : ZMod p)) (h8 : ¬ IsSquare ((8 * r + 1 : ℕ) : ZMod p)) :
    Even (initialRepetitionsC2 (p * n + r)) := by
  have _ : p.Prime ∧ 5 ≤ p ∧ r ∈ Finset.Icc 1 (p - 1) := ⟨hp, hp5, hr⟩
  let N := p * n + r
  have hno_tri : ¬ ∃ t : ℕ, t * (t + 1) / 2 = N := by
    rintro ⟨t, ht⟩
    apply h8
    refine ⟨(2 * t + 1 : ℕ), ?_⟩
    have he : 2 * (t * (t + 1) / 2) = t * (t + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd
    have hnat : 8 * N + 1 = (2 * t + 1) * (2 * t + 1) := by nlinarith
    have hcast := congrArg (Nat.cast (R := ZMod p)) hnat
    have h8eq : ((8 * r + 1 : ℕ) : ZMod p) = ((8 * N + 1 : ℕ) : ZMod p) := by
      simp only [N, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self, zero_mul,
        zero_add]
    rw [h8eq, hcast, Nat.cast_mul]
  have hno_quad : ¬ ∃ k : ℤ, 4 * k ^ 2 + k = N := by
    rintro ⟨k, hk⟩
    apply h16
    refine ⟨(8 * k + 1 : ℤ), ?_⟩
    have hint : (16 * (N : ℤ) + 1 : ℤ) = (8 * k + 1) * (8 * k + 1) := by linarith
    have hcast := congrArg (Int.cast (R := ZMod p)) hint
    have h16eq : ((16 * r + 1 : ℕ) : ZMod p) = ((16 * (N : ℤ) + 1 : ℤ) : ZMod p) := by
      simp only [N, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Int.cast_add,
        Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat, ZMod.natCast_self,
        zero_mul, zero_add]
    rw [h16eq, hcast, Int.cast_mul]
  have h0 : (c2PolyNeg N 0).coeff N = 0 := by rw [c2PolyNeg_zero_coeff]; simp [hno_tri]
  have hsum : (∑ j ∈ Finset.range (N + 1), c2PolyNeg N j).coeff N = 0 := by
    rw [c2PolyNeg_sum_coeff]; simp [hno_quad]
  have hsplit : (∑ j ∈ Finset.range (N + 1), c2PolyNeg N j).coeff N =
      (c2PolyNeg N 0).coeff N + ∑ j ∈ Finset.Icc 1 N, (c2PolyNeg N j).coeff N := by
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < N + 1), Polynomial.coeff_add]
    congr 1
    have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
    change Polynomial.lcoeff ℤ N _ = _
    rw [map_sum]; rfl
  have hneg_Icc : ∑ j ∈ Finset.Icc 1 N, (c2PolyNeg N j).coeff N = 0 := by linarith
  have hmod2 : ((initialRepetitionsC2 N : ℤ) : ZMod 2) = 0 := by
    rw [c2_eq_sum_c2PolyPos_coeff N, Int.cast_sum]
    have hcongr : ∀ j ∈ Finset.Icc 1 N,
        (((c2PolyPos N j).coeff N : ℤ) : ZMod 2) = (((c2PolyNeg N j).coeff N : ℤ) : ZMod 2) := by
      intro j _
      have h := congrArg (fun P => P.coeff N) (c2PolyPos_map_zmod2 N j)
      simpa only [Polynomial.coeff_map, eq_intCast] using h
    rw [Finset.sum_congr rfl hcongr, ← Int.cast_sum, hneg_Icc, Int.cast_zero]
  have hnat2 : ((initialRepetitionsC2 N : ℕ) : ZMod 2) = 0 := by exact_mod_cast hmod2
  rw [ZMod.natCast_eq_zero_iff] at hnat2
  exact even_iff_two_dvd.mpr hnat2

/-- **Parity of $c_2(5n + 2)$.** Let $c_2(m)$ be the number of partitions of $m$ for which there
is an integer $j$ with $1 \le j \le m$ such that $j$ appears exactly $j$ times, every part other
than $j$ is at least $2j + 1$, and every even part that is at least $2j + 2$ appears only once.
Nyirenda and Mugwangwavari: for every integer $n \ge 0$, the number $c_2(5n + 2)$ is even.

Source: John Greene and James A. Sellers, *Extending Recent Parity Results of Nyirenda and
Mugwangwavari for Partitions with Initial Repetitions*, INTEGERS 25 (2025), Article A32,
Theorem 3 (`integers-2025-A32-thm-3`). -/
public theorem initialRepetitionsC2_five_mul_add_two_even (n : ℕ) :
    Even (initialRepetitionsC2 (5 * n + 2)) :=
  initialRepetitionsC2_prime_mul_add_even 5 2 n (by decide) le_rfl (by decide)
    (by decide) (by decide)

/-! ### Stage 3A: Jacobi triple product, pentagonal theorem, and Watson's quintuple product -/

private lemma summable_int_quad_pow {Q : ℂ} (hQ : ‖Q‖ < 1) {a : ℤ} (ha : 0 < a) (b c : ℤ)
    (z : ℂ) (hz : z ≠ 0) (d : ℤ) :
    Summable (fun n : ℤ => (-1 : ℂ) ^ n * Q ^ (a * n ^ 2 + b * n + c).toNat * z ^ (d * n)) := by
  -- Use `HasSum.of_nat_of_neg_add_one` / ratio-comparison on `ℕ` halves!
  let f (n : ℤ) : ℂ := (-1 : ℂ) ^ n * Q ^ (a * n ^ 2 + b * n + c).toNat * z ^ (d * n)
  -- For `‖Q‖ < 1` and `‖z‖ > 0`, pick `M` so `‖Q‖^(a*n^2+b*n+c) * ‖z‖^(d*n) ≤ (1/2)^n` for `n ≥ M`.
  have hQ_pos_or : Q = 0 ∨ 0 < ‖Q‖ := by
    by_cases h0 : Q = 0
    · exact Or.inl h0
    · exact Or.inr (norm_pos_iff.mpr h0)
  rcases hQ_pos_or with rfl | hQpos
  · -- `Q = 0`: finitely supported!
    have hfin : (Function.support f).Finite := by
      refine (Set.finite_Icc (-(Int.natAbs b + Int.natAbs c + 2 : ℤ))
        (Int.natAbs b + Int.natAbs c + 2)).subset fun n hn => ?_
      simp only [Function.mem_support, ne_eq, f] at hn
      have h0 : (a * n ^ 2 + b * n + c).toNat = 0 := by
        by_contra hne
        apply hn
        simp [zero_pow hne]
      have hle : a * n ^ 2 + b * n + c ≤ 0 := by omega
      simp only [Set.mem_Icc]
      have hbn : -((Int.natAbs b : ℤ) * |n|) ≤ b * n := by
        have h1 := neg_abs_le (b * n)
        rw [abs_mul, Int.abs_eq_natAbs b] at h1
        linarith
      have hcn : -(Int.natAbs c : ℤ) ≤ c := by
        have h1 := neg_abs_le c
        rw [Int.abs_eq_natAbs c] at h1
        linarith
      have h1 : n ^ 2 ≤ a * n ^ 2 := by nlinarith [sq_nonneg n]
      have h2 : |n| ^ 2 = n ^ 2 := sq_abs n
      have h3 : |n| ≤ (Int.natAbs b : ℤ) + (Int.natAbs c : ℤ) + 2 := by nlinarith [abs_nonneg n]
      constructor <;> linarith [le_abs_self n, neg_le_abs n]
    exact summable_of_ne_finset_zero (s := hfin.toFinset) fun n hn => by
      by_contra hne; exact hn (hfin.mem_toFinset.mpr hne)
  · -- `0 < ‖Q‖ < 1`: for each sign, compare with `(1/2)^n` eventually!
    have hnorm_f : ∀ n : ℤ, ‖f n‖ = ‖Q‖ ^ (a * n ^ 2 + b * n + c).toNat * ‖z‖ ^ (d * n) := by
      intro n
      dsimp only [f]
      rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow,
        norm_zpow]
    -- Show `‖Q‖ ^ k * C ^ n ≤ (1/2)^n` for large `n`:
    have hhalf : ∀ (s : ℤ) (hs : s = 1 ∨ s = -1),
        Summable (fun n : ℕ => f (s * (n : ℤ))) := by
      intro s hs
      have hQ_tend : Filter.Tendsto (fun k : ℕ => ‖Q‖ ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ
      let R : ℝ := max (‖z‖ ^ (Int.natAbs d)) ((‖z‖⁻¹) ^ (Int.natAbs d))
      have hRpos : 0 < R := lt_max_of_lt_left (pow_pos (norm_pos_iff.mpr hz) _)
      have hQ_small : ∃ K : ℕ, ‖Q‖ ^ K * R ≤ 1 / 2 := by
        have hlt : 0 < (1 / 2) / R := div_pos (by norm_num) hRpos
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hQ_tend) ((1 / 2) / R) hlt
        refine ⟨K, ?_⟩
        have h1 := hK K le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg Q) K)] at h1
        exact (le_div_iff₀ hRpos).mp h1.le
      obtain ⟨K, hK⟩ := hQ_small
      -- For `n ≥ M := K + Int.natAbs b + Int.natAbs c + 1`, `a * (s*n)^2 + b*(s*n) + c ≥ K * n`!
      let M : ℕ := K + Int.natAbs b + Int.natAbs c + 1
      rw [← summable_nat_add_iff M]
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((1 : ℝ) / 2) ^ (n + M))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (fun x y h => by omega)) fun n => ?_
      rw [hnorm_f]
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hquad : ((K * (n + M) : ℕ) : ℤ) ≤
          a * (s * (n + M : ℕ)) ^ 2 + b * (s * (n + M : ℕ)) + c := by
        have h1 : (s * ((n + M : ℕ) : ℤ)) ^ 2 = ((n + M : ℕ) : ℤ) ^ 2 := by
          rw [mul_pow, hs2, one_mul]
        rw [h1]
        have hbn : -((Int.natAbs b : ℤ) * (n + M : ℕ)) ≤ b * (s * (n + M : ℕ)) := by
          have h1 := neg_abs_le (b * (s * (n + M : ℕ)))
          have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> decide
          rw [abs_mul, abs_mul, habs_s, one_mul, Int.abs_eq_natAbs b,
            abs_of_nonneg (Nat.cast_nonneg (n + M))] at h1
          linarith
        have hcn : -(Int.natAbs c : ℤ) ≤ c := by
          have h1 := neg_abs_le c; rw [Int.abs_eq_natAbs c] at h1; linarith
        have ha1 : ((n + M : ℕ) : ℤ) ^ 2 ≤ a * ((n + M : ℕ) : ℤ) ^ 2 := by nlinarith
        have hnm : (K : ℤ) + (Int.natAbs b : ℤ) + (Int.natAbs c : ℤ) + 1 ≤ ((n + M : ℕ) : ℤ) := by
          omega
        have h1_le : (1 : ℤ) ≤ ((n + M : ℕ) : ℤ) := by omega
        have hsq : ((K : ℤ) + (Int.natAbs b : ℤ) + (Int.natAbs c : ℤ) + 1) * ((n + M : ℕ) : ℤ) ≤
            ((n + M : ℕ) : ℤ) ^ 2 := by nlinarith
        rw [Nat.cast_mul]
        nlinarith
      have htoNat : K * (n + M) ≤
          (a * (s * (n + M : ℕ)) ^ 2 + b * (s * (n + M : ℕ)) + c).toNat := by
        omega
      have hz_le : ‖z‖ ^ (d * (s * (n + M : ℕ))) ≤ R ^ (n + M) := by
        have hzn : ‖z‖ ^ (d * (s * (n + M : ℕ))) = (‖z‖ ^ (d * s)) ^ (n + M) := by
          rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
        rw [hzn]
        refine pow_le_pow_left₀ (zpow_nonneg (norm_nonneg z) _) ?_ (n + M)
        have habs_ds : Int.natAbs (d * s) = Int.natAbs d := by
          rcases hs with rfl | rfl <;> simp
        by_cases hds : 0 ≤ d * s
        · have habs : (d * s).toNat = Int.natAbs d := by
            rw [← habs_ds]; omega
          have hpow : ‖z‖ ^ (d * s) = ‖z‖ ^ (Int.natAbs d) := by
            rw [← habs, ← zpow_natCast, Int.toNat_of_nonneg hds]
          rw [hpow]; exact le_max_left _ _
        · have habs : (-(d * s)).toNat = Int.natAbs d := by
            rw [← habs_ds]; omega
          have hpow : ‖z‖ ^ (d * s) = (‖z‖⁻¹) ^ (Int.natAbs d) := by
            rw [← habs, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_zpow,
              inv_inv]
          rw [hpow]; exact le_max_right _ _
      calc ‖Q‖ ^ (a * (s * (n + M : ℕ)) ^ 2 + b * (s * (n + M : ℕ)) + c).toNat *
            ‖z‖ ^ (d * (s * (n + M : ℕ)))
          ≤ ‖Q‖ ^ (K * (n + M)) * R ^ (n + M) :=
            mul_le_mul (pow_le_pow_of_le_one (norm_nonneg Q) hQ.le htoNat) hz_le
              (zpow_nonneg (norm_nonneg z) _) (pow_nonneg (norm_nonneg Q) _)
        _ = (‖Q‖ ^ K * R) ^ (n + M) := by rw [pow_mul, mul_pow]
        _ ≤ ((1 : ℝ) / 2) ^ (n + M) := pow_le_pow_left₀ (by positivity) hK _
    have hpos : Summable (fun n : ℕ => f (n : ℤ)) := by
      simpa only [one_mul] using hhalf 1 (Or.inl rfl)
    have hneg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by
      have h1 := hhalf (-1) (Or.inr rfl)
      refine (h1.comp_injective Nat.succ_injective).congr fun n => ?_
      dsimp only [Function.comp_apply]; congr 1; push_cast; ring
    exact (HasSum.of_nat_of_neg_add_one (f := f) hpos.hasSum hneg.hasSum).summable

private lemma jtp_product_form (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    QPochhammer.qPochhammerInf Q Q hQ * QPochhammer.qPochhammerInf z Q hQ *
        QPochhammer.qPochhammerInf (Q / z) Q hQ =
      ∑' j : ℤ, (-1 : ℂ) ^ j * Q ^ (j * (j - 1) / 2).toNat * z ^ j := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    have h00 : QPochhammer.qPochhammerInf (0 : ℂ) 0 hQ = 1 := by
      rw [← euler_two 0 0 hQ]
      rw [tsum_eq_single 0]
      · simp [qPochFinC_zero]
      · intro j hj; simp [zero_pow hj]
    have hz0 : QPochhammer.qPochhammerInf z 0 hQ = 1 - z := by
      rw [qPochhammerInf_succ z 0 hQ, mul_zero, h00, mul_one]
    rw [zero_div, h00, hz0, one_mul, mul_one]
    -- RHS has only `j = 0` and `j = 1` nonzero!
    have hsum_eq : ∑' j : ℤ, (-1 : ℂ) ^ j * (0 : ℂ) ^ (j * (j - 1) / 2).toNat * z ^ j =
        ∑ j ∈ ({0, 1} : Finset ℤ), (-1 : ℂ) ^ j * (0 : ℂ) ^ (j * (j - 1) / 2).toNat * z ^ j := by
      refine tsum_eq_sum fun j hj => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hpos : 0 < (j * (j - 1) / 2).toNat := by
        have h2 : 2 ≤ j * (j - 1) := by
          rcases lt_or_gt_of_ne hj.1 with hlt | hgt
          · nlinarith
          · have : 2 ≤ j := by omega
            nlinarith
        omega
      simp [zero_pow (Nat.ne_of_gt hpos)]
    rw [hsum_eq, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    norm_num; ring
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq Q (by decide : 0 < 2)
    have hx0 : x ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hx; exact hQ0 hx.symm
    have hx_norm : ‖x‖ < 1 := by
      have hsq : ‖x‖ ^ 2 < 1 := by rw [← norm_pow, hx]; exact hQ
      nlinarith [norm_nonneg x]
    have hjtp := (MetaMathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct.jacobi_triple_product
      (-z / x) x (div_ne_zero (neg_ne_zero.mpr hz) hx0) hx_norm).2.2
    have hprod_eq : ∏' n : ℕ, (1 - x ^ (2 * n + 2)) * (1 + (-z / x) * x ^ (2 * n + 1)) *
          (1 + (-z / x)⁻¹ * x ^ (2 * n + 1)) =
        QPochhammer.qPochhammerInf Q Q hQ * QPochhammer.qPochhammerInf z Q hQ *
          QPochhammer.qPochhammerInf (Q / z) Q hQ := by
      have h1 := QPochhammer.hasProd_qPochhammerInf Q Q hQ
      have h2 := QPochhammer.hasProd_qPochhammerInf z Q hQ
      have h3 := QPochhammer.hasProd_qPochhammerInf (Q / z) Q hQ
      have hm := (h1.mul h2).mul h3
      have hfn : ∀ n : ℕ, (1 - Q * Q ^ n) * (1 - z * Q ^ n) * (1 - Q / z * Q ^ n) =
          (1 - x ^ (2 * n + 2)) * (1 + (-z / x) * x ^ (2 * n + 1)) *
            (1 + (-z / x)⁻¹ * x ^ (2 * n + 1)) := by
        intro n
        have hQn : Q ^ n = x ^ (2 * n) := by rw [← hx, ← pow_mul]
        have hx21 : x ^ (2 * n + 1) = x * x ^ (2 * n) := by rw [pow_succ']
        have hx22 : x ^ (2 * n + 2) = Q * x ^ (2 * n) := by
          rw [show 2 * n + 2 = 2 + 2 * n by omega, pow_add, hx]
        rw [hQn, hx21, hx22]
        field_simp [hx0, hz]
        rw [← hx]; ring
      simpa only [hfn, QPochhammer.qPochhammerInf, QPochhammer.qPochhammerInfRaw] using
        hm.tprod_eq
    rw [hprod_eq] at hjtp
    rw [← hjtp]
    refine tsum_congr fun j => ?_
    have h1 : (j * j).toNat = 2 * (j * (j - 1) / 2).toNat + j := by
      have hev : 2 ∣ j * (j - 1) := by
        rcases Int.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
      have hnn : 0 ≤ j * (j - 1) := by
        rcases le_or_gt j 0 with hle | hgt <;> nlinarith
      have hdiv : 2 * (j * (j - 1) / 2) = j * (j - 1) := Int.mul_ediv_cancel' hev
      have hnn2 : 0 ≤ j * (j - 1) / 2 := Int.ediv_nonneg hnn (by decide)
      have hto : ((j * (j - 1) / 2).toNat : ℤ) = j * (j - 1) / 2 := Int.toNat_of_nonneg hnn2
      have hjj : ((j * j).toNat : ℤ) = j * j := Int.toNat_of_nonneg (mul_self_nonneg j)
      linarith
    have hxpow : (-z / x) ^ j * x ^ (j * j).toNat =
        (-1 : ℂ) ^ j * Q ^ (j * (j - 1) / 2).toNat * z ^ j := by
      have h1z : ((j * j).toNat : ℤ) = 2 * ((j * (j - 1) / 2).toNat : ℤ) + j := h1
      rw [div_zpow, neg_eq_neg_one_mul, mul_zpow, ← zpow_natCast x (j * j).toNat, h1z,
        zpow_add₀ hx0, zpow_mul, show x ^ (2 : ℤ) = Q from by rw [zpow_ofNat, hx], zpow_natCast]
      field_simp [zpow_ne_zero j hx0]
    exact hxpow

private lemma pentagonal_analytic (Q : ℂ) (hQ : ‖Q‖ < 1) :
    QPochhammer.qPochhammerInf Q Q hQ =
      ∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (n * (3 * n + 1) / 2).toNat := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    have h00 : QPochhammer.qPochhammerInf (0 : ℂ) 0 hQ = 1 := by
      rw [← euler_two 0 0 hQ, tsum_eq_single 0]
      · simp [qPochFinC_zero]
      · intro j hj; simp [zero_pow hj]
    rw [h00]
    symm
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro n hn
      have hpos : 0 < (n * (3 * n + 1) / 2).toNat := by
        have h2 : 2 ≤ n * (3 * n + 1) := by
          rcases lt_or_gt_of_ne hn with hlt | hgt <;> nlinarith
        omega
      simp [zero_pow (Nat.ne_of_gt hpos)]
  · have hQ3 : ‖Q ^ 3‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ (by decide)
    have hjtp := jtp_product_form (Q ^ 3) Q hQ3 hQ0
    have hsplit : QPochhammer.qPochhammerInf Q Q hQ =
        QPochhammer.qPochhammerInf Q (Q ^ 3) hQ3 *
          QPochhammer.qPochhammerInf (Q ^ 2) (Q ^ 3) hQ3 *
          QPochhammer.qPochhammerInf (Q ^ 3) (Q ^ 3) hQ3 := by
      have h := QPochhammer.qPochhammerInfRaw_split Q Q hQ 3
      simp only [Fin.prod_univ_three, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
        Fin.val_two, ← sq, show Q * Q ^ 2 = Q ^ 3 by ring] at h
      simpa only [QPochhammer.qPochhammerInf] using h
    have hdiv : Q ^ 3 / Q = Q ^ 2 := by field_simp [hQ0]
    rw [hdiv] at hjtp
    rw [hsplit, show QPochhammer.qPochhammerInf Q (Q ^ 3) hQ3 *
        QPochhammer.qPochhammerInf (Q ^ 2) (Q ^ 3) hQ3 *
        QPochhammer.qPochhammerInf (Q ^ 3) (Q ^ 3) hQ3 =
        QPochhammer.qPochhammerInf (Q ^ 3) (Q ^ 3) hQ3 *
          QPochhammer.qPochhammerInf Q (Q ^ 3) hQ3 *
          QPochhammer.qPochhammerInf (Q ^ 2) (Q ^ 3) hQ3 by ring, hjtp]
    -- Reindex `j ↦ -n` so `3 * j * (j - 1) / 2 + j = n * (3 * n + 1) / 2`:
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n => ?_
    simp only [Equiv.neg_apply]
    have hsign : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
      have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
      have hinv : (-1 : ℂ) ^ n = ((-1 : ℂ) ^ n)⁻¹ := by
        rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [show k + k = 2 * k by ring, zpow_mul, hsq, one_zpow, inv_one]
        · rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, hsq, one_zpow]; norm_num
      rw [zpow_neg, ← hinv]
    have hev1 : 2 ∣ (-n) * (-n - 1) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(-k) * (-(k + k) - 1), by ring⟩
      · exact ⟨-(2 * k + 1) * (-k - 1), by ring⟩
    have hev2 : 2 ∣ n * (3 * n + 1) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (3 * (k + k) + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
    have hnn1 : 0 ≤ (-n) * (-n - 1) / 2 := by
      apply Int.ediv_nonneg _ (by decide)
      rcases le_or_gt 0 n with h | h
      · nlinarith
      · have : n ≤ -1 := by omega
        nlinarith
    have hnn2 : 0 ≤ n * (3 * n + 1) / 2 := by
      apply Int.ediv_nonneg _ (by decide)
      rcases le_or_gt 0 n with h | h
      · nlinarith
      · have : n ≤ -1 := by omega
        nlinarith
    have h1 : 2 * ((-n) * (-n - 1) / 2) = (-n) * (-n - 1) := Int.mul_ediv_cancel' hev1
    have h2 : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := Int.mul_ediv_cancel' hev2
    have hto1 : (((-n) * (-n - 1) / 2).toNat : ℤ) = (-n) * (-n - 1) / 2 := Int.toNat_of_nonneg hnn1
    have hto2 : ((n * (3 * n + 1) / 2).toNat : ℤ) = n * (3 * n + 1) / 2 := Int.toNat_of_nonneg hnn2
    rw [hsign, ← pow_mul, mul_assoc, ← zpow_natCast Q, ← zpow_add₀ hQ0, ← zpow_natCast Q]
    congr 2
    push_cast; linarith

private lemma watson_quintuple_product (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    QPochhammer.qPochhammerInf Q Q hQ * QPochhammer.qPochhammerInf z Q hQ *
        QPochhammer.qPochhammerInf (Q / z) Q hQ *
        QPochhammer.qPochhammerInf (Q * z ^ 2) (Q ^ 2)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ two_ne_zero) *
        QPochhammer.qPochhammerInf (Q / z ^ 2) (Q ^ 2)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ two_ne_zero) =
      ∑' n : ℤ, Q ^ (n * (3 * n + 1) / 2).toNat * (z ^ (-3 * n) - z ^ (3 * n + 1)) := by
  have hQ2 : ‖Q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ two_ne_zero
  -- Define the explicit Cauchy-product coefficient `S(m)`:
  let S (m : ℤ) : ℂ :=
    ∑' k : ℤ, (-1 : ℂ) ^ (m - k) * Q ^ ((m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2).toNat
  -- Key exponent identity: `(m - 2k)(m - 2k - 1)/2 + k^2 = 3k^2 - (2m - 1)k + m(m - 1)/2 ≥ 0`.
  have hS_exp_nn : ∀ m k : ℤ, 0 ≤ (m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2 := by
    intro m k
    have h1 : 0 ≤ (m - 2 * k) * (m - 2 * k - 1) := by
      rcases le_or_gt (m - 2 * k) 0 with h | h <;> nlinarith
    have h2 : 0 ≤ (m - 2 * k) * (m - 2 * k - 1) / 2 := Int.ediv_nonneg h1 (by decide)
    nlinarith [sq_nonneg k]
  -- 1. Product of two Jacobi triple products equals `∑' m : ℤ, S m * w ^ m` for any `w ≠ 0`:
  have hJ_mul_eq : ∀ w : ℂ, w ≠ 0 →
      QPochhammer.qPochhammerInf Q Q hQ * QPochhammer.qPochhammerInf w Q hQ *
        QPochhammer.qPochhammerInf (Q / w) Q hQ *
        (QPochhammer.qPochhammerInf (Q ^ 2) (Q ^ 2) hQ2 *
          QPochhammer.qPochhammerInf (Q * w ^ 2) (Q ^ 2) hQ2 *
          QPochhammer.qPochhammerInf (Q / w ^ 2) (Q ^ 2) hQ2) =
      ∑' m : ℤ, S m * w ^ m := by
    intro w hw
    have hJ1w := jtp_product_form Q w hQ hw
    have hJ2w : QPochhammer.qPochhammerInf (Q ^ 2) (Q ^ 2) hQ2 *
        QPochhammer.qPochhammerInf (Q * w ^ 2) (Q ^ 2) hQ2 *
        QPochhammer.qPochhammerInf (Q / w ^ 2) (Q ^ 2) hQ2 =
        ∑' k : ℤ, (-1 : ℂ) ^ k * Q ^ (k ^ 2).toNat * w ^ (2 * k) := by
      have hj := (MetaMathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct.jacobi_triple_product
        (-(w ^ 2)) Q (neg_ne_zero.mpr (pow_ne_zero 2 hw)) hQ).2.2
      have hprod : ∏' n : ℕ, (1 - Q ^ (2 * n + 2)) * (1 + -(w ^ 2) * Q ^ (2 * n + 1)) *
            (1 + (-(w ^ 2))⁻¹ * Q ^ (2 * n + 1)) =
          QPochhammer.qPochhammerInf (Q ^ 2) (Q ^ 2) hQ2 *
            QPochhammer.qPochhammerInf (Q * w ^ 2) (Q ^ 2) hQ2 *
            QPochhammer.qPochhammerInf (Q / w ^ 2) (Q ^ 2) hQ2 := by
        have hm := ((QPochhammer.hasProd_qPochhammerInf (Q ^ 2) (Q ^ 2) hQ2).mul
          (QPochhammer.hasProd_qPochhammerInf (Q * w ^ 2) (Q ^ 2) hQ2)).mul
          (QPochhammer.hasProd_qPochhammerInf (Q / w ^ 2) (Q ^ 2) hQ2)
        have hfn : ∀ n : ℕ, (1 - Q ^ 2 * (Q ^ 2) ^ n) * (1 - Q * w ^ 2 * (Q ^ 2) ^ n) *
              (1 - Q / w ^ 2 * (Q ^ 2) ^ n) =
            (1 - Q ^ (2 * n + 2)) * (1 + -(w ^ 2) * Q ^ (2 * n + 1)) *
              (1 + (-(w ^ 2))⁻¹ * Q ^ (2 * n + 1)) := by
          intro n
          have hQ2n : (Q ^ 2) ^ n = Q ^ (2 * n) := (pow_mul Q 2 n).symm
          rw [hQ2n, show Q ^ (2 * n + 2) = Q ^ 2 * Q ^ (2 * n) by
            rw [← pow_add]; congr 1; omega,
            show Q ^ (2 * n + 1) = Q * Q ^ (2 * n) by rw [← pow_succ']]
          field_simp [pow_ne_zero 2 hw]; ring
        simpa only [hfn, QPochhammer.qPochhammerInf, QPochhammer.qPochhammerInfRaw] using
          hm.tprod_eq
      rw [hprod] at hj; rw [← hj]
      refine tsum_congr fun k => ?_
      rw [neg_eq_neg_one_mul, mul_zpow, show (w ^ 2) ^ k = w ^ (2 * k) from by
        rw [← zpow_ofNat w 2, ← zpow_mul], show k * k = k ^ 2 by ring]
      ring
    have hsum1w : Summable (fun j : ℤ => (-1 : ℂ) ^ j * Q ^ (j * (j - 1) / 2).toNat * w ^ j) := by
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq Q (by decide : 0 < 2)
      have hx_norm : ‖x‖ < 1 := by
        have : ‖x‖ ^ 2 < 1 := by rw [← norm_pow, hx]; exact hQ
        nlinarith [norm_nonneg x]
      refine (summable_int_quad_pow hx_norm (a := 1) (by decide) (-1) 0 w hw 1).congr fun j => ?_
      have hev : 2 ∣ j * (j - 1) := by
        rcases Int.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
      have hnn : 0 ≤ j * (j - 1) := by rcases le_or_gt j 0 with h | h <;> nlinarith
      have hdiv : 2 * (j * (j - 1) / 2) = j * (j - 1) := Int.mul_ediv_cancel' hev
      have hjj : 1 * j ^ 2 + -1 * j + 0 = j * (j - 1) := by ring
      have hto : (1 * j ^ 2 + -1 * j + 0).toNat = 2 * (j * (j - 1) / 2).toNat := by omega
      rw [hto, pow_mul, hx, one_mul]
    have hsum2w : Summable (fun k : ℤ => (-1 : ℂ) ^ k * Q ^ (k ^ 2).toNat * w ^ (2 * k)) := by
      simpa only [one_mul, zero_mul, add_zero] using
        summable_int_quad_pow hQ (a := 1) (by decide) 0 0 w hw 2
    rw [hJ1w, hJ2w]
    have hprod_s : Summable (fun p : ℤ × ℤ =>
        ((-1 : ℂ) ^ p.1 * Q ^ (p.1 * (p.1 - 1) / 2).toNat * w ^ p.1) *
        ((-1 : ℂ) ^ p.2 * Q ^ (p.2 ^ 2).toNat * w ^ (2 * p.2))) :=
      Summable.of_norm_bounded
        (g := fun p : ℤ × ℤ =>
          ‖(-1 : ℂ) ^ p.1 * Q ^ (p.1 * (p.1 - 1) / 2).toNat * w ^ p.1‖ *
          ‖(-1 : ℂ) ^ p.2 * Q ^ (p.2 ^ 2).toNat * w ^ (2 * p.2)‖)
        (hsum1w.norm.mul_of_nonneg hsum2w.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
        fun p => by rw [norm_mul]
    rw [hsum1w.tsum_mul_tsum hsum2w hprod_s]
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p => (p.1 - 2 * p.2, p.2)
        invFun := fun p => (p.1 + 2 * p.2, p.2)
        left_inv := fun ⟨m, k⟩ => by simp
        right_inv := fun ⟨j, k⟩ => by simp }
    rw [← e.tsum_eq]
    have hprod_e : Summable (fun p : ℤ × ℤ =>
        ((-1 : ℂ) ^ (p.1 - 2 * p.2) * Q ^ ((p.1 - 2 * p.2) * (p.1 - 2 * p.2 - 1) / 2).toNat *
          w ^ (p.1 - 2 * p.2)) *
        ((-1 : ℂ) ^ p.2 * Q ^ (p.2 ^ 2).toNat * w ^ (2 * p.2))) :=
      e.summable_iff.mpr hprod_s
    change ∑' p : ℤ × ℤ,
        ((-1 : ℂ) ^ (p.1 - 2 * p.2) * Q ^ ((p.1 - 2 * p.2) * (p.1 - 2 * p.2 - 1) / 2).toNat *
          w ^ (p.1 - 2 * p.2)) *
        ((-1 : ℂ) ^ p.2 * Q ^ (p.2 ^ 2).toNat * w ^ (2 * p.2)) = _
    rw [hprod_e.tsum_prod]
    refine tsum_congr fun m => ?_
    dsimp only [S]
    rw [← tsum_mul_right]
    refine tsum_congr fun k => ?_
    have hsign : (-1 : ℂ) ^ (m - 2 * k) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (m - k) := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      congr 1; ring
    have hw_pow : w ^ (m - 2 * k) * w ^ (2 * k) = w ^ m := by
      rw [← zpow_add₀ hw]; congr 1; ring
    have hQ_pow : Q ^ ((m - 2 * k) * (m - 2 * k - 1) / 2).toNat * Q ^ (k ^ 2).toNat =
        Q ^ ((m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2).toNat := by
      rw [← pow_add]
      congr 1
      have h1 : 0 ≤ (m - 2 * k) * (m - 2 * k - 1) / 2 :=
        Int.ediv_nonneg (by rcases le_or_gt (m - 2 * k) 0 with h | h <;> nlinarith) (by decide)
      have h2 : 0 ≤ k ^ 2 := sq_nonneg k
      omega
    rw [← hsign, ← hQ_pow, ← hw_pow]
    ring
  -- 2. Direct 3-line shift & reflection identities on `S m`:
  have hS_shift : ∀ m : ℤ, 0 ≤ m + 1 → S (m + 3) = Q ^ (m + 1).toNat * S m := by
    intro m hm
    dsimp only [S]
    rw [← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun k => ?_
    change (-1 : ℂ) ^ (m + 3 - (k + 1)) *
        Q ^ ((m + 3 - 2 * (k + 1)) * (m + 3 - 2 * (k + 1) - 1) / 2 + (k + 1) ^ 2).toNat = _
    have hsign : (-1 : ℂ) ^ (m + 3 - (k + 1)) = (-1 : ℂ) ^ (m - k) := by
      rw [show m + 3 - (k + 1) = (m - k) + 2 by ring,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
    have hexp : ((m + 3 - 2 * (k + 1)) * (m + 3 - 2 * (k + 1) - 1) / 2 + (k + 1) ^ 2).toNat =
        (m + 1).toNat + ((m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2).toNat := by
      have hev1 : 2 ∣ (m - 2 * k) * (m - 2 * k - 1) := by
        rcases Int.even_or_odd (m - 2 * k) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (m - 2 * k - 1), by linear_combination (m - 2 * k - 1) * ht⟩
        · exact ⟨(m - 2 * k) * t, by linear_combination (m - 2 * k) * ht⟩
      have hev2 : 2 ∣ (m + 3 - 2 * (k + 1)) * (m + 3 - 2 * (k + 1) - 1) := by
        rcases Int.even_or_odd (m - 2 * k) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨(m - 2 * k + 1) * t, by linear_combination (m - 2 * k + 1) * ht⟩
        · exact ⟨(t + 1) * (m - 2 * k), by linear_combination (m - 2 * k) * ht⟩
      have h1 := Int.mul_ediv_cancel' hev1
      have h2 := Int.mul_ediv_cancel' hev2
      have hnn1 := hS_exp_nn m k
      have hnn2 := hS_exp_nn (m + 3) (k + 1)
      have hdiff : ((m + 3 - 2 * (k + 1)) * (m + 3 - 2 * (k + 1) - 1) / 2 + (k + 1) ^ 2) =
          (m + 1) + ((m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2) := by linarith
      omega
    rw [hsign, hexp, pow_add]; ring
  have hS_refl : ∀ m : ℤ, S (-m) = -S (m + 1) := by
    intro m
    dsimp only [S]
    rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [Equiv.neg_apply]
    have hsign : (-1 : ℂ) ^ (-m - -k) = -((-1 : ℂ) ^ (m + 1 - k)) := by
      have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
      have hinv : (-1 : ℂ) ^ (m - k) = ((-1 : ℂ) ^ (m - k))⁻¹ := by
        rcases Int.even_or_odd (m - k) with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht, show t + t = 2 * t by ring, zpow_mul, hsq, one_zpow, inv_one]
        · rw [ht, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, hsq, one_zpow]; norm_num
      have h1 : (-1 : ℂ) ^ (-m - -k) = (-1 : ℂ) ^ (m - k) := by
        rw [show -m - -k = -(m - k) by ring, zpow_neg, ← hinv]
      rw [h1, show m + 1 - k = (m - k) + 1 by ring, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      norm_num
    have hexp : ((-m - 2 * -k) * (-m - 2 * -k - 1) / 2 + (-k) ^ 2).toNat =
        ((m + 1 - 2 * k) * (m + 1 - 2 * k - 1) / 2 + k ^ 2).toNat := by
      congr 1; congr 1
      · congr 1; ring
      · ring
    rw [hsign, hexp]; ring
  -- 3. Deduce closed form of `S (3*n)`, `S (3*n + 1)`, `S (3*n + 2)` from `hS_shift` and `hS_refl`!
  have hS1 : S 1 = -S 0 := by
    have h := hS_refl 0
    simp only [neg_zero, zero_add] at h
    linear_combination h
  have hS2 : S 2 = 0 := by
    have h1 := hS_shift (-1) (by omega)
    have h2 := hS_refl 1
    simp only [show (-1 : ℤ) + 3 = 2 by decide, show (-1 : ℤ) + 1 = 0 by decide,
      Int.toNat_zero, pow_zero, one_mul] at h1
    simp only [show (1 : ℤ) + 1 = 2 by decide] at h2
    -- `h1 : S 2 = S (-1)`, `h2 : S (-1) = -S 2` ⇒ `S 2 = 0`!
    have : S 2 = -S 2 := h1.trans h2
    linear_combination this / 2
  have hS_nat_0 : ∀ n : ℕ, S (3 * (n : ℤ)) = Q ^ (n * (3 * n - 1) / 2) * S 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hS_shift (3 * (n : ℤ)) (by omega)
      rw [show 3 * ((n + 1 : ℕ) : ℤ) = 3 * (n : ℤ) + 3 by push_cast; ring, hs, ih, ← mul_assoc,
        ← pow_add]
      congr 2
      have hto : (3 * (n : ℤ) + 1).toNat = 3 * n + 1 := by
        exact_mod_cast Int.toNat_natCast (3 * n + 1)
      rw [hto]
      have h1 : 2 * (n * (3 * n - 1) / 2) = n * (3 * n - 1) := by
        cases n with
        | zero => simp
        | succ m =>
          apply Nat.mul_div_cancel'
          have hsub : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
          rw [hsub]
          rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨(k + k + 1) * (3 * k + 1), by ring⟩
          · exact ⟨(k + 1) * (3 * (2 * k + 1) + 2), by ring⟩
      have h2 : 2 * ((n + 1) * (3 * (n + 1) - 1) / 2) = (n + 1) * (3 * (n + 1) - 1) := by
        apply Nat.mul_div_cancel'
        have hsub : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        rw [hsub]
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + k + 1) * (3 * k + 1), by ring⟩
        · exact ⟨(k + 1) * (3 * (2 * k + 1) + 2), by ring⟩
      cases n with
      | zero => simp
      | succ m =>
        have : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
        have : 3 * (m + 1 + 1) - 1 = 3 * m + 5 := by omega
        nlinarith
  have hS_nat_1 : ∀ n : ℕ, S (3 * (n : ℤ) + 1) = -Q ^ (n * (3 * n + 1) / 2) * S 0 := by
    intro n
    induction n with
    | zero => simp [hS1]
    | succ n ih =>
      have hs := hS_shift (3 * (n : ℤ) + 1) (by omega)
      rw [show 3 * ((n + 1 : ℕ) : ℤ) + 1 = (3 * (n : ℤ) + 1) + 3 by push_cast; ring, hs, ih]
      rw [show Q ^ (3 * (n : ℤ) + 1 + 1).toNat * (-Q ^ (n * (3 * n + 1) / 2) * S 0) =
          -(Q ^ ((3 * (n : ℤ) + 1 + 1).toNat + n * (3 * n + 1) / 2)) * S 0 by rw [pow_add]; ring]
      congr 2
      have hto : (3 * (n : ℤ) + 1 + 1).toNat = 3 * n + 2 := by
        have : 3 * (n : ℤ) + 1 + 1 = ((3 * n + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
      rw [hto]
      have h1 : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
        apply Nat.mul_div_cancel'
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (3 * (k + k) + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
      have h2 : 2 * ((n + 1) * (3 * (n + 1) + 1) / 2) = (n + 1) * (3 * (n + 1) + 1) := by
        apply Nat.mul_div_cancel'
        rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (3 * (k + k) + 1), by rw [hk]; ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 2), by rw [hk]; ring⟩
      have hmul : 2 * (3 * n + 2 + n * (3 * n + 1) / 2) =
          2 * ((n + 1) * (3 * (n + 1) + 1) / 2) := by
        have hring : 2 * (3 * n + 2) + n * (3 * n + 1) = (n + 1) * (3 * (n + 1) + 1) := by ring
        omega
      congr 1
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
  have hS_nat_2 : ∀ n : ℕ, S (3 * (n : ℤ) + 2) = 0 := by
    intro n
    induction n with
    | zero => simpa using hS2
    | succ n ih =>
      have hs := hS_shift (3 * (n : ℤ) + 2) (by omega)
      rw [show 3 * ((n + 1 : ℕ) : ℤ) + 2 = (3 * (n : ℤ) + 2) + 3 by push_cast; ring, hs, ih,
        mul_zero]
  have hS_all_0 : ∀ n : ℤ, S (3 * n) = Q ^ (n * (3 * n - 1) / 2).toNat * S 0 := by
    intro n
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [hS_nat_0 k]
      congr 2
      cases k with
      | zero => simp
      | succ m =>
        have h : ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) - 1) / 2 =
            (((m + 1) * (3 * (m + 1) - 1) / 2 : ℕ) : ℤ) := by
          have hsub : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
          rw [hsub]
          have hmul : ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) - 1) =
              (((m + 1) * (3 * m + 2) : ℕ) : ℤ) := by push_cast; ring
          rw [hmul]; exact_mod_cast (Int.natCast_ediv _ 2).symm
        rw [h, Int.toNat_natCast]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - 1)
      have hn_eq : n = -((k : ℤ) + 1) := by omega
      subst hn_eq
      have hr' := hS_refl (3 * (k : ℤ) + 3)
      rw [show 3 * -((k : ℤ) + 1) = -(3 * (k : ℤ) + 3) by ring, hr',
        show 3 * (k : ℤ) + 3 + 1 = 3 * ((k + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
        hS_nat_1 (k + 1)]
      rw [show -(-Q ^ ((k + 1) * (3 * (k + 1) + 1) / 2) * S 0) =
          Q ^ ((k + 1) * (3 * (k + 1) + 1) / 2) * S 0 by ring]
      have h : (-((k : ℤ) + 1)) * (-(3 * (k : ℤ) + 3) - 1) / 2 =
          (((k + 1) * (3 * (k + 1) + 1) / 2 : ℕ) : ℤ) := by
        have : (-((k : ℤ) + 1)) * (-(3 * (k : ℤ) + 3) - 1) =
            (((k + 1) * (3 * (k + 1) + 1) : ℕ) : ℤ) := by push_cast; ring
        rw [this]; exact_mod_cast (Int.natCast_ediv _ 2).symm
      rw [h, Int.toNat_natCast]
  have hS_all_1 : ∀ n : ℤ, S (3 * n + 1) = -Q ^ (n * (3 * n + 1) / 2).toNat * S 0 := by
    intro n
    have h1 : S (3 * n + 1) = -S (3 * (-n)) := by
      have := hS_refl (3 * n)
      rw [show -(3 * n) = 3 * (-n) by ring] at this
      linear_combination this
    rw [h1, hS_all_0 (-n)]
    have hexp : (-n) * (3 * (-n) - 1) = n * (3 * n + 1) := by ring
    rw [hexp, neg_mul]
  have hS_all_2 : ∀ n : ℤ, S (3 * n + 2) = 0 := by
    intro n
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact hS_nat_2 k
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - 1)
      have hn_eq : n = -((k : ℤ) + 1) := by omega
      subst hn_eq
      have hr := hS_refl (3 * (k : ℤ) + 1)
      rw [show 3 * -((k : ℤ) + 1) + 2 = -(3 * (k : ℤ) + 1) by ring, hr,
        show 3 * (k : ℤ) + 1 + 1 = 3 * (k : ℤ) + 2 by ring, hS_nat_2 k, neg_zero]
  -- 4. Collapse `∑' m : ℤ, S m * w ^ m` to `S 0 * ∑' n : ℤ, Q^(n*(3n+1)/2) * (w^(-3n) - w^(3n+1))`:
  have hcollapse : ∀ w : ℂ, w ≠ 0 →
      ∑' m : ℤ, S m * w ^ m =
        S 0 * ∑' n : ℤ, Q ^ (n * (3 * n + 1) / 2).toNat * (w ^ (-3 * n) - w ^ (3 * n + 1)) := by
    intro w hw
    have hsum_A : Summable (fun n : ℤ => Q ^ (n * (3 * n + 1) / 2).toNat * w ^ (-3 * n)) := by
      -- Compare via `summable_int_quad_pow` with `x^2 = Q`:
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq Q (by decide : 0 < 2)
      have hx_norm : ‖x‖ < 1 := by
        have : ‖x‖ ^ 2 < 1 := by rw [← norm_pow, hx]; exact hQ
        nlinarith [norm_nonneg x]
      have hs := (summable_int_quad_pow hx_norm (a := 3) (by decide) 1 0 w hw (-3)).norm
      refine Summable.of_norm (hs.congr fun n => ?_)
      have hev : 2 ∣ n * (3 * n + 1) := by
        rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (3 * (k + k) + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
      have hnn : 0 ≤ n * (3 * n + 1) := by
        rcases le_or_gt 0 n with h | h
        · nlinarith
        · have : n ≤ -1 := by omega
          nlinarith
      have hdiv : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := Int.mul_ediv_cancel' hev
      have hpol : 3 * n ^ 2 + 1 * n + 0 = n * (3 * n + 1) := by ring
      have hto : (3 * n ^ 2 + 1 * n + 0).toNat = 2 * (n * (3 * n + 1) / 2).toNat := by omega
      rw [hto, pow_mul, hx, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
        norm_mul]
    have hsum_B : Summable (fun n : ℤ => Q ^ (n * (3 * n + 1) / 2).toNat * w ^ (3 * n + 1)) := by
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq Q (by decide : 0 < 2)
      have hx_norm : ‖x‖ < 1 := by
        have : ‖x‖ ^ 2 < 1 := by rw [← norm_pow, hx]; exact hQ
        nlinarith [norm_nonneg x]
      have hs := ((summable_int_quad_pow hx_norm (a := 3) (by decide) 1 0 w hw 3).mul_right w).norm
      refine Summable.of_norm (hs.congr fun n => ?_)
      have hev : 2 ∣ n * (3 * n + 1) := by
        rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (3 * (k + k) + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
      have hnn : 0 ≤ n * (3 * n + 1) := by
        rcases le_or_gt 0 n with h | h
        · nlinarith
        · have : n ≤ -1 := by omega
          nlinarith
      have hdiv : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := Int.mul_ediv_cancel' hev
      have hpol : 3 * n ^ 2 + 1 * n + 0 = n * (3 * n + 1) := by ring
      have hto : (3 * n ^ 2 + 1 * n + 0).toNat = 2 * (n * (3 * n + 1) / 2).toNat := by omega
      rw [hto, pow_mul, hx, zpow_add₀ hw, zpow_one]
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      ring
    -- Reindex `Fin 3 × ℤ ≃ ℤ` via `(r, n) ↦ 3 * n + r`:
    let e3 : Fin 3 × ℤ ≃ ℤ :=
      { toFun := fun p => 3 * p.2 + (p.1 : ℤ)
        invFun := fun m => (⟨(m % 3).toNat, by omega⟩, m / 3)
        left_inv := fun ⟨r, n⟩ => by
          ext
          · dsimp only; omega
          · dsimp only; omega
        right_inv := fun m => by dsimp only; omega }
    have h0_s : Summable (fun n : ℤ => S (3 * n) * w ^ (3 * n)) := by
      have h1 := ((Equiv.neg ℤ).summable_iff.mpr hsum_A).mul_left (S 0)
      refine h1.congr fun n => ?_
      change S 0 * (Q ^ ((-n) * (3 * (-n) + 1) / 2).toNat * w ^ (-3 * (-n))) = _
      rw [hS_all_0 n, show (-n) * (3 * (-n) + 1) = n * (3 * n - 1) by ring,
        show -3 * -n = 3 * n by ring]
      ring
    have h1_s : Summable (fun n : ℤ => S (3 * n + 1) * w ^ (3 * n + 1)) := by
      have h1 := (hsum_B.mul_left (S 0)).neg
      refine h1.congr fun n => ?_
      rw [hS_all_1 n]; ring
    have h2_s : Summable (fun n : ℤ => S (3 * n + 2) * w ^ (3 * n + 2)) := by
      simp_rw [hS_all_2, zero_mul]; exact summable_zero
    have hpair_s : Summable (fun p : Fin 3 × ℤ => S (e3 p) * w ^ (e3 p)) := by
      refine Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨?_, ?_⟩)
      · intro r
        fin_cases r
        · simpa [e3] using h0_s.norm
        · simpa [e3] using h1_s.norm
        · simpa [e3] using h2_s.norm
      · exact (hasSum_fintype _).summable
    rw [← e3.tsum_eq, hpair_s.tsum_prod, tsum_fintype, Fin.sum_univ_three]
    change (∑' n : ℤ, S (3 * n + 0) * w ^ (3 * n + 0)) +
      (∑' n : ℤ, S (3 * n + 1) * w ^ (3 * n + 1)) +
      (∑' n : ℤ, S (3 * n + 2) * w ^ (3 * n + 2)) = _
    simp_rw [add_zero]
    have ht0 : ∑' n : ℤ, S (3 * n) * w ^ (3 * n) =
        S 0 * ∑' n : ℤ, Q ^ (n * (3 * n + 1) / 2).toNat * w ^ (-3 * n) := by
      rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      change S (3 * (-n)) * w ^ (3 * (-n)) = _
      rw [hS_all_0 (-n), show (-n) * (3 * (-n) - 1) = n * (3 * n + 1) by ring,
        show 3 * -n = -3 * n by ring]
      ring
    have ht1 : ∑' n : ℤ, S (3 * n + 1) * w ^ (3 * n + 1) =
        -(S 0 * ∑' n : ℤ, Q ^ (n * (3 * n + 1) / 2).toNat * w ^ (3 * n + 1)) := by
      rw [← tsum_mul_left, ← tsum_neg]
      refine tsum_congr fun n => ?_
      rw [hS_all_1 n]; ring
    have ht2 : ∑' n : ℤ, S (3 * n + 2) * w ^ (3 * n + 2) = 0 := by
      simp_rw [hS_all_2, zero_mul, tsum_zero]
    rw [ht0, ht1, ht2, add_zero, ← sub_eq_add_neg, ← mul_sub, ← hsum_A.tsum_sub hsum_B]
    exact congrArg (S 0 * ·) (tsum_congr fun n => by ring)
  -- 5. Evaluate at `w = -1` to get `S 0 = (Q^2; Q^2)_∞`!
  have hS0 : S 0 = QPochhammer.qPochhammerInf (Q ^ 2) (Q ^ 2) hQ2 := by
    have h1 := (hJ_mul_eq (-1) (by norm_num)).trans (hcollapse (-1) (by norm_num))
    have hLHS : QPochhammer.qPochhammerInf Q Q hQ * QPochhammer.qPochhammerInf (-1) Q hQ *
          QPochhammer.qPochhammerInf (Q / -1) Q hQ *
          (QPochhammer.qPochhammerInf (Q ^ 2) (Q ^ 2) hQ2 *
            QPochhammer.qPochhammerInf (Q * (-1) ^ 2) (Q ^ 2) hQ2 *
            QPochhammer.qPochhammerInf (Q / (-1) ^ 2) (Q ^ 2) hQ2) =
        2 * QPochhammer.qPochhammerInf Q Q hQ * QPochhammer.qPochhammerInf (Q ^ 2) (Q ^ 2) hQ2 := by
      have hneg1 : QPochhammer.qPochhammerInf (-1) Q hQ =
          2 * QPochhammer.qPochhammerInf (-Q) Q hQ := by
        rw [qPochhammerInf_succ (-1) Q hQ]; simp only [neg_one_mul]; ring
      have hodd := euler_odd_distinct Q hQ
      rw [hneg1, show Q / (-1 : ℂ) = -Q by ring, show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one,
        div_one]
      calc QPochhammer.qPochhammerInf Q Q hQ * (2 * QPochhammer.qPochhammerInf (-Q) Q hQ) *
            QPochhammer.qPochhammerInf (-Q) Q hQ *
            (QPochhammer.qPochhammerInf (Q ^ 2) (Q ^ 2) hQ2 *
              QPochhammer.qPochhammerInf Q (Q ^ 2) hQ2 *
              QPochhammer.qPochhammerInf Q (Q ^ 2) hQ2)
          = 2 * QPochhammer.qPochhammerInf Q Q hQ * QPochhammer.qPochhammerInf (Q ^ 2) (Q ^ 2) hQ2 *
            (QPochhammer.qPochhammerInf (-Q) Q hQ *
              QPochhammer.qPochhammerInf Q (Q ^ 2) hQ2) ^ 2 := by
            ring
        _ = 2 * QPochhammer.qPochhammerInf Q Q hQ *
            QPochhammer.qPochhammerInf (Q ^ 2) (Q ^ 2) hQ2 := by
            rw [hodd, one_pow, mul_one]
    have hRHS : S 0 * ∑' n : ℤ, Q ^ (n * (3 * n + 1) / 2).toNat *
          ((-1 : ℂ) ^ (-3 * n) - (-1 : ℂ) ^ (3 * n + 1)) =
        2 * QPochhammer.qPochhammerInf Q Q hQ * S 0 := by
      have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
      have hterm : ∀ n : ℤ, Q ^ (n * (3 * n + 1) / 2).toNat *
          ((-1 : ℂ) ^ (-3 * n) - (-1 : ℂ) ^ (3 * n + 1)) =
          2 * ((-1 : ℂ) ^ n * Q ^ (n * (3 * n + 1) / 2).toNat) := by
        intro n
        have hneg : (-1 : ℂ) ^ (-3 * n) = (-1 : ℂ) ^ n := by
          rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [show -3 * (k + k) = 2 * (-3 * k) by ring, show k + k = 2 * k by ring,
              zpow_mul (-1) 2 (-3 * k), zpow_mul (-1) 2 k, hsq, one_zpow, one_zpow]
          · rw [show -3 * (2 * k + 1) = 2 * (-3 * k - 2) + 1 by ring,
              zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
              zpow_mul (-1) 2 (-3 * k - 2), zpow_mul (-1) 2 k, hsq, one_zpow, one_zpow]
        have hpos : (-1 : ℂ) ^ (3 * n + 1) = -((-1 : ℂ) ^ n) := by
          rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [show 3 * (k + k) + 1 = 2 * (3 * k) + 1 by ring, show k + k = 2 * k by ring,
              zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul (-1) 2 (3 * k),
              zpow_mul (-1) 2 k, hsq, one_zpow, one_zpow]; norm_num
          · rw [show 3 * (2 * k + 1) + 1 = 2 * (3 * k + 2) by ring,
              zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul (-1) 2 (3 * k + 2),
              zpow_mul (-1) 2 k, hsq, one_zpow, one_zpow]; norm_num
        rw [hneg, hpos]; ring
      simp_rw [hterm, tsum_mul_left, ← pentagonal_analytic Q hQ]
      ring
    rw [hLHS, hRHS] at h1
    have hne : 2 * QPochhammer.qPochhammerInf Q Q hQ ≠ 0 :=
      mul_ne_zero (by norm_num) (qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ)
    exact (mul_left_cancel₀ hne h1).symm
  -- 6. Cancel `(Q^2; Q^2)_∞ ≠ 0` from `hJ_mul_eq z hz` + `hcollapse z hz`:
  have hfinal := (hJ_mul_eq z hz).trans (hcollapse z hz)
  rw [hS0] at hfinal
  have hne2 : QPochhammer.qPochhammerInf (Q ^ 2) (Q ^ 2) hQ2 ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hQ2 hQ2
  apply mul_left_cancel₀ hne2
  linear_combination hfinal

/-! ### Stage 3B: Analytic Rogers–Ramanujan identities and Andrews' dissections -/

private theorem chuVander_term {R : Type*} [CommRing R] (Q : R) (M a i : ℕ) (hi : i ≤ M) :
    Q ^ ((i + 1) ^ 2 + a * (i + 1)) * MathlibExt.gaussBinom Q (M + 1) (i + 1)
      * ∏ t ∈ Finset.range (M + 1 - (i + 1)), (1 - Q ^ (a + (i + 1) + 1 + t))
    = (Q ^ (i ^ 2 + (a + 1) * i) * MathlibExt.gaussBinom Q M i
        * ∏ t ∈ Finset.range (M - i), (1 - Q ^ ((a + 1) + i + 1 + t)))
      + ((Q ^ ((i + 1) ^ 2 + (a + 1) * (i + 1)) * MathlibExt.gaussBinom Q M (i + 1)
          * ∏ t ∈ Finset.range (M + 1 - (i + 1)), (1 - Q ^ (a + (i + 1) + 1 + t)))
        - (Q ^ (i ^ 2 + (a + 1) * i) * MathlibExt.gaussBinom Q M i
          * ∏ t ∈ Finset.range (M + 1 - i), (1 - Q ^ (a + i + 1 + t)))) := by
  have hQ1 : ∏ t ∈ Finset.range (M + 1 - (i + 1)), (1 - Q ^ (a + (i + 1) + 1 + t))
      = ∏ t ∈ Finset.range (M - i), (1 - Q ^ ((a + 1) + i + 1 + t)) := by
    rw [show M + 1 - (i + 1) = M - i by omega]
    exact Finset.prod_congr rfl fun t _ => by
      rw [show a + (i + 1) + 1 + t = a + 1 + i + 1 + t by omega]
  have hQ0 : ∏ t ∈ Finset.range (M + 1 - i), (1 - Q ^ (a + i + 1 + t))
      = (∏ t ∈ Finset.range (M - i), (1 - Q ^ ((a + 1) + i + 1 + t))) * (1 - Q ^ (a + i + 1)) := by
    rw [show M + 1 - i = (M - i) + 1 by omega, Finset.prod_range_succ']
    congr 1
    exact Finset.prod_congr rfl fun t _ => by
      rw [show a + i + 1 + (t + 1) = a + 1 + i + 1 + t by omega]
  have qE1 : Q ^ ((i + 1) ^ 2 + a * (i + 1)) = Q ^ (i ^ 2 + (a + 1) * i) * Q ^ (a + i + 1) := by
    rw [← pow_add]; congr 1; ring
  have qE2 : Q ^ ((i + 1) ^ 2 + (a + 1) * (i + 1))
      = Q ^ ((i + 1) ^ 2 + a * (i + 1)) * Q ^ (i + 1) := by
    rw [← pow_add]; congr 1; ring
  rw [MathlibExt.gaussBinom_succ_succ, hQ1, hQ0, qE2, qE1]
  ring

private theorem chuVander {R : Type*} [CommRing R] (Q : R) (M a : ℕ) :
    ∑ i ∈ Finset.range (M + 1), Q ^ (i ^ 2 + a * i) * MathlibExt.gaussBinom Q M i
      * ∏ t ∈ Finset.range (M - i), (1 - Q ^ (a + i + 1 + t)) = 1 := by
  induction M generalizing a with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ', Finset.sum_congr rfl fun i hi =>
      chuVander_term Q M a i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), Finset.sum_add_distrib,
      Finset.sum_range_sub (fun k => Q ^ (k ^ 2 + (a + 1) * k) * MathlibExt.gaussBinom Q M k
        * ∏ t ∈ Finset.range (M + 1 - k), (1 - Q ^ (a + k + 1 + t))) (M + 1), ih (a + 1),
      MathlibExt.gaussBinom_eq_zero_of_lt Q M (M + 1) (Nat.lt_succ_self M)]
    simp

private theorem rothe {R : Type*} [CommRing R] (Q x y : R) (m : ℕ) :
    ∏ i ∈ Finset.range m, (y + x * Q ^ i) =
      ∑ k ∈ Finset.range (m + 1),
        Q ^ (k.choose 2) * MathlibExt.gaussBinom Q m k * x ^ k * y ^ (m - k) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ']
    have hshift : ∏ k ∈ Finset.range m, (y + x * Q ^ (k + 1)) =
        ∏ k ∈ Finset.range m, (y + (x * Q) * Q ^ k) :=
      Finset.prod_congr rfl fun k _ => by rw [pow_succ]; ring
    rw [hshift, ih (x * Q)]
    have hscale : ∀ k ∈ Finset.range (m + 1),
        Q ^ (k.choose 2) * MathlibExt.gaussBinom Q m k * (x * Q) ^ k * y ^ (m - k) =
          Q ^ ((k + 1).choose 2) * MathlibExt.gaussBinom Q m k * x ^ k * y ^ (m - k) := by
      intro k _
      rw [Nat.choose_succ_succ', Nat.choose_one_right, pow_add, mul_pow]; ring
    rw [Finset.sum_congr rfl hscale, pow_zero, mul_one, mul_comm _ (y + x), add_mul,
      Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_range_succ' (fun k =>
      Q ^ (k.choose 2) * MathlibExt.gaussBinom Q (m + 1) k * x ^ k * y ^ (m + 1 - k)) (m + 1)]
    have hsplit : ∀ k ∈ Finset.range (m + 1),
        Q ^ ((k + 1).choose 2) * MathlibExt.gaussBinom Q (m + 1) (k + 1) * x ^ (k + 1) *
          y ^ (m + 1 - (k + 1)) =
        x * (Q ^ ((k + 1).choose 2) * MathlibExt.gaussBinom Q m k * x ^ k * y ^ (m - k)) +
        Q ^ ((k + 1 + 1).choose 2) * MathlibExt.gaussBinom Q m (k + 1) * x ^ (k + 1) *
          y ^ (m - k) := by
      intro k _
      rw [show m + 1 - (k + 1) = m - k by omega, MathlibExt.gaussBinom_succ_succ,
        Nat.choose_succ_succ' (k + 1), Nat.choose_one_right, pow_add]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hy : ∑ k ∈ Finset.range (m + 1),
        y * (Q ^ ((k + 1).choose 2) * MathlibExt.gaussBinom Q m k * x ^ k * y ^ (m - k)) =
      (∑ k ∈ Finset.range (m + 1),
        Q ^ ((k + 1 + 1).choose 2) * MathlibExt.gaussBinom Q m (k + 1) * x ^ (k + 1) *
          y ^ (m - k)) + y ^ (m + 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [show (0 + 1).choose 2 = 0 from rfl, pow_zero, MathlibExt.gaussBinom_zero_right,
        Nat.sub_zero, MathlibExt.gaussBinom_eq_zero_of_lt Q m (m + 1) (Nat.lt_succ_self m),
        mul_zero, zero_mul, add_zero, one_mul, mul_one]
      have hterm : ∀ k ∈ Finset.range m,
          y * (Q ^ ((k + 1 + 1).choose 2) * MathlibExt.gaussBinom Q m (k + 1) * x ^ (k + 1) *
            y ^ (m - (k + 1))) =
          Q ^ ((k + 1 + 1).choose 2) * MathlibExt.gaussBinom Q m (k + 1) * x ^ (k + 1) *
            y ^ (m - k) := by
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        have hpow : y * y ^ (m - (k + 1)) = y ^ (m - k) := by
          rw [← pow_succ', show m - (k + 1) + 1 = m - k by omega]
        rw [← hpow]; ring
      rw [Finset.sum_congr rfl hterm, ← pow_succ']
    rw [hy]
    simp only [show (0 : ℕ).choose 2 = 0 from rfl, pow_zero, MathlibExt.gaussBinom_zero_right,
      Nat.sub_zero, one_mul, mul_one]
    ring

private noncomputable def ipochC (q : ℂ) (m : ℕ) : ℂ := (qPochFinC q m)⁻¹

private lemma poch_mul_ipochC {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    qPochFinC q m * ipochC q m = 1 :=
  mul_inv_cancel₀ (qPochFinC_ne_zero hq m)

private lemma gaussBinomC_eq {q : ℂ} (hq : ‖q‖ < 1) {M k : ℕ} (h : k ≤ M) :
    MathlibExt.gaussBinom q M k = qPochFinC q M * ipochC q k * ipochC q (M - k) := by
  have hp : MathlibExt.gaussBinom q M k * qPochFinC q k * qPochFinC q (M - k) = qPochFinC q M := by
    simpa only [qPochFinC, MathlibExt.qPochFin] using
      MathlibExt.gaussBinom_mul_qPochFin_mul_qPochFin q M k h
  rw [← hp]
  linear_combination (MathlibExt.gaussBinom q M k) *
    ((poch_mul_ipochC hq k).symm * qPochFinC q (M - k) * ipochC q (M - k) -
      poch_mul_ipochC hq (M - k))

private lemma tailC_eq {q : ℂ} (hq : ‖q‖ < 1) {a b : ℕ} (h : a ≤ b) :
    ∏ t ∈ Finset.range (b - a), (1 - q ^ (a + t + 1)) = qPochFinC q b * ipochC q a := by
  have hs : qPochFinC q (a + (b - a)) =
      qPochFinC q a * ∏ t ∈ Finset.range (b - a), (1 - q ^ (a + t + 1)) := by
    simp only [qPochFinC, Finset.prod_range_add]
  rw [Nat.add_sub_cancel' h] at hs
  rw [hs]
  linear_combination (∏ t ∈ Finset.range (b - a), (1 - q ^ (a + t + 1))) *
    (poch_mul_ipochC hq a).symm

private lemma kernelC {q : ℂ} (hq : ‖q‖ < 1) (c M : ℕ) :
    ∑ i ∈ Finset.range (M + 1),
        q ^ (i ^ 2 + c * i) * ipochC q (M - i) * ipochC q i * ipochC q (c + i) =
      ipochC q M * ipochC q (M + c) := by
  have hCV := chuVander q M c
  set S := ∑ i ∈ Finset.range (M + 1),
    q ^ (i ^ 2 + c * i) * ipochC q (M - i) * ipochC q i * ipochC q (c + i)
  have hS : S * (qPochFinC q M * qPochFinC q (M + c)) = 1 := by
    rw [← hCV, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [gaussBinomC_eq hq hiM]
    have ht := tailC_eq hq (a := c + i) (b := M + c) (by omega)
    rw [show M + c - (c + i) = M - i by omega] at ht
    rw [show ∏ t ∈ Finset.range (M - i), (1 - q ^ (c + i + 1 + t)) =
        ∏ t ∈ Finset.range (M - i), (1 - q ^ (c + i + t + 1)) from
      Finset.prod_congr rfl fun t _ => by rw [show c + i + 1 + t = c + i + t + 1 by omega], ht]
    ring
  linear_combination ipochC q M * ipochC q (M + c) * hS -
    S * qPochFinC q (M + c) * ipochC q (M + c) * poch_mul_ipochC hq M -
    S * poch_mul_ipochC hq (M + c)

private lemma baileyStepC {q : ℂ} (hq : ‖q‖ < 1) (s : ℕ) (α β : ℕ → ℂ)
    (h : ∀ m, β m = ∑ r ∈ Finset.range (m + 1), α r * ipochC q (m - r) * ipochC q (m + r + s))
    (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), q ^ (j ^ 2 + s * j) * β j * ipochC q (n - j) =
      ∑ r ∈ Finset.range (n + 1),
        q ^ (r ^ 2 + s * r) * α r * ipochC q (n - r) * ipochC q (n + r + s) := by
  have hswap : ∑ j ∈ Finset.range (n + 1), q ^ (j ^ 2 + s * j) * β j * ipochC q (n - j) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ico r (n + 1),
        q ^ (j ^ 2 + s * j) * (α r * ipochC q (j - r) * ipochC q (j + r + s)) *
          ipochC q (n - j) := by
    simp_rw [h, Finset.mul_sum, Finset.sum_mul, ← Nat.Ico_zero_eq_range]
    rw [← Finset.sum_Ico_Ico_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Finset.sum_Ico_eq_sum_range, show n + 1 - r = (n - r) + 1 by omega]
  have hk := kernelC hq (2 * r + s) (n - r)
  rw [show n - r + (2 * r + s) = n + r + s by omega] at hk
  calc ∑ i ∈ Finset.range (n - r + 1), q ^ ((r + i) ^ 2 + s * (r + i)) *
          (α r * ipochC q (r + i - r) * ipochC q (r + i + r + s)) * ipochC q (n - (r + i))
      = q ^ (r ^ 2 + s * r) * α r * ∑ i ∈ Finset.range (n - r + 1),
          q ^ (i ^ 2 + (2 * r + s) * i) * ipochC q (n - r - i) * ipochC q i *
            ipochC q (2 * r + s + i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show r + i - r = i by omega, show r + i + r + s = 2 * r + s + i by omega,
          show n - (r + i) = n - r - i by omega,
          show (r + i) ^ 2 + s * (r + i) = (r ^ 2 + s * r) + (i ^ 2 + (2 * r + s) * i) by ring,
          pow_add]
        ring
    _ = _ := by rw [hk]; ring

private lemma sum_range_fold {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f k =
      ∑ r ∈ Finset.range n, (f (n - 1 - r) + f (n + r)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ',
      show ∑ x ∈ Finset.range (2 * n), f (x + 1) =
        ∑ r ∈ Finset.range n, (f (n - 1 - r + 1) + f (n + r + 1)) from ih (fun k => f (k + 1)),
      Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, show n + 1 + n = 2 * n + 1 by omega]
    have hcongr : ∑ r ∈ Finset.range n, (f (n - 1 - r + 1) + f (n + r + 1)) =
        ∑ r ∈ Finset.range n, (f (n - r) + f (n + 1 + r)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrn := Finset.mem_range.mp hr
      rw [show n - 1 - r + 1 = n - r by omega, show n + r + 1 = n + 1 + r by omega]
    rw [hcongr]
    abel

private lemma sum_range_fold_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), f k =
      f n + ∑ r ∈ Finset.Icc 1 n, (f (n - r) + f (n + r)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ', ih (fun k => f (k + 1)),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hcongr : ∑ r ∈ Finset.Icc 1 n, (f (n - r + 1) + f (n + r + 1)) =
        ∑ r ∈ Finset.Icc 1 n, (f (n + 1 - r) + f (n + 1 + r)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrn := Finset.mem_Icc.mp hr
      rw [show n - r + 1 = n + 1 - r by omega, show n + r + 1 = n + 1 + r by omega]
    rw [hcongr, Nat.sub_self, show n + 1 + (n + 1) = 2 * n + 1 + 1 by omega]
    abel

private lemma gaussBinomC_symm {q : ℂ} (hq : ‖q‖ < 1) {M k : ℕ} (h : k ≤ M) :
    MathlibExt.gaussBinom q M k = MathlibExt.gaussBinom q M (M - k) := by
  rw [gaussBinomC_eq hq h, gaussBinomC_eq hq (Nat.sub_le M k), Nat.sub_sub_self h]
  ring

private lemma choose_two_mul_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

/-- Unit Bailey pair relative to `a = 1`. -/
private noncomputable def unitα₀ (q : ℂ) (r : ℕ) : ℂ :=
  if r = 0 then 1 else (-1 : ℂ) ^ r * q ^ (r.choose 2) * (1 + q ^ r)

private lemma unitPair₀ {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), unitα₀ q r * ipochC q (m - r) * ipochC q (m + r) =
      if m = 0 then 1 else 0 := by
  rcases m with _ | b
  · simp [unitα₀, ipochC, qPochFinC_zero]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    have hR := rothe q (-1) (q ^ b) (2 * (b + 1))
    rw [Finset.prod_eq_zero (i := b) (Finset.mem_range.mpr (by omega)) (by ring),
      sum_range_fold_odd] at hR
    -- Each term equals `(-1)^(b+1) * q^E0 * unitα₀ q r * gaussBinom q (2b+2) (b+1-r)`.
    let E0 := (b + 1).choose 2 + b * (b + 1)
    have h0 : q ^ (b + 1).choose 2 * MathlibExt.gaussBinom q (2 * (b + 1)) (b + 1) *
        (-1 : ℂ) ^ (b + 1) * (q ^ b) ^ (2 * (b + 1) - (b + 1)) =
        (-1 : ℂ) ^ (b + 1) * q ^ E0 *
          (unitα₀ q 0 * MathlibExt.gaussBinom q (2 * (b + 1)) (b + 1 - 0)) := by
      simp only [unitα₀, ↓reduceIte, one_mul, Nat.sub_zero,
        show 2 * (b + 1) - (b + 1) = b + 1 by omega, ← pow_mul, E0, pow_add]
      ring
    have hr_term : ∀ r ∈ Finset.Icc 1 (b + 1),
        q ^ (b + 1 - r).choose 2 * MathlibExt.gaussBinom q (2 * (b + 1)) (b + 1 - r) *
          (-1 : ℂ) ^ (b + 1 - r) * (q ^ b) ^ (2 * (b + 1) - (b + 1 - r)) +
        q ^ (b + 1 + r).choose 2 * MathlibExt.gaussBinom q (2 * (b + 1)) (b + 1 + r) *
          (-1 : ℂ) ^ (b + 1 + r) * (q ^ b) ^ (2 * (b + 1) - (b + 1 + r)) =
        (-1 : ℂ) ^ (b + 1) * q ^ E0 *
          (unitα₀ q r * MathlibExt.gaussBinom q (2 * (b + 1)) (b + 1 - r)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrb : r ≤ b + 1 := (Finset.mem_Icc.mp hr).2
      have hsymm : MathlibExt.gaussBinom q (2 * (b + 1)) (b + 1 + r) =
          MathlibExt.gaussBinom q (2 * (b + 1)) (b + 1 - r) := by
        rw [gaussBinomC_symm hq (by omega : b + 1 + r ≤ 2 * (b + 1))]
        congr 1; omega
      have hsign1 : (-1 : ℂ) ^ (b + 1 - r) = (-1 : ℂ) ^ (b + 1) * (-1 : ℂ) ^ r := by
        have h1 : b + 1 = (b + 1 - r) + r := by omega
        calc (-1 : ℂ) ^ (b + 1 - r) = (-1 : ℂ) ^ (b + 1 - r) * ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) := by
              rw [← mul_pow]; norm_num
          _ = (-1 : ℂ) ^ ((b + 1 - r) + r) * (-1 : ℂ) ^ r := by rw [pow_add]; ring
          _ = (-1 : ℂ) ^ (b + 1) * (-1 : ℂ) ^ r := by rw [← h1]
      have hsign2 : (-1 : ℂ) ^ (b + 1 + r) = (-1 : ℂ) ^ (b + 1) * (-1 : ℂ) ^ r := pow_add _ _ _
      have hexp1 : (b + 1 - r).choose 2 + b * (2 * (b + 1) - (b + 1 - r)) =
          E0 + r.choose 2 := by
        have c1 := choose_two_mul_two (b + 1 - r)
        have c2 := choose_two_mul_two (b + 1)
        have c3 := choose_two_mul_two r
        have h2 : 2 * (b + 1) - (b + 1 - r) = b + 1 + r := by omega
        rw [h2]; dsimp only [E0]
        have hz : ((2 * ((b + 1 - r).choose 2 + b * (b + 1 + r)) : ℕ) : ℤ) =
            ((2 * ((b + 1).choose 2 + b * (b + 1) + r.choose 2) : ℕ) : ℤ) := by
          push_cast
          have hc1 : (2 : ℤ) * ((b + 1 - r).choose 2 : ℤ) =
              ((b + 1 : ℤ) - r) * ((b + 1 : ℤ) - r - 1) := by
            have : ((2 * (b + 1 - r).choose 2 : ℕ) : ℤ) =
                (((b + 1 - r) * (b + 1 - r - 1) : ℕ) : ℤ) := by exact_mod_cast c1
            push_cast at this
            by_cases hlt : r = b + 1
            · subst hlt; simp at this ⊢
            · rw [Nat.cast_sub (by omega : 1 ≤ b + 1 - r), Nat.cast_sub hrb] at this
              push_cast at this; linarith
          have hc2 : (2 : ℤ) * ((b + 1).choose 2 : ℤ) = ((b + 1 : ℤ)) * (b : ℤ) := by
            have : ((2 * (b + 1).choose 2 : ℕ) : ℤ) = (((b + 1) * b : ℕ) : ℤ) := by
              exact_mod_cast c2
            push_cast at this; linarith
          have hc3 : (2 : ℤ) * (r.choose 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
            have : ((2 * r.choose 2 : ℕ) : ℤ) = ((r * (r - 1) : ℕ) : ℤ) := by exact_mod_cast c3
            push_cast at this; rw [Nat.cast_sub hr1] at this; push_cast at this; linarith
          linarith
        omega
      have hexp2 : (b + 1 + r).choose 2 + b * (2 * (b + 1) - (b + 1 + r)) =
          E0 + r.choose 2 + r := by
        have c1 : 2 * (b + 1 + r).choose 2 = (b + 1 + r) * (b + r) := by
          have h := choose_two_mul_two (b + 1 + r)
          rwa [show b + 1 + r - 1 = b + r by omega] at h
        have c2 := choose_two_mul_two (b + 1)
        have c3 := choose_two_mul_two r
        have h2 : 2 * (b + 1) - (b + 1 + r) = b + 1 - r := by omega
        rw [h2]; dsimp only [E0]
        have hz : ((2 * ((b + 1 + r).choose 2 + b * (b + 1 - r)) : ℕ) : ℤ) =
            ((2 * ((b + 1).choose 2 + b * (b + 1) + r.choose 2 + r) : ℕ) : ℤ) := by
          push_cast
          have hc1 : (2 : ℤ) * ((b + 1 + r).choose 2 : ℤ) =
              ((b + 1 : ℤ) + r) * ((b : ℤ) + r) := by
            have : ((2 * (b + 1 + r).choose 2 : ℕ) : ℤ) =
                (((b + 1 + r) * (b + r) : ℕ) : ℤ) := by exact_mod_cast c1
            push_cast at this; linarith
          have hc2 : (2 : ℤ) * ((b + 1).choose 2 : ℤ) = ((b + 1 : ℤ)) * (b : ℤ) := by
            have : ((2 * (b + 1).choose 2 : ℕ) : ℤ) = (((b + 1) * b : ℕ) : ℤ) := by
              exact_mod_cast c2
            push_cast at this; linarith
          have hc3 : (2 : ℤ) * (r.choose 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
            have : ((2 * r.choose 2 : ℕ) : ℤ) = ((r * (r - 1) : ℕ) : ℤ) := by exact_mod_cast c3
            push_cast at this; rw [Nat.cast_sub hr1] at this; push_cast at this; linarith
          rw [Nat.cast_sub hrb]; push_cast; linarith
        omega
      rw [hsymm, hsign1, hsign2, ← pow_mul, ← pow_mul]
      have hq1 : q ^ (b + 1 - r).choose 2 * q ^ (b * (2 * (b + 1) - (b + 1 - r))) =
          q ^ E0 * q ^ r.choose 2 := by rw [← pow_add, hexp1, pow_add]
      have hq2 : q ^ (b + 1 + r).choose 2 * q ^ (b * (2 * (b + 1) - (b + 1 + r))) =
          q ^ E0 * q ^ r.choose 2 * q ^ r := by rw [← pow_add, hexp2, pow_add, pow_add]
      simp only [unitα₀, show r ≠ 0 by omega, ↓reduceIte]
      linear_combination MathlibExt.gaussBinom q (2 * (b + 1)) (b + 1 - r) *
        ((-1 : ℂ) ^ (b + 1) * (-1 : ℂ) ^ r) * (hq1 + hq2)
    rw [h0, Finset.sum_congr rfl hr_term, ← Finset.mul_sum, ← mul_add] at hR
    have hsum_combine : unitα₀ q 0 * MathlibExt.gaussBinom q (2 * (b + 1)) (b + 1 - 0) +
        ∑ r ∈ Finset.Icc 1 (b + 1), unitα₀ q r * MathlibExt.gaussBinom q (2 * (b + 1)) (b + 1 - r) =
        ∑ r ∈ Finset.range (b + 1 + 1),
          unitα₀ q r * MathlibExt.gaussBinom q (2 * (b + 1)) (b + 1 - r) := by
      rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < b + 1 + 1)]
      rfl
    rw [hsum_combine] at hR
    have hne : (-1 : ℂ) ^ (b + 1) * q ^ E0 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq0)
    have hz : ∑ r ∈ Finset.range (b + 1 + 1),
        unitα₀ q r * MathlibExt.gaussBinom q (2 * (b + 1)) (b + 1 - r) = 0 :=
      (mul_eq_zero.mp hR.symm).resolve_left hne
    have hg : ∀ r ∈ Finset.range (b + 1 + 1),
        unitα₀ q r * ipochC q (b + 1 - r) * ipochC q (b + 1 + r) =
        ipochC q (2 * (b + 1)) *
          (unitα₀ q r * MathlibExt.gaussBinom q (2 * (b + 1)) (b + 1 - r)) := by
      intro r hr
      have hrb := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [gaussBinomC_eq hq (by omega : b + 1 - r ≤ 2 * (b + 1)),
        show 2 * (b + 1) - (b + 1 - r) = b + 1 + r by omega]
      linear_combination (unitα₀ q r * ipochC q (b + 1 - r) * ipochC q (b + 1 + r)) *
        (poch_mul_ipochC hq (2 * (b + 1))).symm
    rw [Finset.sum_congr rfl hg, ← Finset.mul_sum, hz, mul_zero]

/-- Unit Bailey pair relative to `a = q`. -/
private noncomputable def unitα₁ (q : ℂ) (r : ℕ) : ℂ :=
  (-1 : ℂ) ^ r * q ^ (r.choose 2) * (1 - q ^ (2 * r + 1))

private lemma unitPair₁ {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), unitα₁ q r * ipochC q (m - r) * ipochC q (m + r + 1) =
      if m = 0 then 1 else 0 := by
  rcases m with _ | b
  · simp [unitα₁, ipochC, qPochFinC_zero, qPochFinC_succ]
    field_simp [sub_ne_zero.mpr (by intro h; rw [← h, norm_one] at hq; linarith : (1 : ℂ) ≠ q)]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    have hR := rothe q (-1) (q ^ b) (2 * (b + 1) + 1)
    rw [Finset.prod_eq_zero (i := b) (Finset.mem_range.mpr (by omega)) (by ring),
      show 2 * (b + 1) + 1 + 1 = 2 * (b + 1 + 1) by omega, sum_range_fold] at hR
    let E0 := (b + 1).choose 2 + b ^ 2 + 2 * b
    have hr_term : ∀ r ∈ Finset.range (b + 1 + 1),
        q ^ (b + 1 - r).choose 2 * MathlibExt.gaussBinom q (2 * (b + 1) + 1) (b + 1 - r) *
          (-1 : ℂ) ^ (b + 1 - r) * (q ^ b) ^ (2 * (b + 1) + 1 - (b + 1 - r)) +
        q ^ (b + 1 + 1 + r).choose 2 * MathlibExt.gaussBinom q (2 * (b + 1) + 1) (b + 1 + 1 + r) *
          (-1 : ℂ) ^ (b + 1 + 1 + r) * (q ^ b) ^ (2 * (b + 1) + 1 - (b + 1 + 1 + r)) =
        (-1 : ℂ) ^ (b + 1) * q ^ E0 *
          (unitα₁ q r * MathlibExt.gaussBinom q (2 * (b + 1) + 1) (b + 1 - r)) := by
      intro r hr
      have hrb : r ≤ b + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsymm : MathlibExt.gaussBinom q (2 * (b + 1) + 1) (b + 1 + 1 + r) =
          MathlibExt.gaussBinom q (2 * (b + 1) + 1) (b + 1 - r) := by
        rw [gaussBinomC_symm hq (by omega : b + 1 + 1 + r ≤ 2 * (b + 1) + 1)]
        congr 1; omega
      have hsign1 : (-1 : ℂ) ^ (b + 1 - r) = (-1 : ℂ) ^ (b + 1) * (-1 : ℂ) ^ r := by
        have h1 : b + 1 = (b + 1 - r) + r := by omega
        calc (-1 : ℂ) ^ (b + 1 - r) = (-1 : ℂ) ^ (b + 1 - r) * ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) := by
              rw [← mul_pow]; norm_num
          _ = (-1 : ℂ) ^ ((b + 1 - r) + r) * (-1 : ℂ) ^ r := by rw [pow_add]; ring
          _ = (-1 : ℂ) ^ (b + 1) * (-1 : ℂ) ^ r := by rw [← h1]
      have hsign2 : (-1 : ℂ) ^ (b + 1 + 1 + r) = -((-1 : ℂ) ^ (b + 1) * (-1 : ℂ) ^ r) := by
        rw [show b + 1 + 1 + r = (b + 1) + r + 1 by omega, pow_succ, pow_add]; ring
      have hexp1 : (b + 1 - r).choose 2 + b * (2 * (b + 1) + 1 - (b + 1 - r)) =
          E0 + r.choose 2 := by
        have c1 := choose_two_mul_two (b + 1 - r)
        have c2 := choose_two_mul_two (b + 1)
        have c3 := choose_two_mul_two r
        have h2 : 2 * (b + 1) + 1 - (b + 1 - r) = b + 2 + r := by omega
        rw [h2]; dsimp only [E0]
        have hz : ((2 * ((b + 1 - r).choose 2 + b * (b + 2 + r)) : ℕ) : ℤ) =
            ((2 * ((b + 1).choose 2 + b ^ 2 + 2 * b + r.choose 2) : ℕ) : ℤ) := by
          push_cast
          have hc1 : (2 : ℤ) * ((b + 1 - r).choose 2 : ℤ) =
              ((b + 1 : ℤ) - r) * ((b + 1 : ℤ) - r - 1) := by
            have : ((2 * (b + 1 - r).choose 2 : ℕ) : ℤ) =
                (((b + 1 - r) * (b + 1 - r - 1) : ℕ) : ℤ) := by exact_mod_cast c1
            push_cast at this
            by_cases hlt : r = b + 1
            · subst hlt; simp at this ⊢
            · rw [Nat.cast_sub (by omega : 1 ≤ b + 1 - r), Nat.cast_sub hrb] at this
              push_cast at this; linarith
          have hc2 : (2 : ℤ) * ((b + 1).choose 2 : ℤ) = ((b + 1 : ℤ)) * (b : ℤ) := by
            have : ((2 * (b + 1).choose 2 : ℕ) : ℤ) = (((b + 1) * b : ℕ) : ℤ) := by
              exact_mod_cast c2
            push_cast at this; linarith
          have hc3 : (2 : ℤ) * (r.choose 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
            by_cases hr0 : r = 0
            · subst hr0; simp
            · have : ((2 * r.choose 2 : ℕ) : ℤ) = ((r * (r - 1) : ℕ) : ℤ) := by exact_mod_cast c3
              push_cast at this; rw [Nat.cast_sub (by omega : 1 ≤ r)] at this
              push_cast at this; linarith
          linarith
        omega
      have hexp2 : (b + 1 + 1 + r).choose 2 + b * (2 * (b + 1) + 1 - (b + 1 + 1 + r)) =
          E0 + r.choose 2 + (2 * r + 1) := by
        have c1 : 2 * (b + 1 + 1 + r).choose 2 = (b + 2 + r) * (b + 1 + r) := by
          have h := choose_two_mul_two (b + 1 + 1 + r)
          rwa [show b + 1 + 1 + r = b + 2 + r by omega,
            show b + 2 + r - 1 = b + 1 + r by omega] at h
        have c2 := choose_two_mul_two (b + 1)
        have c3 := choose_two_mul_two r
        have h2 : 2 * (b + 1) + 1 - (b + 1 + 1 + r) = b + 1 - r := by omega
        rw [h2]; dsimp only [E0]
        have hz : ((2 * ((b + 1 + 1 + r).choose 2 + b * (b + 1 - r)) : ℕ) : ℤ) =
            ((2 * ((b + 1).choose 2 + b ^ 2 + 2 * b + r.choose 2 + (2 * r + 1)) : ℕ) : ℤ) := by
          push_cast
          have hc1 : (2 : ℤ) * ((b + 1 + 1 + r).choose 2 : ℤ) =
              ((b + 2 : ℤ) + r) * ((b + 1 : ℤ) + r) := by
            have : ((2 * (b + 1 + 1 + r).choose 2 : ℕ) : ℤ) =
                (((b + 2 + r) * (b + 1 + r) : ℕ) : ℤ) := by exact_mod_cast c1
            push_cast at this; linarith
          have hc2 : (2 : ℤ) * ((b + 1).choose 2 : ℤ) = ((b + 1 : ℤ)) * (b : ℤ) := by
            have : ((2 * (b + 1).choose 2 : ℕ) : ℤ) = (((b + 1) * b : ℕ) : ℤ) := by
              exact_mod_cast c2
            push_cast at this; linarith
          have hc3 : (2 : ℤ) * (r.choose 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
            by_cases hr0 : r = 0
            · subst hr0; simp
            · have : ((2 * r.choose 2 : ℕ) : ℤ) = ((r * (r - 1) : ℕ) : ℤ) := by exact_mod_cast c3
              push_cast at this; rw [Nat.cast_sub (by omega : 1 ≤ r)] at this
              push_cast at this; linarith
          rw [Nat.cast_sub hrb]; push_cast; linarith
        omega
      rw [hsymm, hsign1, hsign2, ← pow_mul, ← pow_mul]
      have hq1 : q ^ (b + 1 - r).choose 2 * q ^ (b * (2 * (b + 1) + 1 - (b + 1 - r))) =
          q ^ E0 * q ^ r.choose 2 := by rw [← pow_add, hexp1, pow_add]
      have hq2 : q ^ (b + 1 + 1 + r).choose 2 * q ^ (b * (2 * (b + 1) + 1 - (b + 1 + 1 + r))) =
          q ^ E0 * q ^ r.choose 2 * q ^ (2 * r + 1) := by
        rw [← pow_add, hexp2, pow_add, pow_add]
      dsimp only [unitα₁]
      linear_combination MathlibExt.gaussBinom q (2 * (b + 1) + 1) (b + 1 - r) *
        ((-1 : ℂ) ^ (b + 1) * (-1 : ℂ) ^ r) * (hq1 - hq2)
    have hsum_eq : ∑ r ∈ Finset.range (b + 1 + 1),
        (q ^ (b + 1 - r).choose 2 * MathlibExt.gaussBinom q (2 * (b + 1) + 1) (b + 1 - r) *
          (-1 : ℂ) ^ (b + 1 - r) * (q ^ b) ^ (2 * (b + 1) + 1 - (b + 1 - r)) +
        q ^ (b + 1 + 1 + r).choose 2 * MathlibExt.gaussBinom q (2 * (b + 1) + 1) (b + 1 + 1 + r) *
          (-1 : ℂ) ^ (b + 1 + 1 + r) * (q ^ b) ^ (2 * (b + 1) + 1 - (b + 1 + 1 + r))) =
        (-1 : ℂ) ^ (b + 1) * q ^ E0 * ∑ r ∈ Finset.range (b + 1 + 1),
          unitα₁ q r * MathlibExt.gaussBinom q (2 * (b + 1) + 1) (b + 1 - r) := by
      rw [Finset.sum_congr rfl hr_term, ← Finset.mul_sum]
    rw [show b + 1 + 1 - 1 = b + 1 by omega] at hR
    rw [hsum_eq] at hR
    have hne : (-1 : ℂ) ^ (b + 1) * q ^ E0 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq0)
    have hz : ∑ r ∈ Finset.range (b + 1 + 1),
        unitα₁ q r * MathlibExt.gaussBinom q (2 * (b + 1) + 1) (b + 1 - r) = 0 :=
      (mul_eq_zero.mp hR.symm).resolve_left hne
    have hg : ∀ r ∈ Finset.range (b + 1 + 1),
        unitα₁ q r * ipochC q (b + 1 - r) * ipochC q (b + 1 + r + 1) =
        ipochC q (2 * (b + 1) + 1) *
          (unitα₁ q r * MathlibExt.gaussBinom q (2 * (b + 1) + 1) (b + 1 - r)) := by
      intro r hr
      have hrb := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [gaussBinomC_eq hq (by omega : b + 1 - r ≤ 2 * (b + 1) + 1),
        show 2 * (b + 1) + 1 - (b + 1 - r) = b + 1 + r + 1 by omega]
      linear_combination (unitα₁ q r * ipochC q (b + 1 - r) * ipochC q (b + 1 + r + 1)) *
        (poch_mul_ipochC hq (2 * (b + 1) + 1)).symm
    rw [Finset.sum_congr rfl hg, ← Finset.mul_sum, hz, mul_zero]

private lemma tendsto_qPochFinC {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun n : ℕ => qPochFinC q n) Filter.atTop
      (nhds (QPochhammer.qPochhammerInf q q hq)) := by
  have hp := (QPochhammer.hasProd_qPochhammerInf q q hq).tendsto_prod_nat
  refine hp.congr fun n => ?_
  dsimp only [qPochFinC]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_succ']

private lemma tendsto_ipochC {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun n : ℕ => ipochC q n) Filter.atTop
      (nhds (QPochhammer.qPochhammerInf q q hq)⁻¹) :=
  (tendsto_qPochFinC hq).inv₀ (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

/-- Elementary dominated convergence for `ℕ`-indexed complex series (Tannery's theorem). -/
private lemma tendsto_tsum_of_dom {f : ℕ → ℕ → ℂ} {g : ℕ → ℂ} {b : ℕ → ℝ}
    (hb : Summable b)
    (hlim : ∀ j, Filter.Tendsto (fun n => f n j) Filter.atTop (nhds (g j)))
    (hbound : ∀ n j, ‖f n j‖ ≤ b j) :
    Filter.Tendsto (fun n => ∑' j : ℕ, f n j) Filter.atTop (nhds (∑' j : ℕ, g j)) := by
  have hgb : ∀ j, ‖g j‖ ≤ b j := fun j =>
    le_of_tendsto ((hlim j).norm) (Filter.Eventually.of_forall fun n => hbound n j)
  have hsg : Summable g := Summable.of_norm_bounded hb hgb
  have hsf : ∀ n, Summable (f n) := fun n => Summable.of_norm_bounded hb (hbound n)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbt : Filter.Tendsto (fun K : ℕ => ∑ j ∈ Finset.range K, b j) Filter.atTop
      (nhds (∑' j : ℕ, b j)) := hb.hasSum.tendsto_sum_nat
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hbt) (ε / 4) (by linarith)
  have htail_b : ∑' j : ℕ, b (j + K) < ε / 4 := by
    have h1 := hK K le_rfl
    rw [Real.dist_eq, ← hb.sum_add_tsum_nat_add K, sub_add_cancel_left, abs_neg] at h1
    have hnn : 0 ≤ ∑' j : ℕ, b (j + K) :=
      tsum_nonneg fun j => (norm_nonneg (f 0 (j + K))).trans (hbound 0 (j + K))
    rwa [abs_of_nonneg hnn] at h1
  have hfin_lim : ∀ M : ℕ, Filter.Tendsto (fun n => ∑ j ∈ Finset.range M, f n j) Filter.atTop
      (nhds (∑ j ∈ Finset.range M, g j)) := by
    intro M
    induction M with
    | zero => simp
    | succ k ih => simpa only [Finset.sum_range_succ] using ih.add (hlim k)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hfin_lim K)) (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, ← (hsf n).sum_add_tsum_nat_add K, ← hsg.sum_add_tsum_nat_add K]
  have hsplit : (∑ j ∈ Finset.range K, f n j + ∑' j : ℕ, f n (j + K)) -
      (∑ j ∈ Finset.range K, g j + ∑' j : ℕ, g (j + K)) =
      (∑ j ∈ Finset.range K, f n j - ∑ j ∈ Finset.range K, g j) +
      (∑' j : ℕ, f n (j + K)) - (∑' j : ℕ, g (j + K)) := by ring
  rw [hsplit]
  have h1 : ‖∑ j ∈ Finset.range K, f n j - ∑ j ∈ Finset.range K, g j‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN n hn
  have hsbK : Summable (fun j => b (j + K)) := hb.comp_injective (fun x y h => by omega)
  have h2 : ‖∑' j : ℕ, f n (j + K)‖ ≤ ∑' j : ℕ, b (j + K) :=
    (norm_tsum_le_tsum_norm ((hsf n).comp_injective (fun x y h => by omega)).norm).trans
      (Summable.tsum_le_tsum (fun j => hbound n (j + K))
        ((hsf n).comp_injective (fun x y h => by omega)).norm hsbK)
  have h3 : ‖∑' j : ℕ, g (j + K)‖ ≤ ∑' j : ℕ, b (j + K) :=
    (norm_tsum_le_tsum_norm (hsg.comp_injective (fun x y h => by omega)).norm).trans
      (Summable.tsum_le_tsum (fun j => hgb (j + K))
        (hsg.comp_injective (fun x y h => by omega)).norm hsbK)
  have htri1 := norm_sub_le
    ((∑ j ∈ Finset.range K, f n j - ∑ j ∈ Finset.range K, g j) + ∑' j : ℕ, f n (j + K))
    (∑' j : ℕ, g (j + K))
  have htri2 := norm_add_le
    (∑ j ∈ Finset.range K, f n j - ∑ j ∈ Finset.range K, g j)
    (∑' j : ℕ, f n (j + K))
  linarith

private lemma qPochhammerInf_congr_arg {a₁ a₂ r₁ r₂ : ℂ} (h₁ : ‖r₁‖ < 1) (h₂ : ‖r₂‖ < 1)
    (ha : a₁ = a₂) (hr : r₁ = r₂) :
    QPochhammer.qPochhammerInf a₁ r₁ h₁ = QPochhammer.qPochhammerInf a₂ r₂ h₂ := by
  subst ha; subst hr; rfl

private lemma qPochhammerInf_split2 (a r : ℂ) (hr : ‖r‖ < 1) :
    QPochhammer.qPochhammerInf a r hr =
      QPochhammer.qPochhammerInf a (r ^ 2)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr two_ne_zero) *
      QPochhammer.qPochhammerInf (a * r) (r ^ 2)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr two_ne_zero) := by
  have h := QPochhammer.qPochhammerInfRaw_split a r hr 2
  rw [Fin.prod_univ_two] at h
  simpa only [QPochhammer.qPochhammerInf, Fin.val_zero, pow_zero, mul_one, Fin.val_one,
    pow_one] using h

private lemma qPochhammerInf_split5 (a r : ℂ) (hr : ‖r‖ < 1) :
    QPochhammer.qPochhammerInf a r hr =
      QPochhammer.qPochhammerInf a (r ^ 5)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by decide)) *
      QPochhammer.qPochhammerInf (a * r) (r ^ 5)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by decide)) *
      QPochhammer.qPochhammerInf (a * r ^ 2) (r ^ 5)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by decide)) *
      QPochhammer.qPochhammerInf (a * r ^ 3) (r ^ 5)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by decide)) *
      QPochhammer.qPochhammerInf (a * r ^ 4) (r ^ 5)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by decide)) := by
  have h := QPochhammer.qPochhammerInfRaw_split a r hr 5
  rw [Fin.prod_univ_five] at h
  simpa only [QPochhammer.qPochhammerInf, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl, pow_zero, mul_one,
    pow_one] using h

private lemma tsum_int_even_add_odd (F : ℤ → ℂ)
    (he : Summable (fun l : ℤ => F (2 * l)))
    (ho : Summable (fun l : ℤ => F (2 * l + 1))) :
    ∑' n : ℤ, F n = (∑' l : ℤ, F (2 * l)) + ∑' l : ℤ, F (2 * l + 1) := by
  let e2 : Fin 2 × ℤ ≃ ℤ :=
    { toFun := fun p => 2 * p.2 + (p.1 : ℤ)
      invFun := fun n => (⟨(n % 2).toNat, by omega⟩, n / 2)
      left_inv := fun ⟨r, l⟩ => by ext <;> (dsimp only; omega)
      right_inv := fun n => by dsimp only; omega }
  have hpair : Summable (fun p : Fin 2 × ℤ => F (e2 p)) := by
    refine Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨?_, ?_⟩)
    · intro r; fin_cases r
      · simpa [e2] using he.norm
      · simpa [e2] using ho.norm
    · exact (hasSum_fintype _).summable
  rw [← e2.tsum_eq, hpair.tsum_prod, tsum_fintype, Fin.sum_univ_two]
  simp only [e2, Equiv.coe_fn_mk, Fin.isValue, Fin.val_zero, Int.ofNat_zero, add_zero,
    Fin.val_one, Int.ofNat_one]

private lemma rogersRamanujan_first_analytic (q : ℂ) (hq : ‖q‖ < 1) :
    ∑' j : ℕ, q ^ (j ^ 2) / qPochFinC q j =
      (QPochhammer.qPochhammerInf q (q ^ 5)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)) *
        QPochhammer.qPochhammerInf (q ^ 4) (q ^ 5)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)))⁻¹ := by
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  by_cases hq0 : q = 0
  · subst hq0
    have h0_lt : ‖(0 : ℂ)‖ < 1 := by simp
    have h00 : ∀ a, QPochhammer.qPochhammerInf a (0 : ℂ) h0_lt = 1 - a := by
      intro a
      have h0 : QPochhammer.qPochhammerInf (0 : ℂ) 0 h0_lt = 1 := by
        rw [← euler_two 0 0 h0_lt, tsum_eq_single 0]
        · simp [qPochFinC_zero]
        · intro j hj; simp [zero_pow hj]
      rw [qPochhammerInf_succ a 0 h0_lt, mul_zero, h0, mul_one]
    simp only [zero_pow (by decide : 5 ≠ 0), zero_pow (by decide : 4 ≠ 0), h00, sub_zero,
      mul_one, inv_one]
    rw [tsum_eq_single 0]
    · simp [qPochFinC_zero]
    · intro j hj; simp [zero_pow (pow_ne_zero 2 hj)]
  · -- Two Bailey steps relative to `s = 0` (`a = 1`):
    have hI : ∀ m, ipochC q m = ∑ r ∈ Finset.range (m + 1),
        (q ^ (r ^ 2) * unitα₀ q r) * ipochC q (m - r) * ipochC q (m + r) := by
      intro m
      have hs := baileyStepC hq 0 (unitα₀ q) (fun k => if k = 0 then 1 else 0)
        (fun k => by simpa only [add_zero] using (unitPair₀ hq hq0 k).symm) m
      rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj])
        (fun h => absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h)] at hs
      simpa only [↓reduceIte, zero_mul, add_zero, zero_pow two_ne_zero, pow_zero, one_mul,
        mul_one, Nat.sub_zero] using hs
    have hfin : ∀ n : ℕ,
        ∑ j ∈ Finset.range (n + 1), q ^ (j ^ 2) * ipochC q j * ipochC q (n - j) =
        ∑ r ∈ Finset.range (n + 1),
          (q ^ (2 * r ^ 2) * unitα₀ q r) * ipochC q (n - r) * ipochC q (n + r) := by
      intro n
      have hs := baileyStepC hq 0 (fun r => q ^ (r ^ 2) * unitα₀ q r) (ipochC q)
        (fun m => by simpa only [add_zero] using hI m) n
      simpa only [zero_mul, add_zero, ← mul_assoc, ← pow_add, ← two_mul] using hs
    -- Take `n → ∞` on both sides via `tendsto_tsum_of_dominated_convergence`:
    obtain ⟨c, hc, hcb⟩ := exists_pos_le_norm_qPochFinC hq
    have hipoch_le : ∀ m, ‖ipochC q m‖ ≤ 1 / c := by
      intro m
      rw [ipochC, norm_inv, one_div]
      exact inv_anti₀ hc (hcb m)
    have hLHS_lim : Filter.Tendsto
        (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), q ^ (j ^ 2) * ipochC q j * ipochC q (n - j))
        Filter.atTop
        (nhds ((QPochhammer.qPochhammerInf q q hq)⁻¹ * ∑' j : ℕ, q ^ (j ^ 2) / qPochFinC q j)) := by
      have hre : ∀ n : ℕ,
          ∑ j ∈ Finset.range (n + 1), q ^ (j ^ 2) * ipochC q j * ipochC q (n - j) =
          ∑' j : ℕ, if j ≤ n then q ^ (j ^ 2) * ipochC q j * ipochC q (n - j) else 0 := by
        intro n
        symm
        rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj => by
          rw [Finset.mem_range, not_lt] at hj; simp [show ¬ j ≤ n by omega]]
        exact Finset.sum_congr rfl fun j hj => by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
      simp_rw [hre]
      have hbound : Summable (fun j : ℕ => ‖q‖ ^ j * (1 / c) * (1 / c)) :=
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right _).mul_right _
      have ht := tendsto_tsum_of_dom hbound
        (f := fun n j => if j ≤ n then q ^ (j ^ 2) * ipochC q j * ipochC q (n - j) else 0)
        (g := fun j => q ^ (j ^ 2) * ipochC q j * (QPochhammer.qPochhammerInf q q hq)⁻¹)
        (fun j => by
          have hsub : Filter.Tendsto (fun n : ℕ => n - j) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + j, fun n hn => by omega⟩
          have hlim : Filter.Tendsto
              (fun n : ℕ => q ^ (j ^ 2) * ipochC q j * ipochC q (n - j)) Filter.atTop
              (nhds (q ^ (j ^ 2) * ipochC q j * (QPochhammer.qPochhammerInf q q hq)⁻¹)) :=
            ((tendsto_ipochC hq).comp hsub).const_mul _
          refine hlim.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop j] with n hn
          simp [hn])
        (fun n j => by
          split_ifs
          · rw [norm_mul, norm_mul, norm_pow]
            have hqj : ‖q‖ ^ (j ^ 2) ≤ ‖q‖ ^ j :=
              pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
            exact mul_le_mul
              (mul_le_mul hqj (hipoch_le j) (norm_nonneg _) (pow_nonneg (norm_nonneg q) _))
              (hipoch_le (n - j)) (norm_nonneg _) (by positivity)
          · rw [norm_zero]; positivity)
      simpa only [← div_eq_mul_inv, ipochC, mul_comm _ (QPochhammer.qPochhammerInf q q hq)⁻¹,
        tsum_mul_left] using ht
    have hRHS_lim : Filter.Tendsto
        (fun n : ℕ => ∑ r ∈ Finset.range (n + 1),
          (q ^ (2 * r ^ 2) * unitα₀ q r) * ipochC q (n - r) * ipochC q (n + r))
        Filter.atTop
        (nhds ((QPochhammer.qPochhammerInf q q hq)⁻¹ ^ 2 *
          ∑' r : ℕ, q ^ (2 * r ^ 2) * unitα₀ q r)) := by
      have hre : ∀ n : ℕ,
          ∑ r ∈ Finset.range (n + 1),
            (q ^ (2 * r ^ 2) * unitα₀ q r) * ipochC q (n - r) * ipochC q (n + r) =
          ∑' r : ℕ, if r ≤ n then
            (q ^ (2 * r ^ 2) * unitα₀ q r) * ipochC q (n - r) * ipochC q (n + r) else 0 := by
        intro n
        symm
        rw [tsum_eq_sum (s := Finset.range (n + 1)) fun r hr => by
          rw [Finset.mem_range, not_lt] at hr; simp [show ¬ r ≤ n by omega]]
        exact Finset.sum_congr rfl fun r hr => by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)]
      simp_rw [hre]
      have hbound : Summable (fun r : ℕ => 2 * ‖q‖ ^ r * (1 / c) * (1 / c)) :=
        (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2).mul_right _).mul_right _
      have ht := tendsto_tsum_of_dom hbound
        (f := fun n r => if r ≤ n then
          (q ^ (2 * r ^ 2) * unitα₀ q r) * ipochC q (n - r) * ipochC q (n + r) else 0)
        (g := fun r => (q ^ (2 * r ^ 2) * unitα₀ q r) *
          (QPochhammer.qPochhammerInf q q hq)⁻¹ * (QPochhammer.qPochhammerInf q q hq)⁻¹)
        (fun r => by
          have hsub : Filter.Tendsto (fun n : ℕ => n - r) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + r, fun n hn => by omega⟩
          have hadd : Filter.Tendsto (fun n : ℕ => n + r) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
          have hlim :=
            (((tendsto_ipochC hq).comp hsub).const_mul (q ^ (2 * r ^ 2) * unitα₀ q r)).mul
            ((tendsto_ipochC hq).comp hadd)
          refine hlim.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop r] with n hn
          simp [hn])
        (fun n r => by
          split_ifs
          · rw [norm_mul, norm_mul]
            have hu : ‖q ^ (2 * r ^ 2) * unitα₀ q r‖ ≤ 2 * ‖q‖ ^ r := by
              by_cases hr0 : r = 0
              · subst hr0; simp [unitα₀]
              · simp only [unitα₀, hr0, ↓reduceIte, norm_mul, norm_pow, norm_neg, norm_one,
                  one_pow, one_mul]
                have h1q : ‖1 + q ^ r‖ ≤ 2 :=
                  (norm_add_le 1 (q ^ r)).trans (by
                    rw [norm_one, norm_pow]
                    linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := r)])
                have hqr : ‖q‖ ^ (2 * r ^ 2) ≤ ‖q‖ ^ r :=
                  pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
                have hqc : ‖q‖ ^ r.choose 2 ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
                calc ‖q‖ ^ (2 * r ^ 2) * (‖q‖ ^ r.choose 2 * ‖1 + q ^ r‖)
                    ≤ ‖q‖ ^ r * (1 * 2) := by gcongr
                  _ = 2 * ‖q‖ ^ r := by ring
            exact mul_le_mul (mul_le_mul hu (hipoch_le (n - r)) (norm_nonneg _) (by positivity))
              (hipoch_le (n + r)) (norm_nonneg _) (by positivity)
          · rw [norm_zero]; positivity)
      have heq_rhs : ∑' r : ℕ, (q ^ (2 * r ^ 2) * unitα₀ q r) *
          (QPochhammer.qPochhammerInf q q hq)⁻¹ * (QPochhammer.qPochhammerInf q q hq)⁻¹ =
          (QPochhammer.qPochhammerInf q q hq)⁻¹ ^ 2 * ∑' r : ℕ, q ^ (2 * r ^ 2) * unitα₀ q r := by
        rw [← tsum_mul_left]
        refine tsum_congr fun r => by ring
      rwa [heq_rhs] at ht
    simp_rw [hfin] at hLHS_lim
    have hlim_eq := tendsto_nhds_unique hLHS_lim hRHS_lim
    -- Identify `∑' r : ℕ, q^(2*r^2) * unitα₀ q r` with `(q^5;q^5)_∞ * (q^2;q^5)_∞ * (q^3;q^5)_∞`:
    have hjtp5 := jtp_product_form (q ^ 5) (q ^ 2) hq5 (pow_ne_zero 2 hq0)
    have hdiv5 : q ^ 5 / q ^ 2 = q ^ 3 := by field_simp [hq0]
    rw [hdiv5] at hjtp5
    have htheta : ∑' r : ℕ, q ^ (2 * r ^ 2) * unitα₀ q r =
        QPochhammer.qPochhammerInf (q ^ 5) (q ^ 5) hq5 *
          QPochhammer.qPochhammerInf (q ^ 2) (q ^ 5) hq5 *
          QPochhammer.qPochhammerInf (q ^ 3) (q ^ 5) hq5 := by
      rw [hjtp5]
      let g (k : ℤ) : ℂ := (-1 : ℂ) ^ k * (q ^ 5) ^ (k * (k - 1) / 2).toNat * (q ^ 2) ^ k
      have hpos : Summable (fun r : ℕ => g (r : ℤ)) := by
        refine Summable.of_norm_bounded (g := fun r => ‖q‖ ^ r)
          (summable_geometric_of_lt_one (norm_nonneg q) hq) fun r => ?_
        dsimp only [g]
        rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow,
          norm_pow, norm_zpow, norm_pow, ← pow_mul, zpow_natCast, ← pow_mul, ← pow_add]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      have hneg : Summable (fun r : ℕ => g (-((r : ℤ) + 1))) := by
        refine Summable.of_norm_bounded (g := fun r => ‖q‖ ^ r)
          (summable_geometric_of_lt_one (norm_nonneg q) hq) fun r => ?_
        dsimp only [g]
        rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow,
          norm_pow, norm_zpow, norm_pow]
        have hev : 2 ∣ (-((r : ℤ) + 1)) * (-((r : ℤ) + 1) - 1) := by
          have : (-((r : ℤ) + 1)) * (-((r : ℤ) + 1) - 1) = (((r + 1) * (r + 2) : ℕ) : ℤ) := by
            push_cast; ring
          rw [this]
          exact_mod_cast (Nat.even_mul_succ_self (r + 1)).two_dvd
        have hto : ((-((r : ℤ) + 1)) * (-((r : ℤ) + 1) - 1) / 2).toNat = (r + 1) * (r + 2) / 2 := by
          have : (-((r : ℤ) + 1)) * (-((r : ℤ) + 1) - 1) = (((r + 1) * (r + 2) : ℕ) : ℤ) := by
            push_cast; ring
          rw [this, show (((r + 1) * (r + 2) : ℕ) : ℤ) / 2 = (((r + 1) * (r + 2) / 2 : ℕ) : ℤ) from
            (Int.natCast_ediv _ 2).symm, Int.toNat_natCast]
        rw [hto, ← pow_mul, ← zpow_natCast ‖q‖, ← zpow_natCast ‖q‖ 2, ← zpow_mul,
          ← zpow_add₀ (norm_pos_iff.mpr hq0).ne']
        have hge : (r : ℤ) ≤ ((5 * ((r + 1) * (r + 2) / 2) : ℕ) : ℤ) + 2 * -((r : ℤ) + 1) := by
          have hd : 2 * ((r + 1) * (r + 2) / 2) = (r + 1) * (r + 2) :=
            Nat.mul_div_cancel' (Nat.even_mul_succ_self (r + 1)).two_dvd
          push_cast; nlinarith
        have hnn : 0 ≤ ((5 * ((r + 1) * (r + 2) / 2) : ℕ) : ℤ) + 2 * -((r : ℤ) + 1) := by omega
        have hge_n : r ≤ (((5 * ((r + 1) * (r + 2) / 2) : ℕ) : ℤ) + 2 * -((r : ℤ) + 1)).toNat := by
          omega
        rw [show (((5 * ((r + 1) * (r + 2) / 2) : ℕ) : ℤ) + ((2 : ℕ) : ℤ) * -((r : ℤ) + 1)) =
            (((((5 * ((r + 1) * (r + 2) / 2) : ℕ) : ℤ) + 2 * -((r : ℤ) + 1)).toNat : ℕ) : ℤ) from by
          rw [Int.toNat_of_nonneg hnn]; rfl, zpow_natCast]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hge_n
      have hzg : ∑' k : ℤ, g k = g 0 + ∑' r : ℕ, (g ((r + 1 : ℕ) : ℤ) + g (-((r : ℤ) + 1))) := by
        rw [(HasSum.of_nat_of_neg_add_one (f := g) hpos.hasSum hneg.hasSum).tsum_eq,
          hpos.tsum_eq_zero_add, add_assoc]
        congr 1
        have hpos1 : Summable (fun r : ℕ => g ((r + 1 : ℕ) : ℤ)) :=
          hpos.comp_injective Nat.succ_injective
        exact (hpos1.tsum_add hneg).symm
      have hterm_pos : ∀ r : ℕ, q ^ (2 * (r + 1) ^ 2) * unitα₀ q (r + 1) =
          g ((r + 1 : ℕ) : ℤ) + g (-((r : ℤ) + 1)) := by
        intro r
        dsimp only [unitα₀, g]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, zpow_natCast, ← pow_mul]
        have hsign : (-1 : ℂ) ^ (-((r : ℤ) + 1)) = (-1 : ℂ) ^ (r + 1) := by
          rw [zpow_neg, show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
          rcases Nat.even_or_odd (r + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk, ← two_mul, pow_mul]; norm_num
          · rw [hk, pow_succ, pow_mul]; norm_num
        have hto1 : (((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) - 1) / 2).toNat = (r + 1).choose 2 := by
          rw [Nat.choose_two_right]
          have : ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) - 1) = (((r + 1) * r : ℕ) : ℤ) := by
            push_cast; ring
          rw [this, show (((r + 1) * r : ℕ) : ℤ) / 2 = (((r + 1) * r / 2 : ℕ) : ℤ) from
            (Int.natCast_ediv _ 2).symm, Int.toNat_natCast]
          rfl
        have hto2 : ((-((r : ℤ) + 1)) * (-((r : ℤ) + 1) - 1) / 2).toNat = (r + 2).choose 2 := by
          rw [Nat.choose_two_right]
          have : (-((r : ℤ) + 1)) * (-((r : ℤ) + 1) - 1) = (((r + 2) * (r + 1) : ℕ) : ℤ) := by
            push_cast; ring
          rw [this, show (((r + 2) * (r + 1) : ℕ) : ℤ) / 2 = (((r + 2) * (r + 1) / 2 : ℕ) : ℤ) from
            (Int.natCast_ediv _ 2).symm, Int.toNat_natCast]
          rfl
        rw [hsign, hto1, hto2]
        have hexp1 : 2 * (r + 1) ^ 2 + (r + 1).choose 2 = 5 * (r + 1).choose 2 + 2 * (r + 1) := by
          have c : 2 * (r + 1).choose 2 = (r + 1) * r := by
            have h := choose_two_mul_two (r + 1); rwa [Nat.add_sub_cancel] at h
          nlinarith
        have hexp2 : (2 * (r + 1) ^ 2 + (r + 1).choose 2 + (r + 1) : ℤ) =
            5 * (r + 2).choose 2 - 2 * (r + 1) := by
          have c1 : 2 * (r + 1).choose 2 = (r + 1) * r := by
            have h := choose_two_mul_two (r + 1); rwa [Nat.add_sub_cancel] at h
          have c2 : 2 * (r + 2).choose 2 = (r + 2) * (r + 1) := by
            have h := choose_two_mul_two (r + 2); rwa [show r + 2 - 1 = r + 1 by omega] at h
          have hc1 : (2 : ℤ) * ((r + 1).choose 2 : ℤ) = ((r + 1 : ℤ)) * (r : ℤ) := by
            exact_mod_cast c1
          have hc2 : (2 : ℤ) * ((r + 2).choose 2 : ℤ) = ((r + 2 : ℤ)) * ((r + 1 : ℤ)) := by
            exact_mod_cast c2
          linarith
        have hq1 : q ^ (2 * (r + 1) ^ 2) * q ^ (r + 1).choose 2 =
            q ^ (5 * (r + 1).choose 2) * q ^ (2 * (r + 1)) := by
          rw [← pow_add, hexp1, pow_add]
        have hq2 : q ^ (2 * (r + 1) ^ 2) * q ^ (r + 1).choose 2 * q ^ (r + 1) =
            q ^ (5 * (r + 2).choose 2) * (q ^ 2) ^ (-((r : ℤ) + 1)) := by
          rw [← pow_add, ← pow_add, ← zpow_natCast q, ← zpow_natCast q (5 * (r + 2).choose 2),
            show (q ^ 2) ^ (-((r : ℤ) + 1)) = q ^ (-(2 * ((r + 1 : ℕ) : ℤ))) from by
              rw [← zpow_ofNat q 2, ← zpow_mul]; apply congrArg (q ^ ·); push_cast; ring,
            ← zpow_add₀ hq0]
          apply congrArg (q ^ ·); push_cast at hexp2 ⊢; linarith
        linear_combination (-1 : ℂ) ^ (r + 1) * (hq1 + hq2)
      have hsu : Summable (fun r : ℕ => q ^ (2 * r ^ 2) * unitα₀ q r) := by
        rw [← summable_nat_add_iff 1]
        have hpos1 : Summable (fun r : ℕ => g ((r + 1 : ℕ) : ℤ)) :=
          hpos.comp_injective Nat.succ_injective
        exact (hpos1.add hneg).congr fun r => (hterm_pos r).symm
      rw [hsu.tsum_eq_zero_add, hzg]
      simp_rw [hterm_pos]
      simp [unitα₀, g]
    -- Split `(q; q)_∞` mod 5 and cancel!
    have hsplit5 : QPochhammer.qPochhammerInf q q hq =
        QPochhammer.qPochhammerInf q (q ^ 5) hq5 *
        QPochhammer.qPochhammerInf (q ^ 2) (q ^ 5) hq5 *
        QPochhammer.qPochhammerInf (q ^ 3) (q ^ 5) hq5 *
        QPochhammer.qPochhammerInf (q ^ 4) (q ^ 5) hq5 *
        QPochhammer.qPochhammerInf (q ^ 5) (q ^ 5) hq5 := by
      have h := qPochhammerInf_split5 q q hq
      simpa only [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring,
        show q * q ^ 3 = q ^ 4 by ring, show q * q ^ 4 = q ^ 5 by ring] using h
    rw [htheta] at hlim_eq
    have hne_q : QPochhammer.qPochhammerInf q q hq ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hne_1 : QPochhammer.qPochhammerInf q (q ^ 5) hq5 ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq
    have hne_4 : QPochhammer.qPochhammerInf (q ^ 4) (q ^ 5) hq5 ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one hq5
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide))
    have hne_prod : QPochhammer.qPochhammerInf q (q ^ 5) hq5 *
        QPochhammer.qPochhammerInf (q ^ 4) (q ^ 5) hq5 ≠ 0 := mul_ne_zero hne_1 hne_4
    apply eq_inv_of_mul_eq_one_left
    have hmul := congrArg (fun x => QPochhammer.qPochhammerInf q q hq ^ 2 * x) hlim_eq
    have h1 : QPochhammer.qPochhammerInf q q hq ^ 2 *
        ((QPochhammer.qPochhammerInf q q hq)⁻¹ * ∑' j : ℕ, q ^ (j ^ 2) / qPochFinC q j) =
        QPochhammer.qPochhammerInf q q hq * ∑' j : ℕ, q ^ (j ^ 2) / qPochFinC q j := by
      field_simp [hne_q]
    have h2 : QPochhammer.qPochhammerInf q q hq ^ 2 *
        ((QPochhammer.qPochhammerInf q q hq)⁻¹ ^ 2 *
          (QPochhammer.qPochhammerInf (q ^ 5) (q ^ 5) hq5 *
            QPochhammer.qPochhammerInf (q ^ 2) (q ^ 5) hq5 *
            QPochhammer.qPochhammerInf (q ^ 3) (q ^ 5) hq5)) =
        QPochhammer.qPochhammerInf (q ^ 5) (q ^ 5) hq5 *
          QPochhammer.qPochhammerInf (q ^ 2) (q ^ 5) hq5 *
          QPochhammer.qPochhammerInf (q ^ 3) (q ^ 5) hq5 := by
      field_simp [hne_q]
    rw [h1, h2, hsplit5] at hmul
    have hne_cancel : QPochhammer.qPochhammerInf (q ^ 5) (q ^ 5) hq5 *
        QPochhammer.qPochhammerInf (q ^ 2) (q ^ 5) hq5 *
        QPochhammer.qPochhammerInf (q ^ 3) (q ^ 5) hq5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero
        (qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5)
        (qPochhammerInf_ne_zero_of_norm_lt_one hq5
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero)))
        (qPochhammerInf_ne_zero_of_norm_lt_one hq5
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)))
    apply mul_left_cancel₀ hne_cancel
    linear_combination hmul

private lemma rogersRamanujan_second_analytic (q : ℂ) (hq : ‖q‖ < 1) :
    ∑' j : ℕ, q ^ (j ^ 2 + j) / qPochFinC q j =
      (QPochhammer.qPochhammerInf (q ^ 2) (q ^ 5)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)) *
        QPochhammer.qPochhammerInf (q ^ 3) (q ^ 5)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)))⁻¹ := by
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  by_cases hq0 : q = 0
  · subst hq0
    have h0_lt : ‖(0 : ℂ)‖ < 1 := by simp
    have h00 : ∀ a, QPochhammer.qPochhammerInf a (0 : ℂ) h0_lt = 1 - a := by
      intro a
      have h0 : QPochhammer.qPochhammerInf (0 : ℂ) 0 h0_lt = 1 := by
        rw [← euler_two 0 0 h0_lt, tsum_eq_single 0]
        · simp [qPochFinC_zero]
        · intro j hj; simp [zero_pow hj]
      rw [qPochhammerInf_succ a 0 h0_lt, mul_zero, h0, mul_one]
    simp only [zero_pow (by decide : 5 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      zero_pow two_ne_zero, h00, sub_zero, mul_one, inv_one]
    rw [tsum_eq_single 0]
    · simp [qPochFinC_zero]
    · intro j hj; simp [zero_pow (by omega : j ^ 2 + j ≠ 0)]
  · -- Two Bailey steps relative to `s = 1` (`a = q`):
    have hI : ∀ m, ipochC q m = ∑ r ∈ Finset.range (m + 1),
        (q ^ (r ^ 2 + r) * unitα₁ q r) * ipochC q (m - r) * ipochC q (m + r + 1) := by
      intro m
      have hs := baileyStepC hq 1 (unitα₁ q) (fun k => if k = 0 then 1 else 0)
        (fun k => (unitPair₁ hq hq0 k).symm) m
      rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj])
        (fun h => absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h)] at hs
      simpa only [↓reduceIte, one_mul, mul_zero, add_zero, zero_pow two_ne_zero, pow_zero,
        mul_one, Nat.sub_zero] using hs
    have hfin : ∀ n : ℕ,
        ∑ j ∈ Finset.range (n + 1), q ^ (j ^ 2 + j) * ipochC q j * ipochC q (n - j) =
        ∑ r ∈ Finset.range (n + 1),
          (q ^ (2 * (r ^ 2 + r)) * unitα₁ q r) * ipochC q (n - r) * ipochC q (n + r + 1) := by
      intro n
      have hs := baileyStepC hq 1 (fun r => q ^ (r ^ 2 + r) * unitα₁ q r) (ipochC q) hI n
      simpa only [one_mul, ← mul_assoc, ← pow_add, ← two_mul] using hs
    obtain ⟨c, hc, hcb⟩ := exists_pos_le_norm_qPochFinC hq
    have hipoch_le : ∀ m, ‖ipochC q m‖ ≤ 1 / c := by
      intro m; rw [ipochC, norm_inv, one_div]; exact inv_anti₀ hc (hcb m)
    have hLHS_lim : Filter.Tendsto
        (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), q ^ (j ^ 2 + j) * ipochC q j * ipochC q (n - j))
        Filter.atTop
        (nhds ((QPochhammer.qPochhammerInf q q hq)⁻¹ *
          ∑' j : ℕ, q ^ (j ^ 2 + j) / qPochFinC q j)) := by
      have hre : ∀ n : ℕ,
          ∑ j ∈ Finset.range (n + 1), q ^ (j ^ 2 + j) * ipochC q j * ipochC q (n - j) =
          ∑' j : ℕ, if j ≤ n then q ^ (j ^ 2 + j) * ipochC q j * ipochC q (n - j) else 0 := by
        intro n; symm
        rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj => by
          rw [Finset.mem_range, not_lt] at hj; simp [show ¬ j ≤ n by omega]]
        exact Finset.sum_congr rfl fun j hj => by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
      simp_rw [hre]
      have hbound : Summable (fun j : ℕ => ‖q‖ ^ j * (1 / c) * (1 / c)) :=
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right _).mul_right _
      have ht := tendsto_tsum_of_dom hbound
        (f := fun n j => if j ≤ n then q ^ (j ^ 2 + j) * ipochC q j * ipochC q (n - j) else 0)
        (g := fun j => q ^ (j ^ 2 + j) * ipochC q j * (QPochhammer.qPochhammerInf q q hq)⁻¹)
        (fun j => by
          have hsub : Filter.Tendsto (fun n : ℕ => n - j) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + j, fun n hn => by omega⟩
          have hlim : Filter.Tendsto
              (fun n : ℕ => q ^ (j ^ 2 + j) * ipochC q j * ipochC q (n - j)) Filter.atTop
              (nhds (q ^ (j ^ 2 + j) * ipochC q j * (QPochhammer.qPochhammerInf q q hq)⁻¹)) :=
            ((tendsto_ipochC hq).comp hsub).const_mul _
          refine hlim.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop j] with n hn
          simp [hn])
        (fun n j => by
          split_ifs
          · rw [norm_mul, norm_mul, norm_pow]
            have hqj : ‖q‖ ^ (j ^ 2 + j) ≤ ‖q‖ ^ j :=
              pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
            exact mul_le_mul (mul_le_mul hqj (hipoch_le j) (norm_nonneg _)
              (pow_nonneg (norm_nonneg q) _)) (hipoch_le (n - j)) (norm_nonneg _) (by positivity)
          · rw [norm_zero]; positivity)
      simpa only [← div_eq_mul_inv, ipochC, mul_comm _ (QPochhammer.qPochhammerInf q q hq)⁻¹,
        tsum_mul_left] using ht
    have hRHS_lim : Filter.Tendsto
        (fun n : ℕ => ∑ r ∈ Finset.range (n + 1),
          (q ^ (2 * (r ^ 2 + r)) * unitα₁ q r) * ipochC q (n - r) * ipochC q (n + r + 1))
        Filter.atTop
        (nhds ((QPochhammer.qPochhammerInf q q hq)⁻¹ ^ 2 *
          ∑' r : ℕ, q ^ (2 * (r ^ 2 + r)) * unitα₁ q r)) := by
      have hre : ∀ n : ℕ,
          ∑ r ∈ Finset.range (n + 1),
            (q ^ (2 * (r ^ 2 + r)) * unitα₁ q r) * ipochC q (n - r) * ipochC q (n + r + 1) =
          ∑' r : ℕ, if r ≤ n then
            (q ^ (2 * (r ^ 2 + r)) * unitα₁ q r) * ipochC q (n - r) * ipochC q (n + r + 1)
          else 0 := by
        intro n; symm
        rw [tsum_eq_sum (s := Finset.range (n + 1)) fun r hr => by
          rw [Finset.mem_range, not_lt] at hr; simp [show ¬ r ≤ n by omega]]
        exact Finset.sum_congr rfl fun r hr => by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)]
      simp_rw [hre]
      have hbound : Summable (fun r : ℕ => 2 * ‖q‖ ^ r * (1 / c) * (1 / c)) :=
        (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2).mul_right _).mul_right _
      have ht := tendsto_tsum_of_dom hbound
        (f := fun n r => if r ≤ n then
          (q ^ (2 * (r ^ 2 + r)) * unitα₁ q r) * ipochC q (n - r) * ipochC q (n + r + 1) else 0)
        (g := fun r => (q ^ (2 * (r ^ 2 + r)) * unitα₁ q r) *
          (QPochhammer.qPochhammerInf q q hq)⁻¹ * (QPochhammer.qPochhammerInf q q hq)⁻¹)
        (fun r => by
          have hsub : Filter.Tendsto (fun n : ℕ => n - r) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + r, fun n hn => by omega⟩
          have hadd : Filter.Tendsto (fun n : ℕ => n + r + 1) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
          have hlim := (((tendsto_ipochC hq).comp hsub).const_mul
            (q ^ (2 * (r ^ 2 + r)) * unitα₁ q r)).mul ((tendsto_ipochC hq).comp hadd)
          refine hlim.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop r] with n hn
          simp [hn])
        (fun n r => by
          split_ifs
          · rw [norm_mul, norm_mul]
            have hu : ‖q ^ (2 * (r ^ 2 + r)) * unitα₁ q r‖ ≤ 2 * ‖q‖ ^ r := by
              simp only [unitα₁, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
              have h1q : ‖1 - q ^ (2 * r + 1)‖ ≤ 2 :=
                (norm_sub_le 1 (q ^ (2 * r + 1))).trans (by
                  rw [norm_one, norm_pow]
                  linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * r + 1)])
              have hqr : ‖q‖ ^ (2 * (r ^ 2 + r)) ≤ ‖q‖ ^ r :=
                pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
              have hqc : ‖q‖ ^ r.choose 2 ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
              calc ‖q‖ ^ (2 * (r ^ 2 + r)) * (‖q‖ ^ r.choose 2 * ‖1 - q ^ (2 * r + 1)‖)
                  ≤ ‖q‖ ^ r * (1 * 2) := by gcongr
                _ = 2 * ‖q‖ ^ r := by ring
            exact mul_le_mul (mul_le_mul hu (hipoch_le (n - r)) (norm_nonneg _) (by positivity))
              (hipoch_le (n + r + 1)) (norm_nonneg _) (by positivity)
          · rw [norm_zero]; positivity)
      have heq_rhs : ∑' r : ℕ, (q ^ (2 * (r ^ 2 + r)) * unitα₁ q r) *
          (QPochhammer.qPochhammerInf q q hq)⁻¹ * (QPochhammer.qPochhammerInf q q hq)⁻¹ =
          (QPochhammer.qPochhammerInf q q hq)⁻¹ ^ 2 *
            ∑' r : ℕ, q ^ (2 * (r ^ 2 + r)) * unitα₁ q r := by
        rw [← tsum_mul_left]; refine tsum_congr fun r => by ring
      rwa [heq_rhs] at ht
    simp_rw [hfin] at hLHS_lim
    have hlim_eq := tendsto_nhds_unique hLHS_lim hRHS_lim
    -- Identify `∑' r : ℕ, q^(2*(r^2+r)) * unitα₁ q r` with `(q^5; q^5)_∞*(q; q^5)_∞*(q^4; q^5)_∞`:
    have hjtp5 := jtp_product_form (q ^ 5) q hq5 hq0
    have hdiv5 : q ^ 5 / q = q ^ 4 := by field_simp [hq0]
    rw [hdiv5] at hjtp5
    have htheta : ∑' r : ℕ, q ^ (2 * (r ^ 2 + r)) * unitα₁ q r =
        QPochhammer.qPochhammerInf (q ^ 5) (q ^ 5) hq5 *
          QPochhammer.qPochhammerInf q (q ^ 5) hq5 *
          QPochhammer.qPochhammerInf (q ^ 4) (q ^ 5) hq5 := by
      rw [hjtp5]
      -- Reindex `k ↦ -k` in `jtp_product_form (q^5) q`:
      -- `(-1)^k * q^(5*k*(k-1)/2 + k)`: at `k = -r`, exp is `5*r*(r+1)/2 - r = 2*(r^2+r)+C(r,2)`.
      -- At `k = r+1`, exp is `5*(r+1)*r/2 + r+1 = 2*(r^2+r)+C(r,2)+(2*r+1)`, sign `-(-1)^r`.
      let g (k : ℤ) : ℂ := (-1 : ℂ) ^ k * (q ^ 5) ^ (k * (k - 1) / 2).toNat * q ^ k
      have hpos : Summable (fun r : ℕ => g (r : ℤ)) := by
        refine Summable.of_norm_bounded (g := fun r => ‖q‖ ^ r)
          (summable_geometric_of_lt_one (norm_nonneg q) hq) fun r => ?_
        dsimp only [g]
        rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow,
          norm_pow, norm_zpow, ← pow_mul, zpow_natCast, ← pow_add]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      have hneg : Summable (fun r : ℕ => g (-((r : ℤ) + 1))) := by
        refine Summable.of_norm_bounded (g := fun r => ‖q‖ ^ r)
          (summable_geometric_of_lt_one (norm_nonneg q) hq) fun r => ?_
        dsimp only [g]
        rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow,
          norm_pow, norm_zpow]
        have hto : ((-((r : ℤ) + 1)) * (-((r : ℤ) + 1) - 1) / 2).toNat = (r + 1) * (r + 2) / 2 := by
          have : (-((r : ℤ) + 1)) * (-((r : ℤ) + 1) - 1) = (((r + 1) * (r + 2) : ℕ) : ℤ) := by
            push_cast; ring
          rw [this, show (((r + 1) * (r + 2) : ℕ) : ℤ) / 2 = (((r + 1) * (r + 2) / 2 : ℕ) : ℤ) from
            (Int.natCast_ediv _ 2).symm, Int.toNat_natCast]
        rw [hto, ← pow_mul, ← zpow_natCast ‖q‖, ← zpow_add₀ (norm_pos_iff.mpr hq0).ne']
        have hge : (r : ℤ) ≤ ((5 * ((r + 1) * (r + 2) / 2) : ℕ) : ℤ) + -((r : ℤ) + 1) := by
          have hd : 2 * ((r + 1) * (r + 2) / 2) = (r + 1) * (r + 2) :=
            Nat.mul_div_cancel' (Nat.even_mul_succ_self (r + 1)).two_dvd
          push_cast; nlinarith
        have hnn : 0 ≤ ((5 * ((r + 1) * (r + 2) / 2) : ℕ) : ℤ) + -((r : ℤ) + 1) := by omega
        have hge_n : r ≤ (((5 * ((r + 1) * (r + 2) / 2) : ℕ) : ℤ) + -((r : ℤ) + 1)).toNat := by
          omega
        rw [show (((5 * ((r + 1) * (r + 2) / 2) : ℕ) : ℤ) + -((r : ℤ) + 1)) =
            (((((5 * ((r + 1) * (r + 2) / 2) : ℕ) : ℤ) + -((r : ℤ) + 1)).toNat : ℕ) : ℤ) from
          (Int.toNat_of_nonneg hnn).symm, zpow_natCast]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hge_n
      have hzg : ∑' k : ℤ, g k = ∑' r : ℕ, (g (-(r : ℤ)) + g ((r + 1 : ℕ) : ℤ)) := by
        rw [(HasSum.of_nat_of_neg_add_one (f := g) hpos.hasSum hneg.hasSum).tsum_eq,
          hpos.tsum_eq_zero_add]
        have hneg0 : Summable (fun r : ℕ => g (-(r : ℤ))) := by
          rw [← summable_nat_add_iff 1]
          exact hneg.congr fun r => by rw [Nat.cast_add, Nat.cast_one]
        have hpos1 : Summable (fun r : ℕ => g ((r + 1 : ℕ) : ℤ)) :=
          hpos.comp_injective Nat.succ_injective
        have h0eq : g 0 + ∑' r : ℕ, g (-((r : ℤ) + 1)) = ∑' r : ℕ, g (-(r : ℤ)) := by
          rw [hneg0.tsum_eq_zero_add, Nat.cast_zero, neg_zero]
          apply congrArg (g 0 + ·)
          exact tsum_congr fun r => by rw [Nat.cast_add, Nat.cast_one]
        rw [hneg0.tsum_add hpos1, ← h0eq, Nat.cast_zero]
        ring
      rw [hzg]
      refine tsum_congr fun r => ?_
      dsimp only [unitα₁, g]
      have hsign : (-1 : ℂ) ^ (-(r : ℤ)) = (-1 : ℂ) ^ r := by
        have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
        rw [zpow_neg, ← zpow_natCast (-1 : ℂ) r]
        rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk]; push_cast
          rw [show (k : ℤ) + k = 2 * k by ring, zpow_mul (-1) 2 k, hsq, one_zpow, inv_one]
        · rw [hk]; push_cast
          rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul (-1) 2 k, hsq, one_zpow]; norm_num
      have hto1 : ((-(r : ℤ)) * (-(r : ℤ) - 1) / 2).toNat = (r + 1).choose 2 := by
        rw [Nat.choose_two_right]
        have : (-(r : ℤ)) * (-(r : ℤ) - 1) = (((r + 1) * r : ℕ) : ℤ) := by push_cast; ring
        rw [this, show (((r + 1) * r : ℕ) : ℤ) / 2 = (((r + 1) * r / 2 : ℕ) : ℤ) from
          (Int.natCast_ediv _ 2).symm, Int.toNat_natCast]
        rfl
      have hto2 : (((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) - 1) / 2).toNat = (r + 1).choose 2 := by
        rw [Nat.choose_two_right]
        have : ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) - 1) = (((r + 1) * r : ℕ) : ℤ) := by
          push_cast; ring
        rw [this, show (((r + 1) * r : ℕ) : ℤ) / 2 = (((r + 1) * r / 2 : ℕ) : ℤ) from
          (Int.natCast_ediv _ 2).symm, Int.toNat_natCast]
        rfl
      rw [hsign, hto1, hto2, zpow_natCast, zpow_natCast, ← pow_mul]
      have hq1 : q ^ (2 * (r ^ 2 + r)) * q ^ r.choose 2 =
          q ^ (5 * (r + 1).choose 2) * q ^ (-(r : ℤ)) := by
        rw [← pow_add, ← zpow_natCast q, ← zpow_natCast q (5 * (r + 1).choose 2), ← zpow_add₀ hq0]
        congr 1
        have c1 := choose_two_mul_two r
        have c2 := choose_two_mul_two (r + 1)
        have hc1 : (2 : ℤ) * (r.choose 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
          by_cases hr0 : r = 0
          · subst hr0; simp
          · have : ((2 * r.choose 2 : ℕ) : ℤ) = ((r * (r - 1) : ℕ) : ℤ) := by exact_mod_cast c1
            push_cast at this; rw [Nat.cast_sub (by omega : 1 ≤ r)] at this
            push_cast at this; linarith
        have hc2 : (2 : ℤ) * ((r + 1).choose 2 : ℤ) = ((r + 1 : ℤ)) * (r : ℤ) := by
          have : ((2 * (r + 1).choose 2 : ℕ) : ℤ) = (((r + 1) * r : ℕ) : ℤ) := by exact_mod_cast c2
          push_cast at this; linarith
        push_cast; linarith
      have hq2 : q ^ (2 * (r ^ 2 + r)) * q ^ r.choose 2 * q ^ (2 * r + 1) =
          q ^ (5 * (r + 1).choose 2) * q ^ (r + 1) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        have c1 := choose_two_mul_two r
        have c2 := choose_two_mul_two (r + 1)
        have hc1 : (2 : ℤ) * (r.choose 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
          by_cases hr0 : r = 0
          · subst hr0; simp
          · have : ((2 * r.choose 2 : ℕ) : ℤ) = ((r * (r - 1) : ℕ) : ℤ) := by exact_mod_cast c1
            push_cast at this; rw [Nat.cast_sub (by omega : 1 ≤ r)] at this
            push_cast at this; linarith
        have hc2 : (2 : ℤ) * ((r + 1).choose 2 : ℤ) = ((r + 1 : ℤ)) * (r : ℤ) := by
          have : ((2 * (r + 1).choose 2 : ℕ) : ℤ) = (((r + 1) * r : ℕ) : ℤ) := by exact_mod_cast c2
          push_cast at this; linarith
        zify; linarith
      rw [pow_succ (-1 : ℂ) r]
      linear_combination (-1 : ℂ) ^ r * (hq1 - hq2)
    have hsplit5 : QPochhammer.qPochhammerInf q q hq =
        QPochhammer.qPochhammerInf q (q ^ 5) hq5 *
        QPochhammer.qPochhammerInf (q ^ 2) (q ^ 5) hq5 *
        QPochhammer.qPochhammerInf (q ^ 3) (q ^ 5) hq5 *
        QPochhammer.qPochhammerInf (q ^ 4) (q ^ 5) hq5 *
        QPochhammer.qPochhammerInf (q ^ 5) (q ^ 5) hq5 := by
      have h := qPochhammerInf_split5 q q hq
      simpa only [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring,
        show q * q ^ 3 = q ^ 4 by ring, show q * q ^ 4 = q ^ 5 by ring] using h
    rw [htheta] at hlim_eq
    have hne_q : QPochhammer.qPochhammerInf q q hq ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    apply eq_inv_of_mul_eq_one_left
    have hmul := congrArg (fun x => QPochhammer.qPochhammerInf q q hq ^ 2 * x) hlim_eq
    have h1 : QPochhammer.qPochhammerInf q q hq ^ 2 *
        ((QPochhammer.qPochhammerInf q q hq)⁻¹ * ∑' j : ℕ, q ^ (j ^ 2 + j) / qPochFinC q j) =
        QPochhammer.qPochhammerInf q q hq * ∑' j : ℕ, q ^ (j ^ 2 + j) / qPochFinC q j := by
      field_simp [hne_q]
    have h2 : QPochhammer.qPochhammerInf q q hq ^ 2 *
        ((QPochhammer.qPochhammerInf q q hq)⁻¹ ^ 2 *
          (QPochhammer.qPochhammerInf (q ^ 5) (q ^ 5) hq5 *
            QPochhammer.qPochhammerInf q (q ^ 5) hq5 *
            QPochhammer.qPochhammerInf (q ^ 4) (q ^ 5) hq5)) =
        QPochhammer.qPochhammerInf (q ^ 5) (q ^ 5) hq5 *
          QPochhammer.qPochhammerInf q (q ^ 5) hq5 *
          QPochhammer.qPochhammerInf (q ^ 4) (q ^ 5) hq5 := by
      field_simp [hne_q]
    rw [h1, h2, hsplit5] at hmul
    have hne_cancel : QPochhammer.qPochhammerInf (q ^ 5) (q ^ 5) hq5 *
        QPochhammer.qPochhammerInf q (q ^ 5) hq5 *
        QPochhammer.qPochhammerInf (q ^ 4) (q ^ 5) hq5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero
        (qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5)
        (qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq))
        (qPochhammerInf_ne_zero_of_norm_lt_one hq5
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)))
    apply mul_left_cancel₀ hne_cancel
    linear_combination hmul

private lemma summable_zpow_quad_60 {q : ℂ} (hq : ‖q‖ < 1) (b c : ℤ)
    (hnn : ∀ l : ℤ, 0 ≤ 60 * l ^ 2 + b * l + c) :
    Summable (fun l : ℤ => q ^ (60 * l ^ 2 + b * l + c)) := by
  have hs := (summable_int_quad_pow hq (a := 60) (by decide) b c 1 one_ne_zero 0).norm
  refine Summable.of_norm (hs.congr fun l => ?_)
  have h1 := hnn l
  rw [show q ^ (60 * l ^ 2 + b * l + c) = q ^ (60 * l ^ 2 + b * l + c).toNat from by
    rw [← zpow_natCast, Int.toNat_of_nonneg h1]]
  simp only [zero_mul, zpow_zero, mul_one, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    one_mul]

/-- **Andrews' identity for the first Rogers–Ramanujan series.** Let $q$ be a complex number with
$|q| < 1$, write $(q;q)_j = \prod_{i=1}^{j} (1 - q^i)$ for $j \ge 0$, and let
$(q^2;q^2)_\infty = \prod_{n=0}^{\infty} (1 - q^{2n+2})$ be the infinite q-Pochhammer symbol. Then

$$(q^2;q^2)_\infty \sum_{j=0}^{\infty} \frac{q^{j^2}}{(q;q)_j} = \sum_{\lambda \in \mathbb{Z}}
\left(q^{60\lambda^2+4\lambda} - q^{60\lambda^2+44\lambda+8} + q^{60\lambda^2+16\lambda+1} -
q^{60\lambda^2+64\lambda+17}\right).$$

All exponents on the right are nonnegative for integer $\lambda$.

Source: John Greene and James A. Sellers, *Extending Recent Parity Results of Nyirenda and
Mugwangwavari for Partitions with Initial Repetitions*, INTEGERS 25 (2025), Article A32,
Theorem 10 (`integers-2025-A32-thm-10`), quoting Andrews. -/
public theorem andrews_rogersRamanujan_first_dissection (q : ℂ) (hq : ‖q‖ < 1) :
    QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) *
      ∑' j : ℕ, q ^ (j ^ 2) / ∏ i ∈ Finset.range j, (1 - q ^ (i + 1)) =
    ∑' l : ℤ, (q ^ (60 * l ^ 2 + 4 * l) - q ^ (60 * l ^ 2 + 44 * l + 8) +
      q ^ (60 * l ^ 2 + 16 * l + 1) - q ^ (60 * l ^ 2 + 64 * l + 17)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq10 : ‖q ^ 10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq20 : ‖q ^ 20‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  by_cases hq0 : q = 0
  · subst hq0
    have h00 : QPochhammer.qPochhammerInf ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) hq2 = 1 := by
      simp only [zero_pow two_ne_zero]
      rw [← euler_two 0 0 (by simp), tsum_eq_single 0]
      · simp [qPochFinC_zero]
      · intro j hj; simp [zero_pow hj]
    rw [h00, one_mul, tsum_eq_single 0]
    · simp only [zero_pow two_ne_zero, pow_zero, Finset.range_zero, Finset.prod_empty, div_one]
      symm
      rw [tsum_eq_single (0 : ℤ)]
      · norm_num
      · intro l hl
        have h1 : 60 * l ^ 2 + 4 * l ≠ 0 := by
          rcases lt_or_gt_of_ne hl with h | h
          · have : l ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ l := by omega
            nlinarith
        have h2 : 60 * l ^ 2 + 44 * l + 8 ≠ 0 := by
          rcases lt_or_gt_of_ne hl with h | h
          · have : l ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ l := by omega
            nlinarith
        have h3 : 60 * l ^ 2 + 16 * l + 1 ≠ 0 := by
          rcases lt_or_gt_of_ne hl with h | h
          · have : l ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ l := by omega
            nlinarith
        have h4 : 60 * l ^ 2 + 64 * l + 17 ≠ 0 := by
          rcases lt_or_gt_of_ne hl with h | h
          · have : l ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ l := by omega
            nlinarith
        simp [zero_zpow _ h1, zero_zpow _ h2, zero_zpow _ h3, zero_zpow _ h4]
    · intro j hj; simp [zero_pow (pow_ne_zero 2 hj)]
  · change QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 *
        ∑' j : ℕ, q ^ (j ^ 2) / qPochFinC q j = _
    rw [rogersRamanujan_first_analytic q hq]
    -- Relate `(q^2; q^2)_∞ * ((q; q^5)_∞ * (q^4; q^5)_∞)⁻¹` to Watson at `Q = q^10, z = -q`:
    have hw := watson_quintuple_product (q ^ 10) (-q) hq10 (neg_ne_zero.mpr hq0)
    have hprod_id : QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 *
        (QPochhammer.qPochhammerInf q (q ^ 5) hq5 *
          QPochhammer.qPochhammerInf (q ^ 4) (q ^ 5) hq5)⁻¹ =
        QPochhammer.qPochhammerInf (q ^ 10) (q ^ 10) hq10 *
        QPochhammer.qPochhammerInf (-q) (q ^ 10) hq10 *
        QPochhammer.qPochhammerInf (q ^ 10 / -q) (q ^ 10) hq10 *
        QPochhammer.qPochhammerInf (q ^ 10 * (-q) ^ 2) ((q ^ 10) ^ 2)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq10 two_ne_zero) *
        QPochhammer.qPochhammerInf (q ^ 10 / (-q) ^ 2) ((q ^ 10) ^ 2)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq10 two_ne_zero) := by
      have hq2_split : QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 =
          QPochhammer.qPochhammerInf (q ^ 2) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (q ^ 4) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (q ^ 6) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (q ^ 8) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (q ^ 10) (q ^ 10) hq10 := by
        have h := qPochhammerInf_split5 (q ^ 2) (q ^ 2) hq2
        simpa only [show (q ^ 2) ^ 5 = q ^ 10 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring,
          show q ^ 2 * (q ^ 2) ^ 2 = q ^ 6 by ring, show q ^ 2 * (q ^ 2) ^ 3 = q ^ 8 by ring,
          show q ^ 2 * (q ^ 2) ^ 4 = q ^ 10 by ring] using h
      have h1_split : QPochhammer.qPochhammerInf q (q ^ 5) hq5 =
          QPochhammer.qPochhammerInf q (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (q ^ 6) (q ^ 10) hq10 := by
        simpa only [show (q ^ 5) ^ 2 = q ^ 10 by ring, show q * q ^ 5 = q ^ 6 by ring] using
          qPochhammerInf_split2 q (q ^ 5) hq5
      have h4_split : QPochhammer.qPochhammerInf (q ^ 4) (q ^ 5) hq5 =
          QPochhammer.qPochhammerInf (q ^ 4) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (q ^ 9) (q ^ 10) hq10 := by
        rw [qPochhammerInf_split2 (q ^ 4) (q ^ 5) hq5]
        congr 1 <;> exact qPochhammerInf_congr_arg _ _ (by ring) (by ring)
      have h2_split : QPochhammer.qPochhammerInf (q ^ 2) (q ^ 10) hq10 =
          QPochhammer.qPochhammerInf (q ^ 2) (q ^ 20) hq20 *
          QPochhammer.qPochhammerInf (q ^ 12) (q ^ 20) hq20 := by
        rw [qPochhammerInf_split2 (q ^ 2) (q ^ 10) hq10]
        congr 1 <;> exact qPochhammerInf_congr_arg _ _ (by ring) (by ring)
      have h8_split : QPochhammer.qPochhammerInf (q ^ 8) (q ^ 10) hq10 =
          QPochhammer.qPochhammerInf (q ^ 8) (q ^ 20) hq20 *
          QPochhammer.qPochhammerInf (q ^ 18) (q ^ 20) hq20 := by
        rw [qPochhammerInf_split2 (q ^ 8) (q ^ 10) hq10]
        congr 1 <;> exact qPochhammerInf_congr_arg _ _ (by ring) (by ring)
      have hneg1 : QPochhammer.qPochhammerInf q (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (-q) (q ^ 10) hq10 =
          QPochhammer.qPochhammerInf (q ^ 2) (q ^ 20) hq20 := by
        rw [qPochhammerInf_mul_neg q (q ^ 10) hq10]
        exact qPochhammerInf_congr_arg _ _ (by ring) (by ring)
      have hneg9 : QPochhammer.qPochhammerInf (q ^ 9) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (-(q ^ 9)) (q ^ 10) hq10 =
          QPochhammer.qPochhammerInf (q ^ 18) (q ^ 20) hq20 := by
        rw [qPochhammerInf_mul_neg (q ^ 9) (q ^ 10) hq10]
        exact qPochhammerInf_congr_arg _ _ (by ring) (by ring)
      have hsimp1 : q ^ 10 / -q = -(q ^ 9) := by field_simp [hq0]
      have hsimp2 : q ^ 10 * (-q) ^ 2 = q ^ 12 := by ring
      have hsimp3 : q ^ 10 / (-q) ^ 2 = q ^ 8 := by field_simp [hq0]
      have hsimp4 : (q ^ 10) ^ 2 = q ^ 20 := by ring
      have hne_den : QPochhammer.qPochhammerInf q (q ^ 5) hq5 *
          QPochhammer.qPochhammerInf (q ^ 4) (q ^ 5) hq5 ≠ 0 :=
        mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq)
          (qPochhammerInf_ne_zero_of_norm_lt_one hq5
            (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)))
      apply mul_right_cancel₀ hne_den
      rw [mul_assoc, inv_mul_cancel₀ hne_den, mul_one, hq2_split, h1_split, h4_split, h2_split,
        h8_split, ← hneg1, ← hneg9]
      simp only [hsimp1, hsimp2, hsimp3, hsimp4]
      ring
    rw [hprod_id, hw]
    -- Split `∑' n : ℤ` into `n = 2*l` and `n = 2*l + 1`:
    have hs1 := summable_zpow_quad_60 hq 4 0 (fun l => by
      rcases le_or_gt 0 l with h | h
      · nlinarith
      · have : l ≤ -1 := by omega
        nlinarith)
    simp only [add_zero] at hs1
    have hs2 := summable_zpow_quad_60 hq 44 8 (fun l => by nlinarith [sq_nonneg (60 * l + 22)])
    have hs3 := summable_zpow_quad_60 hq 16 1 (fun l => by nlinarith [sq_nonneg (60 * l + 8)])
    have hs4 := summable_zpow_quad_60 hq 64 17 (fun l => by nlinarith [sq_nonneg (60 * l + 32)])
    let F (n : ℤ) : ℂ :=
      (q ^ 10) ^ (n * (3 * n + 1) / 2).toNat * ((-q) ^ (-3 * n) - (-q) ^ (3 * n + 1))
    have hF_even : ∀ l : ℤ, F (2 * l) =
        q ^ (60 * l ^ 2 + 4 * l) + q ^ (60 * l ^ 2 + 16 * l + 1) := by
      intro l
      dsimp only [F]
      have hto : (2 * l * (3 * (2 * l) + 1) / 2).toNat = (l * (6 * l + 1)).toNat := by
        congr 1; rw [show 2 * l * (3 * (2 * l) + 1) = 2 * (l * (6 * l + 1)) by ring,
          Int.mul_ediv_cancel_left _ (by decide)]
      have hnn : 0 ≤ l * (6 * l + 1) := by
        rcases le_or_gt 0 l with h | h
        · nlinarith
        · have : l ≤ -1 := by omega
          nlinarith
      have hpowQ : (q ^ 10) ^ (2 * l * (3 * (2 * l) + 1) / 2).toNat =
          q ^ (60 * l ^ 2 + 10 * l) := by
        rw [hto, ← zpow_natCast (q ^ 10), Int.toNat_of_nonneg hnn, ← zpow_ofNat q 10, ← zpow_mul]
        congr 1; ring
      have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
      have hneg1 : (-q) ^ (-3 * (2 * l)) = q ^ (-6 * l) := by
        rw [neg_eq_neg_one_mul, mul_zpow, show -3 * (2 * l) = 2 * (-3 * l) by ring,
          zpow_mul (-1) 2 (-3 * l), hsq, one_zpow, one_mul]
        congr 1; ring
      have hneg2 : (-q) ^ (3 * (2 * l) + 1) = -(q ^ (6 * l + 1)) := by
        rw [neg_eq_neg_one_mul, mul_zpow, show 3 * (2 * l) + 1 = 2 * (3 * l) + 1 by ring,
          zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul (-1) 2 (3 * l), hsq, one_zpow]
        norm_num; congr 1; ring
      rw [hpowQ, hneg1, hneg2, sub_neg_eq_add, mul_add, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1 <;> (congr 1; ring)
    have hF_odd : ∀ l : ℤ, F (2 * l + 1) =
        -(q ^ (60 * l ^ 2 + 64 * l + 17)) - q ^ (60 * (-l - 1) ^ 2 + 44 * (-l - 1) + 8) := by
      intro l
      dsimp only [F]
      have hto : ((2 * l + 1) * (3 * (2 * l + 1) + 1) / 2).toNat =
          ((2 * l + 1) * (3 * l + 2)).toNat := by
        congr 1; rw [show (2 * l + 1) * (3 * (2 * l + 1) + 1) = 2 * ((2 * l + 1) * (3 * l + 2)) by
          ring, Int.mul_ediv_cancel_left _ (by decide)]
      have hnn : 0 ≤ (2 * l + 1) * (3 * l + 2) := by
        rcases le_or_gt 0 l with h | h
        · nlinarith
        · have : l ≤ -1 := by omega
          nlinarith
      have hpowQ : (q ^ 10) ^ ((2 * l + 1) * (3 * (2 * l + 1) + 1) / 2).toNat =
          q ^ (60 * l ^ 2 + 70 * l + 20) := by
        rw [hto, ← zpow_natCast (q ^ 10), Int.toNat_of_nonneg hnn, ← zpow_ofNat q 10, ← zpow_mul]
        congr 1; ring
      have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
      have hneg1 : (-q) ^ (-3 * (2 * l + 1)) = -(q ^ (-6 * l - 3)) := by
        rw [neg_eq_neg_one_mul, mul_zpow, show -3 * (2 * l + 1) = 2 * (-3 * l - 2) + 1 by ring,
          zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul (-1) 2 (-3 * l - 2), hsq, one_zpow]
        norm_num; congr 1; ring
      have hneg2 : (-q) ^ (3 * (2 * l + 1) + 1) = q ^ (6 * l + 4) := by
        rw [neg_eq_neg_one_mul, mul_zpow, show 3 * (2 * l + 1) + 1 = 2 * (3 * l + 2) by ring,
          zpow_mul (-1) 2 (3 * l + 2), hsq, one_zpow, one_mul]
        congr 1; ring
      rw [hpowQ, hneg1, hneg2, mul_sub, mul_neg, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      · congr 2; ring
      · congr 1; ring
    have hFe_s : Summable (fun l : ℤ => F (2 * l)) := by
      simp_rw [hF_even]; exact hs1.add hs3
    let e_flip : ℤ ≃ ℤ :=
      { toFun := fun l => -l - 1, invFun := fun l => -l - 1,
        left_inv := fun l => by ring, right_inv := fun l => by ring }
    have hs2f : Summable (fun l : ℤ => q ^ (60 * (-l - 1) ^ 2 + 44 * (-l - 1) + 8)) :=
      hs2.comp_injective e_flip.injective
    have hFo_s : Summable (fun l : ℤ => F (2 * l + 1)) := by
      simp_rw [hF_odd]; exact hs4.neg.sub hs2f
    have htsum := tsum_int_even_add_odd F hFe_s hFo_s
    change ∑' n : ℤ, F n = _
    rw [htsum]
    simp_rw [hF_even, hF_odd]
    have h2_flip : ∑' l : ℤ, q ^ (60 * (-l - 1) ^ 2 + 44 * (-l - 1) + 8) =
        ∑' l : ℤ, q ^ (60 * l ^ 2 + 44 * l + 8) :=
      e_flip.tsum_eq (fun l => q ^ (60 * l ^ 2 + 44 * l + 8))
    rw [hs1.tsum_add hs3, hs4.neg.tsum_sub hs2f, tsum_neg, h2_flip]
    rw [((hs1.sub hs2).add hs3).tsum_sub hs4, (hs1.sub hs2).tsum_add hs3, hs1.tsum_sub hs2]
    ring

/-- **Andrews' identity for the second Rogers–Ramanujan series.** Let $q$ be a complex number
with $|q| < 1$, write $(q;q)_j = \prod_{i=1}^{j} (1 - q^i)$ for $j \ge 0$, and let
$(q^2;q^2)_\infty = \prod_{n=0}^{\infty} (1 - q^{2n+2})$ be the infinite q-Pochhammer symbol. Then

$$(q^2;q^2)_\infty \sum_{j=0}^{\infty} \frac{q^{j^2+j}}{(q;q)_j} = \sum_{\lambda \in \mathbb{Z}}
\left(q^{60\lambda^2+8\lambda} - q^{60\lambda^2+32\lambda+4} + q^{60\lambda^2+28\lambda+3} -
q^{60\lambda^2+52\lambda+11}\right).$$

All exponents on the right are nonnegative for integer $\lambda$.

Source: John Greene and James A. Sellers, *Extending Recent Parity Results of Nyirenda and
Mugwangwavari for Partitions with Initial Repetitions*, INTEGERS 25 (2025), Article A32,
Theorem 12 (`integers-2025-A32-thm-12`), quoting Andrews. -/
public theorem andrews_rogersRamanujan_second_dissection (q : ℂ) (hq : ‖q‖ < 1) :
    QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) *
      ∑' j : ℕ, q ^ (j ^ 2 + j) / ∏ i ∈ Finset.range j, (1 - q ^ (i + 1)) =
    ∑' l : ℤ, (q ^ (60 * l ^ 2 + 8 * l) - q ^ (60 * l ^ 2 + 32 * l + 4) +
      q ^ (60 * l ^ 2 + 28 * l + 3) - q ^ (60 * l ^ 2 + 52 * l + 11)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq10 : ‖q ^ 10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq20 : ‖q ^ 20‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  by_cases hq0 : q = 0
  · subst hq0
    have h00 : QPochhammer.qPochhammerInf ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) hq2 = 1 := by
      simp only [zero_pow two_ne_zero]
      rw [← euler_two 0 0 (by simp), tsum_eq_single 0]
      · simp [qPochFinC_zero]
      · intro j hj; simp [zero_pow hj]
    rw [h00, one_mul, tsum_eq_single 0]
    · simp only [zero_pow two_ne_zero, add_zero, pow_zero, Finset.range_zero, Finset.prod_empty,
        div_one]
      symm
      rw [tsum_eq_single (0 : ℤ)]
      · norm_num
      · intro l hl
        have h1 : 60 * l ^ 2 + 8 * l ≠ 0 := by
          rcases lt_or_gt_of_ne hl with h | h
          · have : l ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ l := by omega
            nlinarith
        have h2 : 60 * l ^ 2 + 32 * l + 4 ≠ 0 := by
          rcases lt_or_gt_of_ne hl with h | h
          · have : l ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ l := by omega
            nlinarith
        have h3 : 60 * l ^ 2 + 28 * l + 3 ≠ 0 := by
          rcases lt_or_gt_of_ne hl with h | h
          · have : l ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ l := by omega
            nlinarith
        have h4 : 60 * l ^ 2 + 52 * l + 11 ≠ 0 := by
          rcases lt_or_gt_of_ne hl with h | h
          · have : l ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ l := by omega
            nlinarith
        simp [zero_zpow _ h1, zero_zpow _ h2, zero_zpow _ h3, zero_zpow _ h4]
    · intro j hj; simp [zero_pow (by omega : j ^ 2 + j ≠ 0)]
  · change QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 *
        ∑' j : ℕ, q ^ (j ^ 2 + j) / qPochFinC q j = _
    rw [rogersRamanujan_second_analytic q hq]
    have hw := watson_quintuple_product (q ^ 10) (-(q ^ 3)) hq10
      (neg_ne_zero.mpr (pow_ne_zero 3 hq0))
    have hprod_id : QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 *
        (QPochhammer.qPochhammerInf (q ^ 2) (q ^ 5) hq5 *
          QPochhammer.qPochhammerInf (q ^ 3) (q ^ 5) hq5)⁻¹ =
        QPochhammer.qPochhammerInf (q ^ 10) (q ^ 10) hq10 *
        QPochhammer.qPochhammerInf (-(q ^ 3)) (q ^ 10) hq10 *
        QPochhammer.qPochhammerInf (q ^ 10 / -(q ^ 3)) (q ^ 10) hq10 *
        QPochhammer.qPochhammerInf (q ^ 10 * (-(q ^ 3)) ^ 2) ((q ^ 10) ^ 2)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq10 two_ne_zero) *
        QPochhammer.qPochhammerInf (q ^ 10 / (-(q ^ 3)) ^ 2) ((q ^ 10) ^ 2)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq10 two_ne_zero) := by
      have hq2_split : QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2) hq2 =
          QPochhammer.qPochhammerInf (q ^ 2) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (q ^ 4) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (q ^ 6) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (q ^ 8) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (q ^ 10) (q ^ 10) hq10 := by
        have h := qPochhammerInf_split5 (q ^ 2) (q ^ 2) hq2
        simpa only [show (q ^ 2) ^ 5 = q ^ 10 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring,
          show q ^ 2 * (q ^ 2) ^ 2 = q ^ 6 by ring, show q ^ 2 * (q ^ 2) ^ 3 = q ^ 8 by ring,
          show q ^ 2 * (q ^ 2) ^ 4 = q ^ 10 by ring] using h
      have h2_split5 : QPochhammer.qPochhammerInf (q ^ 2) (q ^ 5) hq5 =
          QPochhammer.qPochhammerInf (q ^ 2) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (q ^ 7) (q ^ 10) hq10 := by
        rw [qPochhammerInf_split2 (q ^ 2) (q ^ 5) hq5]
        congr 1 <;> exact qPochhammerInf_congr_arg _ _ (by ring) (by ring)
      have h3_split5 : QPochhammer.qPochhammerInf (q ^ 3) (q ^ 5) hq5 =
          QPochhammer.qPochhammerInf (q ^ 3) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (q ^ 8) (q ^ 10) hq10 := by
        rw [qPochhammerInf_split2 (q ^ 3) (q ^ 5) hq5]
        congr 1 <;> exact qPochhammerInf_congr_arg _ _ (by ring) (by ring)
      have h4_split : QPochhammer.qPochhammerInf (q ^ 4) (q ^ 10) hq10 =
          QPochhammer.qPochhammerInf (q ^ 4) (q ^ 20) hq20 *
          QPochhammer.qPochhammerInf (q ^ 14) (q ^ 20) hq20 := by
        rw [qPochhammerInf_split2 (q ^ 4) (q ^ 10) hq10]
        congr 1 <;> exact qPochhammerInf_congr_arg _ _ (by ring) (by ring)
      have h6_split : QPochhammer.qPochhammerInf (q ^ 6) (q ^ 10) hq10 =
          QPochhammer.qPochhammerInf (q ^ 6) (q ^ 20) hq20 *
          QPochhammer.qPochhammerInf (q ^ 16) (q ^ 20) hq20 := by
        rw [qPochhammerInf_split2 (q ^ 6) (q ^ 10) hq10]
        congr 1 <;> exact qPochhammerInf_congr_arg _ _ (by ring) (by ring)
      have hneg3 : QPochhammer.qPochhammerInf (q ^ 3) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (-(q ^ 3)) (q ^ 10) hq10 =
          QPochhammer.qPochhammerInf (q ^ 6) (q ^ 20) hq20 := by
        rw [qPochhammerInf_mul_neg (q ^ 3) (q ^ 10) hq10]
        exact qPochhammerInf_congr_arg _ _ (by ring) (by ring)
      have hneg7 : QPochhammer.qPochhammerInf (q ^ 7) (q ^ 10) hq10 *
          QPochhammer.qPochhammerInf (-(q ^ 7)) (q ^ 10) hq10 =
          QPochhammer.qPochhammerInf (q ^ 14) (q ^ 20) hq20 := by
        rw [qPochhammerInf_mul_neg (q ^ 7) (q ^ 10) hq10]
        exact qPochhammerInf_congr_arg _ _ (by ring) (by ring)
      have hsimp1 : q ^ 10 / -(q ^ 3) = -(q ^ 7) := by field_simp [hq0]
      have hsimp2 : q ^ 10 * (-(q ^ 3)) ^ 2 = q ^ 16 := by ring
      have hsimp3 : q ^ 10 / (-(q ^ 3)) ^ 2 = q ^ 4 := by field_simp [hq0]
      have hsimp4 : (q ^ 10) ^ 2 = q ^ 20 := by ring
      have hne_den : QPochhammer.qPochhammerInf (q ^ 2) (q ^ 5) hq5 *
          QPochhammer.qPochhammerInf (q ^ 3) (q ^ 5) hq5 ≠ 0 :=
        mul_ne_zero
          (qPochhammerInf_ne_zero_of_norm_lt_one hq5
            (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero))
          (qPochhammerInf_ne_zero_of_norm_lt_one hq5
            (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)))
      apply mul_right_cancel₀ hne_den
      rw [mul_assoc, inv_mul_cancel₀ hne_den, mul_one, hq2_split, h2_split5, h3_split5, h4_split,
        h6_split, ← hneg3, ← hneg7]
      simp only [hsimp1, hsimp2, hsimp3, hsimp4]
      ring
    rw [hprod_id, hw]
    have hs1 := summable_zpow_quad_60 hq 8 0 (fun l => by
      rcases le_or_gt 0 l with h | h
      · nlinarith
      · have : l ≤ -1 := by omega
        nlinarith)
    simp only [add_zero] at hs1
    have hs2 := summable_zpow_quad_60 hq 32 4 (fun l => by nlinarith [sq_nonneg (60 * l + 16)])
    have hs3 := summable_zpow_quad_60 hq 28 3 (fun l => by nlinarith [sq_nonneg (60 * l + 14)])
    have hs4 := summable_zpow_quad_60 hq 52 11 (fun l => by nlinarith [sq_nonneg (60 * l + 26)])
    let F (n : ℤ) : ℂ :=
      (q ^ 10) ^ (n * (3 * n + 1) / 2).toNat * ((-(q ^ 3)) ^ (-3 * n) - (-(q ^ 3)) ^ (3 * n + 1))
    have hF_even : ∀ l : ℤ, F (2 * l) =
        q ^ (60 * (-l) ^ 2 + 8 * (-l)) + q ^ (60 * l ^ 2 + 28 * l + 3) := by
      intro l
      dsimp only [F]
      have hto : (2 * l * (3 * (2 * l) + 1) / 2).toNat = (l * (6 * l + 1)).toNat := by
        congr 1; rw [show 2 * l * (3 * (2 * l) + 1) = 2 * (l * (6 * l + 1)) by ring,
          Int.mul_ediv_cancel_left _ (by decide)]
      have hnn : 0 ≤ l * (6 * l + 1) := by
        rcases le_or_gt 0 l with h | h
        · nlinarith
        · have : l ≤ -1 := by omega
          nlinarith
      have hpowQ : (q ^ 10) ^ (2 * l * (3 * (2 * l) + 1) / 2).toNat =
          q ^ (60 * l ^ 2 + 10 * l) := by
        rw [hto, ← zpow_natCast (q ^ 10), Int.toNat_of_nonneg hnn, ← zpow_ofNat q 10, ← zpow_mul]
        congr 1; ring
      have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
      have hneg1 : (-(q ^ 3)) ^ (-3 * (2 * l)) = q ^ (-18 * l) := by
        rw [neg_eq_neg_one_mul, mul_zpow, show -3 * (2 * l) = 2 * (-3 * l) by ring,
          zpow_mul (-1) 2 (-3 * l), hsq, one_zpow, one_mul, ← zpow_ofNat q 3, ← zpow_mul]
        congr 1; ring
      have hneg2 : (-(q ^ 3)) ^ (3 * (2 * l) + 1) = -(q ^ (18 * l + 3)) := by
        rw [neg_eq_neg_one_mul, mul_zpow, show 3 * (2 * l) + 1 = 2 * (3 * l) + 1 by ring,
          zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul (-1) 2 (3 * l), hsq, one_zpow,
          ← zpow_ofNat q 3, ← zpow_mul]
        norm_num; congr 1; ring
      rw [hpowQ, hneg1, hneg2, sub_neg_eq_add, mul_add, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1 <;> (congr 1; ring)
    have hF_odd : ∀ l : ℤ, F (2 * l + 1) =
        -(q ^ (60 * l ^ 2 + 52 * l + 11)) - q ^ (60 * (-l - 1) ^ 2 + 32 * (-l - 1) + 4) := by
      intro l
      dsimp only [F]
      have hto : ((2 * l + 1) * (3 * (2 * l + 1) + 1) / 2).toNat =
          ((2 * l + 1) * (3 * l + 2)).toNat := by
        congr 1; rw [show (2 * l + 1) * (3 * (2 * l + 1) + 1) = 2 * ((2 * l + 1) * (3 * l + 2)) by
          ring, Int.mul_ediv_cancel_left _ (by decide)]
      have hnn : 0 ≤ (2 * l + 1) * (3 * l + 2) := by
        rcases le_or_gt 0 l with h | h
        · nlinarith
        · have : l ≤ -1 := by omega
          nlinarith
      have hpowQ : (q ^ 10) ^ ((2 * l + 1) * (3 * (2 * l + 1) + 1) / 2).toNat =
          q ^ (60 * l ^ 2 + 70 * l + 20) := by
        rw [hto, ← zpow_natCast (q ^ 10), Int.toNat_of_nonneg hnn, ← zpow_ofNat q 10, ← zpow_mul]
        congr 1; ring
      have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
      have hneg1 : (-(q ^ 3)) ^ (-3 * (2 * l + 1)) = -(q ^ (-18 * l - 9)) := by
        rw [neg_eq_neg_one_mul, mul_zpow, show -3 * (2 * l + 1) = 2 * (-3 * l - 2) + 1 by ring,
          zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul (-1) 2 (-3 * l - 2), hsq, one_zpow,
          ← zpow_ofNat q 3, ← zpow_mul]
        norm_num; congr 1; ring
      have hneg2 : (-(q ^ 3)) ^ (3 * (2 * l + 1) + 1) = q ^ (18 * l + 12) := by
        rw [neg_eq_neg_one_mul, mul_zpow, show 3 * (2 * l + 1) + 1 = 2 * (3 * l + 2) by ring,
          zpow_mul (-1) 2 (3 * l + 2), hsq, one_zpow, one_mul, ← zpow_ofNat q 3, ← zpow_mul]
        congr 1; ring
      rw [hpowQ, hneg1, hneg2, mul_sub, mul_neg, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      · congr 2; ring
      · congr 1; ring
    have hs1n : Summable (fun l : ℤ => q ^ (60 * (-l) ^ 2 + 8 * (-l))) :=
      hs1.comp_injective (Equiv.neg ℤ).injective
    have hFe_s : Summable (fun l : ℤ => F (2 * l)) := by
      simp_rw [hF_even]; exact hs1n.add hs3
    let e_flip : ℤ ≃ ℤ :=
      { toFun := fun l => -l - 1, invFun := fun l => -l - 1,
        left_inv := fun l => by ring, right_inv := fun l => by ring }
    have hs2f : Summable (fun l : ℤ => q ^ (60 * (-l - 1) ^ 2 + 32 * (-l - 1) + 4)) :=
      hs2.comp_injective e_flip.injective
    have hFo_s : Summable (fun l : ℤ => F (2 * l + 1)) := by
      simp_rw [hF_odd]; exact hs4.neg.sub hs2f
    have htsum := tsum_int_even_add_odd F hFe_s hFo_s
    change ∑' n : ℤ, F n = _
    rw [htsum]
    simp_rw [hF_even, hF_odd]
    have h1_flip : ∑' l : ℤ, q ^ (60 * (-l) ^ 2 + 8 * (-l)) =
        ∑' l : ℤ, q ^ (60 * l ^ 2 + 8 * l) :=
      (Equiv.neg ℤ).tsum_eq (fun l => q ^ (60 * l ^ 2 + 8 * l))
    have h2_flip : ∑' l : ℤ, q ^ (60 * (-l - 1) ^ 2 + 32 * (-l - 1) + 4) =
        ∑' l : ℤ, q ^ (60 * l ^ 2 + 32 * l + 4) :=
      e_flip.tsum_eq (fun l => q ^ (60 * l ^ 2 + 32 * l + 4))
    rw [hs1n.tsum_add hs3, hs4.neg.tsum_sub hs2f, tsum_neg, h1_flip, h2_flip]
    rw [((hs1.sub hs2).add hs3).tsum_sub hs4, (hs1.sub hs2).tsum_add hs3, hs1.tsum_sub hs2]
    ring

end

end MetaMathlibExt
