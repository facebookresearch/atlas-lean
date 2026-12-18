/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.ENat.Lattice
import MathlibExt.Probability.Independence.Blocks
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The longest run of heads

At time $2^{k^2}$, runs of length $(k+1)^2$ are unlikely by a union bound. By time
$2^{(k+1)^2}$ there is room for $k2^{k^2}$ disjoint trials for a run of length $k^2$.
Both failure probabilities are summable. Monotonicity interpolates between these times.
-/

open Filter Finset MeasureTheory Topology
open scoped ENNReal

namespace ProbabilityTheory.HeadRuns

variable {Ω : Type*}

private def window (A : ℤ → Set Ω) (e : ℤ) (k : ℕ) : Set Ω :=
  ⋂ i ∈ Ioc (e - k) e, A i

/-- **Longest head run ending by time $n$.** For head events $A_i$, $i\in\mathbb Z$, take the
supremum of the lengths of all consecutive head runs ending at times $1,\ldots,n$. The empty
supremum is zero; an unbounded run has length $\infty$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[Example 2.3.12, p. 74](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=82). -/
@[expose] public noncomputable def longestHeadRun (A : ℤ → Set Ω) (n : ℕ) (ω : Ω) : ℕ∞ :=
  ⨆ j < n, ⨆ k : ℕ, ⨆ _ : ω ∈ ⋂ i ∈ Ioc ((j + 1 : ℕ) - (k : ℤ)) (j + 1 : ℕ), A i,
    (k : ℕ∞)

private lemma le_longest {A : ℤ → Set Ω} {n j k : ℕ} {ω : Ω} (hj : j < n)
    (h : ω ∈ window A (j + 1 : ℕ) k) : (k : ℕ∞) ≤ longestHeadRun A n ω :=
  le_iSup_of_le j (le_iSup_of_le hj (le_iSup_of_le k (le_iSup_of_le h le_rfl)))

private lemma mono_longest (A : ℤ → Set Ω) (ω : Ω) : Monotone (fun n ↦ longestHeadRun A n ω) := by
  intro n m h
  exact iSup_le fun j ↦ iSup_le fun hj ↦ iSup_le fun k ↦ iSup_le fun hω ↦
    le_longest (lt_of_lt_of_le hj h) hω

private lemma long_subset (A : ℤ → Set Ω) (n k : ℕ) (hk : 0 < k) :
    {ω | (k : ℕ∞) ≤ longestHeadRun A n ω} ⊆ ⋃ j ∈ range n, window A (j + 1 : ℕ) k := by
  intro ω hω
  by_contra h
  have hbound : longestHeadRun A n ω ≤ ((k - 1 : ℕ) : ℕ∞) := by
    refine iSup_le fun j ↦ iSup_le fun hj ↦ iSup_le fun l ↦ iSup_le fun hl ↦ ?_
    apply ENat.natCast_le_natCast.mpr
    by_contra! hbig
    have hkl : k ≤ l := by omega
    apply h
    refine Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨mem_range.mpr hj, ?_⟩⟩
    simp only [window, Set.mem_iInter, mem_Ioc] at hl ⊢
    exact fun i hi ↦ hl i ⟨by omega, hi.2⟩
  have := ENat.natCast_le_natCast.mp (hω.trans hbound)
  omega

variable [MeasurableSpace Ω] {μ : Measure Ω}

private lemma prob_window {A : ℤ → Set Ω} (hi : iIndepSet A μ)
    (hp : ∀ i, μ.real (A i) = 1 / 2) (e : ℤ) (k : ℕ) :
    μ.real (window A e k) = (1 / 2 : ℝ) ^ k := by
  rw [window, measureReal_def, hi.meas_biInter, ENNReal.toReal_prod]
  simp [← measureReal_def, hp, Int.card_Ioc]

-- These disjoint blocks start at the first trial, not in the past.
private def chunk (H : ℕ → Set Ω) (l b : ℕ) : Set Ω := ⋂ i ∈ Ico (b * l) ((b + 1) * l), H i

private lemma prob_no_chunk {H : ℕ → Set Ω} (hm : ∀ i, MeasurableSet (H i)) (hi : iIndepSet H μ)
    (hp : ∀ i, μ.real (H i) = 1 / 2) (l b : ℕ) :
    μ.real (⋂ j ∈ range b, (chunk H l j)ᶜ) = (1 - (1 / 2 : ℝ) ^ l) ^ b := by
  have := hi.isProbabilityMeasure
  have hprob (j : ℕ) : μ.real (chunk H l j) = (1 / 2 : ℝ) ^ l := by
    rw [chunk, measureReal_def, hi.meas_biInter, ENNReal.toReal_prod]
    simp [← measureReal_def, hp, Nat.card_Ico, Nat.add_mul]
  have hD : iIndepSet (fun j ↦ (chunk H l j)ᶜ) μ := by
    apply hi.iIndepSet_of_measurableSet_generateFrom hm (fun i ↦ i / l)
    intro j
    apply MeasurableSet.compl
    exact (Ico (j * l) ((j + 1) * l)).measurableSet_biInter fun i h ↦
      MeasurableSpace.measurableSet_generateFrom ⟨i, Nat.div_eq_of_lt_le (mem_Ico.mp h).1
        (mem_Ico.mp h).2, rfl⟩
  rw [measureReal_def, hD.meas_biInter, ENNReal.toReal_prod]
  have hm' (j : ℕ) : MeasurableSet (chunk H l j) :=
    (Ico (j * l) ((j + 1) * l)).measurableSet_biInter fun i _ ↦ hm i
  have hcomp (j : ℕ) : μ.real (chunk H l j)ᶜ = 1 - (1 / 2 : ℝ) ^ l := by
    rw [measureReal_compl (μ := μ) (hm' j), probReal_univ, hprob]
  simp only [← measureReal_def, hcomp, prod_const, card_range]

omit [MeasurableSpace Ω] in
private lemma short_subset (A : ℤ → Set Ω) {n l b : ℕ} (hl : 0 < l) (hfit : b * l ≤ n) :
    {ω | longestHeadRun A n ω < (l : ℕ∞)} ⊆
      ⋂ j ∈ range b, (chunk (fun i : ℕ ↦ A (i + 1 : ℕ)) l j)ᶜ := by
  intro ω hω
  simp only [Set.mem_iInter, mem_range, Set.mem_compl_iff]
  intro j hj hchunk
  have hjl : 0 < (j + 1) * l := by positivity
  have hle : (j + 1) * l ≤ n := (Nat.mul_le_mul_right l hj).trans hfit
  apply not_le_of_gt hω (le_longest (j := (j + 1) * l - 1) (by omega) ?_)
  rw [show (j + 1) * l - 1 + 1 = (j + 1) * l by omega]
  simp only [window, chunk, Set.mem_iInter, mem_Ioc, mem_Ico] at hchunk ⊢
  intro i hi'
  push_cast at hi'
  have hnonneg : 0 ≤ i - 1 := by
    nlinarith [hi'.1, mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg l)]
  let u := (i - 1).toNat
  have hu : (u : ℤ) = i - 1 := Int.toNat_of_nonneg hnonneg
  have hul : j * l ≤ u ∧ u < (j + 1) * l := by
    zify
    constructor <;> nlinarith [hi'.1, hi'.2]
  have heq : ((u + 1 : ℕ) : ℤ) = i := by push_cast; omega
  exact heq ▸ hchunk u hul

private def checkpoint (k : ℕ) := 2 ^ (k ^ 2)

private lemma checkpoint_top : Tendsto checkpoint atTop atTop := by
  apply tendsto_atTop_mono (g := checkpoint) (f := id) _ tendsto_id
  intro k
  have hk : k ≤ k ^ 2 := Nat.le_self_pow (by decide) _
  exact hk.trans Nat.lt_two_pow_self.le

private lemma log_checkpoint (k : ℕ) : Real.logb 2 (checkpoint k) = (k : ℝ) ^ 2 := by
  simp [checkpoint, Real.logb_pow]

private lemma ae_eventually_avoid {s : ℕ → Set Ω} [IsProbabilityMeasure μ] {g : ℕ → ℝ}
    (hs : Summable g) (h : ∀ᶠ k in atTop, μ.real (s k) ≤ g k) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ s k := by
  have hsum : Summable fun k ↦ μ.real (s k) := by
    apply hs.of_norm_bounded_eventually
    simpa [Nat.cofinite_eq_atTop, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using h
  apply ae_eventually_notMem
  simpa only [ofReal_measureReal (measure_ne_top μ _)] using hsum.tsum_ofReal_lt_top.ne

private lemma checkpoint_bounds {A : ℤ → Set Ω}
    (hw : ∀ (e k : ℕ), μ.real (window A (e + 1 : ℕ) k) ≤ (1 / 2 : ℝ) ^ k)
    (hm : ∀ i : ℕ, MeasurableSet (A (i + 1 : ℕ)))
    (hi : iIndepSet (fun i : ℕ ↦ A (i + 1 : ℕ)) μ)
    (hp : ∀ i : ℕ, μ.real (A (i + 1 : ℕ)) = 1 / 2) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop,
      longestHeadRun A (checkpoint k) ω < ((k + 1) ^ 2 : ℕ) ∧
        (k ^ 2 : ℕ) ≤ longestHeadRun A (checkpoint (k + 1)) ω := by
  have := hi.isProbabilityMeasure
  have upper : ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, ω ∉
      {x | (((k + 1) ^ 2 : ℕ) : ℕ∞) ≤ longestHeadRun A (checkpoint k) x} := by
    apply ae_eventually_avoid (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num))
    refine .of_forall fun k ↦ ?_
    calc
      _ ≤ _ := measureReal_mono (long_subset A (checkpoint k) ((k + 1) ^ 2) (by positivity))
        (measure_ne_top μ _)
      _ ≤ _ := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ range (checkpoint k), (1 / 2 : ℝ) ^ ((k + 1) ^ 2) := sum_le_sum fun j _ ↦ hw j _
      _ ≤ (1 / 2 : ℝ) ^ k := by
        simp only [sum_const, card_range, nsmul_eq_mul, checkpoint, Nat.cast_pow, Nat.cast_ofNat]
        rw [show (k + 1) ^ 2 = k ^ 2 + k + (k + 1) by ring, pow_add, pow_add]
        have hc : (2 : ℝ) ^ (k ^ 2) * (1 / 2 : ℝ) ^ (k ^ 2) = 1 := by rw [← mul_pow]; norm_num
        simp only [← mul_assoc, hc, one_mul]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have lower : ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, ω ∉
      {x | longestHeadRun A (checkpoint (k + 1)) x < ((k ^ 2 : ℕ) : ℕ∞)} := by
    apply ae_eventually_avoid (summable_geometric_of_lt_one (r := Real.exp (-1))
      (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)))
    have hlim := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
    have small := hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
    filter_upwards [small, eventually_gt_atTop 0] with k hsmall hk
    have hpoly : k ^ 3 ≤ 2 ^ k := by
      have h := (div_lt_one (by positivity : 0 < (2 : ℝ) ^ k)).mp hsmall
      exact_mod_cast h.le
    let l := k ^ 2
    let b := k * 2 ^ l
    have hl : 0 < l := pow_pos hk _
    have hfit : b * l ≤ checkpoint (k + 1) := by
      calc b * l = k ^ 3 * 2 ^ l := by dsimp [b, l]; ring
           _ ≤ 2 ^ k * 2 ^ l := Nat.mul_le_mul_right _ hpoly
           _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); dsimp [l]; nlinarith
    have hq : (1 / 2 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmul : (b : ℝ) * (1 / 2 : ℝ) ^ l = k := by
      simp [b, one_div]
    calc
      _ ≤ _ := measureReal_mono (short_subset A hl hfit)
      _ = _ := prob_no_chunk hm hi hp l b
      _ ≤ Real.exp (-((1 / 2 : ℝ) ^ l)) ^ b := pow_le_pow_left₀ (sub_nonneg.mpr hq)
        (by linarith [Real.add_one_le_exp (-((1 / 2 : ℝ) ^ l))]) b
      _ = Real.exp (-1) ^ k := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_neg, hmul]; simp
  filter_upwards [upper, lower] with ω hu hl
  filter_upwards [hu, hl] with k hu' hl'
  exact ⟨lt_of_not_ge hu', le_of_not_gt hl'⟩

private lemma eventually_bracket {p : ℕ → Prop}
    (h : ∀ᶠ k in atTop, ∀ n, checkpoint (k + 1) ≤ n → n < checkpoint (k + 2) → p n) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (checkpoint (K + 1))] with n hn
  have htop := checkpoint_top.comp (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk, h₁, h₂⟩ := htop.exists_le_lt_succ hn
  exact hK k hk n h₁ h₂

private lemma run_limit {L : ℕ → ℕ∞} (hm : Monotone L)
    (h : ∀ᶠ k : ℕ in atTop, L (checkpoint k) < ((k + 1) ^ 2 : ℕ) ∧
        (k ^ 2 : ℕ) ≤ L (checkpoint (k + 1))) :
    (∀ n, L n ≠ ⊤) ∧ Tendsto (fun n : ℕ ↦ (L n).toNat / Real.logb 2 n) atTop (𝓝 1) := by
  have hfin (n : ℕ) : L n ≠ ⊤ := by
    obtain ⟨k, hk, hb⟩ := (h.and (checkpoint_top.eventually_ge_atTop n)).exists
    exact ((hm hb).trans_lt (hk.1.trans (ENat.natCast_lt_top _))).ne
  refine ⟨hfin, ?_⟩
  have hbound : ∀ᶠ k : ℕ in atTop, ∀ n, checkpoint (k + 1) ≤ n → n < checkpoint (k + 2) →
      (k : ℝ) ^ 2 / (k + 2) ^ 2 ≤ (L n).toNat / Real.logb 2 n ∧
        (L n).toNat / Real.logb 2 n ≤ ((k : ℝ) + 3) ^ 2 / (k + 1) ^ 2 := by
    filter_upwards [h, (tendsto_add_atTop_nat 2).eventually h] with k hk hk'
    intro n hn hn'
    have hlo : ((k ^ 2 : ℕ) : ℕ∞) ≤ L n := hk.2.trans (hm hn)
    have hhi : L n ≤ (((k + 2 + 1) ^ 2 : ℕ) : ℕ∞) := (hm hn'.le).trans hk'.1.le
    have hlo' : (k : ℝ) ^ 2 ≤ (L n).toNat := by
      rw [← ENat.natCast_toNat (hfin n)] at hlo
      exact_mod_cast ENat.natCast_le_natCast.mp hlo
    have hhi' : ((L n).toNat : ℝ) ≤ ((k : ℝ) + 3) ^ 2 := by
      exact_mod_cast ENat.toNat_le_of_le_natCast hhi
    have hc : 0 < (checkpoint (k + 1) : ℝ) := by unfold checkpoint; positivity
    have hn₁ : (checkpoint (k + 1) : ℝ) ≤ n := by exact_mod_cast hn
    have loglo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hc hn₁
    have loghi := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (hc.trans_le hn₁)
      (by exact_mod_cast hn'.le : (n : ℝ) ≤ checkpoint (k + 2))
    rw [log_checkpoint] at loglo loghi
    push_cast at loglo loghi
    exact ⟨div_le_div₀ (by positivity) hlo' (lt_of_lt_of_le (by positivity) loglo) loghi,
      div_le_div₀ (by positivity) hhi' (by positivity) loglo⟩
  have hz : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ratios (a b : ℝ) : Tendsto (fun k : ℕ ↦ ((k : ℝ) + a) ^ 2 / (k + b) ^ 2) atTop (𝓝 1) := by
    have h₁ := ((tendsto_const_nhds (x := (1 : ℝ))).add (hz.const_mul a)).pow 2
    have h₂ := ((tendsto_const_nhds (x := (1 : ℝ))).add (hz.const_mul b)).pow 2
    have ht := h₁.div h₂ (by norm_num)
    simp only [mul_zero, add_zero, one_pow, div_one] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    change (1 + a * (k : ℝ)⁻¹) ^ 2 / (1 + b * (k : ℝ)⁻¹) ^ 2 = _
    have hk' : (k : ℝ) ≠ 0 := by positivity
    rw [show 1 + a * (k : ℝ)⁻¹ = (k + a) / k by field_simp,
      show 1 + b * (k : ℝ)⁻¹ = (k + b) / k by field_simp, div_pow, div_pow,
      div_div_div_cancel_right₀]
    positivity
  apply tendsto_order.2
  constructor
  · intro a ha
    apply eventually_bracket
    have ht := (tendsto_order.mp (ratios 0 2)).1 a ha
    simp only [add_zero] at ht
    filter_upwards [ht, hbound] with k hk hb n hn hn'
    exact hk.trans_le (hb n hn hn').1
  · intro a ha
    apply eventually_bracket
    filter_upwards [(ratios 3 1).eventually_lt_const ha, hbound] with k hk hb n hn hn'
    exact (hb n hn hn').2.trans_lt hk

/-- **Longest head run in a two-sided fair coin sequence.** Let $A_i$ be the mutually independent,
measurable head events of fair flips indexed by the integers. Almost surely, for every $n$ the
longest head run $L_n$ ending at one of the times $1,\ldots,n$ is finite, and
$L_n/\log_2 n\to1$ as $n\to\infty$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
Example 2.3.12, [p. 74, (2.3.1)](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=82).
-/
public theorem ae_tendsto_longestHeadRun_div_logb {A : ℤ → Set Ω}
    (hm : ∀ i, MeasurableSet (A i)) (hi : iIndepSet A μ) (hp : ∀ i, μ.real (A i) = 1 / 2) :
    ∀ᵐ ω ∂μ, (∀ n, longestHeadRun A n ω ≠ ⊤) ∧
      Tendsto (fun n : ℕ ↦ ((longestHeadRun A n ω).toNat : ℝ) / Real.logb 2 n) atTop (𝓝 1) := by
  have h := checkpoint_bounds (fun e k ↦ (prob_window hi hp (e + 1 : ℕ) k).le)
    (fun i ↦ hm _) (hi.precomp (g := fun i : ℕ ↦ ((i + 1 : ℕ) : ℤ))
      (by intro a b hab; dsimp at hab; omega)) (fun i ↦ hp _)
  filter_upwards [h] with ω hω
  exact run_limit (mono_longest A ω) hω

private def extendHeads (A : ℕ → Set Ω) (i : ℤ) : Set Ω :=
  if 0 < i then A (i.toNat - 1) else ∅

omit [MeasurableSpace Ω] in
private lemma window_extendHeads (A : ℕ → Set Ω) (e k : ℕ) :
    window (extendHeads A) (e + 1 : ℕ) k =
      if k ≤ e + 1 then ⋂ i ∈ Ico (e + 1 - k) (e + 1), A i else ∅ := by
  split_ifs with hk
  · ext ω
    simp only [window, Set.mem_iInter, mem_Ioc, mem_Ico]
    constructor
    · intro h i hi
      have hm : ((i + 1 : ℕ) : ℤ) ∈ Ioc (((e + 1 : ℕ) : ℤ) - k) (e + 1 : ℕ) :=
        mem_Ioc.mpr (by omega)
      simpa [extendHeads] using h (i + 1 : ℕ) (mem_Ioc.mp hm)
    · intro h i hi
      have hip : 0 < i := by omega
      have hit : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hip.le
      simpa [extendHeads, hip] using h (i.toNat - 1) (by omega)
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω h
    have hzero : (0 : ℤ) ∈ Ioc (((e + 1 : ℕ) : ℤ) - k) (e + 1 : ℕ) := mem_Ioc.mpr (by omega)
    have hempty := Set.biInter_subset_of_mem (s := ↑(Ioc (((e + 1 : ℕ) : ℤ) - k) (e + 1 : ℕ)))
      (t := extendHeads A) hzero h
    simp [extendHeads] at hempty

/-- **Longest head run in a finite prefix.** For a sequence of head events indexed from zero,
this is the largest number of consecutive heads entirely among the first $n$ flips, with length
zero when none is a head.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[Example 2.3.12, p. 74](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=82). -/
@[expose] public noncomputable def longestHeadRunPrefix (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) : ℕ :=
  (longestHeadRun (fun i ↦ if 0 < i then A (i.toNat - 1) else ∅) n ω).toNat

/-- **Longest head run among the first $n$ fair flips.** For mutually independent measurable
head events, each of probability $1/2$, let $L_n$ count the length of the longest all-head
block in the first $n$ flips. Almost surely $L_n/\log_2 n$ tends to $1$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
Example 2.3.12, [p. 74](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=82),
one-sided form of (2.3.1). -/
public theorem ae_tendsto_longestHeadRunPrefix_div_logb {A : ℕ → Set Ω}
    (hm : ∀ i, MeasurableSet (A i)) (hi : iIndepSet A μ) (hp : ∀ i, μ.real (A i) = 1 / 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ longestHeadRunPrefix A n ω / Real.logb 2 n) atTop (𝓝 1) := by
  have hw (e k : ℕ) : μ.real (window (extendHeads A) (e + 1 : ℕ) k) ≤ (1 / 2 : ℝ) ^ k := by
    rw [window_extendHeads]
    split_ifs with h
    · rw [measureReal_def, hi.meas_biInter, ENNReal.toReal_prod]
      simp only [← measureReal_def, hp, prod_const, Nat.card_Ico, Nat.sub_sub_self h, le_refl]
    · simp
  have hpos : (fun i : ℕ ↦ extendHeads A (i + 1 : ℕ)) = A := by funext i; simp [extendHeads]
  have hb := checkpoint_bounds hw (fun i ↦ by simpa [extendHeads] using hm i)
    (hpos.symm ▸ hi) (fun i ↦ by simpa [extendHeads] using hp i)
  filter_upwards [hb] with ω hω
  exact (run_limit (mono_longest (extendHeads A) ω) hω).2

end ProbabilityTheory.HeadRuns
