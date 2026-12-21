/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem 415

In a long increasing window, a multiple of a fixed primorial forces many earlier totients
to be small relative to their arguments. Each integer contributes the weight `−log(1 − 1/p)`
exactly once for each distinct prime divisor `p`. The product of the interval accounts for one
occurrence of each prime. The weighted sum of its remaining occurrences across different integers,
summed over all primes, is at most a constant times the interval length. The uniform lower bound
for Euler's totient controls the contribution from the product.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem415Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-415`), CC BY 4.0 (Erdős Problems), statement frozen from
https://www.erdosproblems.com/415. The first question (a positive leading
constant) was answered negatively: the cited page records the
Pollack–Pomerance–Treviño [PPT13] asymptotic with an extra iterated-log
denominator, so no `c > 0` works.

Clause map: "ordering pattern" is a permutation `σ` of `Fin k`, appearing in
a value sequence when `σ`-earlier positions hold strictly smaller values;
"`F(n)`, the largest `k` with all `k!` patterns appearing" is `patNum`
(`sSup` over `k ≤ n`, nonempty since `0` qualifies); "`F(n) =
(c+o(1)) log log log n` with `c > 0`" is convergence of the ratio to a
positive `c`. The "first failing pattern" and "most likely pattern"
questions have no precise conjectured form and are not formalized. -/

/-- A permutation `σ` of `Fin k` appears in the values `x 0, …, x (k - 1)` when `σ i < σ j` implies
`x i < x j` for all positions `i, j`: positions that `σ` puts earlier hold smaller values. -/
def patternAppears (k : ℕ) (σ : Equiv.Perm (Fin k)) (x : Fin k → ℕ) : Prop :=
  ∀ i j : Fin k, σ i < σ j → x i < x j

/-- Every permutation `σ` of `Fin k` (all `k!` patterns) appears in some window of consecutive
totient values `φ(m + 1), …, φ(m + k)` with `m + k ≤ n`. -/
def allPatternsBelow (k n : ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin k),
    ∃ m : ℕ, m + k ≤ n ∧
      patternAppears k σ (fun i : Fin k => Nat.totient (m + 1 + (i : ℕ)))

/-- `F(n)`: the largest `k ≤ n` with all patterns appearing below `n`. -/
noncomputable def patNum (n : ℕ) : ℕ :=
  sSup { k : ℕ | k ≤ n ∧ allPatternsBelow k n }

/-- Erdős Problem 415: `F(n) / log log log n → c` for some positive constant `c`. -/
def conjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto
      (fun n : ℕ => (patNum n : ℝ) /
        Real.log (Real.log (Real.log (n : ℝ))))
      Filter.atTop (nhds c)

open Filter Finset Real
open scoped Topology

-- The additive contribution of one prime to log(n / φ(n)).
private noncomputable def weight (p : ℕ) : ℝ := -log (1 - (p : ℝ)⁻¹)

private noncomputable def loss (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, weight p

private lemma weight_bounds {p : ℕ} (hp : p.Prime) :
    (p : ℝ)⁻¹ ≤ weight p ∧ weight p ≤ 2 * (p : ℝ)⁻¹ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hu : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp'
  have hu₀ : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hpos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  unfold weight
  constructor
  · linarith [log_le_sub_one_of_pos hpos]
  · rw [← log_inv]
    apply (log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans
    have hi : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 * (p : ℝ)⁻¹ := by
      rw [← one_div, div_le_iff₀ hpos]
      nlinarith [mul_nonneg hu₀ (sub_nonneg.mpr hu)]
    linarith

private lemma loss_eq {n : ℕ} (hn : 0 < n) : loss n = log n - log n.totient := by
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < 1 - (p : ℝ)⁻¹ := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')
  rw [h, log_mul (by exact_mod_cast hn.ne') (prod_pos hpos).ne',
    log_prod fun p hp ↦ (hpos p hp).ne']
  simp [loss, weight, sum_neg_distrib]

-- No rate of divergence is needed: fix the primorial before taking the length to infinity.
private lemma exists_large_loss (B : ℝ) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : ℕ, 0 < x → d ∣ x → B ≤ loss x := by
  let f := Set.indicator {q : ℕ | q.Prime} (fun q : ℕ ↦ (1 : ℝ) / q)
  obtain ⟨z, hz⟩ : ∃ z, B < ∑ p ∈ range z, f p := by
    by_contra! h
    apply not_summable_one_div_on_primes
    refine summable_of_sum_range_le (fun q ↦ ?_) h
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split <;> positivity
  refine ⟨primorial z, primorial_pos _, fun x hx hd ↦ ?_⟩
  have hsum : B ≤ ∑ p ∈ z.primesBelow, (p : ℝ)⁻¹ := by
    rw [Nat.primesBelow_eq_filter_range, sum_filter]
    simpa only [f, Set.indicator_apply, Set.mem_ofPred_eq, one_div] using hz.le
  apply hsum.trans ((sum_le_sum fun p hp ↦
    (weight_bounds (Nat.prime_of_mem_primesBelow hp)).1).trans ?_)
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hp' := Nat.prime_of_mem_primesBelow hp
    exact Nat.mem_primeFactors.mpr ⟨hp', (hp'.dvd_primorial_iff.mpr
      (Nat.lt_of_mem_primesBelow hp).le).trans hd, hx.ne'⟩
  · intro p hp _
    exact (by positivity : 0 ≤ (p : ℝ)⁻¹).trans (weight_bounds (Nat.prime_of_mem_primeFactors hp)).1

private lemma count_multiples (a t p : ℕ) (hp : 0 < p) :
    (((Ioc a (a + t)).filter fun x ↦ p ∣ x).card : ℝ) ≤ 1 + t / (p : ℝ) := by
  let u : ℚ := (a : ℚ) / p
  let v : ℚ := (t : ℚ) / p
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hf : ⌊u⌋ ≤ ⌊u + v⌋ := Int.floor_mono (le_add_of_nonneg_right hv)
  let N := ((Ioc a (a + t)).filter fun x ↦ p ∣ x).card
  have h : (N : ℤ) = max (⌊u + v⌋ - ⌊u⌋) 0 := by
    simpa only [Nat.modEq_zero_iff_dvd, Nat.cast_zero, sub_zero, Nat.cast_add, add_div] using
      Nat.Ioc_filter_modEq_card a (a + t) hp 0
  rw [max_eq_left (sub_nonneg.mpr hf)] at h
  have hq : (N : ℚ) = (⌊u + v⌋ : ℚ) - (⌊u⌋ : ℚ) := by exact_mod_cast h
  have hle : (N : ℚ) ≤ 1 + v := by
    linarith only [hq, Int.floor_le (u + v), Int.lt_floor_add_one u]
  simpa only [v, Rat.cast_natCast, Rat.cast_add, Rat.cast_one, Rat.cast_div] using
    (Rat.cast_le (K := ℝ)).2 hle

private noncomputable def squareSum : ℝ := ∑' j : ℕ, (1 : ℝ) / (j : ℝ) ^ 2

-- Charge the first occurrence of each prime to P. Its other occurrences contribute O(t).
private lemma interval_loss (a t P : ℕ) (hP : 0 < P)
    (hdiv : ∀ x ∈ Ioc a (a + t), x ∣ P) :
    ∑ x ∈ Ioc a (a + t), loss x ≤ loss P + (t : ℝ) * (2 * squareSum) := by
  let J := Ioc a (a + t)
  have heq (x : ℕ) (hx : x ∈ J) : loss x =
      ∑ p ∈ P.primeFactors, if p ∣ x then weight p else 0 := by
    rw [← sum_filter]
    have h : (P.primeFactors.filter fun p ↦ p ∣ x) = x.primeFactors := by
      ext p
      rw [mem_filter]
      exact ⟨fun ⟨hp, hd⟩ ↦ Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd,
        (lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hx).1).ne'⟩,
        fun hp ↦ ⟨Nat.primeFactors_mono (hdiv x hx) hP.ne' hp, Nat.dvd_of_mem_primeFactors hp⟩⟩
    rw [h, loss]
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum
    P.primeFactors (fun i _ ↦ by positivity)
  change ∑ x ∈ J, loss x ≤ _
  rw [sum_congr rfl heq, sum_comm]
  calc
    _ ≤ ∑ p ∈ P.primeFactors, (weight p + (t : ℝ) * 2 * (1 / (p : ℝ) ^ 2)) := by
      refine sum_le_sum fun p hp ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      obtain ⟨hl, hu⟩ := weight_bounds (Nat.prime_of_mem_primeFactors hp)
      have h := mul_le_mul_of_nonneg_right
        (count_multiples a t p (Nat.prime_of_mem_primeFactors hp).pos)
        ((by positivity : 0 ≤ (p : ℝ)⁻¹).trans hl)
      apply h.trans
      have h' := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (t : ℝ) / p)
      rw [add_mul, one_mul]
      refine add_le_add le_rfl (h'.trans_eq ?_)
      rw [div_eq_mul_inv, one_div, ← inv_pow]
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      change loss P + _ ≤ _
      dsimp only [squareSum]
      linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (t : ℝ) * 2)]

private lemma product_loss_bound : ∃ C : ℝ, ∀ n P t : ℕ, 3 ≤ n →
    1 ≤ log (log n) → n ≤ P → P ≤ n ^ (t + 1) →
    loss P ≤ log (log (log n)) + t + C := by
  obtain ⟨D, hD, hφ⟩ := MetaMathlibExt.totient_div_gg_and_sigma_div_ll_log_log.1
  refine ⟨-log D, fun n P t hn hL hnP hpow ↦ ?_⟩
  have hn' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hP' : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hl := log_pos hn'
  have hLP : 1 ≤ log (log P) :=
    hL.trans (log_le_log hl (log_le_log (by linarith) (by exact_mod_cast hnP)))
  have hφP := (div_le_div_iff₀ (by linarith : 0 < log (log P)) hP').mp (hφ P (by omega))
  have hφpos : (0 : ℝ) < P.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < P)
  have hlog := log_le_log (mul_pos hD hP') hφP
  rw [log_mul hD.ne' hP'.ne', log_mul hφpos.ne' (by linarith)] at hlog
  have hp₁ : log P ≤ (t + 1 : ℝ) * log n := by
    have h := log_le_log hP' (show (P : ℝ) ≤ (n : ℝ) ^ (t + 1) by exact_mod_cast hpow)
    simpa only [log_pow, Nat.cast_add, Nat.cast_one] using h
  have hp₂ := log_le_log (log_pos (hn'.trans_le (by exact_mod_cast hnP))) hp₁
  rw [log_mul (by positivity) hl.ne'] at hp₂
  have ht := log_le_sub_one_of_pos (by positivity : 0 < (t : ℝ) + 1)
  have hp₃ : log (log P) ≤ ((t : ℝ) + 1) * log (log n) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (sub_nonneg.mpr hL)]
  have hp₄ := log_le_log (by linarith : 0 < log (log P)) hp₃
  rw [log_mul (by positivity) (by linarith)] at hp₄
  rw [loss_eq (by omega)]
  linarith

private lemma increasing_window {k n : ℕ} (h : allPatternsBelow k n) :
    ∃ m : ℕ, m + k ≤ n ∧ ∀ x r : ℕ, m < x → x < r → r ≤ m + k → x.totient ≤ r.totient := by
  obtain ⟨m, hm, hσ⟩ := h (Equiv.refl _)
  refine ⟨m, hm, fun x r hmx hxr hr ↦ ?_⟩
  let i : Fin k := ⟨x - (m + 1), by omega⟩
  let j : Fin k := ⟨r - (m + 1), by omega⟩
  have hij : i.val < j.val := by dsimp [i, j]; omega
  have hi := (hσ i j hij).le
  simpa only [show m + 1 + i.val = x by dsimp [i]; omega,
    show m + 1 + j.val = r by dsimp [j]; omega] using hi

private lemma window_loss {k n : ℕ} (h : allPatternsBelow k n) (d : ℕ) (hd : 0 < d)
    (B : ℝ) (hdB : ∀ r : ℕ, 0 < r → d ∣ r → B + log 3 ≤ loss r)
    (ht : d ≤ k / 4) :
    ∃ a : ℕ, a + k / 4 ≤ n ∧ ∀ x ∈ Ioc a (a + k / 4), B ≤ loss x := by
  obtain ⟨m, hm, hmono⟩ := increasing_window h
  let t := k / 4
  let a := m + t
  let b := a + t
  let r := d * (b / d + 1)
  have hr : b < r ∧ r ≤ b + d := by
    have h₁ := Nat.div_add_mod b d
    have h₂ := Nat.mod_lt b hd
    dsimp only [r]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have htk : 3 * t ≤ k := by dsimp [t]; omega
  have hrk : r ≤ m + k := by dsimp [a, b] at hr; change d ≤ t at ht; omega
  refine ⟨a, by dsimp [a, t]; omega, fun x hx ↦ ?_⟩
  obtain ⟨hx₁, hx₂⟩ := mem_Ioc.mp hx
  change x ≤ b at hx₂
  have hmx : m < x := by dsimp [a] at hx₁; omega
  have hx₀ : 0 < x := by omega
  have hr₀ : 0 < r := by omega
  have hxr := hmono _ _ hmx (by omega) hrk
  have hr₃ : r ≤ 3 * x := by dsimp [a, b] at hr hx₁; change d ≤ t at ht; omega
  have hlog := log_le_log (show (0 : ℝ) < r by exact_mod_cast hr₀)
    (show (r : ℝ) ≤ 3 * x by exact_mod_cast hr₃)
  rw [log_mul (by norm_num) (by exact_mod_cast hx₀.ne')] at hlog
  have h := hdB r hr₀ (dvd_mul_right ..)
  rw [loss_eq hr₀] at h
  rw [loss_eq hx₀]
  have hφ := log_le_log (show (0 : ℝ) < x.totient by exact_mod_cast Nat.totient_pos.mpr hx₀)
    (show (x.totient : ℝ) ≤ r.totient by exact_mod_cast hxr)
  linarith

private lemma patNum_attained (n : ℕ) : allPatternsBelow (patNum n) n := by
  have hz : allPatternsBelow 0 n := fun σ ↦ ⟨0, by omega, fun i ↦ Fin.elim0 i⟩
  have h := Nat.sSup_mem (s := {k : ℕ | k ≤ n ∧ allPatternsBelow k n})
    ⟨0, Nat.zero_le _, hz⟩ ⟨n, fun _ hk ↦ hk.1⟩
  exact h.2

private lemma twoLogs_atTop : Tendsto (fun n : ℕ ↦ log (log n)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

-- For a fixed c, take a fixed primorial and consider windows long enough that its multiple
-- lies beyond the interval being counted. No quantitative bound on the primorial is needed.
private lemma eventually_patNum_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (patNum n : ℝ) ≤ c * log (log (log n)) := by
  obtain ⟨C, hC⟩ := product_loss_bound
  let B := 2 * squareSum + 1 + 16 / c
  obtain ⟨d, hd, hdB⟩ := exists_large_loss (B + log 3)
  have hlarge := tendsto_log_atTop.comp twoLogs_atTop
  filter_upwards [eventually_ge_atTop (3 : ℕ), hlarge.eventually_gt_atTop (max C 1),
    hlarge.eventually_gt_atTop ((8 * d + 8) / c), twoLogs_atTop.eventually_ge_atTop 1]
    with n hn h₀ h₁ h₂
  let L := log (log (log (n : ℝ)))
  let k := patNum n
  let t := k / 4
  change max C 1 < L at h₀
  change (8 * (d : ℝ) + 8) / c < L at h₁
  change (k : ℝ) ≤ c * L
  by_contra! hlower
  have hcut := (div_lt_iff₀ hc).mp h₁
  have hk : 4 * d + 4 ≤ k := by exact_mod_cast (by linarith : 4 * (d : ℝ) + 4 ≤ k)
  have hdt : d ≤ t := by dsimp [t]; omega
  have hkt : k ≤ 8 * t := by dsimp [t]; omega
  obtain ⟨a, ha, hwindow⟩ := window_loss (patNum_attained n) d hd B hdB hdt
  let J := Ioc a (a + t)
  have hcard : J.card = t := by simp [J]
  have hsum : (t : ℝ) * B ≤ ∑ x ∈ J, loss x := by
    change ∀ x ∈ J, B ≤ loss x at hwindow
    simpa only [sum_const, hcard, nsmul_eq_mul] using (sum_le_sum hwindow)
  let P := n * ∏ x ∈ J, x
  have hp : 0 < ∏ x ∈ J, x := prod_pos fun x hx ↦ (Nat.zero_le a).trans_lt (mem_Ioc.mp hx).1
  have hPn : n ≤ P := Nat.le_mul_of_pos_right _ hp
  have hPpow : P ≤ n ^ (t + 1) := by
    have hp' : (∏ x ∈ J, x) ≤ ∏ _x ∈ J, n := by
      exact prod_le_prod fun x hx ↦ (mem_Ioc.mp hx).2.trans ha
    simpa only [P, prod_const, hcard, pow_succ, mul_comm n] using Nat.mul_le_mul_left n hp'
  have hcharge := interval_loss a t P (by omega) fun x hx ↦
    (dvd_prod_of_mem (fun x : ℕ ↦ x) hx).trans (dvd_mul_left ..)
  have htotal := hC n P t hn h₂ hPn hPpow
  change loss P ≤ L + t + C at htotal
  change ∑ x ∈ J, loss x ≤ _ at hcharge
  have h : (t : ℝ) * 16 / c ≤ L + C := by
    rw [mul_div_assoc]
    dsimp only [B] at hsum
    linarith only [hsum, hcharge, htotal]
  have hcast : (k : ℝ) ≤ 8 * t := by exact_mod_cast hkt
  linarith only [hlower, hcast, (div_le_iff₀ hc).mp h,
    mul_lt_mul_of_pos_right ((le_max_left C 1).trans_lt h₀) hc]

private lemma ratio_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (patNum n : ℝ) / log (log (log n))) atTop (𝓝 0) := by
  have hpos := (tendsto_log_atTop.comp twoLogs_atTop).eventually_gt_atTop 0
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hpos] with n hn
    exact ha.trans_le (div_nonneg (Nat.cast_nonneg _) hn.le)
  · intro b hb
    filter_upwards [hpos, eventually_patNum_le (b / 2) (half_pos hb)] with n hn hle
    exact ((div_le_iff₀ hn).2 hle).trans_lt (half_lt_self hb)

/--
Resolved false: The formalized first question (F(n) = (c + o(1)) log log log n with c > 0) has a
negative answer: Pollack, Pomerance, and Treviño (Ramanujan J. 2013, Theorem 1.5) proved that the
longest nonincreasing run G(n) of φ(m+1), …, φ(m+k) with m + k ≤ n satisfies G(n) ~ log log log n /
log log log log log log n (not proved here), and F(n) ≤ G(n), since the strictly decreasing pattern
must appear (erdosproblems.com/415, checked 2026-10-22). The questions about the first failing and
the most likely patterns are not formalized. Source: Erdős Problems, Problem 415 (records the
Pollack–Pomerance–Treviño [PPT13] negative answer), https://www.erdosproblems.com/415; Paul Pollack,
Carl Pomerance, and Enrique Treviño, Sets of monotonicity for Euler's totient function, The
Ramanujan Journal 30 (2013), 379-398, https://doi.org/10.1007/s11139-012-9386-6. Moved from
`OpenConjectures/NumberTheory/ErdosProblem415`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  rintro ⟨c, hc, hlim⟩
  exact hc.ne' (tendsto_nhds_unique hlim ratio_tendsto_zero)

end MathlibExt.NumberTheory.ErdosProblem415Wanted
