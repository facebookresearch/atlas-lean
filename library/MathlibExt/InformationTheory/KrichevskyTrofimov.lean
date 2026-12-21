/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.DirichletMultinomialMarginal
public import MathlibExt.Probability.IIDRepeatProbability
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.Probability.Statistics.Sequential.KrichevskyTrofimov
import MathlibExt.InformationTheory.InformationMeasures
import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Uniform countwise regret of the binary Krichevsky–Trofimov law

Throughout, `log` is natural. The two half-parameter rising factorials contribute
only bounded errors; the `log n / 2` term comes from the normalizing factorial.

Reference: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of 16 August 2024, §13.5, pp. 253–254 (not read; unverified): the KT assignment,
add-half rule and worst expected rounded redundancy. The uniform one-nat countwise estimate is
proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
-/

@[expose] public section

namespace ProbabilityTheory

open Real
open scoped Nat

/-- The log-factorial remainder after retaining the half-log term. -/
private noncomputable def facRemainder (m : ℕ) : ℝ :=
  log (m ! : ℝ) - (m * log m - m + log m / 2)

private lemma facRemainder_mem {m : ℕ} (hm : 0 < m) :
    11 / 12 ≤ facRemainder m ∧ facRemainder m ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  change log (Stirling.stirlingSeq (k + 1)) ≤ log (Stirling.stirlingSeq 1) at h
  have hlo := Stirling.log_stirlingSeq_bounded_by_constant k
  have heq : log (Stirling.stirlingSeq (k + 1)) = facRemainder (k + 1) - log 2 / 2 := by
    rw [Stirling.log_stirlingSeq_formula, facRemainder,
      log_mul (by norm_num) (by positivity), log_div (by positivity) (by positivity), log_exp]
    ring
  rw [heq, Stirling.stirlingSeq_one, log_div (by positivity) (by positivity), log_exp,
    log_sqrt (by norm_num)] at h
  rw [heq] at hlo
  constructor <;> linarith

/-- Pair the odd and even factors of `(2m)!`. -/
private lemma factorial_two_mul_eq_half_pochhammer (m : ℕ) :
    ((2 * m)! : ℝ) = (ascPochhammer ℝ m).eval (1 / 2) * 4 ^ m * (m ! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
      Nat.factorial_succ (2 * m), Nat.factorial_succ m, ascPochhammer_succ_eval, pow_succ]
    push_cast
    rw [ih]
    ring

private noncomputable def halfRemainder (m : ℕ) : ℝ :=
  log ((ascPochhammer ℝ m).eval (1 / 2)) - (m * log m - m)

private lemma halfRemainder_mem (m : ℕ) :
    0 ≤ halfRemainder m ∧ halfRemainder m ≤ 7 / 12 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num [halfRemainder]
  have h₁ := facRemainder_mem hm
  have h₂ := facRemainder_mem (mul_pos (by decide : 0 < 2) hm)
  have hfac := congrArg log (factorial_two_mul_eq_half_pochhammer m)
  have hhalf : 0 < (ascPochhammer ℝ m).eval (1 / 2) := ascPochhammer_pos _ _ (by norm_num)
  have hfour : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
  rw [log_mul (mul_pos hhalf (by positivity)).ne' (by positivity),
    log_mul hhalf.ne' (by positivity), log_pow, hfour] at hfac
  have heq : halfRemainder m = facRemainder (2 * m) - facRemainder m + log 2 / 2 := by
    unfold halfRemainder facRemainder
    rw [hfac]
    push_cast
    rw [log_mul (by norm_num) (by exact_mod_cast hm.ne')]
    ring
  rw [heq]
  have hlo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hhi := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **Pointwise KT regret in nats.** Uniformly in the counts (including zero counts), the
negative log likelihood minus the fitted Bernoulli negative log likelihood differs from
`log n / 2` by at most one nat.
The uniform one-nat estimate is proved here; Polyanskiy–Wu, §13.7, p. 260
(not read; unverified), gives the asymptotic maximum regret. -/
private theorem abs_kt_countwise_regret_sub_half_log_le_one (a b : ℕ) (hn : 0 < a + b) :
    let n : ℝ := (a + b : ℕ)
    |-log (dirichletMarginal (fun _ : Bool ↦ 1 / 2) (fun x ↦ if x then a else b)) -
      (n * log n - a * log a - b * log b) - (1 / 2) * log n| ≤ 1 := by
  dsimp only
  have hlog : log (dirichletMarginal (fun _ : Bool ↦ 1 / 2) (fun x ↦ if x then a else b)) =
      log ((ascPochhammer ℝ a).eval (1 / 2)) + log ((ascPochhammer ℝ b).eval (1 / 2)) -
      log ((a + b)! : ℝ) := by
    rw [dirichletMarginal_eq_prod_ascPochhammer (fun _ ↦ by norm_num)]
    norm_num [Fintype.sum_bool, Fintype.prod_bool, ascPochhammer_eval_one]
    have hpos (m : ℕ) : 0 < (ascPochhammer ℝ m).eval (1 / 2) := ascPochhammer_pos _ _ (by norm_num)
    rw [log_div (mul_pos (hpos a) (hpos b)).ne' (by positivity), log_mul (hpos a).ne' (hpos b).ne']
  rw [hlog]
  have hF := facRemainder_mem hn
  have ha := halfRemainder_mem a
  have hb := halfRemainder_mem b
  unfold facRemainder at hF
  unfold halfRemainder at ha hb
  push_cast at hF ⊢
  rw [abs_le]
  constructor <;> linarith [hF.1, hF.2, ha.1, ha.2, hb.1, hb.2]

end ProbabilityTheory
namespace InformationTheory

open Finset Real

/-- The empirical frequency of `true` in a binary word. -/
private noncomputable def trueFrequency {n : ℕ} (x : Fin n → Bool) : ℝ :=
  (#{i | x i = true} : ℝ) / n

private lemma expect_iidTuple_prod (q : PMF Bool) {n : ℕ} (f : Fin n → Bool → ℝ) :
    (q.iidTuple n).expect (fun x ↦ ∏ i, f i (x i)) = ∏ i, q.expect (f i) := by
  simp only [PMF.expect_eq_sum, PMF.iidTuple_apply, ENNReal.toReal_prod,
    ← Finset.prod_mul_distrib, Fintype.prod_sum]

private lemma expect_iidTuple_indicator (q : PMF Bool) {n : ℕ} (i : Fin n) :
    (q.iidTuple n).expect (fun x ↦ if x i = true then 1 else 0) = (q true).toReal := by
  let f (j : Fin n) (b : Bool) : ℝ := if j = i then (if b = true then 1 else 0) else 1
  have h (x : Fin n → Bool) : (∏ j, f j (x j)) = if x i = true then 1 else 0 := by simp [f]
  have he (j : Fin n) : q.expect (f j) = if j = i then (q true).toReal else 1 := by
    by_cases hj : j = i
    · simp [f, hj, PMF.expect_eq_sum]
    · simp [f, hj, PMF.expect_const]
  simpa only [h, he, prod_ite_eq', mem_univ, ite_true] using expect_iidTuple_prod q f

private lemma expect_trueFrequency (q : PMF Bool) {n : ℕ} (hn : 0 < n) :
    (q.iidTuple n).expect trueFrequency = (q true).toReal := by
  have h (x : Fin n → Bool) : trueFrequency x = (n : ℝ)⁻¹ * ∑ i, if x i = true then 1 else 0 := by
    simp only [trueFrequency, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, div_eq_inv_mul]
  simp_rw [show (trueFrequency : (Fin n → Bool) → ℝ) = _ from funext h,
    PMF.expect_const_mul, PMF.expect_sum, expect_iidTuple_indicator]
  simp [nsmul_eq_mul, hn.ne']

/-- Average fitted Bernoulli loss is at most the true-source entropy of the word, in nats.
There is no full-support hypothesis; Jensen's inequality uses the closed interval `[0,1]`. -/
private theorem expect_iidTuple_empiricalEntropy_le (q : PMF Bool) (n : ℕ) :
    (q.iidTuple n).expect (fun x ↦ (n : ℝ) * binEntropy (trueFrequency x)) ≤
      n * shannonEntropy q * log 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [PMF.expect_const]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let p := q.iidTuple n
  have hw : ∑ x, (p x).toReal = 1 := by simpa [PMF.expect_eq_sum] using p.expect_const 1
  have hx (x : Fin n → Bool) : trueFrequency x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by unfold trueFrequency; positivity, (div_le_one hn').2 ?_⟩
    exact_mod_cast (card_filter_le _ _).trans_eq (by simp : (univ : Finset (Fin n)).card = n)
  have hj := strictConcave_binEntropy.concaveOn.le_map_sum
    (fun x _ ↦ ENNReal.toReal_nonneg (a := p x)) hw (fun x _ ↦ hx x)
  simp only [smul_eq_mul, ← PMF.expect_eq_sum] at hj
  rw [show p.expect trueFrequency = _ from expect_trueFrequency q hn] at hj
  rw [PMF.expect_const_mul, shannonEntropy_eq_binEntropy_div_log_two, mul_assoc,
    div_mul_cancel₀ _ (log_pos one_lt_two).ne']
  exact mul_le_mul_of_nonneg_left hj hn'.le

/-- With counts `a,b` and positive total `n`, the countwise log loss used in the KT bound
is precisely `n h(a/n)` in nats, including `a=0` and `b=0`. -/
private theorem mul_binEntropy_count_div {a b n : ℕ} (hs : a + b = n) (hn : 0 < n) :
    (n : ℝ) * binEntropy ((a : ℝ) / n) = n * log n - a * log a - b * log b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs' : (a : ℝ) + b = n := by exact_mod_cast hs
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp_all
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp_all
  have hc : 1 - (a : ℝ) / n = (b : ℝ) / n := by field_simp; linarith
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, hc, negMulLog_def]
  rw [log_div (by exact_mod_cast ha.ne') hn',
    log_div (by exact_mod_cast hb.ne') hn']
  field_simp
  linear_combination log n * hs'

/-- At either deterministic endpoint the expected loss is exactly the loss of the constant
word. Applies in particular to unrounded KT log loss. -/
private theorem expect_iidTuple_pure_bool (b : Bool) (n : ℕ) (L : (Fin n → Bool) → ℝ) :
    ((PMF.pure b).iidTuple n).expect L = L (fun _ ↦ b) := by
  let p := (PMF.pure b).iidTuple n
  let w : Fin n → Bool := fun _ ↦ b
  have h1 : p w = 1 := by simp [p, w, PMF.pure_apply]
  have hs := (p.apply_eq_one_iff w).mp h1
  change p.expect L = L w
  rw [PMF.expect_eq_sum_of_finite_support {w} _ L]
  · simp [h1]
  · intro x hx
    by_contra h
    exact hx (by simpa [hs] using (p.mem_support_iff x).mpr h)


end InformationTheory

namespace InformationTheory

open Finset Real ProbabilityTheory Filter

/-- **Krichevsky–Trofimov binary assignment.** For a binary word with symbol counts $t_0,t_1$,
its KT probability is the Bernoulli mixture with both Dirichlet parameters equal to $1/2$:
$Q(x^n)=(1/2)_{t_0}(1/2)_{t_1}/n!$, where $(a)_j$ is the rising factorial.
It equals `MathlibExt.Probability.Statistics.ktMass` at the counts of `true` and `false`
(`ktProbability_eq_ktMass`).

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §13.5, (13.26)–(13.27) (not read; unverified). -/
noncomputable def ktProbability {n : ℕ} (x : Fin n → Bool) : ℝ :=
  dirichletMarginal (fun _ : Bool ↦ 1 / 2) (fun b ↦ #{i | x i = b})

theorem ktProbability_eq_ktMass {n : ℕ} (x : Fin n → Bool) :
    ktProbability x =
      MathlibExt.Probability.Statistics.ktMass #{i | x i = true} #{i | x i = false} := by
  have hasc (m : ℕ) :
      (ascPochhammer ℝ m).eval (1 / 2 : ℝ) = ∏ i ∈ range m, ((i : ℝ) + 1 / 2) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ih, prod_range_succ]
      ring
  unfold ktProbability MathlibExt.Probability.Statistics.ktMass
  rw [dirichletMarginal_eq_prod_ascPochhammer (fun _ ↦ by norm_num)]
  simp only [Fintype.sum_bool, Fintype.prod_bool, hasc,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ascPochhammer_eval_one]

private theorem counts_add {n} (x : Fin n → Bool) :
    #{i | x i = true} + #{i | x i = false} = n := by
  simpa using univ.card_filter_add_card_filter_not (fun i ↦ x i = true)

/-- **KT add-half prediction rule.** For a binary word $x$ of length $n$, let $t_b$ count the
occurrences of the bit $b$ in $x$. Under the KT assignment, the conditional probability of $b$
after $x$ is $(t_b+1/2)/(n+1)$. The probability of the extended word $xb$ is the probability of
$x$ times this factor.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §13.5, (13.28)–(13.29) (not read; unverified). -/
theorem ktProbability_snoc {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    ktProbability (Fin.snoc x b) = ktProbability x * ((#{i | x i = b} + 1 / 2 : ℝ) / (n + 1)) := by
  have hcount (a : Bool) : #{i : Fin (n + 1) | (Fin.snoc x b : Fin (n + 1) → Bool) i = a} =
      #{i | x i = a} + if a = b then 1 else 0 := by
    rw [card_filter, card_filter, Fin.sum_univ_castSucc]
    simp [eq_comm]
  have htotal : ∑ a, (#{i | x i = a} : ℝ) = n := by
    rw [Fintype.sum_bool]; exact_mod_cast counts_add x
  unfold ktProbability
  simp_rw [hcount]
  rw [dirichletMarginal_add_indicator (fun _ ↦ by norm_num), htotal]
  norm_num [Fintype.sum_bool, add_comm]

private theorem ktProbability_le_one {n : ℕ} (x : Fin n → Bool) : ktProbability x ≤ 1 := by
  induction n with
  | zero =>
    simp only [ktProbability, Finset.univ_eq_empty, filter_empty, card_empty]
    rw [dirichletMarginal_zero (fun _ : Bool ↦ by norm_num)]
  | succ n ih =>
    rw [← Fin.snoc_init_self x, ktProbability_snoc]
    apply le_trans (mul_le_mul_of_nonneg_right (ih _) (by positivity))
    rw [one_mul]
    apply (div_le_one (by positivity)).2
    have h : #{i | Fin.init x i = x (Fin.last n)} ≤ n := (card_filter_le _ _).trans_eq (by simp)
    have h' : (#{i | Fin.init x i = x (Fin.last n)} : ℝ) ≤ n := by exact_mod_cast h
    linarith

/-- **Rounded KT code length.** The binary Shannon code length for the KT assignment $Q$ is
$\lceil-\log_2 Q(x^n)\rceil$ bits.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §13.5, following (13.29) (not read; unverified). -/
noncomputable def ktLength {n : ℕ} (x : Fin n → Bool) : ℕ := ⌈-log (ktProbability x) / log 2⌉₊

private theorem kt_length_bounds {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    let f := (n : ℝ) * binEntropy (trueFrequency x)
    let half := log n / 2
    (f + half - 1) / log 2 ≤ (ktLength x : ℝ) ∧ (ktLength x : ℝ) ≤ (f + half + 1) / log 2 + 1 := by
  dsimp only
  let a := #{i | x i = true}
  let b := #{i | x i = false}
  have hab : a + b = n := counts_add x
  have h := ProbabilityTheory.abs_kt_countwise_regret_sub_half_log_le_one a b (hab ▸ hn)
  have heq : ktProbability x = dirichletMarginal (fun _ : Bool ↦ 1 / 2)
      (fun j ↦ if j then a else b) := by
    unfold ktProbability
    congr 1
    funext j; cases j <;> rfl
  change (n * binEntropy ((a : ℝ) / n) + _ - _) / _ ≤ _ ∧
    _ ≤ (n * binEntropy ((a : ℝ) / n) + _ + _) / _ + _
  rw [mul_binEntropy_count_div hab hn]
  dsimp only at h
  rw [hab, ← heq, abs_le] at h
  have hlog := log_pos one_lt_two
  have hh : 0 ≤ -log (ktProbability x) / log 2 := by
    apply div_nonneg _ hlog.le
    exact neg_nonneg.mpr (log_nonpos (dirichletMarginal_pos (fun _ ↦ by norm_num) _).le
      (ktProbability_le_one x))
  refine ⟨le_trans ?_ (Nat.le_ceil _), (Nat.ceil_lt_add_one hh).le.trans ?_⟩
  · apply div_le_div_of_nonneg_right _ hlog.le; linarith [h.1]
  · apply add_le_add _ le_rfl; apply div_le_div_of_nonneg_right _ hlog.le; linarith [h.2]

/-- **Worst expected redundancy of binary KT coding.** For each Bernoulli law $p$, take the
expected rounded KT code length for $n$ independent samples and subtract $nH(p)$ bits. The
supremum of this excess over all Bernoulli laws, including deterministic laws, is
$\tfrac12\log_2 n+O(1)$ as $n\to\infty$.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §13.5, p. 254 following (13.29) (not read; unverified). -/
theorem kt_redundancy_sub_half_log_isBigO :
    (fun n : ℕ ↦ (⨆ p : PMF Bool, (p.iidTuple n).expect (fun x ↦ (ktLength x : ℝ)) -
      n * shannonEntropy p) - logb 2 n / 2) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (1 / log 2 + 1)
  filter_upwards [eventually_gt_atTop 0] with n hn
  let red (p : PMF Bool) := (p.iidTuple n).expect (fun x ↦ (ktLength x : ℝ)) - n * shannonEntropy p
  have hlog := log_pos one_lt_two
  have hupper (p : PMF Bool) : red p ≤ logb 2 n / 2 + 1 / log 2 + 1 := by
    let E := (p.iidTuple n).expect
    let f (x : Fin n → Bool) := (n : ℝ) * binEntropy (trueFrequency x)
    let B := (log n / 2 + 1) / log 2 + 1
    have he : E (fun x ↦ (ktLength x : ℝ)) ≤ E ((fun x ↦ (1 / log 2) * f x) + (fun _ ↦ B)) := by
      apply PMF.expect_le_expect
      intro x
      exact (kt_length_bounds hn x).2.trans_eq (by dsimp [f, B]; ring)
    change _ ≤ (p.iidTuple n).expect _ at he
    rw [PMF.expect_add, PMF.expect_const_mul, PMF.expect_const] at he
    have hh := mul_le_mul_of_nonneg_left (expect_iidTuple_empiricalEntropy_le p n)
      (by positivity : 0 ≤ 1 / log 2)
    have hr : 1 / log 2 * ((n : ℝ) * shannonEntropy p * log 2) = n * shannonEntropy p := by
      field_simp
    rw [hr] at hh
    dsimp only [red, B, E, f, logb] at *
    have hc : log n / 2 / log 2 = log n / log 2 / 2 := by ring
    rw [add_div, hc] at he
    linarith
  have hb : BddAbove (Set.range red) := ⟨_, by rintro _ ⟨p, rfl⟩; exact hupper p⟩
  have hlower : logb 2 n / 2 - 1 / log 2 ≤ red (PMF.pure false) := by
    rw [show red (PMF.pure false) = (ktLength (fun _ : Fin n ↦ false) : ℝ) by
      simp [red, expect_iidTuple_pure_bool]]
    have h := (kt_length_bounds hn (fun _ : Fin n ↦ false)).1
    simp only [trueFrequency, Bool.false_eq_true, filter_false, card_empty, Nat.cast_zero, zero_div,
      binEntropy_zero, mul_zero, zero_add, logb] at h ⊢
    convert h using 1; ring
  change ‖(⨆ p, red p) - logb 2 n / 2‖ ≤ _
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
  have hge := hlower.trans (le_ciSup hb (PMF.pure false))
  constructor
  · linarith
  · linarith [ciSup_le hupper]

end InformationTheory
