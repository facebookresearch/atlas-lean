/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Elliott's conjecture along a subsequence, two-point case (AimPL Sarnak's conjecture, Problem 7.4)

AimPL: Sarnak's conjecture, Section 7 "Generalizations", Problem 7.4, first question,
<https://aimpl.org/sarnakconjecture/7/> (UnsolvedMath record `AIM-ANALYTIC_NUMBER_THEORY-0041`,
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0; its second question is the entry
`AIMAnalyticNumberTheoryProblem41`): suppose that `f : ℕ → ℂ` is
multiplicative and, for all fixed Dirichlet characters `χ mod q` and `t ∈ ℝ`,
`∑_p (1 - Re f(p) χ̄(p) p^{it}) / p = ∞`. Does there exist a sequence `X_j → ∞` with
`∑_{n ≤ X_j} f(n) \overline{f(n+1)} = o(X_j)`?

Conventions. The problem is about Elliott's conjecture, whose functions are `1`-bounded, so `f`
is taken with `|f(n)| ≤ 1` (without a bound the hypothesis is far too weak: it does not even force
`f(n) = O(1)`).
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.NumberTheory.KusminLandau
import MathlibExt.NumberTheory.PrimeCounting.WeightedLargeSieve
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import MathlibExt.NumberTheory.SelbergSieve
import MathlibExt.NumberTheory.PrimeCounting.ChebyshevThetaLowerBound
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import MathlibExt.NumberTheory.PrimeCounting.PrimeZetaTailBound
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1Wanted

open Filter Topology

/-- The non-pretentiousness hypothesis of Problem 7.4: for every Dirichlet character `χ` of every
modulus `q ≥ 1` and every `t ∈ ℝ`, the series `∑_p (1 - Re f(p) χ̄(p) p^{it}) / p` over the
primes is not summable (when `|f| ≤ 1` its terms are nonnegative, so this means it diverges). -/
def IsNonPretentious (f : ArithmeticFunction ℂ) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
    ¬ Summable (fun p : Nat.Primes =>
      (1 - (f p * starRingEnd ℂ (χ (p : ZMod q)) * ((p : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)).re) /
        (p : ℝ))

/-- The class of functions in Problem 7.4: `1`-bounded multiplicative non-pretentious functions. -/
def IsAdmissible (f : ArithmeticFunction ℂ) : Prop :=
  f.IsMultiplicative ∧ (∀ n, ‖f n‖ ≤ 1) ∧ IsNonPretentious f

/-- Problem 7.4, first question: every admissible `f` has a sequence of scales `X_j → ∞` along
which `(1 / X_j) ∑_{1 ≤ n ≤ X_j} f(n) \overline{f(n+1)} → 0`. -/
def subsequenceTwoPoint : Prop :=
  ∀ f : ArithmeticFunction ℂ, IsAdmissible f →
    ∃ X : ℕ → ℕ, Tendsto X atTop atTop ∧
      Tendsto (fun j => (∑ n ∈ Finset.Icc 1 (X j), f n * starRingEnd ℂ (f (n + 1))) / (X j : ℂ))
        atTop (𝓝 0)

section Helpers

-- The two branches of the proof meet at `exists_tendsto_zero_of_frequently`.
-- For divergent loss of modulus see `small_of_divergent_loss`. The other branch,
-- `small_of_summable_loss`, combines `fluctuation_bound` and `prime_shift_cancellation`.
-- The latter uses `frequent_uniform_distance` and `short_interval_phases`. Its short-mean
-- input is assembled in `low_band` from `spectral_concentration` and `inverse_mean`.

open Finset

private noncomputable def loss (f : ArithmeticFunction ℂ) (p : Nat.Primes) : ℝ :=
  (1 - ‖f p‖) / (p : ℝ)

private noncomputable def weight (f : ArithmeticFunction ℂ) (p : Nat.Primes) (n : ℕ) : ℝ :=
  if (p : ℕ) ∣ n ∧ ¬ (p : ℕ) ^ 2 ∣ n then ‖f p‖ else 1

private noncomputable def localMean (f : ArithmeticFunction ℂ) (p : Nat.Primes) : ℝ :=
  1 - loss f p * (1 - 1 / (p : ℝ))

private lemma weights_mul (f : ArithmeticFunction ℂ) (s : Finset Nat.Primes)
    {p : Nat.Primes} (hp : p ∉ s) (n : ℕ) :
    (∏ q ∈ s, weight f q (p * n)) = ∏ q ∈ s, weight f q n := by
  refine prod_congr rfl fun q hq => ?_
  have hc := (Nat.coprime_primes q.property p.property).mpr
    (fun h => hp (Subtype.ext h ▸ hq))
  simp only [weight, hc.dvd_mul_left, (hc.pow_left 2).dvd_mul_left]

private lemma norm_le_weights (f : ArithmeticFunction ℂ) (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) (s : Finset Nat.Primes) (n : ℕ) :
    ‖f n‖ ≤ ∏ p ∈ s, weight f p n := by
  induction s using Finset.induction_on generalizing n with
  | empty => simpa using hb n
  | @insert p s hp ih =>
    rw [prod_insert hp, weight]
    split
    · rename_i h
      obtain ⟨⟨m, rfl⟩, hsq⟩ := h
      have hc : Nat.Coprime p m := p.property.coprime_iff_not_dvd.mpr (fun h =>
        hsq (by rw [sq]; exact mul_dvd_mul_left _ h))
      rw [hm.map_mul_of_coprime hc, norm_mul, weights_mul f s hp]
      exact mul_le_mul_of_nonneg_left (ih m) (norm_nonneg _)
    · simpa only [one_mul] using ih n

private lemma sum_over_dvd {A : Type} [AddCommMonoid A] (g : ℕ → A) {d : ℕ}
    (hd : 0 < d) (x : ℕ) :
    (∑ n ∈ Icc 1 x, if d ∣ n then g n else 0) = ∑ m ∈ Icc 1 (x / d), g (d * m) := by
  rw [← sum_filter, eq_comm]
  refine sum_bij (fun m _ => d * m) ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h)
    ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hm
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd h₁, ?_⟩, dvd_mul_right _ _⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp h₂
  · intro n hn
    obtain ⟨h, ⟨m, rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp h
    exact ⟨m, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h₁,
      (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩, rfl⟩

private lemma weight_expand (f : ArithmeticFunction ℂ) (p : Nat.Primes) (n : ℕ) (a : ℝ) :
    weight f p n * a = a - (1 - ‖f p‖) *
      ((if (p : ℕ) ∣ n then a else 0) - (if (p : ℕ) ^ 2 ∣ n then a else 0)) := by
  by_cases h : (p : ℕ) ^ 2 ∣ n
  · have hd : (p : ℕ) ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h
    simp [weight, hd, h]
  · by_cases hd : (p : ℕ) ∣ n <;> simp [weight, hd, h]
    ring

private lemma sum_weights (f : ArithmeticFunction ℂ) (s : Finset Nat.Primes) (x : ℕ)
    (hx : (∏ p ∈ s, (p : ℕ) ^ 2) ∣ x) :
    (∑ n ∈ Icc 1 x, ∏ p ∈ s, weight f p n) = x * ∏ p ∈ s, localMean f p := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [Nat.card_Icc]
  | @insert p s hp ih =>
    rw [prod_insert hp] at hx
    obtain ⟨k, rfl⟩ := hx
    let y := (∏ q ∈ s, (q : ℕ) ^ 2) * k
    rw [mul_assoc]
    change (∑ n ∈ Icc 1 ((p : ℕ) ^ 2 * y), ∏ q ∈ insert p s, weight f q n) = _
    have hy : (∏ q ∈ s, (q : ℕ) ^ 2) ∣ y := dvd_mul_right _ _
    have hp₀ := p.property.pos
    have he : ((p : ℕ) ^ 2 * y) / p = p * y := by
      rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hp₀]
    simp only [prod_insert hp, weight_expand, sum_sub_distrib, ← mul_sum,
      sum_over_dvd _ hp₀, sum_over_dvd _ (pow_pos hp₀ 2), Nat.mul_div_cancel_left _ (pow_pos hp₀ 2),
      he]
    simp only [weights_mul f s hp, show ∀ m, (p : ℕ) ^ 2 * m = p * (p * m) from
        fun _ => by rw [sq, mul_assoc]]
    rw [ih _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hy _) _),
      ih _ (dvd_mul_of_dvd_right hy _), ih _ hy]
    have h : (p : ℝ) ≠ 0 := by exact_mod_cast hp₀.ne'
    simp only [Nat.cast_mul, localMean, loss, y]
    field_simp

private lemma loss_nonneg (f : ArithmeticFunction ℂ) (hb : ∀ n, ‖f n‖ ≤ 1) (p : Nat.Primes) :
    0 ≤ loss f p :=
  div_nonneg (sub_nonneg.mpr (hb _)) (Nat.cast_nonneg _)

private lemma localMean_bounds (f : ArithmeticFunction ℂ) (hb : ∀ n, ‖f n‖ ≤ 1)
    (p : Nat.Primes) : 0 ≤ localMean f p ∧ localMean f p ≤ Real.exp (-(loss f p / 2)) := by
  have hp : 2 ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
  have hp₀ : 0 < (p : ℝ) := by linarith
  have h₁ : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
  have h₂ : 0 ≤ 1 / (p : ℝ) := by positivity
  have h₃ : loss f p ≤ 1 := (div_le_iff₀ hp₀).mpr (by linarith [norm_nonneg (f p)])
  have h₄ := loss_nonneg f hb p
  unfold localMean
  constructor
  · exact sub_nonneg.mpr ((mul_le_of_le_one_right h₄ (by linarith)).trans h₃)
  · refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith

private lemma small_product (f : ArithmeticFunction ℂ) (hb : ∀ n, ‖f n‖ ≤ 1)
    (hd : ¬ Summable (loss f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset Nat.Primes, (∏ p ∈ s, localMean f p) < ε := by
  obtain ⟨s, hs⟩ : ∃ s : Finset Nat.Primes, -2 * Real.log ε < ∑ p ∈ s, loss f p := by
    by_contra! h
    exact hd (summable_of_sum_le (loss_nonneg f hb) h)
  refine ⟨s, lt_of_le_of_lt (prod_le_prod₀ (fun p _ => (localMean_bounds f hb p).1)
    (fun p _ => (localMean_bounds f hb p).2)) ?_⟩
  rw [← Real.exp_sum, ← Real.lt_log_iff_exp_lt hε, sum_neg_distrib]
  simp only [div_eq_mul_inv, ← sum_mul]
  linarith

private noncomputable def corr (f : ArithmeticFunction ℂ) (x : ℕ) : ℂ :=
  (∑ n ∈ Icc 1 x, f n * starRingEnd ℂ (f (n + 1))) / (x : ℂ)

private lemma small_of_divergent_loss (f : ArithmeticFunction ℂ) (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) (hd : ¬ Summable (loss f)) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ x, N ≤ x ∧ ‖corr f x‖ < ε := by
  obtain ⟨s, hs⟩ := small_product f hb hd hε
  let d := ∏ p ∈ s, (p : ℕ) ^ 2
  have hd₀ : 0 < d := prod_pos fun p _ => pow_pos p.property.pos _
  let x := d * (N + 1)
  have hx : N + 1 ≤ x := Nat.le_mul_of_pos_left _ hd₀
  have hx₀ : 0 < (x : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hx
  refine ⟨x, Nat.le_of_lt hx, lt_of_le_of_lt ?_ hs⟩
  rw [corr, norm_div, Complex.norm_natCast, div_le_iff₀ hx₀, mul_comm,
    ← sum_weights f s x (dvd_mul_right d _)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans (norm_le_weights f hm hb s n)

private noncomputable def pair (a : ℕ → ℂ) (p n : ℕ) : ℂ :=
  a n * starRingEnd ℂ (a (n + p))

private noncomputable def cycle (f : ArithmeticFunction ℂ) (x n : ℕ) : ℂ :=
  f (n % x)

private noncomputable def drift (x p : ℕ) (g : ℕ → ℂ) : ℂ :=
  (∑ n ∈ range x, if p ∣ n then (p : ℂ) * g n else 0) - ∑ n ∈ range x, g n

private lemma cyclic_sum {A : Type} [AddCommGroup A] {x : ℕ} (g : ℕ → A)
    (hg : ∀ n, g (n + x) = g n) (j : ℕ) :
    (∑ n ∈ range x, g (n + j)) = ∑ n ∈ range x, g n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := sum_range_succ' (fun n => g (n + j)) x
    rw [sum_range_succ, add_comm x j, hg, zero_add] at h
    simpa only [add_assoc, add_comm 1 j] using (add_right_cancel h.symm).trans ih

private lemma range_eq_Icc {A : Type} [AddCommGroup A] (g : ℕ → A) {x : ℕ}
    (h : g x = g 0) : (∑ n ∈ range x, g n) = ∑ n ∈ Icc 1 x, g n := by
  rw [show Icc 1 x = Ico 1 (x + 1) by ext; simp, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  have he := sum_range_succ' g x
  rw [sum_range_succ, h] at he
  simpa only [add_comm 1] using add_right_cancel he

private lemma count_dvd (p y : ℕ) (hp : 0 < p) :
    (∑ n ∈ Icc 1 y, if p ∣ n then (2 : ℝ) else 0) ≤ 2 * y / p := by
  rw [sum_over_dvd (fun _ => (2 : ℝ)) hp]
  simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  rw [le_div_iff₀ (by exact_mod_cast hp : 0 < (p : ℝ)), mul_comm _ (2 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self y p) (by norm_num)

private lemma pair_bound {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (p n : ℕ) :
    ‖pair a p n‖ ≤ 1 := by
  rw [pair, norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ha _)).trans (ha _)

private lemma dilation_error (f : ArithmeticFunction ℂ) (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) (p : Nat.Primes) {y : ℕ} (hy : (p : ℕ) ∣ y) {m : ℕ}
    (h : m ∈ Icc 1 y) :
    ‖pair (cycle f (p * y)) p (p * m) - (‖f p‖ : ℂ) ^ 2 * pair f 1 m‖ ≤
      (if (p : ℕ) ∣ m then (2 : ℝ) else 0) + (if (p : ℕ) ∣ m + 1 then (2 : ℝ) else 0) := by
  have htwo : ‖pair (cycle f (p * y)) p (p * m) - (‖f p‖ : ℂ) ^ 2 * pair f 1 m‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have h₁ := pair_bound (a := cycle f (p * y)) (fun _ => hb _) p (p * m)
    have h₂ := (mul_le_of_le_one_left (norm_nonneg (pair f 1 m))
      (pow_le_one₀ (norm_nonneg _) (hb p) (n := 2))).trans (pair_bound (a := f) hb 1 m)
    linarith
  by_cases h₁ : (p : ℕ) ∣ m
  · rw [ite_eq_left h₁]; split <;> linarith
  by_cases h₂ : (p : ℕ) ∣ m + 1
  · simpa [h₁, h₂] using htwo
  have hmy : m < y := lt_of_le_of_ne (mem_Icc.mp h).2 (fun e => h₁ (e ▸ hy))
  have hmy' : m + 1 < y := lt_of_le_of_ne hmy (fun e => h₂ (e ▸ hy))
  have hmul : (f p) * starRingEnd ℂ (f p) = (‖f p‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp only [pair, cycle, ← Nat.mul_succ, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hmy
    p.property.pos), Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hmy' p.property.pos),
    hm.map_mul_of_coprime (p.property.coprime_iff_not_dvd.mpr h₁),
    hm.map_mul_of_coprime (p.property.coprime_iff_not_dvd.mpr h₂), map_mul,
    mul_mul_mul_comm (f p) (f m), hmul, sub_self, norm_zero, ite_eq_right h₁, ite_eq_right h₂,
    add_zero, le_refl]

private lemma dilation_sum_error (f : ArithmeticFunction ℂ) (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) (p : Nat.Primes) (y : ℕ) (hy : (p : ℕ) ∣ y) :
    ‖(∑ m ∈ Icc 1 y, pair (cycle f (p * y)) p (p * m)) -
      (‖f p‖ : ℂ) ^ 2 * ∑ m ∈ Icc 1 y, pair f 1 m‖ ≤ 4 * y / (p : ℝ) := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun m h => dilation_error f hm hb p hy h).trans ?_)
  let g (m : ℕ) : ℝ := if (p : ℕ) ∣ m then 2 else 0
  have hg (m : ℕ) : g (m + y) = g m := by simp [g, Nat.dvd_add_left hy]
  have he : (∑ m ∈ Icc 1 y, g (m + 1)) = ∑ m ∈ Icc 1 y, g m := by
    rw [← range_eq_Icc g (by simpa using hg 0),
      ← range_eq_Icc (fun m => g (m + 1)) (by simpa [add_comm] using hg 1)]
    exact cyclic_sum g hg 1
  rw [sum_add_distrib, he]
  have hc := count_dvd p y p.property.pos
  change (∑ m ∈ Icc 1 y, g m) ≤ _ at hc
  change (∑ m ∈ Icc 1 y, g m) + (∑ m ∈ Icc 1 y, g m) ≤ _
  exact (add_le_add hc hc).trans (by rw [← add_div]; exact le_of_eq (by ring))

private lemma small_from_shift (f : ArithmeticFunction ℂ) (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) (p : Nat.Primes) (hu : 1 / 2 ≤ ‖f p‖)
    {δ : ℝ} (hδ : 0 < δ) (hp : 4 ≤ δ * (p : ℝ)) (x : ℕ) (hx : 0 < x)
    (hd : (p : ℕ) ^ 2 ∣ x)
    (ha : ‖∑ n ∈ range x, pair (cycle f x) p n‖ ≤ δ * x)
    (he : ‖drift x p (pair (cycle f x) p)‖ ≤ δ * x) : ‖corr f (x / p)‖ < 16 * δ := by
  have hp₀ := p.property.pos
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp₀
  rw [sq] at hd
  obtain ⟨k, rfl⟩ := hd
  rw [mul_assoc] at hx ha he ⊢
  let y := (p : ℕ) * k
  have hy : 0 < (y : ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_left hx
  let g := pair (cycle f (p * y)) p
  have hg : ‖(∑ n ∈ range (p * y), if (p : ℕ) ∣ n then (p : ℂ) * g n else 0)‖ ≤
      δ * ↑(p * y : ℕ) + δ * ↑(p * y : ℕ) := (norm_le_norm_sub_add _ _).trans (add_le_add he ha)
  rw [range_eq_Icc _ (by simp [g, pair, cycle]), sum_over_dvd (fun n => (p : ℂ) * g n) hp₀,
    Nat.mul_div_cancel_left _ hp₀, ← mul_sum, norm_mul, Complex.norm_natCast, Nat.cast_mul] at hg
  have hsmall : ‖∑ m ∈ Icc 1 y, g (p * m)‖ ≤ 2 * δ * y := by
    apply le_of_mul_le_mul_left _ hp'
    exact hg.trans (le_of_eq (by ring))
  have herr : ‖(∑ m ∈ Icc 1 y, g (p * m)) - (‖f p‖ : ℂ) ^ 2 *
      ∑ m ∈ Icc 1 y, pair f 1 m‖ ≤ δ * y := by
    refine (dilation_sum_error f hm hb p y (dvd_mul_right _ _)).trans ?_
    rw [div_le_iff₀ hp']
    nlinarith only [mul_le_mul_of_nonneg_right hp hy.le]
  rw [norm_sub_rev] at herr
  have ht := (norm_le_norm_sub_add _ _).trans (add_le_add herr hsmall)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at ht
  have hw : 1 / 4 ≤ ‖f p‖ ^ 2 := by nlinarith only [hu]
  rw [Nat.mul_div_cancel_left _ hp₀, corr, norm_div, Complex.norm_natCast]
  change ‖∑ m ∈ Icc 1 y, pair f 1 m‖ / (y : ℝ) < 16 * δ
  rw [div_lt_iff₀ hy]
  have hw' := mul_le_mul_of_nonneg_right hw (norm_nonneg (∑ m ∈ Icc 1 y, pair f 1 m))
  linarith only [ht, hw', mul_pos hδ hy]

noncomputable section

private lemma period_mul {A : Type} {w : ℕ → A} {d : ℕ} (h : ∀ n, w (n + d) = w n)
    {k : ℕ} (hk : d ∣ k) (n : ℕ) : w (n + k) = w n := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← add_assoc, h, ih]

private lemma sum_residue {p d : ℕ} (hp : 0 < p) (hd : Nat.Coprime d p) (n : ℕ) :
    (∑ j ∈ range p, if p ∣ n + d * j then (1 : ℝ) else 0) = 1 := by
  let : NeZero p := ⟨hp.ne'⟩
  let u := ZMod.unitOfCoprime d hd
  let z := (↑u⁻¹ : ZMod p) * (-(n : ZMod p))
  have he (j : ℕ) : p ∣ n + d * j ↔ (j : ZMod p) = z := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, add_eq_zero_iff_neg_eq,
      eq_comm]
    change (u : ZMod p) * j = -n ↔ _
    constructor
    · intro he
      unfold z
      rw [← he, ← mul_assoc, Units.inv_mul, one_mul]
    · intro he
      rw [he]
      unfold z
      rw [← mul_assoc, Units.mul_inv, one_mul]
  rw [sum_eq_single_of_mem z.val (mem_range.mpr (ZMod.val_lt z)), ite_eq_left ((he _).mpr
    (ZMod.natCast_zmod_val z))]
  intro j hj hne
  refine ite_eq_right fun h => hne ?_
  rw [← (he j).mp h, ZMod.val_natCast_of_lt (mem_range.mp hj)]

private def discrepancy (p n : ℕ) : ℝ := (if p ∣ n then 1 else 0) - 1 / (p : ℝ)

private lemma discrepancy_period {p k : ℕ} (hk : p ∣ k) (n : ℕ) :
    discrepancy p (n + k) = discrepancy p n := by simp [discrepancy, Nat.dvd_add_left hk]

private lemma discrepancy_sum {p d : ℕ} (hp : 0 < p) (hd : Nat.Coprime d p) (n : ℕ) :
    (∑ j ∈ range p, discrepancy p (n + d * j)) = 0 := by
  simp only [discrepancy, sum_sub_distrib, sum_residue hp hd, sum_const, card_range, nsmul_eq_mul]
  have h : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

private lemma discrepancy_norm {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (∑ j ∈ range p, |discrepancy p (n + j)|) ≤ 2 := by
  have he := sum_residue hp (Nat.coprime_one_left p) n
  simp only [one_mul] at he
  refine le_trans (sum_le_sum fun j _ => abs_sub _ _) ?_
  have h (j : ℕ) : 0 ≤ (if p ∣ n + j then (1 : ℝ) else 0) := by split <;> simp
  simp only [sum_add_distrib, abs_of_nonneg (h _), he,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (p : ℝ)), sum_const, card_range, nsmul_eq_mul]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  norm_num

private lemma residue_orthogonal {p d x : ℕ} (hp : 0 < p) (hd : Nat.Coprime d p) (hx : p ∣ x)
    (w : ℕ → ℝ) (hw : ∀ n, w (n + d) = w n) (hw' : ∀ n, w (n + x) = w n) (j : ℕ) :
    (∑ n ∈ range x, w n * discrepancy p (n + j)) = 0 := by
  let g (n : ℕ) := w n * discrepancy p (n + j)
  have hg (n : ℕ) : g (n + x) = g n := by
    unfold g
    rw [hw', add_right_comm, discrepancy_period hx]
  apply mul_left_cancel₀ (by exact_mod_cast hp.ne' : (p : ℝ) ≠ 0)
  rw [mul_zero]
  change (p : ℝ) * (∑ n ∈ range x, g n) = 0
  calc
    _ = ∑ k ∈ range p, ∑ n ∈ range x, g (n + d * k) := by
      simp only [cyclic_sum g hg, sum_const, card_range, nsmul_eq_mul]
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun n _ => ?_
      simp only [g, period_mul hw (dvd_mul_right d _), add_right_comm n _ j, ← mul_sum,
        discrepancy_sum hp hd, mul_zero]

variable {A : Type} {H x d p : ℕ}

private def block (a : ℕ → A) (H n : ℕ) (j : Fin H) : A := a (n + j)

-- Compare a pair at the unique multiple of p in a short block with the block mean.
private def score (h : 2 * p ≤ H) (g : A → A → ℝ) (n : ℕ) (v : Fin H → A) : ℝ :=
  ∑ j ∈ range p, discrepancy p (n + j) *
    (if hj : j < p then g (v ⟨j, by omega⟩) (v ⟨j + p, by omega⟩) else 0)

private lemma score_bound {g : A → A → ℝ} (hg : ∀ a b, |g a b| ≤ 1)
    (h : 2 * p ≤ H) (hp : 0 < p) (n : ℕ) (v : Fin H → A) : |score h g n v| ≤ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => ?_).trans (discrepancy_norm hp n))
  rw [abs_mul, dite_eq_left (mem_range.mp hj)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg _ _)

private lemma score_period (h : 2 * p ≤ H) (g : A → A → ℝ) {k : ℕ} (hk : p ∣ k) (n : ℕ) :
    score h g (n + k) = score h g n := by
  funext v
  simp only [score, add_right_comm n k, discrepancy_period hk]

private lemma score_zero [Fintype A] (h : 2 * p ≤ H) (hp : 0 < p)
    (hd : Nat.Coprime d p) (hx : p ∣ x)
    (w : ℕ → (Fin H → A) → ℝ) (hw : ∀ n, w (n + d) = w n) (hw' : ∀ n, w (n + x) = w n)
    (g : A → A → ℝ) : (∑ n ∈ range x, ∑ v, w n v * score h g n v) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun v _ => ?_
  simp only [score, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [← sum_mul, residue_orthogonal hp hd hx (fun n => w n v) (fun n => by rw [hw])
    (fun n => by rw [hw']) j, zero_mul]

private lemma score_total (h : 2 * p ≤ H) (hx : p ∣ x) (a : ℕ → A) (ha : ∀ n, a (n + x) = a n)
    (g : A → A → ℝ) : (∑ n ∈ range x, score h g n (block a H n)) =
      p * ∑ n ∈ range x, discrepancy p n * g (a n) (a (n + p)) := by
  let G (n : ℕ) := discrepancy p n * g (a n) (a (n + p))
  have hG (n : ℕ) : G (n + x) = G n := by
    unfold G
    rw [ha, discrepancy_period hx, add_right_comm, ha]
  unfold score
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range p, ∑ n ∈ range x, G (n + j) := by
      refine sum_congr rfl fun j hj => sum_congr rfl fun n _ => ?_
      simp only [dite_eq_left (mem_range.mp hj), block, G, add_assoc]
    _ = _ := by simp only [cyclic_sum G hG, sum_const, card_range, nsmul_eq_mul, G]

variable [Fintype A]

-- A positive probability distribution on each block, with a lower bound on its total log score.
private def attainable (a : ℕ → A) (x H d : ℕ) (L : ℝ) : Prop :=
  ∃ w : ℕ → (Fin H → A) → ℝ, (∀ n v, 0 < w n v) ∧ (∀ n, ∑ v, w n v = 1) ∧
    (∀ n, w (n + d) = w n) ∧ (∀ n, w (n + x) = w n) ∧
    L ≤ ∑ n ∈ range x, Real.log (w n (block a H n))

variable {a : ℕ → A} {L t : ℝ}

private lemma attainable_nonpos (hw : attainable a x H d L) : L ≤ 0 := by
  obtain ⟨w, hw, hs, -, -, hL⟩ := hw
  refine hL.trans (sum_nonpos fun n _ => Real.log_nonpos (hw _ _).le ?_)
  rw [← hs n]
  exact single_le_sum (f := w n) (fun i _ => (hw n i).le) (mem_univ _)

private lemma uniform_attainable (a : ℕ → A) (x H : ℕ) :
    attainable a x H 1 (-(Real.log (Fintype.card A)) * H * x) := by
  have : Nonempty A := ⟨a 0⟩
  let c := ((Fintype.card A : ℝ) ^ H)⁻¹
  have hc : 0 < c := inv_pos.mpr (pow_pos (by exact_mod_cast (Fintype.card_pos (α := A))) _)
  refine ⟨fun _ _ => c, fun _ _ => hc, fun _ => ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · simp [c, (Fintype.card_pos (α := A)).ne']
  · simp only [sum_const, card_range, nsmul_eq_mul, c, Real.log_inv, Real.log_pow]
    exact le_of_eq (by ring)

-- Independent predictions on successive half blocks add their total log scores.
private lemma double_attainable (ha : ∀ n, a (n + x) = a n) (hw : attainable a x H d L) :
    attainable a x (H + H) d (L + L) := by
  obtain ⟨w, hw, hs, hd, hx, hL⟩ := hw
  let W (n : ℕ) (v : Fin (H + H) → A) :=
    w n (fun i => v (Fin.castAdd H i)) * w (n + H) (fun i => v (Fin.natAdd H i))
  refine ⟨W, fun _ _ => mul_pos (hw _ _) (hw _ _), ?_, ?_, ?_, ?_⟩
  · intro n
    rw [← Equiv.sum_comp (Fin.appendEquiv H H), Fintype.sum_prod_type]
    simp only [W, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, ← mul_sum, hs, mul_one]
  · intro n
    funext v
    unfold W
    rw [hd, add_right_comm, hd]
  · intro n
    funext v
    unfold W
    rw [hx, add_right_comm, hx]
  · let G n := Real.log (w n (block a H n))
    have hG (n : ℕ) : G (n + x) = G n := by
      have he : block a H (n + x) = block a H n := by
        funext j
        unfold block
        rw [add_right_comm, ha]
      unfold G
      rw [hx, he]
    have he (n : ℕ) : Real.log (W n (block a (H + H) n)) = G n + G (n + H) := by
      unfold W G
      rw [Real.log_mul (hw _ _).ne' (hw _ _).ne']
      simp only [block, Fin.val_castAdd, Fin.val_natAdd]
      simp only [← add_assoc]
      rfl
    simp only [he, sum_add_distrib, cyclic_sum G hG H]
    exact add_le_add hL hL

private lemma log_gain {u t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 8) (hu : |u| ≤ 4) :
    0 < 1 + t * u ∧ t * u - 32 * t ^ 2 ≤ Real.log (1 + t * u) := by
  have he : |t * u| ≤ 4 * t := by rw [abs_mul, abs_of_pos ht, mul_comm]; gcongr
  have hl : 1 / 2 ≤ 1 + t * u := by linarith [(abs_le.mp he).1]
  have hpos : 0 < 1 + t * u := by linarith
  refine ⟨hpos, ?_⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hsq : (t * u) ^ 2 ≤ (4 * t) ^ 2 := by
    rw [← sq_abs (t * u)]
    gcongr
  have h₁ : (t * u) ^ 2 / (1 + t * u) ≤ 32 * t ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith only [hsq, mul_le_mul_of_nonneg_right hl (sq_nonneg t)]
  have heq : (1 + t * u)⁻¹ - 1 = - (t * u) + (t * u) ^ 2 / (1 + t * u) := by field_simp; ring
  linarith only [heq, h₁, h]

-- A centred linear tilt preserves total probability at each position.
private lemma tilt_attainable (hw : attainable a x H d L) (ht : 0 < t) (ht' : t ≤ 1 / 8)
    (S : ℕ → (Fin H → A) → ℝ) (hb : ∀ n v, |S n v| ≤ 2)
    (hp : ∀ n, S (n + p) = S n) (hx : ∀ n, S (n + x) = S n)
    (hz : ∀ w : ℕ → (Fin H → A) → ℝ, (∀ n, w (n + d) = w n) → (∀ n, w (n + x) = w n) →
      (∑ n ∈ range x, ∑ v, w n v * S n v) = 0)
    (hg : 33 * t * x ≤ ∑ n ∈ range x, S n (block a H n)) :
    attainable a x H (p * d) (L + t ^ 2 * x) := by
  obtain ⟨w, hw, hs, hwd, hwx, hL⟩ := hw
  let r n := ∑ v, w n v * S n v
  have hr : (∑ n ∈ range x, r n) = 0 := hz w hwd hwx
  have hb' (n : ℕ) (v : Fin H → A) : |S n v - r n| ≤ 4 := by
    have hh : |r n| ≤ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ z, w n z * 2 := sum_le_sum fun z _ => by
          rw [abs_mul, abs_of_pos (hw n z)]
          exact mul_le_mul_of_nonneg_left (hb n z) (hw n z).le
        _ = 2 := by rw [← sum_mul, hs, one_mul]
    exact (abs_sub _ _).trans (by linarith [hb n v])
  let W (n : ℕ) (v : Fin H → A) := w n v * (1 + t * (S n v - r n))
  have hW {k : ℕ} (hwk : ∀ n, w (n + k) = w n) (hSk : ∀ n, S (n + k) = S n) (n : ℕ) :
      W (n + k) = W n := by
    funext v
    simp only [W, r, hwk, hSk]
  refine ⟨W, fun n v => mul_pos (hw _ _) (log_gain ht ht' (hb' n v)).1, ?_,
    hW (period_mul hwd (dvd_mul_left _ _)) (period_mul hp (dvd_mul_right _ _)), hW hwx hx, ?_⟩
  · intro n
    have he v : W n v = w n v + t * (w n v * S n v - w n v * r n) := by unfold W; ring
    simp only [he, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, hs, one_mul]
    change 1 + t * (r n - r n) = 1
    ring
  · have he (n : ℕ) : Real.log (w n (block a H n)) +
        (t * (S n (block a H n) - r n) - 32 * t ^ 2) ≤ Real.log (W n (block a H n)) := by
      unfold W
      rw [Real.log_mul (hw _ _).ne' (log_gain ht ht' (hb' n _)).1.ne']
      exact add_le_add_right (log_gain ht ht' (hb' n _)).2 _
    refine le_trans ?_ (sum_le_sum (s := range x) fun n _ => he n)
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_sub_distrib, hr,
      sum_const, card_range, nsmul_eq_mul]
    linarith only [hL, mul_le_mul_of_nonneg_left hg ht.le]

private lemma attainable_mono {L' : ℝ} (hw : attainable a x H d L) (h : L' ≤ L) :
    attainable a x H d L' := by
  obtain ⟨w, hw, hs, hd, hx, hL⟩ := hw
  exact ⟨w, hw, hs, hd, hx, h.trans hL⟩

private def budget (a : ℕ → A) (x H : ℕ) (t : ℝ) (s : Finset Nat.Primes) : Prop :=
  attainable a x H (∏ q ∈ s, (q : ℕ))
    ((t ^ 2 / 4 * (∑ q ∈ s, 1 / (q : ℝ)) - Real.log (Fintype.card A)) * H * x)

private def evidence (a : ℕ → A) (x : ℕ) (t : ℝ) (p : ℕ) : Prop :=
  p ∣ x ∧ ∃ g : A → A → ℝ, (∀ i j, |g i j| ≤ 1) ∧
    33 * t * x ≤ p * ∑ n ∈ range x, discrepancy p n * g (a n) (a (n + p))

private lemma budget_insert (ha : ∀ n, a (n + x) = a n) (ht : 0 < t) (ht' : t ≤ 1 / 8)
    {s : Finset Nat.Primes} (h : budget a x H t s) (q : Nat.Primes) (hq : q ∉ s)
    (hh : 2 * (q : ℕ) ≤ H) (hl : H ≤ 4 * (q : ℕ)) (he : evidence a x t q) :
    budget a x H t (insert q s) := by
  obtain ⟨hx, g, hg, he⟩ := he
  have hd : Nat.Coprime (∏ p ∈ s, (p : ℕ)) (q : ℕ) :=
    Nat.Coprime.prod_left fun p hp =>
      (Nat.coprime_primes p.property q.property).mpr (fun e => hq (Subtype.ext e ▸ hp))
  have hw := tilt_attainable h ht ht' (score hh g) (score_bound hg hh q.property.pos)
    (score_period hh g (dvd_refl _)) (score_period hh g hx)
    (fun w h₁ h₂ => score_zero hh q.property.pos hd hx w h₁ h₂ g)
    (by rw [score_total hh hx a ha]; exact he)
  unfold budget
  rw [prod_insert hq, sum_insert hq]
  refine attainable_mono hw ?_
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast q.property.pos
  have hH : (H : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast hl
  have hgain : (t ^ 2 / 4 * (1 / (q : ℝ))) * H ≤ t ^ 2 := by
    calc
      _ ≤ (t ^ 2 / 4 * (1 / (q : ℝ))) * (4 * q) := by gcongr
      _ = _ := by field_simp
  linarith only [mul_le_mul_of_nonneg_right hgain (Nat.cast_nonneg x : (0 : ℝ) ≤ x)]

-- Charge each prime at the first dyadic block size accommodating its pair test.
private lemma budget_dyadic (ha : ∀ n, a (n + x) = a n) (ht : 0 < t) (ht' : t ≤ 1 / 8)
    (k : ℕ) (s : Finset Nat.Primes) (he : ∀ q ∈ s, evidence a x t q)
    (hH : ∀ q ∈ s, 2 * (q : ℕ) ≤ 2 ^ k) : budget a x (2 ^ k) t s := by
  induction k generalizing s with
  | zero =>
    have hs : s = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => by
      have h := hH q hq
      have := q.property.pos
      simp only [pow_zero] at h
      omega
    simpa [budget, hs] using uniform_attainable a x 1
  | succ k ih =>
    induction s using Finset.strongInductionOn with
    | _ s inner =>
      by_cases h : ∀ q ∈ s, 2 * (q : ℕ) ≤ 2 ^ k
      · have hw := double_attainable ha (ih s he h)
        rw [pow_succ, mul_two]
        exact attainable_mono hw (le_of_eq (by push_cast; ring))
      push Not at h
      obtain ⟨q, hq, hsmall⟩ := h
      have hsub := erase_ssubset hq
      have hw := inner (s.erase q) hsub (fun p hp => he _ (mem_of_mem_erase hp))
        (fun p hp => hH _ (mem_of_mem_erase hp))
      have hl : 2 ^ (k + 1) ≤ 4 * (q : ℕ) := by rw [pow_succ]; omega
      simpa only [insert_erase hq] using
        budget_insert ha ht ht' hw q (notMem_erase q s) (hH q hq) hl (he q hq)

private lemma finite_entropy_bound (hx : 0 < x) (ha : ∀ n, a (n + x) = a n)
    (ht : 0 < t) (ht' : t ≤ 1 / 8) (s : Finset Nat.Primes) (he : ∀ q ∈ s, evidence a x t q) :
    (∑ q ∈ s, 1 / (q : ℝ)) ≤ Real.log (Fintype.card A) / (t ^ 2 / 4) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (s.sup (fun q => 2 * (q : ℕ))) (by decide : 1 < (2 : ℕ))
  have hw := budget_dyadic ha ht ht' k s he (fun q hq => (le_sup (f := fun q : Nat.Primes =>
    2 * (q : ℕ)) hq).trans hk.le)
  have h := attainable_nonpos hw
  rw [le_div_iff₀ (by positivity), mul_comm, ← sub_nonpos]
  exact nonpos_of_mul_nonpos_left (nonpos_of_mul_nonpos_left h (by positivity)) (by positivity)

end

private lemma discrepancy_mass {x p : ℕ} (hp : 0 < p) (hx : p ∣ x) :
    (p : ℝ) * (∑ n ∈ range x, |discrepancy p n|) ≤ x * 2 := by
  have he (j : ℕ) := cyclic_sum (x := x) (fun n => |discrepancy p n|)
    (fun n => by rw [discrepancy_period hx]) j
  have h := sum_le_sum (s := range x) (fun n _ => discrepancy_norm hp n)
  rw [sum_comm] at h
  simpa only [he, sum_const, card_range, nsmul_eq_mul] using h

private lemma drift_real {p : ℕ} (hp : 0 < p) (x : ℕ) (g : ℕ → ℂ) (u : ℂ) :
    (u * drift x p g).re = (p : ℝ) * ∑ n ∈ range x, discrepancy p n * (u * g n).re := by
  have h : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [drift, mul_sub, mul_sum, mul_sum, Complex.sub_re, Complex.re_sum, Complex.re_sum,
    ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd, mul_left_comm u, discrepancy, ite_eq_left hd,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
    field_simp
    ring
  · simp only [ite_eq_right hd, mul_zero, Complex.zero_re, discrepancy]
    field_simp
    ring

private lemma orient {z : ℂ} (hz : 0 < ‖z‖) : ∃ u : ℂ, ‖u‖ = 1 ∧ (u * z).re = ‖z‖ := by
  refine ⟨starRingEnd ℂ z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hz.le,
      div_self hz.ne']
  · rw [div_mul_eq_mul_div, mul_comm _ z, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_div, Complex.ofReal_re, sq, mul_div_cancel_right₀ _ hz.ne']

private lemma pair_close {a b c d : ℂ} {η : ℝ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hac : ‖a - c‖ ≤ η) (hbd : ‖b - d‖ ≤ η) :
    ‖a * starRingEnd ℂ b - c * starRingEnd ℂ d‖ ≤ η + η := by
  rw [show a * starRingEnd ℂ b - c * starRingEnd ℂ d =
    a * starRingEnd ℂ (b - d) + (a - c) * starRingEnd ℂ d by rw [map_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hbd)
    ((mul_le_of_le_one_right (norm_nonneg _) hd).trans hac)

private lemma project_bound {u : ℂ} (hu : ‖u‖ = 1) (v w : ℂ) :
    |(u * v).re - (u * w).re| ≤ ‖v - w‖ := by
  rw [← Complex.sub_re, ← mul_sub]
  simpa only [norm_mul, hu, one_mul] using Complex.abs_re_le_norm (u * (v - w))

private lemma evidence_of_drift {A : Type} (a : ℕ → ℂ) (b : ℕ → A) (v : A → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ≤ δ / 66) (hb : ∀ n, ‖a n - v (b n)‖ ≤ δ / 8)
    {x p : ℕ} (hp : 0 < p) (hx : p ∣ x) (he : δ * x < ‖drift x p (pair a p)‖) :
    evidence b x t p := by
  obtain ⟨u, hu, hz⟩ := orient (lt_of_le_of_lt (by positivity) he)
  let g (i j : A) := (u * (v i * starRingEnd ℂ (v j))).re
  refine ⟨hx, g, fun i j => ?_, ?_⟩
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hu, one_mul, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv _)).trans (hv _)
  rw [← hz, drift_real hp] at he
  have h (n : ℕ) : discrepancy p n * (u * pair a p n).re ≤
      discrepancy p n * g (b n) (b (n + p)) + |discrepancy p n| * (δ / 4) := by
    rw [← sub_le_iff_le_add', ← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact ((project_bound hu _ _).trans (pair_close (ha n) (hv _) (hb n) (hb (n + p)))).trans
      (le_of_eq (by ring))
  have hsum := sum_le_sum (s := range x) (fun n _ => h n)
  rw [sum_add_distrib, ← sum_mul] at hsum
  have hupp := he.trans_le (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  linarith only [hupp, mul_le_mul_of_nonneg_right (discrepancy_mass hp hx) hδ.le,
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg x : (0 : ℝ) ≤ x)]

private lemma fluctuation_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ (x : ℕ), 0 < x → ∀ (a : ℕ → ℂ), (∀ n, ‖a n‖ ≤ 1) → (∀ n, a (n + x) = a n) →
      ∀ s : Finset Nat.Primes, (∀ p ∈ s, (p : ℕ) ∣ x) → C < (∑ p ∈ s, 1 / (p : ℝ)) →
        ∃ p ∈ s, ‖drift x p (pair a p)‖ ≤ δ * x := by
  classical
  let D := Metric.closedBall (0 : ℂ) 1
  obtain ⟨B, hB, hfin, hcover⟩ := (isCompact_closedBall (0 : ℂ) 1).finite_cover_balls
    (by positivity : 0 < δ / 8)
  have hv (j : B) : ‖(j : ℂ)‖ ≤ 1 := by simpa using hB j.property
  have hnet (z : D) : ∃ j : B, ‖(z : ℂ) - (j : ℂ)‖ ≤ δ / 8 := by
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hcover z.property)
    exact ⟨⟨w, hw⟩, by simpa [dist_eq_norm] using (Metric.mem_ball.mp hzw).le⟩
  choose encode hencode using hnet
  let t := min (δ / 66) (1 / 8)
  have ht : 0 < t := by unfold t; positivity
  let : Fintype B := hfin.fintype
  refine ⟨Real.log (Fintype.card B) / (t ^ 2 / 4), ?_⟩
  intro x hx a ha hper s hd hmass
  let b (n : ℕ) := encode ⟨a n, by simpa [D] using ha n⟩
  have hb (n : ℕ) : b (n + x) = b n := by
    unfold b
    apply congrArg encode
    exact Subtype.ext (hper _)
  by_contra! hbad
  refine hmass.not_ge (finite_entropy_bound hx hb ht (min_le_right _ _) s fun p hp => ?_)
  exact evidence_of_drift a b Subtype.val ha hv hδ (min_le_left _ _) (fun n =>
    hencode ⟨a n, by simpa [D] using ha n⟩) p.property.pos (hd p hp) (hbad p hp)

private noncomputable def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : Nat.Primes) : ℂ :=
  starRingEnd ℂ (χ (p : ZMod q)) * ((p : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)

private noncomputable def cost (f : ArithmeticFunction ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (p : Nat.Primes) : ℝ := (1 - (f p * twist χ t p).re) / (p : ℝ)

private def Fits (f : ArithmeticFunction ℂ) (Q : ℕ) (B : ℝ) (X : ℕ) (t : ℝ) : Prop :=
  ∃ q ∈ Icc 1 Q, ∃ χ : DirichletCharacter ℂ q, ∀ s : Finset Nat.Primes,
    (∀ p ∈ s, (p : ℕ) ≤ X) → (∑ p ∈ s, cost f χ t p) ≤ B

private lemma twist_norm {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : Nat.Primes) :
    ‖twist χ t p‖ ≤ 1 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
  rw [twist, norm_mul, Complex.norm_conj, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simpa using DirichletCharacter.norm_le_one χ (p : ZMod q)

private lemma cost_nonneg (f : ArithmeticFunction ℂ) (hb : ∀ n, ‖f n‖ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : Nat.Primes) : 0 ≤ cost f χ t p := by
  refine div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)) (Nat.cast_nonneg _)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (twist_norm χ t p)).trans (hb _)

private lemma cost_continuous (f : ArithmeticFunction ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (p : Nat.Primes) : Continuous fun t : ℝ => cost f χ t p := by
  have hp : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hc : Continuous fun t : ℝ => ((p : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.mul continuous_const).const_cpow (.inl hp)
  exact (continuous_const.sub (Complex.continuous_re.comp
    (continuous_const.mul (continuous_const.mul hc)))).div_const _

private lemma fixed_character_divergence (f : ArithmeticFunction ℂ) (hb : ∀ n, ‖f n‖ ≤ 1)
    (hnp : IsNonPretentious f) {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (B T : ℝ) :
    ∃ s : Finset Nat.Primes, ∀ t : ℝ, |t| ≤ T → B < ∑ p ∈ s, cost f χ t p := by
  let U := fun s : Finset Nat.Primes => {t : ℝ | B < ∑ p ∈ s, cost f χ t p}
  have ho (s) : IsOpen (U s) := isOpen_lt continuous_const
    (continuous_finsetSum s (fun p _ => cost_continuous f χ p))
  have hc : Set.Icc (-T) T ⊆ ⋃ s, U s := by
    intro t _
    refine Set.mem_iUnion.mpr ?_
    change ∃ s : Finset Nat.Primes, B < ∑ p ∈ s, cost f χ t p
    by_contra! h
    apply hnp q hq χ t
    refine (summable_of_sum_le (cost_nonneg f hb χ t) h).congr fun p => ?_
    simp only [cost, twist, mul_assoc]
  have hd : Directed (· ⊆ ·) U := by
    have hm : Monotone U := fun s r hsr t ht => lt_of_lt_of_le ht
      (sum_le_sum_of_subset_of_nonneg hsr fun p _ _ => cost_nonneg f hb χ t p)
    exact hm.directed_le
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_directed_cover U ho hc hd
  exact ⟨s, fun _ ht => hs (abs_le.mp ht)⟩

private lemma no_bounded_fit (f : ArithmeticFunction ℂ) (hb : ∀ n, ‖f n‖ ≤ 1)
    (hnp : IsNonPretentious f) (Q : ℕ) (B T : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ T → ¬ Fits f Q B X t := by
  have hu : ∀ᶠ X : ℕ in atTop, ∀ q ∈ Icc 1 Q, ∀ χ : DirichletCharacter ℂ q,
      ∃ s : Finset Nat.Primes, (∀ p ∈ s, (p : ℕ) ≤ X) ∧
        ∀ t : ℝ, |t| ≤ T → B < ∑ p ∈ s, cost f χ t p := by
    refine (eventually_all_finite (Icc 1 Q).finite_toSet).mpr fun q hq => ?_
    refine eventually_all.mpr fun χ => ?_
    obtain ⟨s, hs⟩ := fixed_character_divergence f hb hnp (mem_Icc.mp hq).1 χ B T
    filter_upwards [eventually_ge_atTop (s.sup (fun p => (p : ℕ)))] with X hX
    exact ⟨s, fun p hp => (le_sup (f := fun p : Nat.Primes => (p : ℕ)) hp).trans hX, hs⟩
  filter_upwards [hu] with X hX t ht
  rintro ⟨q, hq, χ, hχ⟩
  obtain ⟨s, hs, h⟩ := hX q hq χ
  exact (h t ht).not_ge (hχ s hs)

private lemma twist_chord (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖w - starRingEnd ℂ z‖ ^ 2 ≤ 2 * (1 - (z * w).re) := by
  have h₁ : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  have h₂ : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.mul_re] at *
  linarith

private lemma cost_triangle (f : ArithmeticFunction ℂ) (hb : ∀ n, ‖f n‖ ≤ 1)
    {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (t u : ℝ)
    (p : Nat.Primes) : ‖twist χ t p - twist ψ u p‖ ^ 2 / (p : ℝ) ≤
      4 * (cost f χ t p + cost f ψ u p) := by
  rw [cost, cost, ← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := norm_sub_le_norm_sub_add_norm_sub (twist χ t p) (starRingEnd ℂ (f p)) (twist ψ u p)
  rw [norm_sub_rev (starRingEnd ℂ (f p)) (twist ψ u p)] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith only [hsq, twist_chord _ _ (hb p) (twist_norm χ t p),
    twist_chord _ _ (hb p) (twist_norm ψ u p),
    sq_nonneg (‖twist χ t p - starRingEnd ℂ (f p)‖ - ‖twist ψ u p - starRingEnd ℂ (f p)‖)]

noncomputable section

private def phase (t : ℝ) (p : Nat.Primes) := ((p : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)

private lemma phase_norm (t : ℝ) (p : Nat.Primes) : ‖phase t p‖ = 1 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
  rw [phase, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simp

private lemma unit_power_bound {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (m : ℕ) :
    ‖z ^ m - w ^ m‖ ≤ m * ‖z - w‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, show z ^ m * z - w ^ m * w =
      z ^ m * (z - w) + (z ^ m - w ^ m) * w by ring, Nat.cast_succ, add_mul, one_mul, add_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz))

private lemma twist_pow {Q q : ℕ} (hq : q ∈ Icc 1 Q) (χ : DirichletCharacter ℂ q)
    (t : ℝ) (p : Nat.Primes) (hp : Q < (p : ℕ)) :
    twist χ t p ^ Q.factorial = phase t p ^ Q.factorial := by
  have hq₀ : 0 < q := (mem_Icc.mp hq).1
  let : NeZero q := ⟨hq₀.ne'⟩
  have hc := p.property.coprime_iff_not_dvd.mpr (show ¬ (p : ℕ) ∣ q from
    fun h => hp.not_ge ((Nat.le_of_dvd hq₀ h).trans (mem_Icc.mp hq).2))
  let u := ZMod.unitOfCoprime p hc
  have hd : Nat.card (ZMod q)ˣ ∣ Q.factorial := by
    apply Nat.dvd_factorial Nat.card_pos
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact (Nat.totient_le _).trans (mem_Icc.mp hq).2
  have hu : u ^ Q.factorial = 1 := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, pow_mul, pow_card_eq_one', one_pow]
  have he : χ (p : ZMod q) ^ Q.factorial = 1 := by
    change χ (u : ZMod q) ^ Q.factorial = 1
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one, map_one]
  rw [twist, mul_pow, ← map_pow, he, map_one, one_mul]
  rfl

private lemma phase_diff (t u : ℝ) (m : ℕ) (p : Nat.Primes) :
    ‖1 - phase (m * (t - u)) p‖ = ‖phase t p ^ m - phase u p ^ m‖ := by
  have hp : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have he : phase (m * (t - u)) p * phase u p ^ m = phase t p ^ m := by
    unfold phase
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hp]
    push_cast
    ring_nf
  rw [← one_mul ‖1 - phase (m * (t - u)) p‖,
    show (1 : ℝ) = ‖phase u p ^ m‖ by rw [norm_pow, phase_norm, one_pow],
    ← norm_mul, mul_comm, sub_mul, he, one_mul, norm_sub_rev]

-- A comparison of individual Euler factors that is quadratic in the phase difference.
private lemma euler_ratio {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1 - (r : ℂ))⁻¹‖ ≤ Real.exp (4 * (r * ‖1 - z‖ ^ 2)) * ‖(1 - (r : ℂ) * z)⁻¹‖ := by
  have hn : 0 < 1 - r := by linarith
  have h₀ : ‖1 - (r : ℂ)‖ = 1 - r := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hn.le]
  have h₁ : 1 - r ≤ ‖1 - (r : ℂ) * z‖ := by
    simpa [norm_mul, hz, Real.norm_of_nonneg hr] using norm_sub_norm_le (1 : ℂ) ((r : ℂ) * z)
  have hid : ‖1 - (r : ℂ) * z‖ ^ 2 = (1 - r) ^ 2 + r * ‖1 - z‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul,
      ← Complex.sq_norm z, hz, Complex.normSq_one, Complex.normSq_ofReal,
      one_mul, Complex.conj_re, Complex.re_ofReal_mul]
    ring
  rw [norm_inv, norm_inv, h₀, ← div_eq_mul_inv, le_div_iff₀ (hn.trans_le h₁),
    inv_mul_eq_div, div_le_iff₀ hn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hn.le)
  have he : 0 ≤ r * ‖1 - z‖ ^ 2 := by positivity
  have h₂ : 1 ≤ 4 * (1 - r) ^ 2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ he
  have h₄ : 0 ≤ ‖1 - (r : ℂ) * z‖ - (1 - r) := sub_nonneg.mpr h₁
  apply le_of_mul_le_mul_right _ hn
  nlinarith only [hid, h₃, sq_nonneg (‖1 - (r : ℂ) * z‖ - (1 - r)), he]

private lemma rpow_prime_le {σ : ℝ} (hσ : 1 < σ) (p : Nat.Primes) :
    (p : ℝ) ^ (-σ) ≤ 1 / p := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_le) (by linarith)

private lemma euler_ratio_prime {σ : ℝ} (hσ : 1 < σ) (t : ℝ) (p : Nat.Primes) :
    ‖(1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹‖ ≤
      Real.exp (4 * ((p : ℝ) ^ (-σ) * ‖1 - phase t p‖ ^ 2)) *
        ‖(1 - ((p : ℕ) : ℂ) ^ (-((σ : ℂ) - (t : ℂ) * Complex.I)))⁻¹‖ := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
  have hl := (rpow_prime_le hσ p).trans (one_div_le_one_div_of_le
    (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast p.property.two_le))
  have he := euler_ratio (by positivity) hl (phase_norm t p)
  rw [Complex.ofReal_cpow hp.le, Complex.ofReal_neg, Complex.ofReal_natCast, phase,
    ← Complex.cpow_add _ _ (by exact_mod_cast p.property.ne_zero : ((p : ℕ) : ℂ) ≠ 0),
    show -(σ : ℂ) + (t : ℂ) * Complex.I = -((σ : ℂ) - (t : ℂ) * Complex.I) by ring] at he
  exact he

private lemma zeta_ratio {σ : ℝ} (hσ : 1 < σ) (t A : ℝ)
    (hA : ∀ s : Finset Nat.Primes, (∑ p ∈ s, (p : ℝ) ^ (-σ) * ‖1 - phase t p‖ ^ 2) ≤ A) :
    ‖riemannZeta σ‖ ≤ Real.exp (4 * A) * ‖riemannZeta ((σ : ℂ) - (t : ℂ) * Complex.I)‖ := by
  have h₁ := riemannZeta_eulerProduct_hasProd (s := (σ : ℂ)) (by simpa using hσ)
  have h₂ := riemannZeta_eulerProduct_hasProd (s := (σ : ℂ) - (t : ℂ) * Complex.I)
    (by simpa using hσ)
  unfold HasProd at h₁ h₂
  refine le_of_tendsto_of_tendsto h₁.norm (h₂.norm.const_mul _) (Eventually.of_forall fun s => ?_)
  simp only [norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => euler_ratio_prime hσ t p)).trans ?_
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hA s]))
    (prod_nonneg fun _ _ => norm_nonneg _)

private lemma tail_summable {α R : ℝ} (hα : 0 < α) :
    Summable (fun p : {n : ℕ // n.Prime ∧ R < (n : ℝ)} => (p.val : ℝ) ^ (-(1 + α))) := by
  exact (Real.summable_nat_rpow.mpr (by linarith : -(1 + α) < -1)).subtype
    (fun n : ℕ => n.Prime ∧ R < (n : ℝ))

private lemma tail_bound {X : ℕ} {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (he : Real.exp (1 / α) = X) (s : Finset Nat.Primes) (hs : ∀ p ∈ s, X < (p : ℕ)) :
    (∑ p ∈ s, (p : ℝ) ^ (-(1 + α))) ≤ 1 := by
  classical
  let P := {p : ℕ // p.Prime ∧ Real.exp (1 / α) < (p : ℝ)}
  let g (p : P) : ℝ := (p.val : ℝ) ^ (-(1 + α))
  have hg : Summable g := tail_summable hα
  let j : s → P := fun p => ⟨p.val.val, p.val.property, by
    rw [he]; exact_mod_cast hs _ p.property⟩
  have hj : Function.Injective j := fun a b h =>
    Subtype.ext (Nat.Primes.coe_nat_injective (congrArg (fun p : P => p.val) h))
  have hu := hg.sum_le_tsum (s.attach.image j) (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [sum_image hj.injOn] at hu
  rw [← sum_attach]
  exact hu.trans ((MetaMathlibExt.tsum_rpow_neg_primes_gt_exp_inv_le hα hα').trans (by norm_num))

private lemma one_div_le_self_one {x : ℝ} (hx : 1 ≤ x) : 1 / x ≤ 1 := by
  rw [div_le_iff₀ (by linarith : 0 < x), one_mul]
  exact hx

private lemma phase_cost_bound {X Q : ℕ} {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (he : Real.exp (1 / α) = X) {v B : ℝ}
    (hb : ∀ s : Finset Nat.Primes, (∀ p ∈ s, Q < (p : ℕ) ∧ (p : ℕ) ≤ X) →
      (∑ p ∈ s, ‖1 - phase v p‖ ^ 2 / (p : ℝ)) ≤ B) (s : Finset Nat.Primes) :
    (∑ p ∈ s, (p : ℝ) ^ (-(1 + α)) * ‖1 - phase v p‖ ^ 2) ≤ B + 4 * (Q : ℝ) + 4 := by
  let W (p : Nat.Primes) := (p : ℝ) ^ (-(1 + α)) * ‖1 - phase v p‖ ^ 2
  have hW (p : Nat.Primes) : W p ≤ (p : ℝ) ^ (-(1 + α)) * 4 := by
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h : ‖1 - phase v p‖ ≤ 2 := by
      simpa [phase_norm, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (phase v p)
    nlinarith [norm_nonneg (1 - phase v p)]
  let lo := s.filter fun p : Nat.Primes => (p : ℕ) ≤ X
  let hi := s.filter fun p : Nat.Primes => ¬ (p : ℕ) ≤ X
  let mid := lo.filter fun p : Nat.Primes => Q < (p : ℕ)
  let low := lo.filter fun p : Nat.Primes => ¬ Q < (p : ℕ)
  have h₁ : (∑ p ∈ mid, W p) ≤ B := by
    refine le_trans (sum_le_sum fun p _ => ?_) (hb mid fun p hp =>
      ⟨(mem_filter.mp hp).2, (mem_filter.mp (mem_filter.mp hp).1).2⟩)
    unfold W
    rw [← one_div_mul_eq_div]
    exact mul_le_mul_of_nonneg_right (rpow_prime_le (by linarith) p) (sq_nonneg _)
  have h₂ : (∑ p ∈ low, W p) ≤ 4 * (Q : ℝ) := by
    have hc : low.card ≤ Q := by
      have hs : low.image (fun p : Nat.Primes => (p : ℕ)) ⊆ Icc 1 Q := by
        intro n hn
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
        exact mem_Icc.mpr ⟨p.property.one_le, le_of_not_gt (mem_filter.mp hp).2⟩
      rw [← card_image_of_injective low (f := fun p : Nat.Primes => (p : ℕ))
        Nat.Primes.coe_nat_injective]
      exact (card_le_card hs).trans (by simp [Nat.card_Icc])
    calc
      _ ≤ ∑ _p ∈ low, (4 : ℝ) := sum_le_sum fun p _ => (hW p).trans
        (mul_le_of_le_one_left (by norm_num) ((rpow_prime_le (by linarith) p).trans
          (one_div_le_self_one (by exact_mod_cast p.property.one_le))))
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul, mul_comm]; gcongr
  have h₃ : (∑ p ∈ hi, W p) ≤ 4 := by
    refine (sum_le_sum fun p _ => hW p).trans ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by norm_num) (tail_bound hα hα' he hi
      (fun p hp => lt_of_not_ge (mem_filter.mp hp).2))
  have hl : (∑ p ∈ mid, W p) + (∑ p ∈ low, W p) = ∑ p ∈ lo, W p :=
    sum_filter_add_sum_filter_not ..
  have hh : (∑ p ∈ lo, W p) + (∑ p ∈ hi, W p) = ∑ p ∈ s, W p :=
    sum_filter_add_sum_filter_not ..
  change (∑ p ∈ s, W p) ≤ _
  rw [← hh, ← hl]
  exact add_le_add (add_le_add h₁ h₂) h₃

private lemma zeta_lower : ∀ᶠ X : ℕ in atTop,
    Real.log X / 2 < ‖riemannZeta ((1 + 1 / Real.log X : ℝ) : ℂ)‖ := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : Tendsto (fun X : ℕ => 1 / Real.log X) atTop (𝓝 0) := by
    simp only [one_div]
    exact he.inv_tendsto_atTop
  have hu : Tendsto (fun X : ℕ => ((1 + 1 / Real.log X : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [add_zero, Complex.ofReal_one, Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).add hl)
    · filter_upwards [he.eventually (eventually_gt_atTop 0)] with X hX
      change 0 < Real.log X at hX
      change ((1 + 1 / Real.log X : ℝ) : ℂ) ≠ 1
      exact_mod_cast (ne_of_gt (lt_add_of_pos_right 1 (one_div_pos.mpr hX)))
  have ht := (riemannZeta_residue_one.comp hu).norm
  filter_upwards [he.eventually (eventually_gt_atTop 0),
    ht.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < ‖(1 : ℂ)‖))] with X hX h
  change 0 < Real.log X at hX
  change 1 / 2 < ‖(((1 + 1 / Real.log X : ℝ) : ℂ) - 1) *
    riemannZeta ((1 + 1 / Real.log X : ℝ) : ℂ)‖ at h
  rw [norm_mul, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left,
    Complex.norm_real, Real.norm_of_nonneg (one_div_pos.mpr hX).le, one_div_mul_eq_div,
    lt_div_iff₀ hX] at h
  rw [Complex.ofReal_add, Complex.ofReal_one]
  linarith only [h]

private lemma zeta_bounded_height (T : ℝ) :
    ∃ D : ℝ, ∀ σ ∈ Set.Icc (1 : ℝ) 2, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ T →
      ‖riemannZeta ((σ : ℂ) - (t : ℂ) * Complex.I)‖ ≤ D := by
  let K := Set.Icc (1 : ℝ) 2 ×ˢ (Set.Icc (-T) T ∩ {t : ℝ | 1 ≤ |t|})
  have hc : IsCompact K := isCompact_Icc.prod
    (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs))
  let z (x : ℝ × ℝ) := (x.1 : ℂ) - (x.2 : ℂ) * Complex.I
  have hz : Continuous z := (Complex.continuous_ofReal.comp continuous_fst).sub
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have ht : ContinuousOn (riemannZeta ∘ z) K := by
    refine fun x hx =>
      ((differentiableAt_riemannZeta ?_).continuousAt.comp hz.continuousAt).continuousWithinAt
    intro h
    have h₀ := congrArg Complex.im h
    simp [z] at h₀
    have h₁ : 1 ≤ |x.2| := hx.2.2
    norm_num [h₀] at h₁
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn ht
  exact ⟨D, fun σ hσ t ht h => hD (σ, t) ⟨hσ, abs_le.mp h, ht⟩⟩

private def gap (p q : ℕ) := p - q + (q - p)

private def shiftMass (a : ℕ → ℂ) (X h : ℕ) := ‖∑ n ∈ range X, pair a h n‖

private lemma sum_norm_unit {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (x : ℕ) :
    ‖∑ n ∈ range x, a n‖ ≤ x := by
  simpa using norm_sum_le_of_le (range x) (fun n _ => ha n)

private lemma shift_mass_le {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (x h : ℕ) :
    shiftMass a x h ≤ x := sum_norm_unit (pair_bound ha h) x

private lemma shift_error {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (X i : ℕ) :
    ‖(∑ n ∈ range X, g n) - ∑ n ∈ range X, g (n + i)‖ ≤ 2 * (i : ℝ) := by
  have he := sum_range_add g i X
  rw [Nat.add_comm i X, sum_range_add] at he
  have heq : (∑ n ∈ range X, g n) - ∑ n ∈ range X, g (n + i) =
      (∑ n ∈ range i, g n) - ∑ n ∈ range i, g (X + n) := by
    rw [sub_eq_sub_iff_add_eq_add]
    simpa only [Nat.add_comm i] using he
  rw [heq, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (sum_norm_unit hg i)
    (sum_norm_unit (a := fun n => g (X + n)) (fun _ => hg _) i))

private lemma translate_sum {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (X m : ℕ) :
    ‖∑ n ∈ range X, a (n + m)‖ ≤ ‖∑ n ∈ range X, a n‖ + 2 * (m : ℝ) := by
  have he := shift_error ha X m
  rw [norm_sub_rev] at he
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left he _)

private lemma cross_bound {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (X H p q : ℕ)
    (hp : p < H) (hq : q < H) :
    ‖∑ n ∈ range X, a (n + p) * starRingEnd ℂ (a (n + q))‖ ≤
      shiftMass a X (gap p q) + 2 * H := by
  have h (i j : ℕ) (hij : i ≤ j) (hi : i < H) :
      ‖∑ n ∈ range X, a (n + i) * starRingEnd ℂ (a (n + j))‖ ≤
        shiftMass a X (gap i j) + 2 * H := by
    have he (n : ℕ) : n + i + gap i j = n + j := by unfold gap; omega
    have ht := translate_sum (pair_bound ha (gap i j)) X i
    simp only [pair, he] at ht
    refine ht.trans (add_le_add_right ?_ _)
    gcongr
  rcases le_total p q with h₁ | h₂
  · exact h p q h₁ hp
  · rw [← Complex.norm_conj, map_sum]
    simp only [map_mul, starRingEnd_self_apply, mul_comm (starRingEnd ℂ _),
      show gap p q = gap q p by unfold gap; omega]
    exact h q p h₂ hq

section Oscillation

private def wave (x : ℝ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private lemma norm_wave (x : ℝ) : ‖wave x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma wave_add_nat (x : ℝ) (n : ℕ) : wave (x + n) = wave x := by
  rw [wave, wave, Complex.ofReal_add, Complex.ofReal_natCast, mul_add, Complex.exp_add,
    mul_comm _ (n : ℂ), Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma wave_diff (x y : ℝ) : wave x * starRingEnd ℂ (wave y) = wave (x - y) := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

-- The scaled derivative sequence is closed under normalised finite differences.
private def Profile (a b : ℕ → ℝ) (N r : ℕ) (F : ℕ → ℝ → ℝ) : Prop :=
  (∀ j x, 0 < x → HasDerivAt (F j) (-(F (j + 1) x) / N) x) ∧
  ∀ j x, (N : ℝ) ≤ x → x ≤ (r + 2 : ℝ) * N → F (j + 1) x ∈ Set.Icc (a j) (b j)

private def difference (N h : ℕ) (F : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) :=
  (N : ℝ) / h * (F j x - F j (x + h))

variable {a b : ℕ → ℝ} {N r : ℕ} {F : ℕ → ℝ → ℝ}

private lemma slope_value (hp : Profile a b N r F) (hN : 0 < N) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) (j : ℕ) : ∃ c ∈ Set.Ioo x y,
    (N : ℝ) / (y - x) * (F j x - F j y) = F (j + 1) c := by
  have hc : ContinuousOn (F j) (Set.Icc x y) :=
    fun u hu => (hp.1 j u (hx.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (F j) (fun u => -(F (j + 1) u) / N)
    hxy hc (fun u hu => hp.1 j u (hx.trans hu.1))
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  have hh := sub_pos.mpr hxy
  refine ⟨c, hc, ?_⟩
  field_simp at he ⊢
  linarith only [he]

private lemma difference_profile (hp : Profile a b N (r + 1) F) (hN : 0 < N)
    {h : ℕ} (hh : 0 < h) (hle : h ≤ N) :
    Profile (fun j => a (j + 1)) (fun j => b (j + 1)) N r (difference N h F) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  constructor
  · intro j x hx
    have he := (hp.1 j (x + h) (by positivity)).comp x ((hasDerivAt_id' x).add_const (h : ℝ))
    have hd := ((hp.1 j x hx).sub he).const_mul ((N : ℝ) / h)
    unfold difference
    convert hd using 1
    · rfl
    · ring
  · intro j x hx hu
    obtain ⟨c, hc, he⟩ := slope_value hp hN (hn.trans_le hx)
      (lt_add_of_pos_right x hh') (j + 1)
    rw [difference, show (N : ℝ) / h * (F (j + 1) x - F (j + 1) (x + h)) = F (j + 2) c by
      simpa using he]
    refine hp.2 (j + 1) c (hx.trans hc.1.le) ?_
    push_cast
    linarith only [hc.2, hu, (show (h : ℝ) ≤ N by exact_mod_cast hle)]

private lemma scaled_gaps (hp : Profile a b N r F) (hN : 0 < N) (ha : 0 < a 1)
    (t : ℝ) (ht : 0 < t) :
    let f (i : ℕ) := t * F 0 (N + (i : ℝ)) + i
    (MonotoneOn (fun i => f (i + 1) - f i) (Set.Iio N)) ∧
    ∀ i < N, f (i + 1) - f i ∈ Set.Icc (1 - t * b 0 / N) (1 - t * a 0 / N) := by
  intro f
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  have hs (i : ℕ) (hi : i < N) : ∃ c ∈ Set.Ioo (N + (i : ℝ)) (N + i + 1),
      f (i + 1) - f i = 1 - t * F 1 c / N := by
    obtain ⟨c, hc, he⟩ := slope_value hp hN (show 0 < N + (i : ℝ) by positivity)
      (lt_add_one _) 0
    rw [add_sub_cancel_left, div_one] at he
    refine ⟨c, hc, ?_⟩
    unfold f
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc (N : ℝ), ← he]
    field_simp
    ring
  have hu {i : ℕ} (hi : i < N) {c : ℝ} (hc : c < N + i + 1) : c ≤ (r + 2 : ℝ) * N := by
    have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    linarith only [hc, hi', mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) h.le]
  constructor
  · intro i hi j hj hij
    rcases hij.eq_or_lt with he | hlt
    · rw [he]
    obtain ⟨u, hu', he⟩ := hs i hi
    obtain ⟨v, hv, he'⟩ := hs j hj
    have huv : u < v := by
      have hlt' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      linarith only [hu'.2, hv.1, hlt']
    have hnu : (N : ℝ) ≤ u := by linarith [hu'.1, Nat.cast_nonneg (α := ℝ) i]
    obtain ⟨c, hc, hd⟩ := slope_value hp hN (h.trans_le hnu) huv 1
    have hpos := ha.trans_le (hp.2 1 c (hnu.trans hc.1.le) (hc.2.le.trans (hu hj hv.2))).1
    have hd' : F 1 v ≤ F 1 u := by
      rw [← hd] at hpos
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hpos.le (div_pos h (sub_pos.mpr huv)))
    dsimp only
    rw [he, he']
    gcongr
  · intro i hi
    obtain ⟨c, hc, he⟩ := hs i hi
    have hn : (N : ℝ) ≤ c := by linarith [hc.1, Nat.cast_nonneg (α := ℝ) i]
    obtain ⟨hl, hr⟩ := hp.2 0 c hn (hu hi hc.2)
    rw [he]
    constructor <;> gcongr

private lemma low_frequency (hp : Profile a b N r F) (hN : 0 < N) (ha : ∀ j, 0 < a j)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (hl : 1 ≤ ε * (t * a 0))
    (hu : t * b 0 ≤ N / 2) (m : ℕ) (hm : m ≤ N) :
    ‖∑ n ∈ range m, wave (t * F 0 (N + (n : ℝ)))‖ ≤ ε * N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  cases m with
  | zero => rw [range_zero, sum_empty, norm_zero]; positivity
  | succ m =>
    let δ := t * a 0 / N
    have hδ : 0 < δ := div_pos (mul_pos ht (ha 0)) hn
    have hab := hp.2 0 N le_rfl (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
    have hhalf : δ ≤ 1 / 2 := (div_le_iff₀ hn).mpr (by
      linarith only [hu, mul_le_mul_of_nonneg_left (hab.1.trans hab.2) ht.le])
    let f (i : ℕ) := t * F 0 (N + (i : ℝ)) + i
    obtain ⟨hmono, hg⟩ := scaled_gaps hp hN (ha 1) t ht
    have hgap (j : ℕ) (hj : j < m) : f (j + 1) - f j ∈ Set.Icc δ (1 - δ) := by
      obtain ⟨h₁,h₂⟩ := hg j (by omega)
      refine ⟨le_trans ?_ h₁, h₂⟩
      have h' : t * b 0 / N ≤ 1 / 2 := (div_le_iff₀ hn).mpr (by linarith only [hu])
      linarith
    have hkl := Real.kusmin_landau (a := f) hδ hhalf
      (hmono.mono (Set.Iio_subset_Iio (show m ≤ N by omega))) hgap
    change ‖∑ j ∈ range (m + 1), wave (f j)‖ ≤ _ at hkl
    simp only [f, wave_add_nat] at hkl
    refine hkl.trans ?_
    have hπ := Real.pi_pos
    have hsin := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * δ / 2)
      (by nlinarith only [mul_le_mul_of_nonneg_left hhalf hπ.le, hπ])
    have h₁ : δ ≤ Real.sin (Real.pi * δ / 2) := by
      refine le_trans (le_of_eq ?_) hsin
      field_simp
    rw [Real.cot_eq_cos_div_sin, div_le_iff₀ (hδ.trans_le h₁)]
    refine (Real.cos_le_one _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    unfold δ
    rwa [mul_assoc, mul_div_cancel₀ _ hn.ne']

private lemma offset_energy {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {J d m : ℕ}
    (hm : m ≤ N) (hd : 0 < d) {η : ℝ} (hη : 0 < η) (hJ : 1 ≤ η * J)
    (hN : 2 * ((d * J : ℕ) : ℝ) ≤ η * N)
    (hc : ∀ h ∈ Icc d (d * J), shiftMass g m h ≤ η * N) :
    (∑ n ∈ range m, ‖∑ j ∈ range J, g (n + d * j)‖ ^ 2) ≤
      3 * η * J ^ 2 * N := by
  let u n j := g (n + d * j)
  have he (n : ℕ) : ‖∑ j ∈ range J, u n j‖ ^ 2 =
      ∑ j ∈ range J, ∑ k ∈ range J, (u n j * starRingEnd ℂ (u n k)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum, sum_mul_sum]
    simp only [Complex.re_sum]
  have h (j : ℕ) (hj : j ∈ range J) (k : ℕ) (hk : k ∈ range J) :
      (∑ n ∈ range m, (u n j * starRingEnd ℂ (u n k)).re) ≤
        (if j = k then (N : ℝ) else 0) + 2 * η * N := by
    rw [← Complex.re_sum]
    refine (Complex.re_le_norm _).trans ?_
    by_cases heq : j = k
    · rw [ite_eq_left heq]
      refine le_trans (sum_norm_unit (a := fun n => u n j * starRingEnd ℂ (u n k)) ?_ m)
        (le_trans (by exact_mod_cast hm : (m : ℝ) ≤ N) (le_add_of_nonneg_right (by positivity)))
      intro n
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans (hg _)
    · have hj' := Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hd
      have hk' := Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hd
      have hgap : gap (d * j) (d * k) ∈ Icc d (d * J) := by
        rw [mem_Icc, gap]
        rcases lt_or_gt_of_ne heq with hl | hl
        · have h₁ := Nat.mul_le_mul_left d (show j + 1 ≤ k from hl)
          rw [Nat.mul_succ] at h₁
          omega
        · have h₁ := Nat.mul_le_mul_left d (show k + 1 ≤ j from hl)
          rw [Nat.mul_succ] at h₁
          omega
      rw [ite_eq_right heq, zero_add]
      refine (cross_bound hg m (d * J) (d * j) (d * k) hj' hk').trans ?_
      linarith only [hc _ hgap, hN]
  change (∑ n ∈ range m, ‖∑ j ∈ range J, u n j‖ ^ 2) ≤ _
  simp only [he]
  rw [sum_comm]
  have hu (j : ℕ) (hj : j ∈ range J) := sum_le_sum (s := range J) (h j hj)
  refine le_trans (le_of_eq (sum_congr rfl fun _ _ => sum_comm)) ((sum_le_sum hu).trans ?_)
  simp only [sum_add_distrib, sum_ite_eq, sum_const, card_range, nsmul_eq_mul]
  have hdiag : (∑ j ∈ range J, if j ∈ range J then (N : ℝ) else 0) = (J : ℝ) * N := by
    rw [sum_congr rfl (fun j hj => ite_eq_left hj), sum_const, card_range, nsmul_eq_mul]
  rw [hdiag]
  linarith only [mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ (J : ℝ) * N)]

private lemma offset_estimate {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {J d m : ℕ}
    (hm : m ≤ N) (hd : 0 < d) (hJ₀ : 0 < J) {ε : ℝ} (hε : 0 < ε)
    (hJ : 1 ≤ ε ^ 2 / 16 * J) (hN : 2 * ((d * J : ℕ) : ℝ) ≤ ε ^ 2 / 16 * N)
    (hN' : 2 * ((d * J : ℕ) : ℝ) ≤ ε / 2 * N)
    (hc : ∀ h ∈ Icc d (d * J), shiftMass g m h ≤ ε ^ 2 / 16 * N) :
    ‖∑ n ∈ range m, g n‖ ≤ ε * N := by
  let B n := ∑ j ∈ range J, g (n + d * j)
  have hE := offset_energy hg hm hd (by positivity) hJ hN hc
  have hs : ‖∑ n ∈ range m, B n‖ ≤ J * (ε / 2 * N) := by
    have h := sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1 : ℝ)) (fun n => ‖B n‖)
    simp only [one_pow, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one] at h
    refine (norm_sum_le _ _).trans (le_of_sq_le_sq (h.trans ?_) (by positivity))
    refine (mul_le_mul (Nat.cast_le.mpr hm) hE (sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _)).trans ?_
    nlinarith only [sq_nonneg (ε * J * N)]
  have hdif : ‖(J : ℂ) * (∑ n ∈ range m, g n) - ∑ n ∈ range m, B n‖ ≤ J * (ε / 2 * N) := by
    unfold B
    rw [sum_comm, show (J : ℂ) * (∑ n ∈ range m, g n) =
      ∑ _j ∈ range J, (∑ n ∈ range m, g n) by simp, ← sum_sub_distrib]
    have he (j : ℕ) (hj : j ∈ range J) := (shift_error hg m (d * j)).trans
      (le_trans (by gcongr; exact (mem_range.mp hj).le :
        2 * ((d * j : ℕ) : ℝ) ≤ 2 * ((d * J : ℕ) : ℝ)) hN')
    simpa only [sum_const, card_range, nsmul_eq_mul] using norm_sum_le_of_le (range J) he
  have hu := (norm_le_norm_sub_add _ _).trans (add_le_add hdif hs)
  rw [norm_mul, Complex.norm_natCast] at hu
  exact le_of_mul_le_mul_left (hu.trans (le_of_eq (by ring))) (by exact_mod_cast hJ₀ : 0 < (J : ℝ))

-- Keep polynomial control of the error and of the minimum interval length when
-- iterating the offset estimate. The next differencing step replaces L by L³.
private lemma offset_parameters {L N : ℕ} (hL : 32 ≤ L) (hN : L ^ 14 ≤ N) :
    1 ≤ (1 / (L : ℝ)) ^ 2 / 16 * ↑(L ^ 3 : ℕ) ∧
    2 * ↑(L ^ 8 * L ^ 3 : ℕ) ≤ (1 / (L : ℝ)) ^ 2 / 16 * N ∧
    2 * ↑(L ^ 8 * L ^ 3 : ℕ) ≤ 1 / (L : ℝ) / 2 * N ∧
    (1 / (L : ℝ) ^ 3) ≤ (1 / (L : ℝ)) ^ 2 / 16 := by
  have hl : 32 ≤ (L : ℝ) := by exact_mod_cast hL
  have hp : (0 : ℝ) < L := by linarith
  have hn : (L : ℝ) ^ 14 ≤ N := by exact_mod_cast hN
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith only [hn, mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (L : ℝ) ^ 13)]
  · field_simp
    have h : 4 ≤ (L : ℝ) ^ 2 := by nlinarith
    linarith only [hn, mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (L : ℝ) ^ 12)]
  · field_simp
    linarith

private lemma profile_low_scaled (hp : Profile a b N r F) (hN : 0 < N) (ha : ∀ j, 0 < a j)
    {t : ℝ} {L : ℕ} (hL : 0 < L) (hL' : 1 / a 0 ≤ L) (ht : (L : ℝ) ^ 2 ≤ t)
    (hu : t * b 0 ≤ N / 2) (m : ℕ) (hm : m ≤ N) :
    ‖∑ n ∈ range m, wave (t * F 0 (N + (n : ℝ)))‖ ≤ 1 / (L : ℝ) * N := by
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  refine low_frequency hp hN ha (lt_of_lt_of_le (by positivity) ht) (by positivity) ?_ hu m hm
  rw [div_le_iff₀ (ha 0)] at hL'
  rw [one_div, le_inv_mul_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_left hL' hl.le, mul_le_mul_of_nonneg_right ht (ha 0).le]

private lemma profile_scaled (r : ℕ) (a b : ℕ → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    ∀ᶠ L : ℕ in atTop, ∀ N : ℕ, L ^ (14 * 3 ^ r) ≤ N →
      ∀ F : ℕ → ℝ → ℝ, Profile a b N r F →
        ∀ t ∈ Set.Icc ((L : ℝ) ^ 2) ((L : ℝ) ^ 6 * (N : ℝ) ^ r), ∀ m ≤ N,
          ‖∑ n ∈ range m, wave (t * F 0 (N + (n : ℝ)))‖ ≤ 1 / (L : ℝ) * N := by
  have hscale (a b : ℕ → ℝ) : ∀ᶠ L : ℕ in atTop, 32 ≤ L ∧ 1 / a 0 ≤ L ∧ 2 * b 0 ≤ (L : ℝ) := by
    filter_upwards [eventually_ge_atTop 32,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1 / a 0)),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2 * b 0))]
      with L h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩
  induction r generalizing a b with
  | zero =>
    filter_upwards [hscale a b] with L hl N hn F hp t ht m hm
    have hL : 0 < L := lt_of_lt_of_le (by decide) hl.1
    rw [pow_zero, mul_one] at hn
    have hN := lt_of_lt_of_le (pow_pos hL _) hn
    refine profile_low_scaled hp hN ha hL hl.2.1 ht.1 ?_ m hm
    have hu := ht.2
    rw [pow_zero, mul_one] at hu
    have hx : (L : ℝ) ^ 7 ≤ N := by
      exact_mod_cast (Nat.pow_le_pow_right hL (show 7 ≤ 14 by decide)).trans hn
    linarith only [hx, mul_le_mul_of_nonneg_right hu (hb 0).le,
      mul_le_mul_of_nonneg_left hl.2.2 (by positivity : 0 ≤ (L : ℝ) ^ 6)]
  | succ r ih =>
    have hrec := ih (fun j => a (j + 1)) (fun j => b (j + 1))
      (fun j => ha _) (fun j => hb _)
    filter_upwards [hscale a b, (tendsto_pow_atTop (by decide : 3 ≠ 0) (α := ℕ)).eventually hrec]
      with L hl hI N hn F hp t ht m hm
    have hL : 0 < L := lt_of_lt_of_le (by decide) hl.1
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h₀ : (0 : ℝ) < L := zero_lt_one.trans_le hL'
    have hlarge : L ^ 14 ≤ N := (Nat.pow_le_pow_right hL
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3 ^ (r + 1)))).trans hn
    have hN : 0 < N := (pow_pos hL _).trans_le hlarge
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    by_cases hsmall : t * b 0 ≤ N / 2
    · exact profile_low_scaled hp hN ha hL hl.2.1 ht.1 hsmall m hm
    have hi : (L ^ 3) ^ (14 * 3 ^ r) ≤ N := by
      rw [← pow_mul, show 3 * (14 * 3 ^ r) = 14 * 3 ^ (r + 1) by rw [pow_succ]; ring]
      exact hn
    have hbig : L ^ 8 * L ^ 3 ≤ N := by
      rw [← pow_add]; exact (Nat.pow_le_pow_right hL (by decide : 8 + 3 ≤ 14)).trans hlarge
    obtain ⟨h₁,h₂,h₃,h₄⟩ := offset_parameters hl.1 hlarge
    let g (n : ℕ) := wave (t * F 0 (N + (n : ℝ)))
    refine offset_estimate (g := g) (fun n => (norm_wave _).le) hm (pow_pos hL 8) (pow_pos hL 3)
      (by positivity) h₁ h₂ h₃ ?_
    intro h hh
    obtain ⟨hd, hu⟩ := mem_Icc.mp hh
    have hh₀ := (pow_pos hL _).trans_le hd
    have ht₀ : 0 < t := (pow_pos h₀ _).trans_le ht.1
    have hf : t * h / N ∈ Set.Icc ((↑(L ^ 3 : ℕ) : ℝ) ^ 2)
        ((↑(L ^ 3 : ℕ) : ℝ) ^ 6 * (N : ℝ) ^ r) := by
      push_cast
      constructor
      · rw [le_div_iff₀ hN']
        have hc : (L : ℝ) ^ 7 ≤ h := by
          exact_mod_cast (Nat.pow_le_pow_right hL (by decide : 7 ≤ 8)).trans hd
        have hu' : (N : ℝ) ≤ t * L := by
          linarith only [mul_le_mul_of_nonneg_left hl.2.2 ht₀.le, lt_of_not_ge hsmall]
        linarith only [mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ (L : ℝ) ^ 6),
          mul_le_mul_of_nonneg_left hc ht₀.le]
      · rw [div_le_iff₀ hN']
        have hc : (h : ℝ) ≤ (L : ℝ) ^ 12 := by
          rw [← pow_add] at hu
          exact_mod_cast hu.trans (Nat.pow_le_pow_right hL (by decide : 8 + 3 ≤ 12))
        exact (mul_le_mul ht.2 hc (Nat.cast_nonneg _) (by positivity)).trans
          (le_of_eq (by rw [pow_succ (N : ℝ)]; ring))
    have hres := hI N hi _ (difference_profile hp hN hh₀ (hu.trans hbig)) _ hf m hm
    have he (n : ℕ) : pair g h n = wave (t * h / N * difference N h F 0 (N + (n : ℝ))) := by
      unfold pair g difference
      rw [wave_diff, Nat.cast_add, ← add_assoc]
      congr 1
      field_simp
    unfold shiftMass
    simp only [he]
    rw [Nat.cast_pow] at hres
    exact hres.trans (mul_le_mul_of_nonneg_right h₄ hN'.le)

private def logProfile (N : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun x => -Real.log x
  | j + 1 => fun x => j.factorial * ((N : ℝ) / x) ^ (j + 1)

private lemma logProfile_valid (r : ℕ) (hN : 0 < N) :
    Profile (fun j => j.factorial * (1 / (r + 2 : ℝ)) ^ (j + 1))
      (fun j => j.factorial) N r (logProfile N) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  constructor
  · intro j x hx
    cases j with
    | zero =>
      simp only [logProfile, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, one_mul]
      convert (Real.hasDerivAt_log hx.ne').neg using 1
      field_simp
    | succ j =>
      simp only [logProfile, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have he := ((hasDerivAt_const x (N : ℝ)).div (hasDerivAt_id' x) hx.ne').pow (j + 1)
      convert he.const_mul (j.factorial : ℝ) using 1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.div_apply]
      rw [pow_succ, pow_succ]
      field_simp
      simp
  · intro j x hx hu
    have hx' := hn.trans_le hx
    have h₁ : 1 / (r + 2 : ℝ) ≤ N / x := by
      rw [div_le_div_iff₀ (by positivity) hx']
      linarith only [hu]
    have h₂ := (div_le_one hx').mpr hx
    rw [logProfile]
    refine ⟨?_, ?_⟩
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _) (Nat.cast_nonneg _)
    · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (by positivity) h₂)

private def powerPhase (t : ℝ) (n : ℕ) :=
  Complex.exp ((Real.log n : ℂ) * ((t : ℂ) * Complex.I))

private lemma powerPhase_eq (t : ℝ) (N n : ℕ) :
    powerPhase (-t) (N + n) = wave (t / (2 * Real.pi) * logProfile N 0 (N + (n : ℝ))) := by
  unfold powerPhase wave
  rw [logProfile, Nat.cast_add]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 1
  field_simp

private lemma powerPhase_conj (t : ℝ) (n : ℕ) :
    starRingEnd ℂ (powerPhase t n) = powerPhase (-t) n := by
  simp only [powerPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_mul, mul_neg]

private lemma powerPhase_abs (t : ℝ) (N m : ℕ) :
    ‖∑ n ∈ range m, powerPhase t (N + n)‖ = ‖∑ n ∈ range m, powerPhase (-|t|) (N + n)‖ := by
  rcases le_total 0 t with h | h
  · rw [← Complex.norm_conj, map_sum, abs_of_nonneg h]
    simp only [powerPhase_conj]
  · rw [abs_of_nonpos h, neg_neg]

private lemma phase_unit (t : ℝ) (n : ℕ) : ‖powerPhase t n‖ = 1 := by
  unfold powerPhase
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.I_re,
    mul_zero, mul_zero, Real.exp_zero]

private def scaleExp (r : ℕ) := 14 * 3 ^ r

private lemma powerPhase_scaled (r : ℕ) : ∀ᶠ L : ℕ in atTop,
    ∀ N : ℕ, L ^ scaleExp r ≤ N → ∀ t : ℝ,
      8 * (L : ℝ) ^ 2 ≤ |t| → |t| ≤ (N : ℝ) ^ r → ∀ m ≤ N,
      ‖∑ n ∈ range m, powerPhase t (N + n)‖ ≤ 1 / (L : ℝ) * N := by
  let a (j : ℕ) : ℝ := j.factorial * (1 / (r + 2 : ℝ)) ^ (j + 1)
  let b (j : ℕ) : ℝ := j.factorial
  have ha (j : ℕ) : 0 < a j := by unfold a; positivity
  have hb (j : ℕ) : 0 < b j := by unfold b; exact_mod_cast Nat.factorial_pos j
  filter_upwards [eventually_gt_atTop 0, profile_scaled r a b ha hb] with L hL h N hN t hl hu m hm
  have hπ := Real.pi_pos
  have h₀ := (pow_pos hL _).trans_le hN
  have ht : |t| / (2 * Real.pi) ∈ Set.Icc ((L : ℝ) ^ 2) ((L : ℝ) ^ 6 * (N : ℝ) ^ r) := by
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith only [hl, mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg (L : ℝ))]
    · refine (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans (hu.trans ?_)
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast hL))
  rw [powerPhase_abs]
  simp only [powerPhase_eq]
  exact h N hN _ (logProfile_valid r h₀) _ ht m hm

private lemma powerPhase_estimate (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ C : ℝ, 0 < C → ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
      T ≤ |t| → |t| ≤ C * (N : ℝ) ^ r → ∀ m ≤ N,
      ‖∑ n ∈ range m, powerPhase t (N + n)‖ ≤ ε * N := by
  obtain ⟨L, hl, hL, h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1 / ε))).and
      (powerPhase_scaled (r + 1)))).exists
  have he : 1 / (L : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hε).mp hL
  refine ⟨8 * (L : ℝ) ^ 2, by positivity, fun C _ => ?_⟩
  filter_upwards [eventually_ge_atTop (L ^ scaleExp (r + 1)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C)]
    with N hn hC t ht hu m hm
  exact (h N hn t ht (hu.trans (by rw [pow_succ, mul_comm C]; gcongr)) m hm).trans
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

private lemma phase_prefix {Y : ℕ} (hY : 0 < Y) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ N ≥ Y, ∀ m ≤ N, ‖∑ n ∈ range m, powerPhase t (N + n)‖ ≤ ε * N) (X : ℕ) :
    ‖∑ n ∈ Icc 1 X, powerPhase t n‖ ≤ 2 * Y + 2 * ε * X := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hx : X ≤ 2 * Y
    · have hu : ‖∑ n ∈ Icc 1 X, powerPhase t n‖ ≤ (X : ℝ) := by
        simpa only [Nat.card_Icc, Nat.add_sub_cancel, sum_const, nsmul_eq_mul, mul_one] using
          norm_sum_le_of_le (Icc 1 X) (fun n _ => (phase_unit t n).le)
      exact hu.trans ((by exact_mod_cast hx : (X : ℝ) ≤ 2 * Y).trans
        (le_add_of_nonneg_right (by positivity)))
    let N := X / 2 + 1
    have hn : N - 1 < X := by unfold N; omega
    have hN : Y ≤ N := by unfold N; omega
    have hd : X + 1 - N ≤ N := by unfold N; omega
    have he : (∑ n ∈ Icc 1 X, powerPhase t n) = (∑ n ∈ Icc 1 (N - 1), powerPhase t n) +
        ∑ n ∈ range (X + 1 - N), powerPhase t (N + n) := by
      rw [← sum_Ico_eq_sum_range, show Icc 1 (N - 1) = Ico 1 N by
        ext; rw [mem_Icc, mem_Ico]; omega, sum_Ico_consecutive (powerPhase t)
          (show 1 ≤ N by omega) (show N ≤ X + 1 by omega),
        show Icc 1 X = Ico 1 (X + 1) by ext; simp]
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (ih _ hn) (h N hN _ hd)).trans ?_)
    have hu : 2 * ((N - 1 : ℕ) : ℝ) + N ≤ 2 * X := by
      exact_mod_cast (show 2 * (N - 1) + N ≤ 2 * X by unfold N; omega)
    linarith only [mul_le_mul_of_nonneg_left hu hε]

private lemma prefix_scaled (r : ℕ) : ∀ᶠ L : ℕ in atTop,
    ∀ X : ℕ, L ^ (2 * scaleExp (2 * r) + 2) ≤ X → ∀ t : ℝ,
      8 * (L : ℝ) ^ 2 ≤ |t| → |t| ≤ (X : ℝ) ^ r → ∀ m ≤ X,
      ‖∑ n ∈ Icc 1 m, powerPhase t n‖ ≤ 4 / (L : ℝ) * X := by
  filter_upwards [eventually_ge_atTop 2, powerPhase_scaled (2 * r)] with L hL h X hx t ht hu m hm
  let Y := X / L
  have hl : 0 < L := by omega
  have hscale : L ^ scaleExp (2 * r) * L ≤ Y := by
    rw [show Y = X / L from rfl, Nat.le_div_iff_mul_le hl, ← pow_succ, ← pow_succ]
    exact (Nat.pow_le_pow_right hl (by omega)).trans hx
  have hY : 0 < Y := (by positivity : 0 < L ^ scaleExp (2 * r) * L).trans_le hscale
  have hy : L ≤ Y := (Nat.le_mul_of_pos_left _ (by positivity)).trans hscale
  have haux (N : ℕ) (hn : Y ≤ N) : X ≤ N ^ 2 := by
    have hX : X < (Y + 1) * L := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self Y)
    have h₁ : 2 * L ≤ Y := (Nat.mul_le_mul_right L
      (hL.trans (Nat.le_self_pow (by unfold scaleExp; positivity) L))).trans hscale
    have h₂ : (Y + 1) * L ≤ Y ^ 2 := by
      rw [sq]
      exact (Nat.mul_le_mul_right L (by omega : Y + 1 ≤ Y * 2)).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h₁)
    exact (hX.le.trans h₂).trans (Nat.pow_le_pow_left hn 2)
  have he (N : ℕ) (hn : Y ≤ N) := h N
    (((Nat.le_mul_of_pos_right _ hl).trans hscale).trans hn) t ht (hu.trans (by
      rw [pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast haux N hn) r))
  refine (phase_prefix hY t (by positivity) he m).trans ?_
  have hy' : (Y : ℝ) ≤ 1 / (L : ℝ) * X := by
    rw [one_div, le_inv_mul_iff₀ (by positivity)]
    exact_mod_cast Nat.mul_div_le X L
  rw [show 4 / (L : ℝ) = 4 * (1 / (L : ℝ)) by ring]
  linarith only [hy', mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm : (m : ℝ) ≤ X)
    (by positivity : 0 ≤ 1 / (L : ℝ))]

end Oscillation

private lemma weighted_prefix (f : ℕ → ℂ) (w : ℕ → ℝ) (hw : Antitone w)
    (hn : ∀ j, 0 ≤ w j) (N : ℕ) (B : ℝ) (h : ∀ m ≤ N, ‖∑ n ∈ range m, f n‖ ≤ B) :
    ‖∑ n ∈ range N, (w n : ℂ) * f n‖ ≤ B * w 0 := by
  let S (m : ℕ) := ∑ n ∈ range m, f n
  have he (m : ℕ) : (∑ n ∈ range m, (w n : ℂ) * f n) =
      (w m : ℂ) * S m + ∑ n ∈ range m, ((w n - w (n + 1) : ℝ) : ℂ) * S (n + 1) := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have hS : S (m + 1) = S m + f m := sum_range_succ ..
      rw [sum_range_succ, ih, sum_range_succ, hS, Complex.ofReal_sub]
      ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hb (u : ℝ) (hu : 0 ≤ u) (m : ℕ) (hm : m ≤ N) : ‖(u : ℂ) * S m‖ ≤ u * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left (h m hm) hu
  refine (add_le_add (hb _ (hn N) N le_rfl) (norm_sum_le_of_le _ fun n hmem =>
    hb _ (sub_nonneg.mpr (hw (Nat.le_succ n))) (n + 1) (mem_range.mp hmem))).trans ?_
  have ht : (∑ n ∈ range N, (w n - w (n + 1))) = w 0 - w N := by
    simpa only [neg_sub_neg] using sum_range_sub (fun n => -w n) N
  rw [← sum_mul, ht]
  exact le_of_eq (by ring)

private def zTerm (σ t : ℝ) (n : ℕ) := (n : ℂ) ^ (-((σ : ℂ) - (t : ℂ) * Complex.I))

private def zWeight (σ : ℝ) (n : ℕ) := (n : ℝ) ^ (-σ)

private lemma zTerm_hasSum {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (zTerm σ t) (riemannZeta ((σ : ℂ) - t * Complex.I)) := by
  have h : 1 < ((σ : ℂ) - (t : ℂ) * Complex.I).re := by simpa using hσ
  have hu := (summable_riemannZetaSummand h).of_norm.hasSum
  rw [tsum_riemannZetaSummand h] at hu
  exact hu

private lemma zWeight_sum {σ : ℝ} (hσ : 1 < σ) (m : ℕ) :
    (∑ n ∈ range m, zWeight σ n) ≤ ‖riemannZeta σ‖ := by
  have h : 1 < (σ : ℂ).re := hσ
  have he : HasSum (fun n : ℕ => (zWeight σ n : ℂ)) (riemannZeta σ) := by
    have hu := (summable_riemannZetaSummand h).of_norm.hasSum
    rw [tsum_riemannZetaSummand h] at hu
    refine hu.congr_fun fun n => ?_
    change ((zWeight σ n : ℝ) : ℂ) = (n : ℂ) ^ (-(σ : ℂ))
    rw [zWeight, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg,
      Complex.ofReal_natCast]
  have hr : HasSum (zWeight σ) (riemannZeta σ).re := by
    simpa only [Complex.ofReal_re] using Complex.hasSum_re he
  refine (hr.summable.sum_le_tsum (range m)
    fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _).trans ?_
  change (∑' n, zWeight σ n) ≤ _
  rw [hr.tsum_eq]
  exact Complex.re_le_norm _

private lemma zTerm_eq {n : ℕ} (hn : 0 < n) (σ t : ℝ) :
    zTerm σ t n = (zWeight σ n : ℂ) * powerPhase t n := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : (Real.log n : ℂ) = Complex.log n := by
    rw [Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [zTerm, zWeight, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast,
    Complex.ofReal_neg, powerPhase, hlog, ← Complex.cpow_def_of_ne_zero hn',
    ← Complex.cpow_add _ _ hn']
  congr 1
  ring

private lemma zTerm_small_part {σ : ℝ} (hσ : 1 < σ) (t : ℝ) (N : ℕ) :
    ‖∑ n ∈ range N, zTerm σ t n‖ ≤ 1 + Real.log N := by
  have h : 1 < ((σ : ℂ) - (t : ℂ) * Complex.I).re := by simpa using hσ
  have h₀ : zTerm σ t 0 = 0 := by
    rw [zTerm, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re h))]
  have hu := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hu
  simp only [Rat.cast_inv, Rat.cast_natCast] at hu
  refine (norm_sum_le _ _).trans (le_trans ?_ hu)
  have he : (∑ n ∈ range N, ‖zTerm σ t n‖) = ∑ n ∈ (range N).erase 0, ‖zTerm σ t n‖ := by
    by_cases hn : 0 ∈ range N
    · simpa only [h₀, norm_zero, add_zero] using (sum_erase_add _ (fun n => ‖zTerm σ t n‖) hn).symm
    · rw [erase_eq_of_notMem hn]
  rw [he]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := Icc 1 N) ?_ (fun _ _ _ => norm_nonneg _)) ?_
  · intro n hn
    obtain ⟨hn,hn'⟩ := mem_erase.mp hn
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn, (mem_range.mp hn').le⟩
  refine sum_le_sum fun n hn => ?_
  have hn₀ : 1 ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  rw [zTerm, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le zero_lt_one hn₀), ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hn₀ (by simpa using h.le)

private lemma zWeight_dyadic {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 2) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) * zWeight σ N ≤ 4 * ∑ n ∈ range N, zWeight σ (N + n) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h₁ : zWeight σ N ≤ 4 * ((2 * N : ℝ) ^ (-σ)) := by
    rw [Real.mul_rpow (by norm_num) hpos.le, ← mul_assoc]
    refine le_mul_of_one_le_left (Real.rpow_nonneg hpos.le _) ?_
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), one_mul]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hσ').trans
      (by norm_num)
  have he (n : ℕ) (hn : n ∈ range N) : zWeight σ N ≤ 4 * zWeight σ (N + n) := by
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    unfold zWeight
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    rw [Nat.cast_add, two_mul]
    exact add_le_add_right (Nat.cast_le.mpr (mem_range.mp hn).le) _
  simpa only [sum_const, card_range, nsmul_eq_mul, ← mul_sum] using sum_le_sum (s := range N) he

private lemma zTerm_block {σ ε t : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 2) (hε : 0 < ε)
    {N : ℕ} (hN : 0 < N) (h : ∀ m ≤ N, ‖∑ n ∈ range m, powerPhase t (N + n)‖ ≤ ε * N) :
    ‖∑ n ∈ range N, zTerm σ t (N + n)‖ ≤ 4 * ε * ∑ n ∈ range N, zWeight σ (N + n) := by
  let w (n : ℕ) := zWeight σ (N + n)
  have hw : Antitone w := fun _ _ hij => Real.rpow_le_rpow_of_nonpos
    (by positivity) (by exact_mod_cast Nat.add_le_add_left hij N) (by linarith)
  have he := weighted_prefix (fun n => powerPhase t (N + n)) w hw
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) N _ h
  simp only [zTerm_eq (Nat.add_pos_left hN _)]
  unfold w at he
  rw [Nat.add_zero] at he
  exact he.trans (by linarith only [mul_le_mul_of_nonneg_left (zWeight_dyadic hσ hσ' hN) hε.le])

private lemma relative_zeta {σ ε t : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 2) (hε : 0 < ε)
    {N : ℕ} (hN : 0 < N) (h : ∀ L ≥ N, ∀ m ≤ L,
      ‖∑ n ∈ range m, powerPhase t (L + n)‖ ≤ ε * L) :
    ‖riemannZeta ((σ : ℂ) - (t : ℂ) * Complex.I)‖ ≤
      1 + Real.log N + 4 * ε * ‖riemannZeta σ‖ := by
  have hb (k : ℕ) : ‖∑ n ∈ range (2 ^ k * N), zTerm σ t n‖ ≤
      1 + Real.log N + 4 * ε * ∑ n ∈ range (2 ^ k * N), zWeight σ n := by
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact (zTerm_small_part hσ t N).trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    | succ k ih =>
      have hl : N ≤ 2 ^ k * N := Nat.le_mul_of_pos_left _ (by positivity)
      have hu := zTerm_block hσ hσ' hε (hN.trans_le hl) (h _ hl)
      rw [pow_succ', mul_assoc, two_mul, sum_range_add, sum_range_add]
      exact (norm_add_le _ _).trans ((add_le_add ih hu).trans (le_of_eq (by ring)))
  have hh : Tendsto (fun k : ℕ => 2 ^ k * N) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right (2 ^ k) hN)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  refine le_of_tendsto ((zTerm_hasSum hσ t).tendsto_sum_nat.comp hh).norm
    (Eventually.of_forall fun k => ?_)
  exact (hb k).trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (zWeight_sum hσ _) (by positivity)) _)

private lemma choose_cutoff {r X M : ℕ} (hr : 0 < r) (hX : 0 < X) (hM : M ^ r ≤ X) :
    ∃ N : ℕ, 0 < N ∧ M ≤ N ∧ X ≤ N ^ r ∧
      Real.log N ≤ Real.log 2 + Real.log X / r := by
  have he : ∃ n : ℕ, X < n ^ r := ⟨X + 1, Nat.lt_of_succ_le (Nat.le_self_pow hr.ne' _)⟩
  have hx := Nat.find_spec he
  have h : Nat.find he ≠ 0 := by
    intro h₀
    rw [h₀, zero_pow hr.ne'] at hx
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [hk] at hx
  have h₁ : 1 ≤ k := by
    by_contra! h₀
    rw [show k.succ = 1 by omega, one_pow] at hx
    omega
  have hl : k ^ r ≤ X := not_lt.mp (Nat.find_min he (show k < Nat.find he by omega))
  refine ⟨k + 1, by omega, ?_, hx.le, ?_⟩
  · by_contra! hlt
    exact hx.not_ge ((Nat.pow_le_pow_left hlt.le _).trans hM)
  have hpos : (0 : ℝ) < k := by exact_mod_cast h₁
  have hlog := Real.log_le_log (pow_pos hpos r) (by exact_mod_cast hl : (k : ℝ) ^ r ≤ X)
  rw [Real.log_pow] at hlog
  have hu := Real.log_le_log (by positivity : (0 : ℝ) < ↑(k + 1 : ℕ))
    (by exact_mod_cast (by omega : k + 1 ≤ 2 * k) : ((k + 1 : ℕ) : ℝ) ≤ 2 * k)
  rw [Real.log_mul (by norm_num) hpos.ne'] at hu
  exact hu.trans (add_le_add_right ((le_div_iff₀ (by positivity : 0 < (r : ℝ))).mpr
    (by rwa [mul_comm])) _)

private lemma large_height_ratio (A R : ℝ) (hR : 0 < R) :
    ∃ T : ℝ, ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, T ≤ |t| → |t| ≤ A * X →
      R * ‖riemannZeta (((1 + 1 / Real.log X : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ <
        ‖riemannZeta ((1 + 1 / Real.log X : ℝ) : ℂ)‖ := by
  obtain ⟨r, hr⟩ := exists_nat_gt (8 * R)
  have hr' : (0 : ℝ) < r := (by positivity : 0 < 8 * R).trans hr
  have hr₀ : 0 < r := by exact_mod_cast hr'
  have hε : 0 < 1 / (16 * R) := by positivity
  obtain ⟨T, -, hT⟩ := powerPhase_estimate r hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hT (|A| + 1) (by positivity))
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨T, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (M ^ r),
    he.eventually (eventually_ge_atTop 1),
    he.eventually (eventually_ge_atTop (8 * R * (1 + Real.log 2))),
    zeta_lower] with X hx hMX hlog hlarge hζ t ht hut
  change 1 ≤ Real.log X at hlog
  change 8 * R * (1 + Real.log 2) ≤ Real.log X at hlarge
  obtain ⟨N, hN, hMN, hNX, hln⟩ := choose_cutoff hr₀ hx hMX
  have hp (L : ℕ) (hl : N ≤ L) : ∀ m ≤ L,
      ‖∑ n ∈ range m, powerPhase t (L + n)‖ ≤ 1 / (16 * R) * L := by
    refine hM L (hMN.trans hl) t ht (hut.trans ?_)
    exact mul_le_mul ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one))
      (by exact_mod_cast hNX.trans (Nat.pow_le_pow_left hl r) : (X : ℝ) ≤ (L : ℝ) ^ r)
      (Nat.cast_nonneg _) (by positivity)
  have hσ : 1 < 1 + 1 / Real.log X := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  have hσ' : 1 + 1 / Real.log X ≤ 2 := by linarith [one_div_le_self_one hlog]
  have hz := relative_zeta hσ hσ' hε hN hp
  have hlr : R * (Real.log X / r) ≤ Real.log X / 8 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hr' (by norm_num : (0 : ℝ) < 8)]
    linarith only [mul_le_mul_of_nonneg_right hr.le (by linarith : 0 ≤ Real.log X)]
  have hls : R * (1 + Real.log N) ≤ Real.log X / 4 := by
    linarith only [hlr, hlarge, mul_le_mul_of_nonneg_left hln hR.le]
  have hnum := mul_le_mul_of_nonneg_left hz hR.le
  rw [mul_add R, ← mul_assoc R (4 * _),
    show R * (4 * (1 / (16 * R))) = 1 / 4 by field_simp; norm_num] at hnum
  linarith only [hnum, hls, hζ, hlog]

private lemma zeta_off_axis (A C : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ A * X →
      C * ‖riemannZeta (((1 + 1 / Real.log X : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ <
        ‖riemannZeta ((1 + 1 / Real.log X : ℝ) : ℂ)‖ := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let R := |C| + 1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨T, hT⟩ := large_height_ratio A R hR
  obtain ⟨D, hD⟩ := zeta_bounded_height T
  filter_upwards [he.eventually (eventually_ge_atTop 1),
    he.eventually (eventually_ge_atTop (2 * R * D)), hT, zeta_lower]
    with X hlog hb hlarge hlower t ht htx
  change 1 ≤ Real.log X at hlog
  change 2 * R * D ≤ Real.log X at hb
  have hC : C ≤ R := (le_abs_self _).trans (le_add_of_nonneg_right (by norm_num))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) ?_
  rcases le_total T |t| with ht' | ht'
  · exact hlarge t ht' htx
  have hσ : 1 + 1 / Real.log X ∈ Set.Icc (1 : ℝ) 2 := by
    have hpos : 0 < Real.log X := by linarith
    exact ⟨le_add_of_nonneg_right (by positivity), by linarith [one_div_le_self_one hlog]⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hD _ hσ t ht ht') hR.le)
    (by linarith only [hb, hlower])

-- Compare the full Euler products, paying a bounded cost for primes outside (Q, X].
private lemma phase_separation (Q : ℕ) (A B : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ A * X → ∃ s : Finset Nat.Primes,
      (∀ p ∈ s, Q < (p : ℕ) ∧ (p : ℕ) ≤ X) ∧ B < ∑ p ∈ s, ‖1 - phase t p‖ ^ 2 / (p : ℝ) := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [he.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0,
    zeta_off_axis A (Real.exp (4 * (B + 4 * Q + 4)))] with X hlog hx hZ t ht hu
  change 1 ≤ Real.log X at hlog
  have hα : 0 < 1 / Real.log X := one_div_pos.mpr (by linarith)
  have heq : Real.exp (1 / (1 / Real.log X)) = X := by
    rw [one_div_one_div, Real.exp_log (by exact_mod_cast hx)]
  by_contra! hbad
  exact (hZ t ht hu).not_ge (zeta_ratio (by linarith : 1 < 1 + 1 / Real.log X) t _
    (phase_cost_bound hα (one_div_le_self_one hlog) heq hbad))

-- Raising both twists to the same factorial power kills both characters above Q.
private lemma twist_separation (Q : ℕ) (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ q ∈ Icc 1 Q, ∀ r ∈ Icc 1 Q,
      ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (t u : ℝ),
      1 ≤ |t - u| → |t - u| ≤ 3 * X → ∃ s : Finset Nat.Primes,
        (∀ p ∈ s, (p : ℕ) ≤ X) ∧ B < ∑ p ∈ s, ‖twist χ t p - twist ψ u p‖ ^ 2 / (p : ℝ) := by
  let m := Q.factorial
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.factorial_pos Q
  filter_upwards [phase_separation Q (3 * m) ((m : ℝ) ^ 2 * B)] with X hX q hq r hr χ ψ t u htu ht
  have he : |(m : ℝ) * (t - u)| = m * |t - u| := by rw [abs_mul, Nat.abs_cast]
  obtain ⟨s, hs, h⟩ := hX (m * (t - u)) (by rw [he]; exact one_le_mul_of_one_le_of_one_le hm htu)
    (by rw [he]; nlinarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  refine ⟨s, fun p hp => (hs p hp).2, lt_of_mul_lt_mul_left ?_ (sq_nonneg (m : ℝ))⟩
  rw [mul_sum]
  refine h.trans_le (sum_le_sum fun p hp => ?_)
  rw [phase_diff, ← twist_pow hq χ t p (hs p hp).1, ← twist_pow hr ψ u p (hs p hp).1,
    ← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (unit_power_bound (twist_norm χ t p) (twist_norm ψ u p) _) _) (Nat.cast_nonneg _)

end

private lemma fit_unique (f : ArithmeticFunction ℂ) (hb : ∀ n, ‖f n‖ ≤ 1) (Q : ℕ) (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ (t u : ℝ), Fits f Q B X t → Fits f Q B X u →
      |t - u| ≤ 3 * X → |t - u| < 1 := by
  filter_upwards [twist_separation Q (8 * B)] with X hX t u
  rintro ⟨q, hq, χ, hχ⟩ ⟨r, hr, ψ, hψ⟩ h
  by_contra! hbad
  obtain ⟨s, hs, he⟩ := hX q hq r hr χ ψ t u hbad h
  have hsum := he.trans_le (sum_le_sum fun p _ => cost_triangle f hb χ ψ t u p)
  rw [← mul_sum, sum_add_distrib] at hsum
  linarith only [hsum, hχ s hs, hψ s hs]

private lemma fits_mono {f : ArithmeticFunction ℂ} {Q X Y : ℕ} {B t : ℝ} (h : X ≤ Y)
    (hf : Fits f Q B Y t) : Fits f Q B X t := by
  obtain ⟨q, hq, χ, hχ⟩ := hf
  exact ⟨q, hq, χ, fun s hs => hχ s (fun p hp => (hs p hp).trans h)⟩

private lemma frequent_uniform_distance (f : ArithmeticFunction ℂ) (hb : ∀ n, ‖f n‖ ≤ 1)
    (hnp : IsNonPretentious f) (Q : ℕ) (B : ℝ) (M : ℕ) :
    ∃ X : ℕ, M ≤ X ∧ ∀ t : ℝ, |t| ≤ X → ¬ Fits f Q B X t := by
  by_contra! h
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((fit_unique f hb Q B).and
    ((eventually_ge_atTop M).and (eventually_ge_atTop 1)))
  have h₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (hN N le_rfl).2.2
  choose t ht hfit using fun X => h (X + N) ((hN _ (Nat.le_add_left N X)).2.1)
  have hunif (X : ℕ) : |t X - t 0| < 1 := by
    induction X with
    | zero => simp
    | succ X ih =>
      have he : X + N ≤ X + 1 + N := by omega
      have hj := (hN (X + N) (by omega)).1 _ _ (fits_mono he (hfit (X + 1))) (hfit X)
      have hstep : |t (X + 1) - t X| < 1 := by
        apply hj
        refine (abs_sub _ _).trans ((add_le_add (ht _) (ht _)).trans ?_)
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) X]
      refine (hN (0 + N) (by omega)).1 _ _ (fits_mono (by omega) (hfit (X + 1))) (hfit 0) ?_
      have hl := abs_sub_le (t (X + 1)) (t X) (t 0)
      rw [zero_add]
      linarith
  obtain ⟨K, hK⟩ := eventually_atTop.1 (no_bounded_fit f hb hnp Q B (1 + |t 0|))
  refine hK (K + N) (by omega) (t K) ?_ (hfit K)
  have hl := abs_sub_le (t K) (t 0) 0
  simp only [sub_zero] at hl
  linarith only [hl, hunif K]

noncomputable section

private def initialPrimes (H : ℕ) : Finset Nat.Primes :=
  ((Set.finite_Iio H).preimage Nat.Primes.coe_nat_injective.injOn).toFinset

private lemma mem_initial {p : Nat.Primes} {H : ℕ} : p ∈ initialPrimes H ↔ (p : ℕ) < H := by
  exact Set.Finite.mem_toFinset ((Set.finite_Iio H).preimage Nat.Primes.coe_nat_injective.injOn)

private lemma weighted_energy (a : ℕ → ℂ) (u : Nat.Primes → ℂ) (hu : ∀ p, ‖u p‖ = 1)
    (X : ℕ) (S : Finset Nat.Primes) :
    (∑ n ∈ range X, ‖∑ p ∈ S, u p * starRingEnd ℂ (a (n + p))‖ ^ 2) ≤
      ∑ p ∈ S, ∑ q ∈ S, ‖∑ n ∈ range X, a (n + q) * starRingEnd ℂ (a (n + p))‖ := by
  let b (n : ℕ) (p : Nat.Primes) := u p * starRingEnd ℂ (a (n + p))
  have he (n : ℕ) : ‖∑ p ∈ S, b n p‖ ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, (b n p * starRingEnd ℂ (b n q)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum, sum_mul_sum]
    simp only [Complex.re_sum]
  change (∑ n ∈ range X, ‖∑ p ∈ S, b n p‖ ^ 2) ≤ _
  simp only [he]
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun q _ => ?_
  rw [← Complex.re_sum]
  refine (Complex.re_le_norm _).trans ?_
  have hprod (n : ℕ) : b n p * starRingEnd ℂ (b n q) =
      (u p * starRingEnd ℂ (u q)) * (a (n + q) * starRingEnd ℂ (a (n + p))) := by
    simp only [b, map_mul, starRingEnd_self_apply]
    ring
  simp only [hprod, ← mul_sum, norm_mul, Complex.norm_conj, hu, one_mul, le_refl]

-- Bound the sum over prime shifts by the pairwise inner products of the shifted sequences.
private lemma shift_bessel (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (X H : ℕ) :
    (∑ p ∈ initialPrimes H, shiftMass a X p) ^ 2 ≤
      X * ((∑ p ∈ initialPrimes H, ∑ q ∈ initialPrimes H, shiftMass a X (gap q p)) +
        (initialPrimes H).card ^ 2 * (2 * (H : ℝ))) := by
  have h (p : Nat.Primes) : ∃ u : ℂ, ‖u‖ = 1 ∧
      (u * ∑ n ∈ range X, pair a p n).re = shiftMass a X p := by
    by_cases hz : (∑ n ∈ range X, pair a p n) = 0
    · exact ⟨1, norm_one, by simp [shiftMass, hz]⟩
    exact orient (norm_pos_iff.mpr hz)
  choose u hu hdir using h
  let S := initialPrimes H
  let b n := ∑ p ∈ S, u p * starRingEnd ℂ (a (n + p))
  have h₁ : (∑ p ∈ S, shiftMass a X p) ≤ ∑ n ∈ range X, ‖b n‖ := by
    calc
      _ = ∑ n ∈ range X, (a n * b n).re := by
        simp only [← hdir, b, mul_sum, Complex.re_sum]
        rw [sum_comm]
        exact sum_congr rfl fun n _ => sum_congr rfl fun p _ => by rw [pair, mul_left_comm]
      _ ≤ _ := sum_le_sum fun n _ => (Complex.re_le_norm _).trans (by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ha _))
  have h₂ := sum_mul_sq_le_sq_mul_sq (range X) (fun _ => (1 : ℝ)) (fun n => ‖b n‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h₂
  have hn : 0 ≤ ∑ p ∈ S, shiftMass a X p := sum_nonneg fun _ _ => norm_nonneg _
  refine (pow_le_pow_left₀ hn h₁ 2).trans (h₂.trans (mul_le_mul_of_nonneg_left
    ((weighted_energy a u hu X S).trans ?_) (Nat.cast_nonneg X)))
  have h₃ := sum_le_sum (s := S) fun p hp => sum_le_sum (s := S) fun q hq =>
    cross_bound ha X H q p (mem_initial.mp hq) (mem_initial.mp hp)
  refine h₃.trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, S]
  ring

private lemma initial_mono {H K : ℕ} (h : H ≤ K) : initialPrimes H ⊆ initialPrimes K :=
  fun _ hp => mem_initial.mpr ((mem_initial.mp hp).trans_le h)

-- Transfer nonnegative prefix sums to the reciprocal-prime weighting.
private lemma abel_nonneg (F : Nat.Primes → ℝ) (P : ℕ)
    (hf : ∀ H ≤ P, 0 ≤ ∑ p ∈ initialPrimes H, F p) :
    0 ≤ ∑ p ∈ initialPrimes P, (1 / (p : ℝ)) * F p := by
  have haux (K : ℕ) (hK : K ≤ P) :
      0 ≤ ∑ p ∈ initialPrimes K, (1 / (p : ℝ) - 1 / (K : ℝ)) * F p := by
    induction K with
    | zero =>
      have h : initialPrimes 0 = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun p hp => Nat.not_lt_zero _ (mem_initial.mp hp))
      simp [h]
    | succ K ih =>
      by_cases hk : K = 0
      · have h : initialPrimes (K + 1) = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
          have := p.property.pos
          have := mem_initial.mp hp
          omega
        simp [h]
      have he : (∑ p ∈ initialPrimes (K + 1), (1 / (p : ℝ) - 1 / (K : ℝ)) * F p) =
          ∑ p ∈ initialPrimes K, (1 / (p : ℝ) - 1 / (K : ℝ)) * F p := by
        symm
        refine sum_subset (initial_mono (Nat.le_succ _)) fun p hp hp' => ?_
        rw [mem_initial] at hp hp'
        rw [show (p : ℕ) = K by omega, sub_self, zero_mul]
      have hdiff : 0 ≤ 1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) := by
        apply sub_nonneg.mpr
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ K)
      have hs := add_nonneg (ih (by omega)) (mul_nonneg hdiff (hf _ hK))
      rw [← he, mul_sum, ← sum_add_distrib] at hs
      simpa only [← add_mul, sub_add_sub_cancel] using hs
  have h := haux P le_rfl
  rw [show (∑ p ∈ initialPrimes P, (1 / (p : ℝ) - 1 / (P : ℝ)) * F p) =
      (∑ p ∈ initialPrimes P, (1 / (p : ℝ)) * F p) -
        (1 / (P : ℝ)) * ∑ p ∈ initialPrimes P, F p by
          simp only [sub_mul, sum_sub_distrib, mul_sum]] at h
  exact le_trans (mul_nonneg (by positivity) (hf _ le_rfl)) (sub_nonneg.mp h)

private lemma big_prime_sum (C : ℝ) : ∃ P : ℕ, C < ∑ p ∈ initialPrimes P, 1 / (p : ℝ) := by
  by_contra! hn
  refine Nat.Primes.not_summable_one_div (summable_of_sum_le (c := C) (fun _ => by positivity)
    fun s => ?_)
  let K := s.sup (fun p => (p : ℕ))
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)) (hn (K + 1))
  exact fun p hp => mem_initial.mpr (Nat.lt_succ_of_le
    (le_sup (f := fun p : Nat.Primes => (p : ℕ)) hp))

private lemma large_good_set (F : Nat.Primes → ℝ) (hF : ∀ p, 0 ≤ F p) {P K : ℕ} {D C : ℝ}
    (hD : 0 < D) (hP : 2 * (C + ∑ p ∈ initialPrimes K, 1 / (p : ℝ)) <
      ∑ p ∈ initialPrimes P, 1 / (p : ℝ))
    (hm : ∀ H ∈ Icc K P, (∑ p ∈ initialPrimes H, F p) ≤ (initialPrimes H).card * (D / 2)) :
    ∃ s : Finset Nat.Primes, C < (∑ p ∈ s, 1 / (p : ℝ)) ∧
      ∀ p ∈ s, K ≤ (p : ℕ) ∧ (p : ℕ) ≤ P ∧ F p ≤ D := by
  classical
  let G (p : Nat.Primes) := if (p : ℕ) < K then 0 else F p
  let s := (initialPrimes P).filter fun p : Nat.Primes => K ≤ (p : ℕ) ∧ F p ≤ D
  have h (H : ℕ) (hH : H ≤ P) : 0 ≤ ∑ p ∈ initialPrimes H, (D / 2 - G p) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_nonneg]
    by_cases hk : K ≤ H
    · refine le_trans (sum_le_sum fun p _ => ?_) (hm _ (mem_Icc.mpr ⟨hk, hH⟩))
      unfold G
      split
      · exact hF _
      · exact le_rfl
    · have he (p : Nat.Primes) (hp : p ∈ initialPrimes H) : G p = 0 :=
        ite_eq_left ((mem_initial.mp hp).trans (lt_of_not_ge hk))
      rw [sum_eq_zero he]
      positivity
  have ha := abel_nonneg (fun p => D / 2 - G p) P h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sub_nonneg] at ha
  have hu : (∑ p ∈ initialPrimes P, 1 / (p : ℝ)) * D ≤
      (∑ p ∈ initialPrimes P, 1 / (p : ℝ) * G p) + (∑ p ∈ s, 1 / (p : ℝ)) * D +
        (∑ p ∈ initialPrimes K, 1 / (p : ℝ)) * D := by
    have hsmall : (∑ p ∈ (initialPrimes P).filter (fun p : Nat.Primes => (p : ℕ) < K),
        1 / (p : ℝ)) ≤ ∑ p ∈ initialPrimes K, 1 / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (fun p hp => mem_initial.mpr (mem_filter.mp hp).2)
        (fun p _ _ => by positivity)
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right hsmall hD.le) _)
    unfold s
    rw [sum_filter, sum_filter, sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    by_cases h₁ : (p : ℕ) < K
    · simp [h₁, G, not_le.mpr h₁]
    by_cases h₂ : F p ≤ D
    · simp only [G, h₁, h₂, not_lt.mp h₁, and_self, ite_true, ite_false, zero_mul, add_zero]
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) (hF p))
    · simp only [G, h₁, h₂, and_false, ite_false, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h₂) (by positivity)
  refine ⟨s, ?_, fun p hp => ?_⟩
  · apply lt_of_mul_lt_mul_right _ hD.le
    linarith only [ha, hu, mul_lt_mul_of_pos_right hP hD]
  · obtain ⟨hp, h₁, h₂⟩ := mem_filter.mp hp
    exact ⟨h₁, (mem_initial.mp hp).le, h₂⟩

end

private noncomputable def pairsAt (H h : ℕ) : ℝ :=
  ∑ p ∈ initialPrimes H, ∑ q ∈ initialPrimes H, if gap q p = h then 1 else 0

private lemma sum_pairsAt (H : ℕ) (w : ℕ → ℝ) :
    (∑ h ∈ range H, pairsAt H h * w h) =
      ∑ p ∈ initialPrimes H, ∑ q ∈ initialPrimes H, w (gap q p) := by
  simp only [pairsAt, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have hp' := mem_initial.mp hp
  have hq' := mem_initial.mp hq
  have hg : gap q p ∈ range H := mem_range.mpr (by unfold gap; omega)
  rw [sum_ite_eq, ite_eq_left hg]

private lemma pair_average (H X : ℕ) (hH : 0 < H) (w : ℕ → ℝ)
    (hw : ∀ h, 0 ≤ w h) (hb : ∀ h, w h ≤ X) {K η : ℝ} (hK : 0 < K) (hη : 0 < η)
    (hs : (H : ℝ) * (∑ h ∈ range H, pairsAt H h ^ 2) ≤ K * (initialPrimes H).card ^ 4)
    (ha : ∑ h ∈ range H, w h ≤ η ^ 2 / K * H * X) :
    (∑ p ∈ initialPrimes H, ∑ q ∈ initialPrimes H, w (gap q p)) ≤
      η * (initialPrimes H).card ^ 2 * X := by
  rw [← sum_pairsAt]
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have hsum : (∑ h ∈ range H, w h ^ 2) ≤ (η ^ 2 / K * H * X) * X := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
    rw [sum_mul]
    exact sum_le_sum fun h _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hb _) (hw _)
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have hS := (le_div_iff₀ hH').mpr ((mul_comm _ _).le.trans hs)
  refine (mul_le_mul hS hsum (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

private lemma prefix_shift_bound (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (H X : ℕ) (hH : 0 < H) {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hs : (H : ℝ) * (∑ h ∈ range H, pairsAt H h ^ 2) ≤ K * (initialPrimes H).card ^ 4)
    (hm : ∑ h ∈ range H, shiftMass a X h ≤ (δ ^ 2 / 8) ^ 2 / K * H * X)
    (hX : 2 * (H : ℝ) ≤ δ ^ 2 / 8 * X) :
    (∑ p ∈ initialPrimes H, shiftMass a X p) ≤ (initialPrimes H).card * (δ * X / 2) := by
  have hu := pair_average H X hH (shiftMass a X) (fun _ => norm_nonneg _)
    (shift_mass_le ha X) hK (show 0 < δ ^ 2 / 8 by positivity) hs hm
  refine le_of_sq_le_sq ((shift_bessel a ha X H).trans ?_) (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add hu (mul_le_mul_of_nonneg_left hX
    (sq_nonneg ((initialPrimes H).card : ℝ)))) (Nat.cast_nonneg X)).trans ?_
  exact le_of_eq (by ring)

noncomputable section

private def divWeight (H h : ℕ) (u : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 H, if d ∣ h then (d : ℝ) ^ u else 0

private def threeHalves : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))

private lemma partial_threeHalves (s : Finset ℕ) :
    (∑ n ∈ s, (n : ℝ) ^ (-(3 / 2 : ℝ))) ≤ threeHalves :=
  (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).sum_le_tsum s
    (fun n _ => by positivity)

private lemma threeHalves_nonneg : 0 ≤ threeHalves := by
  simpa only [sum_empty] using partial_threeHalves ∅

private lemma weight_square (H h : ℕ) :
    divWeight H h (-1) ^ 2 ≤ threeHalves * divWeight H h (-(1 / 2)) := by
  let s := (Icc 1 H).filter (fun d => d ∣ h)
  have he (u : ℝ) : divWeight H h u = ∑ d ∈ s, (d : ℝ) ^ u := by
    rw [divWeight, ← sum_filter]
  let f (d : ℕ) := (d : ℝ) ^ (-(3 / 4 : ℝ))
  let g (d : ℕ) := (d : ℝ) ^ (-(1 / 4 : ℝ))
  have hm (d : ℕ) (hd : d ∈ s) : f d * g d = (d : ℝ) ^ (-1 : ℝ) := by
    have hd₀ : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
    unfold f g
    rw [← Real.rpow_add hd₀]
    norm_num
  have hf (d : ℕ) : f d ^ 2 = (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
    unfold f
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hg (d : ℕ) : g d ^ 2 = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold g
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hc := sum_mul_sq_le_sq_mul_sq s f g
  rw [sum_congr rfl hm] at hc
  simp only [hf, hg] at hc
  rw [he, he]
  exact hc.trans (mul_le_mul_of_nonneg_right (partial_threeHalves s)
    (sum_nonneg fun _ _ => by positivity))

private lemma weight_mean (H : ℕ) :
    (∑ h ∈ Icc 1 H, divWeight H h (-(1 / 2))) ≤ H * threeHalves := by
  unfold divWeight
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (partial_threeHalves (Icc 1 H)) (Nat.cast_nonneg H))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd₀ : 0 < d := (mem_Icc.mp hd).1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd₀
  have he : (d : ℝ) ^ (-(3 / 2 : ℝ)) = (d : ℝ) ^ (-(1 / 2 : ℝ)) / d := by
    rw [← Real.rpow_sub_one hd'.ne']
    norm_num
  rw [sum_over_dvd (fun _ => (d : ℝ) ^ (-(1 / 2 : ℝ))) hd₀, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, he, ← mul_div_assoc, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right
    ((le_div_iff₀ hd').mpr (by exact_mod_cast Nat.div_mul_le_self H d)) (by positivity)

private lemma weight_mean_square (H : ℕ) :
    (∑ h ∈ Icc 1 H, divWeight H h (-1) ^ 2) ≤ H * threeHalves ^ 2 := by
  refine (sum_le_sum fun h _ => weight_square H h).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (weight_mean H) threeHalves_nonneg).trans (le_of_eq (by ring))

private lemma pairs_zero (H : ℕ) : pairsAt H 0 = (initialPrimes H).card := by
  have he (q p : Nat.Primes) : gap q p = 0 ↔ q = p := by
    rw [← Nat.Primes.coe_nat_inj]
    unfold gap
    omega
  unfold pairsAt
  simp only [he, sum_ite_eq', sum_boole]
  simp

private lemma pairs_one {H : ℕ} (hH : 3 < H) : 1 ≤ pairsAt H 1 := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let q : Nat.Primes := ⟨3, Nat.prime_three⟩
  have hp : p ∈ initialPrimes H := mem_initial.mpr (lt_trans (by decide : 2 < 3) hH)
  have hq : q ∈ initialPrimes H := mem_initial.mpr hH
  let f (u v : Nat.Primes) := if gap v u = 1 then (1 : ℝ) else 0
  have hf (u v : Nat.Primes) : 0 ≤ f u v := by unfold f; split <;> simp
  have he : f p q = 1 := ite_eq_left (by decide)
  exact he.ge.trans ((single_le_sum (f := f p) (fun v _ => hf _ _) hq).trans
    (single_le_sum (f := fun u => ∑ v ∈ initialPrimes H, f u v)
      (fun u _ => sum_nonneg (fun v _ => hf u v)) hp))

private lemma weight_one {H : ℕ} (hH : 3 < H) : divWeight H 1 (-1) = 1 := by
  have he : (Icc 1 H).filter (fun d => d ∣ 1) = {1} := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.dvd_one, mem_singleton]
    omega
  rw [divWeight, ← sum_filter, he, sum_singleton, Nat.cast_one, Real.one_rpow]

private lemma energy_of_pair_bound {H : ℕ} (hH : 3 < H) {K : ℝ}
    (h : ∀ j ∈ Icc 1 H, (H : ℝ) * pairsAt H j ≤ K * (initialPrimes H).card ^ 2 *
      divWeight H j (-1)) :
    (H : ℝ) * (∑ j ∈ range H, pairsAt H j ^ 2) ≤
      (K + K ^ 2 * threeHalves ^ 2) * (initialPrimes H).card ^ 4 := by
  let M : ℝ := (initialPrimes H).card
  have hp : 0 < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hdiag : (H : ℝ) * pairsAt H 0 ^ 2 ≤ K * M ^ 4 := by
    have h₁ := h 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [weight_one hH, mul_one] at h₁
    have hle : (H : ℝ) ≤ K * M ^ 2 := (le_mul_of_one_le_right hp.le (pairs_one hH)).trans h₁
    rw [pairs_zero]
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg M)).trans (le_of_eq (by ring))
  have h₁ : (H : ℝ) * (∑ j ∈ Icc 1 H, pairsAt H j ^ 2) ≤ K ^ 2 * threeHalves ^ 2 * M ^ 4 := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc, mul_sum]
    calc
      _ ≤ ∑ j ∈ Icc 1 H, (K * M ^ 2) ^ 2 * divWeight H j (-1) ^ 2 := by
        refine sum_le_sum fun j hj => ?_
        rw [← sq, ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg hp.le (sum_nonneg fun _ _ =>
          sum_nonneg fun _ _ => by split <;> simp)) (h j hj) _
      _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (weight_mean_square H) (sq_nonneg _)).trans
          (le_of_eq (by ring))
  have hs : range H ⊆ insert 0 (Icc 1 H) := by
    intro n hn
    simp only [mem_range] at hn
    simp only [mem_insert, mem_Icc]
    omega
  refine (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
    (fun j _ _ => sq_nonneg (pairsAt H j))) hp.le).trans ?_
  rw [sum_insert (by simp), mul_add, add_mul]
  exact add_le_add hdiag h₁

end

noncomputable section

section PairSieve

open MathlibExt.SelbergSieve

private def roots (j d : ℕ) := (range d).filter fun a => d ∣ a * (a + j)

private lemma mem_roots {j d a : ℕ} : a ∈ roots j d ↔ a < d ∧ d ∣ a * (a + j) := by
  simp only [roots, mem_filter, mem_range]

private lemma root_zero (j : ℕ) {d : ℕ} (hd : 0 < d) : 0 ∈ roots j d := by
  simp [mem_roots, hd]

private lemma roots_congr (j : ℕ) {a b d : ℕ} (h : a ≡ b [MOD d]) :
    d ∣ a * (a + j) ↔ d ∣ b * (b + j) :=
  (h.mul (h.add_right j)).dvd_iff (dvd_refl d)

private lemma roots_mul (j : ℕ) {d e : ℕ} (h : d.Coprime e) (hd : 0 < d) (he : 0 < e) :
    (roots j (d * e)).card = (roots j d).card * (roots j e).card := by
  rw [← card_product]
  refine card_bij' (fun n _ => (n % d, n % e))
    (fun x _ => (Nat.chineseRemainder h x.1 x.2).val) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨-, hx⟩ := mem_roots.mp hn
    refine mem_product.mpr ⟨mem_roots.mpr ⟨Nat.mod_lt n hd, ?_⟩,
      mem_roots.mpr ⟨Nat.mod_lt n he, ?_⟩⟩
    · exact (roots_congr j (Nat.mod_modEq n d)).mpr (dvd_of_mul_right_dvd hx)
    · exact (roots_congr j (Nat.mod_modEq n e)).mpr (dvd_of_mul_left_dvd hx)
  · rintro ⟨a,b⟩ hx
    obtain ⟨ha, hb⟩ := mem_product.mp hx
    have hcrt := (Nat.chineseRemainder h a b).property
    exact mem_roots.mpr ⟨Nat.chineseRemainder_lt_mul h a b hd.ne' he.ne',
      h.mul_dvd_of_dvd_of_dvd ((roots_congr j hcrt.1).mpr (mem_roots.mp ha).2)
        ((roots_congr j hcrt.2).mpr (mem_roots.mp hb).2)⟩
  · intro a ha
    exact ((Nat.chineseRemainder_modEq_unique h (Nat.mod_modEq a d).symm
      (Nat.mod_modEq a e).symm).eq_of_lt_of_lt (mem_roots.mp ha).1
        (Nat.chineseRemainder_lt_mul h _ _ hd.ne' he.ne')).symm
  · rintro ⟨a,b⟩ hx
    obtain ⟨ha, hb⟩ := mem_product.mp hx
    obtain ⟨h₁, h₂⟩ := (Nat.chineseRemainder h a b).property
    exact Prod.ext (Eq.trans h₁ (Nat.mod_eq_of_lt (mem_roots.mp ha).1))
      (Eq.trans h₂ (Nat.mod_eq_of_lt (mem_roots.mp hb).1))

private lemma roots_prime (j : ℕ) {p : ℕ} (hp : p.Prime) :
    (roots j p).card = if p ∣ j then 1 else 2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let a := (-(j : ZMod p)).val
  have ha : a < p := ZMod.val_lt _
  have he (n : ℕ) (hn : n < p) : p ∣ n + j ↔ n = a := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_eq_zero_iff_eq_neg]
    exact ⟨fun h => by rw [← ZMod.val_natCast_of_lt hn, h],
      fun h => by rw [h]; exact ZMod.natCast_zmod_val _⟩
  have hzero : p ∣ j ↔ 0 = a := by simpa using he 0 hp.pos
  have hset : roots j p = {0, a} := by
    ext n
    rw [mem_roots, mem_insert, mem_singleton, hp.dvd_mul]
    by_cases hn : n < p
    · have hz : p ∣ n ↔ n = 0 := ⟨fun h =>
        Nat.eq_zero_of_dvd_of_lt h hn, fun h => by simp [h]⟩
      rw [he n hn, hz, and_iff_right hn]
    · have := hp.pos
      omega
  simp only [hset, hzero]
  split
  · rename_i h; simp [← h]
  · rename_i h; simp [h]

private def density (j : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => ((roots j d).card : ℝ) / d, by simp⟩

private lemma density_apply (j d : ℕ) : density j d = ((roots j d).card : ℝ) / d := rfl

private lemma density_mult (j : ℕ) : (density j).IsMultiplicative := by
  constructor
  · simp [density_apply, roots]
  · intro d e h
    by_cases hd : d = 0
    · simp [hd]
    by_cases he : e = 0
    · simp [he]
    simp only [density_apply, roots_mul j h (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero he),
      Nat.cast_mul, div_mul_div_comm]

private def sievePrimes (R : ℕ) := (Icc 3 R).filter Nat.Prime

private def modulus (R : ℕ) := ∏ p ∈ sievePrimes R, p

private lemma mem_sievePrimes {R p : ℕ} : p ∈ sievePrimes R ↔ (3 ≤ p ∧ p ≤ R) ∧ p.Prime := by
  simp only [sievePrimes, mem_filter, mem_Icc]

private lemma modulus_sqfree (R : ℕ) : Squarefree (modulus R) := by
  refine squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (mem_sievePrimes.mp hp).2 (mem_sievePrimes.mp hq).2).mpr hpq)
  · exact fun p hp => (mem_sievePrimes.mp hp).2.prime.squarefree

private lemma modulus_factors (R : ℕ) : (modulus R).primeFactors = sievePrimes R :=
  Nat.primeFactors_prod fun _ hp => (mem_sievePrimes.mp hp).2

private lemma dvd_modulus {R p : ℕ} (hp : p.Prime) (hd : p ∣ modulus R) :
    3 ≤ p ∧ p ≤ R := by
  have h := Nat.mem_primeFactors.mpr ⟨hp, hd, (modulus_sqfree R).ne_zero⟩
  rw [modulus_factors] at h
  exact (mem_sievePrimes.mp h).1

private def pairSieve (X R j : ℕ) : BoundingSieve where
  support := (range X).image (fun n => n * (n + j))
  prodPrimes := modulus R
  prodPrimes_squarefree := modulus_sqfree R
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := X
  nu := density j
  nu_mult := density_mult j
  nu_pos_of_prime p hp _ := div_pos (by exact_mod_cast card_pos.mpr ⟨0, root_zero j hp.pos⟩)
    (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime p hp hd := by
    rw [density_apply, roots_prime j hp, div_lt_one (by exact_mod_cast hp.pos : 0 < (p : ℝ))]
    have h := (dvd_modulus hp hd).1
    split <;> exact_mod_cast (by omega)

private lemma quadratic_inj (j : ℕ) : Function.Injective fun n : ℕ => n * (n + j) := by
  have h : StrictMono (fun n : ℕ => n * (n + j)) := by
    intro a b hab
    dsimp
    nlinarith
  exact h.injective

private lemma periodic_count {g : ℕ → ℝ} {d : ℕ} (hd : 0 < d) (h : ∀ n, g (d + n) = g n)
    (h₀ : ∀ n, 0 ≤ g n) (h₁ : ∀ n, g n ≤ 1) (X : ℕ) :
    |(∑ n ∈ range X, g n) - (∑ n ∈ range d, g n) / d * X| ≤ d := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hb (m : ℕ) : (∑ n ∈ range m, g n) ≤ m := by
    simpa using sum_le_sum (s := range m) fun n _ => h₁ n
  have hn (m : ℕ) : 0 ≤ ∑ n ∈ range m, g n := sum_nonneg fun n _ => h₀ n
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    rcases le_or_gt d X with hle | hlt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [sum_range_add, Nat.cast_add, mul_add, div_mul_cancel₀ _ hd'.ne']
      simp only [h, add_sub_add_left_eq_sub]
      exact ih k (by omega)
    · have hle : (X : ℝ) ≤ d := by exact_mod_cast hlt.le
      have hu := mul_le_of_le_one_left (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
        ((div_le_one hd').mpr (hb d))
      have hp := mul_nonneg (div_nonneg (hn d) hd'.le) (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
      rw [abs_le]
      constructor <;> linarith only [hu, hp, hle, hb X, hn X]

private lemma pair_remainder (X R j d : ℕ) (hd : d ∣ (pairSieve X R j).prodPrimes) :
    |(pairSieve X R j).rem d| ≤ d := by
  have hd₀ : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (modulus_sqfree R).ne_zero hd)
  let g (n : ℕ) : ℝ := if d ∣ n * (n + j) then 1 else 0
  have he (n : ℕ) : g (d + n) = g n := by
    have hm : d + n ≡ n [MOD d] := by simp [Nat.ModEq]
    simp only [g, roots_congr j hm]
  have hn (n : ℕ) : 0 ≤ g n := by unfold g; split <;> simp
  have hb (n : ℕ) : g n ≤ 1 := by unfold g; split <;> simp
  have hsum : (∑ n ∈ range d, g n) = (roots j d).card := by simp [g, roots, sum_boole]
  have hu := periodic_count hd₀ he hn hb X
  rw [hsum] at hu
  rw [BoundingSieve.rem, BoundingSieve.multSum]
  change |(∑ n ∈ (range X).image (fun n => n * (n + j)), if d ∣ n then (1 : ℝ) else 0) -
    density j d * X| ≤ d
  rw [sum_image (quadratic_inj j).injOn]
  exact hu

private lemma pair_sifted (X R j : ℕ) (hR : 1 ≤ R) :
    (pairSieve X R j).siftedSum ≤ (X : ℝ) / levelSum (pairSieve X R j) R + (R : ℝ) ^ 12 := by
  let s := pairSieve X R j
  have hg (d : ℕ) (hd : d ∣ s.prodPrimes) : 1 ≤ (d : ℝ) * s.nu d := by
    have hd₀ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (modulus_sqfree R).ne_zero hd)
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd₀.ne'
    change 1 ≤ (d : ℝ) * density j d
    rw [density_apply, mul_div_cancel₀ _ hd']
    exact_mod_cast card_pos.mpr ⟨0, root_zero j hd₀⟩
  have hem := BoundingSieve.upperMoebius_lambdaSquared (levelWeights s R) (levelWeights_one s R hR)
  have hm := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius (s := s) _ hem
  rw [levelWeights_mainSum s R hR] at hm
  refine hm.trans (add_le_add ?_ (levelWeights_errSum_le s R hR hg (pair_remainder X R j)))
  change (X : ℝ) * (1 / levelSum s R) ≤ (X : ℝ) / levelSum s R
  rw [mul_comm, one_div_mul_eq_div]

private def forwardPairs (X j : ℕ) : ℝ :=
  ∑ p ∈ initialPrimes X, ∑ q ∈ initialPrimes X,
    if (q : ℕ) = p + j then (1 : ℝ) else 0

private lemma pairsAt_le (X j : ℕ) : pairsAt X j ≤ 2 * forwardPairs X j := by
  let F (p q : Nat.Primes) : ℝ := if (q : ℕ) = p + j then 1 else 0
  have h (p q : Nat.Primes) : (if gap q p = j then (1 : ℝ) else 0) ≤ F p q + F q p := by
    unfold F gap
    split_ifs <;> norm_num1
    omega
  refine (sum_le_sum fun p _ => sum_le_sum fun q _ => h p q).trans ?_
  simp only [sum_add_distrib]
  rw [two_mul]
  exact le_of_eq (congrArg (fun y => forwardPairs X j + y) sum_comm)

private lemma forwardPairs_le (X R j : ℕ) :
    forwardPairs X j ≤ R + 1 + (pairSieve X R j).siftedSum := by
  let S (p : ℕ) : ℝ := if Nat.Coprime (modulus R) (p * (p + j)) then 1 else 0
  let T (p : ℕ) : ℝ := if p ≤ R then 1 else 0
  have he : (pairSieve X R j).siftedSum = ∑ n ∈ range X, S n := by
    change (∑ n ∈ (range X).image (fun n => n * (n + j)),
      if Nat.Coprime (modulus R) n then (1 : ℝ) else 0) = _
    rw [sum_image (quadratic_inj j).injOn]
  have hs (p : ℕ) : 0 ≤ S p := by unfold S; split <;> simp
  have ht (p : ℕ) : 0 ≤ T p := by unfold T; split <;> simp
  have h (p : Nat.Primes) : (∑ q ∈ initialPrimes X, if (q : ℕ) = p + j then (1 : ℝ) else 0) ≤
      T p + S p := by
    by_cases heq : ∃ q ∈ initialPrimes X, (q : ℕ) = p + j
    · obtain ⟨q, hq, heq⟩ := heq
      rw [sum_eq_single_of_mem q hq, ite_eq_left heq]
      · by_cases hp : (p : ℕ) ≤ R
        · simpa only [T, ite_eq_left hp] using le_add_of_nonneg_right (a := (1 : ℝ)) (hs p)
        have hc : Nat.Coprime (modulus R) (p * (p + j)) := by
          apply Nat.coprime_of_dvd
          intro r hr hrR hrp
          have hR := (dvd_modulus hr hrR).2
          rw [← heq] at hrp
          rcases hr.dvd_mul.mp hrp with hd | hd
          · have := (Nat.prime_dvd_prime_iff_eq hr p.property).mp hd; omega
          · have := (Nat.prime_dvd_prime_iff_eq hr q.property).mp hd; omega
        unfold T S
        rw [ite_eq_right hp, ite_eq_left hc, zero_add]
      · exact fun r _ hn => ite_eq_right fun e =>
          hn (Nat.Primes.coe_nat_injective (e.trans heq.symm))
    · rw [sum_eq_zero (fun q hq => ite_eq_right fun e => heq ⟨q, hq, e⟩)]
      exact add_nonneg (ht _) (hs _)
  have hsub : (initialPrimes X).image (fun p : Nat.Primes => (p : ℕ)) ⊆ range X := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (mem_initial.mp hp)
  have hu : (∑ n ∈ range X, T n) ≤ (R : ℝ) + 1 := by
    have hsub' : (range X).filter (fun n => n ≤ R) ⊆ range (R + 1) := fun n hn =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hn).2)
    unfold T
    rw [sum_boole]
    exact_mod_cast (card_le_card hsub').trans (card_range _).le
  refine (sum_le_sum fun p _ => h p).trans ?_
  rw [he, sum_add_distrib]
  have hi : Set.InjOn (fun p : Nat.Primes => (p : ℕ)) (↑(initialPrimes X)) :=
    Nat.Primes.coe_nat_injective.injOn
  refine add_le_add (le_trans ?_ hu) ?_
  · have h' := sum_le_sum_of_subset_of_nonneg (f := T) hsub (fun n _ _ => ht n)
    rw [sum_image hi] at h'
    exact h'
  · have h' := sum_le_sum_of_subset_of_nonneg (f := S) hsub (fun n _ _ => hs n)
    rw [sum_image hi] at h'
    exact h'

private lemma pair_count_bound (X R j : ℕ) (hR : 1 ≤ R) :
    pairsAt X j ≤ 2 * (R + 1 + (X : ℝ) / levelSum (pairSieve X R j) R + (R : ℝ) ^ 12) := by
  rw [add_assoc ((R : ℝ) + 1)]
  exact (pairsAt_le X j).trans (mul_le_mul_of_nonneg_left
    ((forwardPairs_le X R j).trans (add_le_add_right (pair_sifted X R j hR) _)) (by norm_num))

private def allowed (Y u : ℕ) := (Icc 1 Y).filter (fun n => n.Coprime u)

private lemma mem_allowed {Y u n : ℕ} : n ∈ allowed Y u ↔ (1 ≤ n ∧ n ≤ Y) ∧ n.Coprime u := by
  simp only [allowed, mem_filter, mem_Icc]

private lemma allowed_div {Y u n d : ℕ} (hd : d ∣ n) (hn : n ∈ allowed Y u) :
    n / d ∈ allowed Y u := by
  obtain ⟨⟨hn₀, hny⟩, hc⟩ := mem_allowed.mp hn
  have hd₀ := Nat.pos_of_dvd_of_pos hd hn₀
  exact mem_allowed.mpr ⟨⟨Nat.div_pos (Nat.le_of_dvd hn₀ hd) hd₀,
    (Nat.div_le_self _ _).trans hny⟩, hc.coprime_dvd_left (Nat.div_dvd_of_dvd hd)⟩

private def pairFiber (Y u v : ℕ) (S : Finset ℕ) :=
  (allowed Y u ×ˢ allowed Y v).filter fun x => (x.1 * x.2).primeFactors = S

private def invPair (x : ℕ × ℕ) : ℝ := 1 / ((x.1 : ℝ) * x.2)

private lemma invPair_nonneg (x : ℕ × ℕ) : 0 ≤ invPair x := by unfold invPair; positivity

private def fiberMass (Y u v : ℕ) (S : Finset ℕ) := ∑ x ∈ pairFiber Y u v S, invPair x

private lemma factor_choice {n p : ℕ} (hp : p.Prime) (hn : 0 < n) {S : Finset ℕ}
    (hS : p ∉ S) (he : (p * n).primeFactors = insert p S) :
    n.primeFactors = S ∨ n.primeFactors = insert p S := by
  rw [Nat.primeFactors_mul hp.ne_zero hn.ne', hp.primeFactors, singleton_union] at he
  by_cases h : p ∈ n.primeFactors
  · right
    rwa [insert_eq_of_mem h] at he
  · left
    simpa only [erase_insert h, erase_insert hS] using congrArg (fun s => erase s p) he

private lemma fiber_divide (Y u v : ℕ) (S : Finset ℕ) {p : ℕ} (hp : p.Prime) (hS : p ∉ S) :
    (p : ℝ) * (∑ x ∈ (pairFiber Y u v (insert p S)).filter (fun x => p ∣ x.1), invPair x) ≤
      fiberMass Y u v S + fiberMass Y u v (insert p S) := by
  let A := pairFiber Y u v S
  let B := pairFiber Y u v (insert p S)
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun x h₁ h₂ => hS ?_
    rw [← (mem_filter.mp h₁).2, (mem_filter.mp h₂).2]
    exact mem_insert_self _ _
  unfold fiberMass
  rw [← sum_union hd, mul_sum]
  let d (x : ℕ × ℕ) := (x.1 / p, x.2)
  refine sum_le_sum_of_injOn d ?_ ?_ ?_ (fun _ _ _ => invPair_nonneg _)
  · intro x hx y hy h
    exact Prod.ext ((Nat.mul_div_cancel' (mem_filter.mp hx).2).symm.trans
      ((congrArg (fun t : ℕ × ℕ => p * t.1) h).trans
        (Nat.mul_div_cancel' (mem_filter.mp hy).2)))
      (show (d x).2 = (d y).2 from congrArg Prod.snd h)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hx, hpx⟩ := mem_filter.mp hx
    obtain ⟨hmem, he⟩ := mem_filter.mp hx
    obtain ⟨ha, hb⟩ := mem_product.mp hmem
    have ha' := allowed_div hpx ha
    have hm : d x ∈ allowed Y u ×ˢ allowed Y v := mem_product.mpr ⟨ha', hb⟩
    have hn : 0 < x.1 / p * x.2 := Nat.mul_pos (mem_allowed.mp ha').1.1 (mem_allowed.mp hb).1.1
    have hf : (p * (x.1 / p * x.2)).primeFactors = insert p S := by
      rw [← mul_assoc, Nat.mul_div_cancel' hpx, he]
    rcases factor_choice hp hn hS hf with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm, h⟩)
  · intro x hx
    have hpx := (mem_filter.mp hx).2
    have h₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    change (p : ℝ) * (1 / ((x.1 : ℝ) * x.2)) ≤ 1 / (↑(x.1 / p) * (x.2 : ℝ))
    have he : (x.1 : ℝ) * x.2 = p * (((x.1 / p : ℕ) : ℝ) * x.2) := by
      rw [← mul_assoc, ← Nat.cast_mul p (x.1 / p), Nat.mul_div_cancel' hpx]
    rw [he, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ h₀, one_mul, one_div]

private lemma fiber_flip {Y u v : ℕ} {S : Finset ℕ} {x : ℕ × ℕ} :
    x.swap ∈ pairFiber Y v u S ↔ x ∈ pairFiber Y u v S := by
  simp only [pairFiber, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap,
    Nat.mul_comm x.2]
  tauto

private lemma invPair_flip (x : ℕ × ℕ) : invPair x = invPair x.swap := by
  simp [invPair, mul_comm]

private lemma fiberMass_flip (Y u v : ℕ) (S : Finset ℕ) :
    fiberMass Y u v S = fiberMass Y v u S := by
  refine sum_bij' (fun x _ => x.swap) (fun x _ => x.swap) (fun x hx => fiber_flip.mpr hx)
    (fun x hx => fiber_flip.mpr hx) (fun _ _ => rfl) (fun _ _ => rfl) fun x _ => invPair_flip x

-- Removing one prime leaves either the same support or the support without that prime.
-- When the prime divides j, only the first coordinate can contribute.
private lemma fiber_step (Y j : ℕ) (S : Finset ℕ) {p : ℕ} (hp : p.Prime) (hS : p ∉ S) :
    (p : ℝ) * fiberMass Y 2 (2 * j) (insert p S) ≤
      (roots j p).card * (fiberMass Y 2 (2 * j) S + fiberMass Y 2 (2 * j) (insert p S)) := by
  let F := pairFiber Y 2 (2 * j) (insert p S)
  let A := F.filter (fun x => p ∣ x.1)
  let B := F.filter (fun x => p ∣ x.2)
  have hu : F = A ∪ B := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset (filter_subset _ _) (filter_subset _ _))
    have hd : p ∣ x.1 * x.2 := Nat.dvd_of_mem_primeFactors (by
      rw [(mem_filter.mp hx).2]; exact mem_insert_self _ _)
    rcases hp.dvd_mul.mp hd with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  have h₁ : fiberMass Y 2 (2 * j) (insert p S) ≤ (∑ x ∈ A, invPair x) + ∑ x ∈ B, invPair x := by
    change (∑ x ∈ F, invPair x) ≤ _
    rw [hu, ← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => invPair_nonneg _)
  have hl := fiber_divide Y 2 (2 * j) S hp hS
  have he : (∑ x ∈ B, invPair x) =
      ∑ x ∈ (pairFiber Y (2 * j) 2 (insert p S)).filter (fun x => p ∣ x.1), invPair x := by
    refine sum_bij' (fun x _ => x.swap) (fun x _ => x.swap) ?_ ?_ (fun _ _ => rfl)
      (fun _ _ => rfl) fun x _ => invPair_flip x
    · exact fun _ hx => mem_filter.mpr ⟨fiber_flip.mpr (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    · exact fun _ hx => mem_filter.mpr ⟨fiber_flip.mpr (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  rw [roots_prime j hp]
  refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans ?_
  rw [mul_add]
  split
  · rename_i hj
    have hb : B = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨hF, hpx⟩ := mem_filter.mp hx
      have hc := (mem_allowed.mp (mem_product.mp (mem_filter.mp hF).1).2).2
      exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hpx) (dvd_mul_of_dvd_right hj 2)
    rw [hb, sum_empty, mul_zero, add_zero, Nat.cast_one, one_mul]
    exact hl
  · rw [he, Nat.cast_ofNat, two_mul (fiberMass Y 2 (2 * j) S + _)]
    have hr := fiber_divide Y (2 * j) 2 S hp hS
    rw [fiberMass_flip Y (2 * j) 2 S, fiberMass_flip Y (2 * j) 2 (insert p S)] at hr
    exact add_le_add hl hr

private lemma fiber_empty (Y j : ℕ) : fiberMass Y 2 (2 * j) ∅ ≤ 1 := by
  have hs : pairFiber Y 2 (2 * j) ∅ ⊆ {(1,1)} := by
    rintro ⟨a,b⟩ hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    have ha₀ : 0 < a := (mem_allowed.mp ha).1.1
    have hb₀ : 0 < b := (mem_allowed.mp hb).1.1
    have h := (Nat.primeFactors_eq_empty.mp he).resolve_left (Nat.mul_pos ha₀ hb₀).ne'
    have h₁ : a ≤ 1 := (Nat.le_mul_of_pos_right a hb₀).trans h.le
    have h₂ : b ≤ 1 := (Nat.le_mul_of_pos_left b ha₀).trans h.le
    exact mem_singleton.mpr (Prod.ext (le_antisymm h₁ ha₀) (le_antisymm h₂ hb₀))
  exact (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => invPair_nonneg x)).trans (by
    simp [invPair])

private lemma fiber_upper (Y j R : ℕ) (S : Finset ℕ) (h : S ⊆ sievePrimes R) :
    fiberMass Y 2 (2 * j) S ≤ ∏ p ∈ S, density j p * (1 - density j p)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using fiber_empty Y j
  | @insert p S hp ih =>
    have hmem := h (mem_insert_self _ _)
    have hprime := (mem_sievePrimes.mp hmem).2
    have hd : p ∣ modulus R := dvd_prod_of_mem (fun n => n) hmem
    have hnu : 0 < density j p := (pairSieve Y R j).nu_pos_of_prime p hprime hd
    have hnu' : density j p < 1 := (pairSieve Y R j).nu_lt_one_of_prime p hprime hd
    have hpos : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    have hstep : fiberMass Y 2 (2 * j) (insert p S) ≤ density j p *
        (fiberMass Y 2 (2 * j) S + fiberMass Y 2 (2 * j) (insert p S)) := by
      rw [density_apply, div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
      exact fiber_step Y j S hprime hp
    rw [prod_insert hp, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hnu')]
    refine le_trans ?_
      (mul_le_mul_of_nonneg_left (ih (fun _ ha => h (mem_insert_of_mem ha))) hnu.le)
    linarith only [hstep]

private def harmonicPart (Y u : ℕ) := ∑ n ∈ allowed Y u, 1 / (n : ℝ)

private def kernel (x : ℕ × ℕ) := ∏ p ∈ (x.1 * x.2).primeFactors, p

private lemma kernel_in_level {Y j : ℕ} (X : ℕ) {x : ℕ × ℕ}
    (hx : x ∈ allowed Y 2 ×ˢ allowed Y (2 * j)) :
    kernel x ∈ levelSet (pairSieve X (Y ^ 2) j) (Y ^ 2) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  obtain ⟨⟨ha₀, haY⟩, hac⟩ := mem_allowed.mp ha
  obtain ⟨⟨hb₀, hbY⟩, hbc⟩ := mem_allowed.mp hb
  have hpos := Nat.mul_pos ha₀ hb₀
  have hk : x.1 * x.2 ≤ Y ^ 2 := by rw [sq]; exact Nat.mul_le_mul haY hbY
  have ht : (x.1 * x.2).primeFactors ⊆ sievePrimes (Y ^ 2) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    have hc : (x.1 * x.2).Coprime 2 :=
      Nat.coprime_mul_iff_left.mpr ⟨hac, (Nat.coprime_mul_iff_right.mp hbc).1⟩
    have hne : p ≠ 2 := fun he => Nat.prime_two.coprime_iff_not_dvd.mp hc.symm (he ▸ hdiv)
    have h₁ := hprime.two_le
    exact mem_sievePrimes.mpr ⟨⟨by omega, (Nat.le_of_dvd hpos hdiv).trans hk⟩,hprime⟩
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨prod_dvd_prod_of_subset _ _ (fun n => n) ht, (modulus_sqfree _).ne_zero⟩,
    (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd _)).trans hk⟩

private lemma level_harmonic (Y j X : ℕ) :
    harmonicPart Y 2 * harmonicPart Y (2 * j) ≤ levelSum (pairSieve X (Y ^ 2) j) (Y ^ 2) := by
  let s := pairSieve X (Y ^ 2) j
  let B := allowed Y 2 ×ˢ allowed Y (2 * j)
  have he : harmonicPart Y 2 * harmonicPart Y (2 * j) = ∑ x ∈ B, invPair x := by
    unfold harmonicPart B invPair
    rw [sum_mul_sum, sum_product]
    simp only [one_div, mul_inv]
  rw [he, ← sum_fiberwise_of_maps_to (g := kernel) (s := B) (fun _ hx => kernel_in_level X hx)]
  refine sum_le_sum fun d hd => ?_
  have hd₁ : d ∣ modulus (Y ^ 2) := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  have hs : d.primeFactors ⊆ sievePrimes (Y ^ 2) := by
    intro p hp
    have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans hd₁, (modulus_sqfree _).ne_zero⟩
    rwa [modulus_factors] at hmem
  have hsub : B.filter (fun x => kernel x = d) ⊆ pairFiber Y 2 (2 * j) d.primeFactors := by
    intro x hx
    obtain ⟨hx', heq⟩ := mem_filter.mp hx
    rw [← heq]
    refine mem_filter.mpr ⟨hx', ?_⟩
    exact (Nat.primeFactors_prod (s := (x.1 * x.2).primeFactors)
      (fun _ hp => Nat.prime_of_mem_primeFactors hp)).symm
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => invPair_nonneg x)).trans
    ((fiber_upper Y j (Y ^ 2) _ hs).trans ?_)
  rw [prod_mul_distrib, BoundingSieve.selbergTerms_apply]
  have hh : (∏ p ∈ d.primeFactors, s.nu p) = s.nu d := BoundingSieve.prod_primeFactors_nu hd₁
  change (∏ p ∈ d.primeFactors, s.nu p) * _ ≤ s.nu d * _
  rw [hh]
  exact le_rfl

private lemma harmonic_nonneg (Y u : ℕ) : 0 ≤ harmonicPart Y u :=
  sum_nonneg fun _ _ => by positivity

private lemma harmonic_remove (Y u : ℕ) {p : ℕ} (hp : p.Prime) :
    (1 - 1 / (p : ℝ)) * harmonicPart Y u ≤ harmonicPart Y (p * u) := by
  let T := (allowed Y u).filter fun n => p ∣ n
  have he : (allowed Y u).filter (fun n => ¬p ∣ n) = allowed Y (p * u) := by
    ext n
    simp only [mem_filter, mem_allowed, Nat.coprime_mul_iff_right,
      show n.Coprime p ↔ ¬p ∣ n from Nat.coprime_comm.trans hp.coprime_iff_not_dvd]
    tauto
  have hh : (∑ n ∈ T, 1 / (n : ℝ)) + harmonicPart Y (p * u) = harmonicPart Y u := by
    unfold harmonicPart
    rw [← he]
    exact sum_filter_add_sum_filter_not ..
  have hbound : (∑ n ∈ T, 1 / (n : ℝ)) ≤ 1 / (p : ℝ) * harmonicPart Y u := by
    unfold harmonicPart
    rw [mul_sum]
    refine sum_le_sum_of_injOn (fun n => n / p) ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro m hm n hn h
      exact (Nat.mul_div_cancel' (mem_filter.mp hm).2).symm.trans
        ((congrArg (fun x => p * x) h).trans (Nat.mul_div_cancel' (mem_filter.mp hn).2))
    · intro k hk
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
      exact allowed_div (mem_filter.mp hn).2 (mem_filter.mp hn).1
    · intro n hn
      rw [div_mul_div_comm, one_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (mem_filter.mp hn).2]
  linarith only [hh, hbound]

private lemma coprime_harmonic (Y u : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, (1 - 1 / (p : ℝ))) * harmonicPart Y u ≤ harmonicPart Y ((∏ p ∈ S, p) * u) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hprime := hs p (mem_insert_self p S)
    have h₀ : 0 ≤ 1 - 1 / (p : ℝ) :=
      sub_nonneg.mpr (one_div_le_self_one (by exact_mod_cast hprime.one_le))
    rw [prod_insert hp, prod_insert hp, mul_assoc, Nat.mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (fun q hq => hs q (mem_insert_of_mem hq))) h₀).trans
      (harmonic_remove _ _ hprime)

private lemma divisor_product {H j : ℕ} (hj : j ∈ Icc 1 H) :
    (∏ p ∈ j.primeFactors, (1 + 1 / (p : ℝ))) ≤ divWeight H j (-1) := by
  obtain ⟨hj₀, hjH⟩ := mem_Icc.mp hj
  let r (t : Finset ℕ) := ∏ p ∈ t, p
  have hdiv (t : Finset ℕ) (ht : t ∈ j.primeFactors.powerset) : r t ∣ j :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) (mem_powerset.mp ht)).trans
      (Nat.prod_primeFactors_dvd _)
  have hr (t : Finset ℕ) (ht : t ∈ j.primeFactors.powerset) : (r t).primeFactors = t :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
  rw [prod_one_add, divWeight]
  refine sum_le_sum_of_injOn r ?_ ?_ ?_ ?_
  · intro t ht s hs h
    exact (hr _ ht).symm.trans ((congrArg Nat.primeFactors h).trans (hr _ hs))
  · intro n hn
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (hdiv _ ht) hj₀,
      (Nat.le_of_dvd hj₀ (hdiv _ ht)).trans hjH⟩
  · intro t ht
    rw [ite_eq_left (hdiv _ ht), Real.rpow_neg_one]
    simp only [r, Nat.cast_prod, one_div, prod_inv_distrib, le_refl]
  · intro n _ _
    split <;> positivity

private lemma telescope_square (n : ℕ) (hn : 1 ≤ n) :
    (∏ d ∈ Icc 2 n, ((1 + 1 / (d : ℝ)) * (1 - 1 / d))) = (n + 1 : ℝ) / (2 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have nh : (0 : ℝ) < n := by exact_mod_cast hn
    rw [prod_Icc_succ_top (by omega : 2 ≤ n + 1), ih]
    push_cast
    field_simp
    ring

-- Compare the Euler factor lost by restricting one coordinate with the divisor weight.
private lemma singular_factor {H j : ℕ} (hj : j ∈ Icc 1 H) :
    1 / 2 ≤ divWeight H j (-1) * ∏ p ∈ j.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hj₀ := (mem_Icc.mp hj).1
  have hs : j.primeFactors ⊆ Icc 2 j := fun p hp => mem_Icc.mpr
    ⟨(Nat.prime_of_mem_primeFactors hp).two_le, Nat.le_of_dvd hj₀ (Nat.dvd_of_mem_primeFactors hp)⟩
  have h₀ (d : ℕ) (hd : d ∈ Icc 2 j) : 0 ≤ 1 - 1 / (d : ℝ) := by
    have hd₀ := (mem_Icc.mp hd).1
    exact sub_nonneg.mpr (one_div_le_self_one (by exact_mod_cast (by omega : 1 ≤ d)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (divisor_product hj)
    (prod_nonneg fun p hp => h₀ p (hs hp)))
  rw [← prod_mul_distrib]
  refine le_trans ?_ (prod_le_prod_of_subset_of_le_one₀ hs
    (fun i hi => mul_nonneg (by positivity) (h₀ i hi)) ?_)
  · rw [telescope_square j hj₀]
    have h : 0 < (j : ℝ) := by exact_mod_cast hj₀
    rw [le_div_iff₀ (by positivity)]
    linarith
  · exact fun i _ _ => by nlinarith only [sq_nonneg (1 / (i : ℝ))]

private lemma divWeight_ge_one {H j : ℕ} (hj : j ∈ Icc 1 H) : 1 ≤ divWeight H j (-1) := by
  refine le_trans ?_ (divisor_product hj)
  exact one_le_prod₀ (fun _ _ => le_add_of_nonneg_right (by positivity))

private lemma odd_harmonic (Y : ℕ) : Real.log (Y + 1 : ℝ) ≤ 2 * harmonicPart Y 2 := by
  have h : Real.log (Y + 1 : ℝ) ≤ harmonicPart Y 1 := by
    have h₁ := log_add_one_le_harmonic Y
    simpa [harmonicPart, allowed, harmonic_eq_sum_Icc, one_div] using h₁
  have he := harmonic_remove Y 1 Nat.prime_two
  rw [mul_one, Nat.cast_ofNat] at he
  linarith only [he, h]

private lemma harmonic_lower (Y : ℕ) {H j : ℕ} (hj : j ∈ Icc 1 H) :
    harmonicPart Y 2 ≤ 2 * divWeight H j (-1) * harmonicPart Y (2 * j) := by
  have he : allowed Y ((∏ p ∈ j.primeFactors, p) * 2) ⊆ allowed Y (2 * j) := by
    intro n hn
    obtain ⟨h₁, h₂⟩ := mem_allowed.mp hn
    obtain ⟨hc, h₂⟩ := Nat.coprime_mul_iff_right.mp h₂
    refine mem_allowed.mpr ⟨h₁, Nat.coprime_mul_iff_right.mpr ⟨h₂, ?_⟩⟩
    refine Nat.coprime_of_dvd fun p hp hpn hpj => ?_
    have hm : p ∈ j.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, hpj, Nat.ne_of_gt (mem_Icc.mp hj).1⟩
    exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hpn) (dvd_prod_of_mem (fun p => p) hm)
  have h := (coprime_harmonic Y 2 j.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)).trans
    (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity))
  have h₀ : 0 ≤ divWeight H j (-1) := zero_le_one.trans (divWeight_ge_one hj)
  have h₃ := mul_le_mul_of_nonneg_left h h₀
  have h₄ := mul_le_mul_of_nonneg_right (singular_factor hj) (harmonic_nonneg Y 2)
  unfold harmonicPart at *
  linarith only [h₃, h₄]

private lemma level_log_lower (X Y : ℕ) {H j : ℕ} (hj : j ∈ Icc 1 H) :
    Real.log (Y + 1 : ℝ) ^ 2 ≤
      8 * divWeight H j (-1) * levelSum (pairSieve X (Y ^ 2) j) (Y ^ 2) := by
  have h₁ := pow_le_pow_left₀ (Real.log_nonneg (by simp : (1 : ℝ) ≤ Y + 1)) (odd_harmonic Y) 2
  have h₂ := mul_le_mul_of_nonneg_left (harmonic_lower Y hj) (harmonic_nonneg Y 2)
  have h₃ := mul_le_mul_of_nonneg_left (level_harmonic Y j X)
    (zero_le_one.trans (divWeight_ge_one hj))
  linarith only [h₁, h₂, h₃]

private lemma initial_card (n : ℕ) : (initialPrimes (n + 1)).card = Nat.primeCounting n := by
  have he : (initialPrimes (n + 1)).image (fun p : Nat.Primes => (p : ℕ)) =
      (n + 1).primesBelow := by
    ext p
    rw [mem_image, Nat.mem_primesBelow]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_initial.mp hq, q.property⟩
    · exact fun hp => ⟨⟨p, hp.2⟩, mem_initial.mpr hp.1, rfl⟩
  rw [← card_image_of_injective _ (f := fun p : Nat.Primes => (p : ℕ))
    Nat.Primes.coe_nat_injective, he, Nat.primesBelow_card_eq_primeCounting']
  rfl

private lemma prime_count_lower (H : ℕ) (hH : 4 ≤ H) :
    (H : ℝ) ≤ 6 * (initialPrimes H).card * Real.log H := by
  cases H with
  | zero => omega
  | succ n =>
    have hn : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have h₁ := MetaMathlibExt.chebyshev_theta_gt_one_third n hn
    have h₂ := Chebyshev.theta_le_pi_mul_log n
    have h₃ : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    rw [initial_card]
    push_cast at h₃ ⊢
    linarith only [hn, h₁, h₂, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (Nat.primeCounting n))]

private lemma choose_sieve_parameter (H : ℕ) (hH : 4 ≤ H) :
    ∃ Y : ℕ, 1 ≤ Y ∧ Y ^ 48 ≤ H ∧ H < (Y + 1) ^ 48 := by
  have he : ∃ n : ℕ, H < n ^ 48 :=
    ⟨H + 1, Nat.lt_of_succ_le (Nat.le_self_pow (by decide) _)⟩
  have h := Nat.find_spec he
  have h' : Nat.find he ≠ 0 := by
    intro heq
    rw [heq, zero_pow (by decide)] at h
    omega
  obtain ⟨Y, hY⟩ := Nat.exists_eq_succ_of_ne_zero h'
  rw [hY] at h
  have hp : 1 ≤ Y := by
    by_contra! hzero
    rw [show Y = 0 by omega] at h
    norm_num at h
    omega
  exact ⟨Y, hp, not_lt.mp (Nat.find_min he (show Y < Nat.find he by omega)), h⟩

private lemma log_scale (H Y : ℕ) (hH : 4 ≤ H) (hY : H < (Y + 1) ^ 48) :
    (H : ℝ) ≤ 288 * (initialPrimes H).card * Real.log (Y + 1 : ℝ) := by
  have hpos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hl := Real.log_le_log hpos (show (H : ℝ) ≤ (Y + 1 : ℝ) ^ 48 by exact_mod_cast hY.le)
  rw [Real.log_pow] at hl
  push_cast at hl
  exact (prime_count_lower H hH).trans ((mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 6 * ((initialPrimes H).card : ℝ))).trans (le_of_eq (by ring)))

private lemma level_main_bound (H Y : ℕ) {j : ℕ} (hj : j ∈ Icc 1 H)
    (hy : 1 ≤ Y) (hl : (H : ℝ) ≤ 288 * (initialPrimes H).card * Real.log (Y + 1 : ℝ)) :
    (H : ℝ) * (H / levelSum (pairSieve H (Y ^ 2) j) (Y ^ 2)) ≤
      8 * 288 ^ 2 * (initialPrimes H).card ^ 2 * divWeight H j (-1) := by
  have hpos := levelSum_ge_one (pairSieve H (Y ^ 2) j) (Y ^ 2) (Nat.one_le_pow _ _ hy)
  rw [← mul_div_assoc, div_le_iff₀ (lt_of_lt_of_le zero_lt_one hpos), ← sq]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (level_log_lower H Y hj) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

-- The choice R = Y² with Y⁴⁸ ≤ H keeps the polynomial sieve error below the main bound.
private lemma level_error_bound (H Y : ℕ) (hy : 1 ≤ Y) (hyH : Y ^ 48 ≤ H)
    (hl : (H : ℝ) ≤ 288 * (initialPrimes H).card * Real.log (Y + 1 : ℝ)) :
    (H : ℝ) * (↑(Y ^ 2 : ℕ) + 1 + (↑(Y ^ 2 : ℕ) : ℝ) ^ 12) ≤
      3 * 288 ^ 2 * (initialPrimes H).card ^ 2 := by
  have h₁ : (1 : ℝ) ≤ Y := by exact_mod_cast hy
  have h₂ : (Y : ℝ) ^ 26 ≤ H := by
    exact_mod_cast (Nat.pow_le_pow_right hy (show 26 ≤ 48 by decide)).trans hyH
  have h₃ : (H : ℝ) ≤ 288 * (initialPrimes H).card * Y := by
    refine hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < (Y + 1 : ℝ))
  have h₄ : (H : ℝ) * Y ^ 24 ≤ 288 ^ 2 * (initialPrimes H).card ^ 2 := by
    apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le h₁) 2)
    calc
      _ = (H : ℝ) * Y ^ 26 := by ring
      _ ≤ (H : ℝ) ^ 2 := by rw [sq]; gcongr
      _ ≤ (288 * (initialPrimes H).card * (Y : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h₃ _
      _ = _ := by ring
  have h₅ : (Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ 24 := pow_le_pow_right₀ h₁ (by decide)
  have h₆ : 1 ≤ (Y : ℝ) ^ 24 := one_le_pow₀ h₁
  push_cast
  rw [← pow_mul]
  refine (mul_le_mul_of_nonneg_left (show (Y : ℝ) ^ 2 + 1 + Y ^ (2 * 12) ≤ 3 * Y ^ 24 from
    by norm_num; linarith only [h₅, h₆]) (Nat.cast_nonneg H)).trans ?_
  linarith only [h₄]

private lemma useful_level :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ j ∈ Icc 1 H, ∃ R : ℕ, 1 ≤ R ∧
      (H : ℝ) * (2 * (R + 1 + (H : ℝ) / levelSum (pairSieve H R j) R + (R : ℝ) ^ 12)) ≤
        K * (initialPrimes H).card ^ 2 * divWeight H j (-1) := by
  refine ⟨22 * 288 ^ 2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with H hH j hj
  obtain ⟨Y, hy, hyH, hHy⟩ := choose_sieve_parameter H hH
  have hl := log_scale H Y hH hHy
  refine ⟨Y ^ 2, Nat.one_le_pow _ _ hy, ?_⟩
  have he := (level_error_bound H Y hy hyH hl).trans (le_mul_of_one_le_right
    (by positivity) (divWeight_ge_one hj))
  linarith only [he, level_main_bound H Y hj hy hl]

-- The upper-bound sieve input for a nonzero shift, with the singular factor majorised
-- by the sum of reciprocals of divisors of the shift.
private lemma prime_pair_sieve :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ j ∈ Icc 1 H,
      (H : ℝ) * pairsAt H j ≤ K * (initialPrimes H).card ^ 2 * divWeight H j (-1) := by
  obtain ⟨K, hK, h⟩ := useful_level
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with H hH j hj
  obtain ⟨R, hR, hbound⟩ := hH j hj
  exact (mul_le_mul_of_nonneg_left (pair_count_bound H R j hR) (Nat.cast_nonneg H)).trans hbound

end PairSieve

end

-- A fourth moment estimate for the primes, expressed as a difference count.
private lemma prime_difference_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop,
      (H : ℝ) * (∑ h ∈ range H, pairsAt H h ^ 2) ≤ K * (initialPrimes H).card ^ 4 := by
  obtain ⟨K, hK, h⟩ := prime_pair_sieve
  refine ⟨K + K ^ 2 * threeHalves ^ 2, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 3] with H hH h₃
  exact energy_of_pair_bound h₃ hH

noncomputable section

private def shortSum (a : ℕ → ℂ) (H n : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ range H, a (n + i) * z ^ i

section Fourier
open ZMod AddChar
variable {M : ℕ} [NeZero M]

private lemma grid_orth {i j : ℕ} (hi : i < M) (hj : j < M) :
    (∑ k : ZMod M, stdAddChar k ^ i * starRingEnd ℂ (stdAddChar k ^ j)) =
      if i = j then (M : ℂ) else 0 := by
  have he (k : ZMod M) : stdAddChar k ^ i * starRingEnd ℂ (stdAddChar k ^ j) =
      stdAddChar (((i : ZMod M) - (j : ZMod M)) * k) := by
    rw [← map_nsmul_eq_pow, ← map_nsmul_eq_pow, ← map_neg_eq_conj,
      ← map_add_eq_mul, nsmul_eq_mul, nsmul_eq_mul, sub_mul, sub_eq_add_neg]
  simp only [he]
  split
  · rename_i h
    simp [h, map_zero_eq_one, ZMod.card]
  · rename_i h
    have hn : (i : ZMod M) - (j : ZMod M) ≠ 0 := sub_ne_zero.mpr fun h' =>
      h (((ZMod.natCast_eq_natCast_iff ..).mp h').eq_of_lt_of_lt hi hj)
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar M hn)

private lemma grid_extract (a : ℕ → ℂ) (H n i : ℕ) (hH : H ≤ M) (hi : i < H) :
    (∑ k : ZMod M, stdAddChar k ^ i * starRingEnd ℂ (shortSum a H n (stdAddChar k))) =
      M * starRingEnd ℂ (a (n + i)) := by
  simp only [shortSum, map_sum, map_mul, mul_sum]
  rw [sum_comm]
  have he (j : ℕ) (hj : j ∈ range H) :
      (∑ k : ZMod M, stdAddChar k ^ i *
        (starRingEnd ℂ (a (n + j)) * starRingEnd ℂ (stdAddChar k ^ j))) =
        if i = j then (M : ℂ) * starRingEnd ℂ (a (n + i)) else 0 := by
    simp only [mul_left_comm (_ ^ i) (starRingEnd ℂ (a (n + j))), ← mul_sum,
      grid_orth (hi.trans_le hH) ((mem_range.mp hj).trans_le hH)]
    by_cases h : i = j <;> simp [h, mul_comm]
  rw [sum_congr rfl he, sum_ite_eq, ite_eq_left (mem_range.mpr hi)]

private lemma grid_parseval (a : ℕ → ℂ) (H n : ℕ) (hH : H ≤ M) :
    (∑ k : ZMod M, ‖shortSum a H n (stdAddChar k)‖ ^ 2) =
      M * ∑ i ∈ range H, ‖a (n + i)‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have he (k : ZMod M) : shortSum a H n (stdAddChar k) *
      starRingEnd ℂ (shortSum a H n (stdAddChar k)) =
      ∑ i ∈ range H, a (n + i) * (stdAddChar k ^ i *
        starRingEnd ℂ (shortSum a H n (stdAddChar k))) := by
    rw [← show (∑ i ∈ range H, a (n + i) * stdAddChar k ^ i) =
      shortSum a H n (stdAddChar k) from rfl]
    simp only [sum_mul, mul_assoc]
  simp only [he]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum, grid_extract a H n i hH (mem_range.mp hi), mul_left_comm]

private lemma grid_parseval_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (H n : ℕ) (hH : H ≤ M) :
    (∑ k : ZMod M, ‖shortSum a H n (stdAddChar k)‖ ^ 2) ≤ (M : ℝ) * H := by
  rw [grid_parseval a H n hH]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simpa using sum_le_sum (s := range H)
    (fun i _ => pow_le_one₀ (norm_nonneg _) (ha (n + i)) (n := 2))

private def localForm (a u : ℕ → ℂ) (H n : ℕ) : ℂ :=
  ∑ h ∈ range H, ∑ i ∈ range H, u h * pair a h (n + i)

private lemma grid_identity (a u : ℕ → ℂ) (H n : ℕ) (hM : 2 * H ≤ M) :
    (M : ℂ) * localForm a u H n = ∑ k : ZMod M, shortSum u H 0 (stdAddChar k) *
      shortSum a H n (stdAddChar k) * starRingEnd ℂ (shortSum a M n (stdAddChar k)) := by
  let V (k : ZMod M) := starRingEnd ℂ (shortSum a M n (stdAddChar k))
  have he (k : ZMod M) : shortSum u H 0 (stdAddChar k) * shortSum a H n (stdAddChar k) * V k =
      ∑ h ∈ range H, ∑ i ∈ range H, (u h * a (n + i)) * (stdAddChar k ^ (i + h) * V k) := by
    unfold shortSum
    rw [sum_mul_sum]
    simp only [sum_mul, zero_add]
    refine sum_congr rfl fun h _ => sum_congr rfl fun i _ => ?_
    rw [pow_add]
    ring
  unfold localForm
  unfold V at he
  simp only [he, mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun i hi => ?_
  have hl : i + h < M := by rw [mem_range] at hh hi; omega
  rw [← mul_sum, grid_extract a M n (i + h) le_rfl hl, pair, add_assoc n]
  ring

private lemma grid_estimate (a u : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hu : ∀ n, ‖u n‖ ≤ 1)
    (H X : ℕ) (hM : 2 * H ≤ M) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ z : ℂ, ‖z‖ = 1 → (∑ n ∈ range X, ‖shortSum a M n z‖ ^ 2) ≤ ε ^ 2 * M ^ 2 * X) :
    ‖∑ n ∈ range X, localForm a u H n‖ ≤ ε * M * H * X := by
  let A (k : ZMod M) := ‖shortSum u H 0 (stdAddChar k)‖
  let B (k : ZMod M) (n : ℕ) := ‖shortSum a H n (stdAddChar k)‖
  let D (k : ZMod M) (n : ℕ) := ‖shortSum a M n (stdAddChar k)‖
  have hH : H ≤ M := by omega
  have h₁ : (∑ k : ZMod M, ∑ n ∈ range X, (A k * D k n) ^ 2) ≤
      M * H * (ε ^ 2 * M ^ 2 * X) := by
    simp only [mul_pow, ← mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (grid_parseval_le u hu H 0 hH) (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h _ (norm_apply _ k)) (sq_nonneg _)
  have h₂ : (∑ k : ZMod M, ∑ n ∈ range X, B k n ^ 2) ≤ X * ((M : ℝ) * H) := by
    rw [sum_comm]
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      sum_le_sum (s := range X) (fun n _ => grid_parseval_le a ha H n hH)
  have hc := sum_mul_sq_le_sq_mul_sq ((univ : Finset (ZMod M)) ×ˢ range X)
    (fun z => A z.1 * D z.1 z.2) (fun z => B z.1 z.2)
  simp only [sum_product] at hc
  have h₃ := hc.trans (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity))
  have hm : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  apply le_of_mul_le_mul_left _ hm
  rw [← Complex.norm_natCast, ← norm_mul, mul_sum]
  simp only [grid_identity a u H _ hM]
  rw [sum_comm, Complex.norm_natCast]
  refine (norm_sum_le_of_le _ (fun k _ => norm_sum_le _ _)).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  have hb : (∑ k : ZMod M, ∑ n ∈ range X, A k * D k n * B k n) ≤ M * (ε * M * H * X) := by
    exact le_of_sq_le_sq (h₃.trans (le_of_eq (by ring))) (by positivity)
  simpa only [A, B, D, mul_right_comm (‖shortSum u H 0 _‖) (‖shortSum a M _ _‖)] using hb
end Fourier

private lemma local_lower (a u : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hu : ∀ n, ‖u n‖ = 1)
    (H X : ℕ) (hd : ∀ h : ℕ, (u h * ∑ n ∈ range X, pair a h n).re = shiftMass a X h) :
    (H : ℝ) * (∑ h ∈ range H, shiftMass a X h) ≤
      ‖∑ n ∈ range X, localForm a u H n‖ + 2 * (H : ℝ) ^ 3 := by
  have he (h i : ℕ) (hi : i ∈ range H) : shiftMass a X h ≤
      (∑ n ∈ range X, u h * pair a h (n + i)).re + 2 * H := by
    rw [← hd, ← mul_sum, ← sub_le_iff_le_add', ← Complex.sub_re, ← mul_sub]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, hu, one_mul]
    exact (shift_error (pair_bound ha h) X i).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.mp hi).le) (by norm_num))
  have hb := sum_le_sum (s := range H) fun h _ =>
    sum_le_sum (s := range H) fun i hi => he h i hi
  simp only [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum,
    ← Complex.re_sum] at hb
  have hl : (∑ n ∈ range X, localForm a u H n) =
      ∑ h ∈ range H, ∑ i ∈ range H, ∑ n ∈ range X, u h * pair a h (n + i) := by
    unfold localForm
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [hl]
  simp only [← mul_sum]
  refine hb.trans (add_le_add (Complex.re_le_norm _) ?_)
  exact le_of_eq (by ring)

private lemma average_from_linear (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (H X : ℕ) (hp : 0 < H) {η : ℝ} (hη : 0 < η) (hX : 4 * (H : ℝ) ≤ η * X)
    (h : ∀ z : ℂ, ‖z‖ = 1 → (∑ n ∈ range X, ‖shortSum a (2 * H) n z‖ ^ 2) ≤
      (η / 4) ^ 2 * ((2 * H : ℕ) : ℝ) ^ 2 * X) :
    ∑ j ∈ range H, shiftMass a X j ≤ η * H * X := by
  have hd (p : ℕ) : ∃ u : ℂ, ‖u‖ = 1 ∧
      (u * ∑ n ∈ range X, pair a p n).re = shiftMass a X p := by
    by_cases hz : (∑ n ∈ range X, pair a p n) = 0
    · exact ⟨1, norm_one, by simp [shiftMass, hz]⟩
    exact orient (norm_pos_iff.mpr hz)
  choose u hu hdir using hd
  have hb := local_lower a u ha hu H X hdir
  let : NeZero (2 * H) := ⟨by omega⟩
  have ht := grid_estimate a u ha (fun i => (hu i).le) H X le_rfl
    (show 0 < η / 4 by positivity) h
  push_cast at ht
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hp : 0 < (H : ℝ))
  linarith only [hb, ht, mul_le_mul_of_nonneg_right hX (sq_nonneg (H : ℝ))]

end

private lemma fits_weaken {f : ArithmeticFunction ℂ} {Q Q' X : ℕ} {B B' t : ℝ} (hQ : Q ≤ Q')
    (hB : B ≤ B') (hf : Fits f Q B X t) : Fits f Q' B' X t := by
  obtain ⟨q, hq, χ, hχ⟩ := hf
  exact ⟨q, mem_Icc.mpr ⟨(mem_Icc.mp hq).1, (mem_Icc.mp hq).2.trans hQ⟩, χ,
    fun s hs => (hχ s hs).trans hB⟩

noncomputable section

private def blockMass (a : ℕ → ℂ) (X M : ℕ) (z : ℂ) :=
  ∑ n ∈ range X, ‖shortSum a M n z‖

private lemma shortSum_bound {a : ℕ → ℂ} (hb : ∀ n, ‖a n‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    (M n : ℕ) : ‖shortSum a M n z‖ ≤ M := by
  refine sum_norm_unit (a := fun j => a (n + j) * z ^ j) ?_ M
  intro j
  simpa only [norm_mul, norm_pow, hz, one_pow, mul_one] using hb (n + j)

private lemma blockMass_bound {a : ℕ → ℂ} (hb : ∀ n, ‖a n‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    (X M : ℕ) : blockMass a X M z ≤ (X : ℝ) * M := by
  unfold blockMass
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_le_sum (s := range X) fun n _ => shortSum_bound hb hz M n

private lemma blockMass_translate {a : ℕ → ℂ} (hb : ∀ n, ‖a n‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    (X M L : ℕ) : (∑ n ∈ range X, ‖shortSum a L (n + M) z‖) ≤
      blockMass a X L z + (M : ℝ) * L := by
  have h := sum_range_add (fun n => ‖shortSum a L n z‖) M X
  rw [Nat.add_comm M X, sum_range_add] at h
  have hu : (∑ n ∈ range M, ‖shortSum a L (X + n) z‖) ≤ (M : ℝ) * L := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      sum_le_sum (s := range M) fun i _ => shortSum_bound hb hz L (X + i)
  have hn : 0 ≤ ∑ n ∈ range M, ‖shortSum a L n z‖ := sum_nonneg fun _ _ => norm_nonneg _
  unfold blockMass
  simp only [Nat.add_comm M] at h
  linarith only [h, hu, hn]

private lemma blockMass_add {a : ℕ → ℂ} (hb : ∀ n, ‖a n‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    (X M L : ℕ) : blockMass a X (M + L) z ≤
      blockMass a X M z + (blockMass a X L z + (M : ℝ) * L) := by
  have he (n : ℕ) : shortSum a (M + L) n z =
      shortSum a M n z + z ^ M * shortSum a L (n + M) z := by
    unfold shortSum
    rw [sum_range_add, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, add_assoc, mul_left_comm]
  have h (n : ℕ) : ‖shortSum a (M + L) n z‖ ≤ ‖shortSum a M n z‖ +
      ‖shortSum a L (n + M) z‖ := by
    rw [he]
    simpa only [norm_mul, norm_pow, hz, one_pow, one_mul] using
      norm_add_le (shortSum a M n z) (z ^ M * shortSum a L (n + M) z)
  refine (sum_le_sum (s := range X) fun n _ => h n).trans ?_
  rw [sum_add_distrib]
  exact add_le_add_right (blockMass_translate hb hz X M L) _

-- Tile a longer interval by copies of a single good window, paying for both endpoints.
private lemma blockMass_tile {a : ℕ → ℂ} (hb : ∀ n, ‖a n‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    {X L : ℕ} (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) (h : blockMass a X L z ≤ δ * L * X)
    (M : ℕ) : blockMass a X M z ≤ δ * M * X + (X : ℝ) * L + (M : ℝ) ^ 2 := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rcases lt_or_ge M L with hm | hm
    · refine (blockMass_bound hb hz X M).trans ?_
      exact le_trans (by gcongr : (X : ℝ) * M ≤ (X : ℝ) * L)
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (sq_nonneg _)))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_comm L k]
      have hi := ih k (by omega)
      refine (blockMass_add hb hz X k L).trans ?_
      push_cast
      linarith only [h, hi, sq_nonneg (L : ℝ),
        mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) (Nat.cast_nonneg L)]

private lemma blockMass_near {a : ℕ → ℂ} (hb : ∀ n, ‖a n‖ ≤ 1) {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {L : ℕ} (hL : 0 < L) {δ : ℝ}
    (h : dist z w < δ / L) (X : ℕ) : blockMass a X L z ≤ blockMass a X L w + δ * L * X := by
  rw [dist_eq_norm, lt_div_iff₀ (by exact_mod_cast hL : (0 : ℝ) < L)] at h
  have hd (n : ℕ) : ‖shortSum a L n z - shortSum a L n w‖ ≤ (L : ℝ) * δ := by
    rw [shortSum, shortSum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [show (L : ℝ) * δ = ∑ _i ∈ range L, δ by simp]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans ?_
    refine (unit_power_bound hz.le hw.le i).trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.mp hi).le)
      (norm_nonneg _)).trans h.le
  have hu := sum_le_sum (s := range X) fun n _ => (norm_le_norm_sub_add _ _).trans
    (add_le_add_left (hd n) ‖shortSum a L n w‖)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hu
  unfold blockMass
  linarith only [hu]

private lemma blockMass_square {a : ℕ → ℂ} (hb : ∀ n, ‖a n‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    {X L M : ℕ} (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) (h : blockMass a X L z ≤ 2 * δ * L * X)
    (hM : (L : ℝ) ≤ δ * M) (hX : (M : ℝ) ≤ δ * X) :
    (∑ n ∈ range X, ‖shortSum a M n z‖ ^ 2) ≤ 4 * δ * M ^ 2 * X := by
  have he := blockMass_tile hb hz hL (by positivity) h M
  have h₁ : blockMass a X M z ≤ 4 * δ * M * X := by
    linarith only [he, mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg X : (0 : ℝ) ≤ X),
      mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg M)).trans
    (le_of_eq (by ring)))
  unfold blockMass
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (shortSum_bound hb hz M n) (norm_nonneg _)

private def OnGoodScales (f : ArithmeticFunction ℂ) (P : ℕ → Prop) : Prop :=
  ∃ (Q : ℕ) (B : ℝ), ∀ᶠ X : ℕ in atTop, (∀ t : ℝ, |t| ≤ X → ¬ Fits f Q B X t) → P X

private lemma onGoodScales_finset {A : Type} {f : ArithmeticFunction ℂ} (s : Finset A)
    (P : A → ℕ → Prop) (h : ∀ i ∈ s, OnGoodScales f (P i)) :
    OnGoodScales f (fun X => ∀ i ∈ s, P i X) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, Eventually.of_forall fun _ _ i hi => (notMem_empty i hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨Q, B, hs⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨Q', B', hi⟩ := h _ (mem_insert_self _ _)
    refine ⟨max Q Q', max B B', ?_⟩
    filter_upwards [hs, hi] with X hx hx' hgood j hj
    rcases mem_insert.mp hj with rfl | hjs
    · exact hx' fun t ht hfit => hgood t ht (fits_weaken (le_max_right _ _) (le_max_right _ _) hfit)
    · exact hx (fun t ht hfit => hgood t ht (fits_weaken (le_max_left _ _) (le_max_left _ _) hfit))
        j hjs

private def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

private def omegaAt (s : Finset Nat.Primes) (n : ℕ) := ∑ p ∈ s, hit p n

private def harmonicMass (s : Finset Nat.Primes) : ℝ := ∑ p ∈ s, 1 / (p : ℝ)

private lemma hits_total {p : ℕ} (hp : 0 < p) (X : ℕ) :
    (∑ n ∈ Icc 1 X, hit p n) = ((X / p : ℕ) : ℝ) := by
  unfold hit
  rw [sum_over_dvd (fun _ => (1 : ℝ)) hp]
  simp [Nat.card_Icc]

private lemma hits_upper {p : ℕ} (hp : 0 < p) (X : ℕ) :
    (∑ n ∈ Icc 1 X, hit p n) ≤ (X : ℝ) / p := by
  rw [hits_total hp, le_div_iff₀ (by exact_mod_cast hp : 0 < (p : ℝ))]
  exact_mod_cast Nat.div_mul_le_self X p

private lemma omega_first (s : Finset Nat.Primes) (X : ℕ) :
    (X : ℝ) * harmonicMass s - s.card ≤ ∑ n ∈ Icc 1 X, omegaAt s n := by
  unfold omegaAt harmonicMass
  rw [sum_comm, mul_sum]
  have he : (s.card : ℝ) = ∑ _p ∈ s, (1 : ℝ) := by simp
  rw [he, ← sum_sub_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [hits_total p.property.pos, ← mul_div_assoc, mul_one, sub_le_iff_le_add,
    div_le_iff₀ (by exact_mod_cast p.property.pos : 0 < (p : ℝ))]
  have h : X ≤ (X / p + 1) * (p : ℕ) := by
    rw [Nat.add_mul, one_mul, mul_comm]
    have heq := Nat.mod_add_div X p
    have hlt := Nat.mod_lt X p.property.pos
    omega
  exact_mod_cast h

private lemma hits_two (p q : Nat.Primes) (X : ℕ) :
    (∑ n ∈ Icc 1 X, hit p n * hit q n) ≤
      X * (1 / (p : ℝ)) * (1 / (q : ℝ)) + (if p = q then X * (1 / (p : ℝ)) else 0) := by
  by_cases h : p = q
  · subst q
    have he (n : ℕ) : hit p n * hit p n = hit p n := by unfold hit; split <;> simp
    simp only [he, ite_true]
    refine (hits_upper p.property.pos X).trans ?_
    rw [show (X : ℝ) * (1 / (p : ℝ)) = (X : ℝ) / p by ring]
    exact le_add_of_nonneg_left (by positivity)
  have hc := (Nat.coprime_primes p.property q.property).mpr (fun he => h (Subtype.ext he))
  have he (n : ℕ) : hit p n * hit q n = hit ((p : ℕ) * q) n := by
    have hd : (p : ℕ) * q ∣ n ↔ (p : ℕ) ∣ n ∧ (q : ℕ) ∣ n :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [hit, hd]
    split_ifs <;> simp_all
  simp only [he, ite_eq_right h, add_zero]
  refine (hits_upper (Nat.mul_pos p.property.pos q.property.pos) X).trans ?_
  rw [Nat.cast_mul, div_mul_eq_div_div, ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one]

private lemma omega_second (s : Finset Nat.Primes) (X : ℕ) :
    (∑ n ∈ Icc 1 X, omegaAt s n ^ 2) ≤ X * (harmonicMass s) ^ 2 + X * harmonicMass s := by
  simp only [omegaAt, sq, sum_mul_sum]
  rw [sum_comm]
  have he := sum_le_sum (s := s) fun p _ => sum_le_sum (s := s) fun q _ => hits_two p q X
  refine le_trans (le_of_eq (sum_congr rfl fun _ _ => sum_comm)) (he.trans ?_)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_eq, harmonicMass]
  rw [sum_congr (s₁ := s) (s₂ := s) (f := fun p => if p ∈ s then X * (1 / (p : ℝ)) else 0)
    (g := fun p => X * (1 / (p : ℝ))) rfl (fun p hp => ite_eq_left hp)]
  rw [← mul_sum]
  exact le_of_eq (by ring)

private lemma omega_variance (s : Finset Nat.Primes) (X : ℕ) (hX : s.card ≤ X) :
    (∑ n ∈ Icc 1 X, (omegaAt s n - harmonicMass s) ^ 2) ≤ 3 * X * harmonicMass s := by
  have ha : 0 ≤ harmonicMass s := sum_nonneg fun _ _ => by positivity
  have h := mul_le_mul_of_nonneg_right (omega_first s X) ha
  have hc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hX : (s.card : ℝ) ≤ X) ha
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  linarith only [h, hc, omega_second s X]

private lemma weighted_omega_error (s : Finset Nat.Primes) {X L : ℕ} (hX : s.card ≤ X)
    {D : ℝ} (hD : 0 ≤ D) (hs : 3 * harmonicMass s ≤ D ^ 2)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ L) :
    ‖(harmonicMass s : ℂ) * (∑ n ∈ Icc 1 X, g n) -
      ∑ p ∈ s, ∑ m ∈ Icc 1 (X / p), g (p * m)‖ ≤ D * X * L := by
  have he (p : Nat.Primes) : (∑ m ∈ Icc 1 (X / p), g (p * m)) =
      ∑ n ∈ Icc 1 X, (hit p n : ℂ) * g n := by
    rw [← sum_over_dvd g p.property.pos]
    refine sum_congr rfl fun n _ => ?_
    unfold hit
    split <;> simp
  simp only [he]
  rw [sum_comm (s := s), mul_sum, ← sum_sub_distrib]
  have h₁ : (∑ n ∈ Icc 1 X, |omegaAt s n - harmonicMass s|) ≤ D * X := by
    have ht := sum_mul_sq_le_sq_mul_sq (Icc 1 X) (fun _ => (1 : ℝ))
      (fun n => |omegaAt s n - harmonicMass s|)
    simp only [one_mul, one_pow, sq_abs, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one] at ht
    refine le_of_sq_le_sq (ht.trans ?_) (by positivity)
    refine (mul_le_mul_of_nonneg_left (omega_variance s X hX) (Nat.cast_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (X : ℝ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun n _ => ?_
  rw [← sum_mul, ← Complex.ofReal_sum, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)

private def SmoothWindow (L : ℕ) (a : ℕ → ℂ) : Prop :=
  (∀ n, ‖a n‖ ≤ L) ∧ ∀ n, ‖a (n + 1) - a n‖ ≤ 2

private def backwardTerm (u : ℕ → ℂ) (m i : ℕ) := if i ≤ m then u (m - i) else 0

private def backwardSum (u : ℕ → ℂ) (L m : ℕ) := ∑ i ∈ range L, backwardTerm u m i

private lemma backward_bound {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ ≤ 1) (m i : ℕ) :
    ‖backwardTerm u m i‖ ≤ 1 := by
  unfold backwardTerm
  split
  · exact hu _
  · simp

private lemma backward_smooth {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ ≤ 1) (L : ℕ) :
    SmoothWindow L (backwardSum u L) := by
  refine ⟨fun n => sum_norm_unit (backward_bound hu n) L, fun n => ?_⟩
  have he := sum_range_succ' (backwardTerm u (n + 1)) L
  have hf (i : ℕ) : backwardTerm u (n + 1) (i + 1) = backwardTerm u n i := by
    simp [backwardTerm]
  simp only [sum_range_succ, hf] at he
  have heq : backwardSum u L (n + 1) - backwardSum u L n =
      backwardTerm u (n + 1) 0 - backwardTerm u (n + 1) L := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact he.trans (add_comm _ _)
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add (backward_bound hu _ _)
    (backward_bound hu _ _)).trans (by norm_num))

private lemma phase_sum (f : ℕ → ℂ) (z : ℂ) (L n : ℕ) :
    (∑ i ∈ range L, f (n + i) * z ^ (n + i)) = z ^ n * shortSum f L n z := by
  rw [shortSum, mul_sum]
  exact sum_congr rfl fun i _ => by rw [pow_add, mul_left_comm]

private lemma dual_endpoint (F u : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (hu : ∀ n, ‖u n‖ ≤ 1)
    (X L i : ℕ) (hi : i ∈ range L) :
    ‖(∑ n ∈ range X, F (n + i) * u n) -
      ∑ m ∈ Icc 1 X, F m * backwardTerm u m i‖ ≤ 2 * (L : ℝ) := by
  let g (m : ℕ) := F m * backwardTerm u m i
  have hg (m : ℕ) : ‖g m‖ ≤ 1 := by
    unfold g
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (backward_bound hu _ _)).trans (hF _)
  have he (n : ℕ) : F (n + i) * u n = g (n + i) := by simp [g, backwardTerm]
  have hh : (∑ m ∈ Icc 1 X, g m) = ∑ n ∈ range X, g (n + 1) := by
    rw [show Icc 1 X = Ico 1 (X + 1) by ext; simp, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [add_comm 1]
  change ‖(∑ n ∈ range X, F (n + i) * u n) - ∑ m ∈ Icc 1 X, g m‖ ≤ _
  simp only [he, hh]
  have ht := norm_sub_le_norm_sub_add_norm_sub (∑ n ∈ range X, g (n + i))
    (∑ n ∈ range X, g n) (∑ n ∈ range X, g (n + 1))
  have hj := shift_error hg X i
  rw [norm_sub_rev] at hj
  refine ht.trans ((add_le_add hj (shift_error hg X 1)).trans ?_)
  have h₁ : (i : ℝ) + 1 ≤ L := by exact_mod_cast (mem_range.mp hi)
  push_cast
  linarith only [h₁]

private lemma dual_window (f : ℕ → ℂ) (hb : ∀ n, ‖f n‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    (X L : ℕ) : ∃ a : ℕ → ℂ, SmoothWindow L a ∧
      blockMass f X L z ≤ ‖∑ m ∈ Icc 1 X, f m * z ^ m * a m‖ + 2 * (L : ℝ) ^ 2 := by
  let F (m : ℕ) := f m * z ^ m
  have hF (m : ℕ) : ‖F m‖ ≤ 1 := by simpa [F, norm_mul, hz] using hb m
  have h (n : ℕ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧
      (∑ i ∈ range L, F (n + i) * u).re = ‖shortSum f L n z‖ := by
    by_cases h₀ : (∑ i ∈ range L, F (n + i)) = 0
    · have hh : ‖∑ i ∈ range L, F (n + i)‖ = ‖shortSum f L n z‖ := by
        unfold F
        rw [phase_sum, norm_mul, norm_pow, hz, one_pow, one_mul]
      exact ⟨0, by simp, by rw [← hh, h₀]; simp⟩
    obtain ⟨u, hu, he⟩ := orient (norm_pos_iff.mpr h₀)
    refine ⟨u, hu.le, ?_⟩
    rw [← sum_mul, mul_comm, he]
    unfold F
    rw [phase_sum, norm_mul, norm_pow, hz, one_pow, one_mul]
  choose u hu he using h
  refine ⟨backwardSum u L, backward_smooth hu L, ?_⟩
  let V := ∑ n ∈ range X, ∑ i ∈ range L, F (n + i) * u n
  let W := ∑ m ∈ Icc 1 X, F m * backwardSum u L m
  have hV : blockMass f X L z = V.re := by
    unfold V blockMass
    rw [Complex.re_sum]
    simp only [he]
  have hd : ‖V - W‖ ≤ 2 * (L : ℝ) ^ 2 := by
    unfold V W backwardSum
    simp only [mul_sum]
    rw [sum_comm, sum_comm (s := Icc 1 X), ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans
      ((sum_le_sum fun i hi => dual_endpoint F u hF hu X L i hi).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    exact le_of_eq (by ring)
  rw [hV]
  exact (Complex.re_le_norm _).trans ((norm_le_norm_sub_add V W).trans (by
    rw [add_comm]; exact add_le_add_right hd _))

private lemma smooth_step {a : ℕ → ℂ} {L : ℕ} (ha : SmoothWindow L a) (n p : ℕ) :
    ‖a (n + p) - a n‖ ≤ 2 * (p : ℝ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← Nat.add_assoc, Nat.cast_succ, mul_add, mul_one, add_comm (2 * _)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (a (n + p)) _).trans (add_le_add (ha.2 _) ih)

private lemma summation_by_parts {v : ℂ} (hv : ‖v‖ = 1) (g : ℕ → ℂ) {B D : ℝ}
    (hb : ∀ m, ‖g m‖ ≤ B) (hd : ∀ m, ‖g (m + 1) - g m‖ ≤ D) (Y : ℕ) :
    ‖1 - v‖ * ‖∑ m ∈ Icc 1 Y, g m * v ^ m‖ ≤ 2 * B + Y * D := by
  let u m := g m * v ^ m
  have hu (m : ℕ) : ‖u m‖ ≤ B := by simpa [u, norm_mul, hv] using hb m
  have he : (∑ m ∈ Icc 1 Y, (u m - u (m + 1))) = u 1 - u (Y + 1) := by
    rw [show Icc 1 Y = Ico 1 (Y + 1) by ext; simp, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have h := sum_range_sub (fun i => -u (1 + i)) Y
    simpa only [neg_sub_neg, add_zero, add_assoc, Nat.add_comm 1 Y] using h
  have hi (m : ℕ) : (1 - v) * (g m * v ^ m) =
      (u m - u (m + 1)) + (g (m + 1) - g m) * v ^ (m + 1) := by
    unfold u
    rw [pow_succ]
    ring
  rw [← norm_mul, mul_sum]
  simp only [hi, sum_add_distrib, he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hu _) (hu _))
  · have h (m : ℕ) : ‖(g (m + 1) - g m) * v ^ (m + 1)‖ ≤ D := by
      simpa [norm_mul, hv] using hd m
    simpa only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using
      norm_sum_le_of_le (Icc 1 Y) fun m _ => h m

private def amplitude (f : ArithmeticFunction ℂ) (a : ℕ → ℂ) (p m : ℕ) := f p * a (p * m)

private def dilate (f : ArithmeticFunction ℂ) (a : ℕ → ℂ) (z : ℂ) (X p m : ℕ) : ℂ :=
  if m ≤ X / p then amplitude f a p m * (z ^ p) ^ m else 0

private lemma amplitude_bound {f : ArithmeticFunction ℂ} (hb : ∀ n, ‖f n‖ ≤ 1) {a : ℕ → ℂ}
    {L : ℕ} (ha : SmoothWindow L a) (p m : ℕ) : ‖amplitude f a p m‖ ≤ L := by
  rw [amplitude, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (ha.1 _)

private lemma amplitude_step {f : ArithmeticFunction ℂ} (hb : ∀ n, ‖f n‖ ≤ 1) {a : ℕ → ℂ}
    {L : ℕ} (ha : SmoothWindow L a) (p m : ℕ) :
    ‖amplitude f a p (m + 1) - amplitude f a p m‖ ≤ 2 * p := by
  rw [amplitude, amplitude, ← mul_sub, Nat.mul_succ, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (smooth_step ha _ _)

private lemma amplitude_product_step {f : ArithmeticFunction ℂ} (hb : ∀ n, ‖f n‖ ≤ 1)
    {a : ℕ → ℂ} {L : ℕ} (ha : SmoothWindow L a) (p q m : ℕ) :
    ‖amplitude f a p (m + 1) * starRingEnd ℂ (amplitude f a q (m + 1)) -
      amplitude f a p m * starRingEnd ℂ (amplitude f a q m)‖ ≤
        2 * ((p : ℝ) + q) * L := by
  let b := amplitude f a
  have he : b p (m + 1) * starRingEnd ℂ (b q (m + 1)) - b p m * starRingEnd ℂ (b q m) =
      (b p (m + 1) - b p m) * starRingEnd ℂ (b q (m + 1)) +
      starRingEnd ℂ (b q (m + 1) - b q m) * b p m := by rw [map_sub]; ring
  unfold b at he
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, mul_add, add_mul]
  exact add_le_add (mul_le_mul (amplitude_step hb ha p m) (amplitude_bound hb ha _ _)
    (norm_nonneg _) (by positivity)) (mul_le_mul (amplitude_step hb ha q m)
      (amplitude_bound hb ha _ _) (norm_nonneg _) (by positivity))

private lemma cutoff_sum_dilate {A : Type} [AddCommMonoid A] (X Y : ℕ) (h : Y ≤ X) (g : ℕ → A) :
    (∑ m ∈ Icc 1 X, if m ≤ Y then g m else 0) = ∑ m ∈ Icc 1 Y, g m := by
  rw [← sum_filter]
  congr 1
  ext
  simp only [mem_filter, mem_Icc]
  omega

private lemma dilate_product (f : ArithmeticFunction ℂ) (a : ℕ → ℂ) (z : ℂ) (X p q : ℕ) :
    (∑ m ∈ Icc 1 X, dilate f a z X p m * starRingEnd ℂ (dilate f a z X q m)) =
      ∑ m ∈ Icc 1 (min (X / p) (X / q)),
        (amplitude f a p m * starRingEnd ℂ (amplitude f a q m)) *
          (z ^ p * starRingEnd ℂ (z ^ q)) ^ m := by
  rw [← cutoff_sum_dilate X _ ((min_le_left _ _).trans (Nat.div_le_self _ _))]
  refine sum_congr rfl fun m _ => ?_
  by_cases hp : m ≤ X / p <;> by_cases hq : m ≤ X / q <;>
    simp [dilate, le_min_iff, hp, hq, mul_pow]
  ring

private def crossCost (z : ℂ) (p q : ℕ) : ℝ :=
  (2 + 2 * ((p : ℝ) + q)) / ‖1 - z ^ p * starRingEnd ℂ (z ^ q)‖

private lemma crossCost_nonneg (z : ℂ) (p q : ℕ) : 0 ≤ crossCost z p q := by
  unfold crossCost
  positivity

private lemma cross_dilate {f : ArithmeticFunction ℂ} (hb : ∀ n, ‖f n‖ ≤ 1)
    {a : ℕ → ℂ} {L X : ℕ} (ha : SmoothWindow L a) (hX : L ≤ X) {z : ℂ} (hz : ‖z‖ = 1)
    (p q : ℕ) (hne : z ^ p ≠ z ^ q) :
    ‖∑ m ∈ Icc 1 X, dilate f a z X p m * starRingEnd ℂ (dilate f a z X q m)‖ ≤
      crossCost z p q * L * X := by
  let v := z ^ p * starRingEnd ℂ (z ^ q)
  have hv : ‖v‖ = 1 := by simp [v, hz]
  have hv' : 0 < ‖1 - v‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hne ?_)
    have h₀ : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
    apply mul_right_cancel₀ (show starRingEnd ℂ (z ^ q) ≠ 0 by simp [h₀])
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz, one_pow, one_pow,
      Complex.ofReal_one]
    exact h.symm
  rw [dilate_product, crossCost, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ hv', mul_comm]
  have hbound (m : ℕ) : ‖amplitude f a p m * starRingEnd ℂ (amplitude f a q m)‖ ≤ (L : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (amplitude_bound hb ha _ _) (amplitude_bound hb ha _ _)
      (norm_nonneg _) (by positivity)
  refine (summation_by_parts hv _ hbound (amplitude_product_step hb ha p q) _).trans ?_
  have hc : (min (X / p) (X / q) : ℕ) ≤ X := (min_le_left _ _).trans (Nat.div_le_self _ _)
  have hl : (L : ℝ) ≤ X := by exact_mod_cast hX
  have hc' : ((min (X / p) (X / q) : ℕ) : ℝ) ≤ X := by exact_mod_cast hc
  linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg L : (0 : ℝ) ≤ L),
    mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 2 * ((p : ℝ) + q) * L)]

private lemma diagonal_dilate {f : ArithmeticFunction ℂ} (hb : ∀ n, ‖f n‖ ≤ 1)
    {a : ℕ → ℂ} {L : ℕ} (ha : SmoothWindow L a) {z : ℂ} (hz : ‖z‖ = 1)
    (X : ℕ) (p : Nat.Primes) :
    ‖∑ m ∈ Icc 1 X, dilate f a z X p m * starRingEnd ℂ (dilate f a z X p m)‖ ≤
      (1 / (p : ℝ)) * X * L ^ 2 := by
  rw [dilate_product, min_self]
  have h (m : ℕ) : ‖(amplitude f a p m * starRingEnd ℂ (amplitude f a p m)) *
      (z ^ (p : ℕ) * starRingEnd ℂ (z ^ (p : ℕ))) ^ m‖ ≤ (L : ℝ) ^ 2 := by
    simp only [norm_mul, Complex.norm_conj, norm_pow, hz, one_pow, mul_one, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (amplitude_bound hb ha _ _) _
  refine (norm_sum_le_of_le _ fun m _ => h m).trans ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, one_div_mul_eq_div]
  rw [← hits_total p.property.pos]
  exact mul_le_mul_of_nonneg_right (hits_upper p.property.pos X) (sq_nonneg _)

private def totalCost (z : ℂ) (s : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ s, ∑ q ∈ s, crossCost z p q

private lemma dilate_energy {f : ArithmeticFunction ℂ} (hb : ∀ n, ‖f n‖ ≤ 1)
    {a : ℕ → ℂ} {L X : ℕ} (ha : SmoothWindow L a) (hX : L ≤ X) {z : ℂ} (hz : ‖z‖ = 1)
    (hinj : Function.Injective (fun m : ℕ => z ^ m)) (s : Finset Nat.Primes)
    (hL : totalCost z s ≤ L) :
    (∑ m ∈ Icc 1 X, ‖∑ p ∈ s, dilate f a z X p m‖ ^ 2) ≤
      (harmonicMass s + 1) * X * L ^ 2 := by
  let b (p : Nat.Primes) := dilate f a z X p
  have he (m : ℕ) : ‖∑ p ∈ s, b p m‖ ^ 2 =
      ∑ p ∈ s, ∑ q ∈ s, (b p m * starRingEnd ℂ (b q m)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum, sum_mul_sum]
    simp only [Complex.re_sum]
  have hu (p q : Nat.Primes) : (∑ m ∈ Icc 1 X, (b p m * starRingEnd ℂ (b q m)).re) ≤
      (if p = q then (1 / (p : ℝ)) * X * L ^ 2 else 0) + crossCost z p q * L * X := by
    rw [← Complex.re_sum]
    refine (Complex.re_le_norm _).trans ?_
    by_cases h : p = q
    · subst q
      rw [ite_eq_left rfl]
      exact (diagonal_dilate hb ha hz X p).trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (crossCost_nonneg _ _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    · rw [ite_eq_right h, zero_add]
      exact cross_dilate hb ha hX hz p q (fun e => h (Nat.Primes.coe_nat_injective (hinj e)))
  change (∑ m ∈ Icc 1 X, ‖∑ p ∈ s, b p m‖ ^ 2) ≤ _
  simp only [he]
  rw [sum_comm]
  have hu' := sum_le_sum (s := s) fun p _ => sum_le_sum (s := s) fun q _ => hu p q
  refine le_trans (le_of_eq (sum_congr rfl fun _ _ => sum_comm)) (hu'.trans ?_)
  simp only [sum_add_distrib, sum_ite_eq, ← sum_mul]
  have hd : (∑ p ∈ s, if p ∈ s then (1 / (p : ℝ)) * X * L ^ 2 else 0) =
      harmonicMass s * X * L ^ 2 := by
    rw [harmonicMass, sum_mul, sum_mul]
    exact sum_congr rfl fun p hp => ite_eq_left hp
  rw [hd]
  change harmonicMass s * X * L ^ 2 + totalCost z s * L * X ≤ _
  linarith only [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (L : ℝ) * X)]

private lemma dilate_cauchy {f : ArithmeticFunction ℂ} (hb : ∀ n, ‖f n‖ ≤ 1)
    {a : ℕ → ℂ} {L X : ℕ} (ha : SmoothWindow L a) (hX : L ≤ X) {z : ℂ} (hz : ‖z‖ = 1)
    (hinj : Function.Injective (fun m : ℕ => z ^ m)) (s : Finset Nat.Primes)
    (hL : totalCost z s ≤ L) {D : ℝ} (hD : 0 ≤ D) (hs : harmonicMass s + 1 ≤ D ^ 2) :
    ‖∑ p ∈ s, ∑ m ∈ Icc 1 (X / p), f m * (amplitude f a p m * (z ^ (p : ℕ)) ^ m)‖ ≤
      D * X * L := by
  let b m := ∑ p ∈ s, dilate f a z X p m
  have he (p : Nat.Primes) :
      (∑ m ∈ Icc 1 (X / p), f m * (amplitude f a p m * (z ^ (p : ℕ)) ^ m)) =
        ∑ m ∈ Icc 1 X, f m * dilate f a z X p m := by
    rw [← cutoff_sum_dilate X _ (Nat.div_le_self _ _)]
    simp only [dilate, mul_ite, mul_zero]
  simp only [he]
  rw [sum_comm]
  simp only [← mul_sum]
  have h (m : ℕ) : ‖f m * b m‖ ≤ ‖b m‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  refine (norm_sum_le_of_le (Icc 1 X) (fun m _ => h m)).trans (le_of_sq_le_sq ?_ (by positivity))
  have hc := sum_mul_sq_le_sq_mul_sq (Icc 1 X) (fun _ => (1 : ℝ)) (fun m => ‖b m‖)
  simp only [one_mul, one_pow, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one] at hc
  refine hc.trans ((mul_le_mul_of_nonneg_left (dilate_energy hb ha hX hz hinj s hL)
    (Nat.cast_nonneg X)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ (X : ℝ) ^ 2 * (L : ℝ) ^ 2)]

private lemma dilate_exception {f : ArithmeticFunction ℂ} (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) {a : ℕ → ℂ} {L : ℕ} (ha : SmoothWindow L a)
    {z : ℂ} (hz : ‖z‖ = 1) (X : ℕ) (p : Nat.Primes) :
    ‖(∑ m ∈ Icc 1 (X / p), f (p * m) * z ^ ((p : ℕ) * m) * a (p * m)) -
      ∑ m ∈ Icc 1 (X / p), f m * (amplitude f a p m * (z ^ (p : ℕ)) ^ m)‖ ≤
        2 * (1 / (p : ℝ) ^ 2) * X * L := by
  have h (m : ℕ) : ‖f (p * m) * z ^ ((p : ℕ) * m) * a (p * m) -
      f m * (amplitude f a p m * (z ^ (p : ℕ)) ^ m)‖ ≤ 2 * L * hit p m := by
    by_cases hpm : (p : ℕ) ∣ m
    · rw [hit, ite_eq_left hpm, mul_one]
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_pow, hz, one_pow, mul_one]
      rw [two_mul]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (ha.1 _))
        ((mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (amplitude_bound hb ha _ _))
    · rw [hm.map_mul_of_coprime (p.property.coprime_iff_not_dvd.mpr hpm), pow_mul, amplitude,
        hit, ite_eq_right hpm, mul_zero]
      convert (norm_zero (E := ℂ)).le using 2
      ring
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun m _ => h m).trans ?_
  rw [← mul_sum]
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
  have hh : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / p := by
    rw [le_div_iff₀ hp]; exact_mod_cast Nat.div_mul_le_self X (p : ℕ)
  refine (mul_le_mul_of_nonneg_left ((hits_upper p.property.pos (X / p)).trans
    (div_le_div_of_nonneg_right hh hp.le)) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

private lemma inverseSquare_primes : Summable fun p : Nat.Primes => 1 / (p : ℝ) ^ 2 := by
  have h := Nat.Primes.summable_rpow.mpr (by norm_num : -(2 : ℝ) < -1)
  refine h.congr fun p => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, one_div]

private lemma large_prime_weight {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset Nat.Primes) (D : ℝ), 0 < harmonicMass s ∧ 0 ≤ D ∧
      3 * harmonicMass s ≤ D ^ 2 ∧ harmonicMass s + 1 ≤ D ^ 2 ∧
      2 * (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤ D ∧ 3 * D ≤ δ * harmonicMass s := by
  let T := ∑' p : Nat.Primes, 1 / (p : ℝ) ^ 2
  obtain ⟨P, hP⟩ := big_prime_sum (max 1 (max (27 / δ ^ 2) (6 * T / δ)))
  let A := harmonicMass (initialPrimes P)
  change max 1 (max (27 / δ ^ 2) (6 * T / δ)) < A at hP
  obtain ⟨h₁, h₂, h₃⟩ := (show 1 < A ∧ 27 / δ ^ 2 < A ∧ 6 * T / δ < A by
    simpa only [max_lt_iff] using hP)
  have hA : 0 < A := by linarith
  have hs : 3 * A ≤ (δ * A / 3) ^ 2 := by
    have hu := (div_lt_iff₀ (by positivity : 0 < δ ^ 2)).mp h₂
    linarith only [mul_lt_mul_of_pos_right hu hA]
  refine ⟨initialPrimes P, δ * A / 3, hA, by positivity, hs, ?_, ?_, ?_⟩
  · exact (show A + 1 ≤ 3 * A by linarith).trans hs
  · have hu := (div_lt_iff₀ hδ).mp h₃
    have ht : (∑ p ∈ initialPrimes P, 1 / (p : ℝ) ^ 2) ≤ T :=
      inverseSquare_primes.sum_le_tsum _ (fun p _ => by positivity)
    linarith only [ht, hu]
  · exact le_of_eq (show 3 * (δ * A / 3) = δ * A by ring)

-- Separate the prime divisors of the summation variable and then use approximate
-- orthogonality of the prime dilations of the slowly weighted phase.
private lemma slow_katai (f : ArithmeticFunction ℂ) (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) (z : ℂ) (hz : ‖z‖ = 1) (hinj : Function.Injective (fun m : ℕ => z ^ m))
    {δ : ℝ} (hδ : 0 < δ) : ∃ L : ℕ, 0 < L ∧ ∀ᶠ X : ℕ in atTop,
      ∀ a : ℕ → ℂ, SmoothWindow L a →
        ‖∑ m ∈ Icc 1 X, f m * z ^ m * a m‖ ≤ δ * L * X := by
  obtain ⟨s, D, hA, hD, hs, hs', hsum, hδD⟩ := large_prime_weight hδ
  obtain ⟨L, hL⟩ := exists_nat_gt (totalCost z s)
  have hpos : 0 < L := by
    have hn : 0 ≤ totalCost z s :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => crossCost_nonneg _ _ _
    exact_mod_cast hn.trans_lt hL
  refine ⟨L, hpos, ?_⟩
  filter_upwards [eventually_ge_atTop s.card, eventually_ge_atTop L] with X hX hXL a ha
  let g (m : ℕ) := f m * z ^ m * a m
  have hg (m : ℕ) : ‖g m‖ ≤ L := by
    simp only [g, norm_mul, norm_pow, hz, one_pow, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (ha.1 m)
  let U := ∑ p ∈ s, ∑ m ∈ Icc 1 (X / p), g (p * m)
  let V := ∑ p ∈ s, ∑ m ∈ Icc 1 (X / p), f m * (amplitude f a p m * (z ^ (p : ℕ)) ^ m)
  have hw : ‖(harmonicMass s : ℂ) * (∑ m ∈ Icc 1 X, g m) - U‖ ≤ D * X * L :=
    weighted_omega_error s hX hD hs g hg
  have he : ‖U - V‖ ≤ D * X * L := by
    unfold U V g
    rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le _ fun p _ => dilate_exception hm hb ha hz X p).trans ?_
    rw [← sum_mul, ← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hv : ‖V‖ ≤ D * X * L := dilate_cauchy hb ha hXL hz hinj s hL.le hD hs'
  have hu := (norm_le_norm_sub_add U V).trans (add_le_add he hv)
  have ht := (norm_le_norm_sub_add _ U).trans (add_le_add hw hu)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le] at ht
  apply le_of_mul_le_mul_left _ hA
  refine ht.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hδD (by positivity : 0 ≤ (X : ℝ) * L)]

section Periodic

-- Test against slowly varying weights, allowing an arbitrary endpoint up to X.
private def Cancels (f : ArithmeticFunction ℂ) (g : ℕ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, OnGoodScales f (fun X =>
    ∀ Y ≤ X, ∀ a : ℕ → ℂ, SmoothWindow L a → ‖∑ n ∈ Icc 1 Y, g n * a n‖ ≤ δ * L * X)

variable {f : ArithmeticFunction ℂ} {g : ℕ → ℂ}

private lemma Cancels.mul_const (h : Cancels f g) (c : ℂ) : Cancels f (fun n => c * g n) := by
  intro δ hδ
  have hc : 0 < ‖c‖ + 1 := by positivity
  filter_upwards [h _ (div_pos hδ hc)] with L hL
  obtain ⟨Q, B, h⟩ := hL
  refine ⟨Q, B, ?_⟩
  filter_upwards [h] with X hX hfit Y hY a ha
  simp only [mul_assoc c, ← mul_sum, norm_mul]
  refine (mul_le_mul_of_nonneg_left (hX hfit Y hY a ha) (norm_nonneg c)).trans ?_
  have he : ‖c‖ * (δ / (‖c‖ + 1)) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hc]
    linarith
  rw [← mul_assoc, ← mul_assoc]
  gcongr

private lemma cancels_sum {A : Type} (s : Finset A) (G : A → ℕ → ℂ)
    (h : ∀ i ∈ s, Cancels f (G i)) : Cancels f (fun n => ∑ i ∈ s, G i n) := by
  intro δ hδ
  let η := δ / (s.card + 1 : ℝ)
  have hη : 0 < η := by unfold η; positivity
  have he := (eventually_all_finite s.finite_toSet).mpr fun i hi => h i hi η hη
  filter_upwards [he] with L hL
  obtain ⟨Q, B, hQ⟩ := onGoodScales_finset (f := f) s
    (fun i X => ∀ Y ≤ X, ∀ a : ℕ → ℂ, SmoothWindow L a →
      ‖∑ n ∈ Icc 1 Y, G i n * a n‖ ≤ η * L * X) hL
  refine ⟨Q, B, ?_⟩
  filter_upwards [hQ] with X hX hfit Y hY a ha
  simp only [sum_mul]
  rw [sum_comm]
  refine (norm_sum_le_of_le _ fun i hi => hX hfit i hi Y hY a ha).trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
  have hc : (s.card : ℝ) * η ≤ δ := by
    unfold η
    rw [← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    linarith
  gcongr

private lemma Cancels.dilated (h : Cancels f g) {d : ℕ} (hd : 0 < d) :
    Cancels f (fun n => if d ∣ n then g (n / d) else 0) := by
  intro δ hδ
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  filter_upwards [h _ (div_pos hδ hd')] with L hL
  obtain ⟨Q, B, hQ⟩ := hL
  refine ⟨Q, B, ?_⟩
  filter_upwards [hQ] with X hX hfit Y hY a ha
  let b (m : ℕ) := a (d * m) / (d : ℂ)
  have hb : SmoothWindow L b := by
    constructor
    · intro n
      unfold b
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) (by exact_mod_cast hd : (1 : ℝ) ≤ d)).trans (ha.1 _)
    · intro n
      unfold b
      rw [← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ hd', Nat.mul_succ]
      exact smooth_step ha _ _
  have he : (∑ n ∈ Icc 1 Y, (if d ∣ n then g (n / d) else 0) * a n) =
      (d : ℂ) * ∑ m ∈ Icc 1 (Y / d), g m * b m := by
    simp only [ite_mul, zero_mul]
    rw [sum_over_dvd (fun n => g (n / d) * a n) hd, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold b
    rw [Nat.mul_div_cancel_left _ hd]
    field_simp
  rw [he, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left
    (hX hfit _ ((Nat.div_le_self Y d).trans hY) b hb) hd'.le).trans ?_
  exact le_of_eq (by field_simp)

private lemma cancels_of_approx (h : ∀ δ : ℝ, 0 < δ → ∃ g' : ℕ → ℂ,
    Cancels f g' ∧ ∀ Y : ℕ, (∑ n ∈ Icc 1 Y, ‖g n - g' n‖) ≤ δ * Y) : Cancels f g := by
  intro δ hδ
  obtain ⟨g', hc, he⟩ := h _ (half_pos hδ)
  filter_upwards [hc _ (half_pos hδ)] with L hL
  obtain ⟨Q, B, hQ⟩ := hL
  refine ⟨Q, B, ?_⟩
  filter_upwards [hQ] with X hX hfit Y hY a ha
  have hbound : ‖(∑ n ∈ Icc 1 Y, g n * a n) - ∑ n ∈ Icc 1 Y, g' n * a n‖ ≤ δ / 2 * X * L := by
    rw [← sum_sub_distrib]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((he Y).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hY) (half_pos hδ).le)) (Nat.cast_nonneg _))
    rw [sum_mul]
    refine norm_sum_le_of_le _ fun n _ => ?_
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (ha.1 _) (norm_nonneg _)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hbound (hX hfit Y hY a ha)).trans
    (le_of_eq (by ring)))

private def liftedPhase (q : ℕ) (z : ℂ) (n : ℕ) : ℂ := if n.Coprime q then z ^ n else 0

private lemma periodic_expansion {q : ℕ} [NeZero q] {z : ℂ} (hz : z ^ q = 1) :
    ∃ c : DirichletCharacter ℂ q → ℂ, ∀ n : ℕ,
      liftedPhase q z n = ∑ χ : DirichletCharacter ℂ q, c χ * χ (n : ZMod q) := by
  classical
  let w (u : (ZMod q)ˣ) := z ^ (u : ZMod q).val / (q.totient : ℂ)
  refine ⟨fun χ => ∑ u : (ZMod q)ˣ, w u * χ (u : ZMod q)⁻¹, fun n => ?_⟩
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit _)]
  unfold liftedPhase
  split
  · rename_i hn
    let u := ZMod.unitOfCoprime n hn
    rw [sum_eq_single u]
    · have ht : (q.totient : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
      rw [ite_eq_left (show (u : ZMod q) = n from rfl)]
      unfold w
      rw [div_mul_cancel₀ _ ht]
      change z ^ n = z ^ (n : ZMod q).val
      rw [ZMod.val_natCast]
      exact (show z ^ (n % q) = z ^ n by
        calc
          _ = z ^ (n % q) * (z ^ q) ^ (n / q) := by rw [hz, one_pow, mul_one]
          _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]).symm
    · intro v _ hv
      rw [ite_eq_right (show (v : ZMod q) ≠ n from fun he => hv (Units.ext he)), mul_zero]
    · simp
  · rename_i hn
    refine (sum_eq_zero fun u _ => ?_).symm
    have hne : (u : ZMod q) ≠ n := fun he => hn ((ZMod.isUnit_iff_coprime n q).mp
      (he ▸ u.isUnit))
    rw [ite_eq_right hne, mul_zero]

private lemma split_index {q n k d : ℕ} (h : d ∣ q ^ k) (hd : d ∣ n)
    (hc : (n / d).Coprime q) : d = Nat.gcd n (q ^ k) := by
  have he := (hc.pow_right k).gcd_mul_right_cancel d
  rw [Nat.mul_div_cancel' hd, Nat.gcd_eq_left h] at he
  exact he.symm

private def truncatedPhase (f : ArithmeticFunction ℂ) (z : ℂ) (q k n : ℕ) : ℂ :=
  ∑ d ∈ (q ^ k).divisors, if d ∣ n then
    f d * (f (n / d) * liftedPhase q (z ^ d) (n / d)) else 0

private lemma truncated_eq (hm : f.IsMultiplicative) {q : ℕ} (hq : 0 < q)
    (z : ℂ) (k n : ℕ) : truncatedPhase f z q k n =
      if (n / n.gcd (q ^ k)).Coprime q then f n * z ^ n else 0 := by
  let d := n.gcd (q ^ k)
  have hd : d ∣ n := Nat.gcd_dvd_left _ _
  have he : d ∣ q ^ k := Nat.gcd_dvd_right _ _
  unfold truncatedPhase
  rw [sum_eq_single_of_mem d (Nat.mem_divisors.mpr ⟨he, (pow_pos hq _).ne'⟩), ite_eq_left hd,
    liftedPhase]
  · split
    · rename_i hc
      have hcop := ((hc.pow_right k).coprime_dvd_right he).symm
      rw [← pow_mul, ← mul_assoc, ← hm.map_mul_of_coprime hcop, Nat.mul_div_cancel' hd]
    · simp
  · intro b hb hne
    split
    · rename_i hbn
      have hc : ¬ (n / b).Coprime q := fun hp =>
        hne (split_index (Nat.mem_divisors.mp hb).1 hbn hp)
      simp [liftedPhase, hc]
    · rfl

private lemma bad_divisor {q n k : ℕ} (hq : 0 < q) (h : ¬ (n / n.gcd (q ^ k)).Coprime q) :
    ∃ p ∈ q.primeFactors, p ^ k ∣ n := by
  obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩, ?_⟩
  let d := n.gcd (q ^ k)
  have hd : d ∣ q ^ k := Nat.gcd_dvd_right _ _
  have hcop : (n / d).Coprime (q ^ k / d) := Nat.coprime_div_gcd_div_gcd
    (Nat.gcd_pos_of_pos_right _ (pow_pos hq _))
  have h' := (hcop.coprime_dvd_left hpn).pow_left k
  have he : p ^ k ∣ d * (q ^ k / d) := by
    rw [Nat.mul_div_cancel' hd]
    exact pow_dvd_pow_of_dvd hpq _
  exact (h'.dvd_of_dvd_mul_right he).trans (Nat.gcd_dvd_left _ _)

private lemma approximation_error (hm : f.IsMultiplicative) (hb : ∀ n, ‖f n‖ ≤ 1)
    {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ = 1) (k Y : ℕ) :
    (∑ n ∈ Icc 1 Y, ‖f n * z ^ n - truncatedPhase f z q k n‖) ≤
      q.primeFactors.card * ((Y : ℝ) / (2 : ℝ) ^ k) := by
  have he (n : ℕ) : ‖f n * z ^ n - truncatedPhase f z q k n‖ ≤
      ∑ p ∈ q.primeFactors, hit (p ^ k) n := by
    have hn (p : ℕ) : 0 ≤ hit (p ^ k) n := by unfold hit; split <;> norm_num
    rw [truncated_eq hm hq]
    split
    · rw [sub_self, norm_zero]
      exact sum_nonneg fun _ _ => hn _
    · rename_i hbad
      obtain ⟨p, hp, hpn⟩ := bad_divisor hq hbad
      refine le_trans ?_ (single_le_sum (f := fun p => hit (p ^ k) n) (fun j _ => hn j) hp)
      rw [hit, ite_eq_left hpn, sub_zero, norm_mul, norm_pow, hz, one_pow, mul_one]
      exact hb _
  refine (sum_le_sum fun n _ => he n).trans ?_
  rw [sum_comm]
  have h (p : ℕ) (hp : p ∈ q.primeFactors) :
      (∑ n ∈ Icc 1 Y, hit (p ^ k) n) ≤ (Y : ℝ) / (2 : ℝ) ^ k := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    refine (hits_upper (pow_pos hp'.pos k) Y).trans ?_
    rw [Nat.cast_pow]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp'.two_le) k)
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

private def twistFn (f : ArithmeticFunction ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ArithmeticFunction ℂ := ⟨fun n => f n * starRingEnd ℂ (χ (n : ZMod q)), by simp⟩

private lemma twistFn_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    twistFn f χ n = f n * starRingEnd ℂ (χ (n : ZMod q)) := rfl

private lemma twistFn_mult (hm : f.IsMultiplicative) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (twistFn f χ).IsMultiplicative := by
  refine ⟨by simp [twistFn_apply, hm.map_one], fun {m n} h => ?_⟩
  simp only [twistFn_apply, hm.map_mul_of_coprime h, Nat.cast_mul, map_mul]
  ring

private lemma twistFn_bound (hb : ∀ n, ‖f n‖ ≤ 1) {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖twistFn f χ n‖ ≤ 1 := by
  rw [twistFn_apply, norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (hb _)

private lemma lifted_cancels {q : ℕ} [NeZero q] (hf : ∀ χ : DirichletCharacter ℂ q,
    Cancels f (twistFn f χ)) {z : ℂ} (hz : z ^ q = 1) :
    Cancels f (fun n => f n * liftedPhase q z n) := by
  have he : (starRingEnd ℂ z) ^ q = 1 := by rw [← map_pow, hz, map_one]
  obtain ⟨c, hc⟩ := periodic_expansion he
  have heq (n : ℕ) : liftedPhase q z n =
      starRingEnd ℂ (∑ χ : DirichletCharacter ℂ q, c χ * χ (n : ZMod q)) := by
    rw [← hc]
    unfold liftedPhase
    split <;> simp
  let G (χ : DirichletCharacter ℂ q) (n : ℕ) := starRingEnd ℂ (c χ) * twistFn f χ n
  have hfun : (fun n => f n * liftedPhase q z n) = fun n => ∑ χ, G χ n := by
    funext n
    rw [heq, map_sum, mul_sum]
    refine sum_congr rfl fun χ _ => ?_
    rw [map_mul]
    unfold G
    rw [twistFn_apply, mul_left_comm]
  rw [hfun]
  exact cancels_sum _ G fun χ _ => (hf χ).mul_const _

private lemma periodic_cancels (hm : f.IsMultiplicative) (hb : ∀ n, ‖f n‖ ≤ 1)
    {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ = 1) (hp : z ^ q = 1)
    (hf : ∀ χ : DirichletCharacter ℂ q, Cancels f (twistFn f χ)) :
    Cancels f (fun n => f n * z ^ n) := by
  let : NeZero q := ⟨hq.ne'⟩
  refine cancels_of_approx fun ε hε => ?_
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((q.primeFactors.card : ℝ) / ε)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨truncatedPhase f z q k, ?_, fun Y => (approximation_error hm hb hq hz k Y).trans ?_⟩
  · unfold truncatedPhase
    refine cancels_sum (q ^ k).divisors _ ?_
    intro d hd
    have hd₀ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (pow_pos hq k)
    have hpow : (z ^ d) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hp, one_pow]
    exact ((lifted_cancels hf hpow).mul_const (f d)).dilated hd₀
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hk).le (Nat.cast_nonneg Y)]

private lemma periodic_of_twists (hm : f.IsMultiplicative) (hb : ∀ n, ‖f n‖ ≤ 1)
    {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ = 1) (hp : z ^ q = 1)
    (hf : ∀ χ : DirichletCharacter ℂ q, Cancels f (twistFn f χ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ OnGoodScales f (fun X => blockMass f X L z ≤ δ * L * X) := by
  obtain ⟨L, hL, h⟩ := ((eventually_gt_atTop 0).and
    (periodic_cancels hm hb hq hz hp hf _ (half_pos hδ))).exists
  obtain ⟨Q,B,hQ⟩ := h
  obtain ⟨K, hk⟩ := exists_nat_gt (4 * (L : ℝ) / δ)
  refine ⟨L, hL, Q, B, ?_⟩
  filter_upwards [hQ, eventually_ge_atTop K] with X hX hK hfit
  obtain ⟨a, ha, hbound⟩ := dual_window f hb hz X L
  have he := (div_lt_iff₀ hδ).mp (hk.trans_le (by exact_mod_cast hK : (K : ℝ) ≤ X))
  linarith only [hbound, hX hfit X le_rfl a ha,
    mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg L)]

private lemma weighted_shift_error (g : ℕ → ℂ) (hb : ∀ n, ‖g n‖ ≤ 1) {L : ℕ}
    (hL : 0 < L) {a : ℕ → ℂ} (ha : SmoothWindow L a) (Y i : ℕ) :
    ‖(∑ n ∈ Icc 1 Y, g n * a n) - ∑ n ∈ range Y, g (n + i) * a n‖ ≤
      2 * (i + 1 : ℝ) * L + 2 * i * Y := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  let u (m : ℕ) := g m * a m
  have h (m : ℕ) : ‖u m / (L : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one hl]
    unfold u
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (ha.1 _)
  have hshift (k : ℕ) : ‖(∑ n ∈ range Y, u n) - ∑ n ∈ range Y, u (n + k)‖ ≤
      2 * (k : ℝ) * L := by
    have he := shift_error h Y k
    simp only [div_eq_mul_inv, ← sum_mul, ← sub_mul, norm_mul, norm_inv,
      Complex.norm_natCast] at he
    rw [← div_eq_mul_inv] at he
    exact (div_le_iff₀ hl).mp he
  have h₁ : ‖(∑ n ∈ Icc 1 Y, g n * a n) - ∑ n ∈ range Y, u (n + i)‖ ≤
      2 * (i + 1 : ℝ) * L := by
    have he : (∑ n ∈ Icc 1 Y, g n * a n) = ∑ n ∈ range Y, u (n + 1) := by
      rw [show Icc 1 Y = Ico 1 (Y + 1) by ext; simp, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      simp only [add_comm 1, u]
    rw [he]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ range Y, u n) _).trans ?_
    have hh := hshift 1
    rw [norm_sub_rev, Nat.cast_one] at hh
    exact (add_le_add hh (hshift i)).trans (le_of_eq (by ring))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ range Y, u (n + i)) _).trans
    (add_le_add h₁ ?_)
  rw [← sum_sub_distrib, mul_comm _ (Y : ℝ)]
  have he (m : ℕ) : ‖u (m + i) - g (m + i) * a m‖ ≤ 2 * i := by
    unfold u
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (smooth_step ha _ _)
  simpa only [sum_const, card_range, nsmul_eq_mul] using norm_sum_le_of_le (range Y) fun n _ => he n

private lemma smooth_by_blocks (g : ℕ → ℂ) (hb : ∀ n, ‖g n‖ ≤ 1) {L M X Y : ℕ}
    (hL : 0 < L) (hY : Y ≤ X) {a : ℕ → ℂ} (ha : SmoothWindow L a) :
    (M : ℝ) * ‖∑ n ∈ Icc 1 Y, g n * a n‖ ≤
      M * (2 * (M : ℝ) * L + 2 * (M : ℝ) * X) + blockMass g X M 1 * L := by
  let S := ∑ n ∈ Icc 1 Y, g n * a n
  let V := ∑ i ∈ range M, ∑ n ∈ range Y, g (n + i) * a n
  have h₁ : ‖(M : ℂ) * S - V‖ ≤ M * (2 * (M : ℝ) * L + 2 * (M : ℝ) * X) := by
    unfold V
    rw [show (M : ℂ) * S = ∑ _i ∈ range M, S by simp, ← sum_sub_distrib]
    have he (i : ℕ) (hi : i ∈ range M) :
        ‖S - ∑ n ∈ range Y, g (n + i) * a n‖ ≤ 2 * (M : ℝ) * L + 2 * (M : ℝ) * X := by
      have hi' : (i : ℝ) + 1 ≤ M := by exact_mod_cast mem_range.mp hi
      have hi₀ : (i : ℝ) ≤ M := by linarith
      refine (weighted_shift_error g hb hL ha Y i).trans ?_
      gcongr
    simpa only [sum_const, card_range, nsmul_eq_mul] using norm_sum_le_of_le (range M) he
  have h₂ : ‖V‖ ≤ blockMass g X M 1 * L := by
    unfold V blockMass
    rw [sum_comm, sum_mul]
    refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg (range_mono hY) (fun _ _ _ => by positivity)))
    intro n _
    rw [← sum_mul, norm_mul]
    simp only [shortSum, one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left (ha.1 _) (norm_nonneg _)
  have h := (norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₂)
  rwa [norm_mul, Complex.norm_natCast] at h

section Mellin

open AddChar ZMod

private def tent (M i : ℕ) : ℝ := min (i : ℝ) (M - (i : ℝ))

private lemma tent_bounds {M i : ℕ} (hi : i ≤ M) : 0 ≤ tent M i ∧ tent M i ≤ M := by
  unfold tent
  have h : (i : ℝ) ≤ M := by exact_mod_cast hi
  exact ⟨le_min (Nat.cast_nonneg _) (sub_nonneg.mpr h), (min_le_left _ _).trans h⟩

private lemma tent_lip (M i : ℕ) : |tent M (i + 1) - tent M i| ≤ 1 := by
  unfold tent
  rw [Nat.cast_add, Nat.cast_one]
  rcases min_choice ((i : ℝ) + 1) (M - ((i : ℝ) + 1)) with h | h <;>
    rcases min_choice (i : ℝ) (M - (i : ℝ)) with he | he <;>
    rw [abs_le] <;> constructor <;> linarith [min_le_left (i : ℝ) (M - (i : ℝ)),
      min_le_right (i : ℝ) (M - (i : ℝ)), min_le_left ((i : ℝ) + 1) (M - ((i : ℝ) + 1)),
      min_le_right ((i : ℝ) + 1) (M - ((i : ℝ) + 1))]

private def tentMass (M : ℕ) : ℝ := M * ∑ i ∈ range M, tent M i ^ 2

private lemma tentMass_bound (M : ℕ) : tentMass M ≤ (M : ℝ) ^ 4 := by
  have h i (hi : i ∈ range M) := pow_le_pow_left₀ (tent_bounds (mem_range.mp hi).le).1
    (tent_bounds (mem_range.mp hi).le).2 2
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h) (Nat.cast_nonneg M)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

private lemma tentMass_lower (K : ℕ) : ((4 * K : ℕ) : ℝ) ^ 4 ≤ 64 * tentMass (4 * K) := by
  have hs : Ico K (2 * K) ⊆ range (4 * K) := by
    intro i hi
    rw [mem_range]; have := mem_Ico.mp hi; omega
  have h (i : ℕ) (hi : i ∈ Ico K (2 * K)) : (K : ℝ) ≤ tent (4 * K) i := by
    obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
    exact le_min (by exact_mod_cast hi₁) (le_sub_iff_add_le.mpr
      (by exact_mod_cast (show K + i ≤ 4 * K by omega)))
  have he := (sum_le_sum fun i hi => pow_le_pow_left₀ (Nat.cast_nonneg K) (h i hi) 2).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  rw [sum_const, Nat.card_Ico, show 2 * K - K = K by omega, nsmul_eq_mul] at he
  unfold tentMass
  have hm := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (4 * K) : (0 : ℝ) ≤ ↑(4 * K : ℕ))
  push_cast at hm ⊢
  linarith only [hm]

private def kernelPoly (M : ℕ) (z : ℂ) := ∑ i ∈ range M, (tent M i : ℂ) * z ^ i

private lemma kernel_diff (M : ℕ) (z : ℂ) :
    (1 - z) * kernelPoly M z = ∑ i ∈ range M, ((tent M (i + 1) - tent M i : ℝ) : ℂ) *
      z ^ (i + 1) := by
  let W (i : ℕ) := (tent M i : ℂ) * z ^ i
  have he : (∑ i ∈ range M, W (i + 1)) = kernelPoly M z := by
    have h := sum_range_succ' W M
    rw [sum_range_succ, show W 0 = 0 by simp [W, tent], show W M = 0 by simp [W, tent],
      add_zero, add_zero] at h
    exact h.symm
  rw [sub_mul, one_mul]
  simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  change kernelPoly M z - z * kernelPoly M z = (∑ i ∈ range M, W (i + 1)) - _
  rw [he, kernelPoly, mul_sum]
  congr 1
  refine sum_congr rfl fun _ _ => ?_
  rw [pow_succ]
  ring

variable {M : ℕ} [NeZero M]

private def tentWeight (z : ℂ) (k : ZMod M) := ‖kernelPoly M (z * stdAddChar k)‖ ^ 2

private lemma tent_total {z : ℂ} (hz : ‖z‖ = 1) : (∑ k : ZMod M, tentWeight z k) = tentMass M := by
  let a (i : ℕ) := (tent M i : ℂ) * z ^ i
  have h (k : ZMod M) : kernelPoly M (z * stdAddChar k) = shortSum a M 0 (stdAddChar k) := by
    simp only [kernelPoly, shortSum, zero_add, a, mul_pow, mul_assoc]
  simp only [tentWeight, h, grid_parseval a M 0 le_rfl, a, zero_add, norm_mul, norm_pow, hz,
    one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, tentMass]

private lemma tent_moment {z : ℂ} (hz : ‖z‖ = 1) :
    (∑ k : ZMod M, tentWeight z k * ‖1 - z * stdAddChar k‖ ^ 2) ≤ (M : ℝ) ^ 2 := by
  let a (i : ℕ) := ((tent M (i + 1) - tent M i : ℝ) : ℂ) * z ^ i
  have ha (i : ℕ) : ‖a i‖ ≤ 1 := by
    simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz, one_pow, mul_one]
    exact tent_lip _ _
  have he (k : ZMod M) : (1 - z * stdAddChar k) * kernelPoly M (z * stdAddChar k) =
      (z * stdAddChar k) * shortSum a M 0 (stdAddChar k) := by
    rw [kernel_diff, shortSum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ, mul_pow, zero_add]
    unfold a
    ring
  have h (k : ZMod M) : tentWeight z k * ‖1 - z * stdAddChar k‖ ^ 2 =
      ‖shortSum a M 0 (stdAddChar k)‖ ^ 2 := by
    rw [tentWeight, mul_comm, ← mul_pow, ← norm_mul, he, norm_mul, norm_mul, hz,
      norm_apply, one_mul, one_mul]
  simp only [h]
  rw [sq]
  exact grid_parseval_le a ha M 0 le_rfl

private lemma tent_first_moment {z : ℂ} (hz : ‖z‖ = 1) :
    (∑ k : ZMod M, tentWeight z k * ‖1 - z * stdAddChar k‖) ≤ (M : ℝ) ^ 3 := by
  let w (k : ZMod M) := ‖kernelPoly M (z * stdAddChar k)‖
  have he := sum_mul_sq_le_sq_mul_sq univ w (fun k => w k * ‖1 - z * stdAddChar k‖)
  simp only [← mul_assoc, ← sq, mul_pow] at he
  refine le_of_sq_le_sq (he.trans ?_) (by positivity)
  have h₁ := (tent_total (M := M) hz).le.trans (tentMass_bound M)
  exact (mul_le_mul h₁ (tent_moment hz) (sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)).trans (le_of_eq (by ring))

private lemma grid_dual (b : ZMod M → ℂ) {L : ℝ} (hb : ∀ k, ‖b k‖ ≤ L) :
    (∑ i ∈ range M, ‖∑ k : ZMod M, b k * stdAddChar k ^ i‖ ^ 2) ≤ ((M : ℝ) * L) ^ 2 := by
  let c (i : ℕ) := ∑ k, b k * stdAddChar k ^ i
  let a (i : ℕ) := starRingEnd ℂ (c i)
  let T := ∑ i ∈ range M, ‖c i‖ ^ 2
  have ht : 0 ≤ T := sum_nonneg fun i _ => sq_nonneg _
  have he : (T : ℂ) = ∑ k : ZMod M, b k * shortSum a M 0 (stdAddChar k) := by
    unfold T
    simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [shortSum, mul_sum, zero_add]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun i _ => ?_
    change c i * a i = _
    unfold c
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have hc : (∑ k : ZMod M, ‖shortSum a M 0 (stdAddChar k)‖ ^ 2) = M * T := by
    rw [grid_parseval a M 0 le_rfl]
    simp only [a, zero_add, Complex.norm_conj, T]
  have hd : T ≤ ∑ k, ‖b k‖ * ‖shortSum a M 0 (stdAddChar k)‖ := by
    rw [← Real.norm_of_nonneg ht, ← Complex.norm_real, he]
    simpa only [norm_mul] using norm_sum_le univ (fun k => b k * shortSum a M 0 (stdAddChar k))
  have hcs := (pow_le_pow_left₀ ht hd 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
  have hu : (∑ k : ZMod M, ‖b k‖ ^ 2) ≤ M * L ^ 2 := by
    simpa only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] using
      sum_le_sum (s := univ) fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hb k) 2
  rw [hc] at hcs
  change T ≤ _
  rcases ht.eq_or_lt with h | h
  · rw [← h]; exact sq_nonneg _
  apply le_of_mul_le_mul_right _ h
  exact (sq T).symm.le.trans (hcs.trans ((mul_le_mul_of_nonneg_right hu (by positivity)).trans
    (le_of_eq (by ring))))

private def chord (z : ℂ) (i j : ℕ) := z ^ i * starRingEnd ℂ (z ^ j)

private def gridSpectrum (s : Finset ℕ) (g v : ℕ → ℂ) (i j : ℕ) :=
  ∑ n ∈ s, g n * chord (v n) i j

private def synthesis (b : ZMod M → ℂ) (i j : ℕ) :=
  ∑ k, b k * chord (stdAddChar k) i j

private lemma synthesis_bound (b : ZMod M → ℂ) {L : ℝ} (hb : ∀ k, ‖b k‖ ≤ L) (j : ℕ) :
    (∑ i ∈ range M, ‖synthesis b i j‖ ^ 2) ≤ ((M : ℝ) * L) ^ 2 := by
  let b' (k : ZMod M) := b k * starRingEnd ℂ (stdAddChar k ^ j)
  have hb' (k : ZMod M) : ‖b' k‖ ≤ L := by
    unfold b'
    rw [norm_mul, Complex.norm_conj, norm_pow, norm_apply, one_pow, mul_one]
    exact hb _
  have he (i : ℕ) : synthesis b i j = ∑ k, b' k * stdAddChar k ^ i := by
    unfold synthesis chord b'
    exact sum_congr rfl fun k _ => by ring
  simp only [he]
  exact grid_dual b' hb'

private lemma kernel_expansion (M : ℕ) (z : ℂ) :
    (↑(‖kernelPoly M z‖ ^ 2) : ℂ) = ∑ j ∈ range M, ∑ i ∈ range M,
      (tent M i : ℂ) * tent M j * chord z i j := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, kernelPoly, map_sum,
    sum_mul_sum, sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_ofReal, chord]
  ring

private def interpolate (b : ZMod M → ℂ) (z : ℂ) := ∑ k, (tentWeight z k : ℂ) * b k

private lemma grid_factor (s : Finset ℕ) (g v : ℕ → ℂ) (b : ZMod M → ℂ) :
    (∑ n ∈ s, g n * interpolate b (v n)) = ∑ j ∈ range M, ∑ i ∈ range M,
      (tent M i : ℂ) * tent M j * gridSpectrum s g v i j * synthesis b i j := by
  have he (n : ℕ) (k : ZMod M) : g n * ((tentWeight (v n) k : ℂ) * b k) =
      ∑ j ∈ range M, ∑ i ∈ range M, (tent M i : ℂ) * tent M j *
        (g n * chord (v n) i j) * (b k * chord (stdAddChar k) i j) := by
    rw [tentWeight, kernel_expansion]
    simp only [sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    simp only [chord, mul_pow, map_mul]
    ring
  unfold interpolate
  simp only [mul_sum, he]
  have hswap (n : ℕ) : (∑ k : ZMod M, ∑ j ∈ range M, ∑ i ∈ range M,
      (tent M i : ℂ) * tent M j * (g n * chord (v n) i j) *
        (b k * chord (stdAddChar k) i j)) = ∑ j ∈ range M, ∑ i ∈ range M,
      (tent M i : ℂ) * tent M j * (g n * chord (v n) i j) * synthesis b i j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    simp only [← mul_sum, synthesis]
  simp only [hswap]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [← sum_mul, ← mul_sum, gridSpectrum]

private lemma grid_weighted_bound (s : Finset ℕ) (g v : ℕ → ℂ) (b : ZMod M → ℂ)
    {L E : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E) (hb : ∀ k, ‖b k‖ ≤ L)
    (hs : ∀ j < M, (∑ i ∈ range M, ‖gridSpectrum s g v i j‖ ^ 2) ≤ E ^ 2) :
    ‖∑ n ∈ s, g n * interpolate b (v n)‖ ≤ M ^ 4 * L * E := by
  have hu (j : ℕ) (hj : j ∈ range M) :
      (∑ i ∈ range M, ‖gridSpectrum s g v i j‖ * ‖synthesis b i j‖) ≤ E * (M * L) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul (hs j (mem_range.mp hj))
      (synthesis_bound b hb j) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have hw (j : ℕ) (hj : j ∈ range M) : ‖∑ i ∈ range M, (tent M i : ℂ) * tent M j *
      gridSpectrum s g v i j * synthesis b i j‖ ≤ (M : ℝ) ^ 2 * (E * (M * L)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu j hj) (sq_nonneg _))
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun i hi => ?_
    obtain ⟨hi₀, hi₁⟩ := tent_bounds (mem_range.mp hi).le
    obtain ⟨hj₀, hj₁⟩ := tent_bounds (mem_range.mp hj).le
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hi₀, Real.norm_of_nonneg hj₀]
    rw [mul_assoc (tent M i * tent M j), sq]
    gcongr
  rw [grid_factor]
  refine (norm_sum_le_of_le _ hw).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

-- Sample the weight at the closest point of the finite set to each grid node.
private lemma sample_grid (s : Finset ℕ) (a v : ℕ → ℂ) {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hb : ∀ n, ‖a n‖ ≤ L) (hv : ∀ n ∈ s, ‖v n‖ = 1)
    (h : ∀ n ∈ s, ∀ m ∈ s, ‖a n - a m‖ ≤ C * ‖v n - v m‖) :
    ∃ b : ZMod M → ℂ, (∀ k, ‖b k‖ ≤ L) ∧ ∀ n ∈ s,
      ‖(tentMass M : ℂ) * a n - interpolate b (v n)‖ ≤ 2 * C * M ^ 3 := by
  classical
  have hex (k : ZMod M) : ∃ c : ℂ, ‖c‖ ≤ L ∧ ∀ n ∈ s,
      ‖a n - c‖ ≤ 2 * C * ‖1 - v n * stdAddChar k‖ := by
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := exists_min_image s (fun n => ‖1 - v n * stdAddChar k‖) hs
      refine ⟨a m, hb m, fun n hn => (h n hn m hm).trans ?_⟩
      have he : ‖v n - v m‖ ≤ 2 * ‖1 - v n * stdAddChar k‖ := by
        have he' := norm_sub_le_norm_sub_add_norm_sub (v n * stdAddChar k) 1 (v m * stdAddChar k)
        rw [← sub_mul, norm_mul, norm_apply, mul_one, norm_sub_rev (v n * _)] at he'
        linarith only [he', hmin n hn]
      linarith only [mul_le_mul_of_nonneg_left he hC]
    · exact ⟨0, by simpa using hL, fun n hn => (hs ⟨n,hn⟩).elim⟩
  choose b hb' hclose using hex
  refine ⟨b, hb', fun n hn => ?_⟩
  have ht : (tentMass M : ℂ) = ∑ k : ZMod M, (tentWeight (v n) k : ℂ) := by
    rw [← Complex.ofReal_sum, tent_total (hv n hn)]
  rw [ht, sum_mul, interpolate, ← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tent_first_moment (M := M) (hv n hn))
    (mul_nonneg (by norm_num) hC))
  rw [mul_sum]
  refine norm_sum_le_of_le _ fun k _ => ?_
  have hk : 0 ≤ tentWeight (v n) k := sq_nonneg _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk, mul_left_comm (2 * C)]
  exact mul_le_mul_of_nonneg_left (hclose k n hn) hk

private lemma sampled_bound (s : Finset ℕ) (a g v : ℕ → ℂ) {L C E : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hE : 0 ≤ E) (hg : ∀ n, ‖g n‖ ≤ 1) (hb : ∀ n, ‖a n‖ ≤ L)
    (hv : ∀ n ∈ s, ‖v n‖ = 1) (h : ∀ n ∈ s, ∀ m ∈ s, ‖a n - a m‖ ≤ C * ‖v n - v m‖)
    (hs : ∀ j < M, (∑ i ∈ range M, ‖gridSpectrum s g v i j‖ ^ 2) ≤ E ^ 2) :
    tentMass M * ‖∑ n ∈ s, g n * a n‖ ≤ s.card * (2 * C * M ^ 3) + M ^ 4 * L * E := by
  obtain ⟨b, h₁, h₂⟩ := sample_grid (M := M) s a v hL hC hb hv h
  have hn : 0 ≤ tentMass M := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [← Real.norm_of_nonneg hn, ← Complex.norm_real, ← norm_mul]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_
    (grid_weighted_bound s g v b hL hE h₁ hs))
  rw [mul_sum, ← sum_sub_distrib]
  have he (n : ℕ) (hn : n ∈ s) : ‖(tentMass M : ℂ) * (g n * a n) - g n * interpolate b (v n)‖ ≤
      2 * C * M ^ 3 := by
    rw [mul_left_comm, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg _)).trans (h₂ _ hn)
  simpa only [sum_const, nsmul_eq_mul] using norm_sum_le_of_le s he

private lemma exp_chord_low {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t ≤ 2 * ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ := by
  have htπ : t ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have h₁ := Real.mul_le_sin ht htπ
  have h₂ := Complex.im_le_norm (Complex.exp ((t : ℂ) * Complex.I) - 1)
  simp only [Complex.sub_im, Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, mul_zero,
    sub_zero, mul_one, add_zero, Real.exp_zero, one_mul] at h₂
  have hπ : 1 / 2 ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  linarith only [mul_le_mul_of_nonneg_right hπ ht, h₁, h₂]

private lemma log_chord {A x y X : ℝ} (hA : 1 ≤ A) (hy : 0 < y) (hyx : y ≤ x)
    (hx : x ≤ X) (hsmall : X ≤ A * y) :
    x - y ≤ 2 * A * X * ‖Complex.exp (((Real.log x - Real.log y) / A : ℝ) * Complex.I) - 1‖ := by
  have hp := hy.trans_le hyx
  have ha : 0 < A := by linarith
  have hd : 0 ≤ Real.log x - Real.log y := sub_nonneg.mpr (Real.log_le_log hy hyx)
  have hl : Real.log x - Real.log y ≤ A := by
    rw [← Real.log_div hp.ne' hy.ne']
    have hu := Real.log_le_sub_one_of_pos (div_pos hp hy)
    linarith only [hu, (div_le_iff₀ hy).mpr (hx.trans hsmall)]
  have h₁ := exp_chord_low (div_nonneg hd ha.le) ((div_le_one ha).mpr hl)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hy hp)
  rw [Real.log_div hy.ne' hp.ne'] at h₂
  have h₃ := (div_le_iff₀ ha).mp h₁
  have h₄ : x - y ≤ x * (Real.log x - Real.log y) := by
    have h' : (Real.log y - Real.log x) + 1 ≤ y / x := by linarith only [h₂]
    linarith only [(le_div_iff₀ hp).mp h']
  have hX : 0 ≤ X := hp.le.trans hx
  linarith only [h₄, mul_le_mul_of_nonneg_right hx hd, mul_le_mul_of_nonneg_left h₃ hX]

private def logarithmicArc (A : ℕ) := powerPhase (1 / A)

private lemma arc_separation {A X n m : ℕ} (hA : 0 < A) (hm : m ∈ Ioc (X / A) X)
    (hn : n ∈ Ioc (X / A) X) (h : m ≤ n) :
    ((n - m : ℕ) : ℝ) ≤ 2 * A * X * ‖logarithmicArc A n - logarithmicArc A m‖ := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hm).1
  have h₁ : X < m * A := (Nat.div_lt_iff_lt_mul hA).mp (mem_Ioc.mp hm).1
  have he : logarithmicArc A n =
      Complex.exp (((Real.log n - Real.log m) / A : ℝ) * Complex.I) * logarithmicArc A m := by
    unfold logarithmicArc powerPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hunit : ‖logarithmicArc A m‖ = 1 := phase_unit _ _
  rw [Nat.cast_sub h, he, ← sub_one_mul, norm_mul, hunit, mul_one]
  exact log_chord (by exact_mod_cast hA : (1 : ℝ) ≤ A) hm' (Nat.cast_le.mpr h)
    (Nat.cast_le.mpr (mem_Ioc.mp hn).2) (by exact_mod_cast (by rwa [mul_comm] : X < A * m).le)

private lemma smooth_arc {a : ℕ → ℂ} {L : ℕ} (ha : SmoothWindow L a) {A X : ℕ} (hA : 0 < A)
    (n : ℕ) (hn : n ∈ Ioc (X / A) X) (m : ℕ) (hm : m ∈ Ioc (X / A) X) :
    ‖a n - a m‖ ≤ 4 * (A : ℝ) * X * ‖logarithmicArc A n - logarithmicArc A m‖ := by
  have h (i j : ℕ) (hi : i ∈ Ioc (X / A) X) (hj : j ∈ Ioc (X / A) X) (hij : j ≤ i) :
      ‖a i - a j‖ ≤ 4 * (A : ℝ) * X * ‖logarithmicArc A i - logarithmicArc A j‖ := by
    have hl := smooth_step ha j (i - j)
    rw [Nat.add_sub_of_le hij] at hl
    linarith only [hl, arc_separation hA hj hi hij]
  rcases le_total n m with hnm | hmn
  · rw [norm_sub_rev, norm_sub_rev (logarithmicArc A n)]
    exact h m n hm hn hnm
  · exact h n m hn hm hmn

private lemma weighted_arc {X A L K : ℕ} (hA : 0 < A) (hk : 0 < K) {a g : ℕ → ℂ}
    (hg : ∀ n, ‖g n‖ ≤ 1) (ha : SmoothWindow L a) {η : ℝ} (hη : 0 < η)
    (hs : ∀ j < 4 * K, (∑ i ∈ range (4 * K),
      ‖gridSpectrum (Ioc (X / A) X) g (logarithmicArc A) i j‖ ^ 2) ≤ (η * X) ^ 2)
    (hk' : 8 * (A : ℝ) * X ≤ η * L * (4 * K)) :
    ‖∑ n ∈ Ioc (X / A) X, g n * a n‖ ≤ 128 * η * L * X := by
  let D := 4 * K
  let : NeZero D := ⟨by unfold D; omega⟩
  have hd : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have h := sampled_bound (M := D) (Ioc (X / A) X) a g (logarithmicArc A)
    (Nat.cast_nonneg L) (by positivity : 0 ≤ 4 * (A : ℝ) * X) (mul_nonneg hη.le
      (Nat.cast_nonneg X)) hg ha.1 (fun _ _ => phase_unit _ _) (smooth_arc ha hA) hs
  have he : ((Ioc (X / A) X).card : ℝ) * (2 * (4 * (A : ℝ) * X) * D ^ 3) ≤
      (D : ℝ) ^ 4 * L * (η * X) := by
    have hD : (D : ℝ) = 4 * K := by unfold D; push_cast; rfl
    rw [← hD] at hk'
    have hc : ((Ioc (X / A) X).card : ℝ) ≤ X := by
      rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le X (X / A)
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (X : ℝ) * D ^ 3)]
  have hl : (D : ℝ) ^ 4 ≤ 64 * tentMass D := tentMass_lower K
  apply le_of_mul_le_mul_left _ (pow_pos hd 4)
  refine (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans ?_
  linarith only [h, he]

private def dirichletValue (s : Finset ℕ) (g : ℕ → ℂ) (t : ℝ) :=
  ∑ n ∈ s, g n * powerPhase t n

private def bandMass (g : ℕ → ℂ) (X A D : ℕ) : ℝ :=
  ∑ k ∈ Icc (-(D : ℤ)) D, ‖dirichletValue (Ioc (X / A) X) g (k / (A : ℝ))‖ ^ 2

private lemma phase_integer (A i j n : ℕ) :
    chord (logarithmicArc A n) i j = powerPhase (((i : ℝ) - j) / A) n := by
  unfold chord logarithmicArc powerPhase
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_div₀, map_one, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]
  ring

private lemma band_dominates (g : ℕ → ℂ) {X A D j : ℕ} (hj : j < D) :
    (∑ i ∈ range D, ‖gridSpectrum (Ioc (X / A) X) g (logarithmicArc A) i j‖ ^ 2) ≤
      bandMass g X A D := by
  refine sum_le_sum_of_injOn (fun i => (i : ℤ) - (j : ℤ))
    (fun a _ b _ h => by dsimp only at h; omega) ?_ ?_ (fun _ _ _ => sq_nonneg _)
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    have := mem_range.mp hi
    rw [mem_Icc]
    omega
  · intro i _
    simp only [gridSpectrum, dirichletValue, phase_integer, Int.cast_sub, Int.cast_natCast, le_refl]

private lemma band_cancellation {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {A X L K : ℕ}
    (hA : 0 < A) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) (hcut : 4 ≤ δ * A)
    (hsize : 8 * (A : ℝ) * X ≤ δ / 512 * L * (4 * K))
    (hs : bandMass g X A (4 * K) ≤ (δ / 512 * X) ^ 2)
    (a : ℕ → ℂ) (ha : SmoothWindow L a) :
    ‖∑ n ∈ Icc 1 X, g n * a n‖ ≤ δ / 2 * L * X := by
  have harc := weighted_arc hA hK hg ha (show 0 < δ / 512 by positivity)
    (fun _ hj => (band_dominates g hj).trans hs) hsize
  have he : Icc 1 X = Ioc 0 (X / A) ∪ Ioc (X / A) X := by
    ext n
    simp only [mem_Icc, mem_union, mem_Ioc]
    have h₀ := Nat.div_le_self X A
    generalize X / A = m at *
    omega
  have hd : Disjoint (Ioc 0 (X / A)) (Ioc (X / A) X) := by
    exact disjoint_left.mpr fun _ hn hn' => (mem_Ioc.mp hn').1.not_ge (mem_Ioc.mp hn).2
  rw [he, sum_union hd]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le_of_le _ fun n _ =>
    show ‖g n * a n‖ ≤ (L : ℝ) by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hg _)).trans (ha.1 n))
        harc).trans ?_)
  rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  have h₁ : ((X / A : ℕ) : ℝ) * A ≤ X := by exact_mod_cast Nat.div_mul_le_self X A
  have h₂ : 4 * ((X / A : ℕ) : ℝ) ≤ δ * X := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hδ.le,
      mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg (X / A))]
  linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg L)]

end Mellin

private def phaseCost (g : ArithmeticFunction ℂ) (t : ℝ) (p : Nat.Primes) : ℝ :=
  (1 - (g p * ((p : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)).re) / (p : ℝ)

section BandSieve

private def logNode (A n : ℕ) : ℝ := Real.log n / (2 * Real.pi * A)

private lemma logNode_gap {A X n m : ℕ} (hA : 1 < A) (hX : 0 < X)
    (hn : n ∈ Ioc (X / A) X) (hm : m ∈ Ioc (X / A) X) (hlt : m < n) :
    1 / (8 * (A : ℝ) * X) ≤ logNode A n - logNode A m ∧
      logNode A n - logNode A m ≤ 1 / 2 := by
  have hp := Real.pi_pos
  have hA₀ : 0 < (A : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hA
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hm).1
  have hnm : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
  have hn₀ : (0 : ℝ) < n := by linarith
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast (mem_Ioc.mp hn).2
  have hXm : (X : ℝ) < m * (A : ℝ) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hA)).mp (mem_Ioc.mp hm).1
  have hlow : 1 / (X : ℝ) ≤ Real.log n - Real.log m := by
    have h := Real.log_le_sub_one_of_pos (div_pos hm₀ hn₀)
    rw [Real.log_div hm₀.ne' hn₀.ne'] at h
    refine (one_div_le_one_div_of_le hn₀ hnX).trans ?_
    have he := (div_le_one hn₀).mpr hnm
    rw [add_div] at he
    linarith
  have hhigh : Real.log n - Real.log m ≤ A := by
    rw [← Real.log_div hn₀.ne' hm₀.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hn₀ hm₀)).trans ?_
    linarith only [(div_lt_iff₀ hm₀).mpr (show (n : ℝ) < A * (m : ℝ) by linarith)]
  unfold logNode
  rw [← sub_div]
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right hlow (by positivity))
    rw [← div_mul_eq_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le
      (by positivity : 0 ≤ (A : ℝ) * X)]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hhigh, mul_le_mul_of_nonneg_right Real.pi_gt_three.le hA₀.le, hA₀]

private lemma logNode_sep {A X : ℕ} (hA : 1 < A) (hX : 0 < X)
    (r s : Ioc (X / A) X) (hrs : r ≠ s) :
    1 / (8 * (A : ℝ) * X) ≤
      ‖((logNode A r - logNode A s : ℝ) : AddCircle (1 : ℝ))‖ := by
  have h₀ : 0 ≤ 1 / (8 * (A : ℝ) * X) := by positivity
  have he : 1 / (8 * (A : ℝ) * X) ≤ |logNode A r - logNode A s| ∧
      |logNode A r - logNode A s| ≤ 1 / 2 := by
    rcases lt_or_gt_of_ne (show r.val ≠ s.val from fun h => hrs (Subtype.ext h)) with h | h
    · have hu := logNode_gap hA hX s.property r.property h
      rwa [abs_sub_comm, abs_of_nonneg (h₀.trans hu.1)]
    · have hu := logNode_gap hA hX r.property s.property h
      rwa [abs_of_nonneg (h₀.trans hu.1)]
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1 : ℝ) ≠ 0)).mpr (by simpa using he.2)]
  exact he.1

private lemma logNode_exp {A : ℕ} (hA : 1 < A) (i n : ℕ) :
    Complex.exp (((2 * Real.pi * (i * logNode A n) : ℝ) : ℂ) * Complex.I) =
      powerPhase ((i : ℝ) / A) n := by
  have hπ := Real.pi_ne_zero
  have hn : (A : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hA).ne'
  unfold logNode powerPhase
  congr 1
  push_cast
  have hπ' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ
  field_simp

private lemma log_dual {A X : ℕ} (hA : 1 < A) (hX : 0 < X) (N : ℕ) (b : ℕ → ℂ) :
    (∑ n ∈ Ioc (X / A) X, ‖∑ i ∈ range N, b i * powerPhase ((i : ℝ) / A) n‖ ^ 2) ≤
      (N + 12 * (A : ℝ) * X) * ∑ i ∈ range N, ‖b i‖ ^ 2 := by
  let s := Ioc (X / A) X
  let d := 1 / (8 * (A : ℝ) * X)
  have h₀ : 0 < A := by omega
  have hd : 0 < d := by unfold d; positivity
  have h := MathlibExt.NumberTheory.PrimeCounting.weightedLargeSieve (ι := s) N
    (fun r => logNode A r) (fun _ => d) b (fun _ => hd) (logNode_sep hA hX)
  have he : 3 / (2 * d) = 12 * (A : ℝ) * X := by unfold d; field_simp; ring
  simp only [he, logNode_exp hA, ← mul_sum] at h
  have hh : 0 < N + 12 * (A : ℝ) * X := by positivity
  rw [inv_mul_le_iff₀ hh] at h
  rw [← sum_attach]
  exact h

private lemma log_primal {A X : ℕ} (hA : 1 < A) (hX : 0 < X) (N : ℕ) (g : ℕ → ℂ) :
    (∑ i ∈ range N, ‖dirichletValue (Ioc (X / A) X) g ((i : ℝ) / A)‖ ^ 2) ≤
      (N + 12 * (A : ℝ) * X) * ∑ n ∈ Ioc (X / A) X, ‖g n‖ ^ 2 := by
  let s := Ioc (X / A) X
  let F i := dirichletValue s g ((i : ℝ) / A)
  let b (i : ℕ) := starRingEnd ℂ (F i)
  let V (n : ℕ) := ∑ i ∈ range N, b i * powerPhase ((i : ℝ) / A) n
  let E := ∑ i ∈ range N, ‖F i‖ ^ 2
  have h₀ : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have he : (E : ℂ) = ∑ n ∈ s, g n * V n := by
    unfold E
    simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, V, mul_sum]
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun i _ => ?_
    change F i * b i = _
    unfold F dirichletValue
    rw [sum_mul]
    exact sum_congr rfl fun n _ => by ring
  have h₁ : E ≤ ∑ n ∈ s, ‖g n‖ * ‖V n‖ := by
    rw [← Real.norm_of_nonneg h₀, ← Complex.norm_real, he]
    simpa only [norm_mul] using norm_sum_le s (fun n => g n * V n)
  have h₂ := (pow_le_pow_left₀ h₀ h₁ 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
  have h₃ : (∑ n ∈ s, ‖V n‖ ^ 2) ≤ (N + 12 * (A : ℝ) * X) * E := by
    simpa only [b, Complex.norm_conj] using log_dual hA hX N b
  change E ≤ _
  rcases h₀.eq_or_lt with h | h
  · rw [← h]; positivity
  apply le_of_mul_le_mul_right _ h
  rw [← sq]
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₃ (sum_nonneg fun _ _ => sq_nonneg _)).trans
    (le_of_eq (by unfold s; ring)))

private lemma band_sieve {A X : ℕ} (hA : 1 < A) (hX : 0 < X) (D : ℕ) (g : ℕ → ℂ) :
    bandMass g X A D ≤ (2 * D + 1 + 12 * (A : ℝ) * X) * ∑ n ∈ Ioc (X / A) X, ‖g n‖ ^ 2 := by
  let c := -(D : ℝ) / A
  let g' n := g n * powerPhase c n
  have he (i : ℕ) : dirichletValue (Ioc (X / A) X) g' ((i : ℝ) / A) =
      dirichletValue (Ioc (X / A) X) g (((i : ℤ) - D : ℤ) / (A : ℝ)) := by
    refine sum_congr rfl fun n _ => ?_
    simp only [g', powerPhase, ← mul_assoc]
    rw [mul_assoc, ← Complex.exp_add]
    unfold c
    congr 2
    push_cast
    ring
  have hsum := log_primal hA hX (2 * D + 1) g'
  simp only [he, g', norm_mul, phase_unit, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat] at hsum
  refine le_trans (le_of_eq ?_) hsum
  unfold bandMass
  symm
  refine sum_bij' (fun i _ => (i : ℤ) - D) (fun j _ => (j + D).toNat) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
  · intro i hi; rw [mem_Icc] at hi; rw [mem_range]; omega
  · intro i _; omega
  · intro i hi; rw [mem_Icc] at hi; omega

end BandSieve

section Rectangles

private def repeatedAt (s : Finset Nat.Primes) (n : ℕ) :=
  ∑ p ∈ s, hit ((p : ℕ) ^ 2) n

private def squareMass (s : Finset Nat.Primes) := ∑ p ∈ s, 1 / (p : ℝ) ^ 2

private lemma hit_square (p q : Nat.Primes) (X : ℕ) :
    (∑ n ∈ Icc 1 X, hit ((p : ℕ) ^ 2) n * hit ((q : ℕ) ^ 2) n) ≤
      X * (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) +
        (if p = q then X * (1 / (p : ℝ) ^ 2) else 0) := by
  by_cases h : p = q
  · subst q
    have he (n : ℕ) : hit ((p : ℕ) ^ 2) n * hit ((p : ℕ) ^ 2) n = hit ((p : ℕ) ^ 2) n := by
      unfold hit
      split <;> simp
    simp only [he, ite_true]
    refine (hits_upper (pow_pos p.property.pos 2) X).trans ?_
    rw [Nat.cast_pow, show (X : ℝ) * (1 / (p : ℝ) ^ 2) = (X : ℝ) / p ^ 2 by ring]
    exact le_add_of_nonneg_left (by positivity)
  have hc := (((Nat.coprime_primes p.property q.property).mpr
    (fun he => h (Subtype.ext he))).pow_left 2).pow_right 2
  have he (n : ℕ) : hit ((p : ℕ) ^ 2) n * hit ((q : ℕ) ^ 2) n =
      hit ((p : ℕ) ^ 2 * (q : ℕ) ^ 2) n := by
    have hd : (p : ℕ) ^ 2 * (q : ℕ) ^ 2 ∣ n ↔ (p : ℕ) ^ 2 ∣ n ∧ (q : ℕ) ^ 2 ∣ n :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [hit, hd]
    split_ifs <;> simp_all
  simp only [he, ite_eq_right h, add_zero]
  refine (hits_upper (Nat.mul_pos (pow_pos p.property.pos 2) (pow_pos q.property.pos 2)) X).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  exact le_of_eq (by ring)

private lemma repeated_second (s : Finset Nat.Primes) (X : ℕ) :
    (∑ n ∈ Icc 1 X, repeatedAt s n ^ 2) ≤ X * (squareMass s ^ 2 + squareMass s) := by
  simp only [sq (repeatedAt s _)]
  simp only [repeatedAt, sum_mul_sum]
  rw [sum_comm]
  have he := sum_le_sum (s := s) fun p _ => sum_le_sum (s := s) fun q _ => hit_square p q X
  refine le_trans (le_of_eq (sum_congr rfl fun _ _ => sum_comm)) (he.trans ?_)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_eq, squareMass]
  have hh : (∑ p ∈ s, if p ∈ s then (X : ℝ) * (1 / (p : ℝ) ^ 2) else 0) =
      ∑ p ∈ s, (X : ℝ) * (1 / (p : ℝ) ^ 2) := sum_congr rfl fun p hp => ite_eq_left hp
  rw [hh, ← mul_sum]
  exact le_of_eq (by ring)

-- A rectangle has a prime coordinate and an interval of allowed cofactors. The
-- parameter W measures the number of integers lost at the two ends of the window.
private structure BoxCover (s : Finset Nat.Primes) (X A W : ℕ) where
  blocks : Finset ℕ
  box : ℕ → Finset Nat.Primes
  tail : ℕ → Finset ℕ
  disjoint : Set.PairwiseDisjoint (blocks : Set ℕ) box
  cover : blocks.biUnion box = s
  inside : ∀ j ∈ blocks, ∀ p ∈ box j, ∀ m ∈ tail j, (p : ℕ) * m ∈ Ioc (X / A) X
  exceptional : Finset ℕ
  size : exceptional.card ≤ W
  outside : ∀ n ∈ Ioc (X / A) X, n ∉ exceptional → ∀ j ∈ blocks, ∀ p ∈ box j,
    (p : ℕ) ∣ n → n / p ∈ tail j

variable {s : Finset Nat.Primes} {X A W : ℕ}

private def piece (g : ℕ → ℂ) (T : Finset ℕ) (p : Nat.Primes) (n : ℕ) : ℂ :=
  if (p : ℕ) ∣ n ∧ n / p ∈ T then g p * g (n / p) else 0

private def rectangle (g : ℕ → ℂ) (R : BoxCover s X A W) (n : ℕ) :=
  ∑ j ∈ R.blocks, ∑ p ∈ R.box j, piece g (R.tail j) p n

private def lossAt (R : BoxCover s X A W) (n : ℕ) (p : Nat.Primes) : ℝ :=
  2 * hit ((p : ℕ) ^ 2) n + if n ∈ R.exceptional then hit p n else 0

private lemma piece_error {g : ArithmeticFunction ℂ} (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) (R : BoxCover s X A W) (n : ℕ) (hn : n ∈ Ioc (X / A) X)
    (j : ℕ) (hj : j ∈ R.blocks) (p : Nat.Primes) (hp : p ∈ R.box j) :
    ‖(hit p n : ℂ) * g n - piece g (R.tail j) p n‖ ≤ lossAt R n p := by
  unfold piece lossAt hit
  by_cases hd : (p : ℕ) ∣ n
  · rw [ite_eq_left hd, Complex.ofReal_one, one_mul]
    by_cases hsq : (p : ℕ) ^ 2 ∣ n
    · rw [ite_eq_left hsq]
      refine (norm_sub_le _ _).trans ?_
      have h : ‖g p * g (n / p)‖ ≤ 1 := by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans (hb _)
      split_ifs <;> linarith [hb n, norm_zero (E := ℂ)]
    · rw [ite_eq_right hsq]
      have hc : (p : ℕ).Coprime (n / p) := p.property.coprime_iff_not_dvd.mpr fun h => by
        apply hsq
        rw [sq]
        exact (mul_dvd_mul_left _ h).trans (dvd_of_eq (Nat.mul_div_cancel' hd))
      rw [← hm.map_mul_of_coprime hc, Nat.mul_div_cancel' hd]
      by_cases he : n ∈ R.exceptional
      · split_ifs <;> simp only [sub_self, norm_zero, sub_zero, mul_zero, zero_add]
        · exact zero_le_one
        · exact hb n
      · simp [hd, he, R.outside n hn he j hj p hp hd]
  · have hsq : ¬(p : ℕ) ^ 2 ∣ n := fun h => hd ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h)
    simp [hd, hsq]

private lemma rectangle_pointwise {g : ArithmeticFunction ℂ} (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) (R : BoxCover s X A W) (n : ℕ) (hn : n ∈ Ioc (X / A) X) :
    ‖(harmonicMass s : ℂ) * g n - rectangle g R n‖ ≤
      2 * |omegaAt s n - harmonicMass s| + 2 * repeatedAt s n +
        if n ∈ R.exceptional then harmonicMass s else 0 := by
  have he (F : Nat.Primes → ℝ) : (∑ p ∈ s, F p) = ∑ j ∈ R.blocks, ∑ p ∈ R.box j, F p := by
    conv_lhs => rw [← R.cover, sum_biUnion R.disjoint]
  have hu : ‖(omegaAt s n : ℂ) * g n - rectangle g R n‖ ≤ ∑ p ∈ s, lossAt R n p := by
    rw [omegaAt, he, he (lossAt R n), rectangle]
    simp only [Complex.ofReal_sum, sum_mul, ← sum_sub_distrib]
    exact norm_sum_le_of_le _ fun j hj => norm_sum_le_of_le _ fun p hp =>
      piece_error hm hb R n hn j hj p hp
  have hv : (∑ p ∈ s, lossAt R n p) = 2 * repeatedAt s n +
      if n ∈ R.exceptional then omegaAt s n else 0 := by
    by_cases h : n ∈ R.exceptional <;>
      simp only [lossAt, h, ite_true, ite_false, sum_add_distrib, ← mul_sum, repeatedAt,
        omegaAt, add_zero]
  rw [hv] at hu
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((omegaAt s n : ℂ) * g n) _).trans ?_
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  refine (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hb _)) hu).trans ?_
  split <;> linarith [le_abs_self (omegaAt s n - harmonicMass s),
    abs_nonneg (omegaAt s n - harmonicMass s)]

private def rectError (R : BoxCover s X A W) (g : ℕ → ℂ) (n : ℕ) :=
  (harmonicMass s : ℂ) * g n - rectangle g R n

private lemma rectangle_mean_square {g : ArithmeticFunction ℂ} (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) (R : BoxCover s X A W) (hs : s.card ≤ X) :
    (∑ n ∈ Ioc (X / A) X, ‖rectError R g n‖ ^ 2) ≤
      36 * X * harmonicMass s + 12 * X * (squareMass s ^ 2 + squareMass s) +
        3 * W * harmonicMass s ^ 2 := by
  let a n := |omegaAt s n - harmonicMass s|
  let b n := repeatedAt s n
  let c n := if n ∈ R.exceptional then harmonicMass s else 0
  let I := Ioc (X / A) X
  have hpoint (n : ℕ) (hn : n ∈ I) : ‖rectError R g n‖ ^ 2 ≤
      12 * a n ^ 2 + 12 * b n ^ 2 + 3 * c n ^ 2 := by
    have hl : ‖rectError R g n‖ ≤ 2 * a n + 2 * b n + c n := rectangle_pointwise hm hb R n hn
    refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ?_
    linarith only [sq_nonneg (2 * a n - 2 * b n), sq_nonneg (2 * b n - c n),
      sq_nonneg (2 * a n - c n)]
  have hsub : I ⊆ Icc 1 X := fun n hn => mem_Icc.mpr
    ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2⟩
  have h₁ : (∑ n ∈ I, a n ^ 2) ≤ 3 * X * harmonicMass s := by
    simp only [a, sq_abs]
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (omega_variance s X hs)
  have h₂ : (∑ n ∈ I, b n ^ 2) ≤ X * (squareMass s ^ 2 + squareMass s) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans (repeated_second s X)
  have h₃ : (∑ n ∈ I, c n ^ 2) ≤ W * harmonicMass s ^ 2 := by
    simp only [c, ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card (show
      I.filter (fun n => n ∈ R.exceptional) ⊆ R.exceptional from fun _ h =>
        (mem_filter.mp h).2)).trans R.size)) (sq_nonneg _)
  refine (sum_le_sum hpoint).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  linarith only [h₁, h₂, h₃]

private def primeValue (g : ℕ → ℂ) (s : Finset Nat.Primes) (t : ℝ) :=
  ∑ p ∈ s, g p * powerPhase t p

private def boxValue (g : ℕ → ℂ) (R : BoxCover s X A W) (t : ℝ) :=
  ∑ j ∈ R.blocks, primeValue g (R.box j) t * dirichletValue (R.tail j) g t

private lemma piece_factor (g : ℕ → ℂ) (R : BoxCover s X A W) (t : ℝ)
    {j : ℕ} (hj : j ∈ R.blocks) {p : Nat.Primes} (hp : p ∈ R.box j) :
    dirichletValue (Ioc (X / A) X) (piece g (R.tail j) p) t =
      g p * powerPhase t p * dirichletValue (R.tail j) g t := by
  simp only [dirichletValue, piece, ite_mul, zero_mul]
  rw [← sum_filter, mul_sum]
  symm
  refine sum_bij (fun m _ => (p : ℕ) * m) ?_
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left p.property.pos h) ?_ ?_
  · exact fun m h => mem_filter.mpr ⟨R.inside j hj p hp m h, dvd_mul_right _ _,
      by rwa [Nat.mul_div_cancel_left _ p.property.pos]⟩
  · intro n hn
    obtain ⟨-, hd, hmem⟩ := mem_filter.mp hn
    exact ⟨_, hmem, Nat.mul_div_cancel' hd⟩
  · intro m h
    have hpos : 0 < m := Nat.pos_of_mul_pos_left
      (Nat.zero_lt_of_lt (mem_Ioc.mp (R.inside j hj p hp m h)).1)
    have he : powerPhase t (p * m) = powerPhase t p * powerPhase t m := by
      rw [powerPhase, powerPhase, powerPhase, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast p.property.ne_zero : (p : ℝ) ≠ 0)
          (by exact_mod_cast hpos.ne' : (m : ℝ) ≠ 0), Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [Nat.mul_div_cancel_left _ p.property.pos, he]
    ring

private lemma rectangle_factor (g : ℕ → ℂ) (R : BoxCover s X A W) (t : ℝ) :
    dirichletValue (Ioc (X / A) X) (rectangle g R) t = boxValue g R t := by
  simp only [dirichletValue, rectangle, sum_mul, boxValue, primeValue]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  exact sum_congr rfl fun p hp => piece_factor g R t hj hp

private lemma band_remainder {g : ArithmeticFunction ℂ} (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) (R : BoxCover s X A W) (hA : 1 < A) (hX : 0 < X)
    (hs : s.card ≤ X) (D : ℕ) :
    (∑ k ∈ Icc (-(D : ℤ)) D,
      ‖(harmonicMass s : ℂ) * dirichletValue (Ioc (X / A) X) g (k / (A : ℝ)) -
        boxValue g R (k / (A : ℝ))‖ ^ 2) ≤ (2 * D + 1 + 12 * (A : ℝ) * X) *
        (36 * X * harmonicMass s + 12 * X * (squareMass s ^ 2 + squareMass s) +
          3 * W * harmonicMass s ^ 2) := by
  have he (t : ℝ) : (harmonicMass s : ℂ) * dirichletValue (Ioc (X / A) X) g t -
      boxValue g R t = dirichletValue (Ioc (X / A) X) (rectError R g) t := by
    rw [← rectangle_factor]
    simp only [dirichletValue, rectError, mul_sum, ← sum_sub_distrib, sub_mul, mul_assoc]
  simp only [he]
  exact (band_sieve hA hX D (rectError R g)).trans (mul_le_mul_of_nonneg_left
    (rectangle_mean_square hm hb R hs) (by positivity))

end Rectangles

section Concentration

private def frequencies (D : ℕ) := Icc (-(D : ℤ)) D

private def sampled (g : ℕ → ℂ) (X A : ℕ) (k : ℤ) :=
  dirichletValue (Ioc (X / A) X) g (k / (A : ℝ))

private def massOn (g : ℕ → ℂ) (X A : ℕ) (E : Finset ℤ) :=
  ∑ k ∈ E, ‖sampled g X A k‖ ^ 2

-- Record the approximation error with its cost relative to the square of the prime mass.
private def affordable {s : Finset Nat.Primes} {X A W : ℕ} (_R : BoxCover s X A W)
    (D : ℕ) (ε : ℝ) : Prop :=
  0 < harmonicMass s ∧ s.card ≤ X ∧
  (2 * D + 1 + 12 * (A : ℝ) * X) *
    (36 * X * harmonicMass s + 12 * X * (squareMass s ^ 2 + squareMass s) +
      3 * W * harmonicMass s ^ 2) ≤ ε * harmonicMass s ^ 2 * X ^ 2

section LogBoxes

private def stepWidth (B : ℕ) : ℝ := Real.log (1 + 1 / (B : ℝ))

private def bucket (B : ℕ) (p : Nat.Primes) := ⌊Real.log p / stepWidth B⌋₊

private lemma width_pos {B : ℕ} (hB : 0 < B) : 0 < stepWidth B :=
  Real.log_pos (lt_add_of_pos_right _ (by positivity))

private lemma bucket_ratio {B : ℕ} (hB : 0 < B) {p q : Nat.Primes}
    (he : bucket B p = bucket B q) : B * (p : ℕ) ≤ (B + 1) * (q : ℕ) := by
  have hw := width_pos hB
  have h₀ : (0 : ℝ) < B := by exact_mod_cast hB
  have h₁ : (0 : ℝ) < p := by exact_mod_cast p.property.pos
  have h₂ : (0 : ℝ) < q := by exact_mod_cast q.property.pos
  have hl : Real.log p / stepWidth B < bucket B p + (1 : ℝ) := Nat.lt_floor_add_one _
  rw [he] at hl
  have hu : (bucket B q : ℝ) ≤ Real.log q / stepWidth B := Nat.floor_le
    (div_nonneg (Real.log_nonneg (by exact_mod_cast q.property.one_le)) hw.le)
  have hlog : Real.log p - Real.log q ≤ stepWidth B := by
    linarith only [(div_lt_iff₀ hw).mp hl, (le_div_iff₀ hw).mp hu]
  unfold stepWidth at hlog
  rw [← Real.log_div h₁.ne' h₂.ne', Real.log_le_log_iff (div_pos h₁ h₂)
    (by positivity), div_le_iff₀ h₂] at hlog
  have h : (B : ℝ) * p ≤ (B + 1 : ℝ) * q := by
    refine (mul_le_mul_of_nonneg_left hlog h₀.le).trans (le_of_eq ?_)
    field_simp
  exact_mod_cast h

private lemma bucket_twice {B : ℕ} (hB : 0 < B) {p q : Nat.Primes}
    (he : bucket B p = bucket B q) : (p : ℕ) ≤ 2 * (q : ℕ) := by
  apply Nat.le_of_mul_le_mul_left _ hB
  rw [← mul_assoc]
  exact (bucket_ratio hB he).trans (Nat.mul_le_mul_right _ (by omega))

private def bucketSet (s : Finset Nat.Primes) (B j : ℕ) := s.filter fun p => bucket B p = j

private def bucketTail (s : Finset Nat.Primes) (X A B j : ℕ) :=
  (Icc 1 X).filter fun m => ∀ p ∈ bucketSet s B j, (p : ℕ) * m ∈ Ioc (X / A) X

private def edges (X A B : ℕ) := Ioc (X / A) (X / A + X / B) ∪ Ioc (X - (X / B + 1)) X

private lemma edge_card (X A B : ℕ) : (edges X A B).card ≤ 2 * (X / B) + 1 := by
  refine (card_union_le _ _).trans ?_
  rw [Nat.card_Ioc, Nat.card_Ioc]
  generalize X / B = m
  omega

private lemma between_edges {X A B n : ℕ} (hB : 0 < B) (hn : n ∈ Ioc (X / A) X)
    (he : n ∉ edges X A B) : (B + 1) * (X / A) < B * n ∧ (B + 1) * n ≤ B * X := by
  have hl : X / A + X / B < n := lt_of_not_ge fun h => he
    (mem_union_left _ (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, h⟩))
  have hr : n ≤ X - (X / B + 1) := le_of_not_gt fun h => he
    (mem_union_right _ (mem_Ioc.mpr ⟨h, (mem_Ioc.mp hn).2⟩))
  have h₁ : X < B * (X / B + 1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div X B
    have := Nat.mod_lt X hB
    omega
  have h₂ : X ≤ (B + 1) * (X / B + 1) := h₁.le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have h₃ : X / A + (X / B + 1) ≤ n := by omega
  have h₄ := Nat.mul_le_mul_left B h₃
  rw [mul_add] at h₄
  constructor
  · rw [Nat.succ_mul]
    have := Nat.div_le_self X A
    omega
  · have hn₀ := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
    have hh : n + (X / B + 1) ≤ X := by omega
    have h₅ := Nat.mul_le_mul_left (B + 1) hh
    rw [mul_add, Nat.succ_mul B X] at h₅
    omega

private def geometricCover (s : Finset Nat.Primes) (X A B : ℕ) (hB : 0 < B) :
    BoxCover s X A (2 * (X / B) + 1) where
  blocks := s.image (bucket B)
  box := bucketSet s B
  tail := bucketTail s X A B
  disjoint := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun p hi hj =>
      hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  cover := by
    ext p
    constructor
    · intro hp
      obtain ⟨_, _, h⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp h).1
    · exact fun h => mem_biUnion.mpr ⟨_, mem_image_of_mem _ h, mem_filter.mpr ⟨h, rfl⟩⟩
  inside := fun j _ p hp m hm => (mem_filter.mp hm).2 p hp
  exceptional := edges X A B
  size := edge_card X A B
  outside := by
    intro n hn he j _ p hp hd
    obtain ⟨hl, hu⟩ := between_edges hB hn he
    have hn₀ := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₀ hd) p.property.pos,
      (Nat.div_le_self n _).trans (mem_Ioc.mp hn).2⟩, fun q hq => mem_Ioc.mpr ⟨?_, ?_⟩⟩
    · have h := Nat.mul_le_mul_right (n / p) (bucket_ratio hB
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
      rw [mul_assoc, Nat.mul_div_cancel' hd, mul_assoc] at h
      exact Nat.lt_of_mul_lt_mul_left (hl.trans_le h)
    · have h := Nat.mul_le_mul_right (n / p) (bucket_ratio hB
        ((mem_filter.mp hq).2.trans (mem_filter.mp hp).2.symm))
      rw [mul_assoc, mul_assoc, Nat.mul_div_cancel' hd] at h
      exact Nat.le_of_mul_le_mul_left (h.trans hu) hB

private lemma bucket_count (s : Finset Nat.Primes) (X A B : ℕ) (hB : 0 < B) {H : ℕ}
    (hH : ∀ p ∈ s, (p : ℕ) ≤ H) :
    ((geometricCover s X A B hB).blocks.card : ℝ) ≤ Real.log H / stepWidth B + 1 := by
  have hw := width_pos hB
  have hsub : s.image (bucket B) ⊆ range (⌊Real.log H / stepWidth B⌋₊ + 1) := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast p.property.pos) (by exact_mod_cast hH p hp)) hw.le)))
  have hbound := (card_le_card hsub).trans (card_range _).le
  change ((s.image (bucket B)).card : ℝ) ≤ _
  refine le_trans (Nat.cast_le.mpr hbound) ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (div_nonneg (Real.log_natCast_nonneg _) hw.le)) _

private lemma tail_range (s : Finset Nat.Primes) (X A B j : ℕ) {p : Nat.Primes}
    (hp : p ∈ bucketSet s B j) : bucketTail s X A B j ⊆ Ioc (X / p / A) (X / p) := by
  intro n hn
  obtain ⟨hl, hu⟩ := mem_Ioc.mp ((mem_filter.mp hn).2 p hp)
  rw [Nat.div_div_eq_div_mul, mul_comm (p : ℕ), ← Nat.div_div_eq_div_mul]
  exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul p.property.pos).mpr (by rwa [mul_comm]),
    (Nat.le_div_iff_mul_le p.property.pos).mpr (by rwa [mul_comm])⟩

private lemma affordable_of_large_mass {X A B D : ℕ} (hB : 0 < B) (hD : D ≤ X)
    (hX : B ≤ X) {s : Finset Nat.Primes} (hs : s.card ≤ X) {ε : ℝ}
    (hε : 0 < ε) (hA : 1 < A) (h₁ : 1800 * (A : ℝ) ≤ ε * harmonicMass s)
    (h₂ : 270 * (A : ℝ) ≤ ε * B) (h₃ : squareMass s ^ 2 + squareMass s ≤ harmonicMass s) :
    affordable (geometricCover s X A B hB) D ε := by
  have ha : 1 ≤ (A : ℝ) := by exact_mod_cast hA.le
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hB.trans_le hX
  have hm : 0 < harmonicMass s := pos_of_mul_pos_right (by linarith only [ha,h₁] :
    0 < ε * harmonicMass s) hε.le
  have hd : (D : ℝ) ≤ X := by exact_mod_cast hD
  have h₄ : 2 * D + 1 + 12 * (A : ℝ) * X ≤ 15 * A * (X : ℝ) := by
    linarith only [hd, hx, le_mul_of_one_le_left (Nat.cast_nonneg X : (0 : ℝ) ≤ X) ha]
  have hw : (((2 * (X / B) + 1 : ℕ) : ℝ) * B) ≤ 3 * X := by
    have hh : (2 * (X / B) + 1) * B ≤ 3 * X := by
      rw [add_mul, one_mul, mul_assoc]
      have := Nat.div_mul_le_self X B
      omega
    exact_mod_cast hh
  have he : 90 * (A : ℝ) * ↑(2 * (X / B) + 1 : ℕ) ≤ ε * X := by
    have hu := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (2 * (X / B) + 1))
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hB : 0 < (B : ℝ))
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg B),
      mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ ε * B)]
  refine ⟨hm, hs, (mul_le_mul h₄ (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 12 * (X : ℝ))) _) _) ?_
    (by positivity)).trans ?_⟩
  · have hnn : 0 ≤ squareMass s := sum_nonneg fun _ _ => by positivity
    positivity
  · linarith only [mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ (X : ℝ) ^ 2 * harmonicMass s by positivity),
      mul_le_mul_of_nonneg_right he (show 0 ≤ (X : ℝ) * harmonicMass s ^ 2 by positivity),
      show 0 ≤ (A : ℝ) * X ^ 2 * harmonicMass s by positivity]

end LogBoxes

private lemma norm_split (z w : ℂ) : ‖z‖ ^ 2 ≤ 2 * ‖z - w‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add z w) 2
  linarith only [h, sq_nonneg (‖z - w‖ - ‖w‖)]

private lemma mass_rectangle {s : Finset Nat.Primes} {X A W D : ℕ} {g : ArithmeticFunction ℂ}
    (hm : g.IsMultiplicative) (hb : ∀ n, ‖g n‖ ≤ 1) (hA : 1 < A) (hX : 0 < X)
    (R : BoxCover s X A W) {ε : ℝ} (hs : affordable R D ε)
    (E : Finset ℤ) (hE : E ⊆ frequencies D) :
    harmonicMass s ^ 2 * massOn g X A E ≤ 2 * (ε * harmonicMass s ^ 2 * X ^ 2) +
      2 * ∑ k ∈ E, ‖boxValue g R (k / (A : ℝ))‖ ^ 2 := by
  let V k := (harmonicMass s : ℂ) * sampled g X A k
  let B (k : ℤ) := boxValue g R (k / (A : ℝ))
  have h₁ : (∑ k ∈ E, ‖V k - B k‖ ^ 2) ≤ ε * harmonicMass s ^ 2 * X ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _)).trans ?_
    exact (band_remainder hm hb R hA hX hs.2.1 D).trans hs.2.2
  have h := sum_le_sum (s := E) fun k _ => norm_split (V k) (B k)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  refine le_trans ?_ (h.trans (add_le_add_left (mul_le_mul_of_nonneg_left h₁
    (by norm_num : (0 : ℝ) ≤ 2)) _))
  simp only [V, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le, mul_pow,
    ← mul_sum, massOn, le_refl]

private lemma small_rectangles {s : Finset Nat.Primes} {X A W D : ℕ} {g : ArithmeticFunction ℂ}
    (hm : g.IsMultiplicative) (hb : ∀ n, ‖g n‖ ≤ 1) (hA : 1 < A) (hX : 0 < X)
    (R : BoxCover s X A W) {ε : ℝ} (hs : affordable R D ε)
    (E : Finset ℤ) (hE : E ⊆ frequencies D)
    (h : (∑ k ∈ E, ‖boxValue g R (k / (A : ℝ))‖ ^ 2) ≤ ε * harmonicMass s ^ 2 * X ^ 2) :
    massOn g X A E ≤ 4 * ε * X ^ 2 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs.1)
  linarith only [mass_rectangle hm hb hA hX R hs E hE, h]

private lemma big_rectangle {s : Finset Nat.Primes} {X A W D : ℕ} {g : ArithmeticFunction ℂ}
    (hm : g.IsMultiplicative) (hb : ∀ n, ‖g n‖ ≤ 1) (hA : 1 < A) (hX : 0 < X)
    (R : BoxCover s X A W) {ε : ℝ} (hs : affordable R D ε)
    (E : Finset ℤ) (hE : E ⊆ frequencies D)
    (h : 4 * ε * X ^ 2 < massOn g X A E) :
    ∃ j ∈ R.blocks, ε * harmonicMass s ^ 2 * X ^ 2 < (R.blocks.card : ℝ) ^ 2 *
      ∑ k ∈ E, ‖primeValue g (R.box j) (k / (A : ℝ)) *
        dirichletValue (R.tail j) g (k / (A : ℝ))‖ ^ 2 := by
  by_contra! hbad
  refine h.not_ge (small_rectangles hm hb hA hX R hs E hE ?_)
  let F (j : ℕ) (k : ℤ) := primeValue g (R.box j) (k / (A : ℝ)) *
    dirichletValue (R.tail j) g (k / (A : ℝ))
  have hcs (k : ℤ) : ‖boxValue g R (k / (A : ℝ))‖ ^ 2 ≤
      R.blocks.card * ∑ j ∈ R.blocks, ‖F j k‖ ^ 2 := by
    have hc := sum_mul_sq_le_sq_mul_sq R.blocks (fun _ => (1 : ℝ)) (fun j => ‖F j k‖)
    simp only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one] at hc
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le R.blocks fun j => F j k) 2).trans hc
  have hsum := sum_le_sum (s := E) fun k _ => hcs k
  rw [← mul_sum, sum_comm (s := E) (t := R.blocks)] at hsum
  refine hsum.trans ?_
  have hn : 0 < R.blocks.card := by
    by_contra! he
    have hzero := card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
    have hu := R.cover
    simp only [hzero, biUnion_empty] at hu
    have hc : 0 < harmonicMass s := hs.1
    rw [← hu] at hc
    simp [harmonicMass] at hc
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : (0 : ℝ) < R.blocks.card)
  rw [← mul_assoc, ← sq, mul_sum]
  simpa only [sum_const, nsmul_eq_mul, F] using sum_le_sum hbad

-- Exceptionally large prime polynomials are the only obstacle to a reduction in frequency count.
private def permitsStep (g : ℕ → ℂ) (X A D : ℕ) (E E' : Finset ℤ) (ε : ℝ) : Prop :=
  E' ⊆ E ∧ ∃ (s : Finset Nat.Primes) (W : ℕ) (R : BoxCover s X A W), affordable R D ε ∧
    ∀ j ∈ R.blocks, (R.blocks.card : ℝ) ^ 2 * ∑ k ∈ E \ E',
      ‖primeValue g (R.box j) (k / (A : ℝ)) * dirichletValue (R.tail j) g (k / (A : ℝ))‖ ^ 2 ≤
        ε * harmonicMass s ^ 2 * X ^ 2

private lemma step_bound {g : ArithmeticFunction ℂ} (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) {X A D : ℕ} (hA : 1 < A) (hX : 0 < X) {E E' : Finset ℤ}
    (hE : E ⊆ frequencies D) {ε : ℝ} (h : permitsStep g X A D E E' ε) :
    massOn g X A E ≤ massOn g X A E' + 4 * ε * X ^ 2 := by
  obtain ⟨hsub, s, W, R, hs, hu⟩ := h
  have hh : massOn g X A (E \ E') ≤ 4 * ε * X ^ 2 := by
    by_contra! hlarge
    obtain ⟨j, hj, he⟩ := big_rectangle hm hb hA hX R hs (E \ E')
      (sdiff_subset.trans hE) hlarge
    exact he.not_ge (hu j hj)
  unfold massOn at *
  rw [← sum_sdiff hsub, add_comm]
  exact add_le_add_right hh _

private lemma chain_bound {g : ArithmeticFunction ℂ} (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) {X A D : ℕ} (hA : 1 < A) (hX : 0 < X)
    {E : ℕ → Finset ℤ} {c : ℕ → ℝ} {J : ℕ}
    (h₀ : E 0 = frequencies D) (h : ∀ i < J, permitsStep g X A D (E i) (E (i + 1)) (c i)) :
    E J ⊆ frequencies D ∧
      bandMass g X A D ≤ massOn g X A (E J) + 4 * (∑ i ∈ range J, c i) * X ^ 2 := by
  induction J with
  | zero => rw [h₀, range_zero, sum_empty, mul_zero, zero_mul, add_zero]; exact ⟨Subset.rfl, le_rfl⟩
  | succ J ih =>
    obtain ⟨hsub, hle⟩ := ih (fun i hi => h i (by omega))
    have hj := h J (by omega)
    refine ⟨hj.1.trans hsub, ?_⟩
    rw [sum_range_succ]
    linarith only [hle, step_bound hm hb hA hX hsub hj]

private def restrictedBox {s : Finset Nat.Primes} {X A W : ℕ} (g : ℕ → ℂ) (R : BoxCover s X A W)
    (E : Finset ℤ) (C : ℝ) : Prop :=
  ∃ U V : ℕ → ℝ, (∑ j ∈ R.blocks, U j * V j) ≤ C * harmonicMass s * X ∧
    ∀ j ∈ R.blocks, 0 ≤ U j ∧ 0 ≤ V j ∧
      (∑ k ∈ E, ‖primeValue g (R.box j) (k / (A : ℝ))‖ ^ 2) ≤ U j ^ 2 ∧
      (∑ k ∈ E, ‖dirichletValue (R.tail j) g (k / (A : ℝ))‖ ^ 2) ≤ V j ^ 2

private lemma box_l1 {s : Finset Nat.Primes} {X A W : ℕ} {g : ℕ → ℂ} {R : BoxCover s X A W}
    {E : Finset ℤ} {C : ℝ} (h : restrictedBox g R E C) :
    (∑ k ∈ E, ‖boxValue g R (k / (A : ℝ))‖) ≤ C * harmonicMass s * X := by
  obtain ⟨U,V,hb,h⟩ := h
  unfold boxValue
  refine (sum_le_sum fun k _ => norm_sum_le _ _).trans ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) hb
  intro j hj
  obtain ⟨hu,hv,h₁,h₂⟩ := h j hj
  simp only [norm_mul]
  refine le_of_sq_le_sq ?_ (mul_nonneg hu hv)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

private lemma cross_split (u v : ℂ) : ‖u‖ ^ 2 ≤ ‖u - v‖ ^ 2 + 2 * ‖u‖ * ‖v‖ := by
  have h := norm_le_norm_sub_add u v
  by_cases hh : ‖v‖ ≤ ‖u‖
  · have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hh) (sub_le_iff_le_add.mpr h) 2
    linarith only [hsq, sq_nonneg ‖v‖]
  · nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hh) (norm_nonneg u),
      sq_nonneg ‖u - v‖, sq_nonneg ‖u‖]

private lemma terminal_bound {s : Finset Nat.Primes} {X A W D : ℕ} {g : ArithmeticFunction ℂ}
    (hm : g.IsMultiplicative) (hb : ∀ n, ‖g n‖ ≤ 1) (hA : 1 < A) (hX : 0 < X)
    (R : BoxCover s X A W) {ε C δ : ℝ} (hδ : 0 < δ) (hs : affordable R D ε)
    (E : Finset ℤ) (hE : E ⊆ frequencies D) (hr : restrictedBox g R E C)
    (hsmall : ∀ k ∈ E, ‖sampled g X A k‖ ≤ δ * X) :
    massOn g X A E ≤ (ε + 2 * δ * C) * X ^ 2 := by
  let U k := (harmonicMass s : ℂ) * sampled g X A k
  let V (k : ℤ) := boxValue g R (k / (A : ℝ))
  have he : (∑ k ∈ E, ‖U k - V k‖ ^ 2) ≤ ε * harmonicMass s ^ 2 * X ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _)).trans
      ((band_remainder hm hb R hA hX hs.2.1 D).trans hs.2.2)
  have h (k : ℤ) (hk : k ∈ E) : ‖U k‖ ^ 2 ≤ ‖U k - V k‖ ^ 2 +
      2 * (harmonicMass s * (δ * X)) * ‖V k‖ := by
    refine (cross_split (U k) (V k)).trans (add_le_add_right ?_ _)
    have hu : ‖U k‖ ≤ harmonicMass s * (δ * X) := by
      unfold U
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      exact mul_le_mul_of_nonneg_left (hsmall k hk) hs.1.le
    gcongr
  have hh := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum] at hh
  have h₀ := hs.1
  have hv := hh.trans (add_le_add he (mul_le_mul_of_nonneg_left (box_l1 hr) (by positivity)))
  have hu : (∑ k ∈ E, ‖U k‖ ^ 2) = harmonicMass s ^ 2 * massOn g X A E := by
    simp only [U, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le, mul_pow,
      ← mul_sum, massOn]
  rw [hu] at hv
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs.1)
  exact hv.trans (le_of_eq (by ring))

private def primeBand (a b : ℕ) := initialPrimes (b + 1) \ initialPrimes (a + 1)

private lemma mem_band {a b : ℕ} {p : Nat.Primes} :
    p ∈ primeBand a b ↔ a < (p : ℕ) ∧ (p : ℕ) ≤ b := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp h
    exact ⟨Nat.lt_of_succ_le (not_lt.mp (fun he => h₂ (mem_initial.mpr he))),
      Nat.lt_succ_iff.mp (mem_initial.mp h₁)⟩
  · intro h
    exact Finset.mem_sdiff.mpr ⟨mem_initial.mpr (Nat.lt_succ_of_le h.2),
      fun h' => h.1.not_ge (Nat.lt_succ_iff.mp (mem_initial.mp h'))⟩

private lemma harmonic_band {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    harmonicMass (primeBand a b) + harmonicMass (primeBand b c) = harmonicMass (primeBand a c) := by
  have he : primeBand a b ∪ primeBand b c = primeBand a c := by
    ext; simp only [mem_union, mem_band]; omega
  have hd : Disjoint (primeBand a b) (primeBand b c) :=
    disjoint_left.mpr fun p hp hp' => (mem_band.mp hp').1.not_ge (mem_band.mp hp).2
  unfold harmonicMass
  rw [← sum_union hd, he]

private lemma theta_initial (N : ℕ) : Chebyshev.theta N =
    ∑ p ∈ initialPrimes (N + 1), Real.log (p : ℝ) := by
  have he : (initialPrimes (N + 1)).image (fun p : Nat.Primes => (p : ℕ)) =
      (Ioc 0 N).filter Nat.Prime := by
    ext p
    rw [mem_image, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q.property.pos, Nat.lt_succ_iff.mp (mem_initial.mp hq)⟩, q.property⟩
    · exact fun hp => ⟨⟨p, hp.2⟩, mem_initial.mpr (Nat.lt_succ_iff.mpr hp.1.2), rfl⟩
  rw [Chebyshev.theta, Nat.floor_natCast, ← he, sum_image]
  exact Nat.Primes.coe_nat_injective.injOn

private lemma band_lower (k : ℕ) :
    1 / (4 * ((k : ℝ) + 1) * Real.log 64) ≤ harmonicMass (primeBand (64 ^ k) (64 ^ (k + 1))) := by
  let x := 64 ^ k
  let y := 64 ^ (k + 1)
  have hx : 0 < x := by unfold x; positivity
  have hy : y = x * 64 := pow_succ _ _
  have hxy : x ≤ y := by omega
  have hlow := MetaMathlibExt.chebyshev_theta_gt_one_third y
    (by exact_mod_cast (show 3 ≤ y by omega))
  have hhi := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
  have hlog : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have h₁ : (y : ℝ) / 4 ≤ ∑ p ∈ primeBand x y, Real.log (p : ℝ) := by
    rw [primeBand, sum_sdiff_eq_sub (initial_mono (Nat.succ_le_succ hxy)),
      ← theta_initial, ← theta_initial]
    have he : (y : ℝ) = (x : ℝ) * 64 := by exact_mod_cast hy
    linarith only [he, hlow, hhi, mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg x),
      Nat.cast_nonneg (α := ℝ) x]
  have hy₀ : 0 < (y : ℝ) := by exact_mod_cast (hx.trans_le hxy)
  have h₂ : (y : ℝ) / 4 ≤ (y : ℝ) * Real.log y * harmonicMass (primeBand x y) := by
    refine h₁.trans ?_
    rw [harmonicMass, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp₀ : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
    have hp' : (p : ℝ) ≤ y := by exact_mod_cast (mem_band.mp hp).2
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hp₀, mul_comm (y : ℝ)]
    exact mul_le_mul (Real.log_le_log hp₀ hp') hp' hp₀.le
      (Real.log_nonneg (by exact_mod_cast (hx.trans_le hxy) : (1 : ℝ) ≤ y))
  have he : Real.log (y : ℝ) = (k + 1 : ℝ) * Real.log 64 := by
    unfold y
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    rfl
  rw [he] at h₂
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 64)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hy₀
  change (y : ℝ) * 1 ≤ (y : ℝ) * (harmonicMass (primeBand x y) * _)
  linarith only [h₂]

private lemma block_lower (m : ℕ) (hm : 0 < m) :
    1 / (8 * Real.log 64) ≤ harmonicMass (primeBand (64 ^ m) (64 ^ (2 * m))) := by
  let a := 1 / (8 * (m : ℝ) * Real.log 64)
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 64)
  have he (k : ℕ) (hk : k ≤ m) : (k : ℝ) * a ≤
      harmonicMass (primeBand (64 ^ m) (64 ^ (m + k))) := by
    induction k with
    | zero => simp [primeBand, harmonicMass]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc,
        ← harmonic_band (b := 64 ^ (m + k)) (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega))]
      refine add_le_add (ih (by omega)) (le_trans ?_ (band_lower _))
      unfold a
      refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ hlog.le)
      push_cast
      linarith only [show (k : ℝ) + 1 ≤ m by exact_mod_cast hk]
  have h := he m le_rfl
  rw [← two_mul] at h
  exact le_trans (le_of_eq (by unfold a; field_simp)) h

private lemma band_mass_large (m r : ℕ) (hm : 0 < m) :
    (r : ℝ) * (1 / (8 * Real.log 64)) ≤
      harmonicMass (primeBand (64 ^ m) (64 ^ (2 ^ r * m))) := by
  induction r with
  | zero => simp [primeBand, harmonicMass]
  | succ r ih =>
    have h₁ : m ≤ 2 ^ r * m := Nat.le_mul_of_pos_left m (by positivity)
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ', Nat.mul_assoc,
      ← harmonic_band (b := 64 ^ (2 ^ r * m)) (Nat.pow_le_pow_right (by decide) h₁)
        (Nat.pow_le_pow_right (by decide) (by omega))]
    exact add_le_add ih (block_lower _ (by positivity))

private lemma power_band (H : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ X : ℕ in atTop, ∃ s : Finset Nat.Primes,
      H ≤ harmonicMass s ∧ s.card ^ 4 ≤ X ∧
      ∀ p ∈ s, (p : ℕ) ^ 4 ≤ X ∧ X ≤ (p : ℕ) ^ k := by
  obtain ⟨r, hr⟩ := exists_nat_gt (H * (8 * Real.log 64))
  let b : ℕ := 2 ^ r
  let C : ℕ := 64 ^ (4 * b)
  have hb : 0 < b := by unfold b; positivity
  have hC : 1 < C := one_lt_pow₀ (by decide : 1 < (64 : ℕ)) (by omega)
  refine ⟨8 * b, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop C] with X hX
  have he := pow_unbounded_of_one_lt X hC
  have h := Nat.find_spec he
  have h₂ : 2 ≤ Nat.find he := by
    by_contra! ht
    exact h.not_ge ((Nat.pow_le_pow_right hC.le (by omega : Nat.find he ≤ 1)).trans
      (by simpa using hX))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find he ≠ 0)
  rw [hm] at h
  have hm₀ : 0 < m := by omega
  have h₀ : C ^ m ≤ X := not_lt.mp (Nat.find_min he (show m < Nat.find he by omega))
  let S := primeBand (64 ^ m) (64 ^ (b * m))
  have htop : (64 ^ (b * m)) ^ 4 ≤ X := by
    refine le_trans (le_of_eq ?_) h₀
    unfold C
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have hc : S.card ≤ 64 ^ (b * m) := by
    have hsub : S.image (fun p : Nat.Primes => (p : ℕ)) ⊆ Icc 1 (64 ^ (b * m)) := by
      intro n hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨p.property.one_le, (mem_band.mp hp).2⟩
    rw [← card_image_of_injective _ (f := fun p : Nat.Primes => (p : ℕ))
      Nat.Primes.coe_nat_injective]
    exact (card_le_card hsub).trans (by simp [Nat.card_Icc])
  refine ⟨S, le_trans ?_ (band_mass_large m r hm₀), (Nat.pow_le_pow_left hc 4).trans htop, ?_⟩
  · have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 64)
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    exact hr.le
  · intro p hp
    obtain ⟨hlo, hhi⟩ := mem_band.mp hp
    refine ⟨(Nat.pow_le_pow_left hhi 4).trans htop,
      h.le.trans (le_trans ?_ (Nat.pow_le_pow_left hlo.le _))⟩
    unfold C
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)

private def sparseEstimates (A k r : ℕ) (C : ℝ) (X : ℕ) : Prop :=
  ∀ D ≤ X, ∀ E ⊆ frequencies D, E.card ^ r ≤ X →
  ∀ Y : ℕ, 0 < Y → Y ^ 4 ≤ X → X ≤ Y ^ k → ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) →
    (∀ S : Finset Nat.Primes, (∀ p ∈ S, Y ≤ 2 * (p : ℕ) ∧ (p : ℕ) ≤ 2 * Y) →
      (∑ t ∈ E, ‖primeValue g S (t / (A : ℝ))‖ ^ 2) ≤ (C * Y / Real.log X) ^ 2) ∧
    (∀ S ⊆ Ioc (X / Y / A) (X / Y),
      (∑ t ∈ E, ‖dirichletValue S g (t / (A : ℝ))‖ ^ 2) ≤ (C * X / (Y : ℝ)) ^ 2)

private lemma restricted_geometry {X A B k r D : ℕ} {C : ℝ} (hc : 0 < C)
    (h : sparseEstimates A k r C X) (hB : 0 < B) (hD : D ≤ X) (hX : 1 ≤ Real.log X)
    {E : Finset ℤ} (hE : E ⊆ frequencies D) (he : E.card ^ r ≤ X)
    {s : Finset Nat.Primes} (hs : 1 ≤ harmonicMass s)
    (hband : ∀ p ∈ s, (p : ℕ) ^ 4 ≤ X ∧ X ≤ (p : ℕ) ^ k)
    (g : ℕ → ℂ) (hb : ∀ n, ‖g n‖ ≤ 1) :
    restrictedBox g (geometricCover s X A B hB) E ((1 / stepWidth B + 1) * C ^ 2) := by
  let R := geometricCover s X A B hB
  have hex (j : ℕ) (hj : j ∈ R.blocks) : ∃ p : Nat.Primes, p ∈ R.box j := by
    obtain ⟨p,hp,he⟩ := mem_image.mp hj
    exact ⟨p, mem_filter.mpr ⟨hp, he⟩⟩
  choose! p hp using hex
  let Y (j : ℕ) := ((p j : Nat.Primes) : ℕ)
  have hy (j : ℕ) : (0 : ℝ) < Y j := by exact_mod_cast (p j).property.pos
  have hl := zero_lt_one.trans_le hX
  refine ⟨fun j => C * Y j / Real.log X, fun j => C * X / (Y j : ℝ), ?_, ?_⟩
  · have hn : (R.blocks.card : ℝ) ≤ (1 / stepWidth B + 1) * Real.log X := by
      refine (bucket_count s X A B hB (H := X) (fun p h =>
        (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (hband p h).1)).trans ?_
      rw [add_mul, one_mul, one_div_mul_eq_div]
      exact add_le_add_right hX _
    have hsum (j : ℕ) : C * Y j / Real.log X * (C * X / (Y j : ℝ)) =
        C ^ 2 * X / Real.log X := by
      have := hy j
      field_simp
    change (∑ j ∈ R.blocks, _) ≤ _
    simp only [hsum, sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
    have hw := width_pos hB
    calc
      _ = (1 / stepWidth B + 1) * C ^ 2 * X := by field_simp
      _ ≤ _ := by
        rw [mul_right_comm _ (harmonicMass s)]
        exact le_mul_of_one_le_right (by positivity) hs
  · intro j hj
    have hpos := hy j
    have hmem : p j ∈ bucketSet s B j := hp j hj
    obtain ⟨hu,hv⟩ := h D hD E hE he (Y j) (p j).property.pos
      (hband _ (mem_filter.mp hmem).1).1 (hband _ (mem_filter.mp hmem).1).2 g hb
    refine ⟨by positivity, by positivity, hu _ ?_, hv _ (tail_range _ _ _ _ _ hmem)⟩
    intro q hq
    have hq' : q ∈ bucketSet s B j := hq
    have e := (mem_filter.mp hmem).2.trans (mem_filter.mp hq').2.symm
    exact ⟨bucket_twice hB e, bucket_twice hB e.symm⟩

private lemma sparse_boxes_of_estimates (A : ℕ) (hA : 1 < A) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ k : ℕ, 0 < k → ∃ (r : ℕ) (C : ℝ), 0 < r ∧ 0 < C ∧
      ∀ᶠ X : ℕ in atTop, sparseEstimates A k r C X) :
    ∃ (r : ℕ) (C : ℝ), 0 < r ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ D ≤ X, ∀ E ⊆ frequencies D, E.card ^ r ≤ X →
      ∃ (s : Finset Nat.Primes) (W : ℕ) (R : BoxCover s X A W), affordable R D ε ∧
        ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → restrictedBox g R E C := by
  let T := ∑' p : Nat.Primes, 1 / (p : ℝ) ^ 2
  let H := max 1 (max (1800 * A / ε) (T ^ 2 + T))
  obtain ⟨k,hk,hk'⟩ := power_band H
  obtain ⟨r,C,hr,hc,he⟩ := h k hk
  obtain ⟨B,hB⟩ := exists_nat_gt (270 * A / ε)
  have hb : 0 < B := by exact_mod_cast (lt_of_le_of_lt (by positivity) hB : (0 : ℝ) < B)
  have hw := width_pos hb
  refine ⟨r, (1 / stepWidth B + 1) * C ^ 2, hr, by positivity, ?_⟩
  filter_upwards [hk', he, eventually_ge_atTop B,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with X hband hE hX hlog D hD E he' hcard
  obtain ⟨s, hs, hs', hp⟩ := hband
  unfold H at hs
  rw [max_le_iff, max_le_iff] at hs
  have hl := (div_le_iff₀ hε).mp hs.2.1
  have hu := (div_lt_iff₀ hε).mp hB
  have ht : squareMass s ≤ T := inverseSquare_primes.sum_le_tsum s fun _ _ => by positivity
  have ht' : 0 ≤ squareMass s := sum_nonneg fun _ _ => by positivity
  refine ⟨s, _, geometricCover s X A B hb, affordable_of_large_mass hb hD hX
    ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hs') hε hA (by linarith only [hl])
    (by linarith only [hu]) ((add_le_add (pow_le_pow_left₀ ht' ht 2) ht).trans hs.2.2), ?_⟩
  exact restricted_geometry hc hE hb hD hlog he' hcard hs.1 hp

section SparseDuality

-- A restriction problem on a sparse set E is dual to bounding a quadratic form in E.
private def synth (A : ℕ) (E : Finset ℤ) (b : ℤ → ℂ) (n : ℕ) :=
  ∑ t ∈ E, b t * powerPhase (t / (A : ℝ)) n

private def dualBound (A : ℕ) (S : Finset ℕ) (E : Finset ℤ) (B : ℝ) : Prop :=
  ∀ b : ℤ → ℂ, (∑ n ∈ S, ‖synth A E b n‖ ^ 2) ≤ B * ∑ t ∈ E, ‖b t‖ ^ 2

private lemma restriction_of_dual {A : ℕ} {S : Finset ℕ} {E : Finset ℤ} {B : ℝ} (hB : 0 ≤ B)
    (h : dualBound A S E B) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) :
    (∑ t ∈ E, ‖dirichletValue S g (t / (A : ℝ))‖ ^ 2) ≤ S.card * B := by
  let F (t : ℤ) := dirichletValue S g (t / (A : ℝ))
  let b (t : ℤ) := starRingEnd ℂ (F t)
  let T := ∑ t ∈ E, ‖F t‖ ^ 2
  have h₀ : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have he : (T : ℂ) = ∑ n ∈ S, g n * synth A E b n := by
    unfold T
    simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, synth, mul_sum]
    rw [sum_comm (s := S)]
    refine sum_congr rfl fun i _ => ?_
    change F i * b i = _
    unfold F dirichletValue
    rw [sum_mul]
    exact sum_congr rfl fun n _ => by ring
  have ht : T ≤ ∑ n ∈ S, ‖synth A E b n‖ := by
    rw [← Real.norm_of_nonneg h₀, ← Complex.norm_real, he]
    exact norm_sum_le_of_le _ fun n _ => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hg _)
  have h₁ := h b
  have h₂ : (∑ n ∈ S, ‖synth A E b n‖ ^ 2) ≤ B * T := by
    simpa only [b, T, Complex.norm_conj] using h₁
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun n => ‖synth A E b n‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  change T ≤ _
  rcases h₀.eq_or_lt with h' | h'
  · rw [← h']; positivity
  apply le_of_mul_le_mul_right _ h'
  rw [← sq, mul_assoc]
  exact (pow_le_pow_left₀ h₀ ht 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)))

private lemma phase_add (t u : ℝ) (n : ℕ) :
    powerPhase t n * powerPhase u n = powerPhase (t + u) n := by
  simp only [powerPhase, Complex.ofReal_add, add_mul, mul_add, Complex.exp_add]

private lemma phase_sub (t u : ℝ) (n : ℕ) :
    powerPhase t n * starRingEnd ℂ (powerPhase u n) = powerPhase (t - u) n := by
  rw [powerPhase_conj, phase_add, sub_eq_add_neg]

private lemma unweighted_dual {A X : ℕ} (hA : 1 < A) (hX : 0 < X)
    (E : Finset ℤ) (t₀ : ℤ) (he : ∀ t ∈ E, t₀ ≤ t ∧ t < t₀ + X) :
    dualBound A (Ioc (X / A) X) E (X + 12 * (A : ℝ) * X) := by
  intro b
  let c (i : ℕ) := if t₀ + i ∈ E then b (t₀ + i) else 0
  have hr (F : ℤ → ℂ) :
      (∑ i ∈ range X, if t₀ + i ∈ E then F (t₀ + i) else 0) = ∑ t ∈ E, F t := by
    rw [← sum_filter]
    refine sum_bij' (fun i _ => t₀ + (i : ℤ)) (fun t _ => (t - t₀).toNat) ?_ ?_ ?_ ?_
      (fun _ _ => rfl)
    · exact fun i hi => (mem_filter.mp hi).2
    · intro t ht
      have := he t ht
      rw [mem_filter, mem_range, show t₀ + ((t - t₀).toNat : ℤ) = t by omega]
      exact ⟨by omega,ht⟩
    · intro i _; omega
    · intro t ht; have := he t ht; omega
  have hn : (∑ i ∈ range X, ‖c i‖ ^ 2) = ∑ t ∈ E, ‖b t‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_sum, ← hr (fun t => (↑(‖b t‖ ^ 2) : ℂ))]
    refine sum_congr rfl fun i _ => ?_
    unfold c; split <;> simp
  have hv (n : ℕ) : ‖synth A E b n‖ = ‖∑ i ∈ range X, c i * powerPhase ((i : ℝ) / A) n‖ := by
    have hmul : synth A E b n = (∑ i ∈ range X, c i * powerPhase ((i : ℝ) / A) n) *
        powerPhase (t₀ / (A : ℝ)) n := by
      rw [synth, ← hr, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      unfold c
      split
      · rw [mul_assoc, phase_add]
        push_cast
        rw [add_div, add_comm ((t₀ : ℝ) / A)]
      · simp
    rw [hmul, norm_mul, phase_unit, mul_one]
  simp only [hv]
  rw [← hn]
  exact log_dual hA hX X c

private def gram (S : Finset ℕ) (w : ℕ → ℝ) (A : ℕ) (d : ℤ) :=
  ∑ n ∈ S, (w n : ℂ) * powerPhase (d / (A : ℝ)) n

private lemma gram_expand (S : Finset ℕ) (w : ℕ → ℝ) (A : ℕ) (E : Finset ℤ) (b : ℤ → ℂ) :
    (∑ n ∈ S, w n * ‖synth A E b n‖ ^ 2) =
      ∑ t ∈ E, ∑ u ∈ E, (b t * starRingEnd ℂ (b u) * gram S w A (t - u)).re := by
  have he (n : ℕ) : w n * ‖synth A E b n‖ ^ 2 = ∑ t ∈ E, ∑ u ∈ E,
      (b t * starRingEnd ℂ (b u) * ((w n : ℂ) * powerPhase ((↑(t - u : ℤ) : ℝ) / A) n)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.re_ofReal_mul, ← Complex.mul_conj, synth, map_sum, sum_mul_sum]
    simp only [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    rw [map_mul, Int.cast_sub, sub_div, ← phase_sub]
    congr 1
    ring
  simp only [he, gram, mul_sum, Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma gram_comparison (S : Finset ℕ) (w : ℕ → ℝ) (A : ℕ) (E : Finset ℤ) (b : ℤ → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ t ∈ E, ∀ u ∈ E, ‖gram S w A (t - u)‖ ≤ C) :
    (∑ n ∈ S, w n * ‖synth A E b n‖ ^ 2) ≤ C * E.card * ∑ t ∈ E, ‖b t‖ ^ 2 := by
  have hu (t : ℤ) (ht : t ∈ E) (u : ℤ) (hu : u ∈ E) :
      (b t * starRingEnd ℂ (b u) * gram S w A (t - u)).re ≤ C * ‖b t‖ * ‖b u‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc C, mul_comm C]
    exact mul_le_mul_of_nonneg_left (h t ht u hu) (by positivity)
  rw [gram_expand]
  refine (sum_le_sum fun t ht => sum_le_sum (hu t ht)).trans ?_
  simp only [← mul_sum, ← sum_mul]
  have hc := sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun t => ‖b t‖)
  simp only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one] at hc
  linarith only [mul_le_mul_of_nonneg_left hc hC]

private lemma cluster_labels (E : Finset ℤ) (H : ℕ) :
    ∃ l : ℤ → ℤ, (∀ i ∈ E, i ≤ l i ∧ l i ≤ i + E.card * H) ∧
      ∀ i ∈ E, ∀ j ∈ E, |i - j| ≤ (H : ℤ) → l i = l j := by
  induction E using Finset.induction_on_min with
  | empty => exact ⟨id, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨l, hl, hnear⟩ := ih
    have hn : a ∉ s := fun h => (ha a h).false
    let b := if h : ∃ i ∈ s, i - a ≤ (H : ℤ) then l h.choose else a
    have hb : a ≤ b ∧ b ≤ a + ((insert a s).card : ℤ) * H := by
      rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      unfold b
      split
      · rename_i h
        obtain ⟨hi,hi'⟩ := h.choose_spec
        have hu := hl _ hi
        have hv := ha _ hi
        omega
      · have := mul_nonneg (Nat.cast_nonneg s.card : (0 : ℤ) ≤ s.card)
          (Nat.cast_nonneg H : (0 : ℤ) ≤ H)
        omega
    have he (i : ℤ) (hi : i ∈ s) (h : i - a ≤ (H : ℤ)) : b = l i := by
      have hu : ∃ j ∈ s, j - a ≤ (H : ℤ) := ⟨i,hi,h⟩
      unfold b
      rw [dite_eq_left hu]
      obtain ⟨hj,hj'⟩ := hu.choose_spec
      have := ha _ hj
      have := ha i hi
      exact hnear _ hj _ hi (by rw [abs_le]; omega)
    let f (i : ℤ) := if i = a then b else l i
    have hf (i : ℤ) (hi : i ∈ s) : f i = l i := ite_eq_right (ha i hi).ne'
    have hf' : f a = b := ite_eq_left rfl
    refine ⟨f, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rwa [hf']
      rw [hf _ hi, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have := hl i hi
      omega
    · intro i hi j hj hij
      rw [abs_le] at hij
      rcases mem_insert.mp hi with hi₁ | hi₂ <;> rcases mem_insert.mp hj with hj₁ | hj₂
      · rw [hi₁, hj₁]
      · rw [hi₁, hf', hf _ hj₂, he _ hj₂ (by omega)]
      · rw [hj₁, hf', hf _ hi₂, he _ hi₂ (by omega)]
      · rw [hf _ hi₂, hf _ hj₂, hnear _ hi₂ _ hj₂ (abs_le.mpr hij)]

private lemma gram_far_control (S : Finset ℕ) (A : ℕ) (E : Finset ℤ) (b : ℤ → ℂ)
    (l : ℤ → ℤ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ E, ∀ u ∈ E, l t ≠ l u → ‖gram S (fun _ => 1) A (t - u)‖ ≤ C) :
    (∑ n ∈ S, ‖synth A E b n‖ ^ 2) ≤
      (∑ j ∈ E.image l, ∑ n ∈ S, ‖synth A (E.filter (fun t => l t = j)) b n‖ ^ 2) +
        C * E.card * ∑ t ∈ E, ‖b t‖ ^ 2 := by
  let K (t u : ℤ) := (b t * starRingEnd ℂ (b u) * gram S (fun _ => 1) A (t - u)).re
  have he (I : Finset ℤ) : (∑ n ∈ S, ‖synth A I b n‖ ^ 2) = ∑ t ∈ I, ∑ u ∈ I, K t u := by
    simpa only [one_mul, K] using gram_expand S (fun _ => 1) A I b
  have h₁ (t : ℤ) (ht : t ∈ E) (u : ℤ) (hu : u ∈ E) : K t u ≤
      (if l u = l t then K t u else 0) + C * ‖b t‖ * ‖b u‖ := by
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i hne
      rw [zero_add]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc C, mul_comm C]
      exact mul_le_mul_of_nonneg_left (h _ ht _ hu (Ne.symm hne)) (by positivity)
  have h₂ : (∑ j ∈ E.image l, ∑ t ∈ E with l t = j, ∑ u ∈ E with l u = j, K t u) =
      ∑ t ∈ E, ∑ u ∈ E with l u = l t, K t u := by
    rw [← sum_fiberwise_of_maps_to (s := E) (t := E.image l) (g := l)
        (fun t ht => mem_image_of_mem l ht) (fun t => ∑ u ∈ E with l u = l t, K t u)]
    exact sum_congr rfl fun j _ => sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  simp only [he]
  rw [h₂]
  refine (sum_le_sum fun t ht => sum_le_sum (h₁ t ht)).trans ?_
  simp only [← sum_filter, sum_add_distrib, ← mul_sum, ← sum_mul]
  have hc := sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun t => ‖b t‖)
  simp only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one] at hc
  linarith only [mul_le_mul_of_nonneg_left hc hC]

private lemma sparse_dual {A X H : ℕ} (hA : 1 < A) (hX : 0 < X) (E : Finset ℤ)
    (hlen : E.card * H < X) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ E, ∀ u ∈ E, (H : ℤ) < |t - u| →
      ‖gram (Ioc (X / A) X) (fun _ => 1) A (t - u)‖ ≤ C) :
    dualBound A (Ioc (X / A) X) E (X + 12 * (A : ℝ) * X + C * E.card) := by
  intro b
  obtain ⟨l, hl, hl'⟩ := cluster_labels E H
  let S (j : ℤ) := E.filter fun t => l t = j
  have hs (j : ℤ) : (∑ n ∈ Ioc (X / A) X, ‖synth A (S j) b n‖ ^ 2) ≤
      (X + 12 * (A : ℝ) * X) * ∑ t ∈ S j, ‖b t‖ ^ 2 := by
    refine unweighted_dual hA hX (S j) (j - E.card * H) ?_ b
    intro t ht
    obtain ⟨ht₀, he⟩ := mem_filter.mp ht
    have hh := hl t ht₀
    have hx : (E.card : ℤ) * H < X := by exact_mod_cast hlen
    omega
  refine (gram_far_control _ _ E b l hC (fun t ht u hu hn =>
    h t ht u hu (lt_of_not_ge fun he => hn (hl' _ ht _ hu he)))).trans ?_
  rw [add_mul]
  refine add_le_add_left ?_ _
  have he := sum_le_sum (s := E.image l) (fun j _ => hs j)
  unfold S at he
  rw [← mul_sum, sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem l ht)] at he
  exact he

private lemma transfer_weight {A : ℕ} {S T : Finset ℕ} {E : Finset ℤ} (hsub : T ⊆ S)
    (w : ℕ → ℝ) (hw : ∀ n ∈ S, 0 ≤ w n) (ht : ∀ n ∈ T, 1 ≤ w n)
    {B C m : ℝ} (hB : dualBound A S E B) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hc : ∀ t ∈ E, ∀ u ∈ E, ‖gram S (fun n => w n - m) A (t - u)‖ ≤ C) :
    dualBound A T E (m * B + C * E.card) := by
  intro b
  let F n := ‖synth A E b n‖ ^ 2
  have h₁ : (∑ n ∈ T, F n) ≤ ∑ n ∈ S, w n * F n := by
    refine (sum_le_sum (fun n hn => le_mul_of_one_le_left (sq_nonneg _) (ht n hn))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => mul_nonneg (hw _ hn) (sq_nonneg _))
  have he : (∑ n ∈ S, w n * F n) = m * ∑ n ∈ S, F n + ∑ n ∈ S, (w n - m) * F n := by
    simp only [sub_mul, sum_sub_distrib, mul_sum]
    ring
  refine h₁.trans (le_trans he.le ?_)
  rw [add_mul, mul_assoc m B]
  exact add_le_add (mul_le_mul_of_nonneg_left (hB b) hm) (gram_comparison S _ A E b hC hc)

end SparseDuality

section PrimeMajorant

open MathlibExt.SelbergSieve

-- At shift zero the local density of the pair sieve at every squarefree modulus
-- is 1/d. Its Selberg weights give a nonnegative majorant of primes above the level.
private def singleSieve (R : ℕ) := pairSieve 0 R 0

private lemma single_density (R d : ℕ) (hd : d ∣ (singleSieve R).prodPrimes) :
    (singleSieve R).nu d = 1 / (d : ℝ) := by
  have hsf := (modulus_sqfree R).squarefree_of_dvd hd
  have he : roots 0 d = {0} := by
    ext n
    rw [mem_roots, mem_singleton, add_zero, ← sq]
    exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt (
        (hsf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp h.2) h.1,
      fun h => by rw [h]; simp [Nat.pos_of_ne_zero hsf.ne_zero]⟩
  change density 0 d = _
  rw [density_apply, he, card_singleton, Nat.cast_one]

private def amp (R : ℕ) := levelWeights (singleSieve R) R

private def levels (R : ℕ) := levelSet (singleSieve R) R

private lemma level_mem {R d : ℕ} (hd : d ∈ levels R) :
    (d ∣ (singleSieve R).prodPrimes ∧ 0 < d) ∧ d ≤ R := by
  obtain ⟨h, h'⟩ := mem_filter.mp hd
  exact ⟨⟨Nat.dvd_of_mem_divisors h, Nat.pos_of_mem_divisors h⟩, h'⟩

private lemma levels_card (R : ℕ) : (levels R).card ≤ R := by
  have h : levels R ⊆ Icc 1 R := fun _ hd => mem_Icc.mpr ⟨(level_mem hd).1.2, (level_mem hd).2⟩
  simpa using card_le_card h

private def primeMajor (R n : ℕ) := (∑ d ∈ levels R, amp R d * hit d n) ^ 2

private def primeDensity (R : ℕ) := 1 / levelSum (singleSieve R) R

private lemma primeMajor_prime {R p : ℕ} (hR : 1 ≤ R) (hp : p.Prime) (h : R < p) :
    primeMajor R p = 1 := by
  have h₁ : 1 ∈ levels R := mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨one_dvd _, (modulus_sqfree R).ne_zero⟩, hR⟩
  rw [primeMajor, sum_eq_single_of_mem 1 h₁]
  · rw [amp, levelWeights_one _ _ hR, hit, ite_eq_left (one_dvd p), one_mul, one_pow]
  · intro d hd hne
    have hn : ¬d ∣ p := fun hdp => h.not_ge
      (((hp.eq_one_or_self_of_dvd d hdp).resolve_left hne).symm.le.trans (level_mem hd).2)
    rw [hit, ite_eq_right hn, mul_zero]

private lemma single_level {Y : ℕ} (hY : 0 < Y) :
    Real.log (Y + 1 : ℝ) * primeDensity (Y ^ 2) ≤ 2 := by
  have h₁ : 1 ≤ harmonicPart Y (2 * 0) := by
    have he : 1 ∈ allowed Y (2 * 0) := mem_allowed.mpr ⟨⟨le_rfl,hY⟩,Nat.coprime_one_left _⟩
    simpa [harmonicPart] using single_le_sum (s := allowed Y (2 * 0))
      (f := fun n : ℕ => 1 / (n : ℝ))
      (fun _ _ => by positivity) he
  have hp := zero_lt_one.trans_le (levelSum_ge_one (singleSieve (Y ^ 2)) _
    (show 1 ≤ Y ^ 2 from pow_pos hY _))
  rw [primeDensity, ← mul_div_assoc, mul_one, div_le_iff₀ hp]
  exact (odd_harmonic Y).trans (mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_right (harmonic_nonneg Y 2) h₁).trans (level_harmonic Y 0 0)) (by norm_num))

private lemma level_reduce (R : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ levels R, amp R d * f d) =
    ∑ d ∈ (singleSieve R).prodPrimes.divisors, amp R d * f d := by
  rw [levels, levelSet, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  split
  · rfl
  · rename_i h
    rw [show amp R d = 0 from by_contra fun he => h (levelWeights_support _ _ _ he), zero_mul]

private lemma primeDensity_eq (R : ℕ) (hR : 1 ≤ R) :
    primeDensity R = ∑ d ∈ levels R, ∑ e ∈ levels R, amp R d * amp R e * (1 / (d.lcm e : ℝ)) := by
  rw [primeDensity, ← levelWeights_mainSum _ _ hR,
    BoundingSieve.mainSum_lambdaSquared_eq_sum_sum_mul]
  simp only [mul_assoc (amp R _), ← mul_sum, level_reduce]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  let s := singleSieve R
  have hd' := Nat.dvd_of_mem_divisors hd
  have he' := Nat.dvd_of_mem_divisors he
  have hn := single_density R _ (Nat.lcm_dvd_iff.mpr ⟨hd',he'⟩)
  rw [← hn, s.nu_mult.map_lcm]
  · unfold amp s; ring
  · exact s.nu_ne_zero (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hd')

private lemma primeMajor_diff (R n : ℕ) (hR : 1 ≤ R) :
    primeMajor R n - primeDensity R = ∑ d ∈ levels R, ∑ e ∈ levels R,
      amp R d * amp R e * (hit (d.lcm e) n - 1 / (d.lcm e : ℝ)) := by
  rw [primeMajor, sq, sum_mul_sum, primeDensity_eq R hR, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  have he : hit (d.lcm e) n = hit d n * hit e n := by
    simp only [hit, Nat.lcm_dvd_iff]
    split_ifs <;> simp_all
  rw [he]
  ring

private def multiplePhase (X A d : ℕ) (t : ℝ) :=
  ∑ n ∈ Ioc (X / A) X, ((hit d n - 1 / (d : ℝ) : ℝ) : ℂ) * powerPhase t n

private lemma major_comparison {R X A : ℕ} (hR : 1 ≤ R) (k : ℤ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ d ∈ Icc 1 (R ^ 2), ‖multiplePhase X A d (k / (A : ℝ))‖ ≤ C) :
    ‖gram (Ioc (X / A) X) (fun n => primeMajor R n - primeDensity R) A k‖ ≤ (R : ℝ) ^ 2 * C := by
  let V (d e : ℕ) := ((amp R d * amp R e : ℝ) : ℂ) * multiplePhase X A (d.lcm e) (k / (A : ℝ))
  have he : gram (Ioc (X / A) X) (fun n => primeMajor R n - primeDensity R) A k =
      ∑ d ∈ levels R, ∑ e ∈ levels R, V d e := by
    simp only [gram, primeMajor_diff R _ hR, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul,
      V, multiplePhase, mul_sum, mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have ha (d : ℕ) (hd : d ∈ levels R) : |amp R d| ≤ 1 :=
    levelWeights_abs_le _ _ d hR (level_mem hd).1.1
  have hb (d : ℕ) (hd : d ∈ levels R) (e : ℕ) (he : e ∈ levels R) : ‖V d e‖ ≤ C := by
    have hde : d.lcm e ∈ Icc 1 (R ^ 2) := mem_Icc.mpr
      ⟨Nat.lcm_pos (level_mem hd).1.2 (level_mem he).1.2,
        (Nat.lcm_le_mul (level_mem hd).1.2 (level_mem he).1.2).trans
        (by rw [sq]; exact Nat.mul_le_mul (level_mem hd).2 (level_mem he).2)⟩
    unfold V
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_right
      (abs_nonneg _) (ha e he)).trans (ha d hd))).trans (h _ hde)
  rw [he]
  refine (norm_sum_le_of_le _ fun d hd => norm_sum_le_of_le _ (hb d hd)).trans ?_
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (levels_card R)) 2) hC

private def hitDiscrepancy (d n : ℕ) : ℝ := ∑ m ∈ Icc 1 n, (hit d m - 1 / (d : ℝ))

private lemma hitDiscrepancy_le {d : ℕ} (hd : 0 < d) (n : ℕ) : |hitDiscrepancy d n| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [hitDiscrepancy, sum_sub_distrib, hits_total hd, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, ← mul_div_assoc, mul_one, abs_le]
  have hu : (↑(n / d : ℕ) : ℝ) ≤ n / (d : ℝ) :=
    (le_div_iff₀ hd').mpr (by exact_mod_cast Nat.div_mul_le_self n d)
  have hl : (n : ℝ) / d < ↑(n / d : ℕ) + 1 := (div_lt_iff₀ hd').mpr (by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n / d)))
  constructor <;> linarith

private lemma hitDiscrepancy_step (d n : ℕ) :
    hitDiscrepancy d (n + 1) - hitDiscrepancy d n = hit d (n + 1) - 1 / (d : ℝ) := by
  unfold hitDiscrepancy
  rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by
    ext; rw [mem_insert, mem_Icc, mem_Icc]; omega, sum_insert (by simp), add_sub_cancel_right]

private lemma phase_increment (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖powerPhase t n - powerPhase t (n + 1)‖ ≤ |t| * (Real.log ↑(n + 1 : ℕ) - Real.log n) := by
  let a := t * (Real.log ↑(n + 1 : ℕ) - Real.log n)
  have he : powerPhase t (n + 1) = powerPhase t n * Complex.exp (Complex.I * (a : ℂ)) := by
    rw [powerPhase, powerPhase, ← Complex.exp_add]
    congr 1
    unfold a
    push_cast
    ring
  rw [norm_sub_rev, he, ← mul_sub_one, norm_mul, phase_unit, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a)).trans ?_
  unfold a
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr
    (Real.log_le_log (by positivity : 0 < (n : ℝ)) (by exact_mod_cast Nat.le_succ n)))]

private lemma multiple_low {d A : ℕ} (hd : 0 < d) (ha : 1 ≤ A) (X : ℕ) (t : ℝ) :
    ‖multiplePhase X A d t‖ ≤ 2 + |t| * A := by
  let F n := (hitDiscrepancy d n : ℂ) * powerPhase t (n + 1)
  let G n := (hitDiscrepancy d n : ℂ) * (powerPhase t n - powerPhase t (n + 1))
  let a := X / A
  have he (n : ℕ) (hn : n ∈ Ioc a X) :
      ((hit d n - 1 / (d : ℝ) : ℝ) : ℂ) * powerPhase t n = F n - F (n - 1) + G n := by
    have h₀ := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
    have h := hitDiscrepancy_step d (n - 1)
    rw [Nat.sub_add_cancel h₀] at h
    unfold F G
    rw [← h, Nat.sub_add_cancel h₀, Complex.ofReal_sub]
    ring
  have hf (n : ℕ) : ‖F n‖ ≤ 1 := by
    unfold F
    rw [norm_mul, phase_unit, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hitDiscrepancy_le hd n
  have hg (n : ℕ) (hn : n ∈ Ioc a X) :
      ‖G n‖ ≤ |t| * (Real.log ↑(n + 1 : ℕ) - Real.log n) := by
    unfold G
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hitDiscrepancy_le hd n)).trans
      (phase_increment t (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1))
  have hle : a ≤ X := Nat.div_le_self X A
  have h₁ : (∑ n ∈ Ioc a X, (F n - F (n - 1))) = F X - F a := by
    rw [show Ioc a X = Ico (a + 1) (X + 1) by ext; rw [mem_Ioc, mem_Ico]; omega]
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using sum_Ico_sub (fun m => F (m - 1))
      (Nat.succ_le_succ hle)
  have h₂ : (∑ n ∈ Ioc a X, (Real.log ↑(n + 1 : ℕ) - Real.log n)) ≤ A := by
    rw [show Ioc a X = Ico (a + 1) (X + 1) by ext; rw [mem_Ioc, mem_Ico]; omega,
      sum_Ico_sub (fun m => Real.log (m : ℝ)) (Nat.succ_le_succ hle),
      ← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have hu : (↑(X + 1 : ℕ) : ℝ) / ↑(a + 1 : ℕ) ≤ A := (div_le_iff₀ (by positivity)).mpr (by
      rw [mul_comm]; exact_mod_cast (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self a))
    linarith
  rw [multiplePhase, sum_congr rfl he, sum_add_distrib, h₁]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    ((add_le_add (hf X) (hf a)).trans (by norm_num))) ((norm_sum_le_of_le _ hg).trans ?_))
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)

private lemma interval_sub_sum {α : Type} [AddCommGroup α] (f : ℕ → α) {X Y : ℕ} (h : Y ≤ X) :
    ∑ n ∈ Ioc Y X, f n = (∑ n ∈ Icc 1 X, f n) - ∑ n ∈ Icc 1 Y, f n := by
  have hs : Icc 1 Y ⊆ Icc 1 X := Icc_subset_Icc_right h
  rw [show Ioc Y X = Icc 1 X \ Icc 1 Y by
    ext n; simp only [mem_Ioc, Finset.mem_sdiff, mem_Icc]; omega, sum_sdiff_eq_sub hs]

private lemma phase_product (t : ℝ) {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    powerPhase t (d * n) = powerPhase t d * powerPhase t n := by
  rw [powerPhase, powerPhase, powerPhase, Nat.cast_mul, Real.log_mul (by positivity)
    (by positivity), Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma multiple_sum {d : ℕ} (hd : 0 < d) (t : ℝ) (m : ℕ) :
    (∑ n ∈ Icc 1 m, (hit d n : ℂ) * powerPhase t n) =
      powerPhase t d * ∑ n ∈ Icc 1 (m / d), powerPhase t n := by
  simp only [hit, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
    one_mul, zero_mul]
  rw [sum_over_dvd (powerPhase t) hd, mul_sum]
  exact sum_congr rfl fun n hn => phase_product t hd (mem_Icc.mp hn).1

private def smallPrefixes (X : ℕ) (t C : ℝ) :=
  ∀ m ≤ X, ‖∑ n ∈ Icc 1 m, powerPhase t n‖ ≤ C

private lemma multiple_high {d X : ℕ} (hd : 0 < d) (A : ℕ) (t C : ℝ)
    (hX : smallPrefixes X t C) (hdX : smallPrefixes (X / d) t C) :
    ‖multiplePhase X A d t‖ ≤ 4 * C := by
  let F n := ((hit d n - 1 / (d : ℝ) : ℝ) : ℂ) * powerPhase t n
  have h (m : ℕ) (hm : m ≤ X) : ‖∑ n ∈ Icc 1 m, F n‖ ≤ C + C := by
    simp only [F, Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, multiple_sum hd]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, phase_unit, one_mul]
      exact hdX _ (Nat.div_le_div_right hm)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast hd))).trans (hX m hm)
  change ‖∑ n ∈ Ioc (X / A) X, F n‖ ≤ _
  rw [interval_sub_sum F (Nat.div_le_self X A)]
  exact (norm_sub_le _ _).trans ((add_le_add (h X le_rfl) (h _ (Nat.div_le_self X A))).trans
    (le_of_eq (by ring)))

private def cancellationExp (r : ℕ) := 2 * scaleExp (2 * r) + 2

private lemma big_divisor_scale {L X d : ℕ} (hl : 2 ≤ L) (hd : 0 < d) (hd' : d ≤ L)
    {k : ℕ} (hx : L ^ (k + 3) ≤ X) : L ^ k ≤ X / d ∧ X ≤ (X / d) ^ 2 := by
  have hl' : 0 < L := by omega
  have h₁ : L ^ (k + 2) ≤ X / d := (Nat.le_div_iff_mul_le hd).mpr
    ((Nat.mul_le_mul_left _ hd').trans hx)
  have hn : 2 * d ≤ X / d := (Nat.mul_le_mul hl hd').trans
    ((show L * L ≤ L ^ (k + 2) by rw [← sq]; exact Nat.pow_le_pow_right hl' (by omega)).trans h₁)
  have hu : X < (X / d + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  refine ⟨(Nat.pow_le_pow_right hl' (by omega)).trans h₁, hu.le.trans ?_⟩
  rw [sq]
  exact (Nat.mul_le_mul_right d (by omega : X / d + 1 ≤ X / d * 2)).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hn)

private lemma gram_inputs (r : ℕ) : ∀ᶠ L : ℕ in atTop,
    ∀ X : ℕ, L ^ (cancellationExp (2 * r) + 3) ≤ X → ∀ t : ℝ, |t| ≤ (X : ℝ) ^ r →
    8 * (L : ℝ) ^ 2 ≤ |t| → ∀ d ∈ Icc 1 L, smallPrefixes (X / d) t (4 / L * (X : ℝ)) := by
  filter_upwards [prefix_scaled (2 * r), eventually_ge_atTop 2] with L h hl X hx t hu ht d hd
  obtain ⟨h₁,h₂⟩ := big_divisor_scale hl (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 hx
  have h₃ : |t| ≤ (↑(X / d : ℕ) : ℝ) ^ (2 * r) := by
    rw [pow_mul]
    exact hu.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h₂) _)
  exact fun m hm => (h _ h₁ t ht h₃ _ hm).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self X d)) (by positivity))

private def restrictionExp (r : ℕ) := 6 * (cancellationExp (2 * r) + 3)

private lemma major_gram_control (A r : ℕ) (ha : 1 < A) : ∀ᶠ Z : ℕ in atTop,
    ∀ X : ℕ, Z ^ restrictionExp r ≤ X → ∀ k : ℤ, |(k : ℝ) / A| ≤ (X : ℝ) ^ r →
      ‖gram (Ioc (X / A) X) (fun n => primeMajor (Z ^ 2) n - primeDensity (Z ^ 2)) A k‖ ≤
        (Z : ℝ) ^ 4 * (16 * A / (Z : ℝ) ^ 6 * X) := by
  filter_upwards [(tendsto_pow_atTop (by decide : 6 ≠ 0) (α := ℕ)).eventually (gram_inputs r),
    eventually_ge_atTop 2] with Z h hz X hx k hu
  have hz₀ : 0 < Z := by omega
  have ha₀ : (1 : ℝ) ≤ A := by exact_mod_cast ha.le
  have he : (Z ^ 6) ^ (cancellationExp (2 * r) + 3) ≤ X := by
    rw [← pow_mul]; exact hx
  have hz' : 1 ≤ (Z : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hz₀)
  rw [show (Z : ℝ) ^ 4 = (↑(Z ^ 2 : ℕ) : ℝ) ^ 2 by push_cast; ring]
  refine major_comparison (pow_pos hz₀ _) k (by positivity) ?_
  intro d hd
  have hl := (mem_Icc.mp hd).1
  have hh := (mem_Icc.mp hd).2
  by_cases ht : 8 * (↑(Z ^ 6 : ℕ) : ℝ) ^ 2 ≤ |(k : ℝ) / A|
  · have hg := h X he _ hu ht
    have h₁ := hg 1 (mem_Icc.mpr ⟨le_rfl,pow_pos hz₀ _⟩)
    rw [Nat.div_one] at h₁
    have hd' : d ≤ Z ^ 6 := hh.trans (by
      rw [← pow_mul]; exact Nat.pow_le_pow_right hz₀ (by decide))
    refine (multiple_high hl A _ _ h₁ (hg _ (mem_Icc.mpr ⟨hl,hd'⟩))).trans ?_
    rw [Nat.cast_pow, ← mul_assoc, ← mul_div_assoc, show (4 : ℝ) * 4 = 16 by norm_num]
    gcongr
    exact le_mul_of_one_le_right (by norm_num) ha₀
  · have hlow := multiple_low hl ha.le X ((k : ℝ) / A)
    have h₃ : ((Z : ℝ) ^ 6) ^ 3 ≤ X := by
      exact_mod_cast (Nat.pow_le_pow_right (pow_pos hz₀ 6)
        (show 3 ≤ cancellationExp (2 * r) + 3 by omega)).trans he
    rw [Nat.cast_pow] at ht
    refine hlow.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h₅ : 1 ≤ (A : ℝ) * ((Z : ℝ) ^ 6) ^ 2 := one_le_mul_of_one_le_of_one_le ha₀
      (one_le_pow₀ hz')
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge ht)
      (by positivity : 0 ≤ (A : ℝ) * (Z : ℝ) ^ 6), mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg A),
      mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ (Z : ℝ) ^ 6),
      show 0 ≤ (A : ℝ) * X by positivity]

end PrimeMajorant

private lemma restriction_norm {A : ℕ} {S : Finset ℕ} {E : Finset ℤ} {B : ℝ} (hB : 0 ≤ B)
    (h : dualBound A S E B) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) :
    (∑ t ∈ E, ‖dirichletValue S g (t / (A : ℝ))‖ ^ 2) ≤ B ^ 2 := by
  rcases E.eq_empty_or_nonempty with he | ⟨t, ht⟩
  · rw [he, sum_empty]; exact sq_nonneg _
  have hc : (S.card : ℝ) ≤ B := by
    let b := fun u : ℤ => if t = u then (1 : ℂ) else 0
    have hv (n : ℕ) : ‖synth A E b n‖ = 1 := by
      simp only [synth, b, ite_mul, one_mul, zero_mul, sum_ite_eq, ht, ite_true, phase_unit]
    have ht' : (∑ u ∈ E, ‖b u‖ ^ 2) = 1 := by
      rw [sum_eq_single_of_mem t ht (by intro u _ hu; simp [b, Ne.symm hu])]
      simp [b]
    simpa only [hv, one_pow, sum_const, nsmul_eq_mul, ht', mul_one] using h b
  rw [sq]
  exact (restriction_of_dual hB h g hg).trans (mul_le_mul_of_nonneg_right hc hB)

private lemma dualBound_subset {A : ℕ} {S T : Finset ℕ} {E : Finset ℤ} {B : ℝ}
    (hs : T ⊆ S) (h : dualBound A S E B) : dualBound A T E B := fun b =>
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans (h b)

private lemma dualBound_mono {A : ℕ} {S : Finset ℕ} {E : Finset ℤ} {B C : ℝ}
    (h : dualBound A S E B) (hbc : B ≤ C) : dualBound A S E C := fun b =>
  (h b).trans (mul_le_mul_of_nonneg_right hbc (sum_nonneg fun _ _ => sq_nonneg _))

private lemma dualBound_union {A : ℕ} {S T : Finset ℕ} {E : Finset ℤ} {B C : ℝ}
    (hs : dualBound A S E B) (ht : dualBound A T E C) : dualBound A (S ∪ T) E (B + C) := by
  intro b
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hs b) (ht b))
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

private lemma sparse_unweighted (A r : ℕ) (ha : 1 < A) : ∀ᶠ Z : ℕ in atTop,
    ∀ X : ℕ, Z ^ restrictionExp r ≤ X → ∀ E : Finset ℤ, E.card ≤ Z →
      (∀ t ∈ E, ∀ u ∈ E, |(↑(t - u : ℤ) : ℝ) / A| ≤ (X : ℝ) ^ r) →
      dualBound A (Ioc (X / A) X) E (24 * A * (X : ℝ)) := by
  filter_upwards [(tendsto_pow_atTop (by decide : 6 ≠ 0) (α := ℕ)).eventually (gram_inputs r),
    eventually_gt_atTop (8 * A)] with Z h hz X hx E he hu
  have hz₀ : 0 < Z := by omega
  have hx₀ := (pow_pos hz₀ _).trans_le hx
  let H := 8 * (Z ^ 6) ^ 2 * A
  have hH : E.card * H < X := by
    have h₁ : Z ^ 14 ≤ X := (Nat.pow_le_pow_right hz₀ (by
      unfold restrictionExp; omega : 14 ≤ restrictionExp r)).trans hx
    refine (Nat.mul_le_mul_right H he).trans_lt (lt_of_lt_of_le ?_ h₁)
    unfold H
    rw [show Z * (8 * (Z ^ 6) ^ 2 * A) = (8 * A) * Z ^ 13 by ring,
      show Z ^ 14 = Z * Z ^ 13 by ring]
    exact Nat.mul_lt_mul_of_pos_right hz (by positivity)
  let C := 8 / (↑(Z ^ 6 : ℕ) : ℝ) * X
  have hcorr (t : ℤ) (ht : t ∈ E) (u : ℤ) (hu' : u ∈ E) (hgap : (H : ℤ) < |t - u|) :
      ‖gram (Ioc (X / A) X) (fun _ => 1) A (t - u)‖ ≤ C := by
    have h₁ : (Z ^ 6) ^ (cancellationExp (2 * r) + 3) ≤ X := by rw [← pow_mul]; exact hx
    have h₂ : 8 * (↑(Z ^ 6 : ℕ) : ℝ) ^ 2 ≤ |(↑(t - u : ℤ) : ℝ) / A| := by
      rw [abs_div, Nat.abs_cast, le_div_iff₀ (by positivity)]
      exact_mod_cast hgap.le
    have h₃ := h X h₁ _ (hu _ ht _ hu') h₂ 1 (mem_Icc.mpr ⟨le_rfl,pow_pos hz₀ _⟩)
    rw [Nat.div_one] at h₃
    simp only [gram, Complex.ofReal_one, one_mul]
    rw [interval_sub_sum _ (Nat.div_le_self X A)]
    exact (norm_sub_le _ _).trans ((add_le_add (h₃ X le_rfl) (h₃ _ (Nat.div_le_self X A))).trans
      (le_of_eq (by unfold C; ring)))
  refine dualBound_mono (sparse_dual ha hx₀ E hH (by unfold C; positivity) hcorr) ?_
  have h₁ : C * E.card ≤ 8 * X := by
    have hh : (E.card : ℝ) ≤ ↑(Z ^ 6 : ℕ) := by
      exact_mod_cast he.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)
    unfold C
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have h₂ : (X : ℝ) ≤ A * (X : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) (by
    exact_mod_cast ha.le)
  linarith only [h₁,h₂,Nat.cast_nonneg (α := ℝ) X]

private def siftedBlock (A X Z : ℕ) :=
  (Ioc (X / A) X).filter fun p => p.Prime ∧ Z ^ 2 < p

private lemma sparse_sifted (A r : ℕ) (ha : 1 < A) : ∀ᶠ Z : ℕ in atTop,
    ∀ X : ℕ, Z ^ restrictionExp r ≤ X → ∀ E : Finset ℤ, E.card ≤ Z →
      (∀ t ∈ E, ∀ u ∈ E, |(↑(t - u : ℤ) : ℝ) / A| ≤ (X : ℝ) ^ r) →
      dualBound A (siftedBlock A X Z) E (64 * A * (X : ℝ) / Real.log (Z + 1 : ℝ)) := by
  filter_upwards [sparse_unweighted A r ha, major_gram_control A r ha, eventually_gt_atTop 0]
    with Z h₁ h₂ hz X hx E he hu
  have hl := Real.log_pos (by simp [hz] : 1 < Z + (1 : ℝ))
  have hn : 0 ≤ primeDensity (Z ^ 2) := by
    have hv := MathlibExt.SelbergSieve.levelSum_ge_one (singleSieve (Z ^ 2)) (Z ^ 2)
      (pow_pos hz _)
    unfold primeDensity
    exact div_nonneg zero_le_one (zero_le_one.trans hv)
  have hs := transfer_weight (A := A) (T := siftedBlock A X Z) (filter_subset _ _)
    (primeMajor (Z ^ 2)) (fun _ _ => sq_nonneg _) (fun p hp =>
      (primeMajor_prime (pow_pos hz _) (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2).ge)
    (h₁ X hx E he hu) (by positivity) hn (fun t ht u hu' => h₂ X hx _ (hu _ ht _ hu'))
  refine dualBound_mono hs ?_
  rw [le_div_iff₀ hl, add_mul]
  have h₃ : Real.log (Z + 1 : ℝ) ≤ Z := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Z + 1)]
  have h₄ : (E.card : ℝ) * Real.log (Z + 1 : ℝ) ≤ (Z : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul (by exact_mod_cast he) h₃ hl.le (by positivity)
  have h₅ : (Z : ℝ) ^ 4 * (16 * A / (Z : ℝ) ^ 6 * X) * E.card *
      Real.log (Z + 1 : ℝ) ≤ 16 * A * (X : ℝ) := by
    rw [mul_assoc _ (E.card : ℝ)]
    refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans (le_of_eq ?_)
    field_simp
  linarith only [h₅, mul_le_mul_of_nonneg_right (single_level hz) (by positivity :
    0 ≤ (A : ℝ) * X)]

private lemma small_root (X r : ℕ) (hr : 0 < r) :
    ∃ Z : ℕ, Z ^ r ≤ X ∧ X < (Z + 1) ^ r := by
  have he : ∃ Z : ℕ, X < Z ^ r := ⟨X + 1, lt_of_lt_of_le (Nat.lt_succ_self X)
    (Nat.le_self_pow hr.ne' _)⟩
  have h := Nat.find_spec he
  have hp : Nat.find he ≠ 0 := by
    intro hh
    rw [hh, zero_pow hr.ne'] at h
    omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [hz] at h
  exact ⟨z, not_lt.mp (Nat.find_min he (by omega)), h⟩

private lemma root_log {X Z r : ℕ} (hx : 1 < X) (hu : X < (Z + 1) ^ r) :
    Real.log X ≤ r * Real.log (Z + 1 : ℝ) := by
  have hh : (X : ℝ) ≤ (Z + (1 : ℝ)) ^ r := by exact_mod_cast hu.le
  simpa only [Real.log_pow] using (Real.log_le_log (by positivity) hh)

private lemma sparse_range {Z X Y k : ℕ} (hk : 0 < k) (hz : 4 ≤ Z)
    (hx : Z ^ ((restrictionExp (2 * k) + 2) * k) ≤ X) (hy : X ≤ Y ^ k) :
    Z ^ restrictionExp (2 * k) ≤ Y / 2 ∧ Z ^ 2 < Y / 2 ∧ X ≤ (Y / 2) ^ (2 * k) := by
  rw [pow_mul] at hx
  have h := (Nat.pow_le_pow_iff_left hk.ne').mp (hx.trans hy)
  have hz₀ : 0 < Z := by omega
  have h₁ : Z ^ restrictionExp (2 * k) * 2 ≤ Y := by
    rw [pow_add] at h
    exact (Nat.mul_le_mul_left _ ((show 2 ≤ Z by omega).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))).trans h
  have h₂ := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h₁
  have h₃ : Z ^ 2 < Y / 2 := (Nat.pow_lt_pow_right (by omega : 1 < Z)
    (show 2 < restrictionExp (2 * k) by unfold restrictionExp; omega)).trans_le h₂
  have h₄ : 3 ≤ Y / 2 := by have := Nat.le_self_pow (by decide : 2 ≠ 0) Z; omega
  refine ⟨h₂,h₃,hy.trans ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (show Y ≤ (Y / 2) ^ 2 by
    rw [sq]; exact (show Y ≤ 3 * (Y / 2) by omega).trans (Nat.mul_le_mul_right _ h₄)) _

private lemma frequency_diff {A D X : ℕ} (ha : 1 < A) (hd : D ≤ X)
    {E : Finset ℤ} (he : E ⊆ frequencies D) (t : ℤ) (ht : t ∈ E) (u : ℤ) (hu : u ∈ E) :
    |(↑(t - u : ℤ) : ℝ) / A| ≤ X := by
  have h₁ := mem_Icc.mp (he ht)
  have h₂ := mem_Icc.mp (he hu)
  have h₃ : |t - u| ≤ 2 * (X : ℤ) := by rw [abs_le]; omega
  rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
  refine (by exact_mod_cast h₃ : |(↑(t - u : ℤ) : ℝ)| ≤ 2 * X).trans ?_
  rw [mul_comm (X : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (Nat.cast_nonneg _)

private lemma prime_sparse_cover {S : Finset Nat.Primes} {A Y Z : ℕ} (ha : 1 < A)
    (hz : Z ^ 2 < Y / 2) (hp : ∀ p ∈ S, Y ≤ 2 * (p : ℕ) ∧ (p : ℕ) ≤ 2 * Y) :
    S.image (fun p : Nat.Primes => (p : ℕ)) ⊆
      siftedBlock A (2 * Y) Z ∪ siftedBlock A Y Z ∪ siftedBlock A (Y / 2) Z := by
  intro n hn
  obtain ⟨p, hp', rfl⟩ := mem_image.mp hn
  obtain ⟨h₁,h₂⟩ := hp p hp'
  have h (x : ℕ) : x / A ≤ x / 2 := Nat.div_le_div_left ha (by decide)
  have hx := h (2 * Y)
  have hy := h Y
  have hz' := h (Y / 2)
  simp only [siftedBlock, mem_union, mem_filter, mem_Ioc, p.property, true_and]
  omega

private lemma prime_sparse_bound {A Y Z : ℕ} (ha : 1 < A) (hz : Z ^ 2 < Y / 2)
    {E : Finset ℤ} (h : ∀ M ≥ Y / 2,
      dualBound A (siftedBlock A M Z) E (64 * A * (M : ℝ) / Real.log (Z + 1 : ℝ)))
    {S : Finset Nat.Primes} (hp : ∀ p ∈ S, Y ≤ 2 * (p : ℕ) ∧ (p : ℕ) ≤ 2 * Y)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) :
    (∑ t ∈ E, ‖primeValue g S (t / (A : ℝ))‖ ^ 2) ≤
      (256 * A * (Y : ℝ) / Real.log (Z + 1 : ℝ)) ^ 2 := by
  let T := S.image (fun p : Nat.Primes => (p : ℕ))
  have hu := dualBound_subset (prime_sparse_cover ha hz hp) (dualBound_union
    (dualBound_union (h (2 * Y) (by omega)) (h Y (by omega))) (h (Y / 2) le_rfl))
  have hl : 0 ≤ Real.log (Z + 1 : ℝ) := Real.log_nonneg (by simp)
  have hv : dualBound A T E (256 * A * (Y : ℝ) / Real.log (Z + 1 : ℝ)) := by
    refine dualBound_mono hu ?_
    rw [← add_div, ← add_div, Nat.cast_mul, Nat.cast_ofNat]
    refine div_le_div_of_nonneg_right ?_ hl
    linarith only [mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.div_le_self Y 2)) (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
  have he (t : ℝ) : primeValue g S t = dirichletValue T g t := by
    refine sum_bij (s := S) (t := T) (fun p _ => (p : ℕ))
      (fun p hp => mem_image_of_mem _ hp) (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact ⟨p,hp,rfl⟩
  simp only [he]
  exact restriction_norm (by positivity) hv g hg

private lemma long_restriction (A k : ℕ) (hA : 1 < A) (hk : 0 < k) :
    ∃ (r : ℕ) (C : ℝ), 0 < r ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop, sparseEstimates A k r C X := by
  let r := (restrictionExp (2 * k) + 2) * k
  let C := 256 * (A : ℝ) * r
  have hr : 0 < r := by unfold r; positivity
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.1 ((sparse_sifted A (2 * k) hA).and
    (sparse_unweighted A (2 * k) hA))
  refine ⟨r,C,hr,hc,?_⟩
  filter_upwards [eventually_ge_atTop ((max 4 Z₀) ^ r), eventually_gt_atTop 1]
    with X hX hx D hd E he hcard Y hY hy hy' g hg
  obtain ⟨Z,hz,hu⟩ := small_root X r hr
  have hzr : max 4 Z₀ ≤ Z := Nat.lt_succ_iff.mp
    ((Nat.pow_lt_pow_iff_left hr.ne').mp (hX.trans_lt hu))
  obtain ⟨hz₄,hz₀⟩ := max_le_iff.mp hzr
  have hs := hZ₀ Z hz₀
  have hn : E.card ≤ Z := Nat.lt_succ_iff.mp
    ((Nat.pow_lt_pow_iff_left hr.ne').mp (hcard.trans_lt hu))
  obtain ⟨h₁,h₂,h₃⟩ := sparse_range hk hz₄ hz hy'
  have hf (M : ℕ) (hm : Y / 2 ≤ M) (t : ℤ) (ht : t ∈ E) (u : ℤ) (hu : u ∈ E) :
      |(↑(t - u : ℤ) : ℝ) / A| ≤ (M : ℝ) ^ (2 * k) :=
    (frequency_diff hA hd he _ ht _ hu).trans (by
      exact_mod_cast h₃.trans (Nat.pow_le_pow_left hm (2 * k)))
  constructor
  · intro S hp
    refine (prime_sparse_bound hA h₂ (fun M hm => hs.1 _ (h₁.trans hm) E hn (hf M hm))
      hp g hg).trans (pow_le_pow_left₀ ?_ ?_ 2)
    · exact div_nonneg (by positivity) (Real.log_nonneg (by simp))
    · have hl : 0 < Real.log (Z + 1 : ℝ) := Real.log_pos (by
        have : 0 < Z := by omega
        simp [this])
      rw [div_le_div_iff₀ hl (Real.log_pos (by exact_mod_cast hx))]
      unfold C
      linarith only [mul_le_mul_of_nonneg_left (root_log hx hu)
        (by positivity : 0 ≤ (A : ℝ) * Y)]
  · intro S hsub
    have hlen : Y / 2 ≤ X / Y := (Nat.div_le_self Y 2).trans ((Nat.le_div_iff_mul_le hY).mpr
      (by rw [← sq]; exact (Nat.pow_le_pow_right hY (by decide : 2 ≤ 4)).trans hy))
    have hv := dualBound_subset hsub (hs.2 _ (h₁.trans hlen) E hn (hf _ hlen))
    refine (restriction_norm (by positivity) hv g hg).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    rw [le_div_iff₀ (by positivity), mul_assoc]
    have h₄ : (↑(X / Y : ℕ) : ℝ) * Y ≤ X := by exact_mod_cast Nat.div_mul_le_self X Y
    have h₅ : 24 * (A : ℝ) ≤ C := by
      unfold C
      have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
      linarith only [le_mul_of_one_le_right (Nat.cast_nonneg A : (0 : ℝ) ≤ A) hr',
        Nat.cast_nonneg (α := ℝ) A]
    exact mul_le_mul h₅ h₄ (by positivity) hc.le

-- Restriction estimates on a sufficiently sparse frequency set for the long prime and
-- cofactor polynomials at a final power-of-X scale.
private lemma sparse_boxes (A : ℕ) (hA : 1 < A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (C : ℝ), 0 < r ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ D ≤ X, ∀ E ⊆ frequencies D, E.card ^ r ≤ X →
      ∃ (s : Finset Nat.Primes) (W : ℕ) (R : BoxCover s X A W), affordable R D ε ∧
        ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → restrictedBox g R E C := by
  exact sparse_boxes_of_estimates A hA hε (fun k hk => long_restriction A k hA hk)

section HighMoments

-- For two products of b primes times a cofactor, count collisions by fixing the
-- second tuple of primes. Each prime in the first tuple either occurs there or
-- must divide the remaining cofactor, in which case we can divide it out.
private abbrev Word (s : Finset Nat.Primes) (b : ℕ) := Fin b → ↥s

variable {s : Finset Nat.Primes} {b P M A D : ℕ}

private def wordVal (w : Word s b) := ∏ i, ((w i).val : ℕ)

private lemma word_pos (w : Word s b) : 0 < wordVal w :=
  prod_pos fun i _ => (w i).val.property.pos

private lemma word_bounds (w : Word s b)
    (hp : ∀ p ∈ s, P ≤ 2 * (p : ℕ) ∧ (p : ℕ) ≤ 2 * P) :
    P ^ b ≤ 2 ^ b * wordVal w ∧ wordVal w ≤ (2 * P) ^ b := by
  have hl := prod_le_prod (s := (univ : Finset (Fin b))) fun i _ => (hp _ (w i).property).1
  have hu := prod_le_prod (s := (univ : Finset (Fin b))) fun i _ => (hp _ (w i).property).2
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hl hu
  rw [mul_pow]
  exact ⟨hl,hu⟩

private lemma word_hit (w : Word s b) (p : ↥s) (h : (p.val : ℕ) ∣ wordVal w) :
    p ∈ (univ : Finset (Fin b)).image w := by
  obtain ⟨i, hi, hd⟩ := (p.val.property.prime.dvd_finsetProd_iff _).mp h
  have he := (Nat.prime_dvd_prime_iff_eq p.val.property (w i).val.property).mp hd
  exact mem_image.mpr ⟨i,hi,Subtype.ext (Subtype.ext he.symm)⟩

private lemma blockCard (hp : ∀ p ∈ s, P ≤ 2 * (p : ℕ) ∧ (p : ℕ) ≤ 2 * P) : s.card ≤ 2 * P := by
  have hs : s.image (fun p : Nat.Primes => (p : ℕ)) ⊆ Icc 1 (2 * P) := by
    intro n hn
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨p.property.one_le,(hp p hp').2⟩
  rw [← card_image_of_injective s (f := fun p : Nat.Primes => (p : ℕ))
    Nat.Primes.coe_nat_injective]
  exact (card_le_card hs).trans (by simp)

private def wordCount (s : Finset Nat.Primes) (j B M : ℕ) :=
  ∑ w : Word s j, ∑ n ∈ Icc 1 M, if wordVal w ∣ B * n then (1 : ℝ) else 0

private lemma wordCount_step {j B : ℕ} (p : ↥s) (M : ℕ) :
    (∑ w : Word s j, ∑ n ∈ Icc 1 M, if (p.val : ℕ) * wordVal w ∣ B * n then (1 : ℝ) else 0) ≤
      if (p.val : ℕ) ∣ B then wordCount s j B M else wordCount s j B (M / p.val) := by
  split
  · refine sum_le_sum fun w _ => sum_le_sum fun n _ => ?_
    split_ifs with h h' <;> norm_num
    exact False.elim (h' (dvd_of_mul_left_dvd h))
  · rename_i hn
    refine sum_le_sum fun w _ => ?_
    let f (n : ℕ) := if (p.val : ℕ) * wordVal w ∣ B * n then (1 : ℝ) else 0
    have he : (∑ n ∈ Icc 1 M, f n) = ∑ n ∈ Icc 1 M, if (p.val : ℕ) ∣ n then f n else 0 := by
      refine sum_congr rfl fun n _ => ?_
      by_cases hd : (p.val : ℕ) ∣ n
      · rw [ite_eq_left hd]
      · have h : ¬(p.val : ℕ) * wordVal w ∣ B * n := fun hv =>
          hd ((p.val.property.dvd_mul.mp (dvd_of_mul_right_dvd hv)).resolve_left hn)
        rw [ite_eq_right hd, show f n = 0 from ite_eq_right h]
    refine le_of_eq (he.trans ?_)
    rw [sum_over_dvd f p.val.property.pos]
    refine sum_congr rfl fun n _ => ?_
    unfold f
    rw [mul_left_comm B]
    simp only [Nat.mul_dvd_mul_iff_left p.val.property.pos]

private lemma wordCount_bound (w : Word s b) (hP : 0 < P)
    (hp : ∀ p ∈ s, P ≤ 2 * (p : ℕ) ∧ (p : ℕ) ≤ 2 * P) (j M : ℕ) :
    wordCount s j (wordVal w) M ≤ (b + (4 : ℝ)) ^ j * M := by
  induction j generalizing M with
  | zero => simp [wordCount, wordVal]
  | succ j ih =>
    let B := wordVal w
    let c := (b + (4 : ℝ)) ^ j
    let T := (univ : Finset (Fin b)).image w
    have hc : 0 ≤ c := by unfold c; positivity
    have h₁ (p : ↥s) :
        (∑ v : Word s j, ∑ n ∈ Icc 1 M, if (p.val : ℕ) * wordVal v ∣ B * n then (1 : ℝ) else 0) ≤
          (if p ∈ T then c * M else 0) + c * (2 * M / (P : ℝ)) := by
      refine (wordCount_step p M).trans ?_
      split
      · rename_i hd
        rw [ite_eq_left (word_hit w p hd)]
        exact (ih M).trans (le_add_of_nonneg_right (by positivity))
      · refine (ih _).trans (le_add_of_nonneg_of_le (by split <;> positivity) ?_)
        refine mul_le_mul_of_nonneg_left ?_ hc
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast (show M / p.val * P ≤ 2 * M by
          refine (Nat.mul_le_mul_left _ (hp _ p.property).1).trans ?_
          rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    have he : wordCount s (j + 1) B M = ∑ p : ↥s, ∑ v : Word s j,
        ∑ n ∈ Icc 1 M, if (p.val : ℕ) * wordVal v ∣ B * n then (1 : ℝ) else 0 := by
      unfold wordCount
      rw [← (Fin.consEquiv (fun _ : Fin (j + 1) => ↥s)).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun p _ => sum_congr rfl fun v _ => ?_
      have heq : wordVal ((Fin.consEquiv (fun _ : Fin (j + 1) => ↥s)) (p,v)) =
          (p.val : ℕ) * wordVal v := by
        rw [wordVal, Fin.prod_univ_succ]
        simp [Fin.consEquiv, wordVal]
      rw [heq]
    rw [he, pow_succ]
    refine (sum_le_sum fun p _ => h₁ p).trans ?_
    rw [sum_add_distrib, ← sum_filter, show univ.filter (fun p => p ∈ T) = T by ext; simp,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, Fintype.card_coe]
    have ht : T.card ≤ b := card_image_le.trans (by simp)
    have hu : (s.card : ℝ) ≤ 2 * P := by exact_mod_cast blockCard hp
    refine (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity))
      (mul_le_mul_of_nonneg_right hu (by positivity))).trans (le_of_eq ?_)
    unfold c
    field_simp
    ring

private def words (s : Finset Nat.Primes) (b : ℕ) (T : Finset ℕ) :=
  (univ : Finset (Word s b)) ×ˢ T

private def indexVal (x : Word s b × ℕ) := wordVal x.1 * x.2

private def coef (g : ℕ → ℂ) (x : Word s b × ℕ) := (∏ i, g (x.1 i).val) * g x.2

private def powerCoef (g : ℕ → ℂ) (s : Finset Nat.Primes) (b : ℕ) (T : Finset ℕ) (n : ℕ) :=
  ∑ x ∈ words s b T with indexVal x = n, coef g x

private def wordMultiplicity (s : Finset Nat.Primes) (b : ℕ) (T : Finset ℕ) (n : ℕ) :=
  (((words s b T).filter fun x => indexVal x = n).card : ℝ)

private lemma multiplicity_le (s : Finset Nat.Primes) (b : ℕ) (T : Finset ℕ) (n : ℕ) :
    wordMultiplicity s b T n ≤ ∑ v : Word s b, if wordVal v ∣ n then (1 : ℝ) else 0 := by
  have he : wordMultiplicity s b T n =
      ∑ x ∈ words s b T, if indexVal x = n then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl
  rw [he, words, sum_product]
  refine sum_le_sum fun v _ => ?_
  split
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    refine Nat.cast_le_one.mpr (card_le_one.mpr ?_)
    intro a ha c hc
    exact Nat.eq_of_mul_eq_mul_left (word_pos v)
      ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm)
  · rename_i h
    exact le_of_eq (sum_eq_zero fun m _ => ite_eq_right fun hv => h
      ((dvd_mul_right (wordVal v) m).trans (dvd_of_eq hv)))

private lemma sum_multiplicity (w : Word s b) (hP : 0 < P)
    (hp : ∀ p ∈ s, P ≤ 2 * (p : ℕ) ∧ (p : ℕ) ≤ 2 * P) {T : Finset ℕ} (ht : T ⊆ Icc 1 M) :
    (∑ m ∈ T, wordMultiplicity s b T (wordVal w * m)) ≤ (b + (4 : ℝ)) ^ b * M := by
  refine (sum_le_sum (fun m _ => multiplicity_le s b T (wordVal w * m))).trans ?_
  rw [sum_comm]
  exact (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg ht
    (fun _ _ _ => by split <;> simp)).trans (wordCount_bound w hP hp b M)

private lemma coeff_bound {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (s : Finset Nat.Primes)
    (b : ℕ) (T : Finset ℕ) (n : ℕ) : ‖powerCoef g s b T n‖ ≤ wordMultiplicity s b T n := by
  have h (x : Word s b × ℕ) : ‖coef g x‖ ≤ 1 := by
    rw [coef, norm_mul, norm_prod]
    exact (mul_le_of_le_one_right (by positivity) (hg _)).trans
      (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hg _))
  unfold powerCoef wordMultiplicity
  simpa using norm_sum_le_of_le ((words s b T).filter fun x => indexVal x = n) (fun x _ => h x)

private lemma coeff_energy {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (hP : 0 < P)
    (hp : ∀ p ∈ s, P ≤ 2 * (p : ℕ) ∧ (p : ℕ) ≤ 2 * P) {T : Finset ℕ} (ht : T ⊆ Icc 1 M)
    {I : Finset ℕ} (hm : ∀ x ∈ words s b T, indexVal x ∈ I) :
    (∑ n ∈ I, ‖powerCoef g s b T n‖ ^ 2) ≤ (2 * (P : ℝ)) ^ b * ((b + (4 : ℝ)) ^ b * M) := by
  have he (n : ℕ) : wordMultiplicity s b T n ^ 2 =
      ∑ x ∈ words s b T with indexVal x = n, wordMultiplicity s b T (indexVal x) := by
    rw [sum_congr rfl (fun x hx => congrArg (wordMultiplicity s b T) (mem_filter.mp hx).2),
      sum_const, nsmul_eq_mul, sq]
    rfl
  refine (sum_le_sum fun n _ =>
    pow_le_pow_left₀ (norm_nonneg _) (coeff_bound hg s b T n) 2).trans ?_
  simp only [he]
  rw [sum_fiberwise_of_maps_to hm, words, sum_product]
  refine (sum_le_sum fun w _ => sum_multiplicity w hP hp ht).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast blockCard hp) _) (by positivity)

private lemma phase_word (w : Word s b) (t : ℝ) :
    powerPhase t (wordVal w) = ∏ i, powerPhase t (w i).val := by
  have he (u : Finset (Fin b)) : powerPhase t (∏ i ∈ u, ((w i).val : ℕ)) =
      ∏ i ∈ u, powerPhase t (w i).val := by
    induction u using Finset.induction_on with
    | empty => simp [powerPhase]
    | @insert a u ha ih =>
      rw [prod_insert ha, prod_insert ha, phase_product t (w a).val.property.pos
        (prod_pos fun i _ => (w i).val.property.pos), ih]
  exact he univ

private lemma coeff_factor (g : ℕ → ℂ) (t : ℝ) {T : Finset ℕ} (ht : ∀ m ∈ T, 0 < m)
    {I : Finset ℕ} (hm : ∀ x ∈ words s b T, indexVal x ∈ I) :
    dirichletValue I (powerCoef g s b T) t = primeValue g s t ^ b * dirichletValue T g t := by
  have he (n : ℕ) : powerCoef g s b T n * powerPhase t n =
      ∑ x ∈ words s b T with indexVal x = n, coef g x * powerPhase t (indexVal x) := by
    rw [powerCoef, sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  have hp : primeValue g s t ^ b = ∑ w : Word s b,
      ∏ i, g (w i).val * powerPhase t (w i).val := by
    have h := Fintype.prod_sum (fun (_ : Fin b) (p : ↥s) => g p.val * powerPhase t p.val)
    rw [prod_const, card_univ, Fintype.card_fin] at h
    refine Eq.trans ?_ h
    rw [primeValue, ← sum_attach]
    rfl
  rw [dirichletValue]
  simp only [he]
  rw [sum_fiberwise_of_maps_to hm, words, sum_product, hp, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [dirichletValue, mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun m hm => ?_
  change (∏ i, g (w i).val) * g m * powerPhase t (wordVal w * m) = _
  rw [phase_product t (word_pos w) (ht m hm), phase_word]
  ring

private lemma word_range (hA : 1 < A) (hp : ∀ p ∈ s, P ≤ 2 * (p : ℕ) ∧ (p : ℕ) ≤ 2 * P)
    {T : Finset ℕ} (ht : T ⊆ Ioc (M / A) M) (x : Word s b × ℕ) (hx : x ∈ words s b T) :
    indexVal x ∈ Ioc ((2 * P) ^ b * M / (4 ^ b * A)) ((2 * P) ^ b * M) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (ht (mem_product.mp hx).2)
  have ha : 0 < A := by omega
  have hlt := (Nat.div_lt_iff_lt_mul ha).mp hl
  obtain ⟨h₁,h₂⟩ := word_bounds x.1 hp
  refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_,Nat.mul_le_mul h₂ hu⟩
  have h₃ : (2 * P) ^ b ≤ 4 ^ b * wordVal x.1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, mul_pow, mul_pow, mul_assoc]
    exact Nat.mul_le_mul_left _ h₁
  exact (Nat.mul_le_mul_right M h₃).trans_lt ((Nat.mul_lt_mul_of_pos_left hlt
    (Nat.mul_pos (by positivity) (word_pos _))).trans_eq (by unfold indexVal; ring))

private lemma dilated_band (A D J X : ℕ) (hj : 0 < J) (g : ℕ → ℂ) :
    (∑ k ∈ frequencies D, ‖dirichletValue (Ioc (X / (J * A)) X) g (k / (A : ℝ))‖ ^ 2) ≤
      bandMass g X (J * A) (J * D) := by
  let f (k : ℤ) := ‖dirichletValue (Ioc (X / (J * A)) X) g (k / (↑(J * A : ℕ) : ℝ))‖ ^ 2
  let d (k : ℤ) := (J : ℤ) * k
  have hj' : (0 : ℤ) < J := by exact_mod_cast hj
  have hsub : (frequencies D).image d ⊆ frequencies (J * D) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have h := mul_le_mul_of_nonneg_left (abs_le.mpr (mem_Icc.mp hk)) hj'.le
    refine mem_Icc.mpr (abs_le.mp ?_)
    unfold d
    rw [abs_mul, abs_of_pos hj', Nat.cast_mul]
    exact h
  change _ ≤ ∑ k ∈ frequencies (J * D), f k
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
  rw [sum_image (show Set.InjOn d ↑(frequencies D) from fun _ _ _ _ h =>
    mul_left_cancel₀ hj'.ne' h)]
  refine sum_congr rfl fun k _ => ?_
  unfold f d
  push_cast
  rw [mul_div_mul_left _ _ (by positivity : (J : ℝ) ≠ 0)]

private lemma moment_algebra (A b : ℕ) (hA : 1 < A) (hP : 0 < P) (hM : 0 < M)
    (hd : D ≤ P ^ b * M) :
    (2 * (↑(4 ^ b * D : ℕ) : ℝ) + 1 + 12 * (↑(4 ^ b * A : ℕ) : ℝ) * ↑((2 * P) ^ b * M : ℕ)) *
      ((2 * (P : ℝ)) ^ b * ((b + (4 : ℝ)) ^ b * M)) ≤
        15 * A * (16 * (b + (4 : ℝ))) ^ b * ((P : ℝ) ^ b) ^ 2 * M ^ 2 := by
  let U := (↑(4 ^ b * A : ℕ) : ℝ) * ↑((2 * P) ^ b * M : ℕ)
  have ha : 0 < A := by omega
  have hu : (1 : ℝ) ≤ U := by
    unfold U
    exact_mod_cast (by positivity : 0 < 4 ^ b * A * ((2 * P) ^ b * M))
  have he : (↑(4 ^ b * D : ℕ) : ℝ) ≤ U := by
    unfold U
    have h : 4 ^ b * D ≤ 4 ^ b * A * ((2 * P) ^ b * M) := by
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ ha) (hd.trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
    exact_mod_cast h
  have hc : 2 * (↑(4 ^ b * D : ℕ) : ℝ) + 1 + 12 * U ≤ 15 * U := by linarith only [he,hu]
  rw [mul_assoc 12]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq ?_)
  unfold U
  push_cast
  rw [show (16 : ℝ) = 4 * 2 * 2 by norm_num]
  simp only [mul_pow]
  ring

private lemma prime_moment {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (hA : 1 < A)
    (hP : 0 < P) (hM : 0 < M) (hp : ∀ p ∈ s, P ≤ 2 * (p : ℕ) ∧ (p : ℕ) ≤ 2 * P)
    {T : Finset ℕ} (ht : T ⊆ Ioc (M / A) M) (hd : D ≤ P ^ b * M) :
    (∑ k ∈ frequencies D, ‖primeValue g s (k / (A : ℝ)) ^ b *
      dirichletValue T g (k / (A : ℝ))‖ ^ 2) ≤
        15 * A * (16 * (b + (4 : ℝ))) ^ b * ((P : ℝ) ^ b) ^ 2 * M ^ 2 := by
  have ht' : T ⊆ Icc 1 M := fun n hn => mem_Icc.mpr
    ⟨Nat.zero_lt_of_lt (mem_Ioc.mp (ht hn)).1,(mem_Ioc.mp (ht hn)).2⟩
  have hm := word_range (b := b) hA hp ht
  have hs := dilated_band A D (4 ^ b) ((2 * P) ^ b * M) (by positivity) (powerCoef g s b T)
  simp only [coeff_factor g _ (fun _ h => (mem_Icc.mp (ht' h)).1) hm] at hs
  have ha : 1 < 4 ^ b * A := hA.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  exact hs.trans ((band_sieve ha (by positivity) _ _).trans
    ((mul_le_mul_of_nonneg_left (coeff_energy hg hP hp ht' hm) (by positivity)).trans
      (moment_algebra A b hA hP hM hd)))

private lemma restricted_moment {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (hA : 1 < A)
    (hP : 0 < P) (hM : 0 < M) (hp : ∀ p ∈ s, P ≤ 2 * (p : ℕ) ∧ (p : ℕ) ≤ 2 * P)
    {T : Finset ℕ} (ht : T ⊆ Ioc (M / A) M) (hd : D ≤ P ^ b * M)
    {E : Finset ℤ} (he : E ⊆ frequencies D) {R : ℝ}
    (h : ∀ k ∈ E, P ≤ R * ‖primeValue g s (k / (A : ℝ))‖) :
    (∑ k ∈ E, ‖dirichletValue T g (k / (A : ℝ))‖ ^ 2) ≤
      15 * A * (16 * (b + (4 : ℝ)) * R ^ 2) ^ b * M ^ 2 := by
  let F (k : ℤ) := ‖primeValue g s (k / (A : ℝ)) ^ b * dirichletValue T g (k / (A : ℝ))‖ ^ 2
  have h₁ (k : ℤ) (hk : k ∈ E) :
      ((P : ℝ) ^ b) ^ 2 * ‖dirichletValue T g (k / (A : ℝ))‖ ^ 2 ≤ (R ^ b) ^ 2 * F k := by
    unfold F
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc, ← mul_pow (R ^ b), ← mul_pow R]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (h k hk) _) _) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((P : ℝ) ^ b) ^ 2)
  have h₂ := sum_le_sum h₁
  rw [← mul_sum, ← mul_sum] at h₂
  refine h₂.trans ((mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg he
    (fun _ _ _ => sq_nonneg _)).trans (prime_moment hg hA hP hM hp ht hd))
      (sq_nonneg (R ^ b))).trans (le_of_eq ?_))
  rw [mul_pow (16 * _), ← pow_mul R, ← pow_mul R, mul_comm b 2]
  ring

end HighMoments

section Iteration

-- The scale parameter n controls an interval of prime logarithms. In the next
-- interval the permitted exponent increases by an amount of order n⁻².
private def bottom (n : ℕ) := 64 ^ (2 ^ (n ^ 4))
private def topPrime (n : ℕ) := 64 ^ (2 ^ (n ^ 4 + n ^ 2))
private def overhead (n : ℕ) := 64 ^ (10 * (n + 2) ^ 4)
private def growth (r n : ℕ) : ℝ := (1 - 1 / (n + (1 : ℝ))) / r
private def margin (r n : ℕ) : ℝ := 1 / ((r : ℝ) * (n + 1) * (n + 2))
private def barrier (r n P : ℕ) := Real.exp ((growth r n + margin r n / 2) * Real.log P / 2)
private def stagePrimes (n : ℕ) := primeBand (bottom n) (topPrime n)

private lemma growth_step {r : ℕ} (hr : 0 < r) (n : ℕ) :
    growth r (n + 1) = growth r n + margin r n := by
  unfold growth margin
  push_cast
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
  field_simp
  ring

private lemma growth_range {r : ℕ} (hr : 0 < r) (n : ℕ) :
    0 ≤ growth r n ∧ growth r n ≤ 1 / r ∧ 1 / (r : ℝ) ≤ 1 := by
  have hn : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  exact ⟨div_nonneg (sub_nonneg.mpr hn) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (Nat.cast_nonneg _),
    (div_le_one (by positivity)).mpr (by exact_mod_cast hr)⟩

private lemma bottom_strict : StrictMono bottom := by
  intro n m h
  exact Nat.pow_lt_pow_right (by decide : 1 < (64 : ℕ)) (Nat.pow_lt_pow_right (by decide)
    (Nat.pow_lt_pow_left h (by decide)))

private lemma bottom_large (n : ℕ) : 64 ≤ bottom n := Nat.le_self_pow (by positivity) _

private lemma prime_gap (n : ℕ) : n ^ 4 + n ^ 2 + n ≤ (n + 1) ^ 4 := by
  exact_mod_cast (show (n : ℝ) ^ 4 + (n : ℝ) ^ 2 + n ≤ ((n : ℝ) + 1) ^ 4 by
    linarith only [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n,
      show 0 ≤ (n : ℝ) ^ 3 by positivity, zero_le_one (α := ℝ)])

private lemma top_le (n : ℕ) : topPrime n ≤ bottom (n + 1) := by
  have := prime_gap n
  exact Nat.pow_le_pow_right (by decide : 0 < (64 : ℕ))
    (Nat.pow_le_pow_right (by decide) (by omega))

private lemma stage_band (n : ℕ) :
    (n : ℝ) ^ 2 * (1 / (8 * Real.log 64)) ≤ harmonicMass (stagePrimes n) := by
  have h := band_mass_large (2 ^ (n ^ 4)) (n ^ 2) (by positivity)
  rw [Nat.cast_pow, ← pow_add, add_comm (n ^ 2)] at h
  exact h

private lemma overhead_large (n : ℕ) : 64 ≤ overhead n := Nat.le_self_pow (by positivity) _

private lemma overhead_moment (n : ℕ) : 6 * 2 ^ ((n + 2) ^ 4) ≤ overhead n := by
  let m := (n + 2) ^ 4
  change 6 * 2 ^ m ≤ 64 ^ (10 * m)
  have hm : 0 < m := by unfold m; positivity
  refine le_trans (Nat.mul_le_mul (by decide : 6 ≤ 64) (Nat.pow_le_pow_left
    (by decide : 2 ≤ 64) m)) ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma overhead_sq (n : ℕ) : n ^ 2 ≤ overhead n := by
  have h₁ : n ^ 2 ≤ (n + 2) ^ 4 := (Nat.pow_le_pow_left (by omega : n ≤ n + 2) _).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  exact h₁.trans ((Nat.lt_two_pow_self).le.trans ((Nat.le_mul_of_pos_left _
    (by decide : 0 < 6)).trans (overhead_moment n)))

private lemma moment_order {n P Y : ℕ} (hP : bottom n ≤ P) (hY : Y ≤ bottom (n + 2))
    (hy : 0 < Y) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ overhead n ∧ Y ≤ P ^ b ∧ P ^ b ≤ P * Y := by
  have hp : 1 < P := (by decide : 1 < 64).trans_le ((bottom_large n).trans hP)
  have he : ∃ j : ℕ, Y ≤ P ^ (j + 1) := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt Y hp
    exact ⟨m,hm.le.trans (Nat.pow_le_pow_right hp.le (by omega))⟩
  let j := Nat.find he
  have hj : Y ≤ P ^ (j + 1) := Nat.find_spec he
  have hu : P ^ j ≤ Y := by
    cases hj' : j with
    | zero => rwa [pow_zero]
    | succ m => exact (lt_of_not_ge (Nat.find_min he (show m < j by omega))).le
  have hb : j + 1 ≤ overhead n := by
    by_cases h : j = 0
    · rw [h, zero_add]; exact (by decide : 1 ≤ 64).trans (overhead_large n)
    have hj' : P ^ j < Y := by
      obtain ⟨m,hj'⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [hj']
      exact lt_of_not_ge (Nat.find_min he (show m < j by omega))
    have hlt : P ^ j < P ^ (overhead n) := hj'.trans_le (hY.trans (by
      unfold bottom
      rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul]
      exact (Nat.pow_le_pow_right (by decide) (overhead_moment n)).trans
        (Nat.pow_le_pow_left hp _)))
    exact lt_of_not_ge fun h => hlt.not_ge (Nat.pow_le_pow_right hp.le h)
  exact ⟨j+1,by omega,hb,hj,by rw [pow_succ']; exact Nat.mul_le_mul_left _ hu⟩

private lemma scales_eventually (r : ℕ) (hr : 0 < r) : ∀ᶠ n : ℕ in atTop,
    1000 * (r : ℝ) * (n + (2 : ℝ)) ^ 6 ≤ 2 ^ n := by
  have hm := (tendsto_pow_const_div_const_pow_of_one_lt 6 (by norm_num : (1 : ℝ) < 2)).const_mul
    (1000 * (r : ℝ) * 64)
  rw [mul_zero] at hm
  filter_upwards [hm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 2] with n hn h₂
  change 1000 * (r : ℝ) * 64 * ((n : ℝ) ^ 6 / 2 ^ n) < 1 at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hn
  have h₁ : (n : ℝ) + 2 ≤ 2 * n := by linarith [show 2 ≤ (n : ℝ) by exact_mod_cast h₂]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 6)
    (by positivity : 0 ≤ 1000 * (r : ℝ))).trans ?_
  linarith only [hn]

private lemma log_bottom (n : ℕ) :
    Real.log (bottom n) = 2 ^ (n ^ 4) * Real.log 64 := by
  unfold bottom
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]

private lemma log_topPrime (n : ℕ) :
    Real.log (topPrime n) = 2 ^ (n ^ 4 + n ^ 2) * Real.log 64 := by
  unfold topPrime
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]

private lemma log_overhead (n : ℕ) :
    Real.log (overhead n) = 10 * ((n : ℝ) + 2) ^ 4 * Real.log 64 := by
  unfold overhead
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  rfl

private lemma scale_separation {n r P Y : ℕ} (hr : 0 < r)
    (hs : 1000 * (r : ℝ) * (n + (2 : ℝ)) ^ 6 ≤ 2 ^ n)
    (hp : bottom n ≤ P) (hp' : P ≤ topPrime n) (hy : bottom (n + 1) ≤ Y) :
    40 * Real.log (overhead n) ≤ margin r n * Real.log P ∧
      8 * Real.log P ≤ margin r n * Real.log Y := by
  have h₀ := (by decide : 0 < 64).trans_le (bottom_large n)
  have h₁ := h₀.trans_le hp
  have h₂ := (by decide : 0 < 64).trans_le (bottom_large (n+1))
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 64)
  have hl := Real.log_le_log (by exact_mod_cast h₀ : 0 < (bottom n : ℝ)) (Nat.cast_le.mpr hp)
  have hu := Real.log_le_log (by exact_mod_cast h₁ : 0 < (P : ℝ)) (Nat.cast_le.mpr hp')
  have hv := Real.log_le_log (by exact_mod_cast h₂ : 0 < (bottom (n+1) : ℝ)) (Nat.cast_le.mpr hy)
  rw [log_bottom] at hl hv
  rw [log_topPrime] at hu
  rw [log_overhead, margin, one_div, le_inv_mul_iff₀ (by positivity),
    le_inv_mul_iff₀ (by positivity)]
  have ha : (n : ℝ) + 1 ≤ n + 2 := by linarith
  have hb : 2 ^ n ≤ (2 : ℝ) ^ (n ^ 4) := pow_le_pow_right₀ (by norm_num)
    (Nat.le_self_pow (by decide) _)
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hs.trans hb) hL.le).trans hl)
    linarith only [mul_le_mul_of_nonneg_left ha (by positivity :
      0 ≤ (r : ℝ) * (n + (2 : ℝ)) ^ 5 * Real.log 64),
      show 0 ≤ (r : ℝ) * (n + (2 : ℝ)) ^ 6 * Real.log 64 by positivity]
  · have h₃ : (r : ℝ) * (n + 1) * (n + 2) * 8 ≤ 2 ^ n := by
      have ht : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + 2) ^ 6 := pow_le_pow_right₀
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by decide)
      linarith only [hs, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r),
        mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (r : ℝ) * (n + 2)),
        show 0 ≤ (r : ℝ) * (n + 2) ^ 2 by positivity]
    rw [← mul_assoc]
    refine (mul_le_mul h₃ hu (Real.log_natCast_nonneg _) (by positivity)).trans ?_
    rw [← mul_assoc, ← pow_add, add_comm n]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (prime_gap n)) hL.le).trans hv

private lemma moment_log_cost {a e p y z b : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (ha' : a + e ≤ 1)
    (hp : 0 ≤ p) (hy : 0 ≤ y) (hb : 0 ≤ b) (h₁ : b * p ≤ p + y)
    (h₂ : 40 * z ≤ e * p) (h₃ : 8 * p ≤ e * y) :
    b * (5 * z + (a + e / 2) * p) ≤ (a + e) * y := by
  have hu : p ≤ y := by
    linarith only [mul_le_mul_of_nonneg_right ha' hy, h₃, mul_nonneg ha hy, hp]
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ a + e / 2),
    mul_le_mul_of_nonneg_right ha' hp, mul_nonneg he hp,
    mul_le_mul_of_nonneg_left h₂ hb, mul_le_mul_of_nonneg_left h₁ he,
    mul_le_mul_of_nonneg_left hu he, h₃, mul_nonneg he hy]

private lemma propagation_factor {n r P Y b A : ℕ} (hr : 0 < r) (hA : 0 < A)
    (hs : 1000 * (r : ℝ) * (n + (2 : ℝ)) ^ 6 ≤ 2 ^ n)
    (hp : bottom n ≤ P) (hp' : P ≤ topPrime n) (hy : bottom (n + 1) ≤ Y)
    (hb : 1 ≤ b) (hb' : b ≤ overhead n) (hu : P ^ b ≤ P * Y)
    (h₀ : 15 * A ≤ overhead n) :
    overhead n * (15 * (A : ℝ) * (16 * (b + (4 : ℝ)) * barrier r n P ^ 2) ^ b) ≤
      Real.exp (growth r (n + 1) * Real.log Y) := by
  obtain ⟨hl,hg⟩ := scale_separation hr hs hp hp' hy
  have hz := overhead_large n
  have hz' : (64 : ℝ) ≤ overhead n := by exact_mod_cast hz
  have hz₁ : (0 : ℝ) < overhead n := by linarith
  have hl₁ : 0 < P := (by decide : 0 < 64).trans_le ((bottom_large n).trans hp)
  have hl₂ : 0 < Y := (by decide : 0 < 64).trans_le ((bottom_large _).trans hy)
  have hb₁ : (b : ℝ) * Real.log P ≤ Real.log P + Real.log Y := by
    have h := Real.log_le_log (by positivity : 0 < (P : ℝ) ^ b)
      (by exact_mod_cast hu : (P : ℝ) ^ b ≤ (P : ℝ) * Y)
    rwa [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at h
  have he : 0 < margin r n := by unfold margin; positivity
  have h₁ : growth r n + margin r n ≤ 1 := by
    rw [← growth_step hr]
    exact (growth_range hr _).2.1.trans (growth_range hr n).2.2
  have hc := moment_log_cost (growth_range hr n).1 he.le h₁ (Real.log_natCast_nonneg P)
    (Real.log_natCast_nonneg Y) (Nat.cast_nonneg b) hb₁ hl hg
  have hl₃ : 16 * (b + (4 : ℝ)) ≤ (overhead n : ℝ) ^ 3 := by
    have h₂ : (b : ℝ) ≤ overhead n := by exact_mod_cast hb'
    have h₃ : (overhead n : ℝ) ^ 2 ≤ (overhead n : ℝ) ^ 3 := pow_le_pow_right₀
      (by linarith) (by decide)
    linarith only [h₂,h₃,hz',mul_le_mul_of_nonneg_right hz' hz₁.le]
  have hl₄ : Real.log (16 * (b + (4 : ℝ))) ≤ 3 * Real.log (overhead n) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hl₃
  have hl₅ := Real.log_le_log (by positivity : 0 < 15 * (A : ℝ))
    (by exact_mod_cast h₀ : 15 * (A : ℝ) ≤ overhead n)
  have hb₂ : 0 < barrier r n P := Real.exp_pos _
  rw [← mul_assoc, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_mul (by positivity : 16 * (b + (4 : ℝ)) ≠ 0) (by positivity),
    Real.log_pow, barrier, Real.log_exp, growth_step hr]
  push_cast
  linarith only [hc, hl₅, mul_le_mul_of_nonneg_left hl₄ (Nat.cast_nonneg b),
    mul_le_mul_of_nonneg_right (by exact_mod_cast hb : 1 ≤ (b : ℝ))
      (Real.log_natCast_nonneg (overhead n))]
private lemma removal_factor {n r P : ℕ} (hr : 0 < r)
    (hs : 1000 * (r : ℝ) * (n + (2 : ℝ)) ^ 6 ≤ 2 ^ n)
    (hp : bottom n ≤ P) (hp' : P ≤ topPrime n) :
    (n : ℝ) ^ 2 * (overhead n : ℝ) ^ 2 * Real.exp (growth r n * Real.log P) ≤
      barrier r n P ^ 2 := by
  have h := (scale_separation hr hs hp hp' le_rfl).1
  have hz : (0 : ℝ) < overhead n := by
    exact_mod_cast (by decide : 0 < 64).trans_le (overhead_large n)
  have hu : (n : ℝ) ^ 2 ≤ overhead n := by exact_mod_cast overhead_sq n
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
    (Real.exp_pos _).le).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by unfold barrier; positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow, Real.log_pow, barrier, Real.log_exp]
  push_cast
  linarith only [h, Real.log_natCast_nonneg (overhead n)]

private lemma stepWidth_lower {B : ℕ} (hb : 0 < B) : 1 / (B + 1 : ℝ) ≤ stepWidth B := by
  refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos
    (by positivity : 0 < 1 + 1 / (B : ℝ)))
  field_simp
  ring

private lemma stage_bucket_count (n X A : ℕ) (hn : 0 < n) :
    (geometricCover (stagePrimes n) X A (n ^ 2) (pow_pos hn _)).blocks.card ≤ overhead n := by
  have hc := bucket_count (stagePrimes n) X A (n ^ 2) (pow_pos hn _) (H := topPrime n)
    (fun _ h => (mem_band.mp h).2)
  have hw := stepWidth_lower (pow_pos hn 2)
  have h₁ : Real.log (topPrime n) / stepWidth (n ^ 2) ≤
      2 ^ (n ^ 4 + n ^ 2) * 64 * ((↑(n ^ 2 : ℕ) : ℝ) + 1) := by
    refine (div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) (by positivity) hw).trans ?_
    rw [log_topPrime, one_div, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 64)])
      (by positivity)) (by positivity)
  have h₂ : 2 ^ (n ^ 4 + n ^ 2) * 64 * (n ^ 2 + 1) + 1 ≤ overhead n := by
    have h₃ : n ^ 2 + 1 ≤ 2 ^ (n ^ 2) := Nat.lt_two_pow_self
    have he := Nat.mul_le_mul_left (2 ^ (n ^ 4 + n ^ 2) * 64) h₃
    have h₄ : n ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
    have h₅ : n ^ 2 ≤ (n + 2) ^ 4 := (Nat.pow_le_pow_left (by omega : n ≤ n + 2) _).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
    have h₆ : 0 < (n + 2) ^ 4 := by positivity
    suffices 2 ^ (n ^ 4 + n ^ 2) * 64 * 2 ^ (n ^ 2) < overhead n by omega
    unfold overhead
    rw [show 64 = (2 : ℕ) ^ 6 by decide, ← pow_add, ← pow_add, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.cast_le (α := ℝ) |>.mp (hc.trans ((add_le_add_left h₁ 1).trans
    (by exact_mod_cast h₂)))

private def stageCost (K : ℝ) (n : ℕ) := K / (n : ℝ) ^ 2

private structure RegularStage (A r : ℕ) (K : ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  large : 15 * A ≤ overhead n
  scale : 1000 * (r : ℝ) * (n + (2 : ℝ)) ^ 6 ≤ 2 ^ n
  mass : 1 ≤ harmonicMass (stagePrimes n)
  covers : ∀ X D : ℕ, D ≤ X → bottom (n + 1) ≤ X →
    affordable (geometricCover (stagePrimes n) X A (n ^ 2) (pow_pos pos _)) D (stageCost K n)

private lemma stage_sq (n : ℕ) : n ^ 2 ≤ bottom (n + 1) := by
  have h : n ^ 2 ≤ (n + 1) ^ 4 := (Nat.pow_le_pow_left (by omega : n ≤ n + 1) _).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  exact h.trans (Nat.lt_two_pow_self.le.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by decide) _)))

private lemma regular_stages (A r : ℕ) (hA : 1 < A) (hr : 0 < r) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop, RegularStage A r K n := by
  let T := ∑' p : Nat.Primes, 1 / (p : ℝ) ^ 2
  let K := max 1 (max (270 * (A : ℝ)) (1800 * A * (8 * Real.log 64)))
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 64)
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (1 / (8 * Real.log 64))) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      |>.atTop_mul_const (by positivity)
  refine ⟨K, hK, ?_⟩
  filter_upwards [scales_eventually r hr, eventually_ge_atTop (15 * A),
    hT.eventually (eventually_ge_atTop (max 1 (T ^ 2 + T)))] with n hs ha ht
  have hn : 0 < n := (by positivity : 0 < 15 * A).trans_le ha
  have hm := ht.trans (stage_band n)
  have hx : 15 * A ≤ overhead n := ha.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) n).trans
    (overhead_sq n))
  refine ⟨hn,hx,hs,(le_max_left _ _).trans hm,?_⟩
  intro X D hd hX
  have hh : (stagePrimes n).card ≤ X := by
    have hsub : (stagePrimes n).image (fun p : Nat.Primes => (p : ℕ)) ⊆ Icc 1 X := by
      intro m h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mem_Icc.mpr ⟨p.property.one_le,(mem_band.mp hp).2.trans ((top_le n).trans hX)⟩
    rw [← card_image_of_injective _ (f := fun p : Nat.Primes => (p : ℕ))
      Nat.Primes.coe_nat_injective]
    exact (card_le_card hsub).trans (by simp)
  have h₁ : 1800 * A * (8 * Real.log 64) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have h₂ : 270 * (A : ℝ) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 0 ≤ stageCost K n := by unfold stageCost; positivity
  refine affordable_of_large_mass (pow_pos hn _) hd ((stage_sq n).trans hX) hh
    (by unfold stageCost; positivity) hA ?_ ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (stage_band n) h₃)
    unfold stageCost
    field_simp
    linarith only [h₁]
  · rw [stageCost, Nat.cast_pow, div_mul_cancel₀ _ (by positivity)]
    exact h₂
  · have ht' : squareMass (stagePrimes n) ≤ T := inverseSquare_primes.sum_le_tsum _
      (fun _ _ => by positivity)
    have ht₀ : 0 ≤ squareMass (stagePrimes n) := sum_nonneg fun _ _ => by positivity
    exact (add_le_add (pow_le_pow_left₀ ht₀ ht' 2) ht').trans ((le_max_right _ _).trans hm)

-- Frequencies left after stage n−1 satisfy a mean-square bound for every
-- cofactor interval long enough to pair with a prime in stage n.
private def Controlled (g : ℕ → ℂ) (A X r n : ℕ) (E : Finset ℤ) : Prop :=
  ∀ Y ∈ Icc (bottom n) (bottom (n + 1)), ∀ M : ℕ, 0 < M → X ≤ 2 * M * Y →
    ∀ T ⊆ Ioc (M / A) M,
      (∑ k ∈ E, ‖dirichletValue T g (k / (A : ℝ))‖ ^ 2) ≤
        Real.exp (growth r n * Real.log Y) * M ^ 2

private def survivors {s : Finset Nat.Primes} {X A W : ℕ} (g : ℕ → ℂ) (R : BoxCover s X A W)
    (r n : ℕ) (P : ℕ → ℕ) (E : Finset ℤ) :=
  E.filter fun k : ℤ => ∃ j ∈ R.blocks,
    (P j : ℝ) ≤ barrier r n (P j) * ‖primeValue g (R.box j) (k / (A : ℝ))‖

private lemma remove_block {n r A X W P : ℕ} {K : ℝ} (hr : 0 < r) (hK : 1 ≤ K)
    (h : RegularStage A r K n) (g : ℕ → ℂ)
    {E : Finset ℤ} (he : Controlled g A X r n E) (F : Finset ℤ) (hf : F ⊆ E)
    (R : BoxCover (stagePrimes n) X A W) (hc : R.blocks.card ≤ overhead n)
    (j : ℕ) (hp : bottom n ≤ P) (hp' : P ≤ topPrime n) (hpx : P ≤ X)
    (ht : R.tail j ⊆ Ioc (X / P / A) (X / P))
    (hu : ∀ k ∈ F, barrier r n P * ‖primeValue g (R.box j) (k / (A : ℝ))‖ ≤ P) :
    (R.blocks.card : ℝ) ^ 2 * ∑ k ∈ F,
      ‖primeValue g (R.box j) (k / (A : ℝ)) * dirichletValue (R.tail j) g (k / (A : ℝ))‖ ^ 2 ≤
        stageCost K n * harmonicMass (stagePrimes n) ^ 2 * X ^ 2 := by
  have hP := (by decide : 0 < 64).trans_le ((bottom_large n).trans hp)
  let M := X / P
  have hM : 0 < M := Nat.div_pos hpx hP
  have hm : X ≤ 2 * M * P := by
    have hm₁ := Nat.mul_le_mul_left P (show M + 1 ≤ 2 * M by omega)
    rw [mul_left_comm P 2] at hm₁
    have hm₂ : X < P * (M + 1) := by
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hP).mp (Nat.lt_succ_self _)
    rw [mul_assoc, mul_comm M]; omega
  let U k := primeValue g (R.box j) ((k : ℤ) / (A : ℝ))
  let V k := dirichletValue (R.tail j) g ((k : ℤ) / (A : ℝ))
  let B := barrier r n P
  have hb : 0 < B := Real.exp_pos _
  have h₁ : (∑ k ∈ F, ‖V k‖ ^ 2) ≤ Real.exp (growth r n * Real.log P) * M ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => sq_nonneg _)).trans
      (he P (mem_Icc.mpr ⟨hp,hp'.trans (top_le n)⟩) M hM hm _ ht)
  have h₂ : B ^ 2 * (∑ k ∈ F, ‖U k * V k‖ ^ 2) ≤ (P : ℝ) ^ 2 * (∑ k ∈ F, ‖V k‖ ^ 2) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [norm_mul, mul_pow, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hu k hk) 2) (sq_nonneg _)
  have h₃ : B ^ 2 * (∑ k ∈ F, ‖U k * V k‖ ^ 2) ≤ Real.exp (growth r n * Real.log P) * X ^ 2 := by
    refine h₂.trans ((mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_)
    rw [mul_left_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.mul_div_le X P : (P : ℝ) * M ≤ X) 2) (Real.exp_pos _).le
  have h₄ : (n : ℝ) ^ 2 * (R.blocks.card : ℝ) ^ 2 * Real.exp (growth r n * Real.log P) ≤ B ^ 2 := by
    refine le_trans ?_ (removal_factor hr h.scale hp hp')
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Nat.cast_nonneg _) (Nat.cast_le.mpr hc) 2) (sq_nonneg _)) (Real.exp_pos _).le
  have hn := h.pos
  have h₅ := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (n := 2) h.mass)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 1 / (n : ℝ) ^ 2 ≤
    stageCost K n * harmonicMass (stagePrimes n) ^ 2 by
      rw [stageCost,div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h₅ (sq_nonneg _))
        (sq_nonneg (X : ℝ)))
  rw [one_div, le_inv_mul_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg (X : ℝ)),
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (n : ℝ) ^ 2 * (R.blocks.card : ℝ) ^ 2)]

private lemma union_mass {J : Finset ℕ} {E : Finset ℤ} (U : ℕ → Finset ℤ) (V : ℤ → ℝ)
    (hv : ∀ k, 0 ≤ V k) (hs : ∀ k ∈ E, ∃ j ∈ J, k ∈ U j) :
    (∑ k ∈ E, V k) ≤ ∑ j ∈ J, ∑ k ∈ U j, V k := by
  refine le_trans ?_ (sum_le_sum (fun j _ => sum_le_sum_of_subset_of_nonneg
    (inter_subset_right (s₁ := E) (s₂ := U j)) (fun _ _ _ => hv _)))
  simp only [← filter_mem_eq_inter, sum_filter]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro k hk
  obtain ⟨j,hj,hu⟩ := hs k hk
  have h := single_le_sum (f := fun i => if k ∈ U i then V k else 0)
    (fun _ _ => by
      split
      · exact hv _
      · exact le_rfl) hj
  rwa [ite_eq_left hu] at h

private lemma propagate_control {n r A X D W : ℕ} {K : ℝ} (hr : 0 < r) (ha : 1 < A)
    (h : RegularStage A r K n) {g : ℕ → ℂ} (hg : ∀ m, ‖g m‖ ≤ 1)
    {E : Finset ℤ} (he : E ⊆ frequencies D) (R : BoxCover (stagePrimes n) X A W)
    (hdx : 2 * D ≤ X) (hc : R.blocks.card ≤ overhead n) (P : ℕ → ℕ)
    (hp : ∀ j ∈ R.blocks, bottom n ≤ P j ∧ P j ≤ topPrime n)
    (hp' : ∀ j ∈ R.blocks, ∀ p ∈ R.box j, P j ≤ 2 * (p : ℕ) ∧ (p : ℕ) ≤ 2 * P j) :
    Controlled g A X r (n + 1) (survivors g R r n P E) := by
  intro Y hy M hM hm T ht
  have hd : D ≤ Y * M := by rw [mul_assoc, mul_comm M] at hm; omega
  obtain ⟨hy₁,hy₂⟩ := mem_Icc.mp hy
  have hy₀ := (by decide : 0 < 64).trans_le ((bottom_large _).trans hy₁)
  let U (j : ℕ) := E.filter fun k : ℤ => (P j : ℝ) ≤
    barrier r n (P j) * ‖primeValue g (R.box j) (k / (A : ℝ))‖
  let V (k : ℤ) := ‖dirichletValue T g (k / (A : ℝ))‖ ^ 2
  have hs (k : ℤ) (hk : k ∈ survivors g R r n P E) : ∃ j ∈ R.blocks, k ∈ U j := by
    obtain ⟨h₁,j,hj,h₃⟩ := mem_filter.mp hk
    exact ⟨j,hj,mem_filter.mpr ⟨h₁,h₃⟩⟩
  have hz : 0 < (overhead n : ℝ) := by
    exact_mod_cast (by decide : 0 < 64).trans_le (overhead_large n)
  let C := Real.exp (growth r (n + 1) * Real.log Y) * M ^ 2
  have hper (j : ℕ) (hj : j ∈ R.blocks) : (∑ k ∈ U j, V k) ≤ C / overhead n := by
    obtain ⟨hp₁,hp₂⟩ := hp j hj
    have hp₀ := (by decide : 0 < 64).trans_le ((bottom_large _).trans hp₁)
    obtain ⟨b,hb,hb',hyb,hpb⟩ := moment_order hp₁ hy₂ hy₀
    have he' : U j ⊆ frequencies D := (filter_subset _ _).trans he
    refine (restricted_moment hg ha hp₀ hM (hp' j hj) ht
      (hd.trans (Nat.mul_le_mul_right M hyb)) he' (R := barrier r n (P j))
      (fun _ hk => (mem_filter.mp hk).2)).trans ?_
    rw [le_div_iff₀ hz, mul_comm _ (overhead n : ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (propagation_factor hr (by omega : 0 < A)
      h.scale hp₁ hp₂ hy₁ hb hb' hpb h.large) (sq_nonneg _)
  refine (union_mass U V (fun _ => sq_nonneg _) hs).trans ((sum_le_sum hper).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  change _ ≤ C
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by unfold C; positivity)).trans ?_
  rw [mul_div_cancel₀ _ hz.ne']

private lemma advance_stage {n r A X D : ℕ} {K : ℝ} (hr : 0 < r) (ha : 1 < A) (hK : 1 ≤ K)
    (h : RegularStage A r K n) {g : ℕ → ℂ} (hg : ∀ m, ‖g m‖ ≤ 1)
    {E : Finset ℤ} (he : E ⊆ frequencies D) (hc : Controlled g A X r n E)
    (hd : 2 * D ≤ X) (hx : bottom (n + 1) ≤ X) :
    ∃ F : Finset ℤ, permitsStep g X A D E F (stageCost K n) ∧ Controlled g A X r (n + 1) F := by
  have hn := h.pos
  let R := geometricCover (stagePrimes n) X A (n ^ 2) (pow_pos hn _)
  have hcard : R.blocks.card ≤ overhead n := stage_bucket_count _ _ _ hn
  have hex (j : ℕ) (hj : j ∈ R.blocks) : ∃ p : Nat.Primes, p ∈ R.box j := by
    obtain ⟨p,hp,he⟩ := mem_image.mp hj
    exact ⟨p, mem_filter.mpr ⟨hp, he⟩⟩
  choose! p hp using hex
  let P (j : ℕ) := ((p j : Nat.Primes) : ℕ)
  have hP (j : ℕ) (hj : j ∈ R.blocks) : bottom n ≤ P j ∧ P j ≤ topPrime n := by
    obtain ⟨hl,hu⟩ := mem_band.mp (mem_filter.mp (hp j hj)).1
    exact ⟨hl.le,hu⟩
  have hP' (j : ℕ) (hj : j ∈ R.blocks) (q : Nat.Primes) (hq : q ∈ R.box j) :
      P j ≤ 2 * (q : ℕ) ∧ (q : ℕ) ≤ 2 * P j := by
    have he := (mem_filter.mp (hp j hj)).2.trans (mem_filter.mp hq).2.symm
    exact ⟨bucket_twice (pow_pos hn _) he, bucket_twice (pow_pos hn _) he.symm⟩
  refine ⟨survivors g R r n P E, ⟨filter_subset _ _, _, _, R, h.covers X D (by omega) hx, ?_⟩,
    propagate_control hr ha h hg he R hd hcard P hP hP'⟩
  intro j hj
  obtain ⟨hl,hu⟩ := hP j hj
  refine remove_block hr hK h g hc _ sdiff_subset R hcard j hl hu
    (hu.trans ((top_le n).trans hx)) (tail_range _ _ _ _ _ (hp j hj)) ?_
  intro k hk
  obtain ⟨hk, hn⟩ := Finset.mem_sdiff.mp hk
  exact le_of_not_ge fun hv => hn (mem_filter.mpr ⟨hk,j,hj,hv⟩)

private lemma initial_control {r n A D : ℕ} (hr : 0 < r) (ha : 1 < A) (hn : 0 < n)
    (hsize : (15 * A) ^ (2 * r) ≤ bottom n) {g : ℕ → ℂ} (hg : ∀ m, ‖g m‖ ≤ 1)
    {X : ℕ} (hd : 2 * D * bottom (n + 1) ≤ X) :
    ∀ Y ∈ Icc (bottom n) (bottom (n + 1)), ∀ M : ℕ, 0 < M → X ≤ 2 * M * Y →
    ∀ T ⊆ Ioc (M / A) M,
      (∑ k ∈ frequencies D, ‖dirichletValue T g (k / (A : ℝ))‖ ^ 2) ≤
        Real.exp (growth r n * Real.log Y) * M ^ 2 := by
  intro Y hy M hm hx T ht
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hy
  have hy₀ : 0 < Y := (by decide : 0 < 64).trans_le ((bottom_large n).trans hlo)
  have hD : D ≤ M := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right
    (((Nat.mul_le_mul_left _ hhi).trans hd).trans hx) hy₀) (by decide : 0 < 2)
  have h₁ : 15 * (A : ℝ) ≤ Real.exp (growth r n * Real.log Y) := by
    have h' := Real.log_le_log (by positivity : 0 < (15 * (A : ℝ)) ^ (2 * r))
      (show (15 * (A : ℝ)) ^ (2 * r) ≤ Y by exact_mod_cast hsize.trans hlo)
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h'
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp, growth,
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h₂ : 1 / (n + (1 : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
      (by linarith [show 1 ≤ (n : ℝ) by exact_mod_cast hn])
    linarith only [h',mul_le_mul_of_nonneg_right h₂ (Real.log_natCast_nonneg Y)]
  let c m := if m ∈ T then g m else 0
  have he (t : ℝ) : dirichletValue T g t = dirichletValue (Ioc (M / A) M) c t := by
    simp only [dirichletValue, c, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr ht]
  have h₂ : (∑ m ∈ Ioc (M / A) M, ‖c m‖ ^ 2) ≤ M := by
    have h (m : ℕ) : ‖c m‖ ^ 2 ≤ 1 := by
      unfold c; split
      · exact pow_le_one₀ (norm_nonneg _) (hg _)
      · simp
    refine (sum_le_sum fun m _ => h m).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  have h₃ : 2 * D + 1 + 12 * (A : ℝ) * M ≤ 15 * (A : ℝ) * M := by
    have h₄ : (M : ℝ) ≤ A * (M : ℝ) := le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast ha.le)
    linarith only [h₄, show 1 ≤ (M : ℝ) by exact_mod_cast hm,
      show (D : ℝ) ≤ M by exact_mod_cast hD]
  simp only [he]
  refine (band_sieve ha hm D c).trans ((mul_le_mul h₃ h₂ (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans ?_)
  rw [mul_assoc, ← sq (M : ℝ)]
  exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)

private lemma total_cost {K : ℝ} (hk : 0 ≤ K) {N : ℕ} (hN : 0 < N) (J : ℕ) :
    (∑ i ∈ range J, stageCost K (N + i)) ≤ 2 * K / N := by
  let f (i : ℕ) := 2 * K / ↑(N + i : ℕ)
  have h (i : ℕ) : stageCost K (N + i) ≤ f i - f (i + 1) := by
    have hm : (1 : ℝ) ≤ ↑(N + i : ℕ) := by exact_mod_cast (by omega : 1 ≤ N + i)
    unfold stageCost f
    rw [← add_assoc, Nat.cast_add (N + i) 1, Nat.cast_one]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hm hk]
  refine (sum_le_sum (s := range J) fun i _ => h i).trans ?_
  have hsum := sum_range_sub (fun i => -f i) J
  simp only [neg_sub_neg] at hsum
  rw [hsum]
  exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])

private lemma finish_control {g : ℕ → ℂ} {A X r n : ℕ} {E : Finset ℤ} (ha : 1 < A)
    (hr : 0 < r) (hg : g 1 = 1) (h : Controlled g A X r n E)
    (hx : X ∈ Icc (bottom n) (bottom (n + 1))) : E.card ^ r ≤ X := by
  have hx₀ := (by decide : 0 < 64).trans_le ((bottom_large n).trans (mem_Icc.mp hx).1)
  have ht : ({1} : Finset ℕ) ⊆ Ioc (1 / A) 1 := by simp [Nat.div_eq_of_lt ha]
  have h₁ := h X hx 1 (by decide) (by omega) _ ht
  simp only [dirichletValue, sum_singleton, hg, one_mul, phase_unit, one_pow, sum_const,
    nsmul_eq_mul, mul_one, Nat.cast_one] at h₁
  have h₂ : (E.card : ℝ) ^ r ≤ X := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ r).trans ?_
    rw [← Real.exp_nat_mul, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp,
      ← mul_assoc]
    refine mul_le_of_le_one_left (Real.log_natCast_nonneg _) ?_
    refine (mul_le_mul_of_nonneg_left (growth_range hr n).2.1 (Nat.cast_nonneg r)).trans ?_
    rw [one_div, mul_inv_cancel₀ (by positivity)]
  exact_mod_cast h₂

private lemma iterate_stages {g : ℕ → ℂ} {A X D r N : ℕ} {K : ℝ}
    (ha : 1 < A) (hr : 0 < r) (hg : ∀ m, ‖g m‖ ≤ 1) (hk : 1 ≤ K)
    (hs : ∀ n ≥ N, RegularStage A r K n) (hd : 2 * D ≤ X)
    (hi : Controlled g A X r N (frequencies D)) (J : ℕ) (hx : bottom (N + J) ≤ X) :
    ∃ E : ℕ → Finset ℤ, E 0 = frequencies D ∧ E J ⊆ frequencies D ∧
      Controlled g A X r (N + J) (E J) ∧
        ∀ i < J, permitsStep g X A D (E i) (E (i + 1)) (stageCost K (N + i)) := by
  induction J with
  | zero => exact ⟨fun _ => frequencies D, rfl, Subset.rfl, hi, fun i h => by omega⟩
  | succ j ih =>
    obtain ⟨E,hE,he,hc,hp⟩ := ih ((bottom_strict.monotone (by omega)).trans hx)
    obtain ⟨F,hf,hc'⟩ := advance_stage hr ha hk (hs (N + j) (by omega)) hg he hc hd hx
    let E' (i : ℕ) := if i = j + 1 then F else E i
    have h₀ : E' 0 = frequencies D := by simp [E',hE]
    have h₁ : E' (j + 1) = F := ite_eq_left rfl
    refine ⟨E',h₀,by rw [h₁]; exact hf.1.trans he, by rw [h₁]; exact hc',?_⟩
    intro i hi
    by_cases h : i = j
    · subst i
      rwa [h₁, show E' j = E j from ite_eq_right (by omega)]
    · rw [show E' i = E i from ite_eq_right (by omega),
        show E' (i + 1) = E (i + 1) from ite_eq_right (by omega)]
      exact hp i (by omega)

-- Reach a sparse frequency set by successive prime factorisations.
private lemma sparse_chain (A r : ℕ) (hA : 1 < A) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ, 16 ≤ P ∧ ∀ᶠ X : ℕ in atTop,
      ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → g 1 = 1 →
      ∃ (J : ℕ) (E : ℕ → Finset ℤ) (c : ℕ → ℝ), E 0 = frequencies (4 * (X / P)) ∧
        (E J).card ^ r ≤ X ∧ (∑ i ∈ range J, c i) ≤ ε ∧
        ∀ i < J, permitsStep g X A (4 * (X / P)) (E i) (E (i + 1)) (c i) := by
  obtain ⟨K,hk,hs⟩ := regular_stages A r hA hr
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 hs
  obtain ⟨N,hn,hn₀,hn₁,hn₂⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((eventually_ge_atTop N₀).and ((eventually_ge_atTop ((15 * A) ^ (2 * r))).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (2 * K / ε)))))).exists
  have hreg (n : ℕ) (h : N ≤ n) := h₀ n (hn₀.trans h)
  have hv : 2 * K / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity), mul_comm ε]; exact (div_le_iff₀ hε).mp hn₂
  let P := 8 * bottom (N + 1)
  have hp : 16 ≤ P := by unfold P; have := bottom_large (N + 1); omega
  refine ⟨P,hp,?_⟩
  filter_upwards [eventually_ge_atTop (bottom N)] with X hx g hg hg₁
  let D := 4 * (X / P)
  have hd : 2 * D * bottom (N + 1) ≤ X := by
    rw [show 2 * D * bottom (N + 1) = X / P * P by unfold D P; ring]
    exact Nat.div_mul_le_self _ _
  have hd' : 2 * D ≤ X := (Nat.le_mul_of_pos_right _
    ((by decide : 0 < 64).trans_le (bottom_large _))).trans hd
  have hi : Controlled g A X r N (frequencies D) :=
    initial_control hr hA hn (hn₁.trans (bottom_strict.id_le N)) hg hd
  have hu : ∃ j : ℕ, X < bottom (N + j + 1) :=
    ⟨X, lt_of_lt_of_le (show X < N + X + 1 by omega) (bottom_strict.id_le _)⟩
  let J := Nat.find hu
  have hl : bottom (N + J) ≤ X := by
    cases hJ : J with
    | zero => exact hx
    | succ j => exact not_lt.mp (Nat.find_min hu (show j < J by omega))
  obtain ⟨E,hE,-,hc,he⟩ := iterate_stages hA hr hg hk hreg hd' hi J hl
  have hh : X < bottom (N + J + 1) := Nat.find_spec hu
  exact ⟨J,E,fun i => stageCost K (N + i),hE,
    finish_control hA hr hg₁ hc (mem_Icc.mpr ⟨hl,hh.le⟩),
    (total_cost (zero_le_one.trans hk) hn J).trans hv,he⟩

end Iteration

private lemma spectral_concentration (g : ArithmeticFunction ℂ) (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) (A : ℕ) (hA : 1 < A) {η : ℝ} (hη : 0 < η) :
    ∃ (P : ℕ) (δ : ℝ), 0 < P ∧ 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
      (η * X) ^ 2 < bandMass g X A (4 * (X / P)) →
      ∃ t : ℝ, |t| ≤ X / 2 ∧ δ * X ≤ ‖dirichletValue (Ioc (X / A) X) g t‖ := by
  let ε := η ^ 2 / 8
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨r,C,hr,hC,hrb⟩ := sparse_boxes A hA hε
  obtain ⟨P,hP,hp⟩ := sparse_chain A r hA hr hε
  let δ := ε / C
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨P, δ, by omega, hδ, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hrb, hp] with X hX hR hchain hlarge
  let D := 4 * (X / P)
  have hD : 2 * D ≤ X := by
    have he := (Nat.mul_le_mul_left (X / P) hP).trans (Nat.div_mul_le_self X P)
    unfold D
    omega
  obtain ⟨J,E,c,h₀,hcard,hsum,hstep⟩ := hchain g hb hm.map_one
  obtain ⟨hsub,hbound⟩ := chain_bound hm hb hA hX h₀ hstep
  obtain ⟨s,W,R,hs,hu⟩ := hR D (by omega) (E J) hsub hcard
  by_contra! hn
  have hsmall (k : ℤ) (hk : k ∈ E J) : ‖sampled g X A k‖ ≤ δ * X := by
    refine (hn (k / (A : ℝ)) ?_).le
    have hk' : |k| ≤ (D : ℤ) := abs_le.mpr (mem_Icc.mp (hsub hk))
    rw [abs_div, Nat.abs_cast]
    refine (div_le_self (abs_nonneg _) (by exact_mod_cast hA.le : (1 : ℝ) ≤ A)).trans ?_
    have h : |(k : ℝ)| ≤ D := by exact_mod_cast hk'
    exact h.trans (by rw [le_div_iff₀ (by norm_num), mul_comm]; exact_mod_cast hD)
  have ht := terminal_bound hm hb hA hX R hδ hs (E J) hsub (hu g hb) hsmall
  have heq : δ * C = ε := div_mul_cancel₀ _ hC.ne'
  rw [mul_assoc 2 δ C, heq] at ht
  unfold ε at ht hsum
  linarith only [ht, hbound, hlarge, mul_le_mul_of_nonneg_right hsum (sq_nonneg (X : ℝ)),
    sq_nonneg (η * X)]

end Concentration

private def archTwist (g : ArithmeticFunction ℂ) (t : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => g n * powerPhase t n, by simp⟩

private lemma archTwist_apply (g : ArithmeticFunction ℂ) (t : ℝ) (n : ℕ) :
    archTwist g t n = g n * powerPhase t n := rfl

private lemma archTwist_bound (g : ArithmeticFunction ℂ) (hb : ∀ n, ‖g n‖ ≤ 1) (t : ℝ) (n : ℕ) :
    ‖archTwist g t n‖ ≤ 1 := by
  rw [archTwist_apply, norm_mul, phase_unit, mul_one]
  exact hb _

private lemma archTwist_mult (g : ArithmeticFunction ℂ) (hm : g.IsMultiplicative) (t : ℝ) :
    (archTwist g t).IsMultiplicative := by
  refine ⟨by simp [archTwist_apply, powerPhase, hm.map_one], fun {m n} h => ?_⟩
  by_cases hm₀ : m = 0
  · simp [hm₀]
  by_cases hn₀ : n = 0
  · simp [hn₀]
  rw [archTwist_apply, archTwist_apply, archTwist_apply, hm.map_mul_of_coprime h,
    mul_mul_mul_comm (g m) (powerPhase t m)]
  simp only [powerPhase, Nat.cast_mul, Real.log_mul (by exact_mod_cast hm₀ : (m : ℝ) ≠ 0)
    (by exact_mod_cast hn₀ : (n : ℝ) ≠ 0), Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma cost_twist_shift (g : ArithmeticFunction ℂ) (t u : ℝ) (p : Nat.Primes) :
    phaseCost (archTwist g t) u p = phaseCost g (t + u) p := by
  have he (s : ℝ) : ((p : ℕ) : ℂ) ^ ((s : ℂ) * Complex.I) = powerPhase s p := by
    rw [powerPhase, Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast p.property.ne_zero)]
  rw [phaseCost, phaseCost, archTwist_apply, he, he, mul_assoc]
  simp only [powerPhase, Complex.ofReal_add, add_mul, mul_add, Complex.exp_add]

section Inverse

private def weightedDirichlet (g : ArithmeticFunction ℂ) (σ : ℝ) :=
  ∑' n : ℕ, g n * (zWeight σ n : ℂ)

private lemma zWeight_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ zWeight σ n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

private lemma zWeight_mul (σ : ℝ) (m n : ℕ) :
    zWeight σ (m * n) = zWeight σ m * zWeight σ n := by
  unfold zWeight
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private lemma zWeight_summable {σ : ℝ} (hσ : 1 < σ) : Summable (zWeight σ) :=
  Real.summable_nat_rpow.mpr (by linarith : -σ < -1)

private lemma weight_local {σ : ℝ} (hσ : 1 < σ) (p : Nat.Primes) :
    Summable (fun k : ℕ => zWeight σ (p ^ k)) ∧ (∑' k : ℕ, zWeight σ (p ^ k)) ≤ 2 := by
  have hw : zWeight σ p ≤ 1 / 2 := (rpow_prime_le hσ p).trans
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast p.property.two_le))
  have h (k : ℕ) : zWeight σ (p ^ k) = zWeight σ p ^ k := by
    induction k with
    | zero => simp [zWeight]
    | succ k ih => rw [pow_succ, zWeight_mul, ih, pow_succ]
  have h₀ := zWeight_nonneg σ p
  have h₁ : zWeight σ p < 1 := by linarith
  have hg := hasSum_geometric_of_lt_one h₀ h₁
  simp only [h, hg.tsum_eq]
  exact ⟨hg.summable, by rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - zWeight σ p)]; linarith⟩

private lemma first_order_loss (u : ℂ) (hu : ‖u‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ‖1 + u * (r : ℂ)‖ + r * (1 - u.re) / 2 ≤ 1 + r := by
  let v := 1 + u * (r : ℂ)
  have he : ‖v‖ ^ 2 = 1 + 2 * r * u.re + r ^ 2 * ‖u‖ ^ 2 := by
    simp only [v, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hv : ‖v‖ ≤ 1 + r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    exact add_le_add_right (mul_le_of_le_one_left hr hu) _
  change ‖v‖ + r * (1 - u.re) / 2 ≤ 1 + r
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hu (n := 2)) (sq_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_left (show 1 + r + ‖v‖ ≤ 4 by linarith)
    (sub_nonneg.mpr hv)
  linarith only [he, h₁, h₂]

private lemma weight_series_norm {g : ArithmeticFunction ℂ} (hb : ∀ n, ‖g n‖ ≤ 1)
    {σ : ℝ} {v : ℕ → ℕ} (hs : Summable fun k => zWeight σ (v k)) :
    Summable (fun k => ‖g (v k) * (zWeight σ (v k) : ℂ)‖) ∧
      ‖∑' k, g (v k) * (zWeight σ (v k) : ℂ)‖ ≤ ∑' k, zWeight σ (v k) := by
  have h (k : ℕ) : ‖g (v k) * (zWeight σ (v k) : ℂ)‖ ≤ zWeight σ (v k) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zWeight_nonneg _ _)]
    exact mul_le_of_le_one_left (zWeight_nonneg _ _) (hb _)
  have h₁ := hs.of_nonneg_of_le (fun k => norm_nonneg _) h
  exact ⟨h₁, (norm_tsum_le_tsum_norm h₁).trans (h₁.tsum_le_tsum h hs)⟩

private def primeLoss (g : ArithmeticFunction ℂ) (σ : ℝ) (p : Nat.Primes) :=
  zWeight σ p * (1 - (g p).re) / 4

private lemma local_loss {g : ArithmeticFunction ℂ} (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) (p : Nat.Primes) :
    ‖∑' k : ℕ, g (p ^ k) * (zWeight σ (p ^ k) : ℂ)‖ ≤
      Real.exp (-primeLoss g σ p) * ∑' k : ℕ, zWeight σ (p ^ k) := by
  obtain ⟨hs, htwo⟩ := weight_local hσ p
  have h := weight_series_norm (v := fun k => p ^ k) hb hs
  have hr := zWeight_nonneg σ p
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast p.property.one_le
  have hl := first_order_loss (g p) (hb _) hr
    ((rpow_prime_le hσ p).trans (one_div_le_self_one hp₁))
  have hcost : 0 ≤ primeLoss g σ p := div_nonneg
    (mul_nonneg hr (sub_nonneg.mpr ((Complex.re_le_norm _).trans (hb _)))) (by norm_num)
  let W := ∑' k : ℕ, zWeight σ (p ^ k)
  have hW : 0 ≤ W := tsum_nonneg fun _ => zWeight_nonneg _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hW)
  have hm' : ‖∑' k : ℕ, g (p ^ k) * (zWeight σ (p ^ k) : ℂ)‖ ≤
      W - zWeight σ p * (1 - (g p).re) / 2 := by
    have htail := weight_series_norm (g := g) (σ := σ) (v := fun k => p ^ (k + 2)) hb
      ((summable_nat_add_iff 2).mpr hs)
    unfold W
    rw [← h.1.of_norm.sum_add_tsum_nat_add 2, ← hs.sum_add_tsum_nat_add 2]
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, hm.map_one,
      show zWeight σ 1 = 1 by simp [zWeight], Complex.ofReal_one, one_mul]
    refine (norm_add_le _ _).trans ?_
    linarith only [hl, htail.2]
  refine hm'.trans ?_
  change W - _ ≤ (-primeLoss g σ p + 1) * W
  have hx := mul_le_mul_of_nonneg_left (show W ≤ 2 from htwo) hcost
  unfold primeLoss at hx ⊢
  linarith only [hx]

private lemma weightedDirichlet_bound {g : ArithmeticFunction ℂ} (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) (s : Finset Nat.Primes) :
    ‖weightedDirichlet g σ‖ ≤ Real.exp (-(∑ p ∈ s, primeLoss g σ p)) * ∑' n, zWeight σ n := by
  have hw := zWeight_summable hσ
  have h₀ : zWeight σ 0 = 0 := by simp [zWeight, Real.zero_rpow (by linarith : -σ ≠ 0)]
  have h₁ : zWeight σ 1 = 1 := by simp [zWeight]
  have he := EulerProduct.eulerProduct_hasProd (f := zWeight σ) h₁
    (fun {m n} _ => zWeight_mul σ m n) hw.norm h₀
  let F (n : ℕ) := g n * (zWeight σ n : ℂ)
  have hF : Summable (fun n => ‖F n‖) := (weight_series_norm (v := id) hb hw).1
  have hf := EulerProduct.eulerProduct_hasProd (f := F) (by simp [F, hm.map_one, h₁])
    (fun {m n} h => by
      simp only [F, hm.map_mul_of_coprime h, zWeight_mul, Complex.ofReal_mul]; ring)
    hF (by simp [F])
  unfold HasProd at hf he
  refine le_of_tendsto_of_tendsto hf.norm (he.const_mul _) ?_
  filter_upwards [eventually_ge_atTop s] with u hu
  simp only [norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => local_loss hm hb hσ p)).trans ?_
  rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
    (sum_le_sum_of_subset_of_nonneg hu ?_)))
    (prod_nonneg fun _ _ => tsum_nonneg fun _ => zWeight_nonneg σ _)
  exact fun p _ _ => div_nonneg (mul_nonneg (zWeight_nonneg _ _)
    (sub_nonneg.mpr ((Complex.re_le_norm _).trans (hb _)))) (by norm_num)

private def abscissa (X : ℕ) := 1 + 1 / Real.log X

private lemma abscissa_gt {X : ℕ} (hX : 1 < X) : 1 < abscissa X :=
  lt_add_of_pos_right _ (one_div_pos.mpr (Real.log_pos (by exact_mod_cast hX)))

private lemma prime_discount {X : ℕ} (hX : 1 < X) {p : Nat.Primes} (hp : (p : ℕ) ≤ X) :
    Real.exp (-1) / (p : ℝ) ≤ zWeight (abscissa X) p := by
  have h₀ : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
  have hx : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hl := Real.log_le_log h₀ (Nat.cast_le.mpr hp)
  rw [zWeight, abscissa, neg_add, Real.rpow_add h₀, Real.rpow_neg_one,
    Real.rpow_def_of_pos h₀, mul_comm, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [mul_neg, neg_le_neg_iff, ← mul_div_assoc, mul_one, div_le_one hx]
  exact hl

private lemma loss_bounds_cost {g : ArithmeticFunction ℂ} (hb : ∀ n, ‖g n‖ ≤ 1)
    {X : ℕ} (hX : 1 < X) {p : Nat.Primes} (hp : (p : ℕ) ≤ X) (t : ℝ) :
    Real.exp (-1) / 4 * phaseCost g t p ≤ primeLoss (archTwist g t) (abscissa X) p := by
  have he : ((p : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) = powerPhase t p := by
    rw [powerPhase, Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast p.property.ne_zero)]
  have ht := (Complex.re_le_norm _).trans (archTwist_bound g hb t p)
  rw [primeLoss, phaseCost, he, ← archTwist_apply]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (prime_discount hX hp) (sub_nonneg.mpr ht))
    (by norm_num : (0 : ℝ) ≤ 4))
  ring

private lemma cost_of_large_dirichlet {g : ArithmeticFunction ℂ} (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) {X : ℕ} (hX : 1 < X) {η : ℝ} (hη : 0 < η) (t : ℝ)
    (hlarge : η * (∑' n, zWeight (abscissa X) n) ≤
      ‖weightedDirichlet (archTwist g t) (abscissa X)‖)
    (s : Finset Nat.Primes) (hs : ∀ p ∈ s, (p : ℕ) ≤ X) :
    (∑ p ∈ s, phaseCost g t p) ≤ -Real.log η / (Real.exp (-1) / 4) := by
  have hσ := abscissa_gt hX
  have hz : 0 < ∑' n, zWeight (abscissa X) n :=
    (zWeight_summable hσ).tsum_pos (zWeight_nonneg _) 1 (by simp [zWeight])
  have hu := hlarge.trans (weightedDirichlet_bound (archTwist_mult g hm t)
    (archTwist_bound g hb t) hσ s)
  have hl := (Real.log_le_iff_le_exp hη).mpr (le_of_mul_le_mul_right hu hz)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.exp (-1) / 4), mul_comm, mul_sum]
  exact (sum_le_sum (fun p hp => loss_bounds_cost hb hX (hs p hp) t)).trans
    (by linarith only [hl])

private def initial (g : ℕ → ℂ) (Y : ℕ) := ∑ n ∈ Icc 1 Y, g n

private def primeLift (s : Finset Nat.Primes) (g : ℕ → ℂ) (Y : ℕ) :=
  ∑ p ∈ s, g p * initial g (Y / p)

private def doubleLift (s : Finset Nat.Primes) (g : ℕ → ℂ) (Y : ℕ) :=
  ∑ p ∈ s, g p * primeLift s g (Y / p)

private lemma coprime_error {g : ArithmeticFunction ℂ} (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) (Y : ℕ) (p : Nat.Primes) :
    ‖(∑ n ∈ Icc 1 (Y / p), g (p * n)) - g p * initial g (Y / p)‖ ≤
      2 * (1 / (p : ℝ) ^ 2) * Y := by
  let a : ℕ → ℂ := fun _ => 1
  have ha : SmoothWindow 1 a := ⟨fun _ => by simp [a], fun _ => by simp [a]⟩
  have h := dilate_exception hm hb ha (norm_one (α := ℂ)) Y p
  rw [initial, mul_sum]
  simpa only [one_pow, mul_one, amplitude, a, Nat.cast_one, mul_comm _ (g p)] using h

private lemma weight_one_prime {g : ArithmeticFunction ℂ} (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) (s : Finset Nat.Primes) {Y : ℕ} (hY : s.card ≤ Y)
    {D : ℝ} (hD : 0 ≤ D) (hs : 3 * harmonicMass s ≤ D ^ 2)
    (hs' : 2 * (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤ D) :
    ‖(harmonicMass s : ℂ) * initial g Y - primeLift s g Y‖ ≤ 2 * D * Y := by
  have he := weighted_omega_error (L := 1) s hY hD hs g (by simpa using hb)
  rw [Nat.cast_one, mul_one] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ p ∈ s, ∑ n ∈ Icc 1 (Y / p), g (p * n)) _).trans ?_
  rw [two_mul, add_mul]
  refine add_le_add he ?_
  rw [primeLift, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun p _ => coprime_error hm hb Y p).trans ?_
  rw [← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _)

private lemma weight_two_primes {g : ArithmeticFunction ℂ} (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) (s : Finset Nat.Primes) {Y : ℕ} (hY : s.card ≤ Y)
    (hp : ∀ p ∈ s, s.card ≤ Y / (p : ℕ)) {D : ℝ} (hD : 0 ≤ D)
    (hs : 3 * harmonicMass s ≤ D ^ 2) (hs' : 2 * (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤ D) :
    ‖(harmonicMass s : ℂ) ^ 2 * initial g Y - doubleLift s g Y‖ ≤
      4 * D * harmonicMass s * Y := by
  have h₀ : 0 ≤ harmonicMass s := sum_nonneg fun _ _ => by positivity
  have h₁ : ‖(harmonicMass s : ℂ) ^ 2 * initial g Y - harmonicMass s * primeLift s g Y‖ ≤
      harmonicMass s * (2 * D * Y) := by
    rw [sq, mul_assoc, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left (weight_one_prime hm hb s hY hD hs hs') h₀
  have h₂ : ‖(harmonicMass s : ℂ) * primeLift s g Y - doubleLift s g Y‖ ≤
      harmonicMass s * (2 * D * Y) := by
    rw [primeLift, doubleLift, mul_sum, ← sum_sub_distrib, harmonicMass, sum_mul]
    refine norm_sum_le_of_le _ fun p h => ?_
    rw [mul_left_comm, ← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans
      ((weight_one_prime hm hb s (hp p h) hD hs hs').trans ?_)
    rw [mul_left_comm (1 / (p : ℝ)), one_div_mul_eq_div]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by exact_mod_cast p.property.pos :
      (0 : ℝ) < p)).mpr (by exact_mod_cast Nat.div_mul_le_self Y (p : ℕ))) (by positivity)
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((harmonicMass s : ℂ) * primeLift s g Y) _).trans
    ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

private lemma doubleLift_large {g : ArithmeticFunction ℂ} (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {X Y : ℕ} (hY : Y ≤ X)
    (h : δ * X ≤ ‖initial g Y‖) (s : Finset Nat.Primes) (hs : s.card ≤ Y)
    (hp : ∀ p ∈ s, s.card ≤ Y / (p : ℕ))
    (h₁ : 192 / δ ^ 2 ≤ harmonicMass s)
    (h₂ : 16 * (∑' p : Nat.Primes, 1 / (p : ℝ) ^ 2) / δ ≤ harmonicMass s) :
    δ / 2 * harmonicMass s ^ 2 * X ≤ ‖doubleLift s g Y‖ := by
  have h₀ : 0 ≤ harmonicMass s := sum_nonneg fun _ _ => by positivity
  have hd := (div_le_iff₀ (by positivity : 0 < δ ^ 2)).mp h₁
  have he := (div_le_iff₀ hδ).mp h₂
  let D := δ * harmonicMass s / 8
  have hD : 0 ≤ D := by unfold D; positivity
  have hD₁ : 3 * harmonicMass s ≤ D ^ 2 := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_right hd h₀]
  have hD₂ : 2 * (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤ D := by
    unfold D
    linarith only [he, inverseSquare_primes.sum_le_tsum s (fun _ _ => by positivity)]
  have hu := (norm_le_norm_sub_add _ _).trans (add_le_add_left
    (weight_two_primes hm hb s hs hp hD hD₁ hD₂) ‖doubleLift s g Y‖)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h₀] at hu
  have hl := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hY : (Y : ℝ) ≤ X)
    (show 0 ≤ 4 * D * harmonicMass s by positivity)
  unfold D at hu hl
  linarith only [hu, hl, mul_le_mul_of_nonneg_left h (sq_nonneg (harmonicMass s))]

private lemma product_control {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ X : ℕ in atTop,
    ∀ Y : ℕ, δ * X ≤ Y → ∀ m n : ℕ, m ^ 4 ≤ X → n ^ 4 ≤ X → m * n ≤ Y := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1 / δ ^ 2))] with X hX Y hY m n hm hn
  have he : 1 ≤ (X : ℝ) * δ ^ 2 := (div_le_iff₀ (by positivity : 0 < δ ^ 2)).mp hX
  have ht : m ^ 2 * n ^ 2 ≤ X := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, ← pow_mul, ← pow_mul, sq X]
    exact Nat.mul_le_mul hm hn
  have hmn : ((m : ℝ) * n) ^ 2 ≤ X := by rw [mul_pow]; exact_mod_cast ht
  have hle : (m : ℝ) * n ≤ δ * X := by
    refine le_of_sq_le_sq (hmn.trans ?_) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg X)]
  exact_mod_cast hle.trans hY

private lemma lift_of_sum {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ X : ℕ in atTop, ∀ g : ArithmeticFunction ℂ, g.IsMultiplicative →
      (∀ n, ‖g n‖ ≤ 1) → ∀ Y ≤ X, δ * X ≤ ‖∑ n ∈ Icc 1 Y, g n‖ →
      ∃ s : Finset Nat.Primes, 1 ≤ harmonicMass s ∧
        (∀ p ∈ s, (p : ℕ) ^ 4 ≤ X ∧ X ≤ (p : ℕ) ^ k) ∧
        δ / 2 * harmonicMass s ^ 2 * X ≤ ‖doubleLift s g Y‖ := by
  let T := ∑' p : Nat.Primes, 1 / (p : ℝ) ^ 2
  obtain ⟨k, hk, hs⟩ := power_band (max 1 (max (192 / δ ^ 2) (16 * T / δ)))
  refine ⟨k, hk, ?_⟩
  filter_upwards [product_control hδ, hs, eventually_ge_atTop 1] with X hx hX hX₁ g hm hb Y hY h
  obtain ⟨s, hmass, hcard, hp⟩ := hX
  obtain ⟨h₁,h₂,h₃⟩ := (show 1 ≤ harmonicMass s ∧ 192 / δ ^ 2 ≤ harmonicMass s ∧
      16 * T / δ ≤ harmonicMass s by simpa only [max_le_iff] using hmass)
  have hy : δ * X ≤ Y := by
    refine h.trans ((norm_sum_le_of_le (Icc 1 Y) (fun n _ => hb n)).trans ?_)
    simp [Nat.card_Icc]
  have hsize : s.card ≤ Y := by simpa using hx Y hy s.card 1 hcard (by simpa using hX₁)
  exact ⟨s, h₁, hp, doubleLift_large hm hb hδ hY h s hsize (fun p hq =>
    (Nat.le_div_iff_mul_le p.property.pos).mpr (hx Y hy s.card p hcard (hp p hq).1)) h₂ h₃⟩

section CauchyKernel
open MeasureTheory FourierTransform

private def twoPi (t : ℝ) := 2 * Real.pi * t

private def cauchy (σ t : ℝ) : ℝ := 2 * σ / (σ ^ 2 + twoPi t ^ 2)

private def oscillate (t u : ℝ) := Complex.exp (((twoPi t * u : ℝ) : ℂ) * Complex.I)

private def laplace (σ u : ℝ) : ℝ := Real.exp (-σ * |u|)

private lemma osc_norm (t u : ℝ) : ‖oscillate t u‖ = 1 := by
  rw [oscillate, Complex.norm_exp, Complex.re_ofReal_mul, Complex.I_re, mul_zero, Real.exp_zero]

private lemma cauchy_nonneg {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : 0 ≤ cauchy σ t := by
  unfold cauchy; positivity

private lemma cauchy_integrable {σ : ℝ} (hσ : 1 ≤ σ) : Integrable (cauchy σ) := by
  have hp := Real.pi_gt_three
  have hpos : 0 < σ := by linarith
  refine (integrable_inv_one_add_sq.const_mul (2 * σ)).mono' ?_ (ae_of_all _ fun t => ?_)
  · have hc : Continuous (cauchy σ) := by
      unfold cauchy twoPi
      have hi : Continuous (fun t : ℝ => σ ^ 2 + (2 * Real.pi * t) ^ 2) := by fun_prop
      exact (continuous_const (y := 2 * σ)).div hi
        (fun t => (add_pos_of_pos_of_nonneg (sq_pos_of_pos hpos) (sq_nonneg _)).ne')
    exact hc.aestronglyMeasurable
  rw [Real.norm_of_nonneg (cauchy_nonneg hpos _), cauchy, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add (by nlinarith) ?_)
  rw [twoPi, mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg t) (by nlinarith)

private lemma fourier_laplace {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    𝓕 (fun x => (laplace σ x : ℂ)) t = (cauchy σ t : ℂ) := by
  let a := (σ : ℂ) - (twoPi t : ℂ) * Complex.I
  let b := -(σ : ℂ) - (twoPi t : ℂ) * Complex.I
  have ha : 0 < a.re := by simpa [a, Complex.re_ofReal_mul] using hσ
  have hb : b.re < 0 := by simpa [b, Complex.re_ofReal_mul] using hσ
  let f (x : ℝ) := Complex.exp (((-2 * Real.pi * inner ℝ x t : ℝ) : ℂ) * Complex.I) *
    (laplace σ x : ℂ)
  have h₁ : Set.EqOn f (fun x : ℝ => Complex.exp (a * x)) (Set.Iic 0) := by
    intro x hx
    unfold f laplace a twoPi
    rw [abs_of_nonpos hx, Complex.ofReal_exp, ← Complex.exp_add, Real.inner_apply]
    congr 1
    push_cast
    ring
  have h₂ : Set.EqOn f (fun x : ℝ => Complex.exp (b * x)) (Set.Ioi 0) := by
    intro x hx
    unfold f laplace b twoPi
    rw [abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add, Real.inner_apply]
    congr 1
    push_cast
    ring
  have hi : Integrable f := by
    rw [← integrableOn_univ, ← (Set.Iic_union_Ioi : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ),
      integrableOn_union]
    exact ⟨(integrableOn_exp_mul_complex_Iic ha 0).congr_fun h₁.symm measurableSet_Iic,
      (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun h₂.symm measurableSet_Ioi⟩
  rw [Real.fourier_eq']
  change (∫ x, f x) = _
  rw [← integral_add_compl (s := Set.Iic 0) measurableSet_Iic hi, Set.compl_Iic,
    setIntegral_congr_fun measurableSet_Iic h₁, setIntegral_congr_fun measurableSet_Ioi h₂,
    integral_exp_mul_complex_Iic ha, integral_exp_mul_complex_Ioi hb]
  have ha₀ : a ≠ 0 := by intro h; rw [h, Complex.zero_re] at ha; exact ha.false
  have hb₀ : b ≠ 0 := by intro h; rw [h, Complex.zero_re] at hb; exact hb.false
  have hd : ((σ : ℂ) ^ 2 + (twoPi t : ℂ) ^ 2) = -(a * b) := by
    unfold a b
    linear_combination (twoPi t : ℂ) ^ 2 * Complex.I_sq
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, cauchy, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_pow, hd]
  field_simp
  unfold a b
  ring

private lemma laplace_integrable {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x => (laplace σ x : ℂ)) := by
  rw [← integrableOn_univ, ← (Set.Iic_union_Ioi : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ),
      integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_complex_Iic (by simpa using hσ : 0 < (σ : ℂ).re) 0).congr_fun
      ?_ measurableSet_Iic
    intro x hx
    simp only [laplace, abs_of_nonpos (show x ≤ 0 from hx), neg_mul_neg,
      Complex.ofReal_exp, Complex.ofReal_mul]
  · refine (integrableOn_exp_mul_complex_Ioi (by simpa using hσ : (-(σ : ℂ)).re < 0) 0).congr_fun
      ?_ measurableSet_Ioi
    intro x hx
    simp only [laplace, abs_of_pos (show 0 < x from hx), Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_neg]

private lemma cauchy_identity {σ : ℝ} (hσ : 1 ≤ σ) (u : ℝ) :
    (∫ t : ℝ, oscillate t u * (cauchy σ t : ℂ)) = (laplace σ u : ℂ) := by
  have hpos := zero_lt_one.trans_le hσ
  let f (x : ℝ) := (laplace σ x : ℂ)
  have he : 𝓕 f = fun t => (cauchy σ t : ℂ) := funext (fourier_laplace hpos)
  have hc : Continuous f := by unfold f laplace; fun_prop
  have hi : Integrable (𝓕 f) := by rw [he]; exact (cauchy_integrable hσ).ofReal
  have hu := congrFun (hc.fourierInv_fourier_eq (laplace_integrable hpos) hi) u
  rw [Real.fourierInv_eq', he] at hu
  simpa only [Real.inner_apply, star_trivial, mul_comm u, ← mul_assoc, smul_eq_mul,
    oscillate, twoPi] using hu

private lemma cauchy_osc_integrable {σ : ℝ} (hσ : 1 ≤ σ) (u : ℝ) :
    Integrable (fun t : ℝ => oscillate t u * (cauchy σ t : ℂ)) := by
  refine (cauchy_integrable hσ).ofReal.bdd_mul ?_ (ae_of_all _ fun t => (osc_norm t u).le)
  exact (show Continuous (fun t : ℝ => oscillate t u) by
    unfold oscillate twoPi; fun_prop).aestronglyMeasurable

private lemma cauchy_tail {σ T t : ℝ} (hσ : 1 ≤ σ) (hσ' : σ ≤ 2) (hT : 1 ≤ T)
    (ht : T ≤ |twoPi t|) : cauchy σ t ≤ 4 / T * cauchy T t := by
  have h₁ : 0 < σ := by linarith
  have h₂ : 0 < T := by linarith
  have h₃ : T ^ 2 ≤ twoPi t ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ h₂.le ht 2
  unfold cauchy
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ'
    (show 0 ≤ T ^ 2 + twoPi t ^ 2 by positivity)) h₂.le
  linarith only [he, mul_le_mul_of_nonneg_left h₃ h₂.le,
    mul_nonneg h₂.le (sq_nonneg σ)]

private def primePoly (s : Finset Nat.Primes) (b : Nat.Primes → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ s, b p * oscillate t (Real.log p)

private lemma osc_add (t u v : ℝ) : oscillate t u * oscillate t v = oscillate t (u + v) := by
  unfold oscillate
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma osc_diff (t u v : ℝ) :
    oscillate t u * starRingEnd ℂ (oscillate t v) = oscillate t (u - v) := by
  unfold oscillate
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma cauchy_energy_integrable (s : Finset Nat.Primes) (b : Nat.Primes → ℂ)
    {σ : ℝ} (hσ : 1 ≤ σ) : Integrable (fun t => ‖primePoly s b t‖ ^ 2 * cauchy σ t) := by
  have hc : Continuous (fun t => ‖primePoly s b t‖ ^ 2) := by
    unfold primePoly oscillate twoPi
    fun_prop
  refine (cauchy_integrable hσ).bdd_mul hc.aestronglyMeasurable
    (c := (∑ p ∈ s, ‖b p‖) ^ 2) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun p _ => ?_) _
  rw [norm_mul, osc_norm, mul_one]

private lemma cauchy_energy (s : Finset Nat.Primes) (b : Nat.Primes → ℂ) {σ : ℝ}
    (hσ : 1 ≤ σ) : (∫ t : ℝ, ‖primePoly s b t‖ ^ 2 * cauchy σ t) ≤
      ∑ p ∈ s, ∑ q ∈ s, ‖b p‖ * ‖b q‖ * laplace σ (Real.log p - Real.log q) := by
  let F (p q : Nat.Primes) (t : ℝ) := b p * starRingEnd ℂ (b q) *
    (oscillate t (Real.log p - Real.log q) * (cauchy σ t : ℂ))
  have hf (p q) : Integrable (F p q) := (cauchy_osc_integrable hσ _).const_mul _
  have he (t : ℝ) : ((‖primePoly s b t‖ ^ 2 * cauchy σ t : ℝ) : ℂ) =
      ∑ p ∈ s, ∑ q ∈ s, F p q t := by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      primePoly, map_sum, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun q _ => ?_
    unfold F
    rw [map_mul, ← osc_diff]
    ring
  have he' : ((∫ t : ℝ, ‖primePoly s b t‖ ^ 2 * cauchy σ t : ℝ) : ℂ) =
      ∑ p ∈ s, ∑ q ∈ s, b p * starRingEnd ℂ (b q) * (laplace σ (Real.log p - Real.log q) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [he]
    rw [integral_finsetSum _ (fun p _ => integrable_finsetSum s fun q _ => hf p q)]
    refine sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => hf p q]
    refine sum_congr rfl fun q _ => ?_
    unfold F
    rw [integral_const_mul, cauchy_identity hσ]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he']
  refine norm_sum_le_of_le _ fun p _ => norm_sum_le_of_le _ fun q _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    laplace, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma laplace_small {σ x y : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) (hxy : x ≤ y) :
    laplace σ (Real.log x - Real.log y) ≤ x / y := by
  have hy := hx.trans_le hxy
  have h := Real.log_le_log hx hxy
  rw [laplace, abs_of_nonpos (sub_nonpos.mpr h), ← Real.le_log_iff_exp_le (div_pos hx hy),
    Real.log_div hx.ne' hy.ne']
  nlinarith only [mul_le_mul_of_nonneg_right hσ (sub_nonneg.mpr h)]

private def diagonalKernel (p q : Nat.Primes) : ℝ :=
  if (p : ℕ) ≤ (q : ℕ) then 1 / (q : ℝ) ^ 2 else 0

private lemma kernel_ordered {σ : ℝ} (hσ : 1 ≤ σ) (p q : Nat.Primes) {u v : ℝ}
    (hv : 0 ≤ v) (h₁ : u ≤ 1 / (p : ℝ)) (h₂ : v ≤ 1 / (q : ℝ))
    (hpq : (p : ℕ) ≤ (q : ℕ)) :
    u * v * laplace σ (Real.log p - Real.log q) ≤ diagonalKernel p q + diagonalKernel q p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast p.property.pos
  have hq : (0 : ℝ) < q := by exact_mod_cast q.property.pos
  have h := laplace_small hσ hp (Nat.cast_le.mpr hpq : (p : ℝ) ≤ q)
  rw [diagonalKernel, ite_eq_left hpq]
  refine (mul_le_mul (mul_le_mul h₁ h₂ hv (by positivity)) h (Real.exp_pos _).le
    (by positivity)).trans ?_
  have h₀ : 0 ≤ diagonalKernel q p := by unfold diagonalKernel; split <;> positivity
  exact le_trans (le_of_eq (by field_simp)) (le_add_of_nonneg_right h₀)

private lemma kernel_sym {σ : ℝ} (hσ : 1 ≤ σ) (p q : Nat.Primes) (b : Nat.Primes → ℂ)
    (hb : ∀ p, ‖b p‖ ≤ 1 / (p : ℝ)) :
    ‖b p‖ * ‖b q‖ * laplace σ (Real.log p - Real.log q) ≤
      diagonalKernel p q + diagonalKernel q p := by
  rcases le_total (p : ℕ) (q : ℕ) with h | h
  · exact kernel_ordered hσ p q (norm_nonneg _) (hb _) (hb _) h
  · rw [mul_comm ‖b p‖, add_comm, laplace, abs_sub_comm]
    exact kernel_ordered hσ q p (norm_nonneg _) (hb _) (hb _) h

private lemma kernel_column (s : Finset Nat.Primes) (q : Nat.Primes) {X k : ℕ}
    (hX : 1 < X) (hs : ∀ p ∈ s, X ≤ (p : ℕ) ^ k) :
    (∑ p ∈ s, diagonalKernel p q) ≤ 3 * k / Real.log X * (1 / (q : ℝ)) := by
  let u := s.filter fun p : Nat.Primes => (p : ℕ) ≤ q
  have hsub : u ⊆ initialPrimes (q + 1) := fun p hp =>
    mem_initial.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  have hl (p : Nat.Primes) (hp : p ∈ u) : Real.log X ≤ k * Real.log p := by
    have h₁ := hs p (mem_filter.mp hp).1
    have hx : (0 : ℝ) < X := by exact_mod_cast Nat.zero_lt_of_lt hX
    have h := Real.log_le_log hx (by exact_mod_cast h₁ : (X : ℝ) ≤ (p : ℝ) ^ k)
    rwa [Real.log_pow] at h
  have hu : (∑ p ∈ u, Real.log p) ≤ 3 * (q : ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (f := fun p : Nat.Primes => Real.log (p : ℝ))
      (fun p _ _ => Real.log_nonneg (by exact_mod_cast p.property.one_le))).trans ?_
    rw [← theta_initial]
    have h₁ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg q.val : (0 : ℝ) ≤ q)
    have h₂ : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))
  have hm := sum_le_sum hl
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hm
  have hy := hm.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k))
  have hx : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hq : (0 : ℝ) < q := by exact_mod_cast q.property.pos
  unfold diagonalKernel
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (u.card : ℝ) * (1 / (q : ℝ) ^ 2) ≤ _
  field_simp
  linarith only [hy]

private lemma prime_energy_bound (s : Finset Nat.Primes) (b : Nat.Primes → ℂ)
    {X k : ℕ} (hX : 1 < X) (hs : ∀ p ∈ s, X ≤ (p : ℕ) ^ k)
    (hb : ∀ p, ‖b p‖ ≤ 1 / (p : ℝ)) {σ : ℝ} (hσ : 1 ≤ σ) :
    (∫ t : ℝ, ‖primePoly s b t‖ ^ 2 * cauchy σ t) ≤ 6 * k / Real.log X * harmonicMass s := by
  refine (cauchy_energy s b hσ).trans ((sum_le_sum fun p _ => sum_le_sum fun q _ =>
    kernel_sym hσ p q b hb).trans ?_)
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun p q => diagonalKernel p q)]
  have h := sum_le_sum (s := s) fun q _ => kernel_column s q hX hs
  rw [← mul_sum] at h
  refine (add_le_add h h).trans ?_
  unfold harmonicMass
  exact le_of_eq (by ring)

private def Pcoeff (g : ArithmeticFunction ℂ) (σ : ℝ) (p : Nat.Primes) :=
  g p * (zWeight σ p : ℂ)

private def mellinLift (s : Finset Nat.Primes) (g : ArithmeticFunction ℂ) (σ x : ℝ) :=
  ∫ t : ℝ, (primePoly s (Pcoeff g σ) t) ^ 2 * weightedDirichlet (archTwist g (twoPi t)) σ *
    (oscillate t (-x) * (cauchy σ t : ℂ))

private lemma dirichlet_absolute (g : ArithmeticFunction ℂ) (hb : ∀ n, ‖g n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖weightedDirichlet (archTwist g t) σ‖ ≤ ∑' n, zWeight σ n :=
  (weight_series_norm (g := archTwist g t) (v := id) (archTwist_bound g hb t)
    (zWeight_summable hσ)).2

private lemma zeta_total_bound : ∀ᶠ X : ℕ in atTop, (∑' n, zWeight (abscissa X) n) ≤
    2 * Real.log X := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : Tendsto (fun X : ℕ => 1 / Real.log X) atTop (𝓝 0) := by
    simp only [one_div]
    exact he.inv_tendsto_atTop
  have hu : Tendsto (fun X : ℕ => (abscissa X : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [abscissa, add_zero, Complex.ofReal_one, Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).add hl)
    · filter_upwards [eventually_gt_atTop 1] with X hX
      change (abscissa X : ℂ) ≠ 1
      exact_mod_cast (abscissa_gt hX).ne'
  have ht := (riemannZeta_residue_one.comp hu).norm
  filter_upwards [eventually_gt_atTop 1,
    ht.eventually (gt_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < (2 : ℝ)))] with X hX h
  have hl' : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  change ‖((abscissa X : ℂ) - 1) * riemannZeta (abscissa X)‖ < 2 at h
  have heq : (abscissa X : ℂ) - 1 = ((1 / Real.log X : ℝ) : ℂ) := by
    rw [abscissa, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left]
  rw [norm_mul, heq, Complex.norm_real, Real.norm_of_nonneg (one_div_pos.mpr hl').le,
    one_div_mul_eq_div, div_lt_iff₀ hl'] at h
  refine le_trans ?_ h.le
  exact le_of_tendsto ((zWeight_summable (abscissa_gt hX)).hasSum.tendsto_sum_nat)
    (Eventually.of_forall (zWeight_sum (abscissa_gt hX)))

private lemma mellinLift_bound {s : Finset Nat.Primes} {g : ArithmeticFunction ℂ}
    (hb : ∀ n, ‖g n‖ ≤ 1) {σ T η : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 2) (hT : 1 ≤ T)
    (hη : 0 < η) {X k : ℕ} (hX : 1 < X) (hs : ∀ p ∈ s, X ≤ (p : ℕ) ^ k)
    (hW : (∑' n, zWeight σ n) ≤ 2 * Real.log X)
    (hsmall : ∀ t : ℝ, |t| ≤ T → ‖weightedDirichlet (archTwist g t) σ‖ ≤
      η * (∑' n, zWeight σ n)) (x : ℝ) :
    ‖mellinLift s g σ x‖ ≤ 12 * k * harmonicMass s * (η + 4 / T) := by
  let U := ∑' n, zWeight σ n
  have hu : 0 ≤ U := tsum_nonneg (zWeight_nonneg σ)
  let b := Pcoeff g σ
  have hcoeff (p : Nat.Primes) : ‖b p‖ ≤ 1 / (p : ℝ) := by
    unfold b Pcoeff
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zWeight_nonneg _ _)]
    exact (mul_le_of_le_one_left (zWeight_nonneg _ _) (hb p)).trans (rpow_prime_le hσ p)
  let E (r t : ℝ) := ‖primePoly s b t‖ ^ 2 * cauchy r t
  have hT₀ : 0 < T := by linarith
  have hint (r : ℝ) (hr : 1 ≤ r) : Integrable (E r) := cauchy_energy_integrable s b hr
  have h (r : ℝ) (hr : 1 ≤ r) : 0 ≤ E r := fun t => mul_nonneg (sq_nonneg _)
    (cauchy_nonneg (zero_lt_one.trans_le hr) t)
  have hh := ((hint σ hσ.le).const_mul (η * U)).add ((hint T hT).const_mul (4 / T * U))
  unfold mellinLift
  refine (norm_integral_le_of_norm_le hh (ae_of_all _ fun t => ?_)).trans ?_
  · rw [norm_mul, norm_mul, norm_pow, norm_mul, osc_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (cauchy_nonneg (zero_lt_one.trans hσ) _)]
    change ‖primePoly s b t‖ ^ 2 * _ * cauchy σ t ≤ η * U * E σ t + 4 / T * U * E T t
    by_cases hle : |twoPi t| ≤ T
    · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity) (h T hT t)))
      rw [mul_comm (_ ^ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_right (hsmall _ hle) (h σ hσ.le t)
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) (h σ hσ.le t)))
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (dirichlet_absolute g hb hσ _) (sq_nonneg _))
        (cauchy_tail hσ.le hσ' hT (le_of_not_ge hle)) (cauchy_nonneg (by linarith) _)
        (mul_nonneg (sq_nonneg _) hu)).trans ?_
      unfold E U
      exact le_of_eq (by ring)
  · simp only [Pi.add_apply]
    rw [integral_add ((hint σ hσ.le).const_mul _) ((hint T hT).const_mul _),
      integral_const_mul, integral_const_mul]
    have hh' (r : ℝ) (hr : 1 ≤ r) : U * (∫ t, E r t) ≤ 12 * k * harmonicMass s := by
      have hm : 0 ≤ harmonicMass s := sum_nonneg fun _ _ => by positivity
      have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
      refine (mul_le_mul hW (prime_energy_bound s b hX hs hcoeff hr)
        (integral_nonneg (h r hr)) (by positivity)).trans ?_
      exact le_of_eq (by field_simp; ring)
    linarith only [mul_le_mul_of_nonneg_left (hh' σ hσ.le) hη.le,
      mul_le_mul_of_nonneg_left (hh' T hT) (show 0 ≤ 4 / T by positivity)]

private def smoothed (g : ArithmeticFunction ℂ) (σ x : ℝ) (p q : Nat.Primes) (n : ℕ) : ℂ :=
  Pcoeff g σ p * Pcoeff g σ q * (g n * (zWeight σ n : ℂ)) *
    (laplace σ (Real.log p + Real.log q + Real.log n + -x) : ℂ)

private def summand (g : ArithmeticFunction ℂ) (σ x : ℝ) (p q : Nat.Primes) (n : ℕ) (t : ℝ) : ℂ :=
  Pcoeff g σ p * Pcoeff g σ q * (g n * (zWeight σ n : ℂ)) *
    (oscillate t (Real.log p + Real.log q + Real.log n + -x) * (cauchy σ t : ℂ))

private lemma summand_int {σ : ℝ} (hσ : 1 ≤ σ) (g : ArithmeticFunction ℂ) (x : ℝ)
    (p q : Nat.Primes) (n : ℕ) : Integrable (summand g σ x p q n) :=
  (cauchy_osc_integrable hσ _).const_mul _

private lemma summand_value {σ : ℝ} (hσ : 1 ≤ σ) (g : ArithmeticFunction ℂ) (x : ℝ)
    (p q : Nat.Primes) (n : ℕ) : (∫ t, summand g σ x p q n t) = smoothed g σ x p q n := by
  unfold summand smoothed
  rw [integral_const_mul, cauchy_identity hσ]

private lemma summand_norm {σ : ℝ} (hσ : 1 < σ) {g : ArithmeticFunction ℂ}
    (hb : ∀ n, ‖g n‖ ≤ 1) (x : ℝ) (p q : Nat.Primes) :
    Summable (fun n => ∫ t, ‖summand g σ x p q n t‖) := by
  have hn := (weight_series_norm (v := id) hb (zWeight_summable hσ)).1
  let c := ‖Pcoeff g σ p * Pcoeff g σ q‖
  refine ((hn.mul_left c).mul_right (∫ t, cauchy σ t)).congr fun n => ?_
  simp only [summand, norm_mul, osc_norm, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (cauchy_nonneg (zero_lt_one.trans hσ) _), integral_const_mul,
    c, id_eq]

private lemma smooth_summable {σ : ℝ} (hσ : 1 < σ) {g : ArithmeticFunction ℂ}
    (hb : ∀ n, ‖g n‖ ≤ 1) (x : ℝ) (p q : Nat.Primes) : Summable (smoothed g σ x p q) := by
  apply Summable.of_norm
  refine (summand_norm hσ hb x p q).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [← summand_value hσ.le]
  exact norm_integral_le_integral_norm _

private lemma mellinLift_eq {σ : ℝ} (hσ : 1 < σ) {g : ArithmeticFunction ℂ}
    (hb : ∀ n, ‖g n‖ ≤ 1) (s : Finset Nat.Primes) (x : ℝ) :
    mellinLift s g σ x = ∑ p ∈ s, ∑ q ∈ s, ∑' n : ℕ, smoothed g σ x p q n := by
  let F (n : ℕ) (t : ℝ) := ∑ p ∈ s, ∑ q ∈ s, summand g σ x p q n t
  have hi (n : ℕ) : Integrable (F n) := integrable_finsetSum s fun p _ =>
    integrable_finsetSum s fun q _ => summand_int hσ.le g x p q n
  have hs : Summable (fun n => ∫ t, ‖F n t‖) := by
    have hu : Summable (fun n => ∑ p ∈ s, ∑ q ∈ s, ∫ t, ‖summand g σ x p q n t‖) :=
      summable_sum fun p _ => summable_sum fun q _ => summand_norm hσ hb x p q
    refine hu.of_nonneg_of_le (fun _ => integral_nonneg fun t => norm_nonneg _) fun n => ?_
    have hh (p q) := (summand_int hσ.le g x p q n).norm
    have hh' (p) := integrable_finsetSum s (fun q _ => hh p q)
    have he := integral_mono (hi n).norm (integrable_finsetSum s (fun p _ => hh' p))
      (fun t => norm_sum_le_of_le s fun p _ => norm_sum_le s _)
    refine he.trans (le_of_eq ?_)
    rw [integral_finsetSum _ fun p _ => hh' p]
    exact sum_congr rfl fun p _ => integral_finsetSum _ fun q _ => hh p q
  have he (t : ℝ) : primePoly s (Pcoeff g σ) t ^ 2 * weightedDirichlet (archTwist g (twoPi t)) σ *
      (oscillate t (-x) * (cauchy σ t : ℂ)) = ∑' n, F n t := by
    rw [weightedDirichlet, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [sq, primePoly, sum_mul_sum]
    simp only [sum_mul, F]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    have heq : powerPhase (twoPi t) n = oscillate t (Real.log n) := by
      unfold powerPhase oscillate
      rw [Complex.ofReal_mul]
      congr 1
      ring
    simp only [summand, archTwist_apply, heq, ← osc_add]
    ring
  unfold mellinLift
  simp only [he]
  have hr (p : Nat.Primes) : (∑ q ∈ s, ∑' n, smoothed g σ x p q n) =
      ∑' n, ∑ q ∈ s, smoothed g σ x p q n :=
    (Summable.tsum_finsetSum (fun q _ => smooth_summable hσ hb x p q)).symm
  simp only [hr]
  rw [← integral_tsum_of_summable_integral_norm hi hs, ← Summable.tsum_finsetSum
    (fun p _ => summable_sum (s := s) fun q _ => smooth_summable hσ hb x p q)]
  refine tsum_congr fun n => ?_
  unfold F
  rw [integral_finsetSum _ (fun p _ =>
    integrable_finsetSum s fun q _ => summand_int hσ.le g x p q n)]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => summand_int hσ.le g x p q n]
  exact sum_congr rfl fun q _ => summand_value hσ.le g x p q n

private def cutGain (σ x w : ℝ) := Real.exp (-σ * x) * (1 - Real.exp (-2 * σ * w))

private def cutProfile (σ x w y : ℝ) := Real.exp (-σ * y) *
  (laplace σ (y + -x) - Real.exp (-σ * w) * laplace σ (y + -(x + w)))

private lemma cut_left {x w y : ℝ} (hw : 0 < w) (hy : y ≤ x) (σ : ℝ) :
    cutProfile σ x w y = cutGain σ x w := by
  unfold cutProfile cutGain laplace
  rw [abs_of_nonpos (by linarith : y + -x ≤ 0),
    abs_of_nonpos (by linarith : y + -(x + w) ≤ 0), mul_sub, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, mul_sub, mul_one, ← Real.exp_add]
  congr 2 <;> ring

private lemma cut_right {x w y : ℝ} (hw : 0 < w) (hy : x + w ≤ y) (σ : ℝ) :
    cutProfile σ x w y = 0 := by
  unfold cutProfile laplace
  rw [abs_of_nonneg (by linarith : 0 ≤ y + -x),
    abs_of_nonneg (by linarith : 0 ≤ y + -(x + w)), ← Real.exp_add,
    show -σ * w + -σ * (y + -(x + w)) = -σ * (y + -x) by ring, sub_self, mul_zero]

private lemma cut_inside {σ x w y : ℝ} (hσ : 1 < σ) (hl : x ≤ y) (hu : y ≤ x + w) :
    0 ≤ cutProfile σ x w y ∧ cutProfile σ x w y ≤ cutGain σ x w := by
  have h₀ : 0 ≤ σ := by linarith
  unfold cutProfile laplace cutGain
  rw [abs_of_nonneg (by linarith : 0 ≤ y + -x),
    abs_of_nonpos (by linarith : y + -(x + w) ≤ 0), mul_sub, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, mul_sub, mul_one, ← Real.exp_add,
    show -σ * y + (-σ * w + -σ * -(y + -(x + w))) = -σ * x + -2 * σ * w by ring]
  constructor
  · rw [sub_nonneg, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hu h₀]
  · rw [sub_le_sub_iff_right, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hl h₀]

private lemma cutGain_pos {σ w : ℝ} (hσ : 1 < σ) (hw : 0 < w) (x : ℝ) : 0 < cutGain σ x w := by
  have h : 0 < σ := by linarith
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    linarith only [mul_pos h hw])))

private def cutTerm (g : ArithmeticFunction ℂ) (σ x w : ℝ) (p q : Nat.Primes) (n : ℕ) :=
  smoothed g σ x p q n - (Real.exp (-σ * w) : ℂ) * smoothed g σ (x + w) p q n

private lemma cutTerm_eq (g : ArithmeticFunction ℂ) (σ x w : ℝ) (p q : Nat.Primes) {n : ℕ}
    (hn : 0 < n) : cutTerm g σ x w p q n =
      g p * g q * g n * (cutProfile σ x w (Real.log ((p : ℝ) * q * n)) : ℂ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast p.property.pos
  have hq : (0 : ℝ) < q := by exact_mod_cast q.property.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw (m : ℕ) (hm : (0 : ℝ) < m) : zWeight σ m = Real.exp (-σ * Real.log m) := by
    rw [zWeight, Real.rpow_def_of_pos hm, mul_comm]
  unfold cutTerm smoothed Pcoeff cutProfile
  rw [Real.log_mul (mul_pos hp hq).ne' hn'.ne', Real.log_mul hp.ne' hq.ne',
    hw p hp, hw q hq, hw n hn', mul_add (-σ) (Real.log p + Real.log q),
    mul_add (-σ) (Real.log p), Real.exp_add, Real.exp_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub]
  ring

private lemma cutTerm_zero (g : ArithmeticFunction ℂ) {σ : ℝ} (hσ : 1 < σ) (x w : ℝ)
    (p q : Nat.Primes) : cutTerm g σ x w p q 0 = 0 := by
  have hz : zWeight σ 0 = 0 := by simp [zWeight, Real.zero_rpow (by linarith : -σ ≠ 0)]
  simp [cutTerm, smoothed, hz]

private lemma castProd_log (p q : Nat.Primes) {n : ℕ} (hn : 0 < n) :
    (0 : ℝ) < (p : ℝ) * q * n := by
  exact_mod_cast Nat.mul_pos (Nat.mul_pos p.property.pos q.property.pos) hn

private lemma cutTerm_before (g : ArithmeticFunction ℂ) (σ : ℝ) {w : ℝ} (hw : 0 < w)
    (p q : Nat.Primes) {Y n : ℕ} (hn : n ∈ Icc 1 (Y / p / q)) :
    cutTerm g σ (Real.log Y) w p q n =
      g p * g q * g n * (cutGain σ (Real.log Y) w : ℂ) := by
  obtain ⟨hn, hy⟩ := mem_Icc.mp hn
  rw [Nat.le_div_iff_mul_le q.property.pos, Nat.le_div_iff_mul_le p.property.pos] at hy
  have h : (p : ℝ) * q * n ≤ Y := by
    exact_mod_cast (by rw [mul_comm, mul_comm (p : ℕ), ← mul_assoc]; exact hy :
      (p : ℕ) * q * n ≤ Y)
  rw [cutTerm_eq g σ _ _ _ _ hn, cut_left hw (Real.log_le_log (castProd_log p q hn) h)]

private def boundaryTop (Y : ℕ) (p q : Nat.Primes) (w : ℝ) :=
  ⌊(Y : ℝ) * Real.exp w / ((p : ℝ) * q)⌋₊

private lemma at_boundary {Y n : ℕ} (hY : 0 < Y) (p q : Nat.Primes) (w : ℝ) :
    n ≤ boundaryTop Y p q w ↔ (p : ℝ) * q * n ≤ Y * Real.exp w := by
  have hp : (0 : ℝ) < p := by exact_mod_cast p.property.pos
  have hq : (0 : ℝ) < q := by exact_mod_cast q.property.pos
  rw [boundaryTop, Nat.le_floor_iff (by positivity), le_div_iff₀ (mul_pos hp hq), mul_comm]

private lemma log_boundary {Y n : ℕ} (hY : 0 < Y) (hn : 0 < n) (p q : Nat.Primes) (w : ℝ) :
    Real.log ((p : ℝ) * q * n) ≤ Real.log Y + w ↔ n ≤ boundaryTop Y p q w := by
  have hy : (0 : ℝ) < Y := by exact_mod_cast hY
  rw [at_boundary hY, Real.log_le_iff_le_exp (castProd_log p q hn), Real.exp_add, Real.exp_log hy]

private lemma after_cut {Y n : ℕ} (hY : 0 < Y) (g : ArithmeticFunction ℂ) (σ : ℝ)
    (p q : Nat.Primes) {w : ℝ} (hw : 0 < w) (h : boundaryTop Y p q w < n) :
    cutTerm g σ (Real.log Y) w p q n = 0 := by
  have hn := Nat.zero_lt_of_lt h
  have hl := lt_of_not_ge (mt (log_boundary hY hn p q w).mp h.not_ge)
  rw [cutTerm_eq g σ _ _ _ _ hn, cut_right hw hl.le, Complex.ofReal_zero, mul_zero]

private lemma boundary_term {Y n : ℕ} (hY : 0 < Y) {g : ArithmeticFunction ℂ}
    (hb : ∀ n, ‖g n‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) (p q : Nat.Primes) (w : ℝ)
    (hn : n ∈ Ioc (Y / p / q) (boundaryTop Y p q w)) :
    ‖cutTerm g σ (Real.log Y) w p q n‖ ≤ cutGain σ (Real.log Y) w := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have hn' := Nat.zero_lt_of_lt hl
  have h₀ : (Y : ℝ) ≤ (p : ℝ) * q * n := by
    rw [Nat.div_lt_iff_lt_mul q.property.pos, Nat.div_lt_iff_lt_mul p.property.pos] at hl
    exact_mod_cast (by rw [mul_comm, mul_comm (p : ℕ), ← mul_assoc]; exact hl.le :
      Y ≤ (p : ℕ) * q * n)
  obtain ⟨h₁,h₂⟩ := cut_inside hσ (Real.log_le_log (by exact_mod_cast hY) h₀)
    ((log_boundary hY hn' p q w).mpr hu)
  rw [cutTerm_eq g σ _ _ _ _ hn', norm_mul, Complex.norm_real, Real.norm_of_nonneg h₁]
  refine (mul_le_of_le_one_left h₁ ?_).trans h₂
  rw [norm_mul, norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (hb _)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans (hb _))

private lemma boundary_count {Y : ℕ} (hY : 0 < Y) (p q : Nat.Primes) {w : ℝ} (hw : 0 < w) :
    Y / p / q ≤ boundaryTop Y p q w ∧
    ((boundaryTop Y p q w - Y / p / q : ℕ) : ℝ) ≤
      (Real.exp w - 1) * Y * (1 / (p : ℝ)) * (1 / (q : ℝ)) + 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast p.property.pos
  have hq : (0 : ℝ) < q := by exact_mod_cast q.property.pos
  have hd := Nat.mul_pos p.property.pos q.property.pos
  have h₁ : (p : ℝ) * q * (↑(Y / p / q : ℕ) : ℝ) ≤ Y := by
    rw [Nat.div_div_eq_div_mul]
    exact_mod_cast Nat.mul_div_le Y ((p : ℕ) * q)
  have h₂ : (Y : ℝ) ≤ (p : ℝ) * q * (↑(Y / p / q : ℕ) + 1 : ℝ) := by
    rw [Nat.div_div_eq_div_mul]
    have hmod := Nat.mod_lt Y hd
    have he := Nat.mod_add_div Y ((p : ℕ) * q)
    exact_mod_cast (by rw [mul_add, mul_one]; omega : Y ≤ ((p : ℕ) * q) * (Y / (p * q) + 1))
  have h₃ := (at_boundary hY p q w).mp le_rfl
  have h₄ := (at_boundary hY p q w).mpr
    (h₁.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp_iff.mpr hw.le)))
  refine ⟨h₄, ?_⟩
  rw [Nat.cast_sub h₄]
  apply le_of_mul_le_mul_left _ (mul_pos hp hq)
  calc
    _ ≤ (Y : ℝ) * Real.exp w - Y + (p : ℝ) * q := by linarith only [h₂, h₃]
    _ = _ := by field_simp

private lemma cut_pair_sum {g : ArithmeticFunction ℂ} (hb : ∀ n, ‖g n‖ ≤ 1)
    {Y : ℕ} (hY : 0 < Y) {σ w : ℝ} (hσ : 1 < σ) (hw : 0 < w) (p q : Nat.Primes) :
    ‖(∑' n, cutTerm g σ (Real.log Y) w p q n) - (cutGain σ (Real.log Y) w : ℂ) *
      (g p * (g q * initial g (Y / p / q)))‖ ≤
      ((Real.exp w - 1) * Y * (1 / (p : ℝ)) * (1 / (q : ℝ)) + 1) * cutGain σ (Real.log Y) w := by
  let y := Y / p / q
  let z := boundaryTop Y p q w
  let T := cutTerm g σ (Real.log Y) w p q
  have hyz : y ≤ z := (boundary_count hY p q hw).1
  have hsum : (∑' n, T n) = ∑ n ∈ Icc 1 z, T n := by
    refine tsum_eq_sum fun n hn => ?_
    by_cases hn₀ : n = 0
    · rw [hn₀]; exact cutTerm_zero g hσ _ _ _ _
    · exact after_cut hY g σ p q hw (lt_of_not_ge fun hle => hn
        (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn₀, hle⟩))
  have h₁ : (∑ n ∈ Icc 1 y, T n) = (cutGain σ (Real.log Y) w : ℂ) *
      (g p * (g q * initial g y)) := by
    simp only [initial, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    unfold T
    rw [cutTerm_before g σ hw p q hn]
    ring
  have he : Icc 1 z = Icc 1 y ∪ Ioc y z := by
    ext i
    simp only [mem_Icc, mem_union, mem_Ioc]
    have hnn : 0 ≤ y := Nat.zero_le y
    omega
  have hd : Disjoint (Icc 1 y) (Ioc y z) := disjoint_left.mpr fun _ hn hn' =>
    (mem_Ioc.mp hn').1.not_ge (mem_Icc.mp hn).2
  change ‖(∑' n, T n) - (cutGain σ (Real.log Y) w : ℂ) * (g p * (g q * initial g y))‖ ≤ _
  rw [hsum, he, sum_union hd, h₁, add_sub_cancel_left]
  refine (norm_sum_le_of_le _ (fun n hn => boundary_term hY hb hσ p q w hn)).trans ?_
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (boundary_count hY p q hw).2 (cutGain_pos hσ hw _).le

private lemma cut_lift {g : ArithmeticFunction ℂ} (hb : ∀ n, ‖g n‖ ≤ 1)
    {Y : ℕ} (hY : 0 < Y) {σ w : ℝ} (hσ : 1 < σ) (hw : 0 < w) (s : Finset Nat.Primes) :
    cutGain σ (Real.log Y) w * ‖doubleLift s g Y‖ ≤
      ((Real.exp w - 1) * Y * harmonicMass s ^ 2 + (s.card : ℝ) ^ 2) * cutGain σ (Real.log Y) w +
      (‖mellinLift s g σ (Real.log Y)‖ + ‖mellinLift s g σ (Real.log Y + w)‖) := by
  let Z := mellinLift s g σ (Real.log Y) -
    (Real.exp (-σ * w) : ℂ) * mellinLift s g σ (Real.log Y + w)
  have hz : ‖Z‖ ≤ ‖mellinLift s g σ (Real.log Y)‖ + ‖mellinLift s g σ (Real.log Y + w)‖ := by
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hw.le))
  have he : Z = ∑ p ∈ s, ∑ q ∈ s, ∑' n, cutTerm g σ (Real.log Y) w p q n := by
    unfold Z
    rw [mellinLift_eq hσ hb, mellinLift_eq hσ hb]
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [← tsum_mul_left, ← (smooth_summable hσ hb _ p q).tsum_sub
      ((smooth_summable hσ hb _ p q).mul_left _)]
    rfl
  have hp := cutGain_pos hσ hw (Real.log Y)
  conv_lhs => rw [← Real.norm_of_nonneg hp.le, ← Complex.norm_real, ← norm_mul]
  refine (norm_le_norm_sub_add _ Z).trans (add_le_add ?_ hz)
  rw [norm_sub_rev, he]
  simp only [doubleLift, primeLift, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun p _ => norm_sum_le_of_le _ fun q _ =>
    cut_pair_sum hb hY hσ hw p q).trans ?_
  simp only [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, harmonicMass]
  exact le_of_eq (by ring)

private def positiveGain (w : ℝ) := Real.exp (-1) * (1 - Real.exp (-2 * w))

private lemma positiveGain_pos {w : ℝ} (hw : 0 < w) : 0 < positiveGain w :=
  mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

private lemma gain_lower {X Y : ℕ} (hx : 1 < X) (hy : 0 < Y) (hY : Y ≤ X)
    {w : ℝ} (hw : 0 < w) :
    positiveGain w ≤ X * cutGain (abscissa X) (Real.log Y) w := by
  have hx₀ : (0 : ℝ) < X := by exact_mod_cast Nat.zero_lt_of_lt hx
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  have hσ := abscissa_gt hx
  have he : (X : ℝ) * Real.exp (-abscissa X * Real.log X) = Real.exp (-1) := by
    calc
      _ = Real.exp (Real.log X) * Real.exp (-abscissa X * Real.log X) := by
        rw [Real.exp_log hx₀]
      _ = _ := by
        rw [← Real.exp_add, abscissa, neg_mul, add_mul, one_mul, one_div_mul_cancel hlog.ne']
        congr 1
        ring
  have h₁ : Real.exp (-1) ≤ X * Real.exp (-abscissa X * Real.log Y) := by
    rw [← he]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx₀.le
    exact mul_le_mul_of_nonpos_left (Real.log_le_log (by exact_mod_cast hy) (Nat.cast_le.mpr hY))
      (by linarith)
  have h₂ : Real.exp (-2 * abscissa X * w) ≤ Real.exp (-2 * w) := by
    rw [Real.exp_le_exp]
    linarith only [mul_lt_mul_of_pos_right hσ hw]
  unfold positiveGain cutGain
  rw [← mul_assoc (X : ℝ)]
  exact mul_le_mul h₁ (by linarith only [h₂])
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (by positivity)

private lemma band_card_sq {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ X : ℕ in atTop,
    ∀ s : Finset Nat.Primes, (∀ p ∈ s, (p : ℕ) ^ 4 ≤ X) → (s.card : ℝ) ^ 2 ≤ δ / 4 * X := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1 / (δ / 4) ^ 2))] with X hx s hs
  have hu : s.card ^ 4 ≤ X := by
    by_cases h : s.Nonempty
    · obtain ⟨p,hp,hmax⟩ := exists_max_image s (fun p : Nat.Primes => (p : ℕ)) h
      have hsub : s.image (fun p : Nat.Primes => (p : ℕ)) ⊆ Icc 1 (p : ℕ) := by
        intro n hn
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
        exact mem_Icc.mpr ⟨q.property.one_le, hmax q hq⟩
      have hc : s.card ≤ (p : ℕ) := by
        rw [← card_image_of_injective _ (f := fun p : Nat.Primes => (p : ℕ))
          Nat.Primes.coe_nat_injective]
        exact (card_le_card hsub).trans (by simp [Nat.card_Icc])
      exact (Nat.pow_le_pow_left hc 4).trans (hs p hp)
    · simp [not_nonempty_iff_eq_empty.mp h]
  have he := (div_le_iff₀ (by positivity : 0 < (δ / 4) ^ 2)).mp hx
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← pow_mul]
  refine (show (s.card : ℝ) ^ (2 * 2) ≤ (X : ℝ) by exact_mod_cast hu).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg X)]

private lemma cut_detect {g : ArithmeticFunction ℂ} (hb : ∀ n, ‖g n‖ ≤ 1)
    {X Y : ℕ} (hx : 1 < X) (hy : 0 < Y) (hY : Y ≤ X)
    {δ w : ℝ} (hδ : 0 < δ) (hw : 0 < w) (he : Real.exp w - 1 = δ / 4)
    {s : Finset Nat.Primes} (hs : 1 ≤ harmonicMass s) (hc : (s.card : ℝ) ^ 2 ≤ δ / 4 * X)
    (hl : δ * harmonicMass s ^ 2 * X ≤ ‖doubleLift s g Y‖) :
    δ / 2 * positiveGain w * harmonicMass s ≤
      ‖mellinLift s g (abscissa X) (Real.log Y)‖ +
      ‖mellinLift s g (abscissa X) (Real.log Y + w)‖ := by
  have hG := cutGain_pos (abscissa_gt hx) hw (Real.log Y)
  have h := cut_lift hb hy (abscissa_gt hx) hw s
  rw [he] at h
  have hs' := zero_lt_one.trans_le hs
  have hu : δ / 4 * Y * harmonicMass s ^ 2 + (s.card : ℝ) ^ 2 ≤ δ / 2 * harmonicMass s ^ 2 * X := by
    have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hY : (Y : ℝ) ≤ X)
      (show 0 ≤ δ * harmonicMass s ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ hs (n := 2))
      (show 0 ≤ δ * X by positivity)
    linarith only [hc, h₁, h₂]
  have h₁ := mul_le_mul_of_nonneg_left hl hG.le
  have h₂ := mul_le_mul_of_nonneg_right hu hG.le
  have h₃ := mul_le_mul_of_nonneg_left (gain_lower hx hy hY hw)
    (show 0 ≤ δ * harmonicMass s ^ 2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs'.le hs)
    (show 0 ≤ δ * positiveGain w from mul_nonneg hδ.le (positiveGain_pos hw).le)
  linarith only [h, h₁, h₂, h₃, h₄]

-- A two-prime lifted sum detects a large Euler product at a bounded frequency.
private lemma lifted_euler (k : ℕ) (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η T : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ g : ArithmeticFunction ℂ,
      (∀ n, ‖g n‖ ≤ 1) → ∀ Y ≤ X, ∀ s : Finset Nat.Primes, 1 ≤ harmonicMass s →
      (∀ p ∈ s, (p : ℕ) ^ 4 ≤ X ∧ X ≤ (p : ℕ) ^ k) →
      δ * harmonicMass s ^ 2 * X ≤ ‖doubleLift s g Y‖ →
      ∃ t : ℝ, |t| ≤ T ∧ η * (∑' n, zWeight (abscissa X) n) ≤
        ‖weightedDirichlet (archTwist g t) (abscissa X)‖ := by
  let w := Real.log (1 + δ / 4)
  have hw : 0 < w := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  have he : Real.exp w - 1 = δ / 4 := by unfold w; rw [Real.exp_log (by positivity)]; ring
  let η := δ * positiveGain w / (200 * k)
  have hη : 0 < η := by have := positiveGain_pos hw; unfold η; positivity
  let T := max 1 (4 / η)
  have ht : 1 ≤ T := le_max_left _ _
  have ht' : 4 / T ≤ η := by
    rw [div_le_iff₀ (zero_lt_one.trans_le ht), mul_comm, ← div_le_iff₀ hη]
    exact le_max_right _ _
  refine ⟨η, T, hη, ?_⟩
  filter_upwards [eventually_gt_atTop 1, band_card_sq hδ, zeta_total_bound,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with X hX hcard hZ hlog g hb Y hY s hs hp hlarge
  have hX₀ : 0 < X := Nat.zero_lt_of_lt hX
  have hs₀ := zero_lt_one.trans_le hs
  have hY₀ : 0 < Y := by
    by_contra! h
    have hpos : 0 < δ * harmonicMass s ^ 2 * X := by positivity
    have hz : doubleLift s g Y = 0 := by simp [Nat.eq_zero_of_le_zero h, doubleLift,
      primeLift, initial]
    rw [hz, norm_zero] at hlarge
    exact hpos.not_ge hlarge
  have hdet := cut_detect hb hX hY₀ hY hδ hw he hs (hcard s (fun p h => (hp p h).1)) hlarge
  have hσ' : abscissa X ≤ 2 := by
    change 1 ≤ Real.log X at hlog
    have h := (div_le_one (show 0 < Real.log X by linarith)).mpr hlog
    unfold abscissa
    linarith
  by_contra! hbad
  have hu := mellinLift_bound (s := s) hb (abscissa_gt hX) hσ' ht hη hX
    (fun p h => (hp p h).2) hZ (fun t h => (hbad t h).le)
  have h₁ := hdet.trans (add_le_add (hu _) (hu _))
  have h₂ := mul_le_mul_of_nonneg_left ht'
    (show 0 ≤ (k : ℝ) * harmonicMass s by positivity)
  have h₃ : 200 * k * η = δ * positiveGain w := by unfold η; field_simp
  have h₄ := congrArg (fun x : ℝ => x * harmonicMass s) h₃
  have h₅ : 0 < (k : ℝ) * η * harmonicMass s := by positivity
  linarith only [h₁, h₂, h₄, h₅]

end CauchyKernel

private lemma large_euler {δ : ℝ} (hδ : 0 < δ) :
    ∃ η T : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ g : ArithmeticFunction ℂ, g.IsMultiplicative →
      (∀ n, ‖g n‖ ≤ 1) → ∀ Y ≤ X, δ * X ≤ ‖∑ n ∈ Icc 1 Y, g n‖ →
      ∃ t : ℝ, |t| ≤ T ∧ η * (∑' n, zWeight (abscissa X) n) ≤
        ‖weightedDirichlet (archTwist g t) (abscissa X)‖ := by
  obtain ⟨k, hk, hh⟩ := lift_of_sum hδ
  obtain ⟨η, T, hη, he⟩ := lifted_euler k hk (half_pos hδ)
  refine ⟨η, T, hη, ?_⟩
  filter_upwards [hh, he] with X hX h g hm hb Y hY hlarge
  obtain ⟨s, hs, hp, hl⟩ := hX g hm hb Y hY hlarge
  exact h g hb Y hY s hs hp hl

end Inverse

-- A qualitative inverse mean-value estimate, uniform over the multiplicative functions.
private lemma inverse_mean {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ᶠ X : ℕ in atTop, ∀ g : ArithmeticFunction ℂ, g.IsMultiplicative →
      (∀ n, ‖g n‖ ≤ 1) → ∀ Y ≤ X, δ * X ≤ ‖∑ n ∈ Icc 1 Y, g n‖ →
      ∃ t : ℝ, |t| ≤ B ∧ ∀ s : Finset Nat.Primes, (∀ p ∈ s, (p : ℕ) ≤ X) →
        (∑ p ∈ s, phaseCost g t p) ≤ B := by
  obtain ⟨η, T, hη, he⟩ := large_euler hδ
  refine ⟨max T (-Real.log η / (Real.exp (-1) / 4)), ?_⟩
  filter_upwards [eventually_gt_atTop 1, he] with X hX h g hm hb Y hY hlarge
  obtain ⟨t, ht, hu⟩ := h g hm hb Y hY hlarge
  exact ⟨t, ht.trans (le_max_left _ _), fun s hs =>
    (cost_of_large_dirichlet hm hb hX hη t hu s hs).trans (le_max_right _ _)⟩

private lemma large_endpoint (g : ArithmeticFunction ℂ) (Y X : ℕ) (hy : Y ≤ X)
    {δ : ℝ} (h : δ * X ≤ ‖∑ n ∈ Ioc Y X, g n‖) :
    ∃ N ≤ X, δ / 2 * X ≤ ‖∑ n ∈ Icc 1 N, g n‖ := by
  have he : Icc 1 X = Icc 1 Y ∪ Ioc Y X := by ext; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hd : Disjoint (Icc 1 Y) (Ioc Y X) := disjoint_left.mpr fun n hn hn' =>
    (mem_Ioc.mp hn').1.not_ge (mem_Icc.mp hn).2
  have hu : (∑ n ∈ Ioc Y X, g n) = (∑ n ∈ Icc 1 X, g n) - ∑ n ∈ Icc 1 Y, g n := by
    rw [he, sum_union hd, add_sub_cancel_left]
  rw [hu] at h
  by_cases hl : δ / 2 * X ≤ ‖∑ n ∈ Icc 1 X, g n‖
  · exact ⟨X, le_rfl, hl⟩
  exact ⟨Y, hy, by linarith only [hl, h.trans (norm_sub_le _ _)]⟩

-- Energy at discrete frequencies in a short band, on one fixed-ratio interval.
private lemma low_band (g : ArithmeticFunction ℂ) (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) (A : ℕ) (hA : 1 < A) {η : ℝ} (hη : 0 < η) :
    ∃ (P : ℕ) (B : ℝ), 0 < P ∧ ∀ᶠ X : ℕ in atTop,
      (∀ t : ℝ, |t| ≤ X → ∃ s : Finset Nat.Primes, (∀ p ∈ s, (p : ℕ) ≤ X) ∧
        B < ∑ p ∈ s, phaseCost g t p) → bandMass g X A (4 * (X / P)) ≤ (η * X) ^ 2 := by
  obtain ⟨P, δ, hP, hδ, he⟩ := spectral_concentration g hm hb A hA hη
  obtain ⟨B, hi⟩ := inverse_mean (half_pos hδ)
  refine ⟨P, B, hP, ?_⟩
  filter_upwards [he, hi, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 * B))] with X hX hI hlarge hfar
  by_contra! h
  obtain ⟨t, ht, hc⟩ := hX h
  obtain ⟨Y, hY, hsum⟩ := large_endpoint (archTwist g t) (X / A) X (Nat.div_le_self _ _) hc
  obtain ⟨u, hu, hus⟩ := hI _ (archTwist_mult g hm t) (archTwist_bound g hb t) Y hY hsum
  have htu : |t + u| ≤ (X : ℝ) := by
    change 2 * B ≤ (X : ℝ) at hlarge
    linarith only [abs_add_le t u, ht, hu, hlarge]
  obtain ⟨s, hs, hb'⟩ := hfar (t + u) htu
  exact hb'.not_ge (by simpa only [cost_twist_shift] using hus s hs)

-- Mean absolute sums of an untwisted multiplicative function in one fixed short window.
private lemma short_mean (g : ArithmeticFunction ℂ) (hm : g.IsMultiplicative)
    (hb : ∀ n, ‖g n‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (B : ℝ), 0 < M ∧ ∀ᶠ X : ℕ in atTop,
      (∀ t : ℝ, |t| ≤ X → ∃ s : Finset Nat.Primes, (∀ p ∈ s, (p : ℕ) ≤ X) ∧
        B < ∑ p ∈ s, phaseCost g t p) → blockMass g X M 1 ≤ δ * M * X := by
  obtain ⟨A, hA⟩ := exists_nat_gt (max 1 (4 / δ))
  obtain ⟨hA, hcut⟩ := max_lt_iff.mp hA
  have hA' : 1 < A := by exact_mod_cast hA
  have hA₀ := Nat.zero_lt_of_lt hA'
  rw [div_lt_iff₀ hδ, mul_comm (A : ℝ)] at hcut
  let η := δ / 512
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨P, B, hP, he⟩ := low_band g hm hb A hA' hη
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * (A : ℝ) * P / η)
  have hm₀ : 0 < M := by exact_mod_cast (lt_trans (by positivity) hM : (0 : ℝ) < M)
  rw [div_lt_iff₀ hη] at hM
  refine ⟨M, B, hm₀, ?_⟩
  filter_upwards [he, eventually_ge_atTop P,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4 * M / δ))]
    with X hX hpX hx hfit
  have hk : 0 < X / P := Nat.div_pos hpX hP
  have hsize : 8 * (A : ℝ) * X ≤ η * M * (4 * ((X / P : ℕ) : ℝ)) := by
    have hx' : (X : ℝ) ≤ 2 * P * ((X / P : ℕ) : ℝ) := by
      have hr := Nat.mod_lt X hP
      have hdiv := Nat.mod_add_div X P
      have hmul := Nat.le_mul_of_pos_right P hk
      exact_mod_cast (by rw [mul_assoc]; omega : X ≤ 2 * P * (X / P))
    linarith only [mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg (X / P)),
      mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg A)]
  obtain ⟨a, ha, hd⟩ := dual_window g hb (norm_one (α := ℂ)) X M
  simp only [one_pow, mul_one] at hd
  have hu := band_cancellation hb hA₀ hk hδ hcut.le hsize (hX hfit) a ha
  have h₁ := (div_le_iff₀ hδ).mp (show 4 * M / δ ≤ (X : ℝ) from hx)
  linarith only [hd, hu, mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg M)]

private lemma twist_cancels (hm : f.IsMultiplicative) (hb : ∀ n, ‖f n‖ ≤ 1)
    {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) : Cancels f (twistFn f χ) := by
  intro δ hδ
  obtain ⟨M, B, hM, he⟩ := short_mean (twistFn f χ) (twistFn_mult hm χ)
    (twistFn_bound hb χ) (half_pos hδ)
  have hlarge : ∀ᶠ n : ℕ in atTop, 8 * (M : ℝ) ≤ δ * n := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (8 * M / δ))] with n hn
    rw [mul_comm δ, ← div_le_iff₀ hδ]
    exact hn
  filter_upwards [hlarge, eventually_gt_atTop 0] with L hL hl
  refine ⟨q, B, ?_⟩
  filter_upwards [hlarge, he] with X hX hmean hfit Y hY a ha
  have hblock : blockMass (twistFn f χ) X M 1 ≤ δ / 2 * M * X := by
    apply hmean
    intro t ht
    by_contra! h
    refine hfit t ht ⟨q, mem_Icc.mpr ⟨hq, le_rfl⟩, χ, fun s hs => ?_⟩
    simpa only [cost, phaseCost, twist, twistFn_apply, mul_assoc] using h s hs
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hM : 0 < (M : ℝ))
  refine (smooth_by_blocks (twistFn f χ) (twistFn_bound hb χ) hl hY ha).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hblock (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (M : ℝ) * X),
    mul_le_mul_of_nonneg_right hX (by positivity : 0 ≤ (M : ℝ) * L)]

end Periodic

private lemma periodic_window (f : ArithmeticFunction ℂ) (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) (z : ℂ) (hz : ‖z‖ = 1) (hp : ∃ m : ℕ, 0 < m ∧ z ^ m = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ OnGoodScales f (fun X => blockMass f X L z ≤ δ * L * X) := by
  obtain ⟨q, hq, hper⟩ := hp
  exact periodic_of_twists hm hb hq hz hper (twist_cancels hm hb hq) hδ

-- One length, possibly depending on the fixed frequency, suffices.
private lemma some_window (f : ArithmeticFunction ℂ) (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) (z : ℂ) (hz : ‖z‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ OnGoodScales f (fun X => blockMass f X L z ≤ δ * L * X) := by
  by_cases hp : ∃ m : ℕ, 0 < m ∧ z ^ m = 1
  · exact periodic_window f hm hb z hz hp hδ
  have hneq (i j : ℕ) (hij : i < j) : z ^ i ≠ z ^ j := by
    intro he
    refine hp ⟨j - i, by omega, ?_⟩
    have hn : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
    apply mul_left_cancel₀ (pow_ne_zero i hn)
    rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, he]
  have hinj : Function.Injective (fun m : ℕ => z ^ m) := by
    intro i j h
    rcases lt_trichotomy i j with hl | he | hg
    · exact (hneq i j hl h).elim
    · exact he
    · exact (hneq j i hg h.symm).elim
  obtain ⟨L, hL, h⟩ := slow_katai f hm hb z hz hinj (half_pos hδ)
  obtain ⟨K, hk⟩ := exists_nat_gt (4 * (L : ℝ) / δ)
  refine ⟨L, hL, 0, 0, ?_⟩
  filter_upwards [h, eventually_ge_atTop K] with X hX hK _
  obtain ⟨a, ha, hbound⟩ := dual_window f hb hz X L
  have he := (div_lt_iff₀ hδ).mp (hk.trans_le (by exact_mod_cast hK : (K : ℝ) ≤ X))
  linarith only [hbound, hX a ha, mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg L)]

private lemma short_interval_phases (f : ArithmeticFunction ℂ) (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∃ (Q : ℕ) (B : ℝ), ∀ᶠ X : ℕ in atTop,
      (∀ t : ℝ, |t| ≤ X → ¬ Fits f Q B X t) →
      ∀ z : ℂ, ‖z‖ = 1 → (∑ n ∈ range X, ‖shortSum f M n z‖ ^ 2) ≤ ε ^ 2 * M ^ 2 * X := by
  classical
  let δ := ε ^ 2 / 4
  have hδ : 0 < δ := by unfold δ; positivity
  let S := Metric.sphere (0 : ℂ) 1
  have hz (z : S) : ‖(z : ℂ)‖ = 1 := by simp [S]
  choose L hL hwin using fun z : S => some_window f hm hb z (hz z) hδ
  let U (z : S) := Metric.ball (z : ℂ) (δ / L z)
  have hc : S ⊆ ⋃ z : S, U z := by
    intro z h
    have := hL ⟨z, h⟩
    exact Set.mem_iUnion.mpr ⟨⟨z, h⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hc
  obtain ⟨Q, B, hall⟩ := onGoodScales_finset (f := f) s
    (fun z X => blockMass f X (L z) z ≤ δ * L z * X) (fun z _ => hwin z)
  have hl (l : ℕ) : ∀ᶠ m : ℕ in atTop, (l : ℝ) ≤ δ * m := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((l : ℝ) / δ)
    filter_upwards [eventually_ge_atTop k] with m hm'
    rw [mul_comm, ← div_le_iff₀ hδ]
    exact hk.le.trans (by exact_mod_cast hm')
  filter_upwards [hl (s.sup L)] with M hM
  refine ⟨Q, B, ?_⟩
  filter_upwards [hall, hl M] with X hX hMX hfit z hnorm
  have hmem : z ∈ S := by simpa [S] using hnorm
  obtain ⟨w, hw, he⟩ := Set.mem_iUnion₂.mp (hs hmem)
  have h₁ := blockMass_near hb hnorm (hz w) (hL w) (Metric.mem_ball.mp he) X
  have h₂ := hX hfit w hw
  rw [show ε ^ 2 = 4 * δ from by unfold δ; ring]
  refine blockMass_square hb hnorm (hL w) hδ (by linarith only [h₁, h₂]) ?_ hMX
  exact (Nat.cast_le.mpr (le_sup (f := L) hw)).trans hM

end

-- Mean cancellation over all shifts on scales far from bounded-conductor twists.
private lemma averaged_shifts (f : ArithmeticFunction ℂ) (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∃ (Q : ℕ) (B : ℝ), ∀ᶠ X : ℕ in atTop,
      (∀ t : ℝ, |t| ≤ X → ¬ Fits f Q B X t) →
      ∑ h ∈ range H, shiftMass f X h ≤ η * H * X := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp (short_interval_phases f hm hb
    (show 0 < η / 4 by positivity))
  filter_upwards [eventually_ge_atTop L, eventually_gt_atTop 0] with H hH hp
  obtain ⟨Q, B, he⟩ := hL (2 * H) (by omega)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * H / η)
  refine ⟨Q, B, ?_⟩
  filter_upwards [he, eventually_ge_atTop N] with X hX hNX hfit
  refine average_from_linear f hb H X hp hη ?_ (hX hfit)
  rw [mul_comm η, ← div_le_iff₀ hη]
  exact hN.le.trans (by exact_mod_cast hNX)

private lemma joint_scales {f : ArithmeticFunction ℂ} (s : Finset ℕ) (η : ℝ)
    (h : ∀ H ∈ s, ∃ (Q : ℕ) (B : ℝ), ∀ᶠ X : ℕ in atTop,
      (∀ t : ℝ, |t| ≤ X → ¬ Fits f Q B X t) → ∑ j ∈ range H, shiftMass f X j ≤ η * H * X) :
    ∃ (Q : ℕ) (B : ℝ), ∀ᶠ X : ℕ in atTop, (∀ t : ℝ, |t| ≤ X → ¬ Fits f Q B X t) →
      ∀ H ∈ s, ∑ j ∈ range H, shiftMass f X j ≤ η * H * X := by
  exact onGoodScales_finset s (fun H X => (∑ j ∈ range H, shiftMass f X j) ≤ η * H * X) h

private lemma prime_windows (f : ArithmeticFunction ℂ) (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) (N : ℕ) :
    ∃ (Q : ℕ) (B : ℝ) (P : ℕ), ∀ᶠ X : ℕ in atTop, (∀ t : ℝ, |t| ≤ X → ¬ Fits f Q B X t) →
      ∃ s : Finset Nat.Primes, C < (∑ p ∈ s, 1 / (p : ℝ)) ∧
        ∀ p ∈ s, N ≤ (p : ℕ) ∧ (p : ℕ) ≤ P ∧ ‖∑ n ∈ range X, pair f p n‖ ≤ δ * X := by
  obtain ⟨K, hK, hs⟩ := prime_difference_energy
  let η := (δ ^ 2 / 8) ^ 2 / K
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((averaged_shifts f hm hb hη).and
    (hs.and ((eventually_ge_atTop N).and (eventually_gt_atTop 0))))
  obtain ⟨P, hP⟩ := big_prime_sum (2 * (C + ∑ p ∈ initialPrimes L, 1 / (p : ℝ)))
  obtain ⟨Q, B, hj⟩ := joint_scales (f := f) (Icc L P) η (fun H hH => (hL _ (mem_Icc.mp hH).1).1)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (P : ℝ) / (δ ^ 2 / 8))
  refine ⟨Q, B, P, ?_⟩
  filter_upwards [hj, eventually_ge_atTop M, eventually_gt_atTop 0] with X hX hMX hx hgood
  have hlarge : 2 * (P : ℝ) ≤ δ ^ 2 / 8 * X := by
    rw [mul_comm (δ ^ 2 / 8), ← div_le_iff₀ (by positivity : 0 < δ ^ 2 / 8)]
    exact hM.le.trans (by exact_mod_cast hMX)
  have hprefix (H : ℕ) (hH : H ∈ Icc L P) :
      (∑ p ∈ initialPrimes H, shiftMass f X p) ≤ (initialPrimes H).card * (δ * X / 2) := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp hH
    obtain ⟨-, henergy, -, hpos⟩ := hL H hl
    exact prefix_shift_bound f hb H X hpos hK hδ henergy (hX hgood H hH)
      (le_trans (by gcongr) hlarge)
  obtain ⟨s, hmass, htail⟩ := large_good_set (fun p => shiftMass f X p) (fun _ => norm_nonneg _)
    (show 0 < δ * X by positivity) hP hprefix
  refine ⟨s, hmass, fun p hp => ?_⟩
  obtain ⟨hl, h⟩ := htail p hp
  exact ⟨(hL L le_rfl).2.2.1.trans hl, h⟩

private lemma enlarge_window (f : ArithmeticFunction ℂ) (hb : ∀ n, ‖f n‖ ≤ 1)
    {X x p : ℕ} (hx : X + p ≤ x) {δ : ℝ} (hδ : 0 < δ) (hd : (x : ℝ) - X ≤ δ / 2 * X)
    (ha : ‖∑ n ∈ range X, pair f p n‖ ≤ δ / 2 * X) :
    ‖∑ n ∈ range x, pair (cycle f x) p n‖ ≤ δ * x := by
  have hX : X ≤ x := by omega
  have he : (∑ n ∈ range X, pair (cycle f x) p n) = ∑ n ∈ range X, pair f p n := by
    refine sum_congr rfl fun n hn => ?_
    have hn' := mem_range.mp hn
    simp only [pair, cycle, Nat.mod_eq_of_lt (show n < x by omega),
      Nat.mod_eq_of_lt (show n + p < x by omega)]
  have hsub : range X ⊆ range x := range_mono hX
  rw [← sum_sdiff hsub, he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
    (sum_le_sum fun n _ => pair_bound (a := cycle f x) (fun _ => hb _) p n)) ha).trans ?_)
  simp only [sum_const, card_sdiff_of_subset hsub, card_range, nsmul_eq_mul, mul_one,
    Nat.cast_sub hX]
  linarith only [hd, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hX) hδ.le]

private lemma prime_shift_cancellation (f : ArithmeticFunction ℂ) (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) (hnp : IsNonPretentious f) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) (N : ℕ) :
    ∃ (x : ℕ) (s : Finset Nat.Primes), 0 < x ∧ C < (∑ p ∈ s, 1 / (p : ℝ)) ∧
      ∀ p ∈ s, N ≤ (p : ℕ) ∧ (p : ℕ) ^ 2 ∣ x ∧ N ≤ x / p ∧
        ‖∑ n ∈ range x, pair (cycle f x) p n‖ ≤ δ * x := by
  obtain ⟨Q, B, P, hw⟩ := prime_windows f hm hb (half_pos hδ) C N
  let d := P.factorial ^ 2
  have hd : 0 < d := pow_pos (Nat.factorial_pos _) _
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * (d : ℝ)) / (δ / 2))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hw.and
    ((eventually_ge_atTop K).and (eventually_ge_atTop (N * P))))
  obtain ⟨X, hX, hunif⟩ := frequent_uniform_distance f hb hnp Q B M
  obtain ⟨hwin, hKX, hNP⟩ := hM X hX
  obtain ⟨s, hs, hall⟩ := hwin hunif
  let x := d * (X / d + 2)
  have hxl : X + d ≤ x := by
    have he := Nat.mod_add_div X d
    have := Nat.mod_lt X hd
    unfold x
    rw [mul_add]
    omega
  have hxu : x ≤ X + 2 * d := by
    unfold x
    rw [mul_add, mul_comm d (X / d), mul_comm d 2]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hshort : (x : ℝ) - X ≤ δ / 2 * X := by
    have hu : (x : ℝ) ≤ X + 2 * (d : ℝ) := by exact_mod_cast hxu
    have hl := (div_lt_iff₀ (half_pos hδ)).mp (hK.trans_le
      (by exact_mod_cast hKX : (K : ℝ) ≤ X))
    linarith only [hu, hl]
  refine ⟨x, s, by omega, hs, fun p hp => ?_⟩
  obtain ⟨hpN, hpP, hsmall⟩ := hall p hp
  have hpd : (p : ℕ) ^ 2 ∣ d := pow_dvd_pow_of_dvd (Nat.dvd_factorial p.property.pos hpP) _
  have hp' : (p : ℕ) ≤ d := Nat.le_of_dvd hd ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hpd)
  refine ⟨hpN, hpd.trans (dvd_mul_right d _), (Nat.le_div_iff_mul_le p.property.pos).mpr ?_,
    enlarge_window f hb (by omega) hδ hshort hsmall⟩
  exact (Nat.mul_le_mul_left N hpP).trans (hNP.trans (by omega))

private lemma small_of_summable_loss (f : ArithmeticFunction ℂ) (hm : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) (hnp : IsNonPretentious f) (hs : Summable (loss f))
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) : ∃ x, N ≤ x ∧ ‖corr f x‖ < ε := by
  let δ := ε / 16
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C, hC⟩ := fluctuation_bound hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / δ)
  obtain ⟨x, s, hx, hmass, hshift⟩ := prime_shift_cancellation f hm hb hnp hδ
    (C + 2 * ∑' p, loss f p) (max N M)
  classical
  let t := s.filter fun p : Nat.Primes => 1 / 2 ≤ ‖f p‖
  have ht : C < ∑ p ∈ t, 1 / (p : ℝ) := by
    have hsum : (∑ p ∈ s, 1 / (p : ℝ)) ≤ (∑ p ∈ t, 1 / (p : ℝ)) + 2 * ∑' p, loss f p := by
      refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum s fun p _ => loss_nonneg f hb p) (by norm_num : (0 : ℝ) ≤ 2)) _)
      unfold t
      rw [sum_filter, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun p _ => ?_
      split
      · exact le_add_of_nonneg_right (by have := loss_nonneg f hb p; positivity)
      · rename_i h
        rw [zero_add, loss, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have hdiv (p : Nat.Primes) (hp : p ∈ t) : (p : ℕ) ∣ x :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hshift p (mem_filter.mp hp).1).2.1
  obtain ⟨p, hp, he⟩ := hC x hx (cycle f x) (fun _ => hb _) (fun _ => by simp [cycle]) t hdiv ht
  obtain ⟨hps, hu⟩ := mem_filter.mp hp
  obtain ⟨hMp, hd, hN, ha⟩ := hshift p hps
  have hlarge : 4 ≤ δ * (p : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    exact hM.le.trans (by exact_mod_cast (le_max_right N M).trans hMp)
  refine ⟨x / p, (le_max_left N M).trans hN, ?_⟩
  exact (small_from_shift f hm hb p hu hδ hlarge x hx hd ha he).trans_le (by unfold δ; linarith)

-- A sequence that is small at arbitrarily large arguments tends to `0` along some sequence of
-- arguments tending to infinity.
private lemma exists_tendsto_zero_of_frequently (c : ℕ → ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ x, N ≤ x ∧ ‖c x‖ < ε) :
    ∃ X : ℕ → ℕ, Tendsto X atTop atTop ∧ Tendsto (fun j => c (X j)) atTop (𝓝 0) := by
  choose X hX hc using fun j : ℕ => h (1 / ((j : ℝ) + 1)) (by positivity) j
  refine ⟨X, tendsto_atTop_mono hX tendsto_id, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun j => norm_nonneg _) (fun j => (hc j).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end Helpers

/--
Resolved true: Klurman, Mangerel and Teräväinen (arXiv:2304.05344, Theorem 1.1) prove that for
multiplicative f₁, f₂ : ℕ → 𝔻 with f₁ non-pretentious the two-point correlations (1/x)∑_{n≤x}
f₁(n+h₁)f₂(n+h₂) tend to 0 along a set of x of full upper logarithmic density; with f₁ = f and
f₂ = f̄ this answers the first question of AimPL Problem 7.4 positively, as the page's remark by
J. Teräväinen records. The second question remains open (entry
AIMAnalyticNumberTheoryProblem41). Source: O. Klurman, A. P. Mangerel and J. Teräväinen, On
Elliott's conjecture and applications, arXiv:2304.05344 (2023), Theorem 1.1,
https://arxiv.org/abs/2304.05344. Moved from
`OpenConjectures/NumberTheory/AIMAnalyticNumberTheoryProblem41Question1`.
-/
public theorem subsequenceTwoPoint_holds : subsequenceTwoPoint := by
  rintro f ⟨hm, hb, hnp⟩
  refine exists_tendsto_zero_of_frequently (corr f) fun ε hε N => ?_
  by_cases hs : Summable (loss f)
  · exact small_of_summable_loss f hm hb hnp hs hε N
  · exact small_of_divergent_loss f hm hb hs hε N

end MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1Wanted
