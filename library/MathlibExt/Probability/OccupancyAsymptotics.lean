/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial inversion and Poisson limits for occupancy problems

Helpers shared by the coupon, random-to-top, random-mapping and extreme-displacement modules of
`MathlibExt.Probability`. Binomial inversion turns the binomial moments of a count into its point
probabilities, and against the exponential series it produces the Poisson weights $e^{-u} u^a / a!$.
In the cover window $t/n - \log n \to c$ the binomial moments $\binom{n}{j} ((n - j)/n)^t$ of the
number of labels missed by $t$ uniform draws from $n$ labels tend to $(e^{-c})^j / j!$. The module
also records the limit of $n (n - 1) \cdots (n - j + 1) / n^j$, the passage from the birthday scale
$\sqrt{n}$ to $n$, and the Weierstrass product inequality.
-/

open Finset Filter Topology

@[expose] public section

namespace MathlibExt.Probability.OccupancyAsymptotics

noncomputable section

/-- **Binomial inversion coefficients.** For natural numbers $a$ and $i$, `binomInvCoeff a i` is the
real number $\binom{i}{a}(-1)^{i-a}$, where $i - a$ is truncated subtraction (when $i < a$ the
factor $\binom{i}{a}$ is $0$).

Source: derived here. -/
noncomputable def binomInvCoeff (a i : ℕ) : ℝ := (i.choose a : ℝ) * (-1 : ℝ) ^ (i - a)

/-- For natural numbers $a$ and $v$ and every $f : \mathbb{N} \to \mathbb{R}$,
$$\sum_{i=0}^{v} \binom{v}{i} \binom{i}{a} f(i - a)
  = \binom{v}{a} \sum_{i=0}^{v-a} \binom{v-a}{i} f(i),$$
where $i - a$ and $v - a$ are truncated subtraction; for $v < a$ both sides are $0$.

Source: derived here. -/
lemma sum_choose_mul_choose_mul_eq_choose_mul_sum (a : ℕ) (f : ℕ → ℝ) (v : ℕ) :
    (∑ i ∈ range (v + 1), (v.choose i : ℝ) * ((i.choose a : ℝ) * f (i - a))) = (v.choose a : ℝ) *
    ∑ i ∈ range (v - a + 1), ((v - a).choose i : ℝ) * f i := by
  by_cases le : a ≤ v
  · rw [show v + 1 = a + (v - a + 1) by omega, sum_range_add]
    have lo : (∑ i ∈ range a, (v.choose i : ℝ) * ((i.choose a : ℝ) * f (i - a))) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
      simp
    rw [lo, zero_add, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Nat.add_sub_cancel_left]
    have e := Nat.choose_mul (n := v) (k := a + i) (s := a) (by omega)
    rw [Nat.add_sub_cancel_left] at e
    exact_mod_cast (show (v.choose (a + i) : ℝ) * ((a + i).choose a * f i) = (v.choose a : ℝ) *
        ((v - a).choose i * f i) by rw [← mul_assoc, ← Nat.cast_mul, e, Nat.cast_mul, mul_assoc])
  · rw [Nat.choose_eq_zero_of_lt (by omega : v < a), Nat.cast_zero, zero_mul]
    apply sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (by have l := mem_range.mp hi; omega : i < a)]
    simp

/-- **Binomial inversion.** For natural numbers $a$ and $v$,
$\sum_{i=0}^{v} \binom{v}{i} \binom{i}{a} (-1)^{i-a}$ is $1$ if $v = a$ and $0$ otherwise, where
$i - a$ is truncated subtraction.

Source: derived here. -/
lemma sum_choose_mul_binomInvCoeff (a v : ℕ) :
    (∑ i ∈ range (v + 1), (v.choose i : ℝ) * binomInvCoeff a i) = if v = a then 1 else 0 := by
  rw [show (∑ i ∈ range (v + 1), (v.choose i : ℝ) * binomInvCoeff a i) = _ from
    sum_choose_mul_choose_mul_eq_choose_mul_sum a (fun i ↦ (-1 : ℝ) ^ i) v]
  have sum (k : ℕ) : (∑ i ∈ range (k + 1), (k.choose i : ℝ) * (-1 : ℝ) ^ i) = (1 +
      (-1 : ℝ)) ^ k := by
    rw [add_comm (1 : ℝ), add_pow]
    apply sum_congr rfl
    intro i _
    simp
    ring
  rw [sum]
  by_cases eq : v = a
  · subst v
    simp
  · rw [ite_eq_right eq]
    rcases lt_or_gt_of_ne eq with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (show v - a ≠ 0 by omega)]

/-- For natural numbers $a$ and $j$, $\bigl|\binom{j}{a}(-1)^{j-a}\bigr| \le 2^j$, where $j - a$ is
truncated subtraction.

Source: derived here. -/
lemma abs_binomInvCoeff_le (a j : ℕ) : |binomInvCoeff a j| ≤ 2 ^ j := by
  rw [binomInvCoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.choose_le_two_pow j a

/-- For natural numbers $a$, $x$ and $m$ with $x \le m$,
$\sum_{i=0}^{m} \binom{x}{i} \binom{i}{a} (-1)^{i-a}$ is $1$ if $x = a$ and $0$ otherwise, where
$i - a$ is truncated subtraction: the terms with $i > x$ vanish.

Source: derived here. -/
lemma sum_choose_mul_binomInvCoeff_of_le (a x m : ℕ) (le : x ≤ m) :
    (∑ i ∈ range (m + 1), (x.choose i : ℝ) * binomInvCoeff a i) = if x = a then 1 else 0 := by
  rw [← sum_choose_mul_binomInvCoeff]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ le))
  intro i _ hi
  have h : x < i := by
    rw [mem_range] at hi
    omega
  simp [Nat.choose_eq_zero_of_lt h]

/-- **Terms of the exponential series.** For a real number $x$ and a natural number $j$,
`expTerm x j` is $x^j / j!$; by `NormedSpace.expSeries_div_hasSum_exp` these terms sum to $e^x$.

Source: derived here. -/
noncomputable def expTerm (x : ℝ) (j : ℕ) := x ^ j / j.factorial

/-- **Poisson weights.** For a real number $u$ and a natural number $a$, `poissonWeight u a` is
$e^{-u} u^a / a!$. For $u \ge 0$ this is the mass that the Poisson distribution of mean $u$
(`ProbabilityTheory.poissonMeasure`) gives to $\{a\}$, by
`ProbabilityTheory.poissonMeasure_real_singleton`; the definition also allows $u < 0$, and the
pinned Mathlib has no separate real-valued Poisson mass function.

Source: derived here. -/
noncomputable def poissonWeight (u : ℝ) (a : ℕ) := Real.exp (-u) * expTerm u a

/-- For a real number $x$ and a natural number $a$, the series
$\sum_{j \ge 0} \frac{x^j}{j!} \binom{j}{a} (-1)^{j-a}$ has sum $e^{-x} x^a / a!$, where $j - a$ is
truncated subtraction.

Source: derived here. -/
lemma hasSum_expTerm_mul_binomInvCoeff (x : ℝ) (a : ℕ) :
    HasSum (fun j ↦ expTerm x j * binomInvCoeff a j) (poissonWeight x a) := by
  let f (j : ℕ) := expTerm x j * binomInvCoeff a j
  have zero : (∑ i ∈ range a, f i) = 0 := sum_eq_zero fun i hi ↦ by
    simp [f, binomInvCoeff, Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  have base := (NormedSpace.expSeries_div_hasSum_exp (-x)).mul_left (expTerm x a)
  rw [← Real.exp_eq_exp_ℝ] at base
  have tail : HasSum (fun j ↦ f (j + a)) (expTerm x a * Real.exp (-x)) := by
    apply base.congr_fun
    intro j
    have h := Nat.choose_mul_factorial_mul_factorial (n := j + a) (k := a) (by omega)
    rw [Nat.add_sub_cancel_right] at h
    have H : ((j + a).choose a : ℝ) * a.factorial * j.factorial = (j + a).factorial := by
      exact_mod_cast h
    unfold f expTerm binomInvCoeff
    rw [Nat.add_sub_cancel_right, pow_add, neg_pow]
    field_simp
    linear_combination (x ^ a * x ^ j * (-1 : ℝ) ^ j) * H
  have v := (hasSum_nat_add_iff a).mp tail
  rw [zero, add_zero] at v
  simpa only [poissonWeight, mul_comm (expTerm x a)] using v

/-- **Binomial moments of the missing count.** For natural numbers $n$, $t$ and $j$,
`missingMoment n t j` is the real number $\binom{n}{j} \bigl((n - j) / n\bigr)^t$, where $n - j$ is
truncated subtraction and division by $n = 0$ gives $0$.

Source: derived here. -/
noncomputable def missingMoment (n t j : ℕ) := (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) / n) ^ t

/-- For natural numbers $n$, $t$, $m$ and $j$, `missingAtomTerm n t m j` is the real number
$\binom{n}{j} \bigl((n - j) / n\bigr)^t \binom{j}{m} (-1)^{j-m}$, the product of
`missingMoment n t j` and `binomInvCoeff m j`.

Source: derived here. -/
noncomputable def missingAtomTerm (n t m j : ℕ) := missingMoment n t j * binomInvCoeff m j

/-- **Centered time of the cover window.** For natural numbers $n$ and $t$, `centeredCoverTime n t`
is the real number $t / n - \log n$, where division by $n = 0$ gives $0$ and $\log 0 = 0$.

Source: derived here. -/
noncomputable def centeredCoverTime (n t : ℕ) := (t : ℝ) / n - Real.log n

private lemma time_small {t : ℕ → ℕ} {c : ℝ}
    (h : Tendsto (fun n ↦ centeredCoverTime n (t n)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (t n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have a := h.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have b := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero)
  simp only [Real.rpow_one] at b
  have v := a.add (b.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at v
  apply v.congr
  intro n
  change ((t n : ℝ) / n - Real.log n) / n + Real.log n / n = _
  ring

/-- Let $c$ be a real number and $t : \mathbb{N} \to \mathbb{N}$ with $t(n)/n - \log n \to c$ as
$n \to \infty$. Then for every natural number $j$, $n^j \bigl((n - j)/n\bigr)^{t(n)} \to (e^{-c})^j$
as $n \to \infty$, where $n - j$ is truncated subtraction.

Source: derived here. -/
lemma tendsto_pow_mul_sub_div_pow {t : ℕ → ℕ} {c : ℝ}
    (ht : Tendsto (fun n ↦ centeredCoverTime n (t n)) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ j * (((n - j : ℕ) : ℝ) /
        n) ^ (t n)) atTop (𝓝 ((Real.exp (-c)) ^ j)) := by
  let L (n : ℕ) := j * Real.log n + (t n : ℝ) * Real.log (1 - (j : ℝ) / n)
  have main := ht.const_mul (-(j : ℝ))
  have err := (time_small ht).const_mul (2 * (j : ℝ) ^ 2)
  rw [mul_zero] at err
  have lim : Tendsto L atTop (𝓝 (-(j : ℝ) * c)) := by
    have lo := main.sub err
    rw [sub_zero] at lo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo main _ _ <;>
      filter_upwards [eventually_gt_atTop (2 * j)] with n hn
    all_goals have p : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    all_goals have half : 2 * (j : ℝ) < n := by exact_mod_cast hn
    all_goals
      have den : 0 < 1 - (j : ℝ) / n := by
        rw [sub_pos, div_lt_one p]
        linarith [Nat.cast_nonneg (α := ℝ) j]
    · have lo := Real.one_sub_inv_le_log_of_pos den
      have b : -(j : ℝ) / n - 2 * (j : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 1 - (1 - (j : ℝ) / n)⁻¹ := by
        have q : 0 < (n : ℝ) - j := by
          linarith [Nat.cast_nonneg (α := ℝ) j]
        rw [show 1 - (j : ℝ) / n = ((n : ℝ) - j) / n by field_simp, inv_div]
        field_simp
        nlinarith only [mul_nonneg (sq_nonneg (j : ℝ)) (sub_nonneg.mpr half.le)]
      change - (j : ℝ) * centeredCoverTime n (t n) - (2 * (j : ℝ) ^ 2) * ((t n : ℝ) / n ^ 2) ≤ L n
      unfold centeredCoverTime L
      linear_combination mul_le_mul_of_nonneg_left (b.trans lo) (Nat.cast_nonneg (α := ℝ) (t n))
    · have z := Real.log_le_sub_one_of_pos den
      change L n ≤ -(j : ℝ) * centeredCoverTime n (t n)
      unfold L centeredCoverTime
      linear_combination mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) (t n))
  have v := Real.continuous_exp.continuousAt.tendsto.comp lim
  have ex : Real.exp (-(j : ℝ) * c) = (Real.exp (-c)) ^ j := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [ex] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop j] with n hn
  have p : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have pos : 0 < 1 - (j : ℝ) / n := by
    rw [sub_pos, div_lt_one p]
    exact_mod_cast hn
  change Real.exp (L n) = _
  unfold L
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log p, Real.exp_log pos,
    Nat.cast_sub hn.le, sub_div, div_self p.ne']

/-- For every natural number $j$, $n (n - 1) \cdots (n - j + 1) / n^j \to 1$ as $n \to \infty$,
where the numerator is the descending factorial `Nat.descFactorial n j`.

Source: derived here. -/
lemma tendsto_descFactorial_div_pow (j : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial j : ℝ) / (n : ℝ) ^ j) atTop (𝓝 1) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have v := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop (a :=
        (j : ℝ)) tendsto_natCast_atTop_atTop)
    have b := ih.mul v
    rw [sub_zero, mul_one] at b
    apply b.congr'
    filter_upwards [eventually_ge_atTop j, eventually_gt_atTop 0] with n hn np
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hn, pow_succ]
    field_simp

/-- Let $c$ be a real number and $t : \mathbb{N} \to \mathbb{N}$ with $t(n)/n - \log n \to c$ as
$n \to \infty$. Then for every natural number $j$,
$\binom{n}{j} \bigl((n - j)/n\bigr)^{t(n)} \to (e^{-c})^j / j!$ as $n \to \infty$, where $n - j$ is
truncated subtraction.

Source: derived here. -/
lemma tendsto_missingMoment {t : ℕ → ℕ} {c : ℝ}
    (ht : Tendsto (fun n ↦ centeredCoverTime n (t n)) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n ↦ missingMoment n (t n) j) atTop (𝓝 (expTerm (Real.exp (-c)) j)) := by
  have L := ((tendsto_descFactorial_div_pow j).mul (tendsto_pow_mul_sub_div_pow ht j)).div_const
    (j.factorial : ℝ)
  rw [one_mul] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold missingMoment
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

/-- For natural numbers $n \ge 1$, $t$ and $j$,
$\binom{n}{j} \bigl((n - j)/n\bigr)^t \le \lambda^j / j!$ with $\lambda = e^{-(t/n - \log n)}$,
where $n - j$ is truncated subtraction.

Source: derived here. -/
lemma missingMoment_le_expTerm {n t j : ℕ} (hn : 0 < n) :
    missingMoment n t j ≤ expTerm (Real.exp (-centeredCoverTime n t)) j := by
  by_cases fit : j ≤ n
  · have p : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have one : ((n - j : ℕ) : ℝ) / n ≤ Real.exp (-(j : ℝ) / n) := by
      apply le_trans _ (Real.add_one_le_exp _)
      rw [Nat.cast_sub fit]
      apply le_of_eq
      field_simp
      ring
    have ch : (n.choose j : ℝ) ≤ (n : ℝ) ^ j / j.factorial := by
      rw [le_div_iff₀ (by positivity), mul_comm, ← Nat.cast_mul,
        ← Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast Nat.descFactorial_le_pow ..
    apply (mul_le_mul ch (pow_le_pow_left₀ (by positivity) one t) (by positivity)
        (by positivity)).trans_eq
    unfold expTerm
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← show Real.exp (j * Real.log n) =
      (n : ℝ) ^ j by rw [Real.exp_nat_mul, Real.exp_log p], div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    unfold centeredCoverTime
    ring
  · rw [missingMoment, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fit), Nat.cast_zero, zero_mul]
    unfold expTerm
    positivity

/-- Let $a$ be a real number and $k : \mathbb{N} \to \mathbb{N}$ with $k(n)/\sqrt{n} \to a$ as
$n \to \infty$. Then $k(n)/n \to 0$ as $n \to \infty$.

Source: derived here. -/
lemma tendsto_div_zero_of_div_sqrt {k : ℕ → ℕ} {a : ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) := by
  have h := hk.mul (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  rw [mul_zero] at h
  apply h.congr
  intro n
  change _ / Real.sqrt n * (Real.sqrt n)⁻¹ = _
  conv_rhs => rw [← Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- Let $k, l : \mathbb{N} \to \mathbb{N}$ with $k(n)/n \to 0$ and $l(n)/n \to 0$ as $n \to \infty$.
Then $2 (k(n) + l(n)) < n$ for all sufficiently large $n$.

Source: derived here. -/
lemma eventually_two_mul_add_lt {k l : ℕ → ℕ} (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hl : Tendsto (fun n ↦ (l n : ℝ) / n) atTop (𝓝 0)) : ∀ᶠ n in atTop, 2 * (k n + l n) < n := by
  have u := hk.add hl
  rw [add_zero] at u
  filter_upwards [u.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_gt_atTop 0] with n hn np
  rw [← add_div, div_lt_iff₀ (Nat.cast_pos.mpr np)] at hn
  exact_mod_cast (by linarith : 2 * ((k n : ℝ) + l n) < n)

/-- **Weierstrass product inequality.** Let $s$ be a finite set and let $u_i \in [0, 1]$ for
$i \in s$. Put $v = 1 - \prod_{i \in s} (1 - u_i)$ and $S = \sum_{i \in s} u_i$. Then $0 \le v$,
$v \le S$ and $S - v \le S^2$.

Source: derived here. -/
lemma weierstrass_product_bounds {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    let v := 1 - ∏ i ∈ s, (1 - u i)
    let S := ∑ i ∈ s, u i
    0 ≤ v ∧ v ≤ S ∧ S - v ≤ S ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x s hx ih =>
    have ⟨xp, xl⟩ := h x (mem_insert_self ..)
    have sub (i) (hi : i ∈ s) := h i (mem_insert_of_mem hi)
    obtain ⟨vp, vl, err⟩ := ih sub
    dsimp only at *
    rw [sum_insert hx, prod_insert hx]
    let v := 1 - ∏ i ∈ s, (1 - u i)
    let S := ∑ i ∈ s, u i
    change 0 ≤ v at vp
    change v ≤ S at vl
    change S - v ≤ S ^ 2 at err
    rw [show 1 - (1 - u x) * (∏ i ∈ s, (1 - u i)) = u x + (1 - u x) * v by dsimp [v]; ring]
    change _ ∧ _ ≤ u x + S ∧ _ ≤ (u x + S) ^ 2
    have sp := vp.trans vl
    refine ⟨add_nonneg xp (mul_nonneg (by linarith) vp), ?_, ?_⟩ <;> nlinarith only [vl, err,
        mul_nonneg xp vp, mul_nonneg xp (sub_nonneg.mpr vl), sq_nonneg (u x), mul_nonneg xp sp]

end

end MathlibExt.Probability.OccupancyAsymptotics
