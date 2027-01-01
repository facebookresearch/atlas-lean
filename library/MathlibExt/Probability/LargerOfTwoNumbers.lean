/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Exponential

/-!
# Ending with the larger of two unknown numbers by a random threshold

Two distinct real numbers $x < y$ are fixed in advance, and nothing is known about them. A fair coin
shows one of them; the player sees the shown number and either keeps it or switches to the other
one. Keeping the shown number when it exceeds a random threshold $T$, independent of the coin, and
switching otherwise, ends with the larger number with probability more than one half for every pair,
as soon as the law of $T$ charges every nonempty open interval.

Let $(\Omega, P)$ be a probability space with a fair coin $C$, which shows $y$ when it falls on true
and $x$ otherwise, and a real random variable $T$ independent of $C$.

* `threshold_win`: for every law of a threshold $T$ independent of the coin and every pair
  $x < y$, keeping the shown number when $T$ is below it and switching otherwise ends with $y$ with
  probability $1/2 + P(x \le T < y)/2$.
* `threshold_win_gt_half`: if a threshold $T$ independent of the coin falls in every nonempty open
  interval with positive probability, keeping the shown number when $T$ is below it and switching
  otherwise ends with $y$ with probability more than $1/2$ for every pair $x < y$.
* `switching_rule_win`: a rule that, shown $z$, switches with probability $s(z) \in [0, 1]$, by a
  variable $U$ uniform on $[0, 1]$ and independent of the coin, ends with $y$ with probability
  $1/2 + (s(x) - s(y))/2$ for every pair $x < y$; for every $\varepsilon > 0$ there is a pair
  $x < y$, chosen after the rule $s$ is known, on which the probability is less than
  $1/2 + \varepsilon$.
* `exponential_threshold_envelopes`: for the amounts $a$ and $2a$, with the smaller amount $a > 0$,
  and a threshold with the exponential law of mean $1$, independent of the coin, keeping the shown
  amount when the threshold is below it and switching otherwise ends with $2a$ with probability
  $1/2 + (e^{-a} - e^{-2a})/2$, at most $5/8$, with equality exactly when $a = \log 2$.

**Reading.** Over a toss of a coin, the threshold rule gains half the probability that the threshold
falls in $[x, y)$. With an exponential threshold of mean $1$, the player ends with the larger amount
with probability $1/2 + (e^{-1} - e^{-2})/2$ for the amounts $1$ and $2$, and $5/8$ for the amounts
$\log 2$ and $2 \log 2$. No rule whose probability of switching is a function of the shown number
gains a fixed amount on every pair: once the rule is known, for every $\varepsilon > 0$ some pair
brings the probability below $1/2 + \varepsilon$.

## References

* T. M. Cover, *Pick the largest number*, in T. M. Cover and B. Gopinath (eds.), *Open Problems in
  Communication and Computation*, Springer (1987).
-/

@[expose] public section

namespace MathlibExt.Probability.LargerOfTwoNumbers

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- The coin is fair on both faces.
private theorem coin_false {C : Ω → Bool} (hC : Measurable C)
    (hfair : P.real {ω | C ω = true} = 1 / 2) : P.real {ω | C ω = false} = 1 / 2 := by
  have hm : MeasurableSet {ω | C ω = true} := hC (measurableSet_singleton true)
  have h := probReal_compl_eq_one_sub (μ := P) hm
  have hset : {ω | C ω = true}ᶜ = {ω | C ω = false} := by
    ext ω
    simp
  rw [hset, hfair] at h
  linarith

omit [IsProbabilityMeasure P] in
-- The probability of a face of the coin together with an event of a variable independent of it.
private theorem coin_inter {C : Ω → Bool} {X : Ω → ℝ} (hind : IndepFun C X P) (b : Bool)
    (hb : P.real {ω | C ω = b} = 1 / 2) {A : Set ℝ} (hA : MeasurableSet A) :
    P.real {ω | C ω = b ∧ X ω ∈ A} = P.real {ω | X ω ∈ A} / 2 := by
  have h := hind.measure_inter_preimage_eq_mul {b} A (measurableSet_singleton b) hA
  have hset : C ⁻¹' {b} ∩ X ⁻¹' A = {ω | C ω = b ∧ X ω ∈ A} := by
    ext ω
    simp
  rw [hset] at h
  rw [measureReal_def, h, ENNReal.toReal_mul]
  change P.real {ω | C ω = b} * P.real {ω | X ω ∈ A} = _
  rw [hb]
  ring

-- A fair coin independent of `X`: the event that `X ∈ A` on one face and `X ∈ B` on the other
-- has probability `(P(X ∈ A) + P(X ∈ B)) / 2`.
private theorem coin_split {C : Ω → Bool} {X : Ω → ℝ} (hC : Measurable C) (hX : Measurable X)
    (hind : IndepFun C X P) (hfair : P.real {ω | C ω = true} = 1 / 2) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real ({ω | C ω = true ∧ X ω ∈ A} ∪ {ω | C ω = false ∧ X ω ∈ B}) =
      P.real {ω | X ω ∈ A} / 2 + P.real {ω | X ω ∈ B} / 2 := by
  have hmB : MeasurableSet {ω | C ω = false ∧ X ω ∈ B} :=
    (hC (measurableSet_singleton false)).inter (hX hB)
  rw [measureReal_union _ hmB, coin_inter hind true hfair hA,
    coin_inter hind false (coin_false hC hfair) hB]
  refine Set.disjoint_left.2 fun ω h h' => ?_
  have := h.1.symm.trans h'.1
  simp at this

-- The exponential law of rate one gives `[a, b)` the probability `e^{-a} - e^{-b}`, `0 ≤ a ≤ b`.
private theorem expMeasure_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (expMeasure 1).real (Set.Ico a b) = Real.exp (-a) - Real.exp (-b) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hatom : ∀ c : ℝ, expMeasure 1 {c} = 0 := fun c => by
    rw [expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton c),
      Measure.restrict_singleton]
    simp
  have hIoc : Set.Ioc a b = Set.Iic b \ Set.Iic a := by
    ext t
    simp [and_comm]
  rw [measureReal_congr (Ico_ae_eq_Ioc' (hatom a) (hatom b)), hIoc,
    measureReal_sdiff (Set.Iic_subset_Iic.2 hab) measurableSet_Iic,
    ← cdf_eq_real, ← cdf_eq_real, cdf_expMeasure_eq one_pos, cdf_expMeasure_eq one_pos]
  simp only [ha.trans hab, ha, ↓reduceIte]
  ring_nf

/-- **For two numbers $x < y$ fixed in advance, one shown by a fair coin, keeping the shown number
when an independent random threshold $T$ is below it and switching otherwise ends with $y$ with
probability $1/2 + P(x \le T < y)/2$.** Let $(\Omega, P)$ be a probability space, $x < y$ two real
numbers fixed in advance, $C$ a random variable with values true and false, each of probability
$1/2$, and $T$ a real random variable independent of $C$. The coin shows $y$ when $C$ is true and
$x$ otherwise; the player keeps the shown number when $T$ is below it, and switches to the other
number otherwise. Then the player ends with $y$ with probability

$$\frac{1}{2} + \frac{P(x \le T < y)}{2}.$$

Source: in substance, the rule with a random threshold and its probability of success are in T. M.
Cover, *Pick the largest number*, in T. M. Cover and B. Gopinath (eds.), *Open Problems in
Communication and Computation*, Springer (1987). Written here for every law of $T$. -/
theorem threshold_win {C : Ω → Bool} {T : Ω → ℝ} (hC : Measurable C) (hT : Measurable T)
    (hind : IndepFun C T P) (hfair : P.real {ω | C ω = true} = 1 / 2) {x y : ℝ} (hxy : x < y) :
    let shown : Ω → ℝ := fun ω => if C ω then y else x
    let other : Ω → ℝ := fun ω => if C ω then x else y
    P.real {ω | (if T ω < shown ω then shown ω else other ω) = y} =
      1 / 2 + P.real {ω | T ω ∈ Set.Ico x y} / 2 := by
  intro shown other
  -- The player ends with `y` when shown `y` and `T < y`, or shown `x` and `T ≥ x`.
  have hset : {ω | (if T ω < shown ω then shown ω else other ω) = y} =
      {ω | C ω = true ∧ T ω ∈ Set.Iio y} ∪ {ω | C ω = false ∧ T ω ∈ Set.Ici x} := by
    ext ω
    simp only [shown, other, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ici]
    cases C ω <;> by_cases h : T ω < x <;> by_cases h' : T ω < y <;> simp [h, h', hxy.ne] <;>
      linarith
  rw [hset, coin_split hC hT hind hfair measurableSet_Iio measurableSet_Ici]
  -- Every `ω` has `T < y` or `T ≥ x`, and both hold exactly on `[x, y)`.
  have hu := measureReal_union_add_inter (μ := P) (s := {ω | T ω ∈ Set.Iio y})
    (t := {ω | T ω ∈ Set.Ici x}) (hT measurableSet_Ici)
  have hunion : {ω | T ω ∈ Set.Iio y} ∪ {ω | T ω ∈ Set.Ici x} = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_Ici, Set.mem_univ,
      iff_true]
    by_contra h
    push Not at h
    linarith [h.1, h.2]
  have hinter : {ω | T ω ∈ Set.Iio y} ∩ {ω | T ω ∈ Set.Ici x} = {ω | T ω ∈ Set.Ico x y} := by
    ext ω
    simp [and_comm]
  rw [hunion, hinter, probReal_univ] at hu
  linarith

/-- **For two numbers $x < y$ fixed in advance, one shown by a fair coin, and a threshold law that
charges every nonempty open interval, independent of the coin, the threshold rule ends with $y$ with
probability more than $1/2$.** Let $(\Omega, P)$ be a probability space, $x < y$ two real numbers
fixed in advance, $C$ a random variable with values true and false, each of probability $1/2$, and
$T$ a real random variable independent of $C$. The coin shows $y$ when $C$ is true and $x$
otherwise; the player keeps the shown number when $T$ is below it, and switches to the other number
otherwise. Assume that $P(a < T < b) > 0$ for all real numbers $a < b$. Then the player ends with
$y$ with probability more than $1/2$.

Source: T. M. Cover, *Pick the largest number*, in T. M. Cover and B. Gopinath (eds.), *Open
Problems in Communication and Computation*, Springer (1987). -/
theorem threshold_win_gt_half {C : Ω → Bool} {T : Ω → ℝ} (hC : Measurable C) (hT : Measurable T)
    (hind : IndepFun C T P) (hfair : P.real {ω | C ω = true} = 1 / 2)
    (hpos : ∀ a b : ℝ, a < b → 0 < P.real {ω | T ω ∈ Set.Ioo a b}) {x y : ℝ} (hxy : x < y) :
    let shown : Ω → ℝ := fun ω => if C ω then y else x
    let other : Ω → ℝ := fun ω => if C ω then x else y
    1 / 2 < P.real {ω | (if T ω < shown ω then shown ω else other ω) = y} := by
  intro shown other
  rw [threshold_win hC hT hind hfair hxy]
  have hle : P.real {ω | T ω ∈ Set.Ioo x y} ≤ P.real {ω | T ω ∈ Set.Ico x y} :=
    measureReal_mono fun ω h => Set.Ioo_subset_Ico_self h
  linarith [hpos x y hxy]

/-- **For two numbers $x < y$ fixed in advance, one shown by a fair coin, a rule that switches with
probability $s(z) \in [0, 1]$ after seeing $z$, by a uniform variable independent of the coin, ends
with $y$ with probability $1/2 + (s(x) - s(y))/2$, and for every $\varepsilon > 0$ some pair
$x < y$, chosen after the rule is known, brings the probability below $1/2 + \varepsilon$.** Let
$(\Omega, P)$ be a probability space, $C$ a random variable with values true and false, each of
probability $1/2$, and $U$ a real random variable independent of $C$ with $P(U < a) = a$ for every
$a \in [0, 1]$. Let $s : \mathbb{R} \to [0, 1]$ be any function, with no measurability required. For
two real numbers $x < y$, the coin shows $y$ when $C$ is true and $x$ otherwise; shown $z$, the
player switches to the other number when $U < s(z)$, and keeps $z$ otherwise. Then

1. for all $x < y$ the player ends with $y$ with probability $1/2 + (s(x) - s(y))/2$;
2. for every $\varepsilon > 0$ there are $x < y$ for which the probability is less than
   $1/2 + \varepsilon$.

Source: derived here. -/
theorem switching_rule_win {C : Ω → Bool} {U : Ω → ℝ} (hC : Measurable C) (hU : Measurable U)
    (hind : IndepFun C U P) (hfair : P.real {ω | C ω = true} = 1 / 2)
    (hunif : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → P.real {ω | U ω < a} = a)
    (s : ℝ → ℝ) (hs0 : ∀ z, 0 ≤ s z) (hs1 : ∀ z, s z ≤ 1) :
    let shown : ℝ → ℝ → Ω → ℝ := fun x y ω => if C ω then y else x
    let other : ℝ → ℝ → Ω → ℝ := fun x y ω => if C ω then x else y
    let win : ℝ → ℝ → ℝ := fun x y =>
      P.real {ω | (if U ω < s (shown x y ω) then other x y ω else shown x y ω) = y}
    (∀ x y : ℝ, x < y → win x y = 1 / 2 + (s x - s y) / 2) ∧
      ∀ ε : ℝ, 0 < ε → ∃ x y : ℝ, x < y ∧ win x y < 1 / 2 + ε := by
  intro shown other win
  have hwin : ∀ x y : ℝ, x < y → win x y = 1 / 2 + (s x - s y) / 2 := by
    intro x y hxy
    -- Shown `y`, the player keeps it when `U ≥ s y`; shown `x`, the player switches when
    -- `U < s x`.
    have hset : {ω | (if U ω < s (shown x y ω) then other x y ω else shown x y ω) = y} =
        {ω | C ω = true ∧ U ω ∈ Set.Ici (s y)} ∪ {ω | C ω = false ∧ U ω ∈ Set.Iio (s x)} := by
      ext ω
      simp only [shown, other, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ici]
      cases C ω <;> by_cases h : U ω < s x <;> by_cases h' : U ω < s y <;>
        simp [h, h', hxy.ne] <;> linarith
    have hge : P.real {ω | U ω ∈ Set.Ici (s y)} = 1 - s y := by
      have hm : MeasurableSet {ω | U ω < s y} := measurableSet_lt hU measurable_const
      have hc := probReal_compl_eq_one_sub (μ := P) hm
      have hcompl : {ω | U ω < s y}ᶜ = {ω | U ω ∈ Set.Ici (s y)} := by
        ext ω
        simp
      rw [hcompl, hunif (s y) (hs0 y) (hs1 y)] at hc
      exact hc
    change P.real {ω | (if U ω < s (shown x y ω) then other x y ω else shown x y ω) = y} = _
    rw [hset, coin_split hC hU hind hfair measurableSet_Ici measurableSet_Iio, hge]
    simp only [Set.mem_Iio]
    rw [hunif (s x) (hs0 x) (hs1 x)]
    ring
  refine ⟨hwin, fun ε hε => ?_⟩
  -- If every pair gave at least `1/2 + ε`, the rule would fall by `2ε` from each integer to the
  -- next, which no rule with values in `[0, 1]` can do for ever.
  by_contra hall
  push Not at hall
  have hstep : ∀ n : ℕ, 2 * ε ≤ s n - s (n + 1) := fun n => by
    have h := hall n (n + 1) (by linarith)
    rw [hwin n (n + 1) (by linarith)] at h
    linarith
  have hsum : ∀ n : ℕ, 2 * ε * n ≤ s 0 - s n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hstep n
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * ε))
  have h1 := hsum N
  have h2 : 1 < 2 * ε * N := by
    rw [div_lt_iff₀ (by linarith)] at hN
    linarith
  linarith [hs0 (N : ℝ), hs1 (0 : ℝ)]

/-- **For the amounts $a$ and $2a$, with the smaller amount $a > 0$, one shown by a fair coin, and
an exponential threshold of mean $1$ independent of the coin, the threshold rule ends with $2a$ with
probability $1/2 + (e^{-a} - e^{-2a})/2$, at most $5/8$, with equality exactly when $a = \log 2$.**
Let $(\Omega, P)$ be a probability space, $a > 0$, $C$ a random variable with values true and false,
each of probability $1/2$, and $T$ a random variable independent of $C$ with the exponential law of
rate $1$. The coin shows $2a$ when $C$ is true and $a$ otherwise; the player keeps the shown amount
when $T$ is below it, and switches to the other amount otherwise. Then the player ends with $2a$
with a probability $W$ such that

1. $W = 1/2 + (e^{-a} - e^{-2a})/2$;
2. $W \le 5/8$;
3. $W = 5/8$ if and only if $a = \log 2$.

Source: derived here. -/
theorem exponential_threshold_envelopes {C : Ω → Bool} {T : Ω → ℝ} (hC : Measurable C)
    (hT : Measurable T) (hind : IndepFun C T P) (hfair : P.real {ω | C ω = true} = 1 / 2)
    (hexp : P.map T = expMeasure 1) {a : ℝ} (ha : 0 < a) :
    let shown : Ω → ℝ := fun ω => if C ω then 2 * a else a
    let other : Ω → ℝ := fun ω => if C ω then a else 2 * a
    let win := P.real {ω | (if T ω < shown ω then shown ω else other ω) = 2 * a}
    win = 1 / 2 + (Real.exp (-a) - Real.exp (-(2 * a))) / 2 ∧ win ≤ 5 / 8 ∧
      (win = 5 / 8 ↔ a = Real.log 2) := by
  intro shown other win
  have hval : win = 1 / 2 + (Real.exp (-a) - Real.exp (-(2 * a))) / 2 := by
    change P.real {ω | (if T ω < shown ω then shown ω else other ω) = 2 * a} = _
    rw [threshold_win hC hT hind hfair (by linarith : a < 2 * a)]
    have hmap := map_measureReal_apply hT (measurableSet_Ico (a := a) (b := 2 * a)) (μ := P)
    rw [hexp] at hmap
    rw [show P.real {ω | T ω ∈ Set.Ico a (2 * a)} = (expMeasure 1).real (Set.Ico a (2 * a))
      from hmap.symm, expMeasure_Ico ha.le (by linarith)]
  -- With `u = e^{-a}`, the gain is `u - u²`, at most `1/4`, with equality exactly at `u = 1/2`.
  set u := Real.exp (-a) with hu
  have hu2 : Real.exp (-(2 * a)) = u ^ 2 := by
    rw [hu, sq, ← Real.exp_add]
    ring_nf
  have hval' : win = 1 / 2 + (u - u ^ 2) / 2 := by rw [hval, hu2]
  refine ⟨hval, by rw [hval']; nlinarith [sq_nonneg (u - 1 / 2)], ?_⟩
  rw [hval']
  constructor
  · intro h
    have hhalf : u = 1 / 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have hlog := congrArg Real.log hhalf
    rw [hu, Real.log_exp, one_div, Real.log_inv] at hlog
    linarith
  · intro h
    have hhalf : u = 1 / 2 := by
      rw [hu, h, Real.exp_neg, Real.exp_log two_pos]
      norm_num
    rw [hhalf]
    norm_num

end MathlibExt.Probability.LargerOfTwoNumbers
