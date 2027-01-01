/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Circular evaluation rejects a fixed position for two or more options

A question has $c \ge 1$ options, one of them right, and is asked in the $c$ cyclic orders of its
options: in the order $r$, the position $p$ shows the option $p + r$, so that the right option $o$
sits at the position $o - r$. Positions, options and orders are the elements of `Fin c`, added
modulo $c$. Circular evaluation counts the question as passed only if the right option is chosen in
all $c$ orders. A rule that picks the same position in every order is right in exactly one order,
and for $c \ge 2$ it never passes; a rule that picks the same option in every order passes exactly
when that option is right. When the answers in the $c$ orders are independent, with chance $\pi_r$
of the right option in the order $r$, the question passes with probability
$\prod_r \pi_r \le (\sum_r \pi_r / c)^c$, with equality exactly when all the $\pi_r$ are equal. A
model that knows the answer with probability $\kappa$, and then chooses it in every order, and
otherwise guesses, choosing its position in each order with the same law $g$, independently of the
other orders, passes with probability $\kappa + (1 - \kappa) \prod_p g(p)$, which lies between
$\kappa$ and $\kappa + (1 - \kappa) c^{-c}$, while its accuracy averaged over the orders is
$\kappa + (1 - \kappa)/c$.

**Setting.** A table $f$ gives the position $f(r)$ chosen in each order $r$; a randomized rule is a
law $w$ on the tables, and the answers in the $c$ orders are independent when
$w(f) = \prod_r g(r, f(r))$ for laws $g(r, \cdot)$ on the positions.

* `accuracy`, `circularScore`: for a law $w$ on the tables, the probability of the right option in
  one order and in all $c$ orders.
* `knowOrGuess`: the law of the answers of a model that knows the answer with probability $\kappa$
  and otherwise guesses with the law $g$ on the positions, independently in each order.
* `card_right_const_position`: the same position in every order is right in exactly one order, and
  for $c \ge 2$ not in all of them.
* `card_right_const_option`: the same option $q$ in every order is right in all $c$ orders when
  $q = o$ and in none otherwise.
* `circularScore_pi`, `accuracy_pi`, `circularScore_pi_le`: with independent answers in the $c$
  orders, the circular score is the product of the accuracies in the $c$ orders, at most the $c$-th
  power of their mean, with equality exactly when they are equal.
* `circularScore_guess`: guessing independently in each order with the same law $g$ on the positions
  passes with probability $\prod_p g(p) \le c^{-c}$, and $0$ if some position is never chosen; the
  accuracy averaged over the orders is $1/c$.
* `knowOrGuess_spec`, `benchmark_bounds`: knowing, or guessing independently in each order with the
  same law $g$, passes with probability $\kappa + (1 - \kappa) \prod_p g(p)$; on a weighted
  benchmark with mean probability $K$ of knowing, the circular score lies between $K$ and
  $K + (1 - K) c^{-c}$, and the accuracy averaged over the orders is $K + (1 - K)/c$.

**Reading.** With $c = 4$ options, a rule that picks the first position in every order is right in
one order out of $4$ but never passes, and uniform guessing, independent in the $4$ orders, is right
with probability $1/4$ in each order but passes with probability $1/256$. A model right with
probability $0.9$ in each order, independently, passes with probability $0.9^4 = 0.6561$, while a
model right in every order on $90\%$ of the questions passes on $90\%$ of them. A model that knows
half of the answers and otherwise guesses uniformly and independently in each order has accuracy
$5/8$ in each order and passes with probability $257/512$.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.Measurement.CircularEvaluation

open Finset

variable {c : ℕ} [NeZero c]

/-- **Accuracy in one order.** For $c \ge 1$ options, the right option $o$, a weight $w$ on the
tables $f$, where $f(r)$ is the position chosen in the order $r$, and an order $r$, the sum of
$w(f)$ over the tables with $f(r) + r = o$, those that choose the right option in the order $r$. For
a law $w$ on the tables, this is the probability that the answer in the order $r$ is right.

Source: introduced here, as notation. -/
noncomputable def accuracy (o : Fin c) (w : (Fin c → Fin c) → ℝ) (r : Fin c) : ℝ :=
  ∑ f, w f * if f r + r = o then 1 else 0

/-- **Circular score.** For $c \ge 1$ options, the right option $o$ and a weight $w$ on the tables
$f$, where $f(r)$ is the position chosen in the order $r$, the sum of $w(f)$ over the tables with
$f(r) + r = o$ for every order $r$, those that choose the right option in all $c$ orders. For a law
$w$ on the tables, this is the probability that the question passes circular evaluation.

Source: in substance, the circular evaluation of Y. Liu, H. Duan et al., *MMBench: Is your
multi-modal model an all-around player?*, ECCV 2024; written here for a weight on the tables. -/
noncomputable def circularScore (o : Fin c) (w : (Fin c → Fin c) → ℝ) : ℝ :=
  ∑ f, w f * if ∀ r, f r + r = o then 1 else 0

/-- **Knowing or guessing.** For $c \ge 1$ options, the right option $o$, a real $\kappa$ and
weights $g$ on the positions, the weight
$\kappa [f = (r \mapsto o - r)] + (1 - \kappa) \prod_r g(f(r))$ on the tables $f$, where $[\cdot]$
is $1$ or $0$. For $\kappa \in [0, 1]$ and a law $g$, this is the law of the answers of a model that
knows the answer with probability $\kappa$, and then chooses the right option in every order, and
otherwise guesses, choosing its position in each order with the law $g$, independently of the other
orders.

Source: introduced here, as notation. -/
noncomputable def knowOrGuess (o : Fin c) (κ : ℝ) (g : Fin c → ℝ) : (Fin c → Fin c) → ℝ :=
  fun f => κ * (if f = fun r => o - r then 1 else 0) + (1 - κ) * ∏ r, g (f r)

/-- **A rule that picks the same position in every order is right in exactly one of the $c$ orders,
and for $c \ge 2$ not in all of them.** For $c \ge 1$ options, the right option $o$ and a position
$p$, the rule that chooses the position $p$ in every order shows the option $p + r$ in the order
$r$; exactly one order $r$ has $p + r = o$. For $c \ge 2$ the rule is therefore not right in all $c$
orders, and it never passes circular evaluation.

Source: derived here. -/
theorem card_right_const_position (o p : Fin c) :
    #{r : Fin c | p + r = o} = 1 ∧ (2 ≤ c → ¬ ∀ r : Fin c, p + r = o) := by
  have hset : ({r | p + r = o} : Finset (Fin c)) = {o - p} := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      rw [← h]
      abel
    · rintro rfl
      abel
  have h1 : #{r : Fin c | p + r = o} = 1 := by
    rw [hset, card_singleton]
  refine ⟨h1, fun hc hall => ?_⟩
  have hc' : #{r : Fin c | p + r = o} = c := by
    rw [filter_true_of_mem (fun r _ => hall r), card_univ, Fintype.card_fin]
  omega

/-- **A rule that picks the same option in every order is right in all $c$ orders or in none.** For
$c \ge 1$ options, the right option $o$ and an option $q$, the rule that chooses the position
$q - r$ in the order $r$ shows the option $q$ in every order. It is right in the $c$ orders when
$q = o$ and in none when $q \ne o$, and it is right in all orders exactly when $q = o$.

Source: derived here. -/
theorem card_right_const_option (o q : Fin c) :
    #{r : Fin c | (q - r) + r = o} = (if q = o then c else 0) ∧
      ((∀ r : Fin c, (q - r) + r = o) ↔ q = o) := by
  refine ⟨?_, ?_⟩
  · simp only [sub_add_cancel]
    by_cases h : q = o
    · simp [h]
    · simp [h]
  · simp only [sub_add_cancel]
    exact ⟨fun h => h 0, fun h _ => h⟩

/-- **With independent answers in the $c$ orders, the circular score is the product of the weights
of the right positions.** For $c \ge 1$ options, the right option $o$ and weights $g(r, p)$ on the
positions $p$ for each order $r$, the circular score of the product weight
$w(f) = \prod_r g(r, f(r))$ is $\prod_r g(r, o - r)$, where $o - r$ is the position of the right
option in the order $r$. When every $g(r, \cdot)$ is a law, the product weight is the law of answers
drawn independently in the $c$ orders, with the law $g(r, \cdot)$ in the order $r$.

Source: derived here. -/
theorem circularScore_pi (o : Fin c) (g : Fin c → Fin c → ℝ) :
    circularScore o (fun f => ∏ r, g r (f r)) = ∏ r, g r (o - r) := by
  unfold circularScore
  rw [sum_eq_single (fun r => o - r)]
  · simp
  · intro f _ hf
    have hn : ¬ ∀ r, f r + r = o := by
      intro hall
      exact hf (funext fun r => eq_sub_of_add_eq (hall r))
    simp [hn]
  · intro h
    exact absurd (mem_univ _) h

/-- **With independent answers in the $c$ orders, the accuracy in one order is the weight of the
right position in that order.** For $c \ge 1$ options, the right option $o$ and weights $g(r, p)$ on
the positions $p$ with $\sum_p g(r, p) = 1$ for each order $r$, the accuracy in the order $r$ of the
product weight $w(f) = \prod_{r'} g(r', f(r'))$ is $g(r, o - r)$.

Source: derived here. -/
theorem accuracy_pi (o : Fin c) (g : Fin c → Fin c → ℝ) (hg : ∀ r, ∑ p, g r p = 1) (r : Fin c) :
    accuracy o (fun f => ∏ r', g r' (f r')) r = g r (o - r) := by
  unfold accuracy
  set G : Fin c → Fin c → ℝ := fun r' p =>
    if r' = r then (if p + r = o then g r p else 0) else g r' p with hG
  have key : ∀ f : Fin c → Fin c,
      (∏ r', g r' (f r')) * (if f r + r = o then 1 else 0) = ∏ r', G r' (f r') := by
    intro f
    rw [← mul_prod_erase univ (fun r' => G r' (f r')) (mem_univ r),
      ← mul_prod_erase univ (fun r' => g r' (f r')) (mem_univ r)]
    have hrest : ∏ r' ∈ univ.erase r, G r' (f r') = ∏ r' ∈ univ.erase r, g r' (f r') :=
      prod_congr rfl fun r' hr' => by simp [hG, ne_of_mem_erase hr']
    rw [hrest]
    by_cases h : f r + r = o <;> simp [hG, h]
  simp_rw [key]
  rw [← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ r)]
  have h1 : ∑ p, G r p = g r (o - r) := by
    simp only [hG, ↓reduceIte]
    simp_rw [← eq_sub_iff_add_eq]
    simp
  have h2 : ∏ r' ∈ univ.erase r, ∑ p, G r' p = 1 :=
    prod_eq_one fun r' hr' => by simp [hG, ne_of_mem_erase hr', hg]
  rw [h1, h2, mul_one]

-- AM–GM for `c` nonnegative numbers, with its equality case, from the weighted Mathlib lemmas.
private theorem prod_le_mean_pow (z : Fin c → ℝ) (hz : ∀ r, 0 ≤ z r) :
    ∏ r, z r ≤ ((∑ r, z r) / c) ^ c ∧
      (∏ r, z r = ((∑ r, z r) / c) ^ c ↔ ∀ r r', z r = z r') := by
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne c)
  have hc0 : c ≠ 0 := NeZero.ne c
  have hw : ∀ r ∈ (univ : Finset (Fin c)), (0 : ℝ) ≤ (fun _ => (c : ℝ)⁻¹) r :=
    fun _ _ => inv_nonneg.2 (Nat.cast_nonneg c)
  have hw' : ∑ r ∈ (univ : Finset (Fin c)), (fun _ => (c : ℝ)⁻¹) r = 1 := by
    simp [hc]
  have hz' : ∀ r ∈ (univ : Finset (Fin c)), 0 ≤ z r := fun r _ => hz r
  have hP : 0 ≤ ∏ r, z r := prod_nonneg fun r _ => hz r
  have hroot : ∏ r, z r ^ ((c : ℝ)⁻¹) = (∏ r, z r) ^ ((c : ℝ)⁻¹) :=
    Real.finsetProd_rpow univ z hz' _
  have hmean : ∑ r, (c : ℝ)⁻¹ * z r = (∑ r, z r) / c := by
    rw [← mul_sum, inv_mul_eq_div]
  have hamgm := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (c : ℝ)⁻¹) z hw hw' hz'
  simp only [hroot, hmean] at hamgm
  have hpow : ((∏ r, z r) ^ ((c : ℝ)⁻¹)) ^ c = ∏ r, z r := Real.rpow_inv_natCast_pow hP hc0
  have hroot0 : 0 ≤ (∏ r, z r) ^ ((c : ℝ)⁻¹) := Real.rpow_nonneg hP _
  have hM0 : 0 ≤ (∑ r, z r) / c := div_nonneg (sum_nonneg fun r _ => hz r) (Nat.cast_nonneg c)
  refine ⟨?_, ?_⟩
  · calc ∏ r, z r = ((∏ r, z r) ^ ((c : ℝ)⁻¹)) ^ c := hpow.symm
      _ ≤ ((∑ r, z r) / c) ^ c := pow_le_pow_left₀ hroot0 hamgm c
  · have heq := Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg univ
      (fun _ => (c : ℝ)⁻¹) z hw hw' hz'
    simp only [hroot, hmean] at heq
    have hne : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero hc
    constructor
    · intro h r r'
      have h' : ((∏ r, z r) ^ ((c : ℝ)⁻¹)) ^ c = ((∑ r, z r) / c) ^ c := by rw [hpow]; exact h
      have := (pow_left_inj₀ hroot0 hM0 hc0).1 h'
      exact heq.1 this r (mem_univ r) hne r' (mem_univ r') hne
    · intro h
      have hroot' := heq.2 fun j _ _ k _ _ => h j k
      rw [← hpow, hroot']

/-- **With independent answers in the $c$ orders, the circular score is at most the $c$-th power of
the mean accuracy, with equality exactly when the accuracies in the $c$ orders are equal.** For
$c \ge 1$ options, the right option $o$ and laws $g(r, \cdot)$ on the positions, one for each order
$r$, let $a_r$ be the accuracy in the order $r$ of the law $w(f) = \prod_r g(r, f(r))$ of answers
drawn independently in the $c$ orders. Its circular score is at most $(\sum_r a_r / c)^c$, and equal
to it exactly when $a_r = a_{r'}$ for all orders $r$ and $r'$.

Source: derived here, from the weighted inequality of arithmetic and geometric means of Mathlib and
its case of equality. -/
theorem circularScore_pi_le (o : Fin c) (g : Fin c → Fin c → ℝ) (hg0 : ∀ r p, 0 ≤ g r p)
    (hg1 : ∀ r, ∑ p, g r p = 1) :
    circularScore o (fun f => ∏ r, g r (f r)) ≤
        ((∑ r, accuracy o (fun f => ∏ r', g r' (f r')) r) / c) ^ c ∧
      (circularScore o (fun f => ∏ r, g r (f r)) =
          ((∑ r, accuracy o (fun f => ∏ r', g r' (f r')) r) / c) ^ c ↔
        ∀ r r', accuracy o (fun f => ∏ r'', g r'' (f r'')) r =
          accuracy o (fun f => ∏ r'', g r'' (f r'')) r') := by
  have hacc : ∀ r, accuracy o (fun f => ∏ r', g r' (f r')) r = g r (o - r) :=
    fun r => accuracy_pi o g hg1 r
  simp only [hacc, circularScore_pi]
  exact prod_le_mean_pow (fun r => g r (o - r)) fun r => hg0 r _

/-- **Guessing with the same law on the positions, independently in each order, passes with
probability $\prod_p g(p) \le c^{-c}$, and $0$ if some position is never chosen, while the accuracy
averaged over the orders is $1/c$.** For $c \ge 1$ options, the right option $o$ and a law $g$ on
the positions, let the position in each order be chosen with the law $g$, independently of the other
orders. Then the circular score is $\prod_p g(p)$, which is at most $(1/c)^c$ and is $0$ when
$g(p) = 0$ for some position $p$, and the mean over the $c$ orders of the accuracy is $1/c$.

Source: derived here. -/
theorem circularScore_guess (o : Fin c) (g : Fin c → ℝ) (hg0 : ∀ p, 0 ≤ g p)
    (hg1 : ∑ p, g p = 1) :
    circularScore o (fun f => ∏ r, g (f r)) = ∏ p, g p ∧ ∏ p, g p ≤ (1 / c : ℝ) ^ c ∧
      ((∃ p, g p = 0) → ∏ p, g p = 0) ∧
      (∑ r, accuracy o (fun f => ∏ r', g (f r')) r) / c = 1 / c := by
  have hperm : ∏ r, g (o - r) = ∏ p, g p :=
    Fintype.prod_equiv (Equiv.subLeft o) _ _ fun r => rfl
  have hsum : ∑ r, g (o - r) = ∑ p, g p :=
    Fintype.sum_equiv (Equiv.subLeft o) _ _ fun r => rfl
  have hscore : circularScore o (fun f => ∏ r, g (f r)) = ∏ p, g p := by
    rw [← hperm]
    exact circularScore_pi o (fun _ => g)
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne c)
  refine ⟨hscore, ?_, fun ⟨p, hp⟩ => prod_eq_zero (mem_univ p) hp, ?_⟩
  · have h := (prod_le_mean_pow g hg0).1
    rwa [hg1] at h
  · have hacc : ∀ r, accuracy o (fun f => ∏ r', g (f r')) r = g (o - r) :=
      fun r => accuracy_pi o (fun _ => g) (fun _ => hg1) r
    simp only [hacc, hsum, hg1]

-- The circular score and the accuracy are linear in the weight on the tables.
omit [NeZero c] in
private theorem circularScore_mix (o : Fin c) (κ : ℝ) (v w : (Fin c → Fin c) → ℝ) :
    circularScore o (fun f => κ * v f + (1 - κ) * w f) =
      κ * circularScore o v + (1 - κ) * circularScore o w := by
  simp only [circularScore, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]

omit [NeZero c] in
private theorem accuracy_mix (o : Fin c) (κ : ℝ) (v w : (Fin c → Fin c) → ℝ) (r : Fin c) :
    accuracy o (fun f => κ * v f + (1 - κ) * w f) r =
      κ * accuracy o v r + (1 - κ) * accuracy o w r := by
  simp only [accuracy, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]

/-- **A model that knows the answer with probability $\kappa$ and otherwise guesses with the law $g$
passes circular evaluation with probability $\kappa + (1 - \kappa) \prod_p g(p)$, and is right in
the order $r$ with probability $\kappa + (1 - \kappa) g(o - r)$.** For $c \ge 1$ options, the right
option $o$, a real $\kappa$ and weights $g$ on the positions with $\sum_p g(p) = 1$, the
knowing-or-guessing weight has the circular score $\kappa + (1 - \kappa) \prod_p g(p)$ and the
accuracy $\kappa + (1 - \kappa) g(o - r)$ in the order $r$; for $\kappa \in [0, 1]$ and a law $g$
these are probabilities.

Source: derived here. -/
theorem knowOrGuess_spec (o : Fin c) (κ : ℝ) (g : Fin c → ℝ) (hg1 : ∑ p, g p = 1) :
    circularScore o (knowOrGuess o κ g) = κ + (1 - κ) * ∏ p, g p ∧
      ∀ r, accuracy o (knowOrGuess o κ g) r = κ + (1 - κ) * g (o - r) := by
  have hperm : ∏ r, g (o - r) = ∏ p, g p :=
    Fintype.prod_equiv (Equiv.subLeft o) _ _ fun r => rfl
  have hd : circularScore o (fun f => if f = fun r => o - r then 1 else 0) = 1 := by
    unfold circularScore
    rw [sum_eq_single (fun r => o - r)]
    · simp
    · intro f _ hf
      simp [hf]
    · intro h
      exact absurd (mem_univ _) h
  have hda : ∀ r, accuracy o (fun f => if f = fun r => o - r then 1 else 0) r = 1 := by
    intro r
    unfold accuracy
    rw [sum_eq_single (fun r => o - r)]
    · simp
    · intro f _ hf
      simp [hf]
    · intro h
      exact absurd (mem_univ _) h
  refine ⟨?_, fun r => ?_⟩
  · unfold knowOrGuess
    rw [circularScore_mix, hd, circularScore_pi o (fun _ => g), hperm, mul_one]
  · unfold knowOrGuess
    rw [accuracy_mix, hda, accuracy_pi o (fun _ => g) (fun _ => hg1) r, mul_one]

/-- **On a weighted benchmark, models that know each answer with weight $\kappa(q) \le 1$ and
otherwise guess have a circular score between $K$ and $K + (1 - K) c^{-c}$ and an accuracy averaged
over the orders of $K + (1 - K)/c$, where $K$ is the weighted mean of the $\kappa(q)$.** For
$c \ge 1$ options, a finite set of questions $q$ with weights $\omega(q) \ge 0$ of sum $1$, and for
each question its right option $o(q)$, a real $\kappa(q) \le 1$ and a law $g(q)$ on the positions,
let $K = \sum_q \omega(q) \kappa(q)$. Then $K \le \sum_q \omega(q) s(q) \le K + (1 - K) (1/c)^c$,
where $s(q)$ is the circular score of the knowing-or-guessing weight of the question $q$, and the
weighted sum over the questions of the accuracy averaged over the $c$ orders is $K + (1 - K)/c$. For
$\kappa(q) \in [0, 1]$, the model of the question $q$ knows the answer with probability $\kappa(q)$.

Source: derived here. -/
theorem benchmark_bounds {Q : Type*} [Fintype Q] (ω : Q → ℝ) (hω0 : ∀ q, 0 ≤ ω q)
    (hω1 : ∑ q, ω q = 1) (o : Q → Fin c) (κ : Q → ℝ) (hκ1 : ∀ q, κ q ≤ 1)
    (g : Q → Fin c → ℝ) (hg0 : ∀ q p, 0 ≤ g q p) (hg1 : ∀ q, ∑ p, g q p = 1) :
    (∑ q, ω q * κ q) ≤ ∑ q, ω q * circularScore (o q) (knowOrGuess (o q) (κ q) (g q)) ∧
      ∑ q, ω q * circularScore (o q) (knowOrGuess (o q) (κ q) (g q)) ≤
        (∑ q, ω q * κ q) + (1 - ∑ q, ω q * κ q) * (1 / c : ℝ) ^ c ∧
      ∑ q, ω q * ((∑ r, accuracy (o q) (knowOrGuess (o q) (κ q) (g q)) r) / c) =
        (∑ q, ω q * κ q) + (1 - ∑ q, ω q * κ q) / c := by
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne c)
  have hsum : ∀ q, ∑ r, g q (o q - r) = 1 := fun q => by
    rw [Fintype.sum_equiv (Equiv.subLeft (o q)) (fun r => g q (o q - r)) (g q) fun r => rfl]
    exact hg1 q
  have hscore : ∀ q, circularScore (o q) (knowOrGuess (o q) (κ q) (g q)) =
      κ q + (1 - κ q) * ∏ p, g q p := fun q => (knowOrGuess_spec (o q) (κ q) (g q) (hg1 q)).1
  have hG0 : ∀ q, 0 ≤ ∏ p, g q p := fun q => prod_nonneg fun p _ => hg0 q p
  have hG1 : ∀ q, ∏ p, g q p ≤ (1 / c : ℝ) ^ c := fun q =>
    (circularScore_guess (o q) (g q) (hg0 q) (hg1 q)).2.1
  have hK : ∑ q, ω q * (1 - κ q) = 1 - ∑ q, ω q * κ q := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hω1]
  simp only [hscore]
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ q, ω q * κ q ≤ ω q * (κ q + (1 - κ q) * ∏ p, g q p) := fun q =>
      mul_le_mul_of_nonneg_left (by nlinarith [hG0 q, hκ1 q]) (hω0 q)
    exact sum_le_sum fun q _ => this q
  · have : ∀ q, ω q * (κ q + (1 - κ q) * ∏ p, g q p) ≤
        ω q * κ q + ω q * (1 - κ q) * (1 / c : ℝ) ^ c := fun q => by
      have h1 : (1 - κ q) * ∏ p, g q p ≤ (1 - κ q) * (1 / c : ℝ) ^ c :=
        mul_le_mul_of_nonneg_left (hG1 q) (by linarith [hκ1 q])
      nlinarith [hω0 q]
    calc ∑ q, ω q * (κ q + (1 - κ q) * ∏ p, g q p)
        ≤ ∑ q, (ω q * κ q + ω q * (1 - κ q) * (1 / c : ℝ) ^ c) := sum_le_sum fun q _ => this q
      _ = (∑ q, ω q * κ q) + (1 - ∑ q, ω q * κ q) * (1 / c : ℝ) ^ c := by
        rw [sum_add_distrib, ← sum_mul, hK]
  · have hacc : ∀ q, (∑ r, accuracy (o q) (knowOrGuess (o q) (κ q) (g q)) r) / c =
        κ q + (1 - κ q) / c := fun q => by
      simp only [(knowOrGuess_spec (o q) (κ q) (g q) (hg1 q)).2, sum_add_distrib, ← mul_sum,
        hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    simp only [hacc, mul_add, sum_add_distrib, mul_div_assoc', ← sum_div, hK]

end MathlibExt.Probability.Statistics.Measurement.CircularEvaluation
