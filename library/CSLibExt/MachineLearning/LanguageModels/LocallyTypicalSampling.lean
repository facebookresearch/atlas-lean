/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.Probability.FiniteProbability

/-!
# Locally typical sampling can drop the most likely token

A language model gives the next token a law $p$ on a finite set of tokens. The surprisal of a token
$v$ is $-\log_2 p(v)$, the entropy $H$ of $p$ is its mean surprisal, in bits, and the distance of
$v$ is $|{-\log_2 p(v)} - H|$. Locally typical sampling at mass $\tau$ samples among the tokens it
keeps, and it keeps a token $v$ of positive probability when the tokens strictly closer than $v$
have total probability below $\tau$, so that tokens at the same distance are kept together. For a
law with one token of probability $a < 1/2$ and every other token of probability $b$, $0 < b < a$,
it keeps the most likely token if and only if $\tau > 1 - a$, and every other token if and only if
$\tau > 0$.

* `not_isKept_top_of_lt_half`: for one token of probability $a < 1/2$ and every other token of
  probability $b$, $0 < b < a$, at mass $0 < \tau \le 1 - a$ the most likely token is not kept and
  every other token is.
* `isKept_two_level`: for one token of probability $a$ and every other token of probability $b$,
  $0 < b < a$, and every real $\tau$: for $a < 1/2$ the most likely token is kept if and only if
  $\tau > 1 - a$ and every other token if and only if $\tau > 0$; for $a > 1/2$ the most likely
  token is kept if and only if $\tau > 0$ and every other token if and only if $\tau > a$; for
  $a = 1/2$ every token is kept if and only if $\tau > 0$. For $\tau \le 0$ no token is kept.
* `typicalDistance_two_level`: for one token of probability $a$ and every other token of probability
  $b$, $0 < b < a$, the distance of the most likely token is $(1 - a) \log_2(a/b)$ and that of every
  other token is $a \log_2(a/b)$.
* `typicalDistance`, `IsKept`: the distance of a token and the rule of locally typical sampling at
  mass $\tau$, with the entropy `shannonEntropy` and the surprisal `surprisal` in bits.
* `le_sum_isKept`, `isKept_of_le`: for every law and $\tau \le 1$, the kept tokens have total
  probability at least $\tau$, and every token of positive probability at most as far as a kept
  token is kept.

**Reading.** For one token of probability $0.45$ and $55$ tokens of probability $0.01$, locally
typical sampling at mass $\tau = 1/2$ does not keep the token of probability $0.45$, $45$ times as
likely as any other, and keeps the $55$ others (test).

## References

* C. Meister, T. Pimentel, G. Wiher and R. Cotterell, *Locally Typical Sampling*, Transactions of
  the Association for Computational Linguistics 11, 2023.
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.TypicalSampling

open Finset InformationTheory

variable {V : Type*} [Fintype V]

/-- **The distance of a token to the entropy of its law.** For a law $p$ on a finite set of tokens,
the distance of a token $v$ is $|s(v) - H(p)|$, where $s(v) = -\log_2 p(v)$ is its surprisal and
$H(p)$ the entropy of $p$ in bits, both in bits. For a token of probability $0$, the surprisal is
$\infty$ and its real value is $0$ by Lean's convention, so that the distance is $H(p)$; the rule of
the kept tokens asks for a positive probability.

Source: the distance of C. Meister, T. Pimentel, G. Wiher and R. Cotterell, *Locally Typical
Sampling*, Transactions of the Association for Computational Linguistics 11, 2023; written here with
entropy and surprisal in bits. -/
noncomputable def typicalDistance (p : PMF V) (v : V) : ℝ :=
  |(surprisal (p v)).toReal - shannonEntropy p|

/-- **The tokens kept by locally typical sampling at mass $\tau$.** For a law $p$ on a finite set of
tokens and a real $\tau$, a token $v$ is kept when $p(v) > 0$ and the tokens strictly closer to the
entropy than $v$ have total probability below $\tau$. Tokens at the same distance are kept together.

Source: the rule of C. Meister, T. Pimentel, G. Wiher and R. Cotterell, *Locally Typical Sampling*,
Transactions of the Association for Computational Linguistics 11, 2023, which keeps the tokens
closest to the entropy until their probability reaches $\tau$; written here with ties kept together.
-/
def IsKept (p : PMF V) (τ : ℝ) (v : V) : Prop :=
  p v ≠ 0 ∧ ∑ w with typicalDistance p w < typicalDistance p v, (p w).toReal < τ

/-- **Whether a token is kept is decidable.** For a law $p$ and a real $\tau$, membership in the
kept tokens is decided by the decidable comparisons of reals and of probabilities.

Source: introduced here, as notation. -/
noncomputable instance (p : PMF V) (τ : ℝ) : DecidablePred (IsKept p τ) := fun v => by
  unfold IsKept
  infer_instance

-- a token at most as far as another has at most the mass of strictly closer tokens of the other
private theorem closer_mass_mono (p : PMF V) {v w : V}
    (hle : typicalDistance p w ≤ typicalDistance p v) :
    ∑ x with typicalDistance p x < typicalDistance p w, (p x).toReal ≤
      ∑ x with typicalDistance p x < typicalDistance p v, (p x).toReal := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ENNReal.toReal_nonneg
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact lt_of_lt_of_le hx hle

/-- **For every law, a token of positive probability at most as far from the entropy as a kept token
is kept.** For a law $p$ on a finite set of tokens and a real $\tau$, if $v$ is kept, $p(w) > 0$ and
the distance of $w$ is at most that of $v$, then $w$ is kept.

Source: derived here. -/
theorem isKept_of_le (p : PMF V) {τ : ℝ} {v w : V} (hv : IsKept p τ v) (hw : p w ≠ 0)
    (hle : typicalDistance p w ≤ typicalDistance p v) : IsKept p τ w :=
  ⟨hw, lt_of_le_of_lt (closer_mass_mono p hle) hv.2⟩

/-- **For every law and $\tau \le 1$, the kept tokens have total probability at least $\tau$.** For
a law $p$ on a finite set of tokens and a real $\tau \le 1$, the sum of $p(v)$ over the tokens kept
by locally typical sampling at mass $\tau$ is at least $\tau$.

Source: derived here. -/
theorem le_sum_isKept (p : PMF V) {τ : ℝ} (hτ : τ ≤ 1) :
    τ ≤ ∑ v with IsKept p τ v, (p v).toReal := by
  by_contra hlt
  rw [not_le] at hlt
  set S := univ.filter (fun v => p v ≠ 0 ∧ ¬ IsKept p τ v) with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · -- every token of positive probability is kept
    have h1 : ∑ v with IsKept p τ v, (p v).toReal = 1 := by
      rw [← MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p, sum_filter]
      refine sum_congr rfl fun v _ => ?_
      split_ifs with hk
      · rfl
      · have hv0 : p v = 0 := by
          by_contra hv
          have : v ∈ S := by simp [hS, hv, hk]
          rw [hSe] at this
          exact absurd this (notMem_empty v)
        simp [hv0]
    linarith
  · obtain ⟨u, huS, hmin⟩ := S.exists_min_image (typicalDistance p) hSne
    simp only [hS, mem_filter, mem_univ, true_and] at huS
    apply huS.2
    refine ⟨huS.1, lt_of_le_of_lt ?_ hlt⟩
    rw [sum_filter, sum_filter]
    calc ∑ x, (if typicalDistance p x < typicalDistance p u then (p x).toReal else 0)
        ≤ ∑ x, (if IsKept p τ x then (p x).toReal else 0) := by
          refine sum_le_sum fun x _ => ?_
          split_ifs with hx hk hk
          · exact le_rfl
          · have hx0 : p x = 0 := by
              by_contra hne
              have hxS : x ∈ S := by simp [hS, hne, hk]
              exact absurd (hmin x hxS) (not_le.2 hx)
            simp [hx0]
          · exact ENNReal.toReal_nonneg
          · exact le_rfl

-- the surprisal of a token of positive probability, as a real number
private theorem toReal_surprisal {q : ENNReal} (hq0 : q ≠ 0) (hq1 : q ≤ 1) :
    (surprisal q).toReal = -Real.logb 2 q.toReal := by
  rw [surprisal_of_ne_zero hq0, ENNReal.toReal_ofReal]
  have h1 : q.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hq1
    simpa using this
  have := Real.logb_nonpos (b := 2) (by norm_num) ENNReal.toReal_nonneg h1
  linarith

/-- **For one token of probability $a$ and every other token of probability $b$, $0 < b < a$, the
most likely token is at distance $(1 - a) \log_2(a/b)$ from the entropy and every other token at
distance $a \log_2(a/b)$.** For a law $p$ on a finite set of tokens with $p(t) = a$ and $p(v) = b$
for every $v \ne t$, where $0 < b < a$, the distance of $t$ is $(1 - a) \log_2(a/b)$ and that of
every other token is $a \log_2(a/b)$.

Source: derived here. -/
theorem typicalDistance_two_level (p : PMF V) (t : V) {a b : ℝ}
    (ha : (p t).toReal = a) (hb : ∀ v ≠ t, (p v).toReal = b) (hb0 : 0 < b) (hba : b < a) :
    typicalDistance p t = (1 - a) * Real.logb 2 (a / b) ∧
    ∀ v ≠ t, typicalDistance p v = a * Real.logb 2 (a / b) := by
  let _ : DecidableEq V := (Fintype.equivFin V).decidableEq
  have hsum := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p
  rw [Fintype.sum_eq_add_sum_compl t] at hsum
  set m : ℝ := (({t}ᶜ : Finset V).card : ℝ) with hm
  have hrest : ∑ v ∈ ({t}ᶜ : Finset V), (p v).toReal = m * b := by
    rw [sum_congr rfl fun v hv => hb v (by simpa using hv), sum_const, nsmul_eq_mul]
  rw [ha, hrest] at hsum
  have hent : shannonEntropy p = (Real.negMulLog a + m * Real.negMulLog b) / Real.log 2 := by
    unfold shannonEntropy
    rw [Fintype.sum_eq_add_sum_compl t, ha,
      sum_congr rfl fun v hv => by rw [hb v (by simpa using hv)], sum_const, nsmul_eq_mul]
  have ha0 : 0 < a := hb0.trans hba
  have hpt0 : p t ≠ 0 := by
    intro h; rw [h] at ha; simp at ha; linarith
  have hpv0 : ∀ v ≠ t, p v ≠ 0 := by
    intro v hv h; have := hb v hv; rw [h] at this; simp at this; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : Real.logb 2 (a / b) = (Real.log a - Real.log b) / Real.log 2 := by
    rw [Real.logb, Real.log_div ha0.ne' hb0.ne']
  have hL : 0 < Real.log a - Real.log b := by
    have := Real.log_lt_log hb0 hba
    linarith
  have hmb : m * b = 1 - a := by linarith
  have hneg : ∀ x : ℝ, Real.negMulLog x = -x * Real.log x := fun x => rfl
  refine ⟨?_, fun v hv => ?_⟩
  · unfold typicalDistance
    rw [toReal_surprisal hpt0 (PMF.coe_le_one p t), ha, hent, hlogb, Real.logb, hneg, hneg]
    have key : -(Real.log a / Real.log 2) - (-a * Real.log a + m * (-b * Real.log b)) /
        Real.log 2 = -((1 - a) * ((Real.log a - Real.log b) / Real.log 2)) := by
      field_simp
      linear_combination (Real.log b) * hmb
    rw [key, abs_neg, abs_of_nonneg]
    have h1a : 0 ≤ 1 - a := by rw [← hmb]; positivity
    positivity
  · unfold typicalDistance
    rw [toReal_surprisal (hpv0 v hv) (PMF.coe_le_one p v), hb v hv, hent, hlogb, Real.logb, hneg,
      hneg]
    have key : -(Real.log b / Real.log 2) - (-a * Real.log a + m * (-b * Real.log b)) /
        Real.log 2 = a * ((Real.log a - Real.log b) / Real.log 2) := by
      have : m * b = 1 - a := hmb
      field_simp
      linear_combination (Real.log b) * this
    rw [key, abs_of_nonneg]
    positivity

/-- **For one token of probability $a$ and every other token of probability $b$, $0 < b < a$: for
$a < 1/2$ the most likely token is kept if and only if $\tau > 1 - a$; for $a > 1/2$ it is kept if
and only if $\tau > 0$.** For a law $p$ on a finite set of tokens with $p(t) = a$ and $p(v) = b$ for
every $v \ne t$, where $0 < b < a$, and every real $\tau$:

1. if $a < 1/2$, the token $t$ is kept if and only if $\tau > 1 - a$, and every other token if and
   only if $\tau > 0$;
2. if $a > 1/2$, the token $t$ is kept if and only if $\tau > 0$, and every other token if and only
   if $\tau > a$;
3. if $a = 1/2$, every token is kept if and only if $\tau > 0$.

In particular, for $\tau \le 0$ nothing is kept.

Source: derived here. -/
theorem isKept_two_level (p : PMF V) (t : V) {a b : ℝ}
    (ha : (p t).toReal = a) (hb : ∀ v ≠ t, (p v).toReal = b) (hb0 : 0 < b) (hba : b < a) (τ : ℝ) :
    (a < 1 / 2 → (IsKept p τ t ↔ 1 - a < τ) ∧ ∀ v ≠ t, (IsKept p τ v ↔ 0 < τ)) ∧
    (1 / 2 < a → (IsKept p τ t ↔ 0 < τ) ∧ ∀ v ≠ t, (IsKept p τ v ↔ a < τ)) ∧
    (a = 1 / 2 → ∀ v, (IsKept p τ v ↔ 0 < τ)) := by
  let _ : DecidableEq V := (Fintype.equivFin V).decidableEq
  obtain ⟨hdt, hdv⟩ := typicalDistance_two_level p t ha hb hb0 hba
  set K := Real.logb 2 (a / b) with hKdef
  have hK : 0 < K := Real.logb_pos (by norm_num) (by rw [one_lt_div hb0]; exact hba)
  have ha0 : 0 < a := hb0.trans hba
  have hpt0 : p t ≠ 0 := by
    intro h; rw [h] at ha; simp at ha; linarith
  have hpv0 : ∀ v ≠ t, p v ≠ 0 := by
    intro v hv h; have := hb v hv; rw [h] at this; simp at this; linarith
  have hsum := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p
  rw [Fintype.sum_eq_add_sum_compl t, ha] at hsum
  -- the mass of the tokens strictly closer to the entropy than the token `v`
  have hmass : ∀ v, ∑ w with typicalDistance p w < typicalDistance p v, (p w).toReal =
      (if (1 - a) * K < typicalDistance p v then a else 0) +
        (if a * K < typicalDistance p v then 1 - a else 0) := by
    intro v
    rw [sum_filter, Fintype.sum_eq_add_sum_compl t, hdt, ha]
    congr 1
    by_cases hx : a * K < typicalDistance p v
    · rw [ite_eq_left hx]
      rw [sum_congr rfl fun w hw => by rw [hdv w (by simpa using hw), ite_eq_left hx]]
      linarith
    · rw [ite_eq_right hx]
      exact sum_eq_zero fun w hw => by rw [hdv w (by simpa using hw), ite_eq_right hx]
  refine ⟨fun ha2 => ⟨?_, fun v hv => ?_⟩, fun ha2 => ⟨?_, fun v hv => ?_⟩, fun ha2 v => ?_⟩
  · have h1 : a * K < (1 - a) * K := by nlinarith
    rw [IsKept, hmass, hdt, ite_eq_right (lt_irrefl _), ite_eq_left h1, zero_add]
    exact ⟨fun h => h.2, fun h => ⟨hpt0, h⟩⟩
  · have h1 : ¬ (1 - a) * K < a * K := by nlinarith
    rw [IsKept, hmass, hdv v hv, ite_eq_right h1, ite_eq_right (lt_irrefl _), add_zero]
    exact ⟨fun h => h.2, fun h => ⟨hpv0 v hv, h⟩⟩
  · have h1 : ¬ a * K < (1 - a) * K := by nlinarith
    rw [IsKept, hmass, hdt, ite_eq_right (lt_irrefl _), ite_eq_right h1, add_zero]
    exact ⟨fun h => h.2, fun h => ⟨hpt0, h⟩⟩
  · have h1 : (1 - a) * K < a * K := by nlinarith
    rw [IsKept, hmass, hdv v hv, ite_eq_left h1, ite_eq_right (lt_irrefl _), add_zero]
    exact ⟨fun h => h.2, fun h => ⟨hpv0 v hv, h⟩⟩
  · have hd : typicalDistance p v = a * K := by
      by_cases hv : v = t
      · rw [hv, hdt, ha2]; ring
      · exact hdv v hv
    have hpv : p v ≠ 0 := by
      by_cases hv : v = t
      · rw [hv]; exact hpt0
      · exact hpv0 v hv
    have h1 : ¬ (1 - a) * K < a * K := by rw [ha2]; norm_num
    rw [IsKept, hmass, hd, ite_eq_right h1, ite_eq_right (lt_irrefl _), add_zero]
    exact ⟨fun h => h.2, fun h => ⟨hpv, h⟩⟩

/-- **For one token of probability $a < 1/2$ and every other token of probability $b$, $0 < b < a$,
at mass $0 < \tau \le 1 - a$ the most likely token is not kept and every other token is.** For a law
$p$ on a finite set of tokens with $p(t) = a$ and $p(v) = b$ for every $v \ne t$, where
$0 < b < a < 1/2$, and $0 < \tau \le 1 - a$, the token $t$ is not kept and every other token is
kept.

Source: in substance, that locally typical sampling can exclude the most likely token is remarked by
C. Meister, T. Pimentel, G. Wiher and R. Cotterell, *Locally Typical Sampling*, Transactions of the
Association for Computational Linguistics 11 (2023). Derived here: this statement. -/
theorem not_isKept_top_of_lt_half (p : PMF V) (t : V) {a b : ℝ}
    (ha : (p t).toReal = a) (hb : ∀ v ≠ t, (p v).toReal = b) (hb0 : 0 < b) (hba : b < a)
    (ha2 : a < 1 / 2) {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 - a) :
    ¬ IsKept p τ t ∧ ∀ v ≠ t, IsKept p τ v := by
  obtain ⟨h1, -, -⟩ := isKept_two_level p t ha hb hb0 hba τ
  obtain ⟨ht, hv⟩ := h1 ha2
  exact ⟨fun h => absurd (ht.1 h) (not_lt.2 hτ), fun v hv' => (hv v hv').2 hτ0⟩

end Cslib.MachineLearning.LanguageModels.TypicalSampling
