/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli
import MathlibExt.InformationTheory.BinaryRelativeEntropy

/-!
# Binary relative entropy specification

Binary relative entropy on the closed unit square is the sum of the two extended
logarithmic terms, each strictly above negative infinity. On the open unit square it
equals the real logarithmic formula; its boundary values follow the limiting logarithmic
conventions; it equals the relative entropy between the Bernoulli laws; and it is
nonnegative.

## Main results

* `InformationTheory.binaryRelativeEntropyTerm`: the term `a * log (a / b)` for
  nonnegative real arguments, with a zero numerator contributing zero and a positive
  numerator over zero contributing infinity.
* `InformationTheory.binaryRelativeEntropy`: binary relative entropy in nats on the
  closed unit square.
* `InformationTheory.binaryRelativeEntropy_spec`: the specification above.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press,
2020, Definition 10.1 (https://tor-lattimore.com/downloads/book/book.pdf); Y. Polyanskiy
and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press,
2025 (prepublication version of 16 August 2024), Example 2.1, equation (2.6).
-/

@[expose] public section

namespace InformationTheory

/-- The term `a * log (a / b)` for nonnegative real arguments, with a zero
numerator contributing zero and a positive numerator over zero contributing infinity.

In Lattimore and Szepesvári, *Bandit Algorithms* (2020), Definition 10.1, the term is used for the
two pairs of Bernoulli probabilities `(p, q)` and `(1 - p, 1 - q)` with `p, q ∈ [0, 1]`. -/
noncomputable def binaryRelativeEntropyTerm (a b : ℝ) : EReal :=
  if a = 0 then 0 else if b = 0 then ⊤ else (a * Real.log (a / b) : ℝ)

/-- Binary relative entropy in nats on the closed unit square: for `p, q ∈ [0, 1]`,
`d(p, q) = T(p, q) + T(1 - p, 1 - q)`, where `T` is `binaryRelativeEntropyTerm`. -/
noncomputable def binaryRelativeEntropy (p q : unitInterval) : EReal :=
  binaryRelativeEntropyTerm p q +
    binaryRelativeEntropyTerm (1 - (p : ℝ)) (1 - (q : ℝ))

private lemma term_ne_bot (a b : ℝ) : binaryRelativeEntropyTerm a b ≠ ⊥ := by
  unfold binaryRelativeEntropyTerm
  split_ifs
  · exact EReal.zero_ne_bot
  · exact (bot_lt_top).ne'
  · exact EReal.coe_ne_bot _

private lemma bot_lt_term (a b : ℝ) : ⊥ < binaryRelativeEntropyTerm a b :=
  bot_lt_iff_ne_bot.mpr (term_ne_bot a b)

private lemma mul_log_div_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hkl := mul_nonneg hy.le
    (InformationTheory.klFun_nonneg (div_nonneg hx.le hy.le))
  unfold InformationTheory.klFun at hkl
  have hcancel : y * (x / y) = x := by field_simp
  have e : y * ((x / y) * Real.log (x / y) + 1 - x / y)
      = x * Real.log (x / y) + (y - x) := by
    calc y * ((x / y) * Real.log (x / y) + 1 - x / y)
        = (y * (x / y)) * Real.log (x / y) + (y - y * (x / y)) := by ring
      _ = x * Real.log (x / y) + (y - x) := by rw [hcancel]
  rw [e] at hkl
  linarith

private lemma binary_gibbs {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    0 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  by_cases hp0' : p = 0
  · subst hp0'
    rw [zero_mul, zero_add, sub_zero, one_mul]
    apply Real.log_nonneg
    have hq1' : q < 1 := lt_of_le_of_ne hq1 (fun h => zero_ne_one (h1 h))
    have h10 : (0:ℝ) < 1 - q := by linarith
    rw [le_div_iff₀ h10, one_mul]
    linarith
  · by_cases hp1' : p = 1
    · subst hp1'
      rw [one_mul, sub_self, zero_mul, add_zero]
      apply Real.log_nonneg
      have hq0' : 0 < q := lt_of_le_of_ne' hq0 (fun h => one_ne_zero (h0 h))
      rw [le_div_iff₀ hq0', one_mul]
      exact hq1
    · have hp0'' : 0 < p := lt_of_le_of_ne' hp0 hp0'
      have hp1'' : p < 1 := lt_of_le_of_ne hp1 hp1'
      have hq0' : 0 < q := lt_of_le_of_ne' hq0 (fun h => hp0' (h0 h))
      have hq1' : q < 1 := lt_of_le_of_ne hq1 (fun h => hp1' (h1 h))
      have g1 : p - q ≤ p * Real.log (p / q) := mul_log_div_ge hp0'' hq0'
      have g2 : (1 - p) - (1 - q) ≤ (1 - p) * Real.log ((1 - p) / (1 - q)) :=
        mul_log_div_ge (by linarith) (by linarith)
      linarith

/-- Binary relative entropy is the sum of the two extended logarithmic terms,
each strictly above negative infinity. In the open unit square it equals the
real formula `p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))`.
Its boundary values use the limiting logarithmic conventions: zero numerators
contribute zero, and positive numerators over zero contribute infinity.
It equals the relative entropy between the Bernoulli laws and is nonnegative.

Sources: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge
University Press, 2020, Definition 10.1
(https://tor-lattimore.com/downloads/book/book.pdf); Y. Polyanskiy and Y. Wu,
*Information Theory: From Coding to Learning*, Cambridge University Press,
2025 (prepublication version of 16 August 2024), Example 2.1, equation (2.6). -/
public theorem binaryRelativeEntropy_spec (p q : unitInterval) :
    (⊥ : EReal) < binaryRelativeEntropyTerm p q ∧
    (⊥ : EReal) < binaryRelativeEntropyTerm (1 - (p : ℝ)) (1 - (q : ℝ)) ∧
    (⊥ : EReal) < binaryRelativeEntropy p q ∧
    (0 < (p : ℝ) → (p : ℝ) < 1 → 0 < (q : ℝ) → (q : ℝ) < 1 →
      binaryRelativeEntropy p q =
        (((p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) +
          (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ))) : ℝ) : EReal)) ∧
    binaryRelativeEntropy 0 q =
      (if q = 1 then ⊤ else (Real.log (1 / (1 - (q : ℝ))) : EReal)) ∧
    binaryRelativeEntropy 1 q =
      (if q = 0 then ⊤ else (Real.log (1 / (q : ℝ)) : EReal)) ∧
    binaryRelativeEntropy p 0 = (if p = 0 then 0 else ⊤) ∧
    binaryRelativeEntropy p 1 = (if p = 1 then 0 else ⊤) ∧
    binaryRelativeEntropy p q =
      (klDiv (ProbabilityTheory.bernoulliMeasure true false p)
        (ProbabilityTheory.bernoulliMeasure true false q) : EReal) ∧
    0 ≤ binaryRelativeEntropy p q
    := by
  have hT1 : (⊥ : EReal) < binaryRelativeEntropyTerm p q := bot_lt_term _ _
  have hT2 : (⊥ : EReal) < binaryRelativeEntropyTerm (1 - (p : ℝ)) (1 - (q : ℝ)) :=
    bot_lt_term _ _
  have hsum : (⊥ : EReal) < binaryRelativeEntropy p q :=
    bot_lt_iff_ne_bot.mpr (EReal.add_ne_bot_iff.mpr ⟨hT1.ne', hT2.ne'⟩)
  have hcompl (x : unitInterval) : 1 - (x : ℝ) = 0 ↔ x = 1 := by
    rw [sub_eq_zero, eq_comm, Set.Icc.coe_eq_one]
  have term_zero (b : ℝ) : binaryRelativeEntropyTerm 0 b = 0 := by
    simp [binaryRelativeEntropyTerm]
  have term_one (b : ℝ) : binaryRelativeEntropyTerm 1 b =
      (if b = 0 then ⊤ else (Real.log (1 / b) : EReal)) := by
    simp [binaryRelativeEntropyTerm]
  have hreal (x y : unitInterval) (h0 : (y : ℝ) = 0 → (x : ℝ) = 0)
      (h1 : (y : ℝ) = 1 → (x : ℝ) = 1) :
      binaryRelativeEntropy x y =
        (((x : ℝ) * Real.log ((x : ℝ) / (y : ℝ)) +
          (1 - (x : ℝ)) * Real.log ((1 - (x : ℝ)) / (1 - (y : ℝ))) : ℝ) : EReal) := by
    have term_finite {a b : ℝ} (h : b = 0 → a = 0) :
        binaryRelativeEntropyTerm a b = ((a * Real.log (a / b) : ℝ) : EReal) := by
      by_cases ha : a = 0
      · rw [ha, term_zero, zero_mul, EReal.coe_zero]
      · rw [binaryRelativeEntropyTerm, ite_eq_right ha, ite_eq_right (mt h ha)]
    have hc : 1 - (y : ℝ) = 0 → 1 - (x : ℝ) = 0 := by
      simpa only [hcompl, Set.Icc.coe_eq_one] using h1
    rw [binaryRelativeEntropy, term_finite h0, term_finite hc, EReal.coe_add]
  have hkl (x y : unitInterval) : binaryRelativeEntropy x y =
      (MathlibExt.InformationTheory.binaryRelativeEntropy x y : EReal) := by
    have htop_iff := MathlibExt.InformationTheory.binaryRelativeEntropy_eq_top_iff x y
    by_cases htop : MathlibExt.InformationTheory.binaryRelativeEntropy x y = ⊤
    · rw [htop, EReal.coe_ennreal_top, binaryRelativeEntropy, EReal.add_eq_top_iff]
      rcases htop_iff.mp htop with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · exact .inl ⟨by simp [binaryRelativeEntropyTerm, hx], term_ne_bot _ _⟩
      · exact .inr ⟨term_ne_bot _ _, by simp [binaryRelativeEntropyTerm, hcompl, hx]⟩
    · have ⟨h0, h1⟩ : (y = 0 → x = 0) ∧ (y = 1 → x = 1) := by
        simpa only [htop_iff, not_or, not_and, ne_eq, not_not] using htop
      have h0r : (y : ℝ) = 0 → (x : ℝ) = 0 := by simpa only [Set.Icc.coe_eq_zero] using h0
      have h1r : (y : ℝ) = 1 → (x : ℝ) = 1 := by simpa only [Set.Icc.coe_eq_one] using h1
      have hnn := binary_gibbs x.2.1 x.2.2 y.2.1 y.2.2 h0r h1r
      rw [hreal x y h0r h1r, MathlibExt.InformationTheory.binaryRelativeEntropy_eq_ofReal x y h0 h1,
        EReal.coe_ennreal_ofReal, max_eq_left hnn]
  have href (y : unitInterval) (hy : y = 0 ∨ y = 1) :
      binaryRelativeEntropy p y = (if p = y then 0 else ⊤) := by
    rw [hkl]
    by_cases hp : p = y
    · rw [ite_eq_left hp, EReal.coe_ennreal_eq_zero,
        MathlibExt.InformationTheory.binaryRelativeEntropy_eq_zero_iff]
      exact hp
    · rw [ite_eq_right hp, EReal.coe_ennreal_eq_top_iff,
        MathlibExt.InformationTheory.binaryRelativeEntropy_eq_top_iff]
      rcases hy with rfl | rfl
      · exact .inl ⟨rfl, hp⟩
      · exact .inr ⟨rfl, hp⟩
  refine ⟨hT1, hT2, hsum, ?_, ?_, ?_, href 0 (.inl rfl), href 1 (.inr rfl), hkl p q, ?_⟩
  · intro _ _ hq0 hq1
    exact hreal p q (fun h => (hq0.ne' h).elim) (fun h => (hq1.ne h).elim)
  · simp only [binaryRelativeEntropy, Set.Icc.coe_zero, sub_zero, term_zero, zero_add,
      term_one, hcompl]
  · simp only [binaryRelativeEntropy, Set.Icc.coe_one, sub_self, term_zero, add_zero,
      term_one, Set.Icc.coe_eq_zero]
  · rw [hkl]
    exact EReal.coe_ennreal_nonneg _

end InformationTheory
