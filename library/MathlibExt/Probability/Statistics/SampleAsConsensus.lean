/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One sample against the best consensus

A model gives random answers, and a distance $d(a, b)$ says how different two answers are, such as
an edit distance or a semantic distance. The best single answer minimizes the risk
$R(a) = \sum_y p(y)\, d(a, y)$, the mean distance to the model's answers, where $p$ is the law of
the model's answers. How bad is it to answer with one random sample? And with the most central of a
few samples?

* `sample_risk`: if $d$ is symmetric and satisfies the triangle inequality, a sample $A$ drawn from
  $p$ has $R^* \le \mathbb{E} R(A) \le 2 R^*$, where $R^*$ is the least risk.
* `two_is_sharp`: the factor $2$ cannot be lowered, on a star of $n$ answers around a centre.
* `best_of_samples`: the most central of $m + 1$ independent samples, the one of least risk, has a
  mean risk that does not increase with $m$. For $R^* > 0$ and a symmetric $d$ with the triangle
  inequality, its risk is at least $3 R^*$ with probability at most $2^{-(m+1)}$.

**Reading.** One random answer of the model is at most twice as far from the model's answers, on
average, as the best single answer, and the most central of a few answers is at most three times as
far with high probability. The risk is measured by the model's own answers, not by a truth. Nothing
is claimed on the choice of the sample that is nearest to the other samples, which does not need
the law $p$.

## Implementation notes

Answers form a finite type, and the distance is a real function, assumed symmetric and satisfying
the triangle inequality where it is needed; it need not vanish on the diagonal. Independent samples
are tuples weighted by the product of their probabilities, and the most central sample is the one
of least risk.

## References

* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University
  Press (2003) (not read; unverified).
* S. Kumar and W. Byrne, *Minimum Bayes-Risk Decoding for Statistical Machine Translation*,
  HLT-NAACL 2004 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.SampleAsConsensus

open Finset

variable {Y : Type*} [Fintype Y]

/-- **Risk of an answer.** For a law $p$ on a finite set of answers and a distance $d$, the risk of
the answer $a$ is its mean distance to an answer drawn from $p$:

$$R(a) = \sum_y p(y)\, d(a, y).$$

Source: introduced here. -/
noncomputable def risk (p : Y → ℝ) (d : Y → Y → ℝ) (a : Y) : ℝ :=
  ∑ y, p y * d a y

/-- **Risk of the most central of several answers.** For a law $p$ on a finite set of answers, a
distance $d$ and answers $a_0, \dots, a_m$, the least of their risks $\min_k R(a_k)$, where
$R(a) = \sum_y p(y)\, d(a, y)$.

Source: introduced here. -/
noncomputable def bestRisk (p : Y → ℝ) (d : Y → Y → ℝ) {m : ℕ} (a : Fin (m + 1) → Y) : ℝ :=
  univ.inf' univ_nonempty fun k => risk p d (a k)

/-- **Mean risk of the most central of $m + 1$ samples.** For a law $p$ on a finite set of answers
and a distance $d$, the mean of $\min_k R(A_k)$ when $A_0, \dots, A_m$ are drawn independently from
$p$:

$$E_m = \sum_{a_0, \dots, a_m} p(a_0) \cdots p(a_m)\, \min_k R(a_k),$$

where $R(a) = \sum_y p(y)\, d(a, y)$.

Source: introduced here. -/
noncomputable def meanBestRisk (p : Y → ℝ) (d : Y → Y → ℝ) (m : ℕ) : ℝ :=
  ∑ a : Fin (m + 1) → Y, (∏ k, p (a k)) * bestRisk p d a

/-! ### One sample -/

-- The risk of an answer is at most its distance to `b` plus the risk of `b`.
private lemma risk_le_add {p : Y → ℝ} {d : Y → Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (htri : ∀ a b c, d a c ≤ d a b + d b c) (a b : Y) : risk p d a ≤ d a b + risk p d b := by
  calc risk p d a ≤ ∑ y, p y * (d a b + d b y) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (htri a b y) (hp y)
    _ = d a b + risk p d b := by
        rw [risk]
        simp only [mul_add, sum_add_distrib, ← sum_mul, hp1, one_mul]

/-- **For a law $p$ on a finite set of answers and a symmetric distance $d$ that satisfies the
triangle inequality, an answer drawn from $p$ has mean risk at most twice the risk of every answer;
for every distance, this mean risk is at least the least risk.** Let $Y$ be a finite set of answers,
$p : Y \to \mathbb{R}$ a law with $p(y) \ge 0$ and $\sum_y p(y) = 1$,
$d : Y \times Y \to \mathbb{R}$ a distance between answers, and $R(a) = \sum_y p(y)\, d(a, y)$ the
risk of the answer $a$, its mean distance to an answer drawn from $p$. Then:

1. if $d(a, b) = d(b, a)$ and $d(a, c) \le d(a, b) + d(b, c)$ for all answers $a, b, c$, then
   $\sum_a p(a) R(a) \le 2 R(b)$ for every answer $b$;
2. if $R(b) \le R(a)$ for every answer $a$, then $R(b) \le \sum_a p(a) R(a)$.

Source: derived here, except for the distance that is $0$ on the diagonal and $1$ elsewhere, where
the two bounds are the case without observation of the bounds on the error of a posterior draw: D.
J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press
(2003) (not read; unverified). Background: S. Kumar and W. Byrne, *Minimum Bayes-Risk Decoding for
Statistical Machine Translation*, HLT-NAACL 2004 (not read; unverified). -/
theorem sample_risk {p : Y → ℝ} {d : Y → Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) :
    ((∀ a b, d a b = d b a) → (∀ a b c, d a c ≤ d a b + d b c) →
      ∀ b, ∑ a, p a * risk p d a ≤ 2 * risk p d b) ∧
    ∀ b, (∀ a, risk p d b ≤ risk p d a) → risk p d b ≤ ∑ a, p a * risk p d a := by
  refine ⟨fun hsymm htri b => ?_, fun b hb => ?_⟩
  · calc ∑ a, p a * risk p d a ≤ ∑ a, p a * (d a b + risk p d b) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (risk_le_add hp hp1 htri a b) (hp a)
      _ = ∑ a, p a * d b a + risk p d b := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, hp1, one_mul, hsymm _ b]
      _ = 2 * risk p d b := by
          rw [risk]
          simp only [mul_comm (p _) (d b _)]
          ring
  · calc risk p d b = ∑ a, p a * risk p d b := by rw [← sum_mul, hp1, one_mul]
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hb a) (hp a)

/-! ### The factor two is the best possible -/

-- The star distance on `n` answers and a centre `none`: `2` between two different answers, `1`
-- between an answer and the centre, `0` on the diagonal.
@[nolint docBlame]
def starDist (n : ℕ) : Option (Fin n) → Option (Fin n) → ℝ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some j, some k => if j = k then 0 else 2

-- The law that gives `1/n` to each of the `n` answers and `0` to the centre.
@[nolint docBlame]
noncomputable def starLaw (n : ℕ) : Option (Fin n) → ℝ
  | none => 0
  | some _ => 1 / n

-- The risk of the centre and of an answer in the star.
private lemma risk_star (n : ℕ) (hn : 1 ≤ n) :
    risk (starLaw n) (starDist n) none = 1 ∧
      ∀ j, risk (starLaw n) (starDist n) (some j) = 2 * (n - 1) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, fun j => ?_⟩
  · simp only [risk, Fintype.sum_option, starLaw, starDist, mul_zero, zero_add, mul_one,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp only [risk, Fintype.sum_option, starLaw, starDist, zero_mul, zero_add]
    have : ∑ k : Fin n, 1 / (n : ℝ) * (if j = k then 0 else 2) =
        (2 / n) * ((n : ℝ) - 1) := by
      have h1 : ∑ k : Fin n, 1 / (n : ℝ) * (if j = k then 0 else 2) =
          ∑ k : Fin n, ((2 : ℝ) / n - if j = k then (2 : ℝ) / n else 0) := by
        refine sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      rw [h1, sum_sub_distrib, sum_ite_eq]
      simp only [mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [this]
    field_simp

/-- **On $n \ge 2$ answers at distance $2$ from each other and a centre at distance $1$ from all of
them, with probability $1/n$ on each answer and $0$ on the centre, the least risk is $1$, at the
centre, and an answer drawn from the law has mean risk $2 - 2/n$; so no factor below $2$ bounds this
mean risk by the least risk.** Let $Y$ consist of $n$ answers and a centre $c$. Let $d$ be $0$ on
the diagonal, $1$ between the centre and an answer, and $2$ between two different answers. Let $p$
give $1/n$ to each answer and $0$ to the centre, and let $R(a) = \sum_y p(y)\, d(a, y)$. Then:

1. for every $n$, $d$ is symmetric, vanishes on the diagonal and satisfies the triangle inequality;
2. for $n \ge 1$, $p(y) \ge 0$ for every $y$ and $\sum_y p(y) = 1$;
3. for $n \ge 2$, $R(c) \le R(a)$ for every $a$, $R(c) = 1$ and $\sum_a p(a) R(a) = 2 - 2/n$;
4. for every real $\kappa < 2$ there is $n \ge 2$ with $\kappa R(c) < \sum_a p(a) R(a)$.

Source: derived here. Background: S. Kumar and W. Byrne, *Minimum Bayes-Risk Decoding for
Statistical Machine Translation*, HLT-NAACL 2004 (not read; unverified). -/
theorem two_is_sharp :
    (∀ n, (∀ a b, starDist n a b = starDist n b a) ∧ (∀ a, starDist n a a = 0) ∧
      (∀ a b c, starDist n a c ≤ starDist n a b + starDist n b c)) ∧
    (∀ n, 1 ≤ n → (∀ a, 0 ≤ starLaw n a) ∧ ∑ a, starLaw n a = 1) ∧
    (∀ n, 2 ≤ n → (∀ b, risk (starLaw n) (starDist n) none ≤ risk (starLaw n) (starDist n) b) ∧
      risk (starLaw n) (starDist n) none = 1 ∧
      ∑ a, starLaw n a * risk (starLaw n) (starDist n) a = 2 - 2 / n) ∧
    ∀ c : ℝ, c < 2 → ∃ n, 2 ≤ n ∧
      c * risk (starLaw n) (starDist n) none < ∑ a, starLaw n a * risk (starLaw n) (starDist n) a
    := by
  -- the mean risk of a sample
  have hmean : ∀ n, 1 ≤ n → ∑ a, starLaw n a * risk (starLaw n) (starDist n) a = 2 - 2 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨-, hj⟩ := risk_star n hn
    simp only [Fintype.sum_option, starLaw, zero_mul, zero_add, hj, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨fun n => ⟨fun a b => ?_, fun a => ?_, fun a b c => ?_⟩, fun n hn => ⟨fun a => ?_, ?_⟩,
    fun n hn => ?_, fun c hc => ?_⟩
  · rcases a with _ | j <;> rcases b with _ | k <;> simp [starDist, eq_comm]
  · rcases a with _ | j <;> simp [starDist]
  · rcases a with _ | j <;> rcases b with _ | k <;> rcases c with _ | l <;>
      simp only [starDist] <;> (try split_ifs) <;> (try subst_vars) <;> norm_num at *
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases a with _ | j <;> simp only [starLaw] <;> positivity
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Fintype.sum_option, starLaw, zero_add, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  · obtain ⟨h0, hj⟩ := risk_star n (by omega)
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨fun b => ?_, h0, hmean n (by omega)⟩
    rcases b with _ | j
    · exact le_rfl
    · rw [h0, hj, le_div_iff₀ (by linarith)]
      linarith
  · -- take `n` with `2 / n < 2 - c`
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / (2 - c))
    have hc' : 0 < 2 - c := by linarith
    have hpos : (0 : ℝ) < 2 / (2 - c) := div_pos two_pos hc'
    refine ⟨n + 2, by omega, ?_⟩
    rw [(risk_star (n + 2) (by omega)).1, hmean (n + 2) (by omega), mul_one]
    have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have : 2 / ((n + 2 : ℕ) : ℝ) < 2 - c := by
      rw [div_lt_iff₀ hn2]
      rw [div_lt_iff₀ hc'] at hn
      push_cast
      nlinarith
    linarith

/-! ### The most central of several samples -/

-- The weights of `m + 1` independent samples sum to `1`.
private lemma sum_prod_eq_one {p : Y → ℝ} (hp1 : ∑ y, p y = 1) (m : ℕ) :
    ∑ a : Fin (m + 1) → Y, ∏ k, p (a k) = 1 := by
  rw [← Fintype.sum_pow, hp1, one_pow]

-- Adding a sample in front can only lower the least risk.
private lemma bestRisk_cons_le (p : Y → ℝ) (d : Y → Y → ℝ) {m : ℕ} (y : Y)
    (a : Fin (m + 1) → Y) : bestRisk p d (Fin.cons y a : Fin (m + 2) → Y) ≤ bestRisk p d a :=
  le_inf' _ _ fun k _ => by
    unfold bestRisk
    calc _ ≤ risk p d ((Fin.cons y a : Fin (m + 2) → Y) k.succ) := inf'_le _ (mem_univ k.succ)
      _ = risk p d (a k) := by rw [Fin.cons_succ]

/-- **For a law $p$ on a finite set of answers and the most central of $m + 1$ independent answers
drawn from $p$, the mean risk does not increase with $m$ and is at least the least risk $R^*$; if
the distance is symmetric, satisfies the triangle inequality and $R^* > 0$, the risk of the most
central answer is at least $3R^*$ with probability at most $2^{-(m+1)}$.** Let $Y$ be a finite set
of answers, $p : Y \to \mathbb{R}$ a law with $p(y) \ge 0$ and $\sum_y p(y) = 1$,
$d : Y \times Y \to \mathbb{R}$ a distance between answers, and $R(a) = \sum_y p(y)\, d(a, y)$ the
risk of the answer $a$, its mean distance to an answer drawn from $p$. Draw $A_0, \dots, A_m$
independently from $p$, so that $(A_0, \dots, A_m) = (a_0, \dots, a_m)$ with probability
$p(a_0) \cdots p(a_m)$, let $\hat R = \min_k R(A_k)$ be the risk of the most central of them, and
let $E_m$ be the mean of $\hat R$. Then:

1. $E_0 = \sum_a p(a) R(a)$;
2. $E_{m+1} \le E_m$ for every $m$;
3. if $R(b) \le R(a)$ for every answer $a$, then $R(b) \le E_m$ for every $m$;
4. if $d(a, b) = d(b, a)$ and $d(a, c) \le d(a, b) + d(b, c)$ for all answers $a, b, c$,
   $R(b) \le R(a)$ for every answer $a$ and $R(b) > 0$, then the probability that $\hat R \ge 3R(b)$
   is at most $2^{-(m+1)}$, for every $m$.

Source: derived here. Background: S. Kumar and W. Byrne, *Minimum Bayes-Risk Decoding for
Statistical Machine Translation*, HLT-NAACL 2004 (not read; unverified). -/
theorem best_of_samples {p : Y → ℝ} {d : Y → Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) :
    meanBestRisk p d 0 = ∑ a, p a * risk p d a ∧
    (∀ m, meanBestRisk p d (m + 1) ≤ meanBestRisk p d m) ∧
    (∀ b, (∀ a, risk p d b ≤ risk p d a) → ∀ m, risk p d b ≤ meanBestRisk p d m) ∧
    ((∀ a b, d a b = d b a) → (∀ a b c, d a c ≤ d a b + d b c) →
      ∀ b, (∀ a, risk p d b ≤ risk p d a) → 0 < risk p d b → ∀ m,
        ∑ a : Fin (m + 1) → Y, (∏ k, p (a k)) *
          (if 3 * risk p d b ≤ bestRisk p d a then 1 else 0) ≤ (1 / 2) ^ (m + 1)) := by
  have hw : ∀ {m : ℕ} (a : Fin (m + 1) → Y), 0 ≤ ∏ k, p (a k) :=
    fun a => prod_nonneg fun k _ => hp (a k)
  refine ⟨?_, fun m => ?_, fun b hb m => ?_, fun hsymm htri b hb hpos m => ?_⟩
  · -- one sample
    rw [meanBestRisk]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Y) _ _ fun a => ?_
    have h1 : bestRisk p d a = risk p d (a 0) :=
      le_antisymm (inf'_le _ (mem_univ 0))
        (le_inf' _ _ fun k _ => by rw [show k = 0 from Fin.ext (by have := k.isLt; omega)])
    rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, h1]
    rfl
  · -- split off the first sample
    rw [meanBestRisk, meanBestRisk,
      ← Fintype.sum_equiv (Fin.consEquiv fun _ => Y)
        (fun x => (∏ k, p ((Fin.cons x.1 x.2 : Fin (m + 2) → Y) k)) *
          bestRisk p d (Fin.cons x.1 x.2 : Fin (m + 2) → Y)) _ fun x => rfl,
      Fintype.sum_prod_type]
    calc ∑ y, ∑ a : Fin (m + 1) → Y, (∏ k, p ((Fin.cons y a : Fin (m + 2) → Y) k)) *
          bestRisk p d (Fin.cons y a : Fin (m + 2) → Y)
        ≤ ∑ y, ∑ a : Fin (m + 1) → Y, p y * ((∏ k, p (a k)) * bestRisk p d a) := by
          refine sum_le_sum fun y _ => sum_le_sum fun a _ => ?_
          rw [Fin.prod_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (bestRisk_cons_le p d y a) (hw a)) (hp y)
      _ = ∑ a : Fin (m + 1) → Y, (∏ k, p (a k)) * bestRisk p d a := by
          simp only [← mul_sum, ← sum_mul, hp1, one_mul]
  · -- every sample is at least as risky as `b`
    calc risk p d b = ∑ a : Fin (m + 1) → Y, (∏ k, p (a k)) * risk p d b := by
          rw [← sum_mul, sum_prod_eq_one hp1, one_mul]
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (le_inf' _ _ fun k _ => hb (a k)) (hw a)
  · -- the samples are independent, and each one is bad with probability at most `1/2`
    set q : Y → ℝ := fun y => if 3 * risk p d b ≤ risk p d y then 1 else 0 with hq
    have hind : ∀ a : Fin (m + 1) → Y,
        (if 3 * risk p d b ≤ bestRisk p d a then (1 : ℝ) else 0) = ∏ k, q (a k) := fun a => by
      simp only [hq]
      rw [Fintype.prod_boole]
      by_cases h : ∀ k, 3 * risk p d b ≤ risk p d (a k) <;>
        simp [bestRisk, le_inf'_iff, h]
    have hsum : ∑ a : Fin (m + 1) → Y, (∏ k, p (a k)) *
        (if 3 * risk p d b ≤ bestRisk p d a then 1 else 0) = (∑ y, p y * q y) ^ (m + 1) := by
      rw [Fintype.sum_pow]
      refine sum_congr rfl fun a _ => ?_
      rw [hind, ← prod_mul_distrib]
    -- Markov's inequality for the distance to `b`
    have hmarkov : ∑ y, p y * q y ≤ 1 / 2 := by
      have hq_le : ∀ y, q y ≤ d b y / (2 * risk p d b) := fun y => by
        simp only [hq]
        split_ifs with h
        · rw [le_div_iff₀ (by positivity), one_mul]
          have := risk_le_add hp hp1 htri y b
          rw [hsymm y b] at this
          linarith
        · exact div_nonneg (by linarith [htri b y b, hsymm y b, htri b b y]) (by positivity)
      calc ∑ y, p y * q y ≤ ∑ y, p y * (d b y / (2 * risk p d b)) :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hq_le y) (hp y)
        _ = risk p d b / (2 * risk p d b) := by
            rw [risk, sum_div]
            exact sum_congr rfl fun y _ => by ring
        _ = 1 / 2 := by field_simp
    rw [hsum]
    exact pow_le_pow_left₀ (sum_nonneg fun y _ => mul_nonneg (hp y) (by
      simp only [hq]; split_ifs <;> norm_num)) hmarkov _

end MathlibExt.Probability.Statistics.SampleAsConsensus
