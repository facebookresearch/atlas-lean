/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.TokenLevelKL
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import MathlibExt.Probability.FiniteProbability

/-!
# A low temperature at every token

A language model writes an answer token by token: after the tokens $h$ already written, the next
token is $v$ with probability $\pi(v \mid h)$, and an answer $o = (o_0, \dots, o_{T-1})$ has the
probability $p(o) = \prod_t \pi(o_t \mid o_{<t})$. At a low temperature each next token is drawn
instead from the sharpened law, proportional to $\pi(v \mid h)^\lambda$ with $\lambda > 1$, which
gives the token-level law $q_\lambda$ of the answers. It is tempting to think that this makes likely
answers more likely, as the answer-level law $P_\lambda$, proportional to $p(o)^\lambda$, would do.
It does not.

The vocabulary is finite and $x^\lambda$ is the real power, with $0^\lambda = 0$ for
$\lambda \ne 0$ and $0^0 = 1$: for $\lambda \ne 0$ a token or an answer of probability $0$ keeps the
probability $0$, and for $\lambda = 0$ every law becomes uniform on all tokens and all answers. The
reading is for $\lambda > 0$; the identities hold for every real $\lambda$.

## Main definitions and statements

* `sharpen`, `tokenLaw`, `answerLaw`: the sharpened law of a law, the token-level law and the
  answer-level law.
* `answerLaw_and_tokenLaw`: with $W(o) = \prod_t \sum_u \pi(u \mid o_{<t})^\lambda$ the product of
  the normalizers along $o$ and $Z = \sum_o p(o)^\lambda$, the identity
  $P_\lambda(o)\, Z = q_\lambda(o)\, W(o)$. So the two laws agree exactly when $W(o) = Z$ for every
  answer of positive probability, and an average under $P_\lambda$ is the average under $q_\lambda$
  with the weights $W(o) / Z$. For $\lambda \ge 1$, $0 < W(o) \le 1$ and the mean of $W$ under
  $q_\lambda$ is $Z$: accepting an answer $o$ drawn from $q_\lambda$ with probability $W(o)$ draws,
  given acceptance, from $P_\lambda$.
* `answerLaw_monotoneOn`: under the answer-level law the probability of a most likely answer does
  not decrease when $\lambda > 0$ grows.
* `tokenLaw_examplePolicy`: under the token-level law it can decrease to $0$. Take answers of two
  tokens: $A$ first with probability $3/5$ and then one of $m \ge 2$ equally likely tokens, or $B$
  first with probability $2/5$ and then one sure token. The most likely answer begins with $B$ and
  has probability $2/5$. Its token-level probability $2^\lambda / (2^\lambda + 3^\lambda)$ strictly
  decreases to $0$, and its answer-level probability
  $2^\lambda / (2^\lambda + m^{1 - \lambda} 3^\lambda)$ strictly increases to $1$.

**Reading.** Sharpening token by token compares only the next tokens. It does not see that many
answers begin with $A$ and one with $B$, which the answer-level law does; the factor $W(o)$
measures the difference. Nothing is claimed on the quality of the answers, or on real models.

## References

* A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious Case of Neural Text
  Degeneration*, International Conference on Learning Representations, 2020 (not read; unverified)
* A. Karan and Y. Du, *Reasoning with Sampling: Your Base Model is Smarter Than You Think*, 2025
  (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.TemperaturePerToken

open TokenLevelKL Filter Topology MathlibExt.Probability.FiniteProbability

variable {V : Type*} [Fintype V]

/-- **Normalizer of a law raised to a power.** For a finite set $V$, a probability law $\mu$ on $V$
and a real number $\lambda$, the number $\sum_{u \in V} \mu(u)^\lambda$, with the real power,
$0^\lambda = 0$ for $\lambda \ne 0$ and $0^0 = 1$.

Source: introduced here as notation. -/
noncomputable def powerSum (lam : ℝ) (μ : PMF V) : ℝ := ∑ u, (μ u).toReal ^ lam

/-- **The normalizer of a law raised to a power is positive.** For a finite set $V$, a probability
law $\mu$ on $V$ and every real number $\lambda$, $\sum_{u \in V} \mu(u)^\lambda > 0$, with the real
power, $0^\lambda = 0$ for $\lambda \ne 0$ and $0^0 = 1$.

Source: derived here. -/
theorem powerSum_pos (lam : ℝ) (μ : PMF V) : 0 < powerSum lam μ := by
  obtain ⟨v, hv⟩ := μ.support_nonempty
  have hpos : 0 < (μ v).toReal := ENNReal.toReal_pos hv (PMF.apply_ne_top μ v)
  exact (Real.rpow_pos_of_pos hpos lam).trans_le (Finset.single_le_sum
    (f := fun u => (μ u).toReal ^ lam) (fun u _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (Finset.mem_univ v))

/-- **Sharpened law.** Let $V$ be a finite set, $\mu$ a probability law on $V$ and $\lambda$ a real
number. The sharpened law gives $v$ the probability $\mu(v)^\lambda / \sum_u \mu(u)^\lambda$, where
$x^\lambda$ is the real power with $0^\lambda = 0$ for $\lambda \ne 0$ and $0^0 = 1$; the
denominator is positive. For $\lambda \ne 0$ a point of probability $0$ keeps the probability $0$,
for $\lambda = 0$ the sharpened law is uniform on $V$, and for $\lambda = 1$ it is $\mu$.

Source: introduced here. -/
noncomputable def sharpen (lam : ℝ) (μ : PMF V) : PMF V :=
  PMF.ofFintype (fun v => ENNReal.ofReal ((μ v).toReal ^ lam / powerSum lam μ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => div_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) (powerSum_pos lam μ).le, ← Finset.sum_div]
    exact (congrArg ENNReal.ofReal (div_self (powerSum_pos lam μ).ne')).trans ENNReal.ofReal_one)

/-- **Token-level law at an exponent.** Let $V$ be a finite vocabulary and, for every $t$ and every
sequence $h$ of $t$ tokens, let $\pi(\cdot \mid h)$ be a probability law on $V$, the law of the next
token after $h$. For a real number $\lambda$, the token-level law is the law of the answers of $T$
tokens written one token at a time, each next token being drawn from the law proportional to
$\pi(v \mid h)^\lambda$, with the real power, $0^\lambda = 0$ for $\lambda \ne 0$ and $0^0 = 1$. The
answer $o = (o_0, \dots, o_{T-1})$ has the probability
$\prod_t \pi(o_t \mid o_{<t})^\lambda / \sum_u \pi(u \mid o_{<t})^\lambda$.

Source: introduced here. -/
noncomputable def tokenLaw (lam : ℝ) (π : (t : ℕ) → (Fin t → V) → PMF V) (T : ℕ) :
    PMF (Fin T → V) :=
  seqLaw (fun t h => sharpen lam (π t h)) T

/-- **Answer-level law at an exponent.** Let $V$ be a finite vocabulary and, for every $t$ and every
sequence $h$ of $t$ tokens, let $\pi(\cdot \mid h)$ be a probability law on $V$, the law of the next
token after $h$; let $p$ be the law of the answers of $T$ tokens written one token at a time, so
that $p(o) = \prod_t \pi(o_t \mid o_{<t})$. For a real number $\lambda$, the answer-level law gives
the answer $o$ the probability $p(o)^\lambda / \sum_{o'} p(o')^\lambda$, with the real power,
$0^\lambda = 0$ for $\lambda \ne 0$ and $0^0 = 1$.

Source: introduced here. -/
noncomputable def answerLaw (lam : ℝ) (π : (t : ℕ) → (Fin t → V) → PMF V) (T : ℕ) :
    PMF (Fin T → V) :=
  sharpen lam (seqLaw π T)

/-- **Product of the normalizers along an answer.** Let $V$ be a finite vocabulary and, for every
$t$ and every sequence $h$ of $t$ tokens, let $\pi(\cdot \mid h)$ be a probability law on $V$, the
law of the next token after $h$. For a real number $\lambda$ and an answer $o = (o_0, \dots,
o_{T-1})$ of $T$ tokens, $W(o) = \prod_{t < T} \sum_{u \in V} \pi(u \mid o_{<t})^\lambda$, with the
real power, $0^\lambda = 0$ for $\lambda \ne 0$ and $0^0 = 1$.

Source: introduced here as notation. -/
noncomputable def pathWeight (lam : ℝ) (π : (t : ℕ) → (Fin t → V) → PMF V) (T : ℕ)
    (o : Fin T → V) : ℝ :=
  ∏ t : Fin T, powerSum lam (π t (Fin.take t t.isLt.le o))

-- The masses of the law proportional to `μ(v)^λ`.
private theorem sharpen_toReal (lam : ℝ) (μ : PMF V) (v : V) :
    (sharpen lam μ v).toReal = (μ v).toReal ^ lam / powerSum lam μ := by
  rw [sharpen, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) (powerSum_pos lam μ).le)]

-- The power of the probability of an answer is its probability under the token-level law times
-- the product of the normalizers along it.
private theorem seqLaw_rpow (lam : ℝ) (π : (t : ℕ) → (Fin t → V) → PMF V) (T : ℕ)
    (o : Fin T → V) :
    (seqLaw π T o).toReal ^ lam = (tokenLaw lam π T o).toReal * pathWeight lam π T o := by
  rw [tokenLaw, seqLaw_apply, seqLaw_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Real.finsetProd_rpow _ _ fun t _ => ENNReal.toReal_nonneg, pathWeight,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [sharpen_toReal, div_mul_cancel₀ _ (powerSum_pos _ _).ne']

-- The normalizer of a law raised to the power `0` is the number of points.
private theorem powerSum_zero (μ : PMF V) : powerSum 0 μ = Fintype.card V := by
  simp [powerSum]

/-- **For an exponent $\lambda > 0$, the law of the answers raised to the power $\lambda$ is the
law of the answers written with every next-token law raised to the power $\lambda$, reweighted by
the product $W(o)$ of the normalizers along the answer: $P_\lambda(o)\, Z = q_\lambda(o)\, W(o)$.
So the two laws agree exactly when $W(o) = Z$ for every possible answer, and for $\lambda \ge 1$
accepting $o$ with probability $W(o)$ turns the token-level law into the answer-level law.** Let
$V$ be a finite vocabulary and, for every $t$ and every sequence $h$ of $t$ tokens, let
$\pi(\cdot \mid h)$ be a probability law on $V$. Let $p(o) = \prod_t \pi(o_t \mid o_{<t})$ be the
law of the answers $o$ of $T$ tokens; for a real number $\lambda$, let $q_\lambda$ be the
token-level law, in which each next token is drawn from the law proportional to
$\pi(v \mid h)^\lambda$, and $P_\lambda$ the answer-level law, proportional to $p(o)^\lambda$. Here
$x^\lambda$ is the real power, with $0^\lambda = 0$ for $\lambda \ne 0$ and $0^0 = 1$. Let
$W(o) = \prod_t \sum_u \pi(u \mid o_{<t})^\lambda$ be the product of the normalizers along $o$ and
$Z = \sum_o p(o)^\lambda$. Then, for every real $\lambda$:

1. $P_\lambda(o)\, Z = q_\lambda(o)\, W(o)$ for every answer $o$;
2. $P_\lambda = q_\lambda$ if and only if $W(o) = Z$ for every answer $o$ with $p(o) > 0$;
3. $\sum_o P_\lambda(o) f(o) = \sum_o q_\lambda(o)\, (W(o) / Z)\, f(o)$ for every real function $f$
   of the answers;
4. if $\lambda \ge 1$, then $0 < W(o) \le 1$ for every answer $o$ and
   $\sum_o q_\lambda(o) W(o) = Z$.

Source: in substance, that sampling each next token at a low temperature differs from sampling the
answers with probabilities proportional to $p(o)^\lambda$ is in A. Karan and Y. Du, *Reasoning with
Sampling: Your Base Model is Smarter Than You Think*, 2025. Decoding methods that sharpen the
next-token laws, among them sampling at a low temperature, are the subject of A. Holtzman, J. Buys,
L. Du, M. Forbes and Y. Choi, *The Curious Case of Neural Text Degeneration*, International
Conference on Learning Representations, 2020. Derived here: the identity with the product of the
normalizers along the answer, the condition for equality of the two laws, and items 3 and 4, with
their proofs. -/
theorem answerLaw_and_tokenLaw (lam : ℝ) (π : (t : ℕ) → (Fin t → V) → PMF V) (T : ℕ) :
    (∀ o, (answerLaw lam π T o).toReal * powerSum lam (seqLaw π T) =
      (tokenLaw lam π T o).toReal * pathWeight lam π T o) ∧
    (answerLaw lam π T = tokenLaw lam π T ↔
      ∀ o, seqLaw π T o ≠ 0 → pathWeight lam π T o = powerSum lam (seqLaw π T)) ∧
    (∀ f : (Fin T → V) → ℝ, ∑ o, (answerLaw lam π T o).toReal * f o =
      ∑ o, (tokenLaw lam π T o).toReal * (pathWeight lam π T o / powerSum lam (seqLaw π T)) *
        f o) ∧
    (1 ≤ lam → (∀ o, 0 < pathWeight lam π T o ∧ pathWeight lam π T o ≤ 1) ∧
      ∑ o, (tokenLaw lam π T o).toReal * pathWeight lam π T o = powerSum lam (seqLaw π T)) := by
  set Z := powerSum lam (seqLaw π T) with hZ
  have hZ0 : 0 < Z := powerSum_pos _ _
  have hW0 : ∀ o, 0 < pathWeight lam π T o := fun o =>
    Finset.prod_pos fun t _ => powerSum_pos _ _
  have h1 : ∀ o, (answerLaw lam π T o).toReal * Z =
      (tokenLaw lam π T o).toReal * pathWeight lam π T o := fun o => by
    rw [answerLaw, sharpen_toReal, ← hZ, div_mul_cancel₀ _ hZ0.ne', seqLaw_rpow]
  -- where the two normalizers differ, the answer has probability `0` and `λ ≠ 0`
  have hzero : ∀ o, pathWeight lam π T o ≠ Z → (answerLaw lam π T o).toReal = 0 ∧
      (tokenLaw lam π T o).toReal = 0 ∨ seqLaw π T o ≠ 0 := by
    intro o hne
    by_cases hp : seqLaw π T o = 0
    · left
      have hlam : lam ≠ 0 := by
        rintro rfl
        apply hne
        simp only [pathWeight, hZ, powerSum_zero, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fun, Nat.cast_pow]
      have h0 : (seqLaw π T o).toReal ^ lam = 0 := by
        rw [hp, ENNReal.toReal_zero, Real.zero_rpow hlam]
      have ha : (answerLaw lam π T o).toReal = 0 := by
        rw [answerLaw, sharpen_toReal, h0, zero_div]
      refine ⟨ha, ?_⟩
      have := h1 o
      rw [ha, zero_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (hW0 o).ne'
    · exact Or.inr hp
  refine ⟨h1, ⟨fun h o hp => ?_, fun h => ?_⟩, fun f => ?_, fun hlam => ⟨fun o => ⟨hW0 o, ?_⟩, ?_⟩⟩
  · -- if the two laws agree, the normalizers agree where the answer is possible
    have hq : (tokenLaw lam π T o).toReal ≠ 0 := by
      rw [← h]
      intro h0
      have : (seqLaw π T o).toReal ^ lam = 0 := by
        rw [answerLaw, sharpen_toReal, div_eq_zero_iff] at h0
        exact h0.resolve_right hZ0.ne'
      exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hp (PMF.apply_ne_top _ _)) lam).ne' this
    have := h1 o
    rw [h] at this
    exact (mul_left_cancel₀ hq this).symm
  · refine PMF.ext fun o => ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    by_cases hW : pathWeight lam π T o = Z
    · have := h1 o
      rw [hW] at this
      exact mul_right_cancel₀ hZ0.ne' this
    · rcases hzero o hW with ⟨ha, hq⟩ | hp
      · rw [ha, hq]
      · exact absurd (h o hp) hW
  · refine Finset.sum_congr rfl fun o _ => ?_
    rw [mul_div_assoc', ← h1, mul_div_cancel_right₀ _ hZ0.ne']
  · refine Finset.prod_le_one₀ (fun t _ => (powerSum_pos _ _).le) fun t _ => ?_
    calc powerSum lam (π t (Fin.take t t.isLt.le o))
        ≤ ∑ u, (π t (Fin.take t t.isLt.le o) u).toReal :=
          Finset.sum_le_sum fun u _ => by
            have h0 := (ENNReal.toReal_nonneg : 0 ≤ (π t (Fin.take t t.isLt.le o) u).toReal)
            have h1' : (π t (Fin.take t t.isLt.le o) u).toReal ≤ 1 :=
              ENNReal.toReal_le_of_le_ofReal zero_le_one (by
                rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
            simpa using Real.rpow_le_rpow_of_exponent_ge' h0 h1' zero_le_one hlam
      _ = 1 := sum_toReal_eq_one _
  · simp only [← h1, ← Finset.sum_mul, sum_toReal_eq_one, one_mul]

/-- **The probability of a most likely answer under the answer-level law does not decrease when
$\lambda > 0$ grows.** Let $V$ be a finite vocabulary and, for every $t$ and every sequence $h$ of
$t$ tokens, let $\pi(\cdot \mid h)$ be a probability law on $V$. Let $p$ be the law of the answers
of $T$ tokens written one token at a time, and for $\lambda > 0$ let $P_\lambda$ be the answer-level
law, which gives the answer $o$ the probability $p(o)^\lambda / \sum_{o'} p(o')^\lambda$. If
$o^\ast$ is a most likely answer, with $p(o) \le p(o^\ast)$ for every answer $o$, then
$\lambda \mapsto P_\lambda(o^\ast)$ is nondecreasing on $(0, \infty)$.

Source: derived here. Decoding methods that sharpen the next-token laws, among them sampling at a
low temperature, are the subject of A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious
Case of Neural Text Degeneration*, International Conference on Learning Representations, 2020 (not
read; unverified). -/
theorem answerLaw_monotoneOn (π : (t : ℕ) → (Fin t → V) → PMF V) (T : ℕ) (o : Fin T → V)
    (ho : ∀ o', seqLaw π T o' ≤ seqLaw π T o) :
    MonotoneOn (fun lam => (answerLaw lam π T o).toReal) (Set.Ioi 0) := by
  set p := fun o' => (seqLaw π T o').toReal with hp
  have hp0 : ∀ o', 0 ≤ p o' := fun o' => ENNReal.toReal_nonneg
  have hmax : ∀ o', p o' ≤ p o := fun o' =>
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) (ho o')
  have hpos : 0 < p o := by
    obtain ⟨o', ho'⟩ := (seqLaw π T).support_nonempty
    exact (ENNReal.toReal_pos ho' (PMF.apply_ne_top _ _)).trans_le (hmax o')
  -- the inverse of the probability is a sum of powers of ratios at most one
  have hinv : ∀ lam : ℝ, (answerLaw lam π T o).toReal =
      1 / ∑ o', (p o' / p o) ^ lam := by
    intro lam
    rw [answerLaw, sharpen_toReal, powerSum]
    simp only [Real.div_rpow (hp0 _) hpos.le, ← Finset.sum_div]
    change p o ^ lam / ∑ o', p o' ^ lam = 1 / ((∑ o', p o' ^ lam) / p o ^ lam)
    rw [one_div_div]
  intro a ha b hb hab
  simp only
  rw [hinv a, hinv b]
  have hsum_pos : ∀ lam : ℝ, 0 < ∑ o', (p o' / p o) ^ lam := fun lam =>
    (Real.rpow_pos_of_pos (div_pos hpos hpos) lam).trans_le (Finset.single_le_sum
      (f := fun o' => (p o' / p o) ^ lam) (fun o' _ => Real.rpow_nonneg
        (div_nonneg (hp0 _) hpos.le) _) (Finset.mem_univ o))
  refine one_div_le_one_div_of_le (hsum_pos b) (Finset.sum_le_sum fun o' _ => ?_)
  exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (hp0 _) hpos.le)
    ((div_le_one hpos).2 (hmax o')) (le_of_lt ha) hab

/-! ### An example -/

/-- **Law of the first token in the example.** For a natural number $n$, the law on the $n + 2$
tokens $0, 1, \dots, n + 1$ that gives the token $0$ the probability $3/5$, the token $1$ the
probability $2/5$, and the other tokens the probability $0$.

Source: introduced here. -/
noncomputable def firstLaw (n : ℕ) : PMF (Fin (n + 2)) :=
  PMF.ofFintype (fun v => ENNReal.ofReal (if v = 0 then 3 / 5 else if v = 1 then 2 / 5 else 0))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => by split_ifs <;> norm_num,
        Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.succ_ne_zero, Fin.succ_zero_eq_one, ite_true, ite_false, Fin.succ_succ_ne_one,
        Finset.sum_const_zero, add_zero]
      norm_num)

/-- **Next-token laws of the example.** On the vocabulary of the $n + 2$ tokens $0, 1, \dots, n +
1$: the first token is $0$ with probability $3/5$ and $1$ with probability $2/5$; after the first
token $0$ the second token is uniform on the $n + 2$ tokens; after any other first token it is $0$;
and every later token is $0$.

Source: introduced here. -/
noncomputable def examplePolicy (n : ℕ) : (t : ℕ) → (Fin t → Fin (n + 2)) → PMF (Fin (n + 2))
  | 0, _ => firstLaw n
  | 1, h => if h 0 = 0 then PMF.uniformFintype (Fin (n + 2)) else PMF.pure 0
  | _ + 2, _ => PMF.pure 0

-- The masses of the first-token law.
private theorem firstLaw_toReal (n : ℕ) (v : Fin (n + 2)) :
    (firstLaw n v).toReal = if v = 0 then 3 / 5 else if v = 1 then 2 / 5 else 0 := by
  rw [firstLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

omit [Fintype V] in
-- The probability of an answer of two tokens.
private theorem seqLaw_two (π : (t : ℕ) → (Fin t → V) → PMF V) (o : Fin 2 → V) :
    seqLaw π 2 o = π 0 (fun i => i.elim0) (o 0) * π 1 (fun _ => o 0) (o 1) := by
  rw [seqLaw_apply, Fin.prod_univ_two]
  congr 2
  · exact congrArg _ (funext fun i => i.elim0)
  · exact congrArg (π 1) (funext fun i => by fin_cases i; rfl)

-- The probabilities of the answers of the example.
private theorem seqLaw_example (n : ℕ) (o : Fin 2 → Fin (n + 2)) :
    (seqLaw (examplePolicy n) 2 o).toReal =
      (if o 0 = 0 then 3 / 5 else if o 0 = 1 then 2 / 5 else 0) *
        (if o 0 = 0 then 1 / ((n + 2 : ℕ) : ℝ) else if o 1 = 0 then 1 else 0) := by
  rw [seqLaw_two, ENNReal.toReal_mul]
  change (firstLaw n (o 0)).toReal * ((if o 0 = 0 then PMF.uniformFintype (Fin (n + 2)) else
    PMF.pure 0) (o 1)).toReal = _
  rw [firstLaw_toReal]
  congr 1
  split_ifs with h0 h1
  · rw [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, one_div,
      ENNReal.toReal_natCast]
  · simp [PMF.pure_apply, h1]
  · simp [PMF.pure_apply, h1]

omit [Fintype V] in
-- The sums over the answers of two tokens.
private theorem sum_two_tokens {M : Type*} [AddCommMonoid M] [Fintype V] (F : (Fin 2 → V) → M) :
    ∑ o, F o = ∑ a, ∑ b, F ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => V).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg F ?_
  exact funext fun i => by fin_cases i <;> rfl

-- A point mass raised to a nonzero power has the normalizer `1`.
private theorem powerSum_pure {lam : ℝ} (hlam : lam ≠ 0) (a : V) :
    powerSum lam (PMF.pure a) = 1 := by
  classical
  simp only [powerSum, PMF.pure_apply]
  rw [Finset.sum_eq_single a (fun u _ hu => by simp [hu, Real.zero_rpow hlam]) (by simp)]
  simp

-- The normalizer of the first-token law.
private theorem powerSum_firstLaw (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    powerSum lam (firstLaw n) = (3 / 5) ^ lam + (2 / 5) ^ lam := by
  simp only [powerSum, firstLaw_toReal]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero, Fin.succ_succ_ne_one, Real.zero_rpow hlam]

-- The normalizer of the law of the answers of the example.
private theorem powerSum_seqLaw_example (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    powerSum lam (seqLaw (examplePolicy n) 2) =
      ((n + 2 : ℕ) : ℝ) * (3 / 5 * (1 / ((n + 2 : ℕ) : ℝ))) ^ lam + (2 / 5) ^ lam := by
  have h10 : (1 : Fin (n + 2)) ≠ 0 := by simp
  rw [powerSum, sum_two_tokens]
  simp only [seqLaw_example, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_eq_add (0 : Fin (n + 2)) 1 h10.symm (fun a _ ⟨ha0, ha1⟩ => by
    simp [ha0, ha1, Real.zero_rpow hlam]) (by simp) (by simp)]
  simp only [ite_true, h10, ite_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Finset.sum_eq_single (0 : Fin (n + 2)) (fun b _ hb => by simp [hb, Real.zero_rpow hlam])
    (by simp)]
  simp

-- The two formulas of the example in a form that shows their variation.
private theorem token_formula (lam : ℝ) :
    (2 : ℝ) ^ lam / (2 ^ lam + 3 ^ lam) = 1 / (1 + (3 / 2) ^ lam) := by
  have h2 : (0 : ℝ) < 2 ^ lam := Real.rpow_pos_of_pos two_pos lam
  rw [Real.div_rpow (by norm_num) (by norm_num)]
  field_simp

private theorem answer_formula {m : ℝ} (hm : 0 < m) (lam : ℝ) :
    (2 : ℝ) ^ lam / (2 ^ lam + m ^ (1 - lam) * 3 ^ lam) = 1 / (1 + m * (3 / (2 * m)) ^ lam) := by
  have h2 : (0 : ℝ) < 2 ^ lam := Real.rpow_pos_of_pos two_pos lam
  have hml : 0 < m ^ lam := Real.rpow_pos_of_pos hm lam
  rw [Real.rpow_sub hm, Real.rpow_one, Real.div_rpow (by norm_num) (by positivity),
    Real.mul_rpow (by norm_num) hm.le]
  field_simp

/-- **The probability of the most likely answer under the token-level law can decrease to $0$: with
$A$ first with probability $3/5$ and then one of $m \ge 2$ equally likely tokens, or $B$ first with
probability $2/5$ and then one sure token, the most likely answer has probability $2/5$, its
token-level probability $2^\lambda / (2^\lambda + 3^\lambda)$ strictly decreases to $0$ and its
answer-level probability $2^\lambda / (2^\lambda + m^{1 - \lambda} 3^\lambda)$ strictly increases to
$1$ as $\lambda > 0$ grows.** Let the vocabulary have $m = n + 2$ tokens, among them $A$ and $B$,
and let the answers have two tokens. The first token is $A$ with probability $3/5$ and $B$ with
probability $2/5$; after $A$ the second token is uniform on the $m$ tokens, and after $B$ (or any
other first token) it is $A$. For $\lambda > 0$ let $q_\lambda$ be the token-level law, in which
each next token is drawn from the law proportional to $\pi(v \mid h)^\lambda$, and $P_\lambda$ the
answer-level law, proportional to $p(o)^\lambda$, where $p$ is the law of the answers. Let
$o^\ast = (B, A)$. Then:

1. $o^\ast$ is a most likely answer, and $p(o^\ast) = 2/5$;
2. for $\lambda > 0$, $q_\lambda(o^\ast) = 2^\lambda / (2^\lambda + 3^\lambda)$ and
   $P_\lambda(o^\ast) = 2^\lambda / (2^\lambda + m^{1 - \lambda} 3^\lambda)$;
3. $\lambda \mapsto q_\lambda(o^\ast)$ strictly decreases on $(0, \infty)$ and tends to $0$;
4. $\lambda \mapsto P_\lambda(o^\ast)$ strictly increases on $(0, \infty)$ and tends to $1$.

Source: in substance, that sampling each next token at a low temperature differs from sampling the
answers with probabilities proportional to $p(o)^\lambda$ is in A. Karan and Y. Du, *Reasoning with
Sampling: Your Base Model is Smarter Than You Think*, 2025. Decoding methods that sharpen the
next-token laws, among them sampling at a low temperature, are the subject of A. Holtzman, J. Buys,
L. Du, M. Forbes and Y. Choi, *The Curious Case of Neural Text Degeneration*, International
Conference on Learning Representations, 2020. Derived here: this example with its constants, with
the proof. -/
theorem tokenLaw_examplePolicy (n : ℕ) :
    (∀ o, seqLaw (examplePolicy n) 2 o ≤ seqLaw (examplePolicy n) 2 ![1, 0]) ∧
    (seqLaw (examplePolicy n) 2 ![1, 0]).toReal = 2 / 5 ∧
    (∀ lam, 0 < lam → (tokenLaw lam (examplePolicy n) 2 ![1, 0]).toReal =
      2 ^ lam / (2 ^ lam + 3 ^ lam) ∧
      (answerLaw lam (examplePolicy n) 2 ![1, 0]).toReal =
        2 ^ lam / (2 ^ lam + ((n + 2 : ℕ) : ℝ) ^ (1 - lam) * 3 ^ lam)) ∧
    StrictAntiOn (fun lam => (tokenLaw lam (examplePolicy n) 2 ![1, 0]).toReal) (Set.Ioi 0) ∧
    Tendsto (fun lam => (tokenLaw lam (examplePolicy n) 2 ![1, 0]).toReal) atTop (𝓝 0) ∧
    StrictMonoOn (fun lam => (answerLaw lam (examplePolicy n) 2 ![1, 0]).toReal) (Set.Ioi 0) ∧
    Tendsto (fun lam => (answerLaw lam (examplePolicy n) 2 ![1, 0]).toReal) atTop (𝓝 1) := by
  have h10 : (1 : Fin (n + 2)) ≠ 0 := by simp
  set m : ℝ := ((n + 2 : ℕ) : ℝ) with hm_def
  have hm2 : (2 : ℝ) ≤ m := by rw [hm_def]; push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hm : 0 < m := by linarith
  have hstar : (seqLaw (examplePolicy n) 2 ![1, 0]).toReal = 2 / 5 := by
    rw [seqLaw_example]
    simp [h10]
  -- the formulas for a positive exponent
  have hformula : ∀ lam : ℝ, 0 < lam →
      (tokenLaw lam (examplePolicy n) 2 ![1, 0]).toReal = 2 ^ lam / (2 ^ lam + 3 ^ lam) ∧
      (answerLaw lam (examplePolicy n) 2 ![1, 0]).toReal =
        2 ^ lam / (2 ^ lam + m ^ (1 - lam) * 3 ^ lam) := by
    intro lam hlam
    have hl : lam ≠ 0 := hlam.ne'
    have h5 : (0 : ℝ) < 5 ^ lam := Real.rpow_pos_of_pos (by norm_num) lam
    have hml : 0 < m ^ lam := Real.rpow_pos_of_pos hm lam
    constructor
    · rw [tokenLaw, seqLaw_two, ENNReal.toReal_mul]
      change (sharpen lam (firstLaw n) 1).toReal * (sharpen lam
        (if (1 : Fin (n + 2)) = 0 then PMF.uniformFintype (Fin (n + 2)) else PMF.pure 0)
          0).toReal = _
      rw [ite_eq_right h10, sharpen_toReal, sharpen_toReal, powerSum_pure hl,
        powerSum_firstLaw n hl, firstLaw_toReal]
      simp only [h10, ite_false, ite_true, PMF.pure_apply, ENNReal.toReal_one, Real.one_rpow,
        div_one, mul_one]
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num)]
      field_simp
      ring
    · rw [answerLaw, sharpen_toReal, hstar, powerSum_seqLaw_example n hl, ← hm_def,
        Real.div_rpow (by norm_num) (by norm_num), Real.mul_rpow (by norm_num) (by positivity),
        Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow zero_le_one hm.le, Real.one_rpow,
        Real.rpow_sub hm, Real.rpow_one]
      field_simp
      ring
  -- the shapes of the two formulas
  have htok : ∀ lam : ℝ, 0 < lam → (tokenLaw lam (examplePolicy n) 2 ![1, 0]).toReal =
      1 / (1 + (3 / 2) ^ lam) := fun lam hlam => by rw [(hformula lam hlam).1, token_formula]
  have hans : ∀ lam : ℝ, 0 < lam → (answerLaw lam (examplePolicy n) 2 ![1, 0]).toReal =
      1 / (1 + m * (3 / (2 * m)) ^ lam) := fun lam hlam => by
    rw [(hformula lam hlam).2, answer_formula hm]
  have hr0 : 0 < 3 / (2 * m) := by positivity
  have hr1 : 3 / (2 * m) < 1 := by rw [div_lt_one (by positivity)]; linarith
  refine ⟨fun o => ?_, hstar, hformula, fun x hx y hy hxy => ?_, ?_, fun x hx y hy hxy => ?_, ?_⟩
  · rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hstar,
      seqLaw_example]
    have hinv : 1 / m ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hm2
    rw [← hm_def]
    split_ifs
    · linarith
    all_goals norm_num
  · simp only
    rw [htok x hx, htok y hy]
    exact one_div_lt_one_div_of_lt (by positivity) (by
      linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3 / 2) hxy])
  · have hlim : Tendsto (fun lam : ℝ => 1 / (1 + (3 / 2 : ℝ) ^ lam)) atTop (𝓝 0) := by
      simp only [one_div]
      exact (tendsto_atTop_add_const_left _ 1
        (tendsto_rpow_atTop_of_base_gt_one _ (by norm_num))).inv_tendsto_atTop
    exact hlim.congr' ((eventually_gt_atTop 0).mono fun lam hlam => (htok lam hlam).symm)
  · simp only
    rw [hans x hx, hans y hy]
    exact one_div_lt_one_div_of_lt (by positivity) (by
      nlinarith [Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 hxy])
  · have hlim : Tendsto (fun lam : ℝ => 1 / (1 + m * (3 / (2 * m)) ^ lam)) atTop (𝓝 1) := by
      have h := ((tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hr1).const_mul m).const_add 1
      rw [mul_zero, add_zero] at h
      simpa using h.inv₀ one_ne_zero
    exact hlim.congr' ((eventually_gt_atTop 0).mono fun lam hlam => (hans lam hlam).symm)

end Cslib.MachineLearning.TemperaturePerToken
