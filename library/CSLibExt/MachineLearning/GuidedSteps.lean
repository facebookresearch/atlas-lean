/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.TokenLevelKL
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import CSLibExt.MachineLearning.GraphicalModels.BayesianNetwork
import MathlibExt.Analysis.MonotonePowerSumInequalities
import MathlibExt.Probability.FiniteProbability

/-!
# Guiding each step is not guiding the whole answer

A language model writes an answer token by token: after the tokens $h$ already written, the next
token is $a$ with probability $\pi(a \mid h)$, and an answer $x = (x_0, \dots, x_{T-1})$ has the
probability $p(x) = \prod_t \pi(x_t \mid x_{<t})$. A second model gives, for every prefix $h$, the
probability $l(h) \in [0, 1]$ that the answer is right in the end; it is exact: $l(x)$ is the
probability that the answer $x$ is right and $l(h) = \sum_a \pi(a \mid h)\, l(ha)$ for every prefix
$h$ of fewer than $T$ tokens. A learned, inexact success model is not treated. One can push the
answers towards success with a strength $s \ge 0$ in two ways:

* for the whole answer, by drawing $x$ with probability proportional to $p(x)\, l(x)^s$;
* step by step, by drawing each next token $a$ after $h$ with probability proportional to
  $\pi(a \mid h)\, l(ha)^s$.

The powers are real powers, with $0^0 = 1$ and $0^s = 0$ for $s \ne 0$. Where no next token of
positive probability can succeed, the step-by-step law keeps the next-token law of the model, and
when no answer of positive probability can be right, the whole-answer law is the law of the
answers.

* `guide`, `stepLaw`, `answerLaw`: the reweighted law of one draw, the step-by-step guided law and
  the whole-answer guided law.
* `guided_laws`: at strength $0$ both guided laws are the law of the answers, and at strength $1$
  both are the law of the answer given that it is right, $p(x)\, l(x) / l(\emptyset)$, when
  $l(\emptyset) > 0$.
* `answerLaw_success_monotoneOn`: the probability that an answer of the whole-answer guided law is
  right does not decrease with the strength $s \ge 0$.
* `stepLaw_success_ge`: guiding every step never does worse on average than not guiding: an answer
  of the step-by-step guided law is right with probability at least $l(\emptyset)$ for every
  $s \ge 0$.
* `success_example`: in an example the success strictly decreases with the strength $s > 0$ step by
  step, and strictly increases for the whole answer.

**Reading.** At strength $1$ the two methods agree when $l(\emptyset)>0$. In the example every
strength above $1$ is worse than strength $1$ step by step and better for the whole answer. The
first prefix has mean success $3/5$, the other $1/2$ although one of its continuations has success
$1$. Nothing is claimed on learned success models or on continuous outputs.

## References

* K. Yang and D. Klein, *FUDGE: Controlled Text Generation With Future Discriminators*, Conference
  of the North American Chapter of the Association for Computational Linguistics, 2021, Section 3
  (not read; unverified)
* P. Dhariwal and A. Nichol, *Diffusion Models Beat GANs on Image Synthesis*, Advances in Neural
  Information Processing Systems, 2021, Section 4.3 (not read; unverified)
* W. Xie, P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, *Improving marginal likelihood estimation for
  Bayesian phylogenetic model selection*, Syst. Biol. 60 (2011) 150–160 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.GuidedSteps

open TokenLevelKL Filter Topology MathlibExt.Probability.FiniteProbability

variable {V : Type*} [Fintype V]

/-- **Guided law.** Let $X$ be a finite set, $\mu$ a probability law on $X$, $f$ a function from
$X$ to $[0, 1]$ and $s$ a real number, the strength. The guided law gives $a$ the probability
$\mu(a)\, f(a)^s / \sum_b \mu(b)\, f(b)^s$, with the real power, $0^0 = 1$ and $0^s = 0$ for every
$s \ne 0$. When the denominator is $0$, which happens only for $s \ne 0$ when $f$ vanishes at every
point of positive probability, the guided law is $\mu$ itself.

Source: for $0 \le s \le 1$ and a positive denominator this is the power posterior with prior $\mu$
and likelihood $f$: W. Xie, P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, *Improving marginal
likelihood estimation for Bayesian phylogenetic model selection*, Syst. Biol. 60 (2011) 150–160,
Methods, section Steppingstone Sampling, first display (not read; unverified). For $s > 1$ it is the
target that P. Dhariwal and A. Nichol, *Diffusion Models Beat GANs on Image Synthesis*, Advances in
Neural Information Processing Systems, 2021, Section 4.3 (not read; unverified), describe for a
scaled classifier gradient: the classifier probability raised to the power $s$ and renormalized. The
formula is used here for all real strengths, with a return to the prior at zero denominator. -/
noncomputable def guide {X : Type*} [Fintype X] (s : ℝ) (μ : PMF X) (f : X → unitInterval) :
    PMF X :=
  if h : ∑ a, (μ a).toReal * (f a : ℝ) ^ s = 0 then μ else
    PMF.ofFintype (fun a => ENNReal.ofReal
      ((μ a).toReal * (f a : ℝ) ^ s / ∑ b, (μ b).toReal * (f b : ℝ) ^ s)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => div_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (f a).2.1 _)) (Finset.sum_nonneg fun b _ => mul_nonneg
          ENNReal.toReal_nonneg (Real.rpow_nonneg (f b).2.1 _)), ← Finset.sum_div,
        div_self h, ENNReal.ofReal_one])

/-- **Step-by-step guided law.** For a finite vocabulary $V$ and each prefix $h$, let $\pi(\cdot
\mid h)$ be the next-token law on $V$ and $l(h) \in [0,1]$ a success score. The definition does not
require consistency of these scores. For a real number $s$, the step-by-step guided law is the law
of the answers of $T$ tokens written one token at a time, each next token $a$ after $h$ being drawn
with probability proportional to $\pi(a \mid h)\, l(ha)^s$, with the real power, $0^0 = 1$ and
$0^s = 0$ for every $s \ne 0$. Where no next token of positive probability has positive success and
$s \ne 0$, the next token is drawn from $\pi(\cdot \mid h)$.

Source: the next-token reweighting at strength $1$ is the conditioning rule of K. Yang and D. Klein,
*FUDGE: Controlled Text Generation With Future Discriminators*, Conference of the North American
Chapter of the Association for Computational Linguistics, 2021, Section 3 (not read; unverified).
Here the rule is iterated for a fixed number of tokens with a real exponent and a fallback to the
original law at zero total weight. -/
noncomputable def stepLaw (s : ℝ) (π : (t : ℕ) → (Fin t → V) → PMF V)
    (l : (t : ℕ) → (Fin t → V) → unitInterval) (T : ℕ) : PMF (Fin T → V) :=
  seqLaw (fun t h => guide s (π t h) fun a => l (t + 1) (Fin.snoc (α := fun _ => V) h a)) T

/-- **Whole-answer guided law.** Let $V$ be a finite vocabulary and, for every $t$ and every
sequence $h$ of $t$ tokens, let $\pi(\cdot \mid h)$ be a probability law on $V$; let $p$ be the law
of the answers of $T$ tokens written one token at a time, and $l(x) \in [0, 1]$ the probability
that the answer $x$ is right. For a real number $s$, the whole-answer guided law gives $x$ the
probability $p(x)\, l(x)^s / \sum_y p(y)\, l(y)^s$, with the real power, $0^0 = 1$ and $0^s = 0$
for every $s \ne 0$; it is $p$ when the denominator is $0$.

Source: for $0 \le s \le 1$ and a positive denominator this is the power posterior with prior $p$
and likelihood $l$: W. Xie, P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, *Improving marginal
likelihood estimation for Bayesian phylogenetic model selection*, Syst. Biol. 60 (2011) 150–160,
Methods, section Steppingstone Sampling, first display (not read; unverified). For $s > 1$ it is the
target that P. Dhariwal and A. Nichol, *Diffusion Models Beat GANs on Image Synthesis*, Advances in
Neural Information Processing Systems, 2021, Section 4.3 (not read; unverified), describe for a
scaled classifier gradient. The formula is used here for all real strengths, with a return to $p$ at
zero denominator. -/
noncomputable def answerLaw (s : ℝ) (π : (t : ℕ) → (Fin t → V) → PMF V)
    (l : (t : ℕ) → (Fin t → V) → unitInterval) (T : ℕ) : PMF (Fin T → V) :=
  guide s (seqLaw π T) (l T)

/-- **Probabilities of a guided law.** Let $X$ be a finite set, $\mu$ a probability law on $X$, $f$
a function from $X$ to $[0, 1]$ and $s$ a real number. With real powers, $0^0=1$ and $0^s=0$ for $s
\ne 0$, the guided law gives $a$ the probability $\mu(a)\, f(a)^s / \sum_b \mu(b)\, f(b)^s$ when the
denominator is not $0$, and $\mu(a)$ when it is $0$.

Source: for $0 \le s \le 1$ and a positive denominator this is the finite power posterior formula of
W. Xie, P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, *Improving marginal likelihood estimation for
Bayesian phylogenetic model selection*, Syst. Biol. 60 (2011) 150–160, Methods, section
Steppingstone Sampling, first display (not read; unverified). The zero-denominator branch uses the
prior here. -/
theorem guide_toReal {X : Type*} [Fintype X] (s : ℝ) (μ : PMF X) (f : X → unitInterval)
    (a : X) : (guide s μ f a).toReal = if ∑ b, (μ b).toReal * (f b : ℝ) ^ s = 0 then
      (μ a).toReal else (μ a).toReal * (f a : ℝ) ^ s / ∑ b, (μ b).toReal * (f b : ℝ) ^ s := by
  rw [guide]
  split_ifs with h
  · rfl
  · rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (f a).2.1 _)) (Finset.sum_nonneg fun b _ => mul_nonneg
        ENNReal.toReal_nonneg (Real.rpow_nonneg (f b).2.1 _)))]

-- The guided law of strength `0` is the law itself.
private theorem guide_zero {X : Type*} [Fintype X] (μ : PMF X) (f : X → unitInterval) :
    guide 0 μ f = μ := by
  refine PMF.ext fun a => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    guide_toReal]
  simp [Real.rpow_zero, sum_toReal_eq_one]

-- A stronger guidance never lowers the mean of the guiding function: the weighted Chebyshev
-- inequality with the weights `μ f^s` and the functions `f` and `f^(s' - s)`.
private theorem guide_mean_mono {X : Type*} [Fintype X] (μ : PMF X) (f : X → unitInterval)
    {s s' : ℝ} (hs : 0 ≤ s) (hss' : s ≤ s') :
    ∑ a, (guide s μ f a).toReal * f a ≤ ∑ a, (guide s' μ f a).toReal * f a := by
  rcases hss'.eq_or_lt with rfl | hlt
  · exact le_rfl
  set d := s' - s with hd
  have hd0 : 0 < d := sub_pos.2 hlt
  have hs'0 : s' ≠ 0 := (hs.trans_lt hlt).ne'
  have hf0 : ∀ a, 0 ≤ (f a : ℝ) := fun a => (f a).2.1
  -- the weights of strength `s'` are those of strength `s` times `f ^ d`
  have hsplit : ∀ a, (f a : ℝ) ^ s' = (f a : ℝ) ^ s * (f a : ℝ) ^ d := fun a => by
    rw [← Real.rpow_add' (hf0 a) (by rw [hd]; ring_nf; exact hs'0)]
    congr 1; rw [hd]; ring
  obtain ⟨w, hw⟩ : ∃ w : X → ℝ, ∀ a, w a = (μ a).toReal * (f a : ℝ) ^ s := ⟨_, fun _ => rfl⟩
  have hw0 : ∀ a, 0 ≤ w a := fun a => by
    rw [hw]; exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hf0 a) _)
  have hw' : ∀ a, (μ a).toReal * (f a : ℝ) ^ s' = w a * (f a : ℝ) ^ d := fun a => by
    rw [hsplit, hw]; ring
  simp only [guide_toReal, hw', ← hw]
  by_cases hN' : ∑ b, w b * (f b : ℝ) ^ d = 0
  · -- every weight of strength `s'` vanishes: `μ` charges only zeros of `f`
    have hz : ∀ a, (μ a).toReal * (f a : ℝ) = 0 := fun a => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        mul_nonneg (hw0 b) (Real.rpow_nonneg (hf0 b) _)).1 hN' a (Finset.mem_univ a)
      rw [← hw' a] at h1
      rcases mul_eq_zero.1 h1 with h | h
      · rw [h, zero_mul]
      · rw [(Real.rpow_eq_zero_iff_of_nonneg (hf0 a)).1 h |>.1, mul_zero]
    have hz' : ∀ a, w a * (f a : ℝ) = 0 := fun a => by
      rw [hw]
      have := hz a
      rcases mul_eq_zero.1 this with h | h
      · simp only [h, zero_mul]
      · simp only [h, mul_zero]
    have hR : ∑ a, (μ a).toReal * (f a : ℝ) = 0 := Finset.sum_eq_zero fun a _ => hz a
    simp only [hN', ↓reduceIte, hR]
    by_cases hN : ∑ b, w b = 0
    · simp only [hN, ↓reduceIte, hR, le_refl]
    · simp only [hN, ↓reduceIte, div_mul_eq_mul_div, hz', Finset.sum_const_zero, zero_div,
        le_refl]
  · have hN : ∑ b, w b ≠ 0 := by
      intro hN
      apply hN'
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun b _ => hw0 b).1 hN a (Finset.mem_univ a),
        zero_mul]
    have hNpos : 0 < ∑ b, w b := lt_of_le_of_ne (Finset.sum_nonneg fun b _ => hw0 b) (Ne.symm hN)
    have hN'pos : 0 < ∑ b, w b * (f b : ℝ) ^ d := lt_of_le_of_ne
      (Finset.sum_nonneg fun b _ => mul_nonneg (hw0 b) (Real.rpow_nonneg (hf0 b) _))
      (Ne.symm hN')
    simp only [hN', hN, ↓reduceIte, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_le_div_iff₀ hNpos hN'pos]
    have hmono : MonovaryOn (fun a => (f a : ℝ)) (fun a => (f a : ℝ) ^ d)
        (Finset.univ : Finset X) := fun i _ j _ hij => by
      by_contra hji
      push Not at hji
      exact absurd hij (not_lt.2 (Real.rpow_le_rpow (hf0 j) hji.le hd0.le))
    have hC := MetaMathlibExt.MonovaryOn.sum_mul_mul_sum_mul_le_sum_mul_sum_mul_mul hmono
      (w := w) fun a _ => hw0 a
    calc (∑ a, w a * (f a : ℝ)) * ∑ b, w b * (f b : ℝ) ^ d
        ≤ (∑ a, w a) * ∑ a, w a * (f a : ℝ) * (f a : ℝ) ^ d := hC
      _ = (∑ a, w a * (f a : ℝ) ^ d * (f a : ℝ)) * ∑ b, w b := by
          rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun a _ => by ring

-- A mean after one more token: first the prefix of length `t`, then the next token.
private theorem sum_seqLaw_succ (g : (t : ℕ) → (Fin t → V) → PMF V) (t : ℕ)
    (F : (Fin (t + 1) → V) → ℝ) :
    ∑ o, (seqLaw g (t + 1) o).toReal * F o = ∑ h, (seqLaw g t h).toReal *
      ∑ a, (g t h a).toReal * F (Fin.snoc (α := fun _ => V) h a) := by
  rw [GraphicalModels.sum_snoc]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [seqLaw_succ_snoc, ENNReal.toReal_mul, mul_assoc]

-- The mean of a function of the empty prefix.
private theorem sum_seqLaw_zero (g : (t : ℕ) → (Fin t → V) → PMF V) (F : (Fin 0 → V) → ℝ) :
    ∑ h, (seqLaw g 0 h).toReal * F h = F fun i => i.elim0 := by
  rw [Fintype.sum_unique]
  have : (default : Fin 0 → V) = fun i => i.elim0 := funext fun i => i.elim0
  rw [this, seqLaw, PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one, one_mul]

-- Under a consistent success model, the mean success of the prefix after `t ≤ T` steps of the
-- model is the success of the empty prefix, and it does not decrease under guidance.
private theorem mean_prefix (π : (t : ℕ) → (Fin t → V) → PMF V)
    (l : (t : ℕ) → (Fin t → V) → unitInterval) (T : ℕ)
    (hl : ∀ t < T, ∀ h : Fin t → V, (l t h : ℝ) =
      ∑ a, (π t h a).toReal * l (t + 1) (Fin.snoc (α := fun _ => V) h a)) {s : ℝ} (hs : 0 ≤ s) :
    ∀ t ≤ T, ∑ h, (seqLaw π t h).toReal * l t h = l 0 (fun i => i.elim0) ∧
      (l 0 fun i => i.elim0 : ℝ) ≤ ∑ h, (seqLaw (fun t h => guide s (π t h) fun a =>
        l (t + 1) (Fin.snoc (α := fun _ => V) h a)) t h).toReal * l t h := by
  intro t ht
  induction t with
  | zero => exact ⟨sum_seqLaw_zero _ _, (sum_seqLaw_zero _ (fun h => (l 0 h : ℝ))).ge⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le ht)
    refine ⟨?_, ?_⟩
    · rw [sum_seqLaw_succ, ← ih1]
      exact Finset.sum_congr rfl fun h _ => by rw [hl t ht h]
    · rw [sum_seqLaw_succ]
      refine ih2.trans (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_
        ENNReal.toReal_nonneg)
      have := guide_mean_mono (π t h) (fun a => l (t + 1) (Fin.snoc (α := fun _ => V) h a))
        le_rfl hs
      rw [guide_zero] at this
      rw [hl t ht h]
      exact this

/-- **At strength $0$ both guided laws are the law of the answers, and at strength $1$, for a
consistent success model with $l(\emptyset) > 0$, both are the law of the answer given that it is
right, $p(x)\, l(x) / l(\emptyset)$.** Let $V$ be a finite vocabulary and, for every $t$ and every
sequence $h$ of $t$ tokens, let $\pi(\cdot \mid h)$ be a probability law on $V$ and
$l(h) \in [0, 1]$. Let $p$ be the law of the answers of $T$ tokens written one token at a time, and
for a real number $s$ let $q_s$ be the step-by-step guided law, in which each next token $a$ after
$h$ is drawn with probability proportional to $\pi(a \mid h)\, l(ha)^s$ (and from
$\pi(\cdot \mid h)$ when all these weights vanish), and $Q_s$ the whole-answer guided law,
proportional to $p(x)\, l(x)^s$ (and equal to $p$ when all these weights vanish). The powers are
real powers with $0^0 = 1$. The success model is consistent when
$l(h) = \sum_a \pi(a \mid h)\, l(ha)$ for every prefix $h$ of fewer than $T$ tokens. Then:

1. $q_0 = p$;
2. $Q_0 = p$;
3. if the success model is consistent and $l(\emptyset) > 0$, then
   $q_1(x) = Q_1(x) = p(x)\, l(x) / l(\emptyset)$ for every answer $x$.

Source: item 1 is the zero-strength identity for the next-token weights. Item 2 and the whole-answer
part of item 3 are the prior and posterior endpoints of the power posterior: W. Xie, P. O. Lewis, Y.
Fan, L. Kuo and M.-H. Chen, *Improving marginal likelihood estimation for Bayesian phylogenetic
model selection*, Syst. Biol. 60 (2011) 150–160, Methods, section Steppingstone Sampling, first
display (not read; unverified). The step-by-step part of item 3 is the exact conditioning
factorization of K. Yang and D. Klein, *FUDGE: Controlled Text Generation With Future
Discriminators*, Conference of the North American Chapter of the Association for Computational
Linguistics, 2021, Section 3 (not read; unverified). The argument here also handles prefixes of zero
success. -/
theorem guided_laws (π : (t : ℕ) → (Fin t → V) → PMF V)
    (l : (t : ℕ) → (Fin t → V) → unitInterval) (T : ℕ) :
    stepLaw 0 π l T = seqLaw π T ∧ answerLaw 0 π l T = seqLaw π T ∧
    ((∀ t < T, ∀ h : Fin t → V, (l t h : ℝ) =
        ∑ a, (π t h a).toReal * l (t + 1) (Fin.snoc (α := fun _ => V) h a)) →
      0 < (l 0 fun i => i.elim0 : ℝ) →
      (∀ x, (stepLaw 1 π l T x).toReal =
        (seqLaw π T x).toReal * l T x / l 0 fun i => i.elim0) ∧
      ∀ x, (answerLaw 1 π l T x).toReal =
        (seqLaw π T x).toReal * l T x / l 0 fun i => i.elim0) := by
  refine ⟨?_, guide_zero _ _, fun hl h0 => ?_⟩
  · rw [stepLaw]
    congr 1
    funext t h
    exact guide_zero _ _
  set l0 : ℝ := ((l 0 fun i => i.elim0 : unitInterval) : ℝ) with hl0
  -- each step of strength `1` multiplies the probability of the prefix by `l(ha) / l(h)`
  have hstep : ∀ t < T, ∀ (h : Fin t → V) (a : V), (l t h : ℝ) * (guide 1 (π t h) (fun b =>
      l (t + 1) (Fin.snoc (α := fun _ => V) h b)) a).toReal =
        (π t h a).toReal * l (t + 1) (Fin.snoc (α := fun _ => V) h a) := by
    intro t ht h a
    rw [guide_toReal]
    simp only [Real.rpow_one, ← hl t ht h]
    split_ifs with hN
    · rw [hN, zero_mul]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg
        (l (t + 1) (Fin.snoc (α := fun _ => V) h b)).2.1).1 ((hl t ht h).symm.trans hN) a
        (Finset.mem_univ a)
      exact hz.symm
    · field_simp
  have hind : ∀ t ≤ T, ∀ o, (stepLaw 1 π l t o).toReal * l0 = (seqLaw π t o).toReal * l t o := by
    intro t ht
    induction t with
    | zero =>
      intro o
      have ho : o = fun i => i.elim0 := funext fun i => i.elim0
      subst ho
      simp only [stepLaw, seqLaw, PMF.pure_apply, hl0]
    | succ t ih =>
      intro o
      obtain ⟨h, a, rfl⟩ : ∃ h a, o = Fin.snoc (α := fun _ => V) h a :=
        ⟨Fin.init o, o (Fin.last t), (Fin.snoc_init_self o).symm⟩
      have ih' := ih (Nat.le_of_succ_le ht) h
      rw [stepLaw] at ih' ⊢
      rw [seqLaw_succ_snoc, seqLaw_succ_snoc, ENNReal.toReal_mul, ENNReal.toReal_mul,
        mul_right_comm, ih', mul_assoc, hstep t ht h a, mul_assoc]
  have hmean := (mean_prefix π l T hl le_rfl T le_rfl).1
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [eq_div_iff h0.ne']
    exact hind T le_rfl x
  · rw [answerLaw, guide_toReal]
    simp only [Real.rpow_one, hmean, ← hl0, h0.ne', ↓reduceIte]

/-- **For $s \ge 0$, the probability $\sum_x Q_s(x)\, l(x)$ that an answer drawn from the
whole-answer guided law of strength $s$ is right does not decrease with $s$.** Let $V$ be a finite
vocabulary and, for every $t$ and every sequence $h$ of $t$ tokens, let $\pi(\cdot \mid h)$ be a
probability law on $V$. Let $p$ be the law of the answers of $T$ tokens written one token at a time
and $l(x) \in [0, 1]$ the probability that the answer $x$ is right. For $s \ge 0$ let $Q_s$ be the
law proportional to $p(x)\, l(x)^s$, with the real power and $0^0 = 1$, and $Q_s = p$ when all these
weights vanish. Then $s \mapsto \sum_x Q_s(x)\, l(x)$ is nondecreasing on $[0, \infty)$.

Source: derived here for finite whole-answer laws, including vanishing weights. P. Dhariwal and A.
Nichol, *Diffusion Models Beat GANs on Image Synthesis*, Advances in Neural Information Processing
Systems, 2021, Section 4.3 (not read; unverified), interpret scaling a classifier gradient in
diffusion guidance in terms of raising a classifier probability to a power. -/
theorem answerLaw_success_monotoneOn (π : (t : ℕ) → (Fin t → V) → PMF V)
    (l : (t : ℕ) → (Fin t → V) → unitInterval) (T : ℕ) :
    MonotoneOn (fun s => ∑ x, (answerLaw s π l T x).toReal * l T x) (Set.Ici 0) :=
  fun _ hs _ _ hss' => guide_mean_mono _ _ hs hss'

/-- **Guiding every step never does worse on average than not guiding: for a consistent success
model and every strength $s \ge 0$, the step-by-step guided law, which keeps the next-token law
where no next token of positive probability can succeed, gives a right answer with probability at
least $l(\emptyset)$, the probability under the model.** Let $V$ be a finite vocabulary and, for
every $t$ and every sequence $h$ of $t$ tokens, let $\pi(\cdot \mid h)$ be a probability law on $V$
and $l(h) \in [0, 1]$. Let $p$ be the law of the answers of $T$ tokens written one token at a time,
and for a real number $s$ let $q_s$ be the step-by-step guided law, in which each next token $a$
after $h$ is drawn with probability proportional to $\pi(a \mid h)\, l(ha)^s$ (and from
$\pi(\cdot \mid h)$ when all these weights vanish). The powers are real powers with $0^0 = 1$. The
success model is consistent when $l(h) = \sum_a \pi(a \mid h)\, l(ha)$ for every prefix $h$ of
fewer than $T$ tokens. If the success model is consistent, then:

1. $\sum_x p(x)\, l(x) = l(\emptyset)$;
2. $\sum_x q_s(x)\, l(x) \ge l(\emptyset)$ for every $s \ge 0$.

Source: item 1 is the law of total probability iterated over the prefixes. The next-token
reweighting is from K. Yang and D. Klein, *FUDGE: Controlled Text Generation With Future
Discriminators*, Conference of the North American Chapter of the Association for Computational
Linguistics, 2021, Section 3 (not read; unverified). Derived here: the comparison in item 2 for all
nonnegative strengths, including zero-weight prefixes. -/
theorem stepLaw_success_ge (π : (t : ℕ) → (Fin t → V) → PMF V)
    (l : (t : ℕ) → (Fin t → V) → unitInterval) (T : ℕ)
    (hl : ∀ t < T, ∀ h : Fin t → V, (l t h : ℝ) =
      ∑ a, (π t h a).toReal * l (t + 1) (Fin.snoc (α := fun _ => V) h a)) :
    ∑ x, (seqLaw π T x).toReal * l T x = l 0 (fun i => i.elim0) ∧
    ∀ s, 0 ≤ s → (l 0 fun i => i.elim0 : ℝ) ≤ ∑ x, (stepLaw s π l T x).toReal * l T x :=
  ⟨(mean_prefix π l T hl le_rfl T le_rfl).1, fun _ hs => (mean_prefix π l T hl hs T le_rfl).2⟩

/-! ### An example -/

/-- **Next-token laws of the example.** On a vocabulary of two tokens, after every sequence of
tokens the next token is uniform: each of the two tokens has probability $1/2$.

Source: introduced here. -/
noncomputable def examplePolicy : (t : ℕ) → (Fin t → Fin 2) → PMF (Fin 2) :=
  fun _ _ => PMF.uniformFintype (Fin 2)

/-- **Success model of the example.** On sequences of tokens in $\{0, 1\}$, the success is $11/20$
for the empty sequence; after one token, $3/5$ if it is $0$ and $1/2$ if it is $1$; after two
tokens, $3/5$ if the first is $0$, and otherwise $1$ if the second is $0$ and $0$ if it is $1$; and
$0$ after three or more tokens.

Source: introduced here. -/
noncomputable def exampleSuccess : (t : ℕ) → (Fin t → Fin 2) → unitInterval
  | 0, _ => ⟨11 / 20, by norm_num, by norm_num⟩
  | 1, h => if h 0 = 0 then ⟨3 / 5, by norm_num, by norm_num⟩
      else ⟨1 / 2, by norm_num, by norm_num⟩
  | 2, h => if h 0 = 0 then ⟨3 / 5, by norm_num, by norm_num⟩ else if h 1 = 0 then 1 else 0
  | _ + 3, _ => 0

-- The probabilities of the next tokens of the example.
private theorem examplePolicy_toReal (t : ℕ) (h : Fin t → Fin 2) (a : Fin 2) :
    (examplePolicy t h a).toReal = 1 / 2 := by
  rw [examplePolicy, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv]
  norm_num

-- Prefixes of the example as vectors.
private theorem snoc_empty (a : Fin 2) :
    Fin.snoc (α := fun _ => Fin 2) (fun i : Fin 0 => i.elim0) a = ![a] :=
  funext fun i => by fin_cases i; rfl

private theorem snoc_single (a b : Fin 2) : Fin.snoc (α := fun _ => Fin 2) ![a] b = ![a, b] :=
  funext fun i => by fin_cases i <;> rfl

-- The probabilities of success of the example on prefixes of length one and two.
private theorem exampleSuccess_one (a : Fin 2) :
    (exampleSuccess 1 ![a] : ℝ) = if a = 0 then 3 / 5 else 1 / 2 := by
  by_cases ha : a = 0 <;> simp [exampleSuccess, ha]

private theorem exampleSuccess_two (a b : Fin 2) :
    (exampleSuccess 2 ![a, b] : ℝ) = if a = 0 then 3 / 5 else if b = 0 then 1 else 0 := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [exampleSuccess, ha, hb]

-- Sums over the answers of two tokens.
private theorem sum_two {M : Type*} [AddCommMonoid M] (F : (Fin 2 → Fin 2) → M) :
    ∑ x, F x = ∑ a, ∑ b, F ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg F ?_
  exact funext fun i => by fin_cases i <;> rfl

-- The two successes of the example in a form that shows how they vary with the strength.
private theorem step_example {s : ℝ} (hs : 0 < s) :
    ∑ x, (stepLaw s examplePolicy exampleSuccess 2 x).toReal * exampleSuccess 2 x =
      1 - 2 / 5 * (3 / 5) ^ s / ((3 / 5) ^ s + (1 / 2) ^ s) := by
  have h3 : (0 : ℝ) < (3 / 5) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have h2 : (0 : ℝ) < (1 / 2) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hN1 : (1 / 2 : ℝ) * (3 / 5) ^ s + 1 / 2 * (1 / 2) ^ s ≠ 0 := by positivity
  have hN2 : (1 / 2 : ℝ) * (3 / 5) ^ s + 1 / 2 * (3 / 5) ^ s ≠ 0 := by positivity
  rw [stepLaw, sum_seqLaw_succ, sum_seqLaw_succ, sum_seqLaw_zero]
  simp only [Nat.reduceAdd, snoc_empty, snoc_single, guide_toReal,
    examplePolicy_toReal, exampleSuccess_one, exampleSuccess_two, Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte, hN1, hN2, Real.one_rpow, Real.zero_rpow hs.ne']
  norm_num
  field_simp
  ring

private theorem answer_example {s : ℝ} (hs : 0 < s) :
    ∑ x, (answerLaw s examplePolicy exampleSuccess 2 x).toReal * exampleSuccess 2 x =
      (2 * (3 / 5) ^ (s + 1) + 1) / (2 * (3 / 5) ^ s + 1) := by
  have h3 : (0 : ℝ) < (3 / 5) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hp : ∀ x, (seqLaw examplePolicy 2 x).toReal = 1 / 4 := fun x => by
    rw [seqLaw_apply, ENNReal.toReal_prod, Fin.prod_univ_two, examplePolicy_toReal,
      examplePolicy_toReal]
    norm_num
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hN : ∑ b, (seqLaw examplePolicy 2 b).toReal * (exampleSuccess 2 b : ℝ) ^ s ≠ 0 := by
    simp only [hp, sum_two, exampleSuccess_two, Fin.sum_univ_two, h10, ↓reduceIte,
      Real.one_rpow, Real.zero_rpow hs.ne']
    positivity
  rw [answerLaw]
  simp only [guide_toReal, hN, ↓reduceIte]
  simp only [hp, sum_two, exampleSuccess_two, Fin.sum_univ_two, h10, ↓reduceIte,
    Real.one_rpow, Real.zero_rpow hs.ne']
  rw [Real.rpow_add_one (by norm_num : (3 / 5 : ℝ) ≠ 0)]
  norm_num
  field_simp
  ring

/-- **In an example, a stronger push is worse step by step and better for the whole answer: with two
steps, uniform next-token laws, success $3/5$ for both answers that begin with $A$ and success $1$
and $0$ for the answers $Ba$ and $Bb$, the step-by-step success
$1 - \tfrac25 (3/5)^s / ((3/5)^s + (1/2)^s)$ strictly decreases on $s > 0$ to $3/5$, and the
whole-answer success $(2 (3/5)^{s+1} + 1) / (2 (3/5)^s + 1)$ strictly increases on $s > 0$ to $1$.**
Let the vocabulary be $\{A, B\}$ for the first token and $\{a, b\}$ for the second, each next token
uniform, and let the success be $l(Aa) = l(Ab) = 3/5$, $l(Ba) = 1$, $l(Bb) = 0$, so that
$l(A) = 3/5$, $l(B) = 1/2$ and $l(\emptyset) = 11/20$. Let $q_s$ and $Q_s$ be the step-by-step and
the whole-answer guided laws of strength $s$. Then:

1. the success model is consistent;
2. for $s > 0$, $\sum_x q_s(x)\, l(x) = 1 - \tfrac25 (3/5)^s / ((3/5)^s + (1/2)^s)$ and
   $\sum_x Q_s(x)\, l(x) = (2 (3/5)^{s+1} + 1) / (2 (3/5)^s + 1)$;
3. $s \mapsto \sum_x q_s(x)\, l(x)$ strictly decreases on $(0, \infty)$ and tends to $3/5$;
4. $s \mapsto \sum_x Q_s(x)\, l(x)$ strictly increases on $(0, \infty)$ and tends to $1$.

By item 2, both successes are $43/55$ at $s = 1$.

Source: derived here. -/
theorem success_example :
    (∀ t < 2, ∀ h : Fin t → Fin 2, (exampleSuccess t h : ℝ) = ∑ a, (examplePolicy t h a).toReal *
      exampleSuccess (t + 1) (Fin.snoc (α := fun _ => Fin 2) h a)) ∧
    (∀ s, 0 < s → ∑ x, (stepLaw s examplePolicy exampleSuccess 2 x).toReal *
        exampleSuccess 2 x = 1 - 2 / 5 * (3 / 5) ^ s / ((3 / 5) ^ s + (1 / 2) ^ s) ∧
      ∑ x, (answerLaw s examplePolicy exampleSuccess 2 x).toReal * exampleSuccess 2 x =
        (2 * (3 / 5) ^ (s + 1) + 1) / (2 * (3 / 5) ^ s + 1)) ∧
    StrictAntiOn (fun s => ∑ x, (stepLaw s examplePolicy exampleSuccess 2 x).toReal *
      exampleSuccess 2 x) (Set.Ioi 0) ∧
    Tendsto (fun s => ∑ x, (stepLaw s examplePolicy exampleSuccess 2 x).toReal *
      exampleSuccess 2 x) atTop (𝓝 (3 / 5)) ∧
    StrictMonoOn (fun s => ∑ x, (answerLaw s examplePolicy exampleSuccess 2 x).toReal *
      exampleSuccess 2 x) (Set.Ioi 0) ∧
    Tendsto (fun s => ∑ x, (answerLaw s examplePolicy exampleSuccess 2 x).toReal *
      exampleSuccess 2 x) atTop (𝓝 1) := by
  -- the step-by-step success is `1 - (2/5) / (1 + (5/6)^s)`
  have hstep : ∀ s : ℝ, 0 < s → ∑ x, (stepLaw s examplePolicy exampleSuccess 2 x).toReal *
      exampleSuccess 2 x = 1 - 2 / 5 / (1 + (5 / 6) ^ s) := fun s hs => by
    rw [step_example hs]
    have h3 : (0 : ℝ) < (3 / 5) ^ s := Real.rpow_pos_of_pos (by norm_num) s
    have h56 : ((5 : ℝ) / 6) ^ s = (1 / 2) ^ s / (3 / 5) ^ s := by
      rw [← Real.div_rpow (by norm_num) (by norm_num)]; norm_num
    rw [h56]
    field_simp
  -- the whole-answer success is `1 - (4/5) / (2 + (5/3)^s)`
  have hans : ∀ s : ℝ, 0 < s → ∑ x, (answerLaw s examplePolicy exampleSuccess 2 x).toReal *
      exampleSuccess 2 x = 1 - 4 / 5 / (2 + (5 / 3) ^ s) := fun s hs => by
    rw [answer_example hs]
    have h3 : (0 : ℝ) < (3 / 5) ^ s := Real.rpow_pos_of_pos (by norm_num) s
    have h53 : ((5 : ℝ) / 3) ^ s = 1 / (3 / 5) ^ s := by
      rw [← Real.one_rpow s, ← Real.div_rpow (by norm_num) (by norm_num)]
      norm_num
    rw [h53, Real.rpow_add_one (by norm_num : (3 / 5 : ℝ) ≠ 0)]
    field_simp
    ring
  refine ⟨fun t ht h => ?_, fun s hs => ⟨step_example hs, answer_example hs⟩,
    fun x hx y hy hxy => ?_, ?_, fun x hx y hy hxy => ?_, ?_⟩
  · interval_cases t
    · have : h = fun i => i.elim0 := funext fun i => i.elim0
      subst this
      simp only [Nat.reduceAdd, examplePolicy_toReal, snoc_empty, exampleSuccess_one,
        Fin.sum_univ_two]
      simp [exampleSuccess]
      norm_num
    · have : h = ![h 0] := funext fun i => by fin_cases i; rfl
      rw [this]
      simp only [Nat.reduceAdd, examplePolicy_toReal, snoc_single, exampleSuccess_one,
        exampleSuccess_two, Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      by_cases h0 : h 0 = 0
      · simp [h0]
        norm_num
      · simp [h0, h10]
  · simp only
    rw [hstep x hx, hstep y hy]
    have := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 5 / 6)
      (by norm_num : (5 : ℝ) / 6 < 1) hxy
    have hx0 : (0 : ℝ) < (5 / 6) ^ y := Real.rpow_pos_of_pos (by norm_num) y
    have : 2 / 5 / (1 + (5 / 6 : ℝ) ^ x) < 2 / 5 / (1 + (5 / 6) ^ y) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    linarith
  · have h2 : Tendsto (fun s : ℝ => 1 + (5 / 6 : ℝ) ^ s) atTop (𝓝 (1 + 0)) :=
      (tendsto_rpow_atTop_of_base_lt_one (5 / 6 : ℝ) (by norm_num) (by norm_num)).const_add 1
    have h3 := ((h2.inv₀ (by norm_num)).const_mul (2 / 5 : ℝ)).const_sub (1 : ℝ)
    rw [show (1 : ℝ) - 2 / 5 * (1 + 0)⁻¹ = 3 / 5 by norm_num] at h3
    refine h3.congr' ((eventually_gt_atTop 0).mono fun s hs => ?_)
    dsimp only
    rw [hstep s hs]; ring
  · simp only
    rw [hans x hx, hans y hy]
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 5 / 3) hxy
    have hx0 : (0 : ℝ) < (5 / 3) ^ x := Real.rpow_pos_of_pos (by norm_num) x
    have : 4 / 5 / (2 + (5 / 3 : ℝ) ^ y) < 4 / 5 / (2 + (5 / 3) ^ x) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    linarith
  · have hlim := (tendsto_atTop_add_const_left _ 2 (tendsto_rpow_atTop_of_base_gt_one (5 / 3 : ℝ)
      (by norm_num))).inv_tendsto_atTop.const_mul (4 / 5 : ℝ) |>.const_sub (1 : ℝ)
    simp only [mul_zero, sub_zero] at hlim
    refine hlim.congr' ((eventually_gt_atTop 0).mono fun s hs => ?_)
    simp only [Pi.inv_apply]
    rw [hans s hs]; ring

end Cslib.MachineLearning.GuidedSteps
