/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Masking forbidden tokens and conditioning on the constraint

A language model must often produce an answer in an allowed set: a grammar, a schema, a format. In
practice the tokens that make the constraint impossible are masked at each step and the other
probabilities are renormalized. This module compares the resulting masked law $M$ with the model
conditioned on the constraint, $\pi_C(y) = \pi(y)\, \mathbf 1\{y \in C\} / \pi(C)$. The
renormalization at step $t$ divides by the total weight $z$ of the live tokens, so $M(y) Z(y) =
\pi(y)$ on the allowed answers, where $Z(y)$ is the product of these normalizers along $y$. Masking
is therefore conditioning only when $Z$ is constant on the allowed answers of positive probability.
In general $M(y) / \pi_C(y) = \pi(C) / Z(y)$ on these answers, so masking favors the answers with a
small product of normalizers.

* `masked_spec`: the masked law is a probability law, $M(y) Z(y) = \pi(y) \mathbf 1\{y \in C\}$,
  and $\sum_y M(y) Z(y) = \pi(C)$.
* `masked_correction`: weighting the masked samples by $Z$ recovers the conditional law,
  $\mathbb E_M[Z f] / \mathbb E_M[Z] = \mathbb E_{\pi_C}[f]$, and $M = \pi_C$ exactly when $Z$
  is constant on the allowed answers of positive probability.
* `masked_cost`: $\mathrm{KL}(\pi_C \Vert \pi) = -\log \pi(C)$, the least divergence from $\pi$ of a
  law on the allowed answers of positive probability;
  $\mathrm{KL}(M \Vert \pi) = -\mathbb E_M[\log Z] \ge -\log \pi(C)$; and
  $\mathrm{KL}(M \Vert \pi_C) = \mathrm{KL}(M \Vert \pi) - \mathrm{KL}(\pi_C \Vert \pi)$.

## Implementation notes

Answers of $H$ tokens are functions `Fin H → T`, and the next-token weights are a function
`q : List T → T → ℝ` of the prefix, the list of the earlier tokens in order. Every helper is
defined by recursion on $H$ through the first token: after the token $b$ the weights become
`fun u => q (b :: u)` and the allowed set becomes the set of the completions $w$ with
$(b, w) \in C$. By induction on $H$, the sums over answers split over the first token, the masked
probabilities of the completions after a live first token sum to $1$, and the normalizer of the
first step cancels in $M(y) Z(y)$; a first token that is not live carries no allowed answer of
positive probability. The other statements follow from $M Z = \pi \mathbf 1_C$ and from $Z > 0$
where $M > 0$: for a law $\nu$ on the allowed answers of positive probability,
$\mathrm{KL}(\nu \Vert \pi_C) = \mathrm{KL}(\nu \Vert \pi) + \log \pi(C)$, and
$\mathrm{KL}(\nu \Vert \pi_C) \ge 0$ by $\log x \le x - 1$. Relative entropies are the real sums
$\sum_y \nu(y) \log(\nu(y) / \mu(y))$. When the next-token weights sum to $1$, $\pi$ is a law and
these sums are the relative entropies, because in each pair compared the first law charges only
points charged by the second. For general nonnegative weights they are only real sums, and the
identities hold as stated.

## Conventions

The weights $\pi(\cdot \mid u)$ are only assumed nonnegative; no statement needs them to sum to
$1$. Natural logarithms; $0 \log 0 = 0$.

## References

* T. Scholak, N. Schucher and D. Bahdanau, *PICARD: Parsing Incrementally for Constrained
  Auto-Regressive Decoding from Language Models*, EMNLP 2021 (not read; unverified).
* K. Park, J. Wang, T. Berg-Kirkpatrick, N. Polikarpova and L. D'Antoni, *Grammar-Aligned Decoding*,
  Advances in Neural Information Processing Systems 37 (NeurIPS 2024) (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.MaskedDecoding

open Finset MathlibExt.Probability.FiniteProbability

variable {T : Type*} [Fintype T]

/-- **Probability of an answer under next-token weights.** Let $T$ be a finite set of tokens and $H
\ge 0$; an answer is a sequence $y = (y_1, \dots, y_H)$ of $H$ tokens. For every prefix $u$ (a
finite sequence of tokens) let $\pi(\cdot \mid u)$ be real weights on $T$. Then $\pi(y) =
\prod_{t=1}^{H} \pi(y_t \mid y_1 \dots y_{t-1})$, equal to $1$ for $H = 0$.

Source: introduced here as notation. -/
noncomputable def prob : (H : ℕ) → (List T → T → ℝ) → (Fin H → T) → ℝ
  | 0, _, _ => 1
  | H + 1, q, y => q [] (y 0) * prob H (fun u => q (y 0 :: u)) (Fin.tail y)

open Classical in
/-- **Weight of a set of answers.** Let $T$ be a finite set of tokens and $H \ge 0$; an answer is a
sequence $y = (y_1, \dots, y_H)$ of $H$ tokens. For every prefix $u$ (a finite sequence of tokens)
let $\pi(\cdot \mid u)$ be real weights on $T$. For a set $C$ of answers, $\pi(C) = \sum_{y \in C}
\pi(y)$, where $\pi(y) = \prod_{t=1}^{H} \pi(y_t \mid y_1 \dots y_{t-1})$.

Source: introduced here as notation. -/
noncomputable def mass (H : ℕ) (q : List T → T → ℝ) (C : Set (Fin H → T)) : ℝ :=
  ∑ y, if y ∈ C then prob H q y else 0

/-- **First tokens that keep a constraint possible.** Let $T$ be a finite set of tokens, $H \ge 0$,
and for every prefix $u$ (a finite sequence of tokens) let $\pi(\cdot \mid u)$ be real weights on
$T$. For a set $C$ of answers of $H + 1$ tokens, a first token $b$ is live when $$\pi(b \mid
\varnothing) \sum_{w} \prod_{s=1}^{H} \pi(w_s \mid b\, w_1 \dots w_{s-1}) > 0,$$ the sum over the
sequences $w$ of $H$ tokens with $(b, w) \in C$, where $\varnothing$ is the empty prefix. For
nonnegative weights, this says that some allowed answer that starts with $b$ has positive weight.

Source: introduced here. -/
def live (H : ℕ) (q : List T → T → ℝ) (C : Set (Fin (H + 1) → T)) (b : T) : Prop :=
  0 < q [] b * mass H (fun u => q (b :: u)) {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C}

open Classical in
/-- **Total weight of the live first tokens.** Let $T$ be a finite set of tokens, $H \ge 0$, and for
every prefix $u$ (a finite sequence of tokens) let $\pi(\cdot \mid u)$ be real weights on $T$. For a
set $C$ of answers of $H + 1$ tokens, the total weight is $z = \sum_{b \text{ live}} \pi(b \mid
\varnothing)$, where a first token $b$ is live when $$\pi(b \mid \varnothing) \sum_{w}
\prod_{s=1}^{H} \pi(w_s \mid b\, w_1 \dots w_{s-1}) > 0,$$ the sum over the sequences $w$ of $H$
tokens with $(b, w) \in C$, where $\varnothing$ is the empty prefix.

Source: introduced here. -/
noncomputable def liveMass (H : ℕ) (q : List T → T → ℝ) (C : Set (Fin (H + 1) → T)) : ℝ :=
  ∑ b, if live H q C b then q [] b else 0

open Classical in
/-- **Masked law of answers under a constraint.** Let $T$ be a finite set of tokens and $H \ge 0$;
an answer is a sequence $y = (y_1, \dots, y_H)$ of $H$ tokens. For every prefix $u$ (a finite
sequence of tokens) let $\pi(\cdot \mid u)$ be real weights on $T$. For a set $C$ of answers, after
a prefix $u$ of length $t < H$, a token $a$ is live when $\pi(a \mid u) \sum_{w} \prod_{s} \pi(w_s
\mid u\, a\, w_1 \dots w_{s-1}) > 0$, the sum over the completions $w$ with $(u, a, w) \in C$, and
let $z(u) = \sum_{a \text{ live after } u} \pi(a \mid u)$. The masked law gives the answer $y$ the
weight $$M(y) = \mathbf 1\{y \in C\} \prod_{t=1}^{H} \frac{\mathbf 1\{y_t \text{ live after } y_1
\dots y_{t-1}\}\, \pi(y_t \mid y_1 \dots y_{t-1})}{z(y_1 \dots y_{t-1})},$$ a quotient by $0$ being
read as $0$: at each step the tokens that make the constraint impossible are removed and the other
weights are renormalized.

Source: the masking of grammar-constrained decoding, as studied by K. Park, J. Wang, T.
Berg-Kirkpatrick, N. Polikarpova and L. D'Antoni, *Grammar-Aligned Decoding*, Advances in Neural
Information Processing Systems 37 (NeurIPS 2024) (not read; unverified); here a token is live when
it has an allowed completion of positive weight. -/
noncomputable def masked : (H : ℕ) → (List T → T → ℝ) → Set (Fin H → T) → (Fin H → T) → ℝ
  | 0, _, C, y => if y ∈ C then 1 else 0
  | H + 1, q, C, y =>
      (if live H q C (y 0) then q [] (y 0) / liveMass H q C else 0) *
        masked H (fun u => q (y 0 :: u)) {w | (Fin.cons (y 0) w : Fin (H + 1) → T) ∈ C}
          (Fin.tail y)

/-- **Product of the normalizers of masking along an answer.** Let $T$ be a finite set of tokens and
$H \ge 0$; an answer is a sequence $y = (y_1, \dots, y_H)$ of $H$ tokens. For every prefix $u$ (a
finite sequence of tokens) let $\pi(\cdot \mid u)$ be real weights on $T$. For a set $C$ of answers,
after a prefix $u$ of length $t < H$, a token $a$ is live when $\pi(a \mid u) \sum_{w} \prod_{s}
\pi(w_s \mid u\, a\, w_1 \dots w_{s-1}) > 0$, the sum over the completions $w$ with $(u, a, w) \in
C$, and let $z(u) = \sum_{a \text{ live after } u} \pi(a \mid u)$. Then $Z(y) = \prod_{t=1}^{H}
z(y_1 \dots y_{t-1})$, equal to $1$ for $H = 0$.

Source: introduced here. -/
noncomputable def normalizer : (H : ℕ) → (List T → T → ℝ) → Set (Fin H → T) → (Fin H → T) → ℝ
  | 0, _, _, _ => 1
  | H + 1, q, C, y =>
      liveMass H q C * normalizer H (fun u => q (y 0 :: u))
        {w | (Fin.cons (y 0) w : Fin (H + 1) → T) ∈ C} (Fin.tail y)

open Classical in
/-- **Law of answers conditioned on a constraint.** Let $T$ be a finite set of tokens and $H \ge 0$;
an answer is a sequence $y = (y_1, \dots, y_H)$ of $H$ tokens. For every prefix $u$ (a finite
sequence of tokens) let $\pi(\cdot \mid u)$ be real weights on $T$. For a set $C$ of answers,
$\pi_C(y) = \mathbf 1\{y \in C\}\, \pi(y) / \pi(C)$, with $\pi(y) = \prod_{t=1}^{H} \pi(y_t \mid y_1
\dots y_{t-1})$, $\pi(C) = \sum_{y \in C} \pi(y)$ and a quotient by $0$ read as $0$.

Source: introduced here as notation. -/
noncomputable def conditioned (H : ℕ) (q : List T → T → ℝ) (C : Set (Fin H → T))
    (y : Fin H → T) : ℝ :=
  (if y ∈ C then prob H q y else 0) / mass H q C

/-- **Relative entropy of real weights on a finite set.** For real functions $\nu$ and $\mu$ on a
finite set, $\mathrm{KL}(\nu \Vert \mu) = \sum_y \nu(y) \log(\nu(y) / \mu(y))$, with a quotient by
$0$ read as $0$, $\log 0 = 0$ and $\log x = \log |x|$ for $x < 0$. For probability laws $\nu$ and
$\mu$ such that $\nu$ charges only points charged by $\mu$, it is the relative entropy of $\nu$ with
respect to $\mu$.

Source: introduced here as notation. -/
noncomputable def relEnt {Ω : Type*} [Fintype Ω] (ν μ : Ω → ℝ) : ℝ :=
  ∑ y, ν y * Real.log (ν y / μ y)

/-! ### Splitting over the first token -/

-- A sum over answers of `H + 1` tokens is a sum over the first token and the rest.
private lemma sum_succ {M : Type*} [AddCommMonoid M] {H : ℕ} (f : (Fin (H + 1) → T) → M) :
    ∑ y, f y = ∑ b, ∑ w : Fin H → T, f (Fin.cons b w) := by
  rw [← (Fin.consEquiv fun _ : Fin (H + 1) => T).sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype T] in
-- Probabilities of answers are nonnegative.
private lemma prob_nonneg : ∀ (H : ℕ) {q : List T → T → ℝ}, (∀ u a, 0 ≤ q u a) →
    ∀ y, 0 ≤ prob H q y
  | 0, _, _, _ => zero_le_one
  | H + 1, _, hq, _ => mul_nonneg (hq _ _) (prob_nonneg H (fun _ a => hq _ a) _)

omit [Fintype T] in
-- The probability of an answer, split at its first token.
private lemma prob_cons (H : ℕ) (q : List T → T → ℝ) (b : T) (w : Fin H → T) :
    prob (H + 1) q (Fin.cons b w) = q [] b * prob H (fun u => q (b :: u)) w := by
  simp [prob]

-- The mass of a set is nonnegative.
private lemma mass_nonneg (H : ℕ) {q : List T → T → ℝ} (hq : ∀ u a, 0 ≤ q u a)
    (C : Set (Fin H → T)) : 0 ≤ mass H q C := by
  classical
  refine sum_nonneg fun y _ => ?_
  split_ifs
  · exact prob_nonneg H hq y
  · exact le_rfl

-- The mass of `C` over the first token.
private lemma mass_succ (H : ℕ) (q : List T → T → ℝ) (C : Set (Fin (H + 1) → T)) :
    mass (H + 1) q C = ∑ b, q [] b * mass H (fun u => q (b :: u))
      {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C} := by
  classical
  rw [mass, sum_succ]
  refine sum_congr rfl fun b _ => ?_
  rw [mass, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [Set.mem_ofPred_eq, prob_cons, mul_ite, mul_zero]

/-! ### The masked law -/

section Masked

variable {q : List T → T → ℝ}

-- The weight of the live first tokens is nonnegative.
private lemma liveMass_nonneg (H : ℕ) (hq : ∀ u a, 0 ≤ q u a) (C : Set (Fin (H + 1) → T)) :
    0 ≤ liveMass H q C := by
  classical
  refine sum_nonneg fun b _ => ?_
  split_ifs
  · exact hq _ _
  · exact le_rfl

-- A live first token has positive weight, so the live tokens have positive total weight.
private lemma liveMass_pos (H : ℕ) (hq : ∀ u a, 0 ≤ q u a) {C : Set (Fin (H + 1) → T)} {b : T}
    (hb : live H q C b) : 0 < liveMass H q C := by
  classical
  have hqb : 0 < q [] b := by
    by_contra h
    have h0 : q [] b = 0 := le_antisymm (not_lt.1 h) (hq _ _)
    rw [live, h0, zero_mul] at hb
    exact lt_irrefl 0 hb
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun b => if live H q C b then q [] b else 0)
    (fun b _ => by split_ifs <;> simp [hq]) (mem_univ b))
  simp only [hb, ite_true]
  exact hqb

-- After a live first token, the constraint keeps positive probability.
private lemma mass_pos_of_live (H : ℕ) (hq : ∀ u a, 0 ≤ q u a) {C : Set (Fin (H + 1) → T)}
    {b : T} (hb : live H q C b) :
    0 < mass H (fun u => q (b :: u)) {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C} := by
  rcases (mass_nonneg H (fun _ a => hq _ a) {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C}).lt_or_eq
    with h | h
  · exact h
  · rw [live, ← h, mul_zero] at hb
    exact absurd hb (lt_irrefl 0)

-- A positive mass has a live first token.
private lemma exists_live (H : ℕ) {C : Set (Fin (H + 1) → T)}
    (hC : 0 < mass (H + 1) q C) : ∃ b, live H q C b := by
  rw [mass_succ] at hC
  obtain ⟨b, -, hb⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
    (by simpa using hC)
  exact ⟨b, hb⟩

-- The masked law is nonnegative.
private lemma masked_nonneg : ∀ (H : ℕ) {q : List T → T → ℝ}, (∀ u a, 0 ≤ q u a) →
    ∀ (C : Set (Fin H → T)) y, 0 ≤ masked H q C y
  | 0, _, _, C, y => by
    classical
    simp only [masked]
    split_ifs <;> norm_num
  | H + 1, q, hq, C, y => by
    classical
    simp only [masked]
    refine mul_nonneg ?_ (masked_nonneg H (fun _ a => hq _ a) _ _)
    split_ifs
    · exact div_nonneg (hq _ _) (liveMass_nonneg H hq C)
    · exact le_rfl

-- The normalizer is nonnegative.
private lemma normalizer_nonneg : ∀ (H : ℕ) {q : List T → T → ℝ}, (∀ u a, 0 ≤ q u a) →
    ∀ (C : Set (Fin H → T)) y, 0 ≤ normalizer H q C y
  | 0, _, _, _, _ => zero_le_one
  | H + 1, _, hq, C, _ =>
    mul_nonneg (liveMass_nonneg H hq C) (normalizer_nonneg H (fun _ a => hq _ a) _ _)

open scoped Classical in
-- The masked law of an answer, split at its first token.
private lemma masked_cons (H : ℕ) (q : List T → T → ℝ) (C : Set (Fin (H + 1) → T)) (b : T)
    (w : Fin H → T) : masked (H + 1) q C (Fin.cons b w) =
      (if live H q C b then q [] b / liveMass H q C else 0) *
        masked H (fun u => q (b :: u)) {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C} w := by
  classical
  simp [masked]

-- The normalizer of an answer, split at its first token.
private lemma normalizer_cons (H : ℕ) (q : List T → T → ℝ) (C : Set (Fin (H + 1) → T)) (b : T)
    (w : Fin H → T) : normalizer (H + 1) q C (Fin.cons b w) =
      liveMass H q C * normalizer H (fun u => q (b :: u))
        {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C} w := by
  simp [normalizer]

-- The masked law is a probability law.
private lemma sum_masked : ∀ (H : ℕ) {q : List T → T → ℝ}, (∀ u a, 0 ≤ q u a) →
    ∀ (C : Set (Fin H → T)), 0 < mass H q C → ∑ y, masked H q C y = 1
  | 0, q, _, C, hC => by
    classical
    have hy : ∀ y : Fin 0 → T, y = Fin.elim0 := fun y => funext fun i => i.elim0
    have hC' : Fin.elim0 ∈ C := by
      by_contra h
      simp [mass, hy, h] at hC
    simp [masked, hy, hC']
  | H + 1, q, hq, C, hC => by
    classical
    obtain ⟨b₀, hb₀⟩ := exists_live H hC
    have hz := liveMass_pos H hq hb₀
    rw [sum_succ]
    simp_rw [masked_cons, ← mul_sum]
    have hsub : ∀ b, (if live H q C b then q [] b / liveMass H q C else 0) *
        ∑ w, masked H (fun u => q (b :: u)) {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C} w =
        (if live H q C b then q [] b else 0) / liveMass H q C := by
      intro b
      by_cases hb : live H q C b
      · simp only [hb, ite_true]
        rw [sum_masked H (fun _ a => hq _ a) _ (mass_pos_of_live H hq hb), mul_one]
      · simp [hb]
    simp_rw [hsub, ← sum_div]
    exact div_self hz.ne'

open scoped Classical in
-- Masked law times normalizer is the probability on the allowed set.
private lemma masked_mul_normalizer : ∀ (H : ℕ) {q : List T → T → ℝ}, (∀ u a, 0 ≤ q u a) →
    ∀ (C : Set (Fin H → T)) y,
      masked H q C y * normalizer H q C y = if y ∈ C then prob H q y else 0
  | 0, q, _, C, y => by
    classical
    simp [masked, normalizer, prob]
  | H + 1, q, hq, C, y => by
    classical
    rw [← Fin.cons_self_tail y]
    set b := y 0
    set w := Fin.tail y
    rw [masked_cons, normalizer_cons, prob_cons]
    have ih := masked_mul_normalizer H (q := fun u => q (b :: u)) (fun _ a => hq _ a)
      {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C} w
    by_cases hb : live H q C b
    · have hz := liveMass_pos H hq hb
      simp only [hb, ite_true]
      calc q [] b / liveMass H q C *
            masked H (fun u => q (b :: u)) {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C} w *
            (liveMass H q C * normalizer H (fun u => q (b :: u))
              {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C} w)
          = q [] b * (masked H (fun u => q (b :: u)) {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C} w *
            normalizer H (fun u => q (b :: u)) {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C} w) := by
            field_simp
        _ = _ := by
            rw [ih]
            simp only [Set.mem_ofPred_eq, mul_ite, mul_zero]
    · simp only [hb, ite_false, zero_mul]
      -- A dead first token: every allowed answer that starts with it has probability zero.
      have hstep : q [] b * mass H (fun u => q (b :: u))
          {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C} = 0 :=
        le_antisymm (not_lt.1 hb) (mul_nonneg (hq _ _) (mass_nonneg H (fun _ a => hq _ a) _))
      split_ifs with hw
      · rcases mul_eq_zero.1 hstep with h0 | h0
        · rw [h0, zero_mul]
        · have hle : prob H (fun u => q (b :: u)) w ≤ mass H (fun u => q (b :: u))
              {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C} := by
            rw [mass]
            refine le_trans (le_of_eq ?_) (single_le_sum (f := fun v =>
              if v ∈ {w | (Fin.cons b w : Fin (H + 1) → T) ∈ C} then
                prob H (fun u => q (b :: u)) v else 0) (fun v _ => by
                  split_ifs
                  · exact prob_nonneg H (fun _ a => hq _ a) v
                  · exact le_rfl) (mem_univ w))
            simp only [Set.mem_ofPred_eq, hw, ite_true]
          have : prob H (fun u => q (b :: u)) w = 0 :=
            le_antisymm (h0 ▸ hle) (prob_nonneg H (fun _ a => hq _ a) w)
          rw [this, mul_zero]
      · rfl

-- Where the masked law is positive, so is the normalizer.
private lemma normalizer_pos : ∀ (H : ℕ) {q : List T → T → ℝ}, (∀ u a, 0 ≤ q u a) →
    ∀ (C : Set (Fin H → T)) y, masked H q C y ≠ 0 → 0 < normalizer H q C y
  | 0, _, _, _, _, _ => zero_lt_one
  | H + 1, q, hq, C, y, hy => by
    classical
    rw [← Fin.cons_self_tail y] at hy ⊢
    rw [masked_cons] at hy
    rw [normalizer_cons]
    by_cases hb : live H q C (y 0)
    · refine mul_pos (liveMass_pos H hq hb) (normalizer_pos H (fun _ a => hq _ a) _ _ ?_)
      intro h
      exact hy (by rw [h, mul_zero])
    · simp [hb] at hy

end Masked

/-! ### The theorems -/

section Theorems

variable {H : ℕ} {q : List T → T → ℝ}

-- The masked law only charges allowed answers of positive probability.
private lemma masked_support (hq : ∀ u a, 0 ≤ q u a) (C : Set (Fin H → T)) (y : Fin H → T)
    (hy : masked H q C y ≠ 0) : y ∈ C ∧ 0 < prob H q y := by
  classical
  have hpos : 0 < masked H q C y * normalizer H q C y :=
    mul_pos ((masked_nonneg H hq C y).lt_of_ne' hy) (normalizer_pos H hq C y hy)
  rw [masked_mul_normalizer H hq C y] at hpos
  by_cases hC : y ∈ C
  · simp only [hC, ite_true] at hpos
    exact ⟨hC, hpos⟩
  · simp [hC] at hpos

-- The conditional law is a probability law.
private lemma cond_nonneg (hq : ∀ u a, 0 ≤ q u a) (C : Set (Fin H → T)) (y : Fin H → T) :
    0 ≤ conditioned H q C y := by
  classical
  refine div_nonneg ?_ (mass_nonneg H hq C)
  split_ifs
  · exact prob_nonneg H hq y
  · exact le_rfl

-- The conditional law sums to one.
private lemma sum_cond {C : Set (Fin H → T)} (hC : 0 < mass H q C) :
    ∑ y, conditioned H q C y = 1 := by
  unfold conditioned
  rw [← sum_div, ← mass, div_self hC.ne']

-- Gibbs' inequality for weights: the relative entropy of a law to a law that charges its
-- support is nonnegative.
private lemma relEnt_nonneg {Ω : Type*} [Fintype Ω] {ν μ : Ω → ℝ} (hν : ∀ y, 0 ≤ ν y)
    (hμ : ∀ y, 0 ≤ μ y) (hsum : ∑ y, μ y ≤ ∑ y, ν y) (hsupp : ∀ y, ν y ≠ 0 → 0 < μ y) :
    0 ≤ relEnt ν μ := by
  have hterm : ∀ y, ν y - μ y ≤ ν y * Real.log (ν y / μ y) := by
    intro y
    by_cases h : ν y = 0
    · rw [h, zero_mul, zero_sub, neg_nonpos]
      exact hμ y
    · have hνp : 0 < ν y := (hν y).lt_of_ne' h
      have hμp := hsupp y h
      have hl := Real.log_le_sub_one_of_pos (div_pos hμp hνp)
      rw [Real.log_div hμp.ne' hνp.ne'] at hl
      rw [Real.log_div hνp.ne' hμp.ne']
      have : ν y * (μ y / ν y - 1) = μ y - ν y := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hl hνp.le]
  have := sum_le_sum fun y (_ : y ∈ univ) => hterm y
  rw [sum_sub_distrib] at this
  unfold relEnt
  linarith

open scoped Classical in
/-- **When the allowed answers have positive weight, the masked law is a probability law, and its
product with the normalizer is the model on the allowed answers.** Let $T$ be a finite set of tokens
and $H \ge 0$; an answer is a sequence $y = (y_1, \dots, y_H)$ of tokens. For every prefix $u$ (a
finite sequence of tokens) let $\pi(\cdot \mid u)$ be nonnegative weights on $T$, and let $\pi(y) =
\prod_{t=1}^{H} \pi(y_t \mid y_1 \dots y_{t-1})$. Let $C$ be a set of answers (the allowed answers)
with $\pi(C) = \sum_{y \in C} \pi(y) > 0$. After a prefix $u$ of length $t < H$, call a token $a$
live if an allowed answer of positive weight can start with $u$ followed by $a$, given $u$, in
formulas, if $\pi(a \mid u) \sum_{w} \prod_{s} \pi(w_s \mid u\, a\, w_1 \dots w_{s-1}) > 0$, the sum
over the completions $w$ with $(u, a, w) \in C$. Let $z(u) = \sum_{a \text{ live after } u} \pi(a
\mid u)$. The masked law gives the answer $y$ the probability $$M(y) = \mathbf 1\{y \in C\}
\prod_{t=1}^{H} \frac{\mathbf 1\{y_t \text{ live after } y_1 \dots y_{t-1}\}\, \pi(y_t \mid y_1
\dots y_{t-1})}{z(y_1 \dots y_{t-1})},$$ a factor with a token that is not live being $0$. Let
$Z(y) = \prod_{t=1}^{H} z(y_1 \dots y_{t-1})$ and let $\pi_C(y) = \mathbf 1\{y \in C\}\, \pi(y) /
\pi(C)$ be the law conditioned on $C$. Then:

1. $M(y) \ge 0$ for every answer $y$, and $\sum_y M(y) = 1$;
2. $M(y)\, Z(y) = \mathbf 1\{y \in C\}\, \pi(y)$ for every answer $y$;
3. $\sum_y M(y)\, Z(y) = \pi(C)$.

Source: derived here. Constrained autoregressive decoding of language models by incremental parsing
is the subject of T. Scholak, N. Schucher and D. Bahdanau, *PICARD: Parsing Incrementally for
Constrained Auto-Regressive Decoding from Language Models*, EMNLP 2021 (not read; unverified). -/
theorem masked_spec (hq : ∀ u a, 0 ≤ q u a) {C : Set (Fin H → T)} (hC : 0 < mass H q C) :
    (∀ y, 0 ≤ masked H q C y) ∧ ∑ y, masked H q C y = 1 ∧
    (∀ y, masked H q C y * normalizer H q C y = if y ∈ C then prob H q y else 0) ∧
    ∑ y, masked H q C y * normalizer H q C y = mass H q C := by
  classical
  refine ⟨masked_nonneg H hq C, sum_masked H hq C hC, masked_mul_normalizer H hq C, ?_⟩
  rw [mass]
  exact sum_congr rfl fun y _ => masked_mul_normalizer H hq C y

/-- **When the allowed answers have positive weight, weighting masked samples by the normalizer
recovers the conditional law, and masking is conditioning exactly when the normalizer is constant on
the allowed answers of positive weight.** Let $T$ be a finite set of tokens and $H \ge 0$; an answer
is a sequence $y = (y_1, \dots, y_H)$ of tokens. For every prefix $u$ (a finite sequence of tokens)
let $\pi(\cdot \mid u)$ be nonnegative weights on $T$, and let $\pi(y) = \prod_{t=1}^{H} \pi(y_t
\mid y_1 \dots y_{t-1})$. Let $C$ be a set of answers (the allowed answers) with $\pi(C) = \sum_{y
\in C} \pi(y) > 0$. After a prefix $u$ of length $t < H$, call a token $a$ live if an allowed answer
of positive weight can start with $u$ followed by $a$, given $u$, in formulas, if $\pi(a \mid u)
\sum_{w} \prod_{s} \pi(w_s \mid u\, a\, w_1 \dots w_{s-1}) > 0$, the sum over the completions $w$
with $(u, a, w) \in C$. Let $z(u) = \sum_{a \text{ live after } u} \pi(a \mid u)$. The masked law
gives the answer $y$ the probability $$M(y) = \mathbf 1\{y \in C\} \prod_{t=1}^{H} \frac{\mathbf
1\{y_t \text{ live after } y_1 \dots y_{t-1}\}\, \pi(y_t \mid y_1 \dots y_{t-1})}{z(y_1 \dots
y_{t-1})},$$ a factor with a token that is not live being $0$. Let $Z(y) = \prod_{t=1}^{H} z(y_1
\dots y_{t-1})$ and let $\pi_C(y) = \mathbf 1\{y \in C\}\, \pi(y) / \pi(C)$ be the law conditioned
on $C$. Then:

1. for every function $f$ on the answers,
   $\sum_y M(y) Z(y) f(y) \big/ \sum_y M(y) Z(y) = \sum_y \pi_C(y) f(y)$;
2. $M = \pi_C$ if and only if there is a constant $c$ with $Z(y) = c$ for every allowed answer
   $y$ with $\pi(y) > 0$.

Source: that masking the tokens that make a grammar constraint impossible does not in general give
the law conditioned on the constraint is known: K. Park, J. Wang, T. Berg-Kirkpatrick, N.
Polikarpova and L. D'Antoni, *Grammar-Aligned Decoding*, Advances in Neural Information Processing
Systems 37 (NeurIPS 2024) (not read; unverified). Derived here: the weights of item 1, the condition
of item 2, and the proofs. -/
theorem masked_correction (hq : ∀ u a, 0 ≤ q u a) {C : Set (Fin H → T)} (hC : 0 < mass H q C) :
    (∀ f : (Fin H → T) → ℝ,
      expectation (masked H q C) (fun y => normalizer H q C y * f y) /
        expectation (masked H q C) (normalizer H q C) = expectation (conditioned H q C) f) ∧
    (masked H q C = conditioned H q C ↔ ∃ c, ∀ y ∈ C, 0 < prob H q y → normalizer H q C y = c) := by
  classical
  obtain ⟨hM0, hM1, hMZ, hsumMZ⟩ := masked_spec hq hC
  refine ⟨fun f => ?_, ⟨fun h => ⟨mass H q C, fun y hy hpy => ?_⟩, fun ⟨c, hc⟩ => ?_⟩⟩
  · have hden : expectation (masked H q C) (normalizer H q C) = mass H q C := hsumMZ
    rw [hden, div_eq_iff hC.ne', expectation, expectation, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, hMZ y, conditioned]
    field_simp
  · -- The two laws agree, so the masked law is positive on the support of the conditional one.
    have hcy : masked H q C y = prob H q y / mass H q C := by
      rw [h, conditioned]
      simp only [hy, ↓reduceIte]
    have hM : 0 < masked H q C y := by rw [hcy]; exact div_pos hpy hC
    have := hMZ y
    simp only [hy, ↓reduceIte] at this
    rw [hcy] at this
    field_simp at this
    nlinarith [this]
  · -- A constant normalizer is the mass of the constraint.
    have hsupp : ∀ y, masked H q C y ≠ 0 → normalizer H q C y = c := fun y hy =>
      hc y (masked_support hq C y hy).1 (masked_support hq C y hy).2
    have hcm : c = mass H q C := by
      rw [← hsumMZ]
      calc c = ∑ y, masked H q C y * c := by rw [← sum_mul, hM1, one_mul]
        _ = _ := sum_congr rfl fun y _ => by
            by_cases hy : masked H q C y = 0
            · rw [hy, zero_mul, zero_mul]
            · rw [hsupp y hy]
    funext y
    by_cases hy : masked H q C y = 0
    · rw [hy, conditioned]
      by_cases hyC : y ∈ C
      · by_cases hp : prob H q y = 0
        · simp [hyC, hp]
        · -- An allowed answer of positive probability is charged by the masked law.
          have := hMZ y
          simp only [hy, zero_mul, hyC, ↓reduceIte] at this
          exact absurd this.symm hp
      · simp [hyC]
    · have := hMZ y
      rw [hsupp y hy, hcm] at this
      rw [conditioned, ← this]
      field_simp

/-- **The cost of masking in relative entropy.** Let $T$ be a finite set of tokens and $H \ge 0$; an
answer is a sequence $y = (y_1, \dots, y_H)$ of tokens. For every prefix $u$ (a finite sequence of
tokens) let $\pi(\cdot \mid u)$ be nonnegative weights on $T$, and let $\pi(y) = \prod_{t=1}^{H}
\pi(y_t \mid y_1 \dots y_{t-1})$. Let $C$ be a set of answers (the allowed answers) with $\pi(C) =
\sum_{y \in C} \pi(y) > 0$. After a prefix $u$ of length $t < H$, call a token $a$ live if an
allowed answer of positive weight can start with $u$ followed by $a$, given $u$, in formulas, if
$\pi(a \mid u) \sum_{w} \prod_{s} \pi(w_s \mid u\, a\, w_1 \dots w_{s-1}) > 0$, the sum over the
completions $w$ with $(u, a, w) \in C$. Let $z(u) = \sum_{a \text{ live after } u} \pi(a \mid u)$.
The masked law gives the answer $y$ the probability $$M(y) = \mathbf 1\{y \in C\} \prod_{t=1}^{H}
\frac{\mathbf 1\{y_t \text{ live after } y_1 \dots y_{t-1}\}\, \pi(y_t \mid y_1 \dots
y_{t-1})}{z(y_1 \dots y_{t-1})},$$ a factor with a token that is not live being $0$. Let $Z(y) =
\prod_{t=1}^{H} z(y_1 \dots y_{t-1})$ and let $\pi_C(y) = \mathbf 1\{y \in C\}\, \pi(y) / \pi(C)$ be
the law conditioned on $C$. For nonnegative weights $\nu, \mu$ on the answers let $\mathrm{KL}(\nu
\Vert \mu) = \sum_y \nu(y) \log(\nu(y) / \mu(y))$, with $0 \log 0 = 0$. Then:

1. $\mathrm{KL}(\pi_C \Vert \pi) = -\log \pi(C)$;
2. for every probability law $\nu$ on the answers that charges only allowed answers of positive
   probability, $\mathrm{KL}(\nu \Vert \pi) = \mathrm{KL}(\nu \Vert \pi_C) - \log \pi(C)$ and
   $\mathrm{KL}(\nu \Vert \pi_C) \ge 0$, so $\mathrm{KL}(\nu \Vert \pi) \ge -\log \pi(C)$;
3. $\mathrm{KL}(M \Vert \pi) = -\sum_y M(y) \log Z(y)$;
4. $\mathrm{KL}(M \Vert \pi) \ge -\log \pi(C)$;
5. $\mathrm{KL}(M \Vert \pi_C) = \mathrm{KL}(M \Vert \pi) - \mathrm{KL}(\pi_C \Vert \pi)$.

Source: derived here for nonnegative weights. For probability laws, items 1 and 2 say that the
conditioned law is the law closest to $\pi$ in relative entropy among the laws carried by the
allowed answers of positive probability, an elementary fact. -/
theorem masked_cost (hq : ∀ u a, 0 ≤ q u a) {C : Set (Fin H → T)} (hC : 0 < mass H q C) :
    relEnt (conditioned H q C) (prob H q) = -Real.log (mass H q C) ∧
    (∀ ν : (Fin H → T) → ℝ, (∀ y, 0 ≤ ν y) → ∑ y, ν y = 1 →
      (∀ y, ν y ≠ 0 → y ∈ C ∧ 0 < prob H q y) →
      relEnt ν (prob H q) = relEnt ν (conditioned H q C) - Real.log (mass H q C) ∧
        0 ≤ relEnt ν (conditioned H q C)) ∧
    relEnt (masked H q C) (prob H q) =
      -expectation (masked H q C) (fun y => Real.log (normalizer H q C y)) ∧
    -Real.log (mass H q C) ≤ relEnt (masked H q C) (prob H q) ∧
    relEnt (masked H q C) (conditioned H q C) =
      relEnt (masked H q C) (prob H q) - relEnt (conditioned H q C) (prob H q) := by
  classical
  obtain ⟨hM0, hM1, hMZ, -⟩ := masked_spec hq hC
  set m := mass H q C with hm
  -- The relative entropy of the conditional law.
  have hcondπ : relEnt (conditioned H q C) (prob H q) = -Real.log m := by
    have hterm : ∀ y, conditioned H q C y * Real.log (conditioned H q C y / prob H q y) =
        conditioned H q C y * -Real.log m := by
      intro y
      by_cases hy : y ∈ C ∧ 0 < prob H q y
      · have e : conditioned H q C y / prob H q y = m⁻¹ := by
          rw [conditioned, ← hm]
          simp only [hy.1, ↓reduceIte]
          field_simp
          exact div_self hy.2.ne'
        rw [e, Real.log_inv]
      · have h0 : conditioned H q C y = 0 := by
          rw [conditioned]
          by_cases hyC : y ∈ C
          · have hp : prob H q y = 0 :=
              le_antisymm (not_lt.1 fun h => hy ⟨hyC, h⟩) (prob_nonneg H hq y)
            simp [hyC, hp]
          · simp [hyC]
        rw [h0, zero_mul, zero_mul]
    unfold relEnt
    simp_rw [hterm, ← sum_mul, sum_cond hC, one_mul]
  -- The decomposition for a law on the allowed answers of positive probability.
  have hdec : ∀ ν : (Fin H → T) → ℝ, (∀ y, 0 ≤ ν y) → ∑ y, ν y = 1 →
      (∀ y, ν y ≠ 0 → y ∈ C ∧ 0 < prob H q y) →
      relEnt ν (prob H q) = relEnt ν (conditioned H q C) - Real.log m ∧
        0 ≤ relEnt ν (conditioned H q C) := by
    intro ν hν0 hν1 hνs
    refine ⟨?_, relEnt_nonneg hν0 (cond_nonneg hq C) (by rw [sum_cond hC, hν1])
      fun y hy => ?_⟩
    · have hterm : ∀ y, ν y * Real.log (ν y / conditioned H q C y) =
          ν y * Real.log (ν y / prob H q y) + ν y * Real.log m := by
        intro y
        by_cases hy : ν y = 0
        · simp [hy]
        · obtain ⟨hyC, hpy⟩ := hνs y hy
          have hνp : 0 < ν y := (hν0 y).lt_of_ne' hy
          have e : ν y / conditioned H q C y = ν y * m / prob H q y := by
            rw [conditioned, ← hm]
            simp only [hyC, ↓reduceIte]
            field_simp
          rw [e, Real.log_div (by positivity) hpy.ne', Real.log_mul hνp.ne' hC.ne',
            Real.log_div hνp.ne' hpy.ne']
          ring
      unfold relEnt
      simp_rw [hterm, sum_add_distrib, ← sum_mul, hν1, one_mul]
      ring
    · obtain ⟨hyC, hpy⟩ := hνs y hy
      rw [conditioned]
      simp only [hyC, ↓reduceIte]
      exact div_pos hpy hC
  have hMs : ∀ y, masked H q C y ≠ 0 → y ∈ C ∧ 0 < prob H q y := masked_support hq C
  obtain ⟨hMdec, hMgibbs⟩ := hdec (masked H q C) hM0 hM1 hMs
  refine ⟨hcondπ, hdec, ?_, by linarith, by rw [hMdec, hcondπ]; ring⟩
  -- The relative entropy of the masked law is the mean of `-log Z`.
  unfold relEnt expectation
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : masked H q C y = 0
  · simp [hy]
  · obtain ⟨hyC, hpy⟩ := hMs y hy
    have hZ := normalizer_pos H hq C y hy
    have hMp : 0 < masked H q C y := (hM0 y).lt_of_ne' hy
    have h := hMZ y
    simp only [hyC, ↓reduceIte] at h
    rw [← h, div_mul_eq_div_div, div_self hMp.ne', one_div, Real.log_inv]
    ring

end Theorems

end Cslib.MachineLearning.MaskedDecoding
