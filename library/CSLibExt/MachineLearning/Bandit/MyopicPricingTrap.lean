/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior
import Mathlib.Tactic

/-!
# A greedy seller can stop learning for ever

A seller does not know which of finitely many demand curves is the true one. It keeps Bayesian
weights on them and, in each round, offers a price chosen from its current weights, for example the
price that maximizes the expected revenue of that round, and then updates its weights on whether the
customer bought. Does it learn the true demand? Not necessarily: if, at the price it chooses, all
demand curves predict the same purchase probability, strictly between $0$ and $1$, the answer tells
it nothing, its weights do not move, and it offers the same price in every later round.

**Setting.** Each model $\theta$ has a demand $d_\theta(p)$, the probability of a purchase at the
price $p$ when this number is in $[0, 1]$. A rule $\rho$ maps weights $\pi$ on the models to a
price. After a purchase at the price $p$ the weights are updated by Bayes' rule with the likelihoods
$d_\theta(p)$, after a refusal with $1 - d_\theta(p)$.

* `belief`: the weights after a list of answers, for any rule $\rho$.
* `belief_eq_of_agree`: if the initial weights $\pi_0$ have total one and every model predicts the
  same purchase probability $c$ at the price $\rho(\pi_0)$, with $c \ne 0$ and $c \ne 1$, the
  weights are $\pi_0$ after every list of answers.
* `expected_revenue_of_agree`: under the same hypotheses the price is $\rho(\pi_0)$ in every round,
  and the mean revenue of $T$ rounds is $T\rho(\pi_0)D(\rho(\pi_0))$ for every true demand $D$ with
  values in $[0, 1]$ at that price.
* `myopic_linear`: for two linear demands $a_\theta - b_\theta p$, the greedy price at the weight
  $q$ on the first maximizes the expected revenue of one round, the demands cross at one price, and
  a weight strictly between $0$ and $1$ at which the greedy price is the crossing price exists, and
  is then unique, exactly when the crossing price lies strictly between the best prices of the two
  demands; also the loss per round of a price against the best one. At such a weight the seller is
  trapped, by `belief_eq_of_agree`, when the common purchase probability is neither $0$ nor $1$.
* `trap_example`: the demands $1 - p$ and $1/2 - p/4$ with the weight $1/3$ on the first: the greedy
  price is $2/3$, the weights never move, and the mean revenue of $T$ rounds is $2T/9$ under either
  demand, against $1/4$ per round at the best price of either demand.

**Reading.** In the example, from the weight $1/3$ on the first demand, the greedy seller offers
$2/3$ for ever and loses $T/36 = T(1/4 - 2/9)$ in the mean over $T$ rounds against the best price of
the true demand, whichever of the two is true. "For ever" holds from the trapping weights:
whether a seller that starts from other weights reaches them is not stated here.

## References

* J. M. Harrison, N. B. Keskin and A. Zeevi, *Bayesian dynamic pricing policies: learning and
  earning under a binary prior distribution*, Management Science 58 (2012).
* A. McLennan, *Price dispersion and incomplete learning in the long run*, Journal of Economic
  Dynamics and Control 7 (1984).
-/

@[expose] public section

open Finset MathlibExt.Probability.Statistics.Bayesian

namespace Cslib.MachineLearning.Bandit.MyopicPricing

variable {Θ : Type*} [Fintype Θ]

/-- **Weights of a Bayesian seller after a list of answers.** For finitely many demand models
$\theta$ with demand functions $d_\theta$, a rule $\rho$ that maps weights on the models to a price,
initial weights $\pi_0$ and a list of answers (true for a purchase), update the current weights
$\pi$ after each answer by Bayes' rule at the price $\rho(\pi)$: multiply $\pi_\theta$ by the
likelihood $d_\theta(\rho(\pi))$ of a purchase, or $1 - d_\theta(\rho(\pi))$ of a refusal, and
divide by the sum over the models, with the zero weights when that sum is $0$. For nonnegative
weights of total one, demands with values in $[0, 1]$ and sums that are not $0$ these are posterior
probabilities; otherwise they are only the formula.

Source: introduced here; the update is Bayes' rule for finitely many hypotheses. -/
noncomputable def belief (d : Θ → ℝ → ℝ) (ρ : (Θ → ℝ) → ℝ) (π₀ : Θ → ℝ) (h : List Bool) :
    Θ → ℝ :=
  h.foldl (fun π b => finitePosterior π fun θ => if b then d θ (ρ π) else 1 - d θ (ρ π)) π₀

-- An answer whose likelihood is the same nonzero number under every model leaves a belief of
-- total weight one unchanged.
private theorem finitePosterior_const {π : Θ → ℝ} (hπ : ∑ θ, π θ = 1) {l : ℝ} (hl : l ≠ 0) :
    finitePosterior π (fun _ => l) = π := by
  funext θ
  have hE : finiteEvidence π (fun _ => l) = l := by
    simp only [finiteEvidence, ← sum_mul, hπ, one_mul]
  simp only [finitePosterior, hE]
  field_simp

/-- **From weights of total one, where all models predict the same purchase probability, strictly
between 0 and 1, the weights never move.** Let $\pi_0$ be weights of total one on finitely many
demand models and $\rho$ a rule from weights to prices, and suppose that at the price $\rho(\pi_0)$
every model predicts the same purchase probability $c$, with $c \ne 0$ and $c \ne 1$. Then after
every list of answers the weights are $\pi_0$, so the seller offers the price $\rho(\pi_0)$ in every
round.

Source: in substance A. McLennan, *Price dispersion and incomplete learning in the long run*,
Journal of Economic Dynamics and Control 7 (1984), for two demand curves and a belief at which the
chosen price is their crossing price, and J. M. Harrison, N. B. Keskin and A. Zeevi, *Bayesian
dynamic pricing policies: learning and earning under a binary prior distribution*, Management
Science 58 (2012), for a myopic Bayesian seller that stops learning at a price where the demand
models agree. Derived here: the statement for finitely many models and every rule. -/
theorem belief_eq_of_agree (d : Θ → ℝ → ℝ) (ρ : (Θ → ℝ) → ℝ) {π₀ : Θ → ℝ} {c : ℝ}
    (hπ : ∑ θ, π₀ θ = 1) (hagree : ∀ θ, d θ (ρ π₀) = c) (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (h : List Bool) : belief d ρ π₀ h = π₀ := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h b ih =>
    simp only [belief, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]
    have hl : (fun θ => if b then d θ (ρ π₀) else 1 - d θ (ρ π₀)) =
        fun _ => if b then c else 1 - c := by
      funext θ; rw [hagree]
    rw [hl]
    apply finitePosterior_const hπ
    split_ifs
    · exact hc0
    · exact sub_ne_zero.2 (Ne.symm hc1)


-- For independent answers, each a purchase with the same number `x`, the weight of the answer
-- sequences with a purchase in round `s` is `x`.
private theorem sum_prod_mul_indicator (T : ℕ) (x : ℝ) (s : Fin T) :
    ∑ h : Fin T → Bool, (∏ t, if h t then x else 1 - x) * (if h s then 1 else 0) = x := by
  classical
  let f : Fin T → Bool → ℝ := fun t b =>
    (if b then x else 1 - x) * (if t = s then (if b then 1 else 0) else 1)
  have h1 : ∀ h : Fin T → Bool,
      (∏ t, if h t then x else 1 - x) * (if h s then 1 else 0) = ∏ t, f t (h t) := by
    intro h
    simp only [f, prod_mul_distrib]
    congr 1
    rw [prod_ite_eq' univ s (fun t => if h t then (1 : ℝ) else 0)]
    simp
  have h2 : ∀ t, ∑ b, f t b = if t = s then x else 1 := by
    intro t
    by_cases ht : t = s
    · simp [f, ht]
    · simp [f, ht]
  simp only [h1]
  rw [← Fintype.prod_sum f]
  simp only [h2]
  rw [prod_ite_eq' univ s (fun _ => x)]
  simp

/-- **A trapped seller earns $T\rho(\pi_0)D(\rho(\pi_0))$ in the mean over $T$ rounds, for every
true demand $D$ with a value in $[0, 1]$ at the price $\rho(\pi_0)$.** Under the hypotheses of the
trap, let the price $p_t$ of round $t$ be $\rho$ of the weights after the answers of the rounds $0,
\dots, t - 1$, and weight each sequence of $T$ answers by the product over the rounds of $D(p_t)$
for a purchase and $1 - D(p_t)$ for a refusal. Then the weighted sum of the revenues, the sums of
the prices of the purchases, is $T\rho(\pi_0)D(\rho(\pi_0))$. For a demand $D$ with values in $[0,
1]$ at the price $\rho(\pi_0)$ the weights are the law of the answers of customers who buy at the
price $p$ with probability $D(p)$, independently, and the sum is the mean revenue of $T$ rounds; for
other reals only the identity.

Source: derived here. -/
theorem expected_revenue_of_agree (d : Θ → ℝ → ℝ) (ρ : (Θ → ℝ) → ℝ) {π₀ : Θ → ℝ} {c : ℝ}
    (hπ : ∑ θ, π₀ θ = 1) (hagree : ∀ θ, d θ (ρ π₀) = c) (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (D : ℝ → ℝ) (T : ℕ) :
    let P := fun (h : Fin T → Bool) (t : Fin T) =>
      ρ (belief d ρ π₀ (List.ofFn fun j : Fin t => h (Fin.castLE t.isLt.le j)))
    ∑ h : Fin T → Bool, (∏ t, if h t then D (P h t) else 1 - D (P h t)) *
        ∑ t, (if h t then P h t else 0) = T * (ρ π₀ * D (ρ π₀)) := by
  intro P
  have hP : ∀ h t, P h t = ρ π₀ := fun h t => by
    simp only [P, belief_eq_of_agree d ρ hπ hagree hc0 hc1]
  simp only [hP]
  have e : ∀ h : Fin T → Bool, (∑ t, if h t then ρ π₀ else 0) =
      ∑ t, ρ π₀ * (if h t then 1 else 0) := fun h =>
    sum_congr rfl fun t _ => by split_ifs <;> ring
  simp only [e, mul_sum]
  rw [sum_comm]
  have e2 : ∀ t : Fin T, ∑ h : Fin T → Bool,
      (∏ s, if h s then D (ρ π₀) else 1 - D (ρ π₀)) * (ρ π₀ * (if h t then 1 else 0)) =
      ρ π₀ * D (ρ π₀) := by
    intro t
    calc ∑ h : Fin T → Bool,
          (∏ s, if h s then D (ρ π₀) else 1 - D (ρ π₀)) * (ρ π₀ * (if h t then 1 else 0))
        = ρ π₀ * ∑ h : Fin T → Bool,
          (∏ s, if h s then D (ρ π₀) else 1 - D (ρ π₀)) * (if h t then 1 else 0) := by
          rw [mul_sum]
          exact sum_congr rfl fun h _ => by ring
      _ = ρ π₀ * D (ρ π₀) := by rw [sum_prod_mul_indicator]
  simp only [e2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]


/-! ### Two linear demands -/

-- The greedy price is a crossing price exactly when a linear equation in the belief holds.
private theorem greedy_eq_iff {a₁ b₁ a₂ b₂ q c : ℝ} (hB : 0 < q * b₁ + (1 - q) * b₂) :
    (q * a₁ + (1 - q) * a₂) / (2 * (q * b₁ + (1 - q) * b₂)) = c ↔
      q * (a₁ - 2 * b₁ * c) + (1 - q) * (a₂ - 2 * b₂ * c) = 0 := by
  rw [div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- **For two linear demands $a_\theta - b_\theta p$ with $b_1, b_2 > 0$, $b_1 \ne b_2$ and $a_1,
a_2$ not both $0$, a weight strictly between $0$ and $1$ has the crossing price as greedy price
exactly when the crossing price lies strictly between the two best prices, and there is then only
one.** Let the demands be $a_1 - b_1 p$ and $a_2 - b_2 p$ with $b_1, b_2 > 0$, $b_1 \ne b_2$, and
$a_1, a_2$ not both $0$. For a weight $q$ on the first demand let $P(q) = (q a_1 + (1 - q) a_2) /
(2(q b_1 + (1 - q) b_2))$, and let $c = (a_1 - a_2)/(b_1 - b_2)$.

1. For $0 \le q \le 1$, $P(q)$ maximizes the expected revenue
   $p\,(q(a_1 - b_1 p) + (1 - q)(a_2 - b_2 p))$ of one round over all real prices $p$ (the demands
   are probabilities only where their values are in $[0, 1]$).
2. The two demands are equal at the price $p$ exactly when $p = c$.
3. There is a weight $q$ with $0 < q < 1$ and $P(q) = c$, and then exactly one, if and only if
   $(a_1/(2b_1) - c)(a_2/(2b_2) - c) < 0$: the crossing price lies strictly between the best prices
   $a_1/(2b_1)$ and $a_2/(2b_2)$ of the two demands. If the crossing price equals one of the two
   best prices, there is no such weight.
4. For all real $a$, $b > 0$ and $p$, the revenue $a^2/(4b)$ of the demand $a - bp$ at its best
   price $a/(2b)$ exceeds the revenue $p(a - bp)$ by $b(a/(2b) - p)^2$.

Source: in substance, for two demand curves, a belief at which the chosen price is their crossing
price is in A. McLennan, *Price dispersion and incomplete learning in the long run*, Journal of
Economic Dynamics and Control 7 (1984), and in J. M. Harrison, N. B. Keskin and A. Zeevi, *Bayesian
dynamic pricing policies: learning and earning under a binary prior distribution*, Management
Science 58 (2012). Derived here: the condition on the two best prices, the uniqueness, the loss per
round, and the proof. -/
theorem myopic_linear {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ ≠ 0 ∨ a₂ ≠ 0) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hne : b₁ ≠ b₂) :
    let P := fun q : ℝ => (q * a₁ + (1 - q) * a₂) / (2 * (q * b₁ + (1 - q) * b₂))
    let c := (a₁ - a₂) / (b₁ - b₂)
    (∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ, p * (q * (a₁ - b₁ * p) + (1 - q) * (a₂ - b₂ * p)) ≤
        P q * (q * (a₁ - b₁ * P q) + (1 - q) * (a₂ - b₂ * P q))) ∧
    (∀ p : ℝ, a₁ - b₁ * p = a₂ - b₂ * p ↔ p = c) ∧
    ((∃ q, q ∈ Set.Ioo (0 : ℝ) 1 ∧ P q = c) ↔
      (a₁ / (2 * b₁) - c) * (a₂ / (2 * b₂) - c) < 0) ∧
    ((∃! q, q ∈ Set.Ioo (0 : ℝ) 1 ∧ P q = c) ↔
      (a₁ / (2 * b₁) - c) * (a₂ / (2 * b₂) - c) < 0) ∧
    ∀ a b : ℝ, 0 < b → ∀ p : ℝ, a ^ 2 / (4 * b) - p * (a - b * p) = b * (a / (2 * b) - p) ^ 2 := by
  intro P c
  have hsub : b₁ - b₂ ≠ 0 := sub_ne_zero.2 hne
  have hBpos : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 < q * b₁ + (1 - q) * b₂ := by
    intro q ⟨h0, h1⟩
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · simp [hb₂]
    · nlinarith
  refine ⟨fun q hq p => ?_, fun p => ?_, and_assoc.1 ⟨?_, fun a b hb p => ?_⟩⟩
  · -- the revenue is a concave quadratic in the price
    have hB := hBpos q hq
    set A := q * a₁ + (1 - q) * a₂
    set B := q * b₁ + (1 - q) * b₂
    have e1 : ∀ x : ℝ, x * (q * (a₁ - b₁ * x) + (1 - q) * (a₂ - b₂ * x)) = x * (A - B * x) :=
      fun x => by simp only [A, B]; ring
    rw [e1, e1]
    have hP : P q = A / (2 * B) := rfl
    rw [hP]
    have key : A / (2 * B) * (A - B * (A / (2 * B))) - p * (A - B * p) =
        B * (p - A / (2 * B)) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg (p - A / (2 * B))]
  · -- the crossing price
    constructor
    · intro h
      simp only [c]
      rw [eq_div_iff hsub]
      linarith
    · intro h
      simp only [c] at h
      rw [h]
      field_simp
      ring
  · -- the trapping belief
    set α := a₁ - 2 * b₁ * c
    set β := a₂ - 2 * b₂ * c
    have hcond : (a₁ / (2 * b₁) - c) * (a₂ / (2 * b₂) - c) = α * β / (4 * b₁ * b₂) := by
      simp only [α, β]
      field_simp
      ring
    rw [hcond, div_neg_iff]
    have h4 : 0 < 4 * b₁ * b₂ := by positivity
    have hPq : ∀ q ∈ Set.Icc (0 : ℝ) 1, P q = c ↔ q * α + (1 - q) * β = 0 :=
      fun q hq => greedy_eq_iff (hBpos q hq)
    have hfwd : (∃ q, q ∈ Set.Ioo (0 : ℝ) 1 ∧ P q = c) →
        0 < α * β ∧ 4 * b₁ * b₂ < 0 ∨ α * β < 0 ∧ 0 < 4 * b₁ * b₂ := by
      rintro ⟨q, ⟨hq0, hq1⟩, hPc⟩
      have hlin := (hPq q ⟨hq0.le, hq1.le⟩).1 hPc
      right
      refine ⟨?_, h4⟩
      by_contra hab
      push Not at hab
      -- same signs force both to vanish, hence `c = 0` and `a₁ = 0`
      have e1 : q * α ^ 2 + (1 - q) * (α * β) = 0 := by
        have := congrArg (fun x => α * x) hlin
        simp only [mul_zero] at this
        linarith
      have e2 : (1 - q) * β ^ 2 + q * (α * β) = 0 := by
        have := congrArg (fun x => β * x) hlin
        simp only [mul_zero] at this
        linarith
      have t1 : 0 ≤ q * α ^ 2 := by positivity
      have t2 : 0 ≤ (1 - q) * (α * β) := mul_nonneg (by linarith) hab
      have t3 : 0 ≤ (1 - q) * β ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have t4 : 0 ≤ q * (α * β) := mul_nonneg hq0.le hab
      have hα0 : α = 0 := by
        have : q * α ^ 2 = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_left hq0.ne'
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      have hβ0 : β = 0 := by
        have : (1 - q) * β ^ 2 = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_left (by linarith)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      have hc : c * (b₁ - b₂) = a₁ - a₂ := by
        simp only [c]
        field_simp
      have hc0 : c = 0 := by
        simp only [α, β] at hα0 hβ0
        have h' : c * (b₁ - b₂) = 0 := by linear_combination -hc - hα0 + hβ0
        exact (mul_eq_zero.1 h').resolve_right hsub
      simp only [α, β] at hα0 hβ0
      rw [hc0] at hα0 hβ0
      rcases ha with ha | ha
      · exact ha (by linarith)
      · exact ha (by linarith)
    have hbwd : 0 < α * β ∧ 4 * b₁ * b₂ < 0 ∨ α * β < 0 ∧ 0 < 4 * b₁ * b₂ →
        ∃! q, q ∈ Set.Ioo (0 : ℝ) 1 ∧ P q = c := by
      rintro (⟨-, hneg⟩ | ⟨hab, -⟩)
      · linarith
      · have hne' : β - α ≠ 0 := by
          intro h
          have : α = β := by linarith
          rw [this] at hab
          nlinarith [sq_nonneg β]
        have hα : α ≠ 0 := by rintro h; rw [h, zero_mul] at hab; exact lt_irrefl _ hab
        have hq : β / (β - α) ∈ Set.Ioo (0 : ℝ) 1 := by
          rcases lt_or_gt_of_ne hα with hα | hα
          · have hβ : 0 < β := by nlinarith
            constructor
            · apply div_pos hβ; linarith
            · rw [div_lt_one (by linarith)]; linarith
          · have hβ : β < 0 := by nlinarith
            constructor
            · apply div_pos_of_neg_of_neg hβ; linarith
            · rw [div_lt_one_of_neg (by linarith)]; linarith
        refine ⟨β / (β - α), ⟨hq, ?_⟩, ?_⟩
        · rw [hPq _ ⟨hq.1.le, hq.2.le⟩]
          field_simp
          ring
        · rintro q ⟨⟨hq0, hq1⟩, hPc⟩
          have hlin := (hPq q ⟨hq0.le, hq1.le⟩).1 hPc
          rw [eq_div_iff hne']
          linarith
    exact ⟨⟨hfwd, fun h => (hbwd h).exists⟩, ⟨fun h => hfwd h.exists, hbwd⟩⟩
  · field_simp
    ring

/-! ### An example -/

/-- **With the demands $1 - p$ and $1/2 - p/4$ and the weight $1/3$ on the first, the greedy seller
offers $2/3$ for ever and earns $2T/9$ in the mean over $T$ rounds, against $1/4$ per round at the
best price of either demand.** Both demands take values in $[0, 1]$ for prices in $[0, 1]$. At the
weights $\pi_1, \pi_2$ the seller offers $(\pi_1 + \pi_2/2)/(2(\pi_1 + \pi_2/4))$, the greedy price
of the characterization for two linear demands at the weights $q$ and $1 - q$. Starting from the
weights $1/3$ and $2/3$:

1. the price is $2/3$, and the weights are $1/3$ and $2/3$ after every list of answers;
2. the mean revenue of $T$ rounds, with the answers drawn from either demand, is $2T/9$;
3. the revenue $p\,d(p)$ of one round is at most $1/4$ for each demand $d$ and every real price, and
   equals $1/4$ at the price $1/2$ for the first demand and $1$ for the second.

Source: derived here. -/
theorem trap_example (T : ℕ) :
    let d : Bool → ℝ → ℝ := fun θ p => if θ then 1 - p else 1 / 2 - p / 4
    let ρ : (Bool → ℝ) → ℝ := fun π => (π true + π false / 2) / (2 * (π true + π false / 4))
    let π₀ : Bool → ℝ := fun θ => if θ then 1 / 3 else 2 / 3
    ρ π₀ = 2 / 3 ∧ (∀ h, belief d ρ π₀ h = π₀) ∧
    (∀ θ, ∀ p ∈ Set.Icc (0 : ℝ) 1, d θ p ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ θ,
      let P := fun (h : Fin T → Bool) (t : Fin T) =>
        ρ (belief d ρ π₀ (List.ofFn fun j : Fin t => h (Fin.castLE t.isLt.le j)))
      ∑ h : Fin T → Bool, (∏ t, if h t then d θ (P h t) else 1 - d θ (P h t)) *
        ∑ t, (if h t then P h t else 0) = T * (2 / 9)) ∧
    (∀ θ p, p * d θ p ≤ 1 / 4) ∧ (∀ θ, ∃ p ∈ Set.Icc (0 : ℝ) 1, p * d θ p = 1 / 4) := by
  intro d ρ π₀
  have hρ : ρ π₀ = 2 / 3 := by norm_num [ρ, π₀]
  have hπ : ∑ θ, π₀ θ = 1 := by norm_num [π₀]
  have hagree : ∀ θ, d θ (ρ π₀) = 1 / 3 := by
    intro θ
    rw [hρ]
    cases θ <;> norm_num [d]
  refine ⟨hρ, belief_eq_of_agree d ρ hπ hagree (by norm_num) (by norm_num), ?_, ?_, ?_, ?_⟩
  · intro θ p ⟨h0, h1⟩
    cases θ <;> simp only [d, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
  · intro θ
    have := expected_revenue_of_agree d ρ hπ hagree (by norm_num) (by norm_num) (d θ) T
    simp only at this ⊢
    rw [this, hρ]
    cases θ <;> norm_num [d]
  · intro θ p
    cases θ <;> simp only [d, Bool.false_eq_true, ↓reduceIte] <;>
      nlinarith [sq_nonneg (p - 1 / 2), sq_nonneg (p - 1)]
  · intro θ
    cases θ
    · exact ⟨1, ⟨by norm_num, by norm_num⟩, by norm_num [d]⟩
    · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num [d]⟩

end Cslib.MachineLearning.Bandit.MyopicPricing
