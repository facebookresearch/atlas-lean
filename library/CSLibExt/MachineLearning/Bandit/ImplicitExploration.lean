/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ObliviousAdversarial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import MathlibExt.Probability.FiniteProbability

/-!
# Implicit-exploration loss estimates

In a `k`-armed oblivious adversarial bandit, the losses `y_t(i) ∈ [0, 1]` are fixed in advance,
and a policy plays the arm `A_t` drawn from its distribution `p_t` at the history of the earlier
rounds, then observes only the loss `y_t(A_t)`. For `γ > 0`, the implicit-exploration (IX)
estimate of the loss of arm `i` in round `t` is

  `ℓ̃_t(i) = y_t(i) 1{A_t = i} / (p_t(i) + γ)`.

The extra `γ` in the denominator biases the estimate downwards and keeps it bounded by `1 / γ`.
Its sums over the rounds rarely exceed the true cumulative losses by much: for coefficients
`α_t(i) ∈ [0, 2γ]` that depend only on the round and the history of the earlier rounds,

* `𝔼[exp (∑_t ∑_i α_t(i) (ℓ̃_t(i) - y_t(i)))] ≤ 1`, so the probability that this sum is at least
  `log (1/δ)` is at most `δ`;
* with probability at least `1 - δ`, `∑_t (ℓ̃_t(i) - y_t(i)) < log (k/δ) / (2γ)` for every arm `i`
  at once.

## Main definitions

* `ixEstimate`: the IX loss estimate.

## Main statements

* `expect_exp_le_one_and_toOuterMeasure_le`: the exponential moment bound and its tail.
* `toOuterMeasure_exists_le_sum_ixEstimate_sub_le`: the bound for all arms at once.

## Proof outline

* In one round, write `p_j` for the probability of arm `j` and `z = α_j y_j / p_j`. Since
  `α_j y_j ≤ 2γ`, `α_j y_j / (p_j + γ) ≤ 2z / (z + 2) ≤ log (1 + z)`, so
  `p_j exp (α_j y_j / (p_j + γ)) ≤ p_j + α_j y_j`. Only the arm played has a nonzero estimate,
  so the expectation of the exponential over the arm is at most
  `(1 + ∑_j α_j y_j) exp (-∑_j α_j y_j) ≤ 1`.
* Over the rounds, the action law of `n + 1` rounds draws the last arm given the first `n`
  (`expect_actionLaw_succ`), and the coefficients and the distribution of the last round are
  functions of the first `n` arms, so the bound follows by induction on the horizon.
* Markov's inequality gives the tail; a union bound over the arms, with `α_t(i') = 2γ` for
  `i' = i` and `0` otherwise, gives the bound for all arms.

## Conventions

The table of losses is a reward table of `ObliviousAdversarial` whose entries are read as
losses: the policy observes the entry of the arm it plays. The coefficients are given, like a
policy, as a function of the round `t` and of the history of the `t` earlier rounds, which makes
them predictable. Probabilities of sets of arm sequences are those of the outer measure of the
action law. Rounds and arms are counted from `0`.

## References

* G. Neu, *Explore No More: Improved High-Probability Regret Bounds for Non-Stochastic Bandits*,
  NeurIPS 2015 (not read; unverified).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {k n : ℕ}

/-- **Implicit-exploration loss estimate.** Fix $k$ arms, a horizon $n$, a table of losses
$y = (y_t(i))$, a policy $\pi$ and a real number $\gamma$. For a sequence of arms
$a = (a_0, \dots, a_{n-1})$, a round $t$ and an arm $i$, let $p_t(i)$ be the probability that
$\pi$ gives the arm $i$ at the history of the rounds before $t$, the arms $a_s$ and the losses
$y_s(a_s)$ for $s < t$. The implicit-exploration estimate of the loss of the arm $i$ in round $t$
is

$$\tilde\ell_t(i) = \frac{y_t(i)\, \mathbf{1}\{a_t = i\}}{p_t(i) + \gamma},$$

with the convention $x / 0 = 0$, so that a zero denominator, possible only when
$\gamma \le 0$, gives the value $0$. The bounds on these estimates take $\gamma > 0$, and then
the denominator is positive.

Source: derived here. Background: G. Neu, *Explore No More: Improved High-Probability Regret
Bounds for Non-Stochastic Bandits*, NeurIPS 2015 (not read; unverified). -/
noncomputable def ixEstimate (π : Policy k) (γ : ℝ) (y : Fin n → Fin k → ℝ)
    (a : Fin n → Fin k) (t : Fin n) (i : Fin k) : ℝ :=
  (if a t = i then y t i else 0) / ((π t (Fin.take t t.isLt.le (history y a)) i).toReal + γ)

/-! ### One round -/

/- For `p > 0`, `γ > 0`, `0 ≤ r ≤ 1` and `0 ≤ α ≤ 2γ`: `exp (α r / (p + γ)) ≤ 1 + α r / p`. -/
private theorem exp_mul_div_add_le {p γ r α : ℝ} (hp : 0 < p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 2 * γ) :
    Real.exp (α * r / (p + γ)) ≤ 1 + α * r / p := by
  have har : 0 ≤ α * r := mul_nonneg hα0 hr0
  have hz : 0 ≤ α * r / p := div_nonneg har hp.le
  have hαr : α * r ≤ 2 * γ := (mul_le_of_le_one_right hα0 hr1).trans hα1
  have heq : 2 * (α * r / p) / (α * r / p + 2) = α * r / (p + α * r / 2) := by
    have h1 : α * r / p + 2 ≠ 0 := by positivity
    have h2 : p + α * r / 2 ≠ 0 := by positivity
    field_simp
    ring
  have key : α * r / (p + γ) ≤ 2 * (α * r / p) / (α * r / p + 2) := by
    rw [heq]
    exact div_le_div_of_nonneg_left har (by positivity) (by linarith)
  calc Real.exp (α * r / (p + γ)) ≤ Real.exp (Real.log (1 + α * r / p)) :=
        Real.exp_le_exp.2 (key.trans (by simpa [add_comm] using Real.le_log_one_add_of_nonneg hz))
    _ = 1 + α * r / p := Real.exp_log (by linarith)

/- One round: for a distribution `p` on the arms, losses `r ∈ [0, 1]` and coefficients
`α ∈ [0, 2γ]`, the expectation over the arm `j ~ p` of
`exp (∑_i α_i (r_i 1{j = i} / (p_i + γ) - r_i))` is at most `1`. -/
private theorem expect_exp_round_le_one (p : PMF (Fin k)) {γ : ℝ} (r α : Fin k → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 2 * γ) :
    p.expect (fun j ↦ Real.exp (∑ i, α i * ((if j = i then r i else 0) / ((p i).toReal + γ) - r i)))
      ≤ 1 := by
  have hsum : ∀ j, ∑ i, α i * ((if j = i then r i else 0) / ((p i).toReal + γ) - r i) =
      α j * r j / ((p j).toReal + γ) - ∑ i, α i * r i := by
    intro j
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [mul_div_assoc]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hterm : ∀ j, (p j).toReal * Real.exp (α j * r j / ((p j).toReal + γ) - ∑ i, α i * r i) ≤
      ((p j).toReal + α j * r j) * Real.exp (-∑ i, α i * r i) := by
    intro j
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p j).toReal) with h0 | hpos
    · rw [← h0, zero_mul, zero_add]
      exact mul_nonneg (mul_nonneg (hα j).1 (hr j).1) (Real.exp_pos _).le
    · rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc (p j).toReal * Real.exp (α j * r j / ((p j).toReal + γ))
          ≤ (p j).toReal * (1 + α j * r j / (p j).toReal) :=
            mul_le_mul_of_nonneg_left
              (exp_mul_div_add_le hpos (hr j).1 (hr j).2 (hα j).1 (hα j).2) hpos.le
        _ = (p j).toReal + α j * r j := by field_simp
  rw [PMF.expect_eq_sum]
  simp_rw [hsum]
  have hR := Real.add_one_le_exp (∑ i, α i * r i)
  calc ∑ j, (p j).toReal * Real.exp (α j * r j / ((p j).toReal + γ) - ∑ i, α i * r i)
      ≤ ∑ j, ((p j).toReal + α j * r j) * Real.exp (-∑ i, α i * r i) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (1 + ∑ i, α i * r i) * Real.exp (-∑ i, α i * r i) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib,
          MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one]
    _ ≤ Real.exp (∑ i, α i * r i) * Real.exp (-∑ i, α i * r i) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-! ### All rounds -/

/- The weighted deviation of `n + 1` rounds is that of the first `n` rounds plus the term of the
last round, whose history is that of the first `n` arms. -/
private theorem sum_succ_eq (π : Policy k) (γ : ℝ)
    (α : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ) (y : Fin (n + 1) → Fin k → ℝ)
    (b : Fin (n + 1) → Fin k) :
    ∑ t : Fin (n + 1), ∑ i, α t (Fin.take t t.isLt.le (history y b)) i *
        (ixEstimate π γ y b t i - y t i) =
      ∑ t : Fin n, ∑ i, α t (Fin.take t t.isLt.le (history (Fin.init y) (Fin.init b))) i *
          (ixEstimate π γ (Fin.init y) (Fin.init b) t i - Fin.init y t i) +
        ∑ i, α n (history (Fin.init y) (Fin.init b)) i *
          ((if b (Fin.last n) = i then y (Fin.last n) i else 0) /
              ((π n (history (Fin.init y) (Fin.init b)) i).toReal + γ) - y (Fin.last n) i) := by
  rw [Fin.sum_univ_castSucc]
  rfl

/- The exponential moment bound, by induction on the horizon. -/
private theorem expect_exp_le_one (π : Policy k) {γ : ℝ} (hγ : 0 < γ)
    (α : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ)
    (hα : ∀ t h i, 0 ≤ α t h i ∧ α t h i ≤ 2 * γ) :
    ∀ {n : ℕ} (y : Fin n → Fin k → ℝ), (∀ t i, 0 ≤ y t i ∧ y t i ≤ 1) →
      (actionLaw π y).expect (fun a ↦ Real.exp (∑ t : Fin n, ∑ i,
        α t (Fin.take t t.isLt.le (history y a)) i * (ixEstimate π γ y a t i - y t i))) ≤ 1
  | 0, y, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero]
    exact (PMF.expect_const _ 1).le
  | n + 1, y, hy => by
    rw [expect_actionLaw_succ]
    refine le_trans (PMF.expect_le_expect fun a ↦ ?_)
      (expect_exp_le_one π hγ α hα (Fin.init y) fun t i ↦ hy _ _)
    simp only [sum_succ_eq, Fin.init_snoc, Fin.snoc_last, Real.exp_add]
    rw [PMF.expect_const_mul]
    refine (mul_le_mul_of_nonneg_left (expect_exp_round_le_one _ _ _ (fun i ↦ hy _ i)
      (fun i ↦ hα _ _ i)) (Real.exp_pos _).le).trans (mul_one _).le

/-- **Markov's inequality in exponential form, for a probability mass function $p$ on a finite
type, a real function $f$ and a real number $c$: the probability that $f \ge c$ is at most
$e^{-c} \, \mathbb{E}_p[e^f]$.**

Source: derived here. -/
theorem toOuterMeasure_le_of_expect_exp {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF β) (f : β → ℝ) (c : ℝ) :
    p.toOuterMeasure {b | c ≤ f b} ≤
      ENNReal.ofReal (Real.exp (-c) * p.expect fun b ↦ Real.exp (f b)) := by
  have := Fintype.ofFinite β
  rw [PMF.toOuterMeasure_apply_fintype, PMF.expect_eq_sum, Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun b _ ↦ by positivity]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases hb : c ≤ f b
  · rw [Set.indicator_of_mem (by exact hb)]
    calc p b = ENNReal.ofReal (p b).toReal := (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-c) * ((p b).toReal * Real.exp (f b))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 ≤ Real.exp (-c) * Real.exp (f b) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := p b))
        linarith
  · simp [hb]

/-- **Implicit-exploration estimates: exponential moment and tail.** Fix $k$ arms, a horizon $n$,
a table of losses $y_t(i) \in [0, 1]$ fixed in advance, a policy $\pi$ and $\gamma > 0$. Let
$(A_0, \dots, A_{n-1})$ be the arms that $\pi$ plays on $y$, with the action law of $\pi$ on $y$,
let $p_t(i)$ be the probability that $\pi$ gives the arm $i$ at the history of the rounds before
$t$, let $\tilde\ell_t(i) = y_t(i)\, \mathbf{1}\{A_t = i\} / (p_t(i) + \gamma)$ be the
implicit-exploration estimates, and let $\alpha_t(i)$ be coefficients with
$0 \le \alpha_t(i) \le 2\gamma$ that are functions of the round $t$, the arm $i$ and the history
of the rounds before $t$ (the arms played and the losses observed). Let

$$S = \sum_{t < n} \sum_{i} \alpha_t(i)\,\bigl(\tilde\ell_t(i) - y_t(i)\bigr).$$

Then:

1. $\mathbb{E}\bigl[e^{S}\bigr] \le 1$;
2. for every $\delta > 0$, the probability that $S \ge \log(1/\delta)$ is at most $\delta$.

Here $\log$ is the natural logarithm.

Source: derived here. Background: G. Neu, *Explore No More: Improved High-Probability Regret
Bounds for Non-Stochastic Bandits*, NeurIPS 2015 (not read; unverified). -/
theorem expect_exp_le_one_and_toOuterMeasure_le (π : Policy k) {γ : ℝ} (hγ : 0 < γ)
    (y : Fin n → Fin k → ℝ) (hy : ∀ t i, 0 ≤ y t i ∧ y t i ≤ 1)
    (α : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ)
    (hα : ∀ t h i, 0 ≤ α t h i ∧ α t h i ≤ 2 * γ) :
    (actionLaw π y).expect (fun a ↦ Real.exp (∑ t : Fin n, ∑ i,
        α t (Fin.take t t.isLt.le (history y a)) i * (ixEstimate π γ y a t i - y t i))) ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ →
        (actionLaw π y).toOuterMeasure {a | Real.log (1 / δ) ≤ ∑ t : Fin n, ∑ i,
          α t (Fin.take t t.isLt.le (history y a)) i * (ixEstimate π γ y a t i - y t i)} ≤
          ENNReal.ofReal δ := by
  have h1 := expect_exp_le_one π hγ α hα y hy
  refine ⟨h1, fun δ hδ ↦ (toOuterMeasure_le_of_expect_exp _ _ _).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  exact mul_le_of_le_one_right hδ.le h1

/-- **Implicit-exploration estimates do not exceed the losses by much, for all arms at once.** Fix
$k$ arms, a horizon $n$, a table of losses $y_t(i) \in [0, 1]$ fixed in advance, a policy $\pi$
and $\gamma > 0$. Let $(A_0, \dots, A_{n-1})$ be the arms that $\pi$ plays on $y$, with the action
law of $\pi$ on $y$, let $p_t(i)$ be the probability that $\pi$ gives the arm $i$ at the history of
the rounds before $t$, and let
$\tilde\ell_t(i) = y_t(i)\, \mathbf{1}\{A_t = i\} / (p_t(i) + \gamma)$ be the
implicit-exploration estimates. Then for every $\delta > 0$, the probability that

$$\sum_{t < n} \bigl(\tilde\ell_t(i) - y_t(i)\bigr) \ge \frac{\log(k/\delta)}{2\gamma}$$

for some arm $i$ is at most $\delta$. Here $\log$ is the natural logarithm.

Source: derived here. Background: G. Neu, *Explore No More: Improved High-Probability Regret
Bounds for Non-Stochastic Bandits*, NeurIPS 2015 (not read; unverified). -/
theorem toOuterMeasure_exists_le_sum_ixEstimate_sub_le (π : Policy k) {γ : ℝ} (hγ : 0 < γ)
    (y : Fin n → Fin k → ℝ) (hy : ∀ t i, 0 ≤ y t i ∧ y t i ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    (actionLaw π y).toOuterMeasure
        {a | ∃ i, Real.log (k / δ) / (2 * γ) ≤ ∑ t, (ixEstimate π γ y a t i - y t i)} ≤
      ENNReal.ofReal δ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hempty : {a : Fin n → Fin 0 | ∃ i : Fin 0,
        Real.log ((0 : ℕ) / δ) / (2 * γ) ≤ ∑ t, (ixEstimate π γ y a t i - y t i)} = ∅ := by
      ext a
      simp
    rw [hempty, MeasureTheory.measure_empty]
    exact bot_le
  · -- The coefficients `2γ` on the arm `i₀` and `0` elsewhere.
    let α' (i₀ : Fin k) : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ :=
      fun _ _ i ↦ if i = i₀ then 2 * γ else 0
    have hα' (i₀ : Fin k) : ∀ t h i, 0 ≤ α' i₀ t h i ∧ α' i₀ t h i ≤ 2 * γ := by
      intro t h i
      simp only [α']
      split_ifs <;> constructor <;> linarith
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hsub : {a | ∃ i, Real.log (k / δ) / (2 * γ) ≤ ∑ t, (ixEstimate π γ y a t i - y t i)} ⊆
        ⋃ i₀, {a | Real.log (1 / (δ / k)) ≤ ∑ t : Fin n, ∑ i,
          α' i₀ t (Fin.take t t.isLt.le (history y a)) i * (ixEstimate π γ y a t i - y t i)} := by
      rintro a ⟨i₀, h⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨i₀, ?_⟩
      have hS : ∑ t : Fin n, ∑ i, α' i₀ t (Fin.take t t.isLt.le (history y a)) i *
          (ixEstimate π γ y a t i - y t i) =
            2 * γ * ∑ t, (ixEstimate π γ y a t i₀ - y t i₀) := by
        simp only [α', ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [Finset.mul_sum]
      rw [hS, one_div_div]
      rwa [div_le_iff₀' (by positivity)] at h
    calc _ ≤ (actionLaw π y).toOuterMeasure (⋃ i₀, {a | Real.log (1 / (δ / k)) ≤ ∑ t : Fin n, ∑ i,
          α' i₀ t (Fin.take t t.isLt.le (history y a)) i * (ixEstimate π γ y a t i - y t i)}) :=
          MeasureTheory.measure_mono hsub
      _ ≤ ∑ i₀, (actionLaw π y).toOuterMeasure {a | Real.log (1 / (δ / k)) ≤ ∑ t : Fin n, ∑ i,
          α' i₀ t (Fin.take t t.isLt.le (history y a)) i * (ixEstimate π γ y a t i - y t i)} :=
          MeasureTheory.measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i₀ : Fin k, ENNReal.ofReal (δ / k) := Finset.sum_le_sum fun i₀ _ ↦
          (expect_exp_le_one_and_toOuterMeasure_le π hγ y hy (α' i₀) (hα' i₀)).2 _
            (div_pos hδ hk')
      _ = ENNReal.ofReal δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
            mul_div_cancel₀ _ hk'.ne']

end Cslib.MachineLearning.Bandit.Adversarial
