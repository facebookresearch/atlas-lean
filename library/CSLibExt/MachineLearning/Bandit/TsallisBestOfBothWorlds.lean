/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ObliviousAdversarial
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CSLibExt.MachineLearning.Bandit.Exp3
import CSLibExt.MachineLearning.Bandit.ObliviousAdversarialLossForm
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Basic

/-!
# Follow the regularized leader with the Tsallis entropy and a rate that changes with the round

In a `k`-armed oblivious adversarial bandit, the policy draws in round `t = 1, 2, …` an arm from the
probability vector `p_t` that minimizes `⟨p, L_t⟩ - (2/η_t) ∑_a √p_a`, where `L_t` holds the
importance-weighted estimates of the cumulative losses and `η_t = 1/(2 √t)` does not depend on the
horizon. Its regret is at most `6 √(k n)` on every reward table in `[0, 1]`, and it is logarithmic
in `n` when one arm leads every round by a margin, or leads on average on a random table, given the
earlier rows or with independent rows.

* `regret_anytimeTsallisInf_le`: the regret against an arm `i` is at most
  `𝔼[∑_t (6/√t) ∑_{a ≠ i} √p_t(a)]`; the regret is at most `6 √(k n)`; and it is at most
  `36 (1 + log n) ∑_{a ≠ i} 1/Δ_a` when `x_{t,i} - x_{t,a} ≥ Δ_a > 0` in every round.
* `integral_regret_anytimeTsallisInf_le`: on a random table whose rows give arm `i` a margin
  `Δ_a` over arm `a` on average, conditionally on the earlier rows or with independent rows, the
  expected regret against `i` is at most `36 (1 + log n) ∑_{a ≠ i} 1/Δ_a`; stochastic bandits
  are the case of independent rows with one law.

## References

* J. Zimmert and Y. Seldin, *Tsallis-INF: an optimal algorithm for stochastic and adversarial
  bandits*, Journal of Machine Learning Research 22(28), 1–49, 2021
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {k : ℕ}

-- The normalizing number `λ` for the cumulative estimated losses `L`: a number with
-- `L a + λ > 0` for every arm `a` and `∑_a (η (L a + λ))⁻² = 1` when there is one, else `0`.
open Classical in
/-- **Normalizing number of the Tsallis-entropy probabilities.** Let $k$ be a natural number, $\eta$
a real number and $L \in \mathbb{R}^k$. If some real $c$ satisfies $L_a + c > 0$ for every arm $a$
and $\sum_a (\eta (L_a + c))^{-2} = 1$, the normalizing number is such a $c$; there is then exactly
one, since $\eta \ne 0$, $k \ge 1$ and the sum decreases strictly in $c$. Otherwise the normalizing
number is $0$.

Source: the normalization of the weights of Tsallis-INF with $\alpha = 1/2$, J. Zimmert and Y.
Seldin, *Tsallis-INF: an optimal algorithm for stochastic and adversarial bandits*, Journal of
Machine Learning Research 22(28), 1–49, 2021. -/
noncomputable def anytimeLam (η : ℝ) (L : Fin k → ℝ) : ℝ :=
  if h : ∃ c, (∀ a, 0 < L a + c) ∧ ∑ a, 1 / (η * (L a + c)) ^ 2 = 1 then h.choose else 0

/-- **Probabilities of the Tsallis-entropy policy.** Let $k$ be a natural number, $\eta$ a real
number, $L \in \mathbb{R}^k$, and $\lambda$ the normalizing number of $L$: the $c$ with $L_a + c >
0$ for every $a$ and $\sum_a (\eta (L_a + c))^{-2} = 1$ when it exists, and $0$ otherwise. The
probability of arm $a$ is $p(a) = (\eta (L_a + \lambda))^{-2}$, with $1/0 = 0$; when the normalizing
number exists, $p$ is a probability vector with positive entries.

Source: the weights of Tsallis-INF with $\alpha = 1/2$, J. Zimmert and Y. Seldin, *Tsallis-INF: an
optimal algorithm for stochastic and adversarial bandits*, Journal of Machine Learning Research
22(28), 1–49, 2021; adapted: with the factor of the regularizer used here. -/
noncomputable def anytimeProb (η : ℝ) (L : Fin k → ℝ) (a : Fin k) : ℝ :=
  1 / (η * (L a + anytimeLam η L)) ^ 2

/-! ### The normalizing number -/

-- For `η > 0` and `k ≥ 1` arms, a normalizing number exists, by the intermediate value theorem.
private theorem exists_lam [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) :
    ∃ c, (∀ a, 0 < L a + c) ∧ ∑ a, 1 / (η * (L a + c)) ^ 2 = 1 := by
  obtain ⟨a₀, -, ha₀⟩ := exists_mem_eq_inf' univ_nonempty L
  set m := univ.inf' univ_nonempty L with hm_def
  have hm : ∀ a, m ≤ L a := fun a => inf'_le _ (mem_univ a)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.one_le
  have hk1 : (1 : ℝ) ≤ √k := Real.one_le_sqrt.2 hk
  have hη1 : 0 < 1 / η := by positivity
  have hc : 1 / η - m ≤ √k / η - m := by
    have : 1 / η ≤ √k / η := div_le_div_of_nonneg_right hk1 hη.le
    linarith
  have hpos : ∀ c ∈ Set.Icc (1 / η - m) (√k / η - m), ∀ a, 1 / η ≤ L a + c :=
    fun c hc a => by linarith [hm a, hc.1]
  have hcont : ContinuousOn (fun c => ∑ a, 1 / (η * (L a + c)) ^ 2)
      (Set.Icc (1 / η - m) (√k / η - m)) := by
    refine continuousOn_finsetSum _ fun a _ => ?_
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun c hc => ?_
    have := hpos c hc a
    have : 0 < η * (L a + c) := mul_pos hη (by linarith)
    positivity
  have hg1 : 1 ≤ ∑ a, 1 / (η * (L a + (1 / η - m))) ^ 2 := by
    have h0 : 1 / (η * (L a₀ + (1 / η - m))) ^ 2 = 1 := by
      rw [← ha₀]
      field_simp
      ring
    calc (1 : ℝ) = 1 / (η * (L a₀ + (1 / η - m))) ^ 2 := h0.symm
      _ ≤ _ := single_le_sum (f := fun a => 1 / (η * (L a + (1 / η - m))) ^ 2)
          (fun a _ => by positivity) (mem_univ a₀)
  have hg2 : ∑ a, 1 / (η * (L a + (√k / η - m))) ^ 2 ≤ 1 := by
    have hterm : ∀ a, 1 / (η * (L a + (√k / η - m))) ^ 2 ≤ 1 / k := fun a => by
      have h1 : √k ≤ η * (L a + (√k / η - m)) := by
        have : √k / η ≤ L a + (√k / η - m) := by linarith [hm a]
        rwa [div_le_iff₀' hη] at this
      have h2 : (k : ℝ) ≤ (η * (L a + (√k / η - m))) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by linarith)] at this
      exact one_div_le_one_div_of_le (by linarith) h2
    calc ∑ a, 1 / (η * (L a + (√k / η - m))) ^ 2 ≤ ∑ _a : Fin k, 1 / (k : ℝ) :=
          sum_le_sum fun a _ => hterm a
      _ = 1 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  obtain ⟨c, hc', hgc⟩ := intermediate_value_Icc' hc hcont ⟨hg2, hg1⟩
  exact ⟨c, fun a => hη1.trans_le (hpos c hc' a), hgc⟩

-- The sum `∑_a (η (L a + c))⁻²` decreases strictly in `c` where all `L a + c` are positive.
private theorem sum_lt_of_lt [NeZero k] {η : ℝ} (hη : 0 < η) {L : Fin k → ℝ} {c c' : ℝ}
    (hc : ∀ a, 0 < L a + c) (hcc' : c < c') :
    ∑ a, 1 / (η * (L a + c')) ^ 2 < ∑ a, 1 / (η * (L a + c)) ^ 2 := by
  refine sum_lt_sum_of_nonempty univ_nonempty fun a _ => ?_
  have h1 : 0 < η * (L a + c) := mul_pos hη (hc a)
  have h2 : η * (L a + c) < η * (L a + c') := by nlinarith [hc a]
  exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ h2 h1.le two_ne_zero)

-- The normalizing number is unique.
private theorem eq_of_lam [NeZero k] {η : ℝ} (hη : 0 < η) {L : Fin k → ℝ} {c c' : ℝ}
    (hc : ∀ a, 0 < L a + c) (h : ∑ a, 1 / (η * (L a + c)) ^ 2 = 1)
    (hc' : ∀ a, 0 < L a + c') (h' : ∑ a, 1 / (η * (L a + c')) ^ 2 = 1) : c = c' := by
  rcases lt_trichotomy c c' with hlt | heq | hgt
  · have := sum_lt_of_lt hη hc hlt
    linarith
  · exact heq
  · have := sum_lt_of_lt hη hc' hgt
    linarith

-- The normalizing number satisfies its two conditions.
private theorem lam_spec [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) :
    (∀ a, 0 < L a + anytimeLam η L) ∧ ∑ a, 1 / (η * (L a + anytimeLam η L)) ^ 2 = 1 := by
  have h := exists_lam hη L
  unfold anytimeLam
  split_ifs
  exact h.choose_spec

-- The probabilities are positive.
private theorem anytimeProb_pos [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) (a : Fin k) :
    0 < anytimeProb η L a := by
  have := mul_pos hη ((lam_spec hη L).1 a)
  unfold anytimeProb
  positivity

-- The probabilities sum to `1`.
private theorem sum_anytimeProb [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) :
    ∑ a, anytimeProb η L a = 1 :=
  (lam_spec hη L).2

/-! ### The potential -/

-- The value `-λ - ∑_a 1 / (η² (L a + λ))` of the objective `⟨p, L⟩ - (2/η) ∑_a √p_a` at the
-- probabilities `p` of `L`.
private noncomputable def pot (η : ℝ) (L : Fin k → ℝ) : ℝ :=
  -anytimeLam η L - ∑ a, 1 / (η ^ 2 * (L a + anytimeLam η L))

-- The objective at the numbers `s_a²` is at least `-c - ∑_a 1 / (η² (M a + c))`, for every `c`
-- with `M a + c > 0` and nonnegative `s` with `∑_a s_a² = 1`.
private theorem le_objective {η : ℝ} (hη : 0 < η) {M : Fin k → ℝ} {c : ℝ}
    (hc : ∀ a, 0 < M a + c) {s : Fin k → ℝ} (hs : ∑ a, s a ^ 2 = 1) :
    -c - ∑ a, 1 / (η ^ 2 * (M a + c)) ≤ ∑ a, s a ^ 2 * M a - 2 / η * ∑ a, s a := by
  have hterm : ∀ a, -c * s a ^ 2 - 1 / (η ^ 2 * (M a + c)) ≤ s a ^ 2 * M a - 2 / η * s a :=
    fun a => by
      have hd := hc a
      have e : s a ^ 2 * M a - 2 / η * s a - (-c * s a ^ 2 - 1 / (η ^ 2 * (M a + c))) =
          (η * s a * (M a + c) - 1) ^ 2 / (η ^ 2 * (M a + c)) := by
        field_simp
        ring
      have : 0 ≤ (η * s a * (M a + c) - 1) ^ 2 / (η ^ 2 * (M a + c)) := by positivity
      linarith
  have := sum_le_sum fun a (_ : a ∈ univ) => hterm a
  simp only [sum_sub_distrib, ← mul_sum, hs] at this ⊢
  linarith

-- At the probabilities of `L`, written `s_a² = p_a` with `s_a = 1 / (η (L a + λ))`, the objective
-- is the potential.
private theorem objective_eq [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) :
    ∑ a, (1 / (η * (L a + anytimeLam η L))) ^ 2 * L a -
        2 / η * ∑ a, 1 / (η * (L a + anytimeLam η L)) = pot η L := by
  have hd := (lam_spec hη L).1
  have hs := (lam_spec hη L).2
  have hterm : ∀ a, (1 / (η * (L a + anytimeLam η L))) ^ 2 * L a -
      2 / η * (1 / (η * (L a + anytimeLam η L))) =
      -anytimeLam η L * (1 / (η * (L a + anytimeLam η L)) ^ 2) -
        1 / (η ^ 2 * (L a + anytimeLam η L)) := fun a => by
    have := hd a
    field_simp
    ring
  rw [mul_sum, ← sum_sub_distrib, sum_congr rfl fun a _ => hterm a, sum_sub_distrib, ← mul_sum,
    hs, pot]
  ring

-- The potential of `0` is `-2 √k / η`.
private theorem pot_zero [NeZero k] {η : ℝ} (hη : 0 < η) : pot η (0 : Fin k → ℝ) = -2 * √k / η := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hkk : √k * √k = k := Real.mul_self_sqrt hk.le
  have hlam : anytimeLam η (0 : Fin k → ℝ) = √k / η := by
    refine (eq_of_lam hη (lam_spec hη 0).1 (lam_spec hη 0).2 (c' := √k / η)
      (fun a => by simp only [Pi.zero_apply, zero_add]; positivity) ?_)
    simp only [Pi.zero_apply, zero_add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hk.le]
  simp only [pot, hlam, Pi.zero_apply, zero_add, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  nlinarith [hkk]

-- The potential of `L` is at most `L i - 2 / η` for every arm `i`.
private theorem pot_le [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) (i : Fin k) :
    pot η L ≤ L i - 2 / η := by
  have hd := (lam_spec hη L).1
  have h1 : 1 / (η ^ 2 * (L i + anytimeLam η L)) ≤ ∑ a, 1 / (η ^ 2 * (L a + anytimeLam η L)) :=
    single_le_sum (f := fun a => 1 / (η ^ 2 * (L a + anytimeLam η L)))
      (fun a _ => by have := hd a; positivity) (mem_univ i)
  have h2 : 0 ≤ (L i + anytimeLam η L) - 2 / η + 1 / (η ^ 2 * (L i + anytimeLam η L)) := by
    have := hd i
    have e : (L i + anytimeLam η L) - 2 / η + 1 / (η ^ 2 * (L i + anytimeLam η L)) =
        (η * (L i + anytimeLam η L) - 1) ^ 2 / (η ^ 2 * (L i + anytimeLam η L)) := by
      field_simp
      ring
    rw [e]
    positivity
  unfold pot
  linarith


/-! ### Shifts, the change of rate and one round -/

-- Adding a constant `c` to the losses lowers the normalizing number by `c`.
private theorem lam_add_const [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) (c : ℝ) :
    anytimeLam η (fun a ↦ L a + c) = anytimeLam η L - c := by
  have hd := (lam_spec hη L).1
  have e : ∀ a, L a + c + (anytimeLam η L - c) = L a + anytimeLam η L := fun a ↦ by ring
  refine eq_of_lam hη (lam_spec hη _).1 (lam_spec hη _).2 (fun a ↦ by rw [e]; exact hd a) ?_
  simp only [e]
  exact (lam_spec hη L).2

-- Adding a constant to the losses leaves the probabilities unchanged.
private theorem prob_add_const [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) (c : ℝ) :
    anytimeProb η (fun a ↦ L a + c) = anytimeProb η L := by
  funext a
  simp only [anytimeProb, lam_add_const hη]
  congr 2
  ring

-- Adding a constant `c` to the losses raises the potential by `c`.
private theorem pot_add_const [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) (c : ℝ) :
    pot η (fun a ↦ L a + c) = pot η L + c := by
  have e : ∀ a, L a + c + (anytimeLam η L - c) = L a + anytimeLam η L := fun a ↦ by ring
  simp only [pot, lam_add_const hη, e]
  ring

-- `√p_a = 1 / (η (L a + λ))`.
private theorem sqrt_prob [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) (a : Fin k) :
    √(anytimeProb η L a) = 1 / (η * (L a + anytimeLam η L)) := by
  have := mul_pos hη ((lam_spec hη L).1 a)
  rw [anytimeProb, ← one_div_pow, Real.sqrt_sq (by positivity)]

-- The potential is the objective `⟨p, L⟩ - (2/η) ∑_a √p_a` at the probabilities `p`.
private theorem pot_eq_objective [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) :
    pot η L = ∑ a, anytimeProb η L a * L a - 2 / η * ∑ a, √(anytimeProb η L a) := by
  simp only [sqrt_prob hη]
  rw [← objective_eq hη L]
  simp only [anytimeProb, one_div_pow]

-- The potential is at most the objective at every probability vector `q`.
private theorem pot_le_objective [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ)
    {q : Fin k → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) :
    pot η L ≤ ∑ a, q a * L a - 2 / η * ∑ a, √(q a) := by
  have := le_objective hη (lam_spec hη L).1 (s := fun a ↦ √(q a)) (by
    simp only [Real.sq_sqrt (hq _)]
    exact hq1)
  simp only [Real.sq_sqrt (hq _)] at this
  exact this

-- Change of rate: with `ψ(p) = 2 ∑_a √p_a - 2`, the shifted potential at the rate `η'` is at least
-- that at the rate `η` minus `(1/η' - 1/η) ψ(p')` for the probabilities `p'` at the rate `η'`.
private theorem pot_rate [NeZero k] {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') (L : Fin k → ℝ) :
    pot η L + 2 / η - (1 / η' - 1 / η) * (2 * ∑ a, √(anytimeProb η' L a) - 2) ≤
      pot η' L + 2 / η' := by
  have h1 := pot_eq_objective hη' L
  have h2 := pot_le_objective hη L (q := anytimeProb η' L)
    (fun a ↦ (anytimeProb_pos hη' L a).le) (sum_anytimeProb hη' L)
  set S := ∑ a, √(anytimeProb η' L a)
  have e : (1 / η' - 1 / η) * (2 * S - 2) = 2 / η' * S - 2 / η' - (2 / η * S - 2 / η) := by
    ring
  linarith

-- At `L = 0` the normalizing number is `√k / η`.
private theorem lam_zero [NeZero k] {η : ℝ} (hη : 0 < η) :
    anytimeLam η (0 : Fin k → ℝ) = √k / η := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  refine (eq_of_lam hη (lam_spec hη 0).1 (lam_spec hη 0).2 (c' := √k / η)
    (fun a ↦ by simp only [Pi.zero_apply, zero_add]; positivity) ?_)
  simp only [Pi.zero_apply, zero_add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hk.le]

-- At `L = 0` the probabilities are uniform, and `∑_a √p_a = √k`.
private theorem sum_sqrt_prob_zero [NeZero k] {η : ℝ} (hη : 0 < η) :
    ∑ a, √(anytimeProb η (0 : Fin k → ℝ) a) = √k := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  simp only [sqrt_prob hη, lam_zero hη, Pi.zero_apply, zero_add, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hk.le]

-- The inequality of the drawn arm in the variables `d ≤ D`.
private theorem coord_aux {η d D : ℝ} (hη : 0 < η) (hd : 0 < d) (hdD : d ≤ D) :
    1 / (η ^ 2 * D) ≤ 1 / (η ^ 2 * d) - (D - d) / (η * d) ^ 2 +
      η * ((D - d) ^ 2 / (η * d) ^ 4) * (η * d) := by
  have hD : 0 < D := hd.trans_le hdD
  have key : 1 / (η ^ 2 * d) - (D - d) / (η * d) ^ 2 + η * ((D - d) ^ 2 / (η * d) ^ 4) * (η * d) -
      1 / (η ^ 2 * D) = (η * (D - d)) ^ 3 / (η * (η * d) ^ 3 * (η * D)) := by
    field_simp
    ring
  have : 0 ≤ (η * (D - d)) ^ 3 / (η * (η * d) ^ 3 * (η * D)) := by
    have : 0 ≤ D - d := by linarith
    positivity
  linarith

-- One coordinate of a round, for the arm drawn: with `η d ≥ 1`, `p = 1 / (η d)²` and the shifted
-- estimate `ℓ = y / p - y = y (η d)² - y`.
private theorem coord_drawn {η d y : ℝ} (hη : 0 < η) (he : 1 ≤ η * d) (hy : 0 ≤ y) :
    1 / (η ^ 2 * (d + (y * (η * d) ^ 2 - y))) ≤
      1 / (η ^ 2 * d) - 1 / (η * d) ^ 2 * (y * (η * d) ^ 2 - y) +
        η * y ^ 2 * (1 - 1 / (η * d) ^ 2) ^ 2 * (η * d) := by
  have hd : 0 < d := by
    by_contra h
    push Not at h
    nlinarith
  have he2 : 1 ≤ (η * d) ^ 2 := by nlinarith
  have hℓ : 0 ≤ y * (η * d) ^ 2 - y := by nlinarith
  have h := coord_aux hη hd (D := d + (y * (η * d) ^ 2 - y)) (by linarith)
  have e1 : (d + (y * (η * d) ^ 2 - y) - d) / (η * d) ^ 2 =
      1 / (η * d) ^ 2 * (y * (η * d) ^ 2 - y) := by ring
  have e2 : η * ((d + (y * (η * d) ^ 2 - y) - d) ^ 2 / (η * d) ^ 4) * (η * d) =
      η * y ^ 2 * (1 - 1 / (η * d) ^ 2) ^ 2 * (η * d) := by
    have : (η * d) ≠ 0 := (mul_pos hη hd).ne'
    field_simp
    ring
  linarith

-- One coordinate of a round, for an arm not drawn: the shifted estimate is `-y`, and `d ≥ 2`.
private theorem coord_other {η d y : ℝ} (hη : 0 < η) (hd : 2 ≤ d) (hy1 : y ≤ 1) :
    1 / (η ^ 2 * (d - y)) ≤ 1 / (η ^ 2 * d) + 1 / (η * d) ^ 2 * y +
      2 * η * y ^ 2 * (1 / (η * d) ^ 2 * (1 / (η * d))) := by
  have hd0 : 0 < d := by linarith
  have hdy : 0 < d - y := by linarith
  have key : 1 / (η ^ 2 * d) + 1 / (η * d) ^ 2 * y +
      2 * η * y ^ 2 * (1 / (η * d) ^ 2 * (1 / (η * d))) - 1 / (η ^ 2 * (d - y)) =
      y ^ 2 * (d - 2 * y) / (η ^ 2 * d ^ 3 * (d - y)) := by
    field_simp
    ring
  have : 0 ≤ y ^ 2 * (d - 2 * y) / (η ^ 2 * d ^ 3 * (d - y)) := by
    have : 0 ≤ d - 2 * y := by linarith
    positivity
  linarith

-- The loss term of one round at the rate `η`, when the arm `i` with loss `y` is drawn:
-- `η y² (1 - p_i)² / √p_i + 2 η y² ∑_{a ≠ i} p_a √p_a`.
private noncomputable def stepLoss (η : ℝ) (L : Fin k → ℝ) (i : Fin k) (y : ℝ) : ℝ :=
  η * y ^ 2 * (1 - anytimeProb η L i) ^ 2 / √(anytimeProb η L i) +
    2 * η * y ^ 2 * ∑ a ∈ univ.erase i, anytimeProb η L a * √(anytimeProb η L a)

-- Each probability is at most `1`, so `η (L a + λ) ≥ 1`.
private theorem one_le_mul [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) (a : Fin k) :
    1 ≤ η * (L a + anytimeLam η L) := by
  have hd := (lam_spec hη L).1 a
  have hp1 : anytimeProb η L a ≤ 1 := by
    rw [← sum_anytimeProb hη L]
    exact single_le_sum (f := anytimeProb η L) (fun b _ ↦ (anytimeProb_pos hη L b).le)
      (mem_univ a)
  have h0 : 0 < η * (L a + anytimeLam η L) := mul_pos hη hd
  rw [anytimeProb, div_le_one (by positivity)] at hp1
  nlinarith

-- One round at a rate `η ≤ 1/2`: adding the estimate `y / p_i` to the drawn arm `i` raises the
-- potential by at least `y` minus the loss term.
private theorem pot_step [NeZero k] {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) (L : Fin k → ℝ)
    (i : Fin k) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    pot η L + y - stepLoss η L i y ≤
      pot η (fun j ↦ L j + if j = i then y / anytimeProb η L j else 0) := by
  have hd := (lam_spec hη L).1
  have he := one_le_mul hη L
  have hd2 : ∀ a, 2 ≤ L a + anytimeLam η L := fun a ↦ by
    have := he a
    have : 0 < L a + anytimeLam η L := hd a
    nlinarith
  have hp : ∀ a, anytimeProb η L a = 1 / (η * (L a + anytimeLam η L)) ^ 2 := fun a ↦ rfl
  have hpne : ∀ a, anytimeProb η L a ≠ 0 := fun a ↦ (anytimeProb_pos hη L a).ne'
  have hdiv : ∀ a, y / anytimeProb η L a = y * (η * (L a + anytimeLam η L)) ^ 2 := fun a ↦ by
    rw [hp, div_div_eq_mul_div, div_one]
  set M : Fin k → ℝ := fun j ↦ L j + ((if j = i then y / anytimeProb η L j else 0) - y) with hM
  have hL' : (fun j ↦ L j + if j = i then y / anytimeProb η L j else 0) = fun j ↦ M j + y := by
    funext j
    simp only [hM]
    ring
  rw [hL', pot_add_const hη M y]
  have hMi : M i + anytimeLam η L =
      (L i + anytimeLam η L) + (y * (η * (L i + anytimeLam η L)) ^ 2 - y) := by
    simp only [hM, ↓reduceIte, hdiv]
    ring
  have hMa : ∀ a, a ≠ i → M a + anytimeLam η L = (L a + anytimeLam η L) - y := fun a ha ↦ by
    simp only [hM, ha, ↓reduceIte]
    ring
  have hc : ∀ a, 0 < M a + anytimeLam η L := fun a ↦ by
    by_cases ha : a = i
    · subst ha
      rw [hMi]
      have := hd a
      have : 1 ≤ (η * (L a + anytimeLam η L)) ^ 2 := by nlinarith [he a]
      nlinarith
    · rw [hMa a ha]
      linarith [hd2 a]
  have hlow := le_objective hη hc (s := fun a ↦ 1 / (η * (M a + anytimeLam η M))) (by
    have := (lam_spec hη M).2
    simp only [one_div, inv_pow] at this ⊢
    exact this)
  rw [objective_eq hη M] at hlow
  -- the bound of each coordinate
  set b : Fin k → ℝ := fun a ↦ if a = i then
      η * y ^ 2 * (1 - anytimeProb η L i) ^ 2 / √(anytimeProb η L i)
    else 2 * η * y ^ 2 * (anytimeProb η L a * √(anytimeProb η L a)) with hb
  have hterm : ∀ a, 1 / (η ^ 2 * (M a + anytimeLam η L)) ≤
      1 / (η ^ 2 * (L a + anytimeLam η L)) -
        anytimeProb η L a * ((if a = i then y / anytimeProb η L a else 0) - y) + b a :=
    fun a ↦ by
      by_cases ha : a = i
      · subst ha
        rw [hMi]
        simp only [hb, ↓reduceIte, hdiv, sqrt_prob hη]
        simp only [hp]
        have h := coord_drawn hη (he a) hy0
        have e3 : η * y ^ 2 * (1 - 1 / (η * (L a + anytimeLam η L)) ^ 2) ^ 2 /
            (1 / (η * (L a + anytimeLam η L))) =
            η * y ^ 2 * (1 - 1 / (η * (L a + anytimeLam η L)) ^ 2) ^ 2 *
              (η * (L a + anytimeLam η L)) := by
          rw [div_div_eq_mul_div, div_one]
        linarith
      · rw [hMa a ha]
        simp only [hb, ha, ↓reduceIte, sqrt_prob hη]
        simp only [hp]
        have := coord_other hη (hd2 a) hy1
        linarith
  have hsum := sum_le_sum fun a (_ : a ∈ univ) ↦ hterm a
  have hpl : ∑ a, anytimeProb η L a * ((if a = i then y / anytimeProb η L a else 0) - y) = 0 := by
    have : ∀ a, anytimeProb η L a * ((if a = i then y / anytimeProb η L a else 0) - y) =
        (if a = i then y else 0) - y * anytimeProb η L a := fun a ↦ by
      split_ifs with h
      · subst h
        field_simp [hpne a]
      · ring
    rw [sum_congr rfl fun a _ ↦ this a, sum_sub_distrib, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
    rw [← mul_sum, sum_anytimeProb hη L, mul_one, sub_self]
  have hbs : ∑ a, b a = stepLoss η L i y := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [hb, ↓reduceIte, stepLoss, mul_sum]
    congr 1
    exact sum_congr rfl fun a ha ↦ by simp only [ne_of_mem_erase ha, ↓reduceIte]
  rw [sum_add_distrib, sum_sub_distrib, hpl, hbs, sub_zero] at hsum
  have hpotL : pot η L = -anytimeLam η L - ∑ a, 1 / (η ^ 2 * (L a + anytimeLam η L)) := rfl
  rw [hpotL]
  linarith

-- Facts on the numbers `s_a = √p_a`: `p_a = s_a²`, `0 < s_a ≤ 1` and `p_a ≤ s_a`.
private theorem sqrt_facts [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) (a : Fin k) :
    √(anytimeProb η L a) ^ 2 = anytimeProb η L a ∧ 0 < √(anytimeProb η L a) ∧
      √(anytimeProb η L a) ≤ 1 ∧ anytimeProb η L a ≤ √(anytimeProb η L a) := by
  have hp := anytimeProb_pos hη L a
  have hp1 : anytimeProb η L a ≤ 1 := by
    rw [← sum_anytimeProb hη L]
    exact single_le_sum (f := anytimeProb η L) (fun b _ ↦ (anytimeProb_pos hη L b).le)
      (mem_univ a)
  have h1 : √(anytimeProb η L a) ^ 2 = anytimeProb η L a := Real.sq_sqrt hp.le
  have h2 : 0 < √(anytimeProb η L a) := Real.sqrt_pos.2 hp
  have h3 : √(anytimeProb η L a) ≤ 1 := Real.sqrt_le_one.2 hp1
  refine ⟨h1, h2, h3, ?_⟩
  nlinarith

-- The mean loss term of a round is at most `2 η ∑_a √p_a (1 - p_a)` for losses in `[0, 1]`.
private theorem sum_mul_stepLoss_le [NeZero k] {η : ℝ} (hη : 0 < η) (L y : Fin k → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, anytimeProb η L j * stepLoss η L j (y j) ≤
      2 * η * ∑ a, √(anytimeProb η L a) * (1 - anytimeProb η L a) := by
  have hs := sqrt_facts hη L
  set p := anytimeProb η L with hp_def
  set T := ∑ a, p a * √(p a) with hT
  have hTj : ∀ j, ∑ a ∈ univ.erase j, p a * √(p a) = T - p j * √(p j) := fun j ↦ by
    rw [hT, ← add_sum_erase _ _ (mem_univ j)]
    ring
  have hTge : ∀ j, p j * √(p j) ≤ T := fun j ↦
    single_le_sum (f := fun a ↦ p a * √(p a))
      (fun a _ ↦ mul_nonneg (anytimeProb_pos hη L a).le (hs a).2.1.le) (mem_univ j)
  have hterm : ∀ j, p j * stepLoss η L j (y j) ≤
      η * √(p j) * (1 - p j) ^ 2 + 2 * η * (p j * (T - p j * √(p j))) := fun j ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hs j
    have hy2 : y j ^ 2 ≤ 1 := by nlinarith [(hy j).1, (hy j).2]
    have hy0 : 0 ≤ y j ^ 2 := sq_nonneg _
    simp only [stepLoss, ← hp_def, hTj]
    have e : p j * (η * y j ^ 2 * (1 - p j) ^ 2 / √(p j)) =
        η * y j ^ 2 * √(p j) * (1 - p j) ^ 2 := by
      rw [show p j * (η * y j ^ 2 * (1 - p j) ^ 2 / √(p j)) =
        η * y j ^ 2 * (1 - p j) ^ 2 * (p j / √(p j)) by ring, Real.div_sqrt]
      ring
    have hA : 0 ≤ η * √(p j) * (1 - p j) ^ 2 := by positivity
    have hB : 0 ≤ T - p j * √(p j) := by linarith [hTge j]
    have hpj : 0 < p j := anytimeProb_pos hη L j
    rw [mul_add, e]
    have : η * y j ^ 2 * √(p j) * (1 - p j) ^ 2 ≤ η * √(p j) * (1 - p j) ^ 2 := by
      nlinarith [mul_nonneg hA (sub_nonneg.2 hy2)]
    have : p j * (2 * η * y j ^ 2 * (T - p j * √(p j))) ≤ 2 * η * (p j * (T - p j * √(p j))) := by
      have := mul_nonneg (mul_nonneg hpj.le hB) (sub_nonneg.2 hy2)
      nlinarith
    linarith
  have hsum := sum_le_sum fun j (_ : j ∈ univ) ↦ hterm j
  have hsumT : ∑ j, 2 * η * (p j * (T - p j * √(p j))) =
      2 * η * ∑ a, (p a * √(p a) - p a * (p a * √(p a))) := by
    have hsum1 : ∑ a, p a = 1 := sum_anytimeProb hη L
    rw [← mul_sum]
    congr 1
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum1, one_mul, hT]
  rw [sum_add_distrib, hsumT] at hsum
  have hfin : η * ∑ j, √(p j) * (1 - p j) ^ 2 + 2 * η * ∑ a, (p a * √(p a) - p a * (p a * √(p a)))
      ≤ 2 * η * ∑ a, √(p a) * (1 - p a) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ ↦ ?_
    obtain ⟨h1, h2, h3, h4⟩ := hs a
    have : 0 ≤ η * √(p a) * (1 - p a) ^ 2 := by positivity
    nlinarith
  have e2 : ∑ j, η * √(p j) * (1 - p j) ^ 2 = η * ∑ j, √(p j) * (1 - p j) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  linarith

-- Bounds on `∑_a √p_a`: between `1` and `√k`, at most `1 + ∑_{a ≠ i} √p_a`, and
-- `∑_a √p_a (1 - p_a)` is at most `2 ∑_{a ≠ i} √p_a` and at most `√k`.
private theorem sqrt_bounds [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) (i : Fin k) :
    1 ≤ ∑ a, √(anytimeProb η L a) ∧ ∑ a, √(anytimeProb η L a) ≤ √k ∧
      ∑ a, √(anytimeProb η L a) ≤ 1 + ∑ a ∈ univ.erase i, √(anytimeProb η L a) ∧
      ∑ a, √(anytimeProb η L a) * (1 - anytimeProb η L a) ≤
        2 * ∑ a ∈ univ.erase i, √(anytimeProb η L a) ∧
      ∑ a, √(anytimeProb η L a) * (1 - anytimeProb η L a) ≤ √k := by
  have hs := sqrt_facts hη L
  set p := anytimeProb η L with hp_def
  have hsum1 : ∑ a, p a = 1 := sum_anytimeProb hη L
  have h1 : 1 ≤ ∑ a, √(p a) := hsum1 ▸ sum_le_sum fun a _ ↦ (hs a).2.2.2
  have hcs : ∑ a, √(p a) ≤ √k := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1 : ℝ)) (fun a ↦ √(p a))
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      fun a ↦ (hs a).1, hsum1] at h
    exact (le_abs_self _).trans (Real.abs_le_sqrt h)
  have hsplit : ∑ a, √(p a) = √(p i) + ∑ a ∈ univ.erase i, √(p a) :=
    (add_sum_erase _ _ (mem_univ i)).symm
  have h3 : ∑ a, √(p a) ≤ 1 + ∑ a ∈ univ.erase i, √(p a) := by linarith [(hs i).2.2.1]
  have h5 : ∑ a, √(p a) * (1 - p a) ≤ ∑ a, √(p a) :=
    sum_le_sum fun a _ ↦ by
      have := (hs a).2.1
      nlinarith [(anytimeProb_pos hη L a).le]
  have h4 : ∑ a, √(p a) * (1 - p a) ≤ 2 * ∑ a ∈ univ.erase i, √(p a) := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have hpi : 1 - p i = ∑ a ∈ univ.erase i, p a := by
      rw [← hsum1, ← add_sum_erase _ _ (mem_univ i)]
      ring
    have hA : √(p i) * (1 - p i) ≤ 1 - p i := by
      have := (hs i).2.2.1
      have : 0 ≤ 1 - p i := by rw [hpi]; exact sum_nonneg fun a _ ↦ (anytimeProb_pos hη L a).le
      nlinarith
    have hB : ∑ a ∈ univ.erase i, √(p a) * (1 - p a) ≤ ∑ a ∈ univ.erase i, √(p a) :=
      sum_le_sum fun a _ ↦ by
        have := (hs a).2.1
        nlinarith [(anytimeProb_pos hη L a).le]
    have hC : ∑ a ∈ univ.erase i, p a ≤ ∑ a ∈ univ.erase i, √(p a) :=
      sum_le_sum fun a _ ↦ (hs a).2.2.2
    linarith
  exact ⟨h1, hcs, h3, h4, h5.trans hcs⟩

/-! ### The policy -/

/-- **Rate of a round of the Tsallis-entropy policy.** For a natural number $t$, the rate of the
round $t$, the rounds being counted from $0$, is $1 / (2 \sqrt{t + 1})$: the round $s = t + 1$,
counted from $1$, has the rate $1/(2\sqrt s)$.

Source: introduced here. -/
noncomputable def anytimeRate (t : ℕ) : ℝ := 1 / (2 * √((t : ℝ) + 1))

-- The rate is positive.
private theorem rate_pos (t : ℕ) : 0 < anytimeRate t := by
  have : 0 < √((t : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  unfold anytimeRate
  positivity

-- The rate is at most `1/2`.
private theorem rate_le (t : ℕ) : anytimeRate t ≤ 1 / 2 := by
  have : 1 ≤ √((t : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  unfold anytimeRate
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

-- `1 / η_t = 2 √(t + 1)`.
private theorem inv_rate (t : ℕ) : 1 / anytimeRate t = 2 * √((t : ℝ) + 1) := by
  unfold anytimeRate
  rw [one_div_one_div]

/-- **Importance-weighted cumulative loss estimates of the Tsallis-entropy policy.** Let $k$ be a
natural number and consider a history of $t$ rounds, the round $s < t$ with an arm $a_s$ and a real
reward $r_s$. The estimates are $L_0 = 0$ and $L_{s+1}(a) = L_s(a) + \mathbb{1}[a = a_s]\,(1 - r_s)
/ p_s(a)$, where $p_s(a) = (\eta_s (L_s(a) + \lambda_s))^{-2}$ are the probabilities at $L_s$ with
the rate $\eta_s = 1/(2\sqrt{s + 1})$ and the normalizing number $\lambda_s$ of $L_s$, and $x / 0 =
0$.

Source: the importance-weighted loss estimates used by Tsallis-INF, J. Zimmert and Y. Seldin,
*Tsallis-INF: an optimal algorithm for stochastic and adversarial bandits*, Journal of Machine
Learning Research 22(28), 1–49, 2021. -/
noncomputable def anytimeEst : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ
  | 0, _ => 0
  | t + 1, h => fun a ↦ anytimeEst t (Fin.init h) a +
      if a = (h (Fin.last t)).1 then
        (1 - (h (Fin.last t)).2) / anytimeProb (anytimeRate t) (anytimeEst t (Fin.init h)) a
      else 0

/-- **Follow the regularized leader with the Tsallis entropy and the rates $1/(2\sqrt t)$, as a
bandit policy.** For $k \ge 1$ arms, at a history of $t$ rounds, with arms $a_s$ and rewards $r_s$,
the policy draws the arm $a$ with probability $p(a) = (\eta (L(a) + \lambda))^{-2}$, where $\eta =
1/(2\sqrt{t + 1})$, $L$ are the importance-weighted cumulative loss estimates of the history,
$L(a) = \sum_{s < t} \mathbb{1}[a_s = a] (1 - r_s) / p_s(a)$, and $\lambda$ is the unique number
with $L(a) + \lambda > 0$ for every $a$ and $\sum_a p(a) = 1$.

Source: Tsallis-INF with $\alpha = 1/2$ and importance-weighted estimates, J. Zimmert and Y. Seldin,
*Tsallis-INF: an optimal algorithm for stochastic and adversarial bandits*, Journal of Machine
Learning Research 22(28), 1–49, 2021; adapted: the rates of the rounds, for which the regularizer is
twice theirs. -/
noncomputable def anytimeTsallisInf [NeZero k] : Policy k := fun t h ↦
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (anytimeProb (anytimeRate t) (anytimeEst t h) a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (anytimeProb_pos (rate_pos t) _ a).le,
      sum_anytimeProb (rate_pos t) _, ENNReal.ofReal_one])

-- The mean of `f` under the law of the policy is `∑_a p_a f(a)`.
private theorem expect_policy [NeZero k] (t : ℕ) (h : Fin t → Fin k × ℝ) (f : Fin k → ℝ) :
    (anytimeTsallisInf t h).expect f =
      ∑ a, anytimeProb (anytimeRate t) (anytimeEst t h) a * f a := by
  rw [PMF.expect_eq_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [anytimeTsallisInf, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (anytimeProb_pos (rate_pos t) _ a).le]

-- The estimates after one more round.
private theorem est_snoc {t : ℕ} (h : Fin t → Fin k × ℝ) (q : Fin k × ℝ) :
    anytimeEst (t + 1) (Fin.snoc h q) = fun a ↦ anytimeEst t h a +
      if a = q.1 then (1 - q.2) / anytimeProb (anytimeRate t) (anytimeEst t h) a else 0 := by
  simp only [anytimeEst, Fin.init_snoc, Fin.snoc_last]

-- The estimates along the arms `a` on the table `x`, after one more round.
private theorem est_history_succ {n : ℕ} (x : Fin (n + 1) → Fin k → ℝ)
    (a : Fin (n + 1) → Fin k) :
    anytimeEst (n + 1) (history x a) = fun j ↦
      anytimeEst n (history (Fin.init x) (Fin.init a)) j +
        if j = a (Fin.last n) then
          (1 - x (Fin.last n) (a (Fin.last n))) /
            anytimeProb (anytimeRate n) (anytimeEst n (history (Fin.init x) (Fin.init a))) j
        else 0 := rfl

-- Unbiasedness: under the action law of the policy, the total estimated loss of an arm `i` has
-- expectation `∑_t (1 - x_{t,i})`.
private theorem expect_est [NeZero k] :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ) (i : Fin k),
      (actionLaw anytimeTsallisInf x).expect (fun a ↦ anytimeEst n (history x a) i) =
        ∑ t, (1 - x t i)
  | 0, x, i => by simp [anytimeEst, PMF.expect_const]
  | n + 1, x, i => by
    rw [expect_actionLaw_succ]
    have inner : ∀ a' : Fin n → Fin k,
        (anytimeTsallisInf n (history (Fin.init x) a')).expect
            (fun j ↦ anytimeEst (n + 1) (history x (Fin.snoc a' j)) i) =
          anytimeEst n (history (Fin.init x) a') i + (1 - x (Fin.last n) i) := by
      intro a'
      have hp := anytimeProb_pos (rate_pos n) (anytimeEst n (history (Fin.init x) a')) i
      rw [expect_policy]
      simp_rw [history_snoc, est_snoc]
      simp only [mul_add, sum_add_distrib, ← sum_mul, sum_anytimeProb (rate_pos n), one_mul]
      rw [sum_eq_single i (fun b _ hb ↦ by rw [ite_eq_right (Ne.symm hb), mul_zero])
        (fun h ↦ absurd (mem_univ i) h), ite_eq_left rfl, mul_div_cancel₀ _ hp.ne']
    simp_rw [inner]
    rw [show (fun a' : Fin n → Fin k ↦ anytimeEst n (history (Fin.init x) a') i +
        (1 - x (Fin.last n) i)) = (fun a' ↦ anytimeEst n (history (Fin.init x) a') i) +
          fun _ ↦ (1 - x (Fin.last n) i) from rfl, PMF.expect_add, PMF.expect_const,
      expect_est (Fin.init x) i, Fin.sum_univ_castSucc]
    rfl

/-! ### The bound along each arm sequence -/

-- The increment `1/η_t - 1/η_{t-1} = 2 √(t + 1) - 2 √t` of the inverse rates, with `1/η_{-1} = 0`.
private noncomputable def rateInc (t : ℕ) : ℝ := 2 * √((t : ℝ) + 1) - 2 * √(t : ℝ)

-- The probabilities of round `t` at the history `h`.
private noncomputable def P (t : ℕ) (h : Fin t → Fin k × ℝ) : Fin k → ℝ :=
  anytimeProb (anytimeRate t) (anytimeEst t h)

-- The cost of round `t` at the history `h` when the arm `j` with loss `y` is drawn: the loss term
-- plus `(1/η_t - 1/η_{t-1}) ψ(p_t)`, with `ψ(p) = 2 ∑_a √p_a - 2`.
private noncomputable def cost (t : ℕ) (h : Fin t → Fin k × ℝ) (j : Fin k) (y : ℝ) : ℝ :=
  stepLoss (anytimeRate t) (anytimeEst t h) j y +
    rateInc t * (2 * ∑ a, √(P t h a) - 2)

-- The shifted potential `Ψ_{t-1}` after `t` rounds, with `Ψ_{-1} = 0`.
private noncomputable def potV : ℕ → (Fin k → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, L => pot (anytimeRate n) L + 2 / anytimeRate n

-- One round of the shifted potential: change of rate, then the step at the new rate.
private theorem potV_step [NeZero k] (n : ℕ) (h : Fin n → Fin k × ℝ) (j : Fin k) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    potV n (anytimeEst n h) + y - cost n h j y ≤
      potV (n + 1) (fun a ↦ anytimeEst n h a + if a = j then y / P n h a else 0) := by
  have hstep := pot_step (rate_pos n) (rate_le n) (anytimeEst n h) j hy0 hy1
  have hrate : potV n (anytimeEst n h) - rateInc n * (2 * ∑ a, √(P n h a) - 2) ≤
      pot (anytimeRate n) (anytimeEst n h) + 2 / anytimeRate n := by
    rcases n with _ | m
    · have h0 : anytimeEst 0 h = 0 := rfl
      simp only [potV, P, h0, pot_zero (rate_pos 0), sum_sqrt_prob_zero (rate_pos 0), rateInc]
      have : anytimeRate 0 = 1 / 2 := by simp [anytimeRate]
      rw [this]
      norm_num
      linarith
    · have := pot_rate (rate_pos m) (rate_pos (m + 1)) (anytimeEst (m + 1) h)
      have hinc : 1 / anytimeRate (m + 1) - 1 / anytimeRate m = rateInc (m + 1) := by
        rw [inv_rate, inv_rate, rateInc]
        push_cast
        ring
      rw [hinc] at this
      simp only [potV, P]
      exact this
  simp only [potV, cost, P] at hstep hrate ⊢
  linarith

-- The sum of the costs of the rounds along the arms `a` on the table `x`.
private noncomputable def costSum : {n : ℕ} → (Fin n → Fin k → ℝ) → (Fin n → Fin k) → ℝ
  | 0, _, _ => 0
  | n + 1, x, a => costSum (Fin.init x) (Fin.init a) +
      cost n (history (Fin.init x) (Fin.init a)) (a (Fin.last n))
        (1 - x (Fin.last n) (a (Fin.last n)))

-- Along every arm sequence, the shifted potential grows at least by the losses of the arms
-- played minus the costs.
private theorem potV_ge [NeZero k] :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ), (∀ t j, x t j ∈ Set.Icc (0 : ℝ) 1) →
      ∀ a : Fin n → Fin k,
        ∑ t, (1 - x t (a t)) - costSum x a ≤ potV n (anytimeEst n (history x a))
  | 0, x, _, a => by simp [costSum, potV]
  | n + 1, x, hx, a => by
    have ih := potV_ge (Fin.init x) (fun t j ↦ hx _ j) (Fin.init a)
    have hstep := potV_step n (history (Fin.init x) (Fin.init a)) (a (Fin.last n))
      (y := 1 - x (Fin.last n) (a (Fin.last n)))
      (by linarith [(hx (Fin.last n) (a (Fin.last n))).2])
      (by linarith [(hx (Fin.last n) (a (Fin.last n))).1])
    rw [est_history_succ, Fin.sum_univ_castSucc]
    simp only [costSum]
    have e : ∑ t : Fin n, (1 - x t.castSucc (a t.castSucc)) =
        ∑ t, (1 - Fin.init x t (Fin.init a t)) := rfl
    rw [e]
    simp only [P] at hstep
    linarith

-- At the end, the shifted potential is at most the estimated loss of every arm.
private theorem potV_le [NeZero k] (n : ℕ) (h : Fin n → Fin k × ℝ) (i : Fin k) :
    potV n (anytimeEst n h) ≤ anytimeEst n h i := by
  rcases n with _ | m
  · simp [potV, anytimeEst]
  · have := pot_le (rate_pos m) (anytimeEst (m + 1) h) i
    simp only [potV]
    linarith

/-! ### Expectations -/

-- The sum over the rounds of a function `φ t h` of the round and of the history of the earlier
-- rounds, along the arms `a` on the table `x`.
private noncomputable def roundSum (φ : (t : ℕ) → (Fin t → Fin k × ℝ) → ℝ) :
    {n : ℕ} → (Fin n → Fin k → ℝ) → (Fin n → Fin k) → ℝ
  | 0, _, _ => 0
  | n + 1, x, a => roundSum φ (Fin.init x) (Fin.init a) + φ n (history (Fin.init x) (Fin.init a))

-- The sum written over the rounds, with the histories of the first `t` rounds.
private theorem roundSum_eq (φ : (t : ℕ) → (Fin t → Fin k × ℝ) → ℝ) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ) (a : Fin n → Fin k),
      roundSum φ x a = ∑ t : Fin n, φ t (Fin.take t t.isLt.le (history x a))
  | 0, x, a => by simp [roundSum]
  | n + 1, x, a => by
    rw [roundSum, roundSum_eq φ (Fin.init x) (Fin.init a), Fin.sum_univ_castSucc]
    rfl

-- The mean of `roundSum φ` over one more round.
private theorem roundSum_snoc (φ : (t : ℕ) → (Fin t → Fin k × ℝ) → ℝ) {n : ℕ}
    (x : Fin (n + 1) → Fin k → ℝ) (a' : Fin n → Fin k) (j : Fin k) :
    roundSum φ x (Fin.snoc a' j : Fin (n + 1) → Fin k) =
      roundSum φ (Fin.init x) a' + φ n (history (Fin.init x) a') := by
  simp only [roundSum, Fin.init_snoc]

-- The mean cost bound of round `t` at the history `h`:
-- `2 η_t ∑_a √p_a (1 - p_a) + (1/η_t - 1/η_{t-1}) ψ(p_t)`.
private noncomputable def costBound (t : ℕ) (h : Fin t → Fin k × ℝ) : ℝ :=
  2 * anytimeRate t * ∑ a, √(P t h a) * (1 - P t h a) + rateInc t * (2 * ∑ a, √(P t h a) - 2)

-- The mean of the costs is at most the mean of the cost bounds.
private theorem expect_costSum_le [NeZero k] :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ), (∀ t j, x t j ∈ Set.Icc (0 : ℝ) 1) →
      (actionLaw anytimeTsallisInf x).expect (fun a ↦ costSum x a) ≤
        (actionLaw anytimeTsallisInf x).expect (fun a ↦ roundSum costBound x a)
  | 0, x, _ => by simp [costSum, roundSum]
  | n + 1, x, hx => by
    rw [expect_actionLaw_succ, expect_actionLaw_succ]
    have inner : ∀ a' : Fin n → Fin k,
        (anytimeTsallisInf n (history (Fin.init x) a')).expect
            (fun j ↦ costSum x (Fin.snoc a' j : Fin (n + 1) → Fin k)) ≤
          costSum (Fin.init x) a' + costBound n (history (Fin.init x) a') := by
      intro a'
      rw [expect_policy]
      have hsnoc : ∀ j, costSum x (Fin.snoc a' j : Fin (n + 1) → Fin k) =
          costSum (Fin.init x) a' + cost n (history (Fin.init x) a') j (1 - x (Fin.last n) j) :=
        fun j ↦ by simp only [costSum, Fin.init_snoc, Fin.snoc_last]
      simp_rw [hsnoc, mul_add, sum_add_distrib, ← sum_mul, sum_anytimeProb (rate_pos n),
        one_mul]
      gcongr
      have hy : ∀ j, 1 - x (Fin.last n) j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
        ⟨by linarith [(hx (Fin.last n) j).2], by linarith [(hx (Fin.last n) j).1]⟩
      have h1 := sum_mul_stepLoss_le (rate_pos n) (anytimeEst n (history (Fin.init x) a'))
        (fun j ↦ 1 - x (Fin.last n) j) hy
      simp only [cost, costBound, P, mul_add, sum_add_distrib, ← sum_mul,
        sum_anytimeProb (rate_pos n), one_mul]
      linarith
    have hE := PMF.expect_le_expect (p := actionLaw anytimeTsallisInf (Fin.init x)) inner
    have ih := expect_costSum_le (Fin.init x) (fun t j ↦ hx _ j)
    have hR : ∀ a' : Fin n → Fin k, (anytimeTsallisInf n (history (Fin.init x) a')).expect
        (fun j ↦ roundSum costBound x (Fin.snoc a' j : Fin (n + 1) → Fin k)) =
          roundSum costBound (Fin.init x) a' + costBound n (history (Fin.init x) a') := by
      intro a'
      simp_rw [roundSum_snoc]
      exact PMF.expect_const _ _
    simp_rw [hR]
    rw [show (fun a' : Fin n → Fin k ↦ costSum (Fin.init x) a' +
        costBound n (history (Fin.init x) a')) = (fun a' ↦ costSum (Fin.init x) a') +
          fun a' ↦ costBound n (history (Fin.init x) a') from rfl, PMF.expect_add] at hE
    rw [show (fun a' : Fin n → Fin k ↦ roundSum costBound (Fin.init x) a' +
        costBound n (history (Fin.init x) a')) = (fun a' ↦ roundSum costBound (Fin.init x) a') +
          fun a' ↦ costBound n (history (Fin.init x) a') from rfl, PMF.expect_add]
    linarith

-- `0 ≤ 1/√(t + 1) ≤ 1/η_t - 1/η_{t-1} ≤ 2/√(t + 1)` and `2 η_t = 1/√(t + 1)`.
private theorem rateInc_bounds (t : ℕ) :
    1 / √((t : ℝ) + 1) ≤ rateInc t ∧ rateInc t ≤ 2 / √((t : ℝ) + 1) ∧
      2 * anytimeRate t = 1 / √((t : ℝ) + 1) := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 : 0 < √((t : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hs1 : √((t : ℝ) + 1) ^ 2 = t + 1 := Real.sq_sqrt (by positivity)
  have hs0 : √(t : ℝ) ^ 2 = t := Real.sq_sqrt ht
  have h0 : 0 ≤ √(t : ℝ) := Real.sqrt_nonneg _
  have hle : √(t : ℝ) ≤ √((t : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [rateInc, div_le_iff₀ h1]
    nlinarith [sq_nonneg (√((t : ℝ) + 1) - √(t : ℝ))]
  · rw [rateInc, le_div_iff₀ h1]
    nlinarith
  · unfold anytimeRate
    field_simp

-- The cost bound of a round is at most `6/√(t + 1) ∑_{a ≠ i} √p_a`, and at most
-- `√k/√(t + 1) + (2 √k - 2) (1/η_t - 1/η_{t-1})`.
private theorem costBound_le [NeZero k] (t : ℕ) (h : Fin t → Fin k × ℝ) (i : Fin k) :
    costBound t h ≤ 6 / √((t : ℝ) + 1) * ∑ a ∈ univ.erase i, √(P t h a) ∧
      costBound t h ≤ √k / √((t : ℝ) + 1) + (2 * √k - 2) * rateInc t := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := sqrt_bounds (rate_pos t) (anytimeEst t h) i
  obtain ⟨r1, r2, r3⟩ := rateInc_bounds t
  have h1 : 0 < √((t : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hr0 : 0 ≤ rateInc t := (by positivity : (0 : ℝ) ≤ 1 / √((t : ℝ) + 1)).trans r1
  simp only [costBound, P, r3] at *
  set S := ∑ a ∈ univ.erase i, √(anytimeProb (anytimeRate t) (anytimeEst t h) a)
  set Q := ∑ a, √(anytimeProb (anytimeRate t) (anytimeEst t h) a) *
    (1 - anytimeProb (anytimeRate t) (anytimeEst t h) a)
  set R := ∑ a, √(anytimeProb (anytimeRate t) (anytimeEst t h) a)
  have hu : 0 < 1 / √((t : ℝ) + 1) := by positivity
  constructor
  · have e : 6 / √((t : ℝ) + 1) = 1 / √((t : ℝ) + 1) * 2 + 2 / √((t : ℝ) + 1) * 2 := by ring
    rw [e]
    have hψ0 : 0 ≤ 2 * R - 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left b4 hu.le, mul_le_mul_of_nonneg_right r2 hψ0,
      mul_le_mul_of_nonneg_left (show 2 * R - 2 ≤ 2 * S by linarith) (by positivity :
        (0 : ℝ) ≤ 2 / √((t : ℝ) + 1))]
  · have e : √k / √((t : ℝ) + 1) = 1 / √((t : ℝ) + 1) * √k := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left b5 hu.le,
      mul_le_mul_of_nonneg_left (show 2 * R - 2 ≤ 2 * √k - 2 by linarith) hr0]

-- The mean of `n - ∑_t g_t` under a law.
private theorem expect_const_sub {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (c : ℝ) (g : α → ℝ) :
    p.expect (fun a ↦ c - g a) = c - p.expect g := by
  have := Fintype.ofFinite α
  rw [show (fun a ↦ c - g a) = (fun _ ↦ c) + fun a ↦ (-1) * g a from funext fun a ↦ by
    simp only [Pi.add_apply]; ring, PMF.expect_add, PMF.expect_const, PMF.expect_const_mul]
  ring

-- The regret against an arm `i` is at most the mean of the cost bounds.
private theorem regret_arm_le [NeZero k] {n : ℕ} (x : Fin n → Fin k → ℝ)
    (hx : ∀ t j, x t j ∈ Set.Icc (0 : ℝ) 1) (i : Fin k) :
    ∑ t, x t i - (actionLaw anytimeTsallisInf x).expect (fun a ↦ ∑ t, x t (a t)) ≤
      (actionLaw anytimeTsallisInf x).expect (fun a ↦ roundSum costBound x a) := by
  have hpath : ∀ a : Fin n → Fin k, ∑ t, (1 - x t (a t)) ≤
      anytimeEst n (history x a) i + costSum x a := fun a ↦ by
    have h1 := potV_ge x hx a
    have h2 := potV_le n (history x a) i
    linarith
  have hE := PMF.expect_le_expect (p := actionLaw anytimeTsallisInf x) hpath
  rw [show (fun a : Fin n → Fin k ↦ anytimeEst n (history x a) i + costSum x a) =
      (fun a ↦ anytimeEst n (history x a) i) + fun a ↦ costSum x a from rfl, PMF.expect_add,
    expect_est] at hE
  have hsub : ∀ a : Fin n → Fin k, ∑ t, (1 - x t (a t)) = (n : ℝ) - ∑ t, x t (a t) := fun a ↦ by
    rw [sum_sub_distrib]
    simp
  simp_rw [hsub] at hE
  rw [expect_const_sub] at hE
  have hi : ∑ t, (1 - x t i) = (n : ℝ) - ∑ t, x t i := by
    rw [sum_sub_distrib]
    simp
  have := expect_costSum_le x hx
  linarith

-- `∑_{t < n} (1/η_t - 1/η_{t-1}) = 2 √n`.
private theorem sum_rateInc (n : ℕ) : ∑ t : Fin n, rateInc t = 2 * √(n : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ rateInc t) n]
  have := sum_range_sub (fun t : ℕ ↦ 2 * √(t : ℝ)) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.sqrt_zero, mul_zero,
    sub_zero] at this
  rw [← this]
  rfl

-- The lower bound of the regret against `i` when every round has the gaps `Δ_a`.
private theorem expect_gap_ge [NeZero k] (i : Fin k) (Δ : Fin k → ℝ) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ), (∀ t, ∀ a ≠ i, Δ a ≤ x t i - x t a) →
      (actionLaw anytimeTsallisInf x).expect
          (fun a ↦ roundSum (fun t h ↦ ∑ b ∈ univ.erase i, Δ b * P t h b) x a) ≤
        (actionLaw anytimeTsallisInf x).expect (fun a ↦ ∑ t, (x t i - x t (a t)))
  | 0, x, _ => by simp [roundSum]
  | n + 1, x, hΔ => by
    rw [expect_actionLaw_succ, expect_actionLaw_succ]
    set φ : (t : ℕ) → (Fin t → Fin k × ℝ) → ℝ := fun t h ↦ ∑ b ∈ univ.erase i, Δ b * P t h b
    have hlast : ∀ a' : Fin n → Fin k, φ n (history (Fin.init x) a') ≤
        ∑ j, P n (history (Fin.init x) a') j * (x (Fin.last n) i - x (Fin.last n) j) := by
      intro a'
      rw [← add_sum_erase _ _ (mem_univ i), sub_self, mul_zero, zero_add]
      refine sum_le_sum fun b hb ↦ ?_
      have hp := anytimeProb_pos (rate_pos n) (anytimeEst n (history (Fin.init x) a')) b
      have := hΔ (Fin.last n) b (ne_of_mem_erase hb)
      simp only [P] at hp ⊢
      nlinarith
    have hL : ∀ a' : Fin n → Fin k, (anytimeTsallisInf n (history (Fin.init x) a')).expect
        (fun j ↦ ∑ t : Fin (n + 1), (x t i - x t ((Fin.snoc a' j : Fin (n + 1) → Fin k) t))) =
          ∑ t : Fin n, (Fin.init x t i - Fin.init x t (a' t)) +
            ∑ j, P n (history (Fin.init x) a') j * (x (Fin.last n) i - x (Fin.last n) j) := by
      intro a'
      rw [expect_policy]
      have hsnoc : ∀ j, ∑ t : Fin (n + 1),
          (x t i - x t ((Fin.snoc a' j : Fin (n + 1) → Fin k) t)) =
            ∑ t : Fin n, (Fin.init x t i - Fin.init x t (a' t)) +
              (x (Fin.last n) i - x (Fin.last n) j) := fun j ↦ by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rfl
      simp_rw [hsnoc, mul_add, sum_add_distrib, ← sum_mul, sum_anytimeProb (rate_pos n), one_mul]
      rfl
    have hR : ∀ a' : Fin n → Fin k, (anytimeTsallisInf n (history (Fin.init x) a')).expect
        (fun j ↦ roundSum φ x (Fin.snoc a' j : Fin (n + 1) → Fin k)) =
          roundSum φ (Fin.init x) a' + φ n (history (Fin.init x) a') := by
      intro a'
      simp_rw [roundSum_snoc]
      exact PMF.expect_const _ _
    simp_rw [hL, hR]
    rw [show (fun a' : Fin n → Fin k ↦ roundSum φ (Fin.init x) a' +
        φ n (history (Fin.init x) a')) = (fun a' ↦ roundSum φ (Fin.init x) a') +
          fun a' ↦ φ n (history (Fin.init x) a') from rfl, PMF.expect_add]
    rw [show (fun a' : Fin n → Fin k ↦ ∑ t : Fin n, (Fin.init x t i - Fin.init x t (a' t)) +
        ∑ j, P n (history (Fin.init x) a') j * (x (Fin.last n) i - x (Fin.last n) j)) =
          (fun a' ↦ ∑ t : Fin n, (Fin.init x t i - Fin.init x t (a' t))) +
            fun a' ↦ ∑ j, P n (history (Fin.init x) a') j *
              (x (Fin.last n) i - x (Fin.last n) j) from rfl, PMF.expect_add]
    have ih := expect_gap_ge i Δ (Fin.init x) (fun t a ha ↦ hΔ _ a ha)
    have h2 := PMF.expect_le_expect (p := actionLaw anytimeTsallisInf (Fin.init x)) hlast
    linarith

/-! ### The bounds of items 1 and 3 along each arm sequence -/

-- The bound of item 1 in round `t` for the arm `i`: `6/√(t + 1) ∑_{b ≠ i} √p_t(b)`.
private noncomputable def gapφ (i : Fin k) (t : ℕ) (h : Fin t → Fin k × ℝ) : ℝ :=
  6 / √((t : ℝ) + 1) * ∑ b ∈ univ.erase i, √(P t h b)

-- The lower bound of the regret against `i` in round `t`: `∑_{b ≠ i} Δ_b p_t(b)`.
private noncomputable def lowφ (i : Fin k) (Δ : Fin k → ℝ) (t : ℕ) (h : Fin t → Fin k × ℝ) : ℝ :=
  ∑ b ∈ univ.erase i, Δ b * P t h b

-- Item 1 along the rounds: the regret against `i` is at most the mean of the bounds `gapφ`.
private theorem arm_le_gap [NeZero k] {n : ℕ} (x : Fin n → Fin k → ℝ)
    (hx : ∀ t j, x t j ∈ Set.Icc (0 : ℝ) 1) (i : Fin k) :
    ∑ t, x t i - (actionLaw anytimeTsallisInf x).expect (fun a ↦ ∑ t, x t (a t)) ≤
      (actionLaw anytimeTsallisInf x).expect (fun a ↦ roundSum (gapφ i) x a) := by
  refine (regret_arm_le x hx i).trans (PMF.expect_le_expect fun a ↦ ?_)
  rw [roundSum_eq, roundSum_eq]
  exact sum_le_sum fun t _ ↦ (costBound_le t _ i).1

-- Along every arm sequence, twice the bounds of item 1 minus the lower bounds is at most
-- `36 (1 + log n) ∑_{b ≠ i} 1/Δ_b`.
private theorem two_gap_sub_low_le [NeZero k] {n : ℕ} (x : Fin n → Fin k → ℝ) (i : Fin k)
    (Δ : Fin k → ℝ) (hΔ0 : ∀ a ≠ i, 0 < Δ a) (a : Fin n → Fin k) :
    2 * roundSum (gapφ i) x a - roundSum (lowφ i Δ) x a ≤
      36 * (1 + Real.log n) * ∑ b ∈ univ.erase i, 1 / Δ b := by
  rw [roundSum_eq, roundSum_eq, mul_sum, ← sum_sub_distrib]
  calc ∑ t : Fin n, (2 * gapφ i t (Fin.take t t.isLt.le (history x a)) -
        lowφ i Δ t (Fin.take t t.isLt.le (history x a)))
      ≤ ∑ t : Fin n, 36 / ((t : ℝ) + 1) * ∑ b ∈ univ.erase i, 1 / Δ b := by
        refine sum_le_sum fun t _ ↦ ?_
        simp only [gapφ, lowφ, mul_sum, ← sum_sub_distrib]
        refine sum_le_sum fun b hb ↦ ?_
        have hΔb := hΔ0 b (ne_of_mem_erase hb)
        obtain ⟨s1, s2, -, -⟩ := sqrt_facts (rate_pos t)
          (anytimeEst t (Fin.take t t.isLt.le (history x a))) b
        simp only [P] at *
        set u := √(anytimeProb (anytimeRate t)
          (anytimeEst t (Fin.take t t.isLt.le (history x a))) b)
        have hq : 0 < √((t : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
        have hq2 : √((t : ℝ) + 1) ^ 2 = t + 1 := Real.sq_sqrt (by positivity)
        rw [← s1]
        have key : 36 / ((t : ℝ) + 1) * (1 / Δ b) - (2 * (6 / √((t : ℝ) + 1) * u) -
            Δ b * u ^ 2) = (Δ b * u - 6 / √((t : ℝ) + 1)) ^ 2 / Δ b := by
          field_simp
          linear_combination 36 * hq2
        have : 0 ≤ (Δ b * u - 6 / √((t : ℝ) + 1)) ^ 2 / Δ b := by positivity
        linarith
    _ = 36 * (∑ t : Fin n, 1 / ((t : ℝ) + 1)) * ∑ b ∈ univ.erase i, 1 / Δ b := by
        rw [← sum_mul]
        congr 1
        rw [mul_sum]
        exact sum_congr rfl fun t _ ↦ by ring
    _ ≤ 36 * (1 + Real.log n) * ∑ b ∈ univ.erase i, 1 / Δ b := by
        have hH : ∑ t : Fin n, 1 / ((t : ℝ) + 1) = harmonic n := by
          rw [Fin.sum_univ_eq_sum_range (fun t ↦ 1 / ((t : ℝ) + 1)) n, harmonic]
          push_cast
          simp [one_div]
        have hS : 0 ≤ ∑ b ∈ univ.erase i, 1 / Δ b :=
          sum_nonneg fun b hb ↦ (one_div_pos.2 (hΔ0 b (ne_of_mem_erase hb))).le
        rw [hH]
        have := harmonic_le_one_add_log n
        nlinarith

/-! ### The regret -/

/-- **For $k \ge 1$ arms and every reward table in $[0, 1]^{n \times k}$, follow the regularized
leader with the Tsallis entropy and the rates $1/(2\sqrt t)$ has regret at most $6\sqrt{kn}$, and at
most $36 (1 + \log n) \sum_{a \ne i} 1/\Delta_a$ when an arm $i$ leads every other arm $a$ by
$\Delta_a > 0$ in every round.** Let $k \ge 1$ be a number of arms, $n$ a horizon and $x = (x_{t,i})
\in [0,1]^{n \times k}$ the reward table of an oblivious adversarial bandit. The policy plays as
follows: in round $t = 1, \dots, n$, after the arms $a_s$ and the rewards $r_s$ of the rounds $s <
t$, it draws arm $j$ with probability $p_t(j) = \bigl(\eta_t (L_t(j) + \lambda_t)\bigr)^{-2}$, where
$\eta_t = 1/(2\sqrt t)$, $$L_t(j) = \sum_{s < t} \frac{\mathbb{1}[a_s = j]\,(1 - r_s)}{p_s(j)}$$ is
the estimated cumulative loss of arm $j$, and $\lambda_t$ is the unique number with $L_t(j) +
\lambda_t > 0$ for every $j$ and $\sum_j p_t(j) = 1$; the vector $p_t$ minimizes $\sum_j p(j)
L_t(j) - \frac{2}{\eta_t} \sum_j \sqrt{p(j)}$ over the probability vectors $p$. Let $A_1, \dots,
A_n$ be the arms it draws when it plays on $x$, and $R_n = \max_i \sum_t x_{t,i} -
\mathbb{E}\bigl[\sum_t x_{t,A_t}\bigr]$ its regret. Then:

1. for every arm $i$,
   $$\sum_t x_{t,i} - \mathbb{E}\Bigl[\sum_t x_{t,A_t}\Bigr] \le
     \mathbb{E}\Bigl[\sum_{t=1}^n \frac{6}{\sqrt t} \sum_{a \ne i} \sqrt{p_t(a)}\Bigr];$$
2. $R_n \le 6\sqrt{kn}$;
3. if an arm $i$ and numbers $\Delta_a > 0$ for $a \ne i$ satisfy
   $x_{t,i} - x_{t,a} \ge \Delta_a$ for every round $t$ and every $a \ne i$, then
   $R_n \le 36 (1 + \log n) \sum_{a \ne i} 1/\Delta_a$.

Source: J. Zimmert and Y. Seldin, *Tsallis-INF: an optimal algorithm for stochastic and adversarial
bandits*, Journal of Machine Learning Research 22(28), 1–49, 2021 (Theorem 1, pp. 9–10; Section 7.1,
pp. 18–19; the proof of Theorem 1, pp. 21–22; Lemma 19 and the proof of the second part of Lemma 11,
Appendix C.1, pp. 36–39). Their Tsallis-INF with $\alpha = 1/2$ and the same estimates maximizes
$\langle w, -L_t \rangle + \frac{4}{\eta_t} \sum_j \sqrt{w_j}$ with $\eta_t = 2/\sqrt t$; the policy
here is theirs with $\eta_t = 1/\sqrt t$. Their Theorem 1 gives $4\sqrt{kn} + 1$ on every table and,
under their self-bounding condition (4), a bound with the leading term $\sum_{a \ne i} (4 \log n +
12)/\Delta_a$; their proof treats reduced-variance estimates and calls the case of the estimates
here analogous (p. 21). Items 1 and 3 are by the argument of their Section 7.1: the regret is split
into a stability and a penalty term with the change of rate, both are bounded without the best arm,
and the regret is at most twice itself minus $\sum_t \sum_{a \ne i} \Delta_a \mathbb{E}[p_t(a)]$.
The bound of one round is by their Lemma 19, which shifts the estimates by a constant, and the proof
of the second part of their Lemma 11, which takes the loss of the drawn arm as the constant. Derived
here: exact inequalities for each arm, which avoid their term $\eta_t^2/2$ at the price of a factor
$2$ on the arms not drawn; the rates $1/(2\sqrt t)$, for which the condition of their Lemma 19 holds
from the first round; item 1 for every arm; and the constants $6$ and $36$, which are larger than
their $4$ and $4$, with no additive terms. -/
theorem regret_anytimeTsallisInf_le [NeZero k] {n : ℕ} (x : Fin n → Fin k → ℝ)
    (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i, ∑ t, x t i - (actionLaw anytimeTsallisInf x).expect (fun a ↦ ∑ t, x t (a t)) ≤
      (actionLaw anytimeTsallisInf x).expect fun a ↦ ∑ t : Fin n, 6 / √((t : ℝ) + 1) *
        ∑ b ∈ univ.erase i, √(anytimeProb (anytimeRate t)
          (anytimeEst t (Fin.take t t.isLt.le (history x a))) b)) ∧
    regret anytimeTsallisInf x ≤ 6 * √(k * n) ∧
    ∀ (i : Fin k) (Δ : Fin k → ℝ), (∀ a ≠ i, 0 < Δ a) → (∀ t, ∀ a ≠ i, Δ a ≤ x t i - x t a) →
      regret anytimeTsallisInf x ≤ 36 * (1 + Real.log n) * ∑ a ∈ univ.erase i, 1 / Δ a := by
  have h1 := arm_le_gap x hx
  refine ⟨fun i ↦ (h1 i).trans_eq ?_, ?_, fun i Δ hΔ0 hΔ ↦ ?_⟩
  · congr 1
    funext a
    rw [roundSum_eq]
    rfl
  · -- (2)
    obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i ↦ ∑ t, (1 - x t i))
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.one_le
    have hR := regret_arm_le x hx i
    have hpath : ∀ a : Fin n → Fin k, roundSum costBound x a ≤ 6 * √(k * n) := fun a ↦ by
      rw [roundSum_eq]
      calc ∑ t : Fin n, costBound t (Fin.take t t.isLt.le (history x a))
          ≤ ∑ t : Fin n, (√k / √((t : ℝ) + 1) + (2 * √k - 2) * rateInc t) :=
            sum_le_sum fun t _ ↦ (costBound_le t _ i).2
        _ ≤ ∑ t : Fin n, (√k * rateInc t + (2 * √k - 2) * rateInc t) := by
            refine sum_le_sum fun t _ ↦ ?_
            have := (rateInc_bounds t).1
            have hsk : 0 ≤ √(k : ℝ) := Real.sqrt_nonneg _
            have e : √k / √((t : ℝ) + 1) = √k * (1 / √((t : ℝ) + 1)) := by ring
            rw [e]
            nlinarith
        _ = (3 * √k - 2) * (2 * √(n : ℝ)) := by
            rw [← sum_rateInc n, mul_sum]
            exact sum_congr rfl fun t _ ↦ by ring
        _ ≤ 6 * √(k * n) := by
            rw [Real.sqrt_mul (by linarith)]
            nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hE := PMF.expect_le_expect (p := actionLaw anytimeTsallisInf x) hpath
    rw [PMF.expect_const] at hE
    rw [regret_eq_expect_sub_inf', hi]
    have hsub : ∀ a : Fin n → Fin k, ∑ t, (1 - x t (a t)) = (n : ℝ) - ∑ t, x t (a t) :=
      fun a ↦ by rw [sum_sub_distrib]; simp
    simp_rw [hsub]
    rw [expect_const_sub]
    have hi' : ∑ t, (1 - x t i) = (n : ℝ) - ∑ t, x t i := by rw [sum_sub_distrib]; simp
    rw [hi'] at *
    linarith
  · -- (3)
    have hlow : (actionLaw anytimeTsallisInf x).expect (fun a ↦ roundSum (lowφ i Δ) x a) ≤
        (actionLaw anytimeTsallisInf x).expect (fun a ↦ ∑ t, (x t i - x t (a t))) :=
      expect_gap_ge i Δ x hΔ
    have hR : ∑ t, x t i - (actionLaw anytimeTsallisInf x).expect (fun a ↦ ∑ t, x t (a t)) =
        (actionLaw anytimeTsallisInf x).expect (fun a ↦ ∑ t, (x t i - x t (a t))) := by
      simp_rw [sum_sub_distrib]
      rw [expect_const_sub]
    have hpath := two_gap_sub_low_le x i Δ hΔ0
    have hE := PMF.expect_le_expect (p := actionLaw anytimeTsallisInf x) hpath
    rw [PMF.expect_const, show (fun a : Fin n → Fin k ↦ 2 * roundSum (gapφ i) x a -
        roundSum (lowφ i Δ) x a) = (fun a ↦ 2 * roundSum (gapφ i) x a) +
          fun a ↦ (-1) * roundSum (lowφ i Δ) x a
        from funext fun a ↦ by simp only [Pi.add_apply]; ring, PMF.expect_add,
      PMF.expect_const_mul, PMF.expect_const_mul] at hE
    have h1i := h1 i
    -- the arm `i` is the best one
    have hbest : univ.sup' univ_nonempty (fun j ↦ ∑ t, x t j) = ∑ t, x t i := by
      refine le_antisymm (sup'_le _ _ fun j _ ↦ ?_) (le_sup' (fun j ↦ ∑ t, x t j) (mem_univ i))
      by_cases hj : j = i
      · rw [hj]
      · exact sum_le_sum fun t _ ↦ by linarith [hΔ t j hj, hΔ0 j hj]
    rw [regret, hbest]
    linarith

/-! ### Measurability -/

-- `c < λ(L)` exactly when some `L a + c ≤ 0`, or all `L a + c > 0` and
-- `∑_a (η (L a + c))⁻² > 1`.
private theorem lt_lam_iff [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) (c : ℝ) :
    c < anytimeLam η L ↔ (∃ a, L a + c ≤ 0) ∨
      ((∀ a, 0 < L a + c) ∧ 1 < ∑ a, 1 / (η * (L a + c)) ^ 2) := by
  have hd := (lam_spec hη L).1
  have hs := (lam_spec hη L).2
  constructor
  · intro h
    by_cases hc : ∃ a, L a + c ≤ 0
    · exact Or.inl hc
    · push Not at hc
      have := sum_lt_of_lt hη hc h
      exact Or.inr ⟨hc, by linarith⟩
  · rintro (⟨a, ha⟩ | ⟨hc, h1⟩)
    · linarith [hd a]
    · by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with hlt | heq
      · have := sum_lt_of_lt hη hd hlt
        linarith
      · rw [heq] at hs
        linarith

-- The normalizing number is a measurable function of the losses.
private theorem measurable_lam [NeZero k] {η : ℝ} (hη : 0 < η) :
    Measurable (anytimeLam η : (Fin k → ℝ) → ℝ) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have : anytimeLam η ⁻¹' Set.Ioi c = (⋃ a, {L : Fin k → ℝ | L a + c ≤ 0}) ∪
      ((⋂ a, {L : Fin k → ℝ | 0 < L a + c}) ∩
        {L | 1 < ∑ a, 1 / (η * (L a + c)) ^ 2}) := by
    ext L
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_iInter]
    exact lt_lam_iff hη L c
  rw [this]
  refine MeasurableSet.union (MeasurableSet.iUnion fun a ↦ ?_) (MeasurableSet.inter
    (MeasurableSet.iInter fun a ↦ ?_) ?_)
  · exact measurableSet_le (by fun_prop) measurable_const
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_lt measurable_const (by fun_prop)

-- The probabilities are measurable functions of the losses.
private theorem measurable_prob [NeZero k] {η : ℝ} (hη : 0 < η) (a : Fin k) :
    Measurable fun L : Fin k → ℝ ↦ anytimeProb η L a := by
  have := measurable_lam (k := k) hη
  unfold anytimeProb
  fun_prop

-- `Fin.init` is measurable.
private theorem measurable_init {α : Type*} [MeasurableSpace α] {t : ℕ} :
    Measurable (Fin.init : (Fin (t + 1) → α) → Fin t → α) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

-- For fixed arms `b`, the estimates are measurable functions of the table.
private theorem measurable_est [NeZero k] :
    ∀ (t : ℕ) (b : Fin t → Fin k) (j : Fin k),
      Measurable fun y : Fin t → Fin k → ℝ ↦ anytimeEst t (history y b) j
  | 0, b, j => measurable_const
  | t + 1, b, j => by
    have ih : Measurable fun y : Fin (t + 1) → Fin k → ℝ ↦
        (fun j' ↦ anytimeEst t (history (Fin.init y) (Fin.init b)) j') :=
      measurable_pi_iff.mpr fun j' ↦
        (measurable_est t (Fin.init b) j').comp measurable_init
    have hp := (measurable_prob (rate_pos t) j).comp ih
    have hy : Measurable fun y : Fin (t + 1) → Fin k → ℝ ↦ y (Fin.last t) (b (Fin.last t)) :=
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    simp only [est_history_succ]
    refine ((measurable_est t (Fin.init b) j).comp measurable_init).add ?_
    split_ifs
    · exact (measurable_const.sub hy).div hp
    · exact measurable_const

-- For fixed arms `b`, the probabilities are measurable functions of the table.
private theorem measurable_P [NeZero k] (t : ℕ) (b : Fin t → Fin k) (a : Fin k) :
    Measurable fun y : Fin t → Fin k → ℝ ↦ P t (history y b) a :=
  (measurable_prob (rate_pos t) a).comp
    (measurable_pi_iff.mpr fun j ↦ measurable_est t b j)

-- The probability of an arm sequence under the action law is a measurable function of the table.
private theorem measurable_actionLaw [NeZero k] (t : ℕ) (b : Fin t → Fin k) :
    Measurable fun y : Fin t → Fin k → ℝ ↦ (actionLaw anytimeTsallisInf y b).toReal := by
  have e : ∀ y : Fin t → Fin k → ℝ, (actionLaw anytimeTsallisInf y b).toReal =
      ∏ s : Fin t, P s (history (Fin.take s s.isLt.le y) (Fin.take s s.isLt.le b)) (b s) := by
    intro y
    rw [actionLaw_apply, ENNReal.toReal_prod]
    refine prod_congr rfl fun s _ ↦ ?_
    rw [anytimeTsallisInf, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (anytimeProb_pos (rate_pos s) _ _).le]
    rfl
  simp_rw [e]
  refine Finset.measurable_prod _ fun s _ ↦ ?_
  exact (measurable_P s (Fin.take s s.isLt.le b) (b s)).comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

-- The mean of a measurable family under the action law is a measurable function of the table.
private theorem measurable_expect [NeZero k] (t : ℕ)
    (F : (Fin t → Fin k → ℝ) → (Fin t → Fin k) → ℝ) (hF : ∀ b, Measurable fun y ↦ F y b) :
    Measurable fun y : Fin t → Fin k → ℝ ↦ (actionLaw anytimeTsallisInf y).expect (F y) := by
  simp_rw [PMF.expect_eq_sum]
  exact Finset.measurable_sum _ fun b _ ↦ (measurable_actionLaw t b).mul (hF b)

/-! ### Conditional expectations -/

open MeasureTheory in
-- If `Δ ≤ 𝔼[Y | m]` almost surely, then `Δ 𝔼[G] ≤ 𝔼[G Y]` for every `m`-measurable `G` with
-- values in `[0, 1]`.
private theorem le_integral_mul {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m0) {G Y : Ω → ℝ} {Δ : ℝ}
    (hG : Measurable[m] G) (hG01 : ∀ ω, G ω ∈ Set.Icc (0 : ℝ) 1) (hY : Integrable Y μ)
    (hΔ : ∀ᵐ ω ∂μ, Δ ≤ μ[Y | m] ω) :
    Δ * ∫ ω, G ω ∂μ ≤ ∫ ω, G ω * Y ω ∂μ := by
  have hGs : StronglyMeasurable[m] G := hG.stronglyMeasurable
  have hGm : AEStronglyMeasurable G μ := (hGs.mono hm).aestronglyMeasurable
  have hbd : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ 1 := ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hG01 ω).1, (hG01 ω).2]
  have hGY : Integrable (G * Y) μ := hY.bdd_mul hGm hbd
  have h1 : ∫ ω, G ω * Y ω ∂μ = ∫ ω, (μ[G * Y | m]) ω ∂μ := (integral_condExp hm).symm
  have h2 : μ[G * Y | m] =ᵐ[μ] G * μ[Y | m] :=
    condExp_mul_of_stronglyMeasurable_left hGs hGY hY
  have h3 : Integrable (fun ω ↦ G ω * μ[Y | m] ω) μ := integrable_condExp.bdd_mul hGm hbd
  have h4 : ∫ ω, Δ * G ω ∂μ ≤ ∫ ω, G ω * μ[Y | m] ω ∂μ :=
    integral_mono_ae ((integrable_const 1).mono' hGm hbd |>.const_mul Δ) h3
      (hΔ.mono fun ω h ↦ by nlinarith [(hG01 ω).1])
  rw [integral_const_mul] at h4
  rw [h1, integral_congr_ae h2]
  exact h4

/-! ### The mean probabilities -/

-- The mean probability of the arm `a` in round `t`, as a function of the first `t` rows `y`.
private noncomputable def meanP [NeZero k] (t : ℕ) (a : Fin k) (y : Fin t → Fin k → ℝ) : ℝ :=
  (actionLaw anytimeTsallisInf y).expect fun b ↦ P t (history y b) a

-- The mean probability is a measurable function of the first `t` rows.
private theorem measurable_meanP [NeZero k] (t : ℕ) (a : Fin k) :
    Measurable (meanP (k := k) t a) :=
  measurable_expect t _ fun b ↦ measurable_P t b a

-- The mean probability is in `[0, 1]`.
private theorem meanP_mem [NeZero k] (t : ℕ) (a : Fin k) (y : Fin t → Fin k → ℝ) :
    meanP t a y ∈ Set.Icc (0 : ℝ) 1 := by
  have h := fun b ↦ (sqrt_facts (rate_pos t) (anytimeEst t (history y b)) a)
  unfold meanP P
  constructor
  · exact PMF.expect_nonneg fun b ↦ (anytimeProb_pos (rate_pos t) _ a).le
  · calc _ ≤ (actionLaw anytimeTsallisInf y).expect fun _ ↦ (1 : ℝ) :=
          PMF.expect_le_expect fun b ↦ ((h b).2.2.2).trans (h b).2.2.1
      _ = 1 := PMF.expect_const _ _

-- The mean of the probability of round `t` is the mean probability at the first `t` rows.
private theorem expect_P_take [NeZero k] {n : ℕ} (x : Fin n → Fin k → ℝ) (t : ℕ) (ht : t ≤ n)
    (a : Fin k) :
    (actionLaw anytimeTsallisInf x).expect (fun A ↦ P t (Fin.take t ht (history x A)) a) =
      meanP t a (Fin.take t ht x) := by
  have e : (fun A : Fin n → Fin k ↦ P t (Fin.take t ht (history x A)) a) =
      (fun b ↦ P t (history (Fin.take t ht x) b) a) ∘ Fin.take t ht := rfl
  rw [e, ← PMF.expect_map, map_take_actionLaw]
  rfl

-- The mean of `x_{t,i} - x_{t,A_t}` is `∑_a meanP_t(a) (x_{t,i} - x_{t,a})`.
private theorem expect_diff [NeZero k] {n : ℕ} (x : Fin n → Fin k → ℝ) (t : Fin n) (i : Fin k) :
    (actionLaw anytimeTsallisInf x).expect (fun A ↦ x t i - x t (A t)) =
      ∑ a, meanP t a (Fin.take t t.isLt.le x) * (x t i - x t a) := by
  have hm : (t : ℕ) + 1 ≤ n := t.isLt
  have hlast : Fin.castLE hm (Fin.last t) = t := Fin.ext rfl
  have e : (fun A : Fin n → Fin k ↦ x t i - x t (A t)) =
      (fun b : Fin ((t : ℕ) + 1) → Fin k ↦ x t i - x t (b (Fin.last t))) ∘ Fin.take _ hm := by
    funext A
    simp only [Function.comp_apply, Fin.take, hlast]
  rw [e, ← PMF.expect_map, map_take_actionLaw, expect_actionLaw_succ]
  have hinit : Fin.init (Fin.take _ hm x) = Fin.take t t.isLt.le x := rfl
  rw [hinit]
  have inner : ∀ b' : Fin t → Fin k,
      (anytimeTsallisInf t (history (Fin.take t t.isLt.le x) b')).expect
          (fun j ↦ x t i - x t ((Fin.snoc b' j : Fin ((t : ℕ) + 1) → Fin k) (Fin.last t))) =
        ∑ a, P t (history (Fin.take t t.isLt.le x) b') a * (x t i - x t a) := by
    intro b'
    rw [expect_policy]
    simp only [Fin.snoc_last]
    rfl
  simp_rw [inner]
  rw [PMF.expect_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [show (fun b' : Fin t → Fin k ↦ P t (history (Fin.take t t.isLt.le x) b') a *
      (x t i - x t a)) = fun b' ↦ (x t i - x t a) * P t (history (Fin.take t t.isLt.le x) b') a
      from funext fun _ ↦ mul_comm _ _, PMF.expect_const_mul, meanP]
  ring

-- The regret against `i` on a table, through the mean probabilities of the rounds.
private theorem arm_eq_meanP [NeZero k] {n : ℕ} (x : Fin n → Fin k → ℝ) (i : Fin k) :
    ∑ t, x t i - (actionLaw anytimeTsallisInf x).expect (fun a ↦ ∑ t, x t (a t)) =
      ∑ t : Fin n, ∑ a, meanP t a (Fin.take t t.isLt.le x) * (x t i - x t a) := by
  have hR : ∑ t, x t i - (actionLaw anytimeTsallisInf x).expect (fun a ↦ ∑ t, x t (a t)) =
      (actionLaw anytimeTsallisInf x).expect (fun a ↦ ∑ t, (x t i - x t (a t))) := by
    simp_rw [sum_sub_distrib]
    rw [expect_const_sub]
  rw [hR, PMF.expect_sum]
  exact sum_congr rfl fun t _ ↦ expect_diff x t i

-- The mean of the lower bounds along the rounds, through the mean probabilities.
private theorem expect_low_eq [NeZero k] {n : ℕ} (x : Fin n → Fin k → ℝ) (i : Fin k)
    (Δ : Fin k → ℝ) :
    (actionLaw anytimeTsallisInf x).expect (fun a ↦ roundSum (lowφ i Δ) x a) =
      ∑ t : Fin n, ∑ b ∈ univ.erase i, Δ b * meanP t b (Fin.take t t.isLt.le x) := by
  simp_rw [roundSum_eq, lowφ]
  rw [PMF.expect_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [PMF.expect_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [PMF.expect_const_mul]
  congr 1
  exact expect_P_take x t t.isLt.le b

open MeasureTheory in
-- The bound for a random table with conditional gaps with respect to a filtration.
private theorem integral_le_of_condExp [NeZero k] {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ m0) {n : ℕ}
    (X : Ω → Fin n → Fin k → ℝ) (hXm : ∀ t a, Measurable fun ω ↦ X ω t a)
    (hX : ∀ ω t a, X ω t a ∈ Set.Icc (0 : ℝ) 1)
    (hadapt : ∀ t s : Fin n, s < t → ∀ a, Measurable[𝓕 t] fun ω ↦ X ω s a)
    (i : Fin k) (Δ : Fin k → ℝ) (hΔ0 : ∀ a ≠ i, 0 < Δ a)
    (hΔ : ∀ t : Fin n, ∀ a ≠ i, ∀ᵐ ω ∂μ, Δ a ≤ μ[fun ω ↦ X ω t i - X ω t a | 𝓕 t] ω) :
    ∫ ω, (∑ t, X ω t i -
        (actionLaw anytimeTsallisInf (X ω)).expect fun A ↦ ∑ t, X ω t (A t)) ∂μ ≤
      36 * (1 + Real.log n) * ∑ a ∈ univ.erase i, 1 / Δ a := by
  set B := 36 * (1 + Real.log n) * ∑ a ∈ univ.erase i, 1 / Δ a
  -- the mean probabilities as random variables
  set G : Fin n → Fin k → Ω → ℝ := fun t a ω ↦ meanP t a (Fin.take t t.isLt.le (X ω)) with hG
  have hT : ∀ t : Fin n, Measurable[𝓕 t] fun ω ↦ Fin.take t t.isLt.le (X ω) := fun t ↦ by
    let _ : MeasurableSpace Ω := 𝓕 t
    exact measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun b ↦
      hadapt t (Fin.castLE t.isLt.le s) (by simp [Fin.lt_def]) b
  have hGm : ∀ (t : Fin n) a, Measurable[𝓕 t] (G t a) := fun t a ↦
    (measurable_meanP t a).comp (hT t)
  have hGm0 : ∀ (t : Fin n) a, Measurable (G t a) := fun t a ↦ (hGm t a).mono (𝓕.le t) le_rfl
  have hG01 : ∀ (t : Fin n) a ω, G t a ω ∈ Set.Icc (0 : ℝ) 1 := fun t a ω ↦ meanP_mem _ _ _
  have hYm : ∀ (t : Fin n) a, Measurable fun ω ↦ X ω t i - X ω t a := fun t a ↦
    (hXm t i).sub (hXm t a)
  have hYI : ∀ (t : Fin n) a, Integrable (fun ω ↦ X ω t i - X ω t a) μ := fun t a ↦
    Integrable.of_mem_Icc (-1) 1 (hYm t a).aemeasurable (ae_of_all _ fun ω ↦
      ⟨by linarith [(hX ω t i).1, (hX ω t a).2], by linarith [(hX ω t i).2, (hX ω t a).1]⟩)
  have hGYI : ∀ (t : Fin n) a, Integrable (fun ω ↦ G t a ω * (X ω t i - X ω t a)) μ :=
    fun t a ↦ (hYI t a).bdd_mul (c := 1) (hGm0 t a).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(hG01 t a ω).1, (hG01 t a ω).2])
  have hGI : ∀ (t : Fin n) a, Integrable (G t a) μ := fun t a ↦
    Integrable.of_mem_Icc 0 1 (hGm0 t a).aemeasurable (ae_of_all _ (hG01 t a))
  -- the regret against `i` and the lower bounds, written with the mean probabilities
  set R : Ω → ℝ := fun ω ↦ ∑ t, X ω t i -
    (actionLaw anytimeTsallisInf (X ω)).expect fun A ↦ ∑ t, X ω t (A t) with hR
  set Lw : Ω → ℝ := fun ω ↦
    (actionLaw anytimeTsallisInf (X ω)).expect (fun A ↦ roundSum (lowφ i Δ) (X ω) A) with hLw
  have hReq : R = fun ω ↦ ∑ t : Fin n, ∑ a, G t a ω * (X ω t i - X ω t a) :=
    funext fun ω ↦ arm_eq_meanP (X ω) i
  have hLweq : Lw = fun ω ↦ ∑ t : Fin n, ∑ b ∈ univ.erase i, Δ b * G t b ω :=
    funext fun ω ↦ expect_low_eq (X ω) i Δ
  have hRI : Integrable R μ := by
    rw [hReq]
    exact integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun a _ ↦ hGYI t a
  have hLwI : Integrable Lw μ := by
    rw [hLweq]
    exact integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun b _ ↦
      (hGI t b).const_mul _
  -- `𝔼[Lw] ≤ 𝔼[R]`, by the conditional means
  have hlow : ∫ ω, Lw ω ∂μ ≤ ∫ ω, R ω ∂μ := by
    rw [hReq, hLweq, integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun b _ ↦
      (hGI t b).const_mul _, integral_finsetSum _ fun t _ ↦ integrable_finsetSum _
        fun a _ ↦ hGYI t a]
    refine sum_le_sum fun t _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ (hGI t b).const_mul _,
      integral_finsetSum _ fun a _ ↦ hGYI t a, ← add_sum_erase _ _ (mem_univ i)]
    simp only [sub_self, mul_zero, integral_zero, zero_add]
    refine sum_le_sum fun b hb ↦ ?_
    rw [integral_const_mul]
    exact le_integral_mul (𝓕.le t) (hGm t b) (hG01 t b) (hYI t b) (hΔ t b (ne_of_mem_erase hb))
  -- `2 R ≤ B + Lw` along every table
  have hpath : ∀ ω, 2 * R ω ≤ B + Lw ω := fun ω ↦ by
    have hX01 : ∀ t j, X ω t j ∈ Set.Icc (0 : ℝ) 1 := hX ω
    have h1 := arm_le_gap (X ω) hX01 i
    have h2 := PMF.expect_le_expect (p := actionLaw anytimeTsallisInf (X ω))
      (two_gap_sub_low_le (X ω) i Δ hΔ0)
    rw [PMF.expect_const, show (fun a : Fin n → Fin k ↦ 2 * roundSum (gapφ i) (X ω) a -
        roundSum (lowφ i Δ) (X ω) a) = (fun a ↦ 2 * roundSum (gapφ i) (X ω) a) +
          fun a ↦ (-1) * roundSum (lowφ i Δ) (X ω) a
        from funext fun a ↦ by simp only [Pi.add_apply]; ring, PMF.expect_add,
      PMF.expect_const_mul, PMF.expect_const_mul] at h2
    simp only [hR, hLw]
    linarith
  have hBL : Integrable (fun ω ↦ B + Lw ω) μ := (integrable_const B).add hLwI
  have hint := integral_mono (hRI.const_mul 2) hBL hpath
  rw [integral_const_mul, integral_add (integrable_const B) hLwI, integral_const,
    probReal_univ, one_smul] at hint
  change ∫ ω, R ω ∂μ ≤ B
  linarith

open MeasureTheory ProbabilityTheory in
-- Independent rows: the natural filtration of the rows satisfies the conditional gaps.
private theorem integral_le_of_iIndep [NeZero k] {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (X : Ω → Fin n → Fin k → ℝ) (hXm : ∀ t a, Measurable fun ω ↦ X ω t a)
    (hX : ∀ ω t a, X ω t a ∈ Set.Icc (0 : ℝ) 1) (hind : iIndepFun (fun t ω ↦ X ω t) μ)
    (i : Fin k) (Δ : Fin k → ℝ) (hΔ0 : ∀ a ≠ i, 0 < Δ a)
    (hΔ : ∀ t : Fin n, ∀ a ≠ i, Δ a ≤ ∫ ω, (X ω t i - X ω t a) ∂μ) :
    ∫ ω, (∑ t, X ω t i -
        (actionLaw anytimeTsallisInf (X ω)).expect fun A ↦ ∑ t, X ω t (A t)) ∂μ ≤
      36 * (1 + Real.log n) * ∑ a ∈ univ.erase i, 1 / Δ a := by
  -- the σ-algebras of the rows
  set m : Fin n → MeasurableSpace Ω := fun s ↦ MeasurableSpace.comap (fun ω ↦ X ω s) inferInstance
    with hm
  have hrow : ∀ s : Fin n, Measurable fun ω ↦ X ω s := fun s ↦
    measurable_pi_iff.mpr fun a ↦ hXm s a
  have hmle : ∀ s, m s ≤ m0 := fun s ↦ (hrow s).comap_le
  have hms : ∀ (s : Fin n) a, Measurable[m s] fun ω ↦ X ω s a := fun s a ↦
    (measurable_pi_apply a).comp (comap_measurable (fun ω ↦ X ω s))
  -- the natural filtration of the rows
  let 𝓕 : Filtration ℕ m0 :=
    { seq := fun t ↦ ⨆ s ∈ {s : Fin n | (s : ℕ) < t}, m s
      mono' := fun t t' htt' ↦ iSup₂_mono' fun s hs ↦ ⟨s, lt_of_lt_of_le hs htt', le_rfl⟩
      le' := fun t ↦ iSup₂_le fun s _ ↦ hmle s }
  have h𝓕 : ∀ t : ℕ, 𝓕 t = ⨆ s ∈ {s : Fin n | (s : ℕ) < t}, m s := fun _ ↦ rfl
  refine integral_le_of_condExp 𝓕 X hXm hX (fun t s hst a ↦ ?_) i Δ hΔ0 fun t a ha ↦ ?_
  · exact (hms s a).mono (h𝓕 t ▸ le_iSup₂ (f := fun s _ ↦ m s) s (Fin.lt_def.1 hst)) le_rfl
  · have hindep : Indep (m t) (𝓕 t) μ := by
      have := indep_iSup_of_disjoint hmle hind.iIndep (S := {t})
        (T := {s : Fin n | (s : ℕ) < t}) (by
          rw [Set.disjoint_singleton_left]
          simp)
      rw [_root_.iSup_singleton] at this
      exact h𝓕 t ▸ this
    have hY : StronglyMeasurable[m t] fun ω ↦ X ω t i - X ω t a :=
      ((hms t i).sub (hms t a)).stronglyMeasurable
    have := condExp_indep_eq (hmle t) (𝓕.le t) hY hindep
    filter_upwards [this] with ω hω
    rw [hω]
    exact hΔ t a ha

open MeasureTheory ProbabilityTheory in
/-- **For $k \ge 1$ arms and a random reward table in $[0, 1]$ in which an arm $i$ leads every other
arm $a$ by $\Delta_a > 0$ on average, given the earlier rows or with independent rows, follow the
regularized leader with the Tsallis entropy and the rates $1/(2\sqrt t)$ has expected regret against
$i$ at most $36 (1 + \log n) \sum_{a \ne i} 1/\Delta_a$.** Let $k \ge 1$ be a number of arms, $n$ a
horizon, $(\Omega, P)$ a probability space and $X = (X_{t,a})$ a random reward table: random
variables $X_{t,a}$ with values in $[0, 1]$ for $t = 1, \dots, n$ and $a = 1, \dots, k$. The policy
plays on each table as follows: in round $t$, after the arms $a_s$ and the rewards $r_s$ of the
rounds $s < t$, it draws arm $j$ with probability $p_t(j) = \bigl(\eta_t (L_t(j) +
\lambda_t)\bigr)^{-2}$, where $\eta_t = 1/(2\sqrt t)$, $L_t(j) = \sum_{s < t} \mathbb{1}[a_s =
j]\,(1 - r_s)/p_s(j)$ and $\lambda_t$ is the unique number with $L_t(j) + \lambda_t > 0$ for every
$j$ and $\sum_j p_t(j) = 1$. For a table $x$ and an arm $i$, let $R_i(x) = \sum_t x_{t,i} -
\mathbb{E}_x\bigl[\sum_t x_{t,A_t}\bigr]$, where $A_1, \dots, A_n$ are the arms the policy draws on
$x$ and $\mathbb{E}_x$ is the mean over its draws. Let $i$ be an arm and $\Delta_a > 0$ for $a \ne
i$. Then $$\mathbb{E}\bigl[R_i(X)\bigr] \le 36 (1 + \log n) \sum_{a \ne i} \frac{1}{\Delta_a}$$ in
each of the following cases:
1. there are σ-algebras of events $\mathcal F_1 \subseteq \mathcal F_2 \subseteq \dots$ such that
   $X_{s,a}$ is $\mathcal F_t$-measurable for $s < t$, and
   $\mathbb{E}[X_{t,i} - X_{t,a} \mid \mathcal F_t] \ge \Delta_a$ almost surely for every round $t$
   and every $a \ne i$;
2. the rows $(X_{t,1}, \dots, X_{t,k})$, $t = 1, \dots, n$, are independent and
   $\mathbb{E}[X_{t,i} - X_{t,a}] \ge \Delta_a$ for every round $t$ and every $a \ne i$.

A stochastic bandit with reward laws $\nu_1, \dots, \nu_k$ on $[0, 1]$ is case 2 with independent
rows of law $\nu_1 \otimes \dots \otimes \nu_k$, $i$ the arm of largest mean when there is only
one, and $\Delta_a$ the differences of the means; $\mathbb{E}[R_i(X)]$ is then its
pseudo-regret.

Source: J. Zimmert and Y. Seldin, *Tsallis-INF: an optimal algorithm for stochastic and adversarial
bandits*, Journal of Machine Learning Research 22(28), 1–49, 2021 (Section 2, pp. 5–6; Theorem 1,
pp. 9–10; Section 7.1, pp. 18–19). Their Theorem 1 bounds the pseudo-regret of their Tsallis-INF,
which is the policy here with their $\eta_t = 1/\sqrt t$, under their self-bounding condition (4),
with the leading term $\sum_{a \ne i} (4 \log n + 12)/\Delta_a$; their Section 2 shows that (4)
holds in their stochastic regime and in their stochastically constrained adversarial regime, with
fixed gaps. The bound is by the argument of their Section 7.1: the regret against $i$ is at most
twice itself minus $\sum_t \sum_{a \ne i} \Delta_a \mathbb{E}[p_t(a)]$. Derived here: the lower
bound $\mathbb{E}[R_i(X)] \ge \sum_t \sum_{a \ne i} \Delta_a \mathbb{E}[p_t(a)]$ in cases 1 and 2,
with gaps conditional on the earlier rows, which is their condition (4) with no additive term, with
its proof; and the constant $36$, which is larger than their $4$, with no additive terms. -/
theorem integral_regret_anytimeTsallisInf_le [NeZero k] {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (X : Ω → Fin n → Fin k → ℝ) (hXm : ∀ t a, Measurable fun ω ↦ X ω t a)
    (hX : ∀ ω t a, X ω t a ∈ Set.Icc (0 : ℝ) 1) (i : Fin k) (Δ : Fin k → ℝ)
    (hΔ0 : ∀ a ≠ i, 0 < Δ a) :
    (∀ 𝓕 : Filtration ℕ m0, (∀ t s : Fin n, s < t → ∀ a, Measurable[𝓕 t] fun ω ↦ X ω s a) →
      (∀ t : Fin n, ∀ a ≠ i, ∀ᵐ ω ∂μ, Δ a ≤ μ[fun ω ↦ X ω t i - X ω t a | 𝓕 t] ω) →
      ∫ ω, (∑ t, X ω t i -
          (actionLaw anytimeTsallisInf (X ω)).expect fun A ↦ ∑ t, X ω t (A t)) ∂μ ≤
        36 * (1 + Real.log n) * ∑ a ∈ univ.erase i, 1 / Δ a) ∧
    (iIndepFun (fun t ω ↦ X ω t) μ →
      (∀ t : Fin n, ∀ a ≠ i, Δ a ≤ ∫ ω, (X ω t i - X ω t a) ∂μ) →
      ∫ ω, (∑ t, X ω t i -
          (actionLaw anytimeTsallisInf (X ω)).expect fun A ↦ ∑ t, X ω t (A t)) ∂μ ≤
        36 * (1 + Real.log n) * ∑ a ∈ univ.erase i, 1 / Δ a) :=
  ⟨fun 𝓕 hadapt hΔ ↦ integral_le_of_condExp 𝓕 X hXm hX hadapt i Δ hΔ0 hΔ,
    fun hind hΔ ↦ integral_le_of_iIndep X hXm hX hind i Δ hΔ0 hΔ⟩

end Cslib.MachineLearning.Bandit.Adversarial
