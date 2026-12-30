/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ObliviousAdversarial
public import Mathlib.Analysis.Real.Sqrt
import CSLibExt.MachineLearning.Bandit.Exp3
import CSLibExt.MachineLearning.Bandit.ObliviousAdversarialLossForm
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# Follow the regularized leader with the Tsallis entropy for adversarial bandits

In a `k`-armed oblivious adversarial bandit, follow the regularized leader with the regularizer
`-2 ∑_a √p_a` and the importance-weighted loss estimates draws, in each round, an arm from the
probability vector `p` that minimizes `⟨p, L⟩ - (2/η) ∑_a √p_a`, where `L` holds the estimated
cumulative losses. Its regret over `n` rounds is at most `√(8 k n)`, without the factor
`√(log k)` of Exp3.

* `tsallisProb_spec`: the minimizing probabilities are `p_a = (η (L_a + λ))⁻²` for the unique `λ`
  with `L_a + λ > 0` for every `a` and `∑_a p_a = 1`.
* `regret_tsallisInf_le`: the regret is at most
  `(2 √k - 2) / η + η √k ∑_t max_a (1 - x_{t,a})²` when the rewards are at most `1`, at most
  `(2 √k - 2) / η + η n √k` for rewards in `[0, 1]`, and at most
  `(2 √k - 1) √(2 n) ≤ √(8 k n)` for `η = √(2 / n)`.

## References

* [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*][lattimore2020bandit]
* [J.-Y. Audibert and S. Bubeck, *Minimax policies for adversarial and stochastic
  bandits*][audibert2009minimax]
* [J.-Y. Audibert and S. Bubeck, *Regret bounds and minimax policies under partial
  monitoring*][audibert2010regret]
* [J. Zimmert and Y. Seldin, *Tsallis-INF: an optimal algorithm for stochastic and adversarial
  bandits*][zimmert2021tsallis]
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {k : ℕ}

-- The normalizing number `λ` for the cumulative estimated losses `L`: a number with
-- `L a + λ > 0` for every arm `a` and `∑_a (η (L a + λ))⁻² = 1` when there is one, else `0`.
open Classical in
@[nolint docBlame]
noncomputable def tsallisLam (η : ℝ) (L : Fin k → ℝ) : ℝ :=
  if h : ∃ c, (∀ a, 0 < L a + c) ∧ ∑ a, 1 / (η * (L a + c)) ^ 2 = 1 then h.choose else 0

-- The probabilities `(η (L a + λ))⁻²` for the cumulative estimated losses `L`.
@[nolint docBlame]
noncomputable def tsallisProb (η : ℝ) (L : Fin k → ℝ) (a : Fin k) : ℝ :=
  1 / (η * (L a + tsallisLam η L)) ^ 2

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
    (∀ a, 0 < L a + tsallisLam η L) ∧ ∑ a, 1 / (η * (L a + tsallisLam η L)) ^ 2 = 1 := by
  have h := exists_lam hη L
  unfold tsallisLam
  split_ifs
  exact h.choose_spec

-- The probabilities are positive.
private theorem tsallisProb_pos [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) (a : Fin k) :
    0 < tsallisProb η L a := by
  have := mul_pos hη ((lam_spec hη L).1 a)
  unfold tsallisProb
  positivity

-- The probabilities sum to `1`.
private theorem sum_tsallisProb [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) :
    ∑ a, tsallisProb η L a = 1 :=
  (lam_spec hη L).2

/-! ### The potential -/

-- The value `-λ - ∑_a 1 / (η² (L a + λ))` of the objective `⟨p, L⟩ - (2/η) ∑_a √p_a` at the
-- probabilities `p` of `L`.
private noncomputable def pot (η : ℝ) (L : Fin k → ℝ) : ℝ :=
  -tsallisLam η L - ∑ a, 1 / (η ^ 2 * (L a + tsallisLam η L))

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
    ∑ a, (1 / (η * (L a + tsallisLam η L))) ^ 2 * L a -
        2 / η * ∑ a, 1 / (η * (L a + tsallisLam η L)) = pot η L := by
  have hd := (lam_spec hη L).1
  have hs := (lam_spec hη L).2
  have hterm : ∀ a, (1 / (η * (L a + tsallisLam η L))) ^ 2 * L a -
      2 / η * (1 / (η * (L a + tsallisLam η L))) =
      -tsallisLam η L * (1 / (η * (L a + tsallisLam η L)) ^ 2) -
        1 / (η ^ 2 * (L a + tsallisLam η L)) := fun a => by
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
  have hlam : tsallisLam η (0 : Fin k → ℝ) = √k / η := by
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
  have h1 : 1 / (η ^ 2 * (L i + tsallisLam η L)) ≤ ∑ a, 1 / (η ^ 2 * (L a + tsallisLam η L)) :=
    single_le_sum (f := fun a => 1 / (η ^ 2 * (L a + tsallisLam η L)))
      (fun a _ => by have := hd a; positivity) (mem_univ i)
  have h2 : 0 ≤ (L i + tsallisLam η L) - 2 / η + 1 / (η ^ 2 * (L i + tsallisLam η L)) := by
    have := hd i
    have e : (L i + tsallisLam η L) - 2 / η + 1 / (η ^ 2 * (L i + tsallisLam η L)) =
        (η * (L i + tsallisLam η L) - 1) ^ 2 / (η ^ 2 * (L i + tsallisLam η L)) := by
      field_simp
      ring
    rw [e]
    positivity
  unfold pot
  linarith

-- One round: adding the estimate `y / p_i` to the drawn arm `i` raises the potential by at least
-- `y - η² y² (L i + λ)`.
private theorem pot_step [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) (i : Fin k) {y : ℝ}
    (hy : 0 ≤ y) :
    pot η L + y - η ^ 2 * y ^ 2 * (L i + tsallisLam η L) ≤
      pot η (fun j => L j + if j = i then y / tsallisProb η L j else 0) := by
  set L' : Fin k → ℝ := fun j => L j + if j = i then y / tsallisProb η L j else 0 with hL'
  set lam := tsallisLam η L
  have hd := (lam_spec hη L).1
  have hdi := hd i
  have hp : tsallisProb η L i = 1 / (η * (L i + lam)) ^ 2 := rfl
  have hℓ : y / tsallisProb η L i = y * η ^ 2 * (L i + lam) ^ 2 := by
    rw [hp]
    field_simp
  have hc : ∀ a, 0 < L' a + lam := fun a => by
    have := hd a
    simp only [hL']
    split_ifs with h
    · subst h
      have : 0 ≤ y / tsallisProb η L a := div_nonneg hy (tsallisProb_pos hη L a).le
      linarith
    · simpa using this
  -- the lower bound of the objective at the probabilities of `L'`
  have hlow := le_objective hη hc (s := fun a => 1 / (η * (L' a + tsallisLam η L'))) (by
    have := (lam_spec hη L').2
    simp only [one_div, inv_pow] at this ⊢
    exact this)
  rw [objective_eq hη L'] at hlow
  -- the sum at `L'` differs from the sum at `L` only in the term of `i`
  have hsum : ∑ a, 1 / (η ^ 2 * (L' a + lam)) = ∑ a, 1 / (η ^ 2 * (L a + lam)) +
      (1 / (η ^ 2 * (L i + lam + y * η ^ 2 * (L i + lam) ^ 2)) - 1 / (η ^ 2 * (L i + lam))) := by
    have : ∀ a, 1 / (η ^ 2 * (L' a + lam)) = 1 / (η ^ 2 * (L a + lam)) +
        if a = i then 1 / (η ^ 2 * (L i + lam + y * η ^ 2 * (L i + lam) ^ 2)) -
          1 / (η ^ 2 * (L i + lam)) else 0 := fun a => by
      simp only [hL']
      split_ifs with h
      · subst h
        rw [hℓ, add_sub_cancel]
        congr 2
        ring
      · simp
    rw [sum_congr rfl fun a _ => this a, sum_add_distrib, sum_ite_eq']
    simp
  -- the gain of the round
  have hgain : y - η ^ 2 * y ^ 2 * (L i + lam) ≤
      1 / (η ^ 2 * (L i + lam)) - 1 / (η ^ 2 * (L i + lam + y * η ^ 2 * (L i + lam) ^ 2)) := by
    have e : 1 / (η ^ 2 * (L i + lam)) -
        1 / (η ^ 2 * (L i + lam + y * η ^ 2 * (L i + lam) ^ 2)) -
          (y - η ^ 2 * y ^ 2 * (L i + lam)) =
        y * (y * η ^ 2 * (L i + lam)) ^ 2 / (1 + y * η ^ 2 * (L i + lam)) := by
      have h0 : 0 < L i + lam := hdi
      have : 0 < 1 + y * η ^ 2 * (L i + lam) := by positivity
      have : L i + lam + y * η ^ 2 * (L i + lam) ^ 2 =
          (L i + lam) * (1 + y * η ^ 2 * (L i + lam)) := by ring
      rw [this]
      field_simp
      ring
    have : 0 ≤ y * (y * η ^ 2 * (L i + lam)) ^ 2 / (1 + y * η ^ 2 * (L i + lam)) := by
      positivity
    linarith
  rw [show pot η L = -lam - ∑ a, 1 / (η ^ 2 * (L a + lam)) from rfl]
  linarith

/-! ### The probabilities -/

/-- **The probabilities of follow the regularized leader with the Tsallis entropy have a closed
form.** Let $k \ge 1$, $\eta > 0$ and $L = (L_1, \dots, L_k) \in \mathbb{R}^k$. Then:

1. there is exactly one real number $\lambda$ such that $L_a + \lambda > 0$ for every $a$ and
   $\sum_{a=1}^k \bigl(\eta (L_a + \lambda)\bigr)^{-2} = 1$;
2. the numbers $p_a = \bigl(\eta (L_a + \lambda)\bigr)^{-2}$ are positive with sum $1$;
3. they minimize $\sum_a q_a L_a - \frac{2}{\eta} \sum_a \sqrt{q_a}$ over the probability vectors
   $q \in \mathbb{R}^k$, those with $q_a \ge 0$ for every $a$ and $\sum_a q_a = 1$.

Source: [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms* (Exercise 28.15 (a), p.
348)][lattimore2020bandit] (read: Sections 28.1 to 28.3 and Exercise 28.15). There the algorithm
chooses $P_t = \operatorname{argmin}_p\, \eta \sum_{s<t} \langle p, \hat Y_s \rangle + F(p)$ with
$F(p) = -2 \sum_i \sqrt{p_i}$, and the exercise asks to show
$P_{ti} = (\lambda + \sum_{s<t} \hat Y_{si})^{-2}$; with the learning rate $\eta$ written out, this
is $(\lambda + \eta \sum_{s<t} \hat Y_{si})^{-2}$, which is the form above for
$L = \sum_{s<t} \hat Y_s$. Derived here: the proof. -/
theorem tsallisProb_spec [NeZero k] {η : ℝ} (hη : 0 < η) (L : Fin k → ℝ) :
    (∀ c, ((∀ a, 0 < L a + c) ∧ ∑ a, 1 / (η * (L a + c)) ^ 2 = 1) ↔ c = tsallisLam η L) ∧
    (∀ a, 0 < tsallisProb η L a) ∧ ∑ a, tsallisProb η L a = 1 ∧
    ∀ q : Fin k → ℝ, (∀ a, 0 ≤ q a) → ∑ a, q a = 1 →
      ∑ a, tsallisProb η L a * L a - 2 / η * ∑ a, √(tsallisProb η L a) ≤
        ∑ a, q a * L a - 2 / η * ∑ a, √(q a) := by
  have hd := (lam_spec hη L).1
  refine ⟨fun c => ⟨fun ⟨hc, h⟩ => eq_of_lam hη hc h (lam_spec hη L).1 (lam_spec hη L).2,
    fun h => h ▸ lam_spec hη L⟩, tsallisProb_pos hη L, sum_tsallisProb hη L, fun q hq hq1 => ?_⟩
  have hsqrt : ∀ a, √(tsallisProb η L a) = 1 / (η * (L a + tsallisLam η L)) := fun a => by
    have := mul_pos hη (hd a)
    rw [tsallisProb, ← one_div_pow, Real.sqrt_sq (by positivity)]
  have hprob : ∀ a, tsallisProb η L a = (1 / (η * (L a + tsallisLam η L))) ^ 2 := fun a => by
    rw [tsallisProb, one_div_pow]
  simp only [hsqrt]
  simp only [hprob]
  rw [objective_eq hη L]
  have := le_objective hη hd (s := fun a => √(q a)) (by
    simp only [Real.sq_sqrt (hq _)]
    exact hq1)
  simp only [Real.sq_sqrt (hq _)] at this
  exact this

/-! ### The policy -/

-- The cumulative estimated losses after a history `h` of `t` rounds: the estimate of round `s`
-- adds `(1 - r_s) / p_s(a_s)` to the arm `a_s` chosen, where `r_s` is the reward observed and
-- `p_s` the probabilities of round `s`.
@[nolint docBlame]
noncomputable def tsallisEst (η : ℝ) : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ
  | 0, _ => 0
  | t + 1, h => fun a ↦ tsallisEst η t (Fin.init h) a +
      if a = (h (Fin.last t)).1 then
        (1 - (h (Fin.last t)).2) / tsallisProb η (tsallisEst η t (Fin.init h)) a
      else 0

-- The policy: for `η > 0`, at a history `h` of `t` rounds it draws the arm `a` with probability
-- `tsallisProb η (tsallisEst η t h) a`; for `η ≤ 0` it plays the arm `0`.
@[nolint docBlame]
noncomputable def tsallisInf [NeZero k] (η : ℝ) : Policy k := fun t h ↦
  if hη : 0 < η then
    PMF.ofFintype (fun a ↦ ENNReal.ofReal (tsallisProb η (tsallisEst η t h) a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ ((tsallisProb_spec hη _).2.1 a).le,
        (tsallisProb_spec hη _).2.2.1, ENNReal.ofReal_one])
  else PMF.pure ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩

-- For `η > 0`, the mean of `f` under the law of the policy is `∑_a p_a f(a)`.
private theorem expect_tsallisInf [NeZero k] {η : ℝ} (hη : 0 < η) (t : ℕ)
    (h : Fin t → Fin k × ℝ) (f : Fin k → ℝ) :
    (tsallisInf η t h).expect f = ∑ a, tsallisProb η (tsallisEst η t h) a * f a := by
  rw [PMF.expect_eq_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [tsallisInf, hη, ↓reduceDIte, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal (tsallisProb_pos hη _ a).le]

-- The estimates after one more round.
private theorem tsallisEst_snoc (η : ℝ) {t : ℕ} (h : Fin t → Fin k × ℝ) (q : Fin k × ℝ) :
    tsallisEst η (t + 1) (Fin.snoc h q) = fun a ↦ tsallisEst η t h a +
      if a = q.1 then (1 - q.2) / tsallisProb η (tsallisEst η t h) a else 0 := by
  simp only [tsallisEst, Fin.init_snoc, Fin.snoc_last]

-- Unbiasedness: under the action law of the policy, the total estimated loss of an arm `i` has
-- expectation `∑_t (1 - x_{t,i})`.
private theorem expect_tsallisEst [NeZero k] {η : ℝ} (hη : 0 < η) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ) (i : Fin k),
      (actionLaw (tsallisInf η) x).expect (fun a ↦ tsallisEst η n (history x a) i) =
        ∑ t, (1 - x t i)
  | 0, x, i => by simp [tsallisEst, PMF.expect_const]
  | n + 1, x, i => by
    rw [expect_actionLaw_succ]
    have inner : ∀ a' : Fin n → Fin k,
        (tsallisInf η n (history (Fin.init x) a')).expect
            (fun j ↦ tsallisEst η (n + 1) (history x (Fin.snoc a' j)) i) =
          tsallisEst η n (history (Fin.init x) a') i + (1 - x (Fin.last n) i) := by
      intro a'
      have hp := tsallisProb_pos hη (tsallisEst η n (history (Fin.init x) a')) i
      rw [expect_tsallisInf hη]
      simp_rw [history_snoc, tsallisEst_snoc]
      simp only [mul_add, sum_add_distrib, ← sum_mul, sum_tsallisProb hη, one_mul]
      rw [sum_eq_single i (fun b _ hb ↦ by rw [ite_eq_right (Ne.symm hb), mul_zero])
        (fun h ↦ absurd (mem_univ i) h), ite_eq_left rfl, mul_div_cancel₀ _ hp.ne']
    simp_rw [inner]
    rw [show (fun a' : Fin n → Fin k ↦ tsallisEst η n (history (Fin.init x) a') i +
        (1 - x (Fin.last n) i)) = (fun a' ↦ tsallisEst η n (history (Fin.init x) a') i) +
          fun _ ↦ (1 - x (Fin.last n) i) from rfl, PMF.expect_add, PMF.expect_const,
      expect_tsallisEst hη (Fin.init x) i, Fin.sum_univ_castSucc]
    rfl

/-! ### The second-order terms -/

-- Along the arms `a` on the table `x`, the sum over the rounds `t` of `η² y_t² d_t`, where `y_t`
-- is the loss `1 - x_{t,a_t}` of the arm played and `d_t = L_t(a_t) + λ(L_t)` for the cumulative
-- estimated losses `L_t` of the earlier rounds.
private noncomputable def secondSum (η : ℝ) :
    {n : ℕ} → (Fin n → Fin k → ℝ) → (Fin n → Fin k) → ℝ
  | 0, _, _ => 0
  | n + 1, x, a => secondSum η (Fin.init x) (Fin.init a) +
      η ^ 2 * (1 - x (Fin.last n) (a (Fin.last n))) ^ 2 *
        (tsallisEst η n (history (Fin.init x) (Fin.init a)) (a (Fin.last n)) +
          tsallisLam η (tsallisEst η n (history (Fin.init x) (Fin.init a))))

-- One round of the second-order terms: their mean is at most `η √k max_j y_j²`.
private theorem sum_mul_second_le [NeZero k] {η : ℝ} (hη : 0 < η) (L y : Fin k → ℝ) {M : ℝ}
    (hM : ∀ j, y j ^ 2 ≤ M) :
    ∑ j, tsallisProb η L j * (η ^ 2 * y j ^ 2 * (L j + tsallisLam η L)) ≤ η * √k * M := by
  have hd := (lam_spec hη L).1
  have hM0 : 0 ≤ M := (sq_nonneg _).trans (hM (Classical.arbitrary (Fin k)))
  have hterm : ∀ j, tsallisProb η L j * (η ^ 2 * y j ^ 2 * (L j + tsallisLam η L)) ≤
      M * η * (1 / (η * (L j + tsallisLam η L))) := fun j ↦ by
    have := hd j
    have e : tsallisProb η L j * (η ^ 2 * y j ^ 2 * (L j + tsallisLam η L)) =
        y j ^ 2 * η * (1 / (η * (L j + tsallisLam η L))) := by
      rw [tsallisProb]
      field_simp
    rw [e]
    have : 0 ≤ η * (1 / (η * (L j + tsallisLam η L))) := by positivity
    nlinarith [hM j]
  -- `∑_j 1 / (η d_j) ≤ √k` by the Cauchy–Schwarz inequality
  have hcs : ∑ j, 1 / (η * (L j + tsallisLam η L)) ≤ √k := by
    have h1 := sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1 : ℝ))
      (fun j ↦ 1 / (η * (L j + tsallisLam η L)))
    have h2 : ∑ j, (1 / (η * (L j + tsallisLam η L))) ^ 2 = 1 := by
      simpa only [one_div_pow] using (lam_spec hη L).2
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      h2] at h1
    exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
  calc ∑ j, tsallisProb η L j * (η ^ 2 * y j ^ 2 * (L j + tsallisLam η L))
      ≤ ∑ j, M * η * (1 / (η * (L j + tsallisLam η L))) := sum_le_sum fun j _ ↦ hterm j
    _ = M * η * ∑ j, 1 / (η * (L j + tsallisLam η L)) := by rw [mul_sum]
    _ ≤ M * η * √k := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = η * √k * M := by ring

-- The second-order terms have mean at most `η √k ∑_t max_j (1 - x_{t,j})²`.
private theorem expect_secondSum_le [NeZero k] {η : ℝ} (hη : 0 < η) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ),
      (actionLaw (tsallisInf η) x).expect (fun a ↦ secondSum η x a) ≤
        η * √k * ∑ t, univ.sup' univ_nonempty fun j ↦ (1 - x t j) ^ 2
  | 0, x => by simp [secondSum, PMF.expect_const]
  | n + 1, x => by
    rw [expect_actionLaw_succ]
    set M := univ.sup' univ_nonempty fun j ↦ (1 - x (Fin.last n) j) ^ 2
    have inner : ∀ a' : Fin n → Fin k,
        (tsallisInf η n (history (Fin.init x) a')).expect
            (fun j ↦ secondSum η x (Fin.snoc a' j)) ≤
          secondSum η (Fin.init x) a' + η * √k * M := by
      intro a'
      rw [expect_tsallisInf hη]
      set L := tsallisEst η n (history (Fin.init x) a')
      set g : Fin k → ℝ := fun j ↦ η ^ 2 * (1 - x (Fin.last n) j) ^ 2 * (L j + tsallisLam η L)
        with hg
      have hsnoc : ∀ j, secondSum η x (Fin.snoc a' j : Fin (n + 1) → Fin k) =
          secondSum η (Fin.init x) a' + g j := fun j ↦ by
        simp only [secondSum, Fin.init_snoc, Fin.snoc_last, hg, L]
      simp_rw [hsnoc, mul_add, sum_add_distrib, ← sum_mul, sum_tsallisProb hη, one_mul]
      gcongr
      exact sum_mul_second_le hη L (fun j ↦ 1 - x (Fin.last n) j) (M := M) fun j ↦
        le_sup' (fun j ↦ (1 - x (Fin.last n) j) ^ 2) (mem_univ j)
    have hE := PMF.expect_le_expect (p := actionLaw (tsallisInf η) (Fin.init x)) inner
    rw [show (fun a' : Fin n → Fin k ↦ secondSum η (Fin.init x) a' + η * √k * M) =
        (fun a' ↦ secondSum η (Fin.init x) a') + fun _ ↦ η * √k * M from rfl, PMF.expect_add,
      PMF.expect_const] at hE
    have ih := expect_secondSum_le hη (Fin.init x)
    rw [Fin.sum_univ_castSucc, mul_add]
    exact hE.trans (add_le_add ih le_rfl)

/-! ### The bound along each arm sequence -/

-- The estimates along the arms `a` on the table `x`, after one more round.
private theorem tsallisEst_history_succ (η : ℝ) {n : ℕ} (x : Fin (n + 1) → Fin k → ℝ)
    (a : Fin (n + 1) → Fin k) :
    tsallisEst η (n + 1) (history x a) = fun j ↦
      tsallisEst η n (history (Fin.init x) (Fin.init a)) j +
        if j = a (Fin.last n) then
          (1 - x (Fin.last n) (a (Fin.last n))) /
            tsallisProb η (tsallisEst η n (history (Fin.init x) (Fin.init a))) j
        else 0 := rfl

-- Along every arm sequence, the potential grows at least by the losses of the arms played, minus
-- the second-order terms.
private theorem pot_ge [NeZero k] {η : ℝ} (hη : 0 < η) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ), (∀ t j, x t j ≤ 1) → ∀ a : Fin n → Fin k,
      pot η (0 : Fin k → ℝ) + ∑ t, (1 - x t (a t)) - secondSum η x a ≤
        pot η (tsallisEst η n (history x a))
  | 0, x, _, a => by simp [secondSum, tsallisEst]
  | n + 1, x, hx, a => by
    have ih := pot_ge hη (Fin.init x) (fun t j ↦ hx _ j) (Fin.init a)
    have hstep := pot_step hη (tsallisEst η n (history (Fin.init x) (Fin.init a)))
      (a (Fin.last n)) (y := 1 - x (Fin.last n) (a (Fin.last n)))
      (by linarith [hx (Fin.last n) (a (Fin.last n))])
    rw [tsallisEst_history_succ, Fin.sum_univ_castSucc]
    simp only [secondSum]
    have e : ∑ t : Fin n, (1 - x t.castSucc (a t.castSucc)) =
        ∑ t, (1 - Fin.init x t (Fin.init a t)) := rfl
    rw [e]
    linarith

/-! ### The regret -/

/-- **Follow the regularized leader with the Tsallis entropy has regret at most $\sqrt{8kn}$ in
adversarial bandits.** Let $k \ge 1$ be a number of arms, $n$ a horizon and
$x = (x_{t,i}) \in \mathbb{R}^{n \times k}$ the reward table of an oblivious adversarial bandit,
with the losses $y_{t,i} = 1 - x_{t,i}$. For $\eta > 0$, the policy plays as follows: in round $t$,
after the arms $a_s$ and the rewards $r_s$ of the rounds $s < t$, it draws arm $j$ with probability
$p_t(j) = \bigl(\eta (L_t(j) + \lambda_t)\bigr)^{-2}$, where
$$L_t(j) = \sum_{s < t} \frac{\mathbb{1}[a_s = j]\,(1 - r_s)}{p_s(j)}$$
is the estimated cumulative loss of arm $j$ and $\lambda_t$ is the unique number with
$L_t(j) + \lambda_t > 0$ for every $j$ and $\sum_j p_t(j) = 1$; the vector $p_t$ minimizes
$\sum_j p(j) L_t(j) - \frac{2}{\eta} \sum_j \sqrt{p(j)}$ over the probability vectors $p$. This
defines $p_t$ by recursion on $t$, and every $p_t(j)$ is positive. Let
$R_n = \max_i \sum_t x_{t,i} - \mathbb{E}\bigl[\sum_t x_{t,A_t}\bigr]$ be its regret, where
$A_1, \dots, A_n$ are the arms it draws when it plays on $x$. Then:

1. if $x_{t,i} \le 1$ for all $t$ and $i$, then
   $R_n \le \frac{2\sqrt k - 2}{\eta} + \eta \sqrt k \sum_t \max_i (1 - x_{t,i})^2$;
2. if $x_{t,i} \in [0, 1]$ for all $t$ and $i$, then
   $R_n \le \frac{2\sqrt k - 2}{\eta} + \eta n \sqrt k$;
3. if $x_{t,i} \in [0, 1]$ for all $t$ and $i$, $n \ge 1$ and $\eta = \sqrt{2/n}$, then
   $R_n \le (2\sqrt k - 1)\sqrt{2n} \le \sqrt{8kn}$.

Source: [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms* (Exercise 28.15 (e), p. 348, and
Theorem 28.10, p. 336)][lattimore2020bandit] (read: Sections 28.1 to 28.3 and Exercise 28.15): the
exercise asks to prove $R_n \le \sqrt{8kn}$ for this algorithm with losses in $[0, 1]$, leaving the
learning rate open, and Theorem 28.10 bounds the regret of follow the regularized leader with bandit
feedback. The note after the exercise calls the algorithm the implicitly normalized forecaster,
introduced by Audibert and Bubeck: Theorem 4 (p. 3) of [J.-Y. Audibert and S. Bubeck, *Minimax
policies for adversarial and stochastic bandits*][audibert2009minimax] (read: Sections 1 and 2)
bounds the regret of a version that estimates the rewards instead of the losses by
$\frac{37}{1 - 1/q} \sqrt{q n k}$ for $q > 1$, and Theorem 11 (p. 2798) of [J.-Y. Audibert and S.
Bubeck, *Regret bounds and minimax policies under partial monitoring*][audibert2010regret] (read:
Sections 1 to 3 and Section 5.2.1) gives $8\sqrt{nk}$ for such a version that also mixes in uniform
exploration. [J. Zimmert and Y. Seldin, *Tsallis-INF: an optimal algorithm for stochastic and
adversarial bandits* (Theorem 1, p. 9)][zimmert2021tsallis] (read: Sections 3 and 4.1) give
$4\sqrt{kn} + 1$ for the same estimates with the regularizer $-\frac{4}{\eta_t} \sum_j \sqrt{p(j)}$
and $\eta_t = 2/\sqrt t$, changing with the round. Derived here: the proof, through the minimum of
$\sum_j q(j) L_t(j) - \frac{2}{\eta} \sum_j \sqrt{q(j)}$ as a potential, the bound of item 1 for
rewards bounded above only, and the constant $(2\sqrt k - 1)\sqrt{2n}$ of item 3. -/
theorem regret_tsallisInf_le [NeZero k] {n : ℕ} (x : Fin n → Fin k → ℝ) :
    ((∀ t i, x t i ≤ 1) → ∀ η, 0 < η → regret (tsallisInf η) x ≤
        (2 * √k - 2) / η + η * √k * ∑ t, univ.sup' univ_nonempty fun i ↦ (1 - x t i) ^ 2) ∧
    ((∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) → ∀ η, 0 < η →
      regret (tsallisInf η) x ≤ (2 * √k - 2) / η + η * n * √k) ∧
    ((∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) → 1 ≤ n →
      regret (tsallisInf (√(2 / n))) x ≤ (2 * √k - 1) * √(2 * n) ∧
        (2 * √k - 1) * √(2 * n) ≤ √(8 * k * n)) := by
  have h1 : (∀ t i, x t i ≤ 1) → ∀ η, 0 < η → regret (tsallisInf η) x ≤
      (2 * √k - 2) / η + η * √k * ∑ t, univ.sup' univ_nonempty fun i ↦ (1 - x t i) ^ 2 := by
    intro hx η hη
    obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i ↦ ∑ t, (1 - x t i))
    have hpath : ∀ a : Fin n → Fin k, ∑ t, (1 - x t (a t)) ≤
        (tsallisEst η n (history x a) i + secondSum η x a) + (2 * √k - 2) / η := fun a ↦ by
      have h1 := pot_ge hη x hx a
      have h2 := pot_le hη (tsallisEst η n (history x a)) i
      rw [pot_zero hη] at h1
      have e : (2 * √k - 2) / η = 2 * √k / η - 2 / η := by ring
      rw [e]
      have e' : -2 * √k / η = -(2 * √k / η) := by ring
      linarith
    have hE := PMF.expect_le_expect (p := actionLaw (tsallisInf η) x) hpath
    rw [show (fun a : Fin n → Fin k ↦ (tsallisEst η n (history x a) i + secondSum η x a) +
        (2 * √k - 2) / η) = ((fun a ↦ tsallisEst η n (history x a) i) +
          fun a ↦ secondSum η x a) + fun _ ↦ (2 * √k - 2) / η from rfl, PMF.expect_add,
      PMF.expect_add, PMF.expect_const, expect_tsallisEst hη] at hE
    have h2 := expect_secondSum_le hη x
    rw [regret_eq_expect_sub_inf', hi]
    linarith
  have h2 : (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) → ∀ η, 0 < η →
      regret (tsallisInf η) x ≤ (2 * √k - 2) / η + η * n * √k := by
    intro hx η hη
    have hM : ∑ t, univ.sup' univ_nonempty (fun i ↦ (1 - x t i) ^ 2) ≤ (n : ℝ) := by
      calc ∑ t, univ.sup' univ_nonempty (fun i ↦ (1 - x t i) ^ 2) ≤ ∑ _t : Fin n, (1 : ℝ) :=
            sum_le_sum fun t _ ↦ sup'_le _ _ fun i _ ↦ by nlinarith [(hx t i).1, (hx t i).2]
        _ = n := by simp
    have := h1 (fun t i ↦ (hx t i).2) η hη
    have hk : 0 ≤ η * √k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hM hk]
  refine ⟨h1, h2, fun hx hn ↦ ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.one_le
  set r := √(2 * n) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrr : r ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have hη : √(2 / n) = r / n := by
    rw [show (2 : ℝ) / n = (r / n) ^ 2 by rw [div_pow, hrr]; field_simp]
    exact Real.sqrt_sq (by positivity)
  have hb := h2 hx (√(2 / n)) (Real.sqrt_pos.2 (by positivity))
  rw [hη] at hb
  have e : (2 * √k - 2) / (r / n) + r / n * n * √k = (2 * √k - 1) * r := by
    field_simp
    linear_combination (1 - √k) * hrr
  refine ⟨by rw [hη]; exact hb.trans e.le, ?_⟩
  have hs : √(8 * k * n) = 2 * √k * r := by
    rw [hr, show (8 : ℝ) * k * n = 2 ^ 2 * k * (2 * n) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hs]
  nlinarith

end Cslib.MachineLearning.Bandit.Adversarial
