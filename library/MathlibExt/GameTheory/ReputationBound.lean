/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecificLimits.DiscountedSum
public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Reputation against short-run players who learn

A long-run player 1 meets a new short-run player 2 in every period. With prior probability
$\mu^* > 0$ player 1 is a commitment type who plays the action $a^*$ in every period; otherwise
player 1 is a normal type who follows a behavior strategy $\sigma$, a map from histories (lists of
past action pairs, newest first) to laws of actions. Each short-run player predicts player 1's
action by Bayes' rule and responds to that prediction. Along the history in which player 1 plays
$a^*$ in every period, the posterior on the commitment type is
$\mu_t = \mu^* / (\mu^* + (1 - \mu^*) N_t)$, where $N_t$ is the probability that the normal type
plays $a^*$ in each of the first $t$ periods, and the prediction gives $a^*$ the probability
$p_t = \mu_t + (1 - \mu_t)\,\sigma(h_t)(a^*)$.

* `commitHistory`, `normalMass`, `commitPosterior`, `commitProb`, `prediction`: the history, the
  probability $N_t$, the posterior $\mu_t$, the predicted probability $p_t$ of $a^*$ and the whole
  predicted law of player 1's action.
* `card_filter_commitProb_le`: for $0 < \mu^* \le 1$, $0 < \bar\pi < 1$, every behavior strategy of
  the normal type, every play of the short-run players and every horizon, at most
  $\lfloor \ln \mu^* / \ln \bar\pi \rfloor$ periods have $p_t \le \bar\pi$.
* `exists_card_filter_commitProb_eq`: for the same parameters and two distinct actions of player
  1, some behavior strategy of the normal type gives exactly
  $\lfloor \ln \mu^* / \ln \bar\pi \rfloor$ such periods within every horizon at least that long,
  whatever the short-run players do.
* `le_discountedValue`: for the same parameters, finitely many actions of both players, a discount
  factor $0 \le \delta < 1$, a payoff of player 1 at least $m$ whenever player 1 plays $a^*$, and
  a stage game in which every best response to a prediction giving $a^*$ more than $\bar\pi$ pays
  player 1 at least $v$ against $a^*$: if every short-run player best-responds to its prediction,
  the normalized discounted payoff of playing $a^*$ in every period is at least
  $(1 - \delta^k) m + \delta^k v$ with $k = \lfloor \ln \mu^* / \ln \bar\pi \rfloor$, whatever
  the behavior strategy of the normal type.

**Reading.** Each period in which the short-run player doubts $a^*$ multiplies the posterior on the
commitment type by at least $1/\bar\pi$, and the posterior stays at most $1$; so a player who can be
mistaken for a committed one loses at most a bounded number of periods to doubt, and for $\delta$
close to $1$ the bound $(1 - \delta^k) m + \delta^k v$ is close to $v$.

## References

* D. Fudenberg and D. K. Levine, *Reputation and equilibrium selection in games with a patient
  player*, Econometrica 57 (1989).
* G. J. Mailath and L. Samuelson, *Repeated Games and Reputations*, Oxford University Press (2006),
  for the product-choice game of the tests.
* D. M. Kreps and R. Wilson, *Reputation and imperfect information*, and P. Milgrom and J. Roberts,
  *Predation, reputation, and entry deterrence*, Journal of Economic Theory 27 (1982), on
  reputation in the chain-store game.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ReputationBound

open Finset MathlibExt.DiscountedSum

variable {A₁ A₂ : Type*}

/-- **History of the commitment action.** The history of the first $t$ periods when player 1
plays $a$ in every period and the short-run player of period $s$ plays $b(s)$, newest first.

Source: in substance D. Fudenberg and D. K. Levine, *Reputation and equilibrium selection in games
with a patient player*, Econometrica 57 (1989). -/
def commitHistory (a : A₁) (b : ℕ → A₂) : ℕ → List (A₁ × A₂)
  | 0 => []
  | t + 1 => (a, b t) :: commitHistory a b t

/-- **Probability that the normal type plays the commitment action so far.** For the behavior
strategy $\sigma$ of the normal type, $N_t = \prod_{s < t} \sigma(h_s)(a)$ along the history in
which player 1 plays $a$ in every period.

Source: in substance D. Fudenberg and D. K. Levine, *Reputation and equilibrium selection in games
with a patient player*, Econometrica 57 (1989). -/
noncomputable def normalMass (σ : List (A₁ × A₂) → PMF A₁) (a : A₁) (b : ℕ → A₂) (t : ℕ) : ℝ :=
  ∏ s ∈ range t, (σ (commitHistory a b s) a).toReal

/-- **Posterior on the commitment type.** By Bayes' rule, after $t$ periods in which player 1 plays
$a$, the probability of the commitment type is $\mu_t = \mu / (\mu + (1 - \mu) N_t)$, where $\mu$ is
the prior probability and $N_t$ the probability that the normal type plays $a$ in each of these
periods. The formula is taken for every real $\mu$, with $x/0 = 0$; for $0 < \mu \le 1$ its
denominator is positive.

Source: in substance D. Fudenberg and D. K. Levine, *Reputation and equilibrium selection in games
with a patient player*, Econometrica 57 (1989). -/
noncomputable def commitPosterior (μ : ℝ) (σ : List (A₁ × A₂) → PMF A₁) (a : A₁) (b : ℕ → A₂)
    (t : ℕ) : ℝ :=
  μ / (μ + (1 - μ) * normalMass σ a b t)

/-- **Predicted probability of the commitment action.** In period $t$ of the history in which player
1 plays $a$ in every period, the short-run player predicts $a$ with probability
$p_t = \mu_t + (1 - \mu_t)\,\sigma(h_t)(a)$, where $\mu_t$ is the posterior on the commitment type
for the prior $\mu$. For $0 < \mu \le 1$ it is a probability; for other real $\mu$ it is the value
of this formula.

Source: in substance D. Fudenberg and D. K. Levine, *Reputation and equilibrium selection in games
with a patient player*, Econometrica 57 (1989). -/
noncomputable def commitProb (μ : ℝ) (σ : List (A₁ × A₂) → PMF A₁) (a : A₁) (b : ℕ → A₂)
    (t : ℕ) : ℝ :=
  commitPosterior μ σ a b t + (1 - commitPosterior μ σ a b t) * (σ (commitHistory a b t) a).toReal

/-- **Prediction of player 1's action.** In period $t$ of the history in which player 1 plays $a$ in
every period, the short-run player predicts the action $x$ with probability
$\mu_t \mathbf 1_{x = a} + (1 - \mu_t)\,\sigma(h_t)(x)$, where $\mu_t$ is the posterior on the
commitment type for the prior $\mu$. For $0 < \mu \le 1$ these values are a probability law on the
actions; for other real $\mu$ they are the values of this formula.

Source: in substance D. Fudenberg and D. K. Levine, *Reputation and equilibrium selection in games
with a patient player*, Econometrica 57 (1989). -/
noncomputable def prediction [DecidableEq A₁] (μ : ℝ) (σ : List (A₁ × A₂) → PMF A₁) (a : A₁)
    (b : ℕ → A₂) (t : ℕ) (x : A₁) : ℝ :=
  commitPosterior μ σ a b t * (if x = a then 1 else 0) +
    (1 - commitPosterior μ σ a b t) * (σ (commitHistory a b t) x).toReal

section Basic

variable {μ : ℝ} {σ : List (A₁ × A₂) → PMF A₁} {a : A₁} {b : ℕ → A₂}

-- The probability that the normal type plays `a` in every period so far lies in `[0, 1]`.
private theorem normalMass_mem (t : ℕ) : 0 ≤ normalMass σ a b t ∧ normalMass σ a b t ≤ 1 :=
  ⟨prod_nonneg fun _ _ => ENNReal.toReal_nonneg,
    prod_le_one₀ (fun _ _ => ENNReal.toReal_nonneg) fun s _ =>
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)⟩

-- The probability of a single action lies in `[0, 1]`.
private theorem toReal_mem (p : PMF A₁) (x : A₁) : 0 ≤ (p x).toReal ∧ (p x).toReal ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one x)⟩

-- The denominator of the posterior is at least the prior.
private theorem le_denom (hμ1 : μ ≤ 1) (t : ℕ) :
    μ ≤ μ + (1 - μ) * normalMass σ a b t :=
  le_add_of_nonneg_right (mul_nonneg (by linarith) (normalMass_mem t).1)

-- The posterior lies in `(0, 1]`.
private theorem commitPosterior_mem (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (t : ℕ) :
    0 < commitPosterior μ σ a b t ∧ commitPosterior μ σ a b t ≤ 1 := by
  have hd := le_denom (σ := σ) (a := a) (b := b) hμ1 t
  refine ⟨div_pos hμ0 (by linarith), ?_⟩
  rw [commitPosterior, div_le_one (by linarith)]
  exact hd

-- The predicted probability of `a` lies in `(0, 1]`.
private theorem commitProb_mem (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (t : ℕ) :
    0 < commitProb μ σ a b t ∧ commitProb μ σ a b t ≤ 1 := by
  obtain ⟨h1, h2⟩ := commitPosterior_mem (σ := σ) (a := a) (b := b) hμ0 hμ1 t
  obtain ⟨h3, h4⟩ := toReal_mem (σ (commitHistory a b t)) a
  refine ⟨?_, ?_⟩ <;> simp only [commitProb] <;> nlinarith

-- The predicted probabilities of `a` multiply to the probability of the observed actions.
private theorem prod_commitProb (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (T : ℕ) :
    ∏ t ∈ range T, commitProb μ σ a b t = μ + (1 - μ) * normalMass σ a b T := by
  induction T with
  | zero => simp [normalMass]
  | succ T ih =>
    rw [prod_range_succ, ih]
    have hd := le_denom (σ := σ) (a := a) (b := b) hμ1 T
    have hne : μ + (1 - μ) * normalMass σ a b T ≠ 0 := by linarith
    simp only [commitProb, commitPosterior, normalMass, prod_range_succ]
    simp only [normalMass] at hne
    field_simp
    ring

end Basic

/-- **At most $\lfloor \ln \mu / \ln \bar\pi \rfloor$ periods of doubt.** For a prior probability
$0 < \mu \le 1$ of the commitment type and a threshold $0 < \bar\pi < 1$, for every behavior
strategy of the normal type, every play $b$ of the short-run players and every horizon $T$, at most
$\lfloor \ln \mu / \ln \bar\pi \rfloor$ periods $t < T$ of the history in which player 1 plays $a$
in every period have predicted probability $p_t \le \bar\pi$ of $a$.

Source: in substance D. Fudenberg and D. K. Levine, *Reputation and equilibrium selection in games
with a patient player*, Econometrica 57 (1989); the proof is derived here. -/
theorem card_filter_commitProb_le {μ π : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hπ0 : 0 < π)
    (hπ1 : π < 1) (σ : List (A₁ × A₂) → PMF A₁) (a : A₁) (b : ℕ → A₂) (T : ℕ) :
    #{t ∈ range T | commitProb μ σ a b t ≤ π} ≤ ⌊Real.log μ / Real.log π⌋₊ := by
  set B := {t ∈ range T | commitProb μ σ a b t ≤ π}
  have hprod := prod_commitProb (σ := σ) (a := a) (b := b) hμ0 hμ1 T
  have hle : μ ≤ π ^ #B := by
    have h1 : μ ≤ ∏ t ∈ range T, commitProb μ σ a b t := by
      rw [hprod]; exact le_denom hμ1 T
    refine h1.trans ?_
    rw [← prod_filter_mul_prod_filter_not (range T) (fun t => commitProb μ σ a b t ≤ π)]
    calc (∏ t ∈ B, commitProb μ σ a b t) *
          ∏ t ∈ {t ∈ range T | ¬ commitProb μ σ a b t ≤ π}, commitProb μ σ a b t
        ≤ (∏ _t ∈ B, π) * 1 := by
          refine mul_le_mul ?_ ?_ ?_ ?_
          · exact prod_le_prod₀ (fun t _ => (commitProb_mem hμ0 hμ1 t).1.le)
              fun t ht => (mem_filter.1 ht).2
          · exact prod_le_one₀ (fun t _ => (commitProb_mem hμ0 hμ1 t).1.le)
              fun t _ => (commitProb_mem hμ0 hμ1 t).2
          · exact prod_nonneg fun t _ => (commitProb_mem hμ0 hμ1 t).1.le
          · exact prod_nonneg fun _ _ => hπ0.le
      _ = π ^ #B := by rw [prod_const, mul_one]
  have hlogπ : Real.log π < 0 := Real.log_neg hπ0 hπ1
  have hlog : Real.log μ ≤ #B * Real.log π := by
    rw [← Real.log_pow]
    exact Real.log_le_log hμ0 hle
  refine Nat.le_floor ?_
  rw [le_div_iff_of_neg hlogπ]
  exact hlog

/-! ### The bound is attained -/

-- The mixture of `a` with probability `q` and `a'` with probability `1 - q`, for `q` in `[0, 1]`.
private noncomputable def twoPoint (a a' : A₁) (q : Set.Icc (0 : ℝ) 1) : PMF A₁ :=
  (PMF.ofFintype (fun x : Bool => cond x (ENNReal.ofReal q) (ENNReal.ofReal (1 - q))) (by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
      ← ENNReal.ofReal_add q.2.1 (by linarith [q.2.2]), add_sub_cancel,
      ENNReal.ofReal_one])).map fun x => cond x a a'

-- The mixture gives `a` the probability `q`.
private theorem twoPoint_apply {a a' : A₁} (ha : a' ≠ a) (q : Set.Icc (0 : ℝ) 1) :
    (twoPoint a a' q a).toReal = q := by
  rw [twoPoint, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, PMF.ofFintype_apply, ↓reduceIte, Ne.symm ha, add_zero]
  exact ENNReal.toReal_ofReal q.2.1

-- The history after `t` periods has `t` entries.
private theorem length_commitHistory (a : A₁) (b : ℕ → A₂) (t : ℕ) :
    (commitHistory a b t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [commitHistory, ih]

/-- **The number of periods of doubt is attained.** For a prior probability $0 < \mu \le 1$, a
threshold $0 < \bar\pi < 1$ and two actions $a' \ne a$ of player 1, some behavior strategy of the
normal type gives, along the history in which player 1 plays $a$ in every period and for every play
$b$ of the short-run players, exactly $\lfloor \ln \mu / \ln \bar\pi \rfloor$ periods with
$p_t \le \bar\pi$ within every horizon $T \ge \lfloor \ln \mu / \ln \bar\pi \rfloor$. The proof
takes the strategy that plays $a$ with probability $(\bar\pi - \mu_t)/(1 - \mu_t)$ and $a'$
otherwise in the periods $t$ before that number, and $a$ afterwards.

Source: derived here. -/
theorem exists_card_filter_commitProb_eq {μ π : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hπ0 : 0 < π)
    (hπ1 : π < 1) {a a' : A₁} (ha : a' ≠ a) :
    ∃ σ : List (A₁ × A₂) → PMF A₁, ∀ (b : ℕ → A₂) (T : ℕ), ⌊Real.log μ / Real.log π⌋₊ ≤ T →
      #{t ∈ range T | commitProb μ σ a b t ≤ π} = ⌊Real.log μ / Real.log π⌋₊ := by
  set k := ⌊Real.log μ / Real.log π⌋₊ with hk
  have hlogπ : Real.log π < 0 := Real.log_neg hπ0 hπ1
  -- before period `k` the prior stays below `π ^ (t + 1)`
  have hpow : ∀ t, t < k → μ ≤ π ^ (t + 1) := by
    intro t ht
    have h1 : ((t + 1 : ℕ) : ℝ) ≤ Real.log μ / Real.log π := by
      have h0 : 0 ≤ Real.log μ / Real.log π :=
        div_nonneg_of_nonpos (Real.log_nonpos hμ0.le hμ1) hlogπ.le
      exact (Nat.cast_le.2 ht).trans (Nat.floor_le h0)
    rw [le_div_iff_of_neg hlogπ, ← Real.log_pow] at h1
    exact (Real.log_le_log_iff hμ0 (pow_pos hπ0 _)).1 (by exact_mod_cast h1)
  -- the probability of `a` chosen by the normal type in period `t`
  set q : ℕ → ℝ := fun t => if t < k then (π - μ / π ^ t) / (1 - μ / π ^ t) else 1 with hq
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := by
    intro t
    by_cases ht : t < k
    · have hp := hpow t ht
      have hπt : 0 < π ^ t := pow_pos hπ0 t
      have hm : μ / π ^ t ≤ π := by
        rw [div_le_iff₀ hπt, ← pow_succ']; exact hp
      have hm1 : μ / π ^ t < 1 := hm.trans_lt hπ1
      simp only [hq, ht, ↓reduceIte]
      refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
      rw [div_le_one (by linarith)]
      linarith [div_pos hμ0 hπt]
    · simp only [hq, ht, ↓reduceIte]; norm_num
  refine ⟨fun h => twoPoint a a' (Set.projIcc 0 1 zero_le_one (q h.length)), fun b T hT => ?_⟩
  set σ : List (A₁ × A₂) → PMF A₁ :=
    fun h => twoPoint a a' (Set.projIcc 0 1 zero_le_one (q h.length)) with hσ
  have hσa : ∀ t, (σ (commitHistory a b t) a).toReal = q t := by
    intro t
    rw [hσ, twoPoint_apply ha, length_commitHistory, Set.projIcc_of_mem _ ⟨(hq01 t).1, (hq01 t).2⟩]
  -- up to period `k` the posterior is `μ / π ^ t`
  have hmass : ∀ t, t ≤ k → (1 - μ) * normalMass σ a b t = π ^ t - μ := by
    intro t
    induction t with
    | zero => intro _; simp [normalMass]
    | succ t ih =>
      intro ht
      have ht' : t < k := by omega
      have h1 := ih ht'.le
      have hp := hpow t ht'
      have hπt : 0 < π ^ t := pow_pos hπ0 t
      have hgap : 0 < π ^ t - μ := by
        have : π ^ (t + 1) < π ^ t := pow_lt_pow_right_of_lt_one₀ hπ0 hπ1 (Nat.lt_succ_self t)
        linarith
      have hkey : (1 - μ / π ^ t) * π ^ t = π ^ t - μ := by
        rw [sub_mul, div_mul_cancel₀ _ hπt.ne', one_mul]
      have hne : (1 : ℝ) - μ / π ^ t ≠ 0 := by
        intro h; rw [h, zero_mul] at hkey; linarith
      simp only [normalMass, prod_range_succ] at h1 ⊢
      rw [hσa, ← mul_assoc, h1]
      simp only [hq, ht', ↓reduceIte]
      rw [eq_comm, ← sub_eq_zero]
      have hkey2 : (π - μ / π ^ t) * π ^ t = π ^ (t + 1) - μ := by
        rw [sub_mul, div_mul_cancel₀ _ hπt.ne', pow_succ, mul_comm]
      rw [← hkey, ← hkey2]
      field_simp
      ring
  have hgood : ∀ t, t < k → commitProb μ σ a b t = π := by
    intro t ht
    have h1 := hmass t ht.le
    have hπt : 0 < π ^ t := pow_pos hπ0 t
    have hden : μ + (1 - μ) * normalMass σ a b t = π ^ t := by linarith
    have hp := hpow t ht
    have hm : μ / π ^ t ≤ π := by rw [div_le_iff₀ hπt, ← pow_succ']; exact hp
    have hne : (1 : ℝ) - μ / π ^ t ≠ 0 := by linarith
    simp only [commitProb, commitPosterior, hden, hσa, hq, ht, ↓reduceIte]
    rw [mul_div_cancel₀ _ hne]
    ring
  have hbad : ∀ t, k ≤ t → commitProb μ σ a b t = 1 := by
    intro t ht
    simp only [commitProb, hσa, hq, not_lt.2 ht, ↓reduceIte]
    ring
  have hset : {t ∈ range T | commitProb μ σ a b t ≤ π} = range k := by
    ext t
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, h⟩
      by_contra hkt
      rw [hbad t (not_lt.1 hkt)] at h
      linarith
    · intro ht
      exact ⟨lt_of_lt_of_le ht hT, (hgood t ht).le⟩
  rw [hset, card_range]

/-! ### Payoff of the commitment action in every period -/

-- A set of periods weighs at most as much as the same number of first periods.
private theorem sum_pow_le_sum_range {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (F : Finset ℕ) :
    ∑ t ∈ F, δ ^ t ≤ ∑ t ∈ range #F, δ ^ t := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert c F hlt ih =>
    have hc : c ∉ F := fun h => lt_irrefl c (hlt c h)
    have hcard : #F ≤ c := by
      calc #F ≤ #(range c) := card_le_card fun x hx => mem_range.2 (hlt x hx)
        _ = c := card_range c
    rw [sum_insert hc, card_insert_of_notMem hc, sum_range_succ, add_comm]
    exact add_le_add ih (pow_le_pow_of_le_one hδ0 hδ1 hcard)

/-- **Payoff of playing the commitment action in every period.** Let $0 < \mu \le 1$ be the prior
probability of the commitment type, $0 < \bar\pi < 1$ a threshold, $0 \le \delta < 1$ the discount
factor, and let both players have finitely many actions. Suppose player 1 earns at least $m$
whenever playing $a$, and that in the stage game every best response of player 2 to a law of player
1's action that gives $a$ more than $\bar\pi$ pays player 1 at least $v$ against $a$. If in every
period the short-run player best-responds to its prediction, then for every behavior strategy of
the normal type the normalized discounted payoff $(1 - \delta) \sum_t \delta^t u_1(a, b_t)$ of
playing $a$ in every period is at least $(1 - \delta^k) m + \delta^k v$, with
$k = \lfloor \ln \mu / \ln \bar\pi \rfloor$.

Source: in substance D. Fudenberg and D. K. Levine, *Reputation and equilibrium selection in games
with a patient player*, Econometrica 57 (1989); the proof is derived here. -/
theorem le_discountedValue [Fintype A₁] [DecidableEq A₁] [Finite A₂] {μ π δ m v : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hπ0 : 0 < π) (hπ1 : π < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (u₁ u₂ : A₁ → A₂ → ℝ) (a : A₁) (hm : ∀ y, m ≤ u₁ a y)
    (hv : ∀ q : A₁ → ℝ, (∀ x, 0 ≤ q x) → ∑ x, q x = 1 → π < q a → ∀ y,
      (∀ y', ∑ x, q x * u₂ x y' ≤ ∑ x, q x * u₂ x y) → v ≤ u₁ a y)
    (σ : List (A₁ × A₂) → PMF A₁) (b : ℕ → A₂)
    (hbr : ∀ t y', ∑ x, prediction μ σ a b t x * u₂ x y' ≤
      ∑ x, prediction μ σ a b t x * u₂ x (b t)) :
    (1 - δ ^ ⌊Real.log μ / Real.log π⌋₊) * m + δ ^ ⌊Real.log μ / Real.log π⌋₊ * v ≤
      (1 - δ) * discountedValue δ (fun t => u₁ a (b t)) := by
  set k := ⌊Real.log μ / Real.log π⌋₊ with hk
  -- the prediction is a probability vector whose weight on `a` is `commitProb`
  have hpred_a : ∀ t, prediction μ σ a b t a = commitProb μ σ a b t := by
    intro t; simp [prediction, commitProb]
  have hpred_nonneg : ∀ t x, 0 ≤ prediction μ σ a b t x := by
    intro t x
    obtain ⟨h1, h2⟩ := commitPosterior_mem (σ := σ) (a := a) (b := b) hμ0 hμ1 t
    unfold prediction
    have : 0 ≤ (if x = a then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h3 : 0 ≤ (σ (commitHistory a b t) x).toReal := ENNReal.toReal_nonneg
    nlinarith
  have hpred_sum : ∀ t, ∑ x, prediction μ σ a b t x = 1 := by
    intro t
    simp only [prediction, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true,
      MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one]
    ring
  have hgood : ∀ t, π < commitProb μ σ a b t → v ≤ u₁ a (b t) := fun t ht =>
    hv _ (hpred_nonneg t) (hpred_sum t) ((hpred_a t).symm ▸ ht) _ (hbr t)
  -- bounded payoffs give a summable discounted stream
  have := Fintype.ofFinite A₂
  set M := ∑ y, |u₁ a y| with hM
  have hbound : ∀ t, |u₁ a (b t)| ≤ M := fun t =>
    single_le_sum (f := fun y => |u₁ a y|) (fun _ _ => abs_nonneg _) (mem_univ _)
  have hsum := summable_discounted hδ0 hδ1 hbound
  have hlim : Filter.Tendsto (fun T => truncatedValue δ (fun t => u₁ a (b t)) T) Filter.atTop
      (nhds (discountedValue δ (fun t => u₁ a (b t)))) :=
    hsum.hasSum.tendsto_sum_nat
  have hδk : 0 ≤ δ ^ k := pow_nonneg hδ0 k
  rcases le_total v m with hvm | hmv
  · -- every period pays at least `m`
    have hT : ∀ T, m * (1 - δ ^ T) ≤ (1 - δ) * truncatedValue δ (fun t => u₁ a (b t)) T := by
      intro T
      rw [truncatedValue, ← mul_neg_geom_sum, mul_comm m, mul_assoc, mul_le_mul_iff_of_pos_left
        (by linarith : (0 : ℝ) < 1 - δ), sum_mul]
      refine sum_le_sum fun t _ => ?_
      have := hm (b t)
      have := pow_nonneg hδ0 t
      nlinarith
    have hl : Filter.Tendsto (fun T => m * (1 - δ ^ T)) Filter.atTop (nhds (m * (1 - 0))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).const_sub 1).const_mul m
    have := le_of_tendsto_of_tendsto' hl (hlim.const_mul (1 - δ)) hT
    nlinarith
  · -- at most `k` periods pay less than `v`, and each pays at least `m`
    have hT : ∀ T, v * (1 - δ ^ T) - (v - m) * (1 - δ ^ k) ≤
        (1 - δ) * truncatedValue δ (fun t => u₁ a (b t)) T := by
      intro T
      set B := {t ∈ range T | commitProb μ σ a b t ≤ π}
      have hterm : ∀ t ∈ range T, δ ^ t * v -
          (if commitProb μ σ a b t ≤ π then δ ^ t * (v - m) else 0) ≤ δ ^ t * u₁ a (b t) := by
        intro t _
        have hδt : 0 ≤ δ ^ t := pow_nonneg hδ0 t
        split_ifs with h
        · have := hm (b t); nlinarith
        · have := hgood t (not_le.1 h); nlinarith
      have hB : ∑ t ∈ B, δ ^ t ≤ ∑ t ∈ range k, δ ^ t :=
        (sum_pow_le_sum_range hδ0 hδ1.le B).trans (sum_le_sum_of_subset_of_nonneg
          (range_mono (card_filter_commitProb_le hμ0 hμ1 hπ0 hπ1 σ a b T))
          fun t _ _ => pow_nonneg hδ0 t)
      have h1 := sum_le_sum hterm
      rw [sum_sub_distrib, ← sum_filter, ← sum_mul, ← sum_mul] at h1
      have h2 : (1 - δ) * ∑ t ∈ range T, δ ^ t = 1 - δ ^ T := mul_neg_geom_sum δ T
      have h3 : (1 - δ) * ∑ t ∈ range k, δ ^ t = 1 - δ ^ k := mul_neg_geom_sum δ k
      have hδ' : 0 ≤ 1 - δ := by linarith
      have h4 : (1 - δ) * ((∑ t ∈ B, δ ^ t) * (v - m)) ≤ (1 - δ ^ k) * (v - m) := by
        rw [← h3, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hδ') (by linarith)
      have h5 := mul_le_mul_of_nonneg_left h1 hδ'
      have h2v : (1 - δ) * (∑ t ∈ range T, δ ^ t) * v = (1 - δ ^ T) * v := by rw [h2]
      rw [truncatedValue]
      linarith
    have hl : Filter.Tendsto (fun T => v * (1 - δ ^ T) - (v - m) * (1 - δ ^ k)) Filter.atTop
        (nhds (v * (1 - 0) - (v - m) * (1 - δ ^ k))) :=
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).const_sub 1).const_mul v).sub_const _
    have := le_of_tendsto_of_tendsto' hl (hlim.const_mul (1 - δ)) hT
    nlinarith

end MathlibExt.GameTheory.ReputationBound
