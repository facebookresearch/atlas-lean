/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A wrong model at one state

If the model of a Markov decision process is wrong at one state $s_0$, in its rewards or in its
transition laws, how far does the error of the optimal value spread to the other states? The bound
below falls with a function $d$ of the state that changes slowly along the possible steps and is $0$
at $s_0$, and with a number $\ell$ that plays the same part for the next visit to $s_0$.

**Setting.** $M$ and $M'$ are Markov decision processes with finitely many states, a nonempty
finite set of actions, real rewards and stochastic transitions, and they agree at every state
other than $s_0$. $V$ and $V'$ are their optimal values for a discount $0 \le \gamma < 1$, $T$ is
the Bellman optimality operator of $M$, and $\varepsilon = |(TV')(s_0) - V'(s_0)|$. A function
$d$ from the states to $\mathbb{N}$ with $d(s_0) = 0$ falls by at most one along each step that
$M$ makes with positive probability from a state other than $s_0$, and $\ell \ge 1$ is at most
$d(s') + 1$ for every state $s'$ that $M$ reaches from $s_0$ in one step with positive probability.

* `abs_optimalValue_sub_le_of_eqOn`: for every state $s$,
  $|V(s) - V'(s)| \le \gamma^{d(s)} \varepsilon / (1 - \gamma^{\ell})$.
* `abs_optimalValue_sub_le_of_reward`: if the transitions are the same and the rewards at $s_0$
  differ by at most $\delta$, then $|V(s) - V'(s)| \le \gamma^{d(s)} \delta / (1 - \gamma^{\ell})$.
* `countdownMDP`, `countdownMDP_stochastic`: a process with stochastic transitions and one action on
  the states $0, \dots, n + \ell$; state $j \ge 1$ moves to $j - 1$, state $0$ moves to $\ell$, and
  only state $0$ pays a reward $\delta$.
* `optimalValue_countdownMDP`: its optimal value at state $j$ is
  $\gamma^j \delta / (1 - \gamma^{\ell + 1}) = \sum_{k \ge 0} \gamma^{j + k(\ell + 1)} \delta$.

**Reading.** The bound falls by the factor $\gamma$ for each unit of $d$. At $s_0$ it is
$\varepsilon / (1 - \gamma^{\ell})$, which is $\varepsilon / (1 - \gamma)$ when $\ell = 1$. The
countdown with $\delta \ge 0$ attains the bound at every state, with $d(j) = j$, the return bound
$\ell + 1$ and, as $M'$, the countdown with reward $0$, whose optimal value is $0$ (tests).

## References

* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley
  (1994), Section 6.3.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-! ### One step of the Bellman operator -/

-- The Bellman updates of two functions differ at a state by at most the discounted mean
-- difference at one action.
private theorem exists_abs_bellman_sub_le {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (V W : S → ℝ) (s : S) :
    ∃ a, |bellman M γ V s - bellman M γ W s| ≤ γ * ∑ s', M.prob s a s' * |V s' - W s'| := by
  obtain ⟨a₁, -, h₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (qValue M γ V s)
  obtain ⟨a₂, -, h₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (qValue M γ W s)
  have key : ∀ a (X Y : S → ℝ), qValue M γ X s a - qValue M γ Y s a ≤
      γ * ∑ s', M.prob s a s' * |X s' - Y s'| := by
    intro a X Y
    have e : qValue M γ X s a - qValue M γ Y s a =
        γ * ∑ s', M.prob s a s' * (X s' - Y s') := by
      simp only [qValue, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ =>
      mul_le_mul_of_nonneg_left (le_abs_self _) (hM.1 s a s')) hγ0
  have hV : bellman M γ V s = qValue M γ V s a₁ := h₁
  have hW : bellman M γ W s = qValue M γ W s a₂ := h₂
  have hle1 : qValue M γ W s a₁ ≤ bellman M γ W s := Finset.le_sup' _ (Finset.mem_univ _)
  have hle2 : qValue M γ V s a₂ ≤ bellman M γ V s := Finset.le_sup' _ (Finset.mem_univ _)
  have k1 := key a₁ V W
  have k2 := key a₂ W V
  simp only [abs_sub_comm (W _) (V _)] at k2
  by_cases h : bellman M γ W s ≤ bellman M γ V s
  · exact ⟨a₁, by rw [abs_of_nonneg (sub_nonneg.2 h)]; linarith⟩
  · exact ⟨a₂, by rw [abs_of_neg (by linarith)]; linarith⟩

-- Bellman updates of two models that agree at a state are equal there.
private theorem bellman_eq_of_agree {M M' : MDP S A ℝ} {γ : ℝ} {s : S}
    (hr : M.reward s = M'.reward s) (hp : M.prob s = M'.prob s) (V : S → ℝ) :
    bellman M γ V s = bellman M' γ V s := by
  have h : qValue M γ V s = qValue M' γ V s := by
    funext a
    simp only [qValue, hr, hp]
  simp only [bellman, h]

/-! ### The error at every state -/

/-- **For two Markov decision processes that agree at every state other than $s_0$ and a
discount $0 \le \gamma < 1$, the optimal values differ at every state $s$ by at most
$\gamma^{d(s)} \varepsilon / (1 - \gamma^{\ell})$, for every function $d$ with $d(s_0) = 0$ that
falls by at most one along each possible step from a state other than $s_0$ and every
$\ell \ge 1$ at most $d(s') + 1$ at each possible successor $s'$ of $s_0$.** Let $M$ and $M'$
have finitely many states, a nonempty finite set of actions, real rewards $r, r'$ and transition
probabilities $P, P'$ that are nonnegative and sum to one, with $r(s, a) = r'(s, a)$ and
$P(s, a, s') = P'(s, a, s')$ for every state $s \ne s_0$, every action $a$ and every state $s'$.
Let $V$ and $V'$ be their optimal values, $T$ the Bellman optimality operator of $M$ and
$\varepsilon = |(TV')(s_0) - V'(s_0)|$. Let $d$ map the states to $\mathbb{N}$ with $d(s_0) = 0$
and $d(s) \le d(s') + 1$ whenever $s \ne s_0$ and $P(s, a, s') > 0$ for some action $a$, and let
$\ell \ge 1$ with $\ell \le d(s') + 1$ whenever $P(s_0, a, s') > 0$ for some action $a$. Then
$$|V(s) - V'(s)| \le \frac{\gamma^{d(s)} \varepsilon}{1 - \gamma^{\ell}}$$
for every state $s$. With $0^0 = 1$, for $\gamma = 0$ the bound is $\varepsilon$ at the states with
$d(s) = 0$ and $0$ at the others.

Source: derived here; the case $d = 0$, $\ell = 1$ also follows from the stopping test of value
iteration in M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic
Programming*, Wiley (1994), Section 6.3. -/
theorem abs_optimalValue_sub_le_of_eqOn {M M' : MDP S A ℝ} (hM : M.Stochastic)
    (hM' : M'.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {s₀ : S}
    (hr : ∀ s, s ≠ s₀ → M.reward s = M'.reward s) (hp : ∀ s, s ≠ s₀ → M.prob s = M'.prob s)
    {d : S → ℕ} (hd₀ : d s₀ = 0)
    (hd : ∀ s, s ≠ s₀ → ∀ a s', 0 < M.prob s a s' → d s ≤ d s' + 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓd : ∀ a s', 0 < M.prob s₀ a s' → ℓ ≤ d s' + 1) (s : S) :
    |optimalValue M γ hM hγ0 hγ1 s - optimalValue M' γ hM' hγ0 hγ1 s| ≤
      γ ^ d s * |bellman M γ (optimalValue M' γ hM' hγ0 hγ1) s₀ -
        optimalValue M' γ hM' hγ0 hγ1 s₀| / (1 - γ ^ ℓ) := by
  classical
  set V := optimalValue M γ hM hγ0 hγ1 with hVdef
  set V' := optimalValue M' γ hM' hγ0 hγ1 with hV'def
  set ε := |bellman M γ V' s₀ - V' s₀| with hεdef
  have hγℓ : γ ^ ℓ < 1 := pow_lt_one₀ hγ0 hγ1 (by omega)
  set C := ε / (1 - γ ^ ℓ) with hCdef
  have hC : 0 ≤ C := div_nonneg (abs_nonneg _) (by linarith)
  have hCε : ε + γ ^ ℓ * C = C := by
    rw [hCdef]
    field_simp [show (1 - γ ^ ℓ) ≠ 0 by linarith]
    ring
  set f : S → ℝ := fun s => γ ^ d s * C with hf
  set e : S → ℝ := fun s => |V s - V' s| with he
  -- The bound is a supersolution along every possible step.
  have hstep : ∀ t a s', 0 < M.prob t a s' →
      γ * f s' ≤ if t = s₀ then γ ^ ℓ * C else f t := by
    intro t a s' hpos
    have hγ1' : γ ≤ 1 := hγ1.le
    split_ifs with ht
    · subst ht
      have h := hℓd a s' hpos
      calc γ * f s' = γ ^ (d s' + 1) * C := by simp only [hf]; ring
        _ ≤ γ ^ ℓ * C := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hγ0 hγ1' h) hC
    · have h := hd t ht a s' hpos
      calc γ * f s' = γ ^ (d s' + 1) * C := by simp only [hf]; ring
        _ ≤ γ ^ d t * C := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hγ0 hγ1' h) hC
  -- The error satisfies the reverse recursion, with the one-step error at the wrong state.
  have hrec : ∀ t, ∃ a, e t ≤ γ * ∑ s', M.prob t a s' * e s' + if t = s₀ then ε else 0 := by
    intro t
    obtain ⟨a, ha⟩ := exists_abs_bellman_sub_le hM hγ0 V V' t
    refine ⟨a, ?_⟩
    have hVt : V t = bellman M γ V t := (congrFun (bellman_optimalValue hM hγ0 hγ1) t).symm
    have hV't : V' t = bellman M' γ V' t :=
      (congrFun (bellman_optimalValue hM' hγ0 hγ1) t).symm
    split_ifs with ht
    · subst ht
      have e1 : V t - V' t = (bellman M γ V t - bellman M γ V' t) + (bellman M γ V' t - V' t) := by
        rw [← hVt]
        ring
      calc e t = |V t - V' t| := rfl
        _ ≤ |bellman M γ V t - bellman M γ V' t| + |bellman M γ V' t - V' t| := by
          rw [e1]
          exact abs_add_le _ _
        _ ≤ _ := add_le_add ha le_rfl
    · have e1 : V t - V' t = bellman M γ V t - bellman M γ V' t := by
        rw [← hVt, hV't, bellman_eq_of_agree (hr t ht) (hp t ht)]
      calc e t = |V t - V' t| := rfl
        _ ≤ γ * ∑ s', M.prob t a s' * e s' := by rw [e1]; exact ha
        _ = _ := by ring
  -- A state where the error exceeds the bound the most.
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ (fun s => e s - f s)
    ⟨s, Finset.mem_univ s⟩
  set δ := e t - f t with hδ
  have hmax : ∀ s', e s' ≤ f s' + δ := fun s' => by
    have := ht s' (Finset.mem_univ s')
    linarith
  obtain ⟨a, ha⟩ := hrec t
  have hsumf : ∑ s', M.prob t a s' * (γ * f s') ≤ if t = s₀ then γ ^ ℓ * C else f t := by
    calc ∑ s', M.prob t a s' * (γ * f s')
        ≤ ∑ s', M.prob t a s' * (if t = s₀ then γ ^ ℓ * C else f t) := by
          refine Finset.sum_le_sum fun s' _ => ?_
          rcases (hM.1 t a s').lt_or_eq with hpos | hzero
          · exact mul_le_mul_of_nonneg_left (hstep t a s' hpos) hpos.le
          · rw [← hzero, zero_mul, zero_mul]
      _ = _ := by rw [← Finset.sum_mul, hM.2 t a, one_mul]
  have hγδ : δ ≤ γ * δ := by
    have h1 : γ * ∑ s', M.prob t a s' * e s' ≤
        γ * ∑ s', M.prob t a s' * (f s' + δ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ =>
        mul_le_mul_of_nonneg_left (hmax s') (hM.1 t a s')) hγ0
    have h2 : γ * ∑ s', M.prob t a s' * (f s' + δ) =
        ∑ s', M.prob t a s' * (γ * f s') + γ * δ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hM.2 t a]
      rw [Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun s' _ => by ring
      · ring
    split_ifs at ha hsumf with hts
    · have hft : f t = C := by simp [hf, hts, hd₀]
      linarith
    · linarith
  have hδ0 : δ ≤ 0 := by nlinarith
  have := hmax s
  simp only [he, hf] at this
  rw [mul_div_assoc]
  linarith

/-! ### A wrong reward -/

-- Bellman updates of two models with the same transitions at a state differ there by at most
-- the largest difference of the rewards.
private theorem abs_bellman_sub_bellman_le {M M' : MDP S A ℝ} {γ : ℝ} {s : S}
    (hp : M.prob s = M'.prob s) {δ : ℝ} (hδ : ∀ a, |M.reward s a - M'.reward s a| ≤ δ)
    (V : S → ℝ) : |bellman M γ V s - bellman M' γ V s| ≤ δ := by
  have hq : ∀ a, |qValue M γ V s a - qValue M' γ V s a| ≤ δ := fun a => by
    simpa [qValue, hp] using hδ a
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun a _ => ?_
    have := (abs_sub_le_iff.1 (hq a)).1
    have hle : qValue M' γ V s a ≤ bellman M' γ V s := Finset.le_sup' _ (Finset.mem_univ a)
    linarith
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun a _ => ?_
    have := (abs_sub_le_iff.1 (hq a)).2
    have hle : qValue M γ V s a ≤ bellman M γ V s := Finset.le_sup' _ (Finset.mem_univ a)
    linarith

/-- **For two Markov decision processes with the same transitions whose rewards differ only at
$s_0$, by at most $\delta$, and a discount $0 \le \gamma < 1$, the optimal values differ at every
state $s$ by at most $\gamma^{d(s)} \delta / (1 - \gamma^{\ell})$, for every function $d$ with
$d(s_0) = 0$ that falls by at most one along each possible step from a state other than $s_0$
and every $\ell \ge 1$ at most $d(s') + 1$ at each possible successor $s'$ of $s_0$.** Let $M$ and
$M'$ have finitely many states, a nonempty finite set of actions, real rewards $r, r'$ and the
same transition probabilities $P$, nonnegative and summing to one, with $r(s, a) = r'(s, a)$ for
every state $s \ne s_0$ and every action $a$, and $|r(s_0, a) - r'(s_0, a)| \le \delta$ for every
action $a$. Let $V$ and $V'$ be their optimal values, let $d$ map the states to $\mathbb{N}$ with
$d(s_0) = 0$ and $d(s) \le d(s') + 1$ whenever $s \ne s_0$ and $P(s, a, s') > 0$ for some action
$a$, and let $\ell \ge 1$ with $\ell \le d(s') + 1$ whenever $P(s_0, a, s') > 0$ for some action
$a$. Then
$$|V(s) - V'(s)| \le \frac{\gamma^{d(s)} \delta}{1 - \gamma^{\ell}}$$
for every state $s$.

Source: derived here; the case $d = 0$, $\ell = 1$ also follows from the stopping test of value
iteration in M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic
Programming*, Wiley (1994), Section 6.3. -/
theorem abs_optimalValue_sub_le_of_reward {M M' : MDP S A ℝ} (hM : M.Stochastic)
    (hM' : M'.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {s₀ : S} (hp : M.prob = M'.prob)
    (hr : ∀ s, s ≠ s₀ → M.reward s = M'.reward s) {δ : ℝ}
    (hδ : ∀ a, |M.reward s₀ a - M'.reward s₀ a| ≤ δ)
    {d : S → ℕ} (hd₀ : d s₀ = 0)
    (hd : ∀ s, s ≠ s₀ → ∀ a s', 0 < M.prob s a s' → d s ≤ d s' + 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓd : ∀ a s', 0 < M.prob s₀ a s' → ℓ ≤ d s' + 1) (s : S) :
    |optimalValue M γ hM hγ0 hγ1 s - optimalValue M' γ hM' hγ0 hγ1 s| ≤
      γ ^ d s * δ / (1 - γ ^ ℓ) := by
  refine (abs_optimalValue_sub_le_of_eqOn hM hM' hγ0 hγ1 hr (fun s _ => congrFun hp s) hd₀ hd
    hℓ hℓd s).trans ?_
  have hγℓ : γ ^ ℓ < 1 := pow_lt_one₀ hγ0 hγ1 (by omega)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 _))
    (by linarith)
  have h := abs_bellman_sub_bellman_le (γ := γ) (congrFun hp s₀) hδ
    (optimalValue M' γ hM' hγ0 hγ1)
  rwa [bellman_optimalValue hM' hγ0 hγ1] at h

/-! ### A countdown with a reset -/

/-- **A countdown with a reset.** For natural numbers $n, \ell$ and a real number $\delta$, the
Markov decision process with the states $0, 1, \dots, n + \ell$ and one action, in which state
$j \ge 1$ moves to state $j - 1$ and state $0$ moves to state $\ell$, each with probability one,
and which pays the reward $\delta$ at state $0$ and $0$ at every other state. The states
$0, \dots, \ell$ form a cycle of length $\ell + 1$ through $0$, and the states above $\ell$ lead
into it.

Source: introduced here as notation. -/
noncomputable def countdownMDP (n ℓ : ℕ) (δ : ℝ) : MDP (Fin (n + ℓ + 1)) Unit ℝ where
  reward j _ := if (j : ℕ) = 0 then δ else 0
  prob j _ y := if (y : ℕ) = (if (j : ℕ) = 0 then ℓ else (j : ℕ) - 1) then 1 else 0

-- A sum over the states of an indicator of one index.
private theorem sum_ite_val_eq {N c : ℕ} (hc : c < N) (g : Fin N → ℝ) :
    ∑ y : Fin N, (if (y : ℕ) = c then 1 else 0) * g y = g ⟨c, hc⟩ := by
  rw [Finset.sum_eq_single ⟨c, hc⟩]
  · simp
  · intro y _ hj
    have : (y : ℕ) ≠ c := fun h => hj (Fin.ext h)
    simp [this]
  · simp

/-- **The countdown with a reset has stochastic transitions.** For all natural numbers
$n, \ell$ and every real number $\delta$, its transition probabilities are $0$ or $1$, and from
every state they sum to one.

Source: derived here. -/
theorem countdownMDP_stochastic (n ℓ : ℕ) (δ : ℝ) : (countdownMDP n ℓ δ).Stochastic := by
  refine ⟨fun j _ y => ?_, fun j _ => ?_⟩
  · simp only [countdownMDP]
    split_ifs <;> norm_num
  · have hc : (if (j : ℕ) = 0 then ℓ else (j : ℕ) - 1) < n + ℓ + 1 := by
      split_ifs <;> omega
    have := sum_ite_val_eq hc (fun _ => 1)
    simpa [countdownMDP] using this

/-- **For $0 \le \gamma < 1$, the optimal value of the countdown with a reset at state $j$ is
$\gamma^j \delta / (1 - \gamma^{\ell + 1})$.** For natural numbers $n, \ell$, a real number $\delta$
and every state $j \in \{0, \dots, n + \ell\}$ of the countdown with a reset, which has one action,
moves from $j \ge 1$ to $j - 1$ and from $0$ to $\ell$, and pays $\delta$ at $0$ only, the optimal
value at $j$ is
$$\frac{\gamma^j \delta}{1 - \gamma^{\ell + 1}} = \sum_{k \ge 0} \gamma^{j + k(\ell + 1)} \delta,$$
and the series converges. Its terms stand for the discounted rewards $\delta$ that the only path
from $j$ meets at the times $j, j + \ell + 1, j + 2(\ell + 1), \dots$

Source: derived here. -/
theorem optimalValue_countdownMDP (n ℓ : ℕ) (δ : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (j : Fin (n + ℓ + 1)) :
    optimalValue (countdownMDP n ℓ δ) γ (countdownMDP_stochastic n ℓ δ) hγ0 hγ1 j =
        γ ^ (j : ℕ) * δ / (1 - γ ^ (ℓ + 1)) ∧
      HasSum (fun k : ℕ => γ ^ ((j : ℕ) + k * (ℓ + 1)) * δ)
        (optimalValue (countdownMDP n ℓ δ) γ (countdownMDP_stochastic n ℓ δ) hγ0 hγ1 j) := by
  have hγℓ : γ ^ (ℓ + 1) < 1 := pow_lt_one₀ hγ0 hγ1 (by omega)
  have hne : (1 - γ ^ (ℓ + 1)) ≠ 0 := by linarith
  set f : Fin (n + ℓ + 1) → ℝ := fun y => γ ^ (y : ℕ) * δ / (1 - γ ^ (ℓ + 1)) with hf
  have hfix : bellman (countdownMDP n ℓ δ) γ f = f := by
    funext y
    have hc : (if (y : ℕ) = 0 then ℓ else (y : ℕ) - 1) < n + ℓ + 1 := by
      split_ifs <;> omega
    have hq : ∀ a : Unit, qValue (countdownMDP n ℓ δ) γ f y a =
        (if (y : ℕ) = 0 then δ else 0) + γ * f ⟨_, hc⟩ := by
      intro a
      simp only [qValue, countdownMDP]
      rw [sum_ite_val_eq hc f]
    have hb : bellman (countdownMDP n ℓ δ) γ f y = qValue (countdownMDP n ℓ δ) γ f y () :=
      le_antisymm (Finset.sup'_le _ _ fun a _ => le_of_eq (by rfl))
        (Finset.le_sup' _ (Finset.mem_univ ()))
    rw [hb, hq]
    by_cases hj : (y : ℕ) = 0
    · simp only [hj, ↓reduceIte, hf, pow_zero, one_mul]
      field_simp
      ring
    · simp only [hj, ↓reduceIte, hf, zero_add]
      obtain ⟨k, hk⟩ : ∃ k, (y : ℕ) = k + 1 := ⟨(y : ℕ) - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_succ]
      ring
  rw [← eq_optimalValue_of_bellman_eq (countdownMDP_stochastic n ℓ δ) hγ0 hγ1 hfix]
  refine ⟨rfl, ?_⟩
  have hg := (hasSum_geometric_of_lt_one (pow_nonneg hγ0 (ℓ + 1)) hγℓ).mul_left
    (γ ^ (j : ℕ) * δ)
  convert hg using 1
  · funext k
    rw [pow_add, pow_mul']
    ring
  · exact div_eq_mul_inv _ _

end Cslib.Algorithms.Lean.MarkovDecision
