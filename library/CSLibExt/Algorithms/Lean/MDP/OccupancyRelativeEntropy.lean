/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.DiscountedLP
public import CSLibExt.MachineLearning.Variational.MeanField
public import MathlibExt.InformationTheory.LogSum
public import MathlibExt.InformationTheory.Pinsker
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Field

/-!
# The relative entropy of the discounted occupancies of two policies

A policy $\pi$ imitates a policy $\pi_E$: in each state the relative entropy of its action law to
that of $\pi_E$ is small. Measured along the states that $\pi$ visits, this relative entropy is
$\varepsilon = \sum_s d^\pi(s)\, \mathrm{KL}(\pi(\cdot \mid s) \Vert \pi_E(\cdot \mid s))$, where
$d^\pi = (1 - \gamma) \sum_{t \ge 0} \gamma^t \mu P_\pi^t$ is the normalized discounted occupancy
of the states from the initial law $\mu$. The occupancies of the two policies are then close:
$\mathrm{KL}(d^\pi \Vert d^{\pi_E}) \le \frac{\gamma}{1 - \gamma} \varepsilon$, with a factor that
cannot be improved.

* `occupancy_kl`: the bound on the state occupancies; the chain rule for the occupancies of the
  state–action pairs, whose relative entropy is $\mathrm{KL}(d^\pi \Vert d^{\pi_E}) +
  \varepsilon \le \varepsilon / (1 - \gamma)$; and, for rewards in $[0, 1]$, a difference of the
  normalized values of at most $\sqrt{\varepsilon / (2 (1 - \gamma))}$.
* `occupancy_kl_sharp`: for every $c < \gamma / (1 - \gamma)$, a process with two states and two
  policies with $\varepsilon > 0$ and $\mathrm{KL}(d^\pi \Vert d^{\pi_E}) > c\, \varepsilon$.

## Implementation notes

The occupancy of the states solves the flow equation
$d(t) = (1 - \gamma) \mu(t) + \gamma \sum_{s, a} d(s)\, \pi(a \mid s)\, P(s, a, t)$, from the dual
feasibility of the occupancy in the discounted linear program. The two flow equations have the
same initial term, so the log-sum inequality applied at each state $t$ to the terms of the two
sums gives $d(t) \log \frac{d(t)}{e(t)} \le \sum_{s, a} \gamma\, P(s, a, t)\, D(s, a) \log
\frac{D(s, a)}{E(s, a)}$, where $D(s, a) = d(s) \pi(a \mid s)$ and $E$ are the occupancies of the
pairs; summing over $t$ gives $\mathrm{KL}(d \Vert e) \le \gamma\, \mathrm{KL}(D \Vert E) =
\gamma (\mathrm{KL}(d \Vert e) + \varepsilon)$. The absolute continuity of the policies on the
visited states (the condition for $\varepsilon < \infty$) gives that of the occupancies: on the set
$Z$ where $e$ vanishes, the flow of $\pi$ from outside $Z$ into $Z$ vanishes, so the occupancy of
$Z$ under $\pi$ is at most $\gamma$ times itself. The value bound follows from Pinsker's inequality
for the occupancies of the pairs. In the example of the second theorem, state $1$ absorbs, and
in state $0$ the two policies leave with probabilities $2x$ and $x$; the occupancies are explicit
and the bounds $1 - 1/y \le \log y \le y - 1$ and $1/2 < \log 2 < 1$ give the inequality for
$x = (1 - \max(0, c (1 - \gamma) / \gamma))\, (2 \log 2 - 1)(1 - \gamma) / 12$.

## Conventions

Policies are row-stochastic matrices $\pi(s, a)$; relative entropies are the finite sums
$\sum q (\log q - \log r)$ with $0 \log 0 = 0$, which are the divergences for the occupancies and,
at the visited states, for the policies, under the absolute continuity assumed here; a state that
is not visited has weight $0$ in $\varepsilon$. Natural logarithms.

## References

* J. Ho and S. Ermon, *Generative Adversarial Imitation Learning*, NIPS 2016 (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.OccupancyRelativeEntropy

open Finset Real
open Cslib.MachineLearning.Variational (kl)

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ}

-- The normalized discounted occupancy of the states under the policy `π` from the initial law
-- `μ`: `(1 - γ) ∑ₜ γᵗ Pr(Sₜ = s)`.
@[nolint docBlame]
noncomputable def stateOccupancy (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : S → A → ℝ} (hπ : IsRowStochastic π) (μ : S → ℝ) : S → ℝ :=
  chainOccupancy (stateKernel M π) (isRowStochastic_stateKernel hM hπ) γ hγ0 hγ1 μ

-- The relative entropy of the policy `π` to `πE`, averaged over the states visited by `π`:
-- `ε = ∑ s, d^π(s) KL(π(· | s) ‖ πE(· | s))`.
@[nolint docBlame]
noncomputable def policyGap (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : S → A → ℝ} (hπ : IsRowStochastic π) (πE : S → A → ℝ) (μ : S → ℝ) : ℝ :=
  ∑ s, stateOccupancy hM hγ0 hγ1 hπ μ s * kl (π s) (πE s)

/-! ### A log-sum inequality with zero weights -/

omit [Fintype S] [DecidableEq S] in
-- `(∑ p) (log ∑ p - log ∑ q) ≤ ∑ p (log p - log q)` for nonnegative `p, q` with `p = 0` where
-- `q = 0`.
private lemma log_sum_le {ι : Type*} [Fintype ι] (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hpq : ∀ i, q i = 0 → p i = 0) :
    (∑ i, p i) * (Real.log (∑ i, p i) - Real.log (∑ i, q i)) ≤
      ∑ i, p i * (Real.log (p i) - Real.log (q i)) := by
  classical
  set s := univ.filter fun i => 0 < q i with hs
  have hoff : ∀ i, i ∉ s → p i = 0 ∧ q i = 0 := by
    intro i hi
    simp only [hs, mem_filter, mem_univ, true_and, not_lt] at hi
    have hq0 : q i = 0 := le_antisymm hi (hq i)
    exact ⟨hpq i hq0, hq0⟩
  have hsp : ∑ i, p i = ∑ i ∈ s, p i :=
    (sum_subset (subset_univ s) fun i _ hi => (hoff i hi).1).symm
  have hsq : ∑ i, q i = ∑ i ∈ s, q i :=
    (sum_subset (subset_univ s) fun i _ hi => (hoff i hi).2).symm
  have hsr : ∑ i, p i * (Real.log (p i) - Real.log (q i)) =
      ∑ i ∈ s, p i * (Real.log (p i) - Real.log (q i)) :=
    (sum_subset (subset_univ s) fun i _ hi => by rw [(hoff i hi).1, zero_mul]).symm
  rw [hsp, hsq, hsr]
  rcases (sum_nonneg fun i (_ : i ∈ s) => hp i).lt_or_eq with hP | hP
  · -- Some weight is positive, so the sums of `p` and `q` are positive.
    obtain ⟨j, hj, -⟩ := exists_lt_of_sum_lt (s := s) (f := fun _ => (0 : ℝ)) (by simpa using hP)
    have hqj : 0 < q j := by
      simp only [hs, mem_filter, mem_univ, true_and] at hj
      exact hj
    have hQ : 0 < ∑ i ∈ s, q i :=
      lt_of_lt_of_le hqj (single_le_sum (fun i _ => hq i) hj)
    have hls := Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div s p q (fun i _ => hp i)
      (fun i hi => by simpa [hs] using hi)
    rw [Real.log_div hP.ne' hQ.ne'] at hls
    refine hls.trans (le_of_eq (sum_congr rfl fun i hi => ?_))
    have hqi : 0 < q i := by simpa [hs] using hi
    rcases (hp i).lt_or_eq with hpi | hpi
    · rw [Real.log_div hpi.ne' hqi.ne']
    · rw [← hpi, zero_mul, zero_mul]
  · -- All weights vanish.
    have h0 : ∀ i ∈ s, p i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => hp i).1 hP.symm
    rw [← hP, zero_mul]
    exact le_of_eq (sum_eq_zero fun i hi => by rw [h0 i hi, zero_mul]).symm

/-! ### The flow equation and absolute continuity -/

section Flow

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- The pair occupancy is the state occupancy times the policy.
private lemma occupancy_eq {π : S → A → ℝ} (hπ : IsRowStochastic π) (μ : S → ℝ) (p : S × A) :
    occupancy M γ hM hγ0 hγ1 π hπ μ p = stateOccupancy hM hγ0 hγ1 hπ μ p.1 * π p.1 p.2 := rfl

-- The state occupancy is nonnegative.
private lemma stateOccupancy_nonneg {π : S → A → ℝ} (hπ : IsRowStochastic π) {μ : S → ℝ}
    (hμ0 : ∀ s, 0 ≤ μ s) (s : S) : 0 ≤ stateOccupancy hM hγ0 hγ1 hπ μ s :=
  chainOccupancy_nonneg _ hγ0 hγ1 hμ0 s

-- The state occupancy sums to one.
private lemma sum_stateOccupancy {π : S → A → ℝ} (hπ : IsRowStochastic π) {μ : S → ℝ}
    (hμ1 : ∑ s, μ s = 1) : ∑ s, stateOccupancy hM hγ0 hγ1 hπ μ s = 1 :=
  sum_chainOccupancy _ hγ0 hγ1 hμ1

-- The flow equation `d(t) = (1 - γ) μ(t) + γ ∑ s, ∑ a, d(s) π(a | s) P(s, a, t)`.
private lemma flow {π : S → A → ℝ} (hπ : IsRowStochastic π) {μ : S → ℝ} (hμ0 : ∀ s, 0 ≤ μ s)
    (t : S) : stateOccupancy hM hγ0 hγ1 hπ μ t = (1 - γ) * μ t +
      γ * ∑ p : S × A, stateOccupancy hM hγ0 hγ1 hπ μ p.1 * π p.1 p.2 * M.prob p.1 p.2 t := by
  have h := (DiscountedLP.dualFeasible_occupancy_div hM hγ0 hγ1 hπ hμ0).2 t
  have hu : (1 - γ) ≠ 0 := by linarith
  have hrow : ∑ a, occupancy M γ hM hγ0 hγ1 π hπ μ (t, a) / (1 - γ) =
      stateOccupancy hM hγ0 hγ1 hπ μ t / (1 - γ) := by
    simp only [occupancy_eq, ← sum_div, ← mul_sum, hπ.2, mul_one]
  rw [hrow] at h
  have e : ∑ p : S × A, M.prob p.1 p.2 t * (occupancy M γ hM hγ0 hγ1 π hπ μ p / (1 - γ)) =
      (∑ p : S × A, stateOccupancy hM hγ0 hγ1 hπ μ p.1 * π p.1 p.2 * M.prob p.1 p.2 t) /
        (1 - γ) := by
    rw [sum_div]
    exact sum_congr rfl fun p _ => by rw [occupancy_eq]; ring
  rw [e] at h
  field_simp at h
  linarith

-- Where the policies are absolutely continuous on the visited states, so are the occupancies.
private lemma occupancy_ac {π πE : S → A → ℝ} (hπ : IsRowStochastic π)
    (hπE : IsRowStochastic πE) {μ : S → ℝ} (hμ0 : ∀ s, 0 ≤ μ s)
    (hac : ∀ s a, 0 < stateOccupancy hM hγ0 hγ1 hπ μ s → πE s a = 0 → π s a = 0) (t : S)
    (ht : stateOccupancy hM hγ0 hγ1 hπE μ t = 0) : stateOccupancy hM hγ0 hγ1 hπ μ t = 0 := by
  classical
  set d := stateOccupancy hM hγ0 hγ1 hπ μ with hd
  set e := stateOccupancy hM hγ0 hγ1 hπE μ with he
  have hd0 : ∀ s, 0 ≤ d s := stateOccupancy_nonneg hM hγ0 hγ1 hπ hμ0
  have he0 : ∀ s, 0 ≤ e s := stateOccupancy_nonneg hM hγ0 hγ1 hπE hμ0
  set Z := univ.filter fun s => e s = 0 with hZ
  -- On `Z`, the initial law and every flow from `π_E` into `Z` vanish.
  have hZμ : ∀ t ∈ Z, μ t = 0 ∧ ∀ s a, γ * (e s * πE s a * M.prob s a t) = 0 := by
    intro t ht
    simp only [hZ, mem_filter, mem_univ, true_and] at ht
    have hf := flow hM hγ0 hγ1 hπE hμ0 t
    rw [← he, ht] at hf
    have h1 : 0 ≤ (1 - γ) * μ t := mul_nonneg (by linarith) (hμ0 t)
    have hterm : ∀ p : S × A, 0 ≤ e p.1 * πE p.1 p.2 * M.prob p.1 p.2 t := fun p =>
      mul_nonneg (mul_nonneg (he0 _) (hπE.1 _ _)) (hM.1 _ _ _)
    have h2 : 0 ≤ γ * ∑ p : S × A, e p.1 * πE p.1 p.2 * M.prob p.1 p.2 t :=
      mul_nonneg hγ0 (sum_nonneg fun p _ => hterm p)
    refine ⟨?_, fun s a => ?_⟩
    · have : (1 - γ) * μ t = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    · have hsum : γ * ∑ p : S × A, e p.1 * πE p.1 p.2 * M.prob p.1 p.2 t = 0 := by linarith
      rcases mul_eq_zero.1 hsum with hγ | hs
      · rw [hγ, zero_mul]
      · rw [(sum_eq_zero_iff_of_nonneg fun p _ => hterm p).1 hs (s, a) (mem_univ _), mul_zero]
  -- The `π`-flow from outside `Z` into `Z` vanishes.
  have hout : ∀ s, s ∉ Z → ∀ a, ∀ t ∈ Z, γ * (d s * π s a * M.prob s a t) = 0 := by
    intro s hs a t ht
    simp only [hZ, mem_filter, mem_univ, true_and] at hs
    have hes : 0 < e s := (he0 s).lt_of_ne' hs
    rcases (hd0 s).lt_or_eq with hds | hds
    · by_cases hπsa : π s a = 0
      · rw [hπsa, mul_zero, zero_mul, mul_zero]
      · have hπE : πE s a ≠ 0 := fun h => hπsa (hac s a hds h)
        have := (hZμ t ht).2 s a
        have hγP : γ * M.prob s a t = 0 := by
          rcases mul_eq_zero.1 this with h | h
          · rw [h, zero_mul]
          · rcases mul_eq_zero.1 h with h | h
            · rcases mul_eq_zero.1 h with h | h
              · exact absurd h hes.ne'
              · exact absurd h hπE
            · rw [h, mul_zero]
        calc γ * (d s * π s a * M.prob s a t) = d s * π s a * (γ * M.prob s a t) := by ring
          _ = 0 := by rw [hγP, mul_zero]
    · rw [← hds, zero_mul, zero_mul, mul_zero]
  -- The `π`-occupancy of `Z` is at most `γ` times itself.
  set D := ∑ t ∈ Z, d t with hD
  have hkey : ∀ p : S × A, γ * (d p.1 * π p.1 p.2 * ∑ t ∈ Z, M.prob p.1 p.2 t) ≤
      γ * (if e p.1 = 0 then d p.1 * π p.1 p.2 else 0) := by
    intro p
    split_ifs with hp
    · refine mul_le_mul_of_nonneg_left ?_ hγ0
      refine mul_le_of_le_one_right (mul_nonneg (hd0 _) (hπ.1 _ _)) ?_
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ Z) fun t _ _ => hM.1 _ _ t).trans
        (le_of_eq (hM.2 _ _))
    · have hpZ : p.1 ∉ Z := by simp [hZ, hp]
      rw [mul_zero, mul_sum, mul_sum]
      exact le_of_eq (sum_eq_zero fun t ht => hout p.1 hpZ p.2 t ht)
  have hDle : D ≤ γ * D := by
    calc D = ∑ t ∈ Z, γ * ∑ p : S × A, d p.1 * π p.1 p.2 * M.prob p.1 p.2 t := by
          refine sum_congr rfl fun t ht => ?_
          rw [hd, flow hM hγ0 hγ1 hπ hμ0 t, (hZμ t ht).1, mul_zero, zero_add]
      _ = ∑ p : S × A, γ * (d p.1 * π p.1 p.2 * ∑ t ∈ Z, M.prob p.1 p.2 t) := by
          simp only [← mul_sum]
          rw [sum_comm]
          exact congrArg _ (sum_congr rfl fun p _ => by rw [mul_sum])
      _ ≤ ∑ p : S × A, γ * (if e p.1 = 0 then d p.1 * π p.1 p.2 else 0) :=
          sum_le_sum fun p _ => hkey p
      _ = γ * D := by
          rw [← mul_sum, Fintype.sum_prod_type, hD, hZ, sum_filter]
          congr 1
          refine sum_congr rfl fun s _ => ?_
          split_ifs
          · change ∑ a, d s * π s a = d s
            rw [← mul_sum, hπ.2, mul_one]
          · exact sum_const_zero
  have hD0 : D = 0 := le_antisymm (by nlinarith [sum_nonneg fun t (_ : t ∈ Z) => hd0 t])
    (sum_nonneg fun t _ => hd0 t)
  have htZ : t ∈ Z := by simp [hZ, ht]
  exact (sum_eq_zero_iff_of_nonneg fun t _ => hd0 t).1 hD0 t htZ

end Flow

/-! ### The relative entropy of the occupancies -/

section Bounds

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {π πE : S → A → ℝ}
  (hπ : IsRowStochastic π) (hπE : IsRowStochastic πE) {μ : S → ℝ} (hμ0 : ∀ s, 0 ≤ μ s)
  (hac : ∀ s a, 0 < stateOccupancy hM hγ0 hγ1 hπ μ s → πE s a = 0 → π s a = 0)
include hμ0 hac

-- Where the pair occupancy of `π` is positive, so is that of `πE`.
private lemma pos_of_pos (s : S) (a : A) (h : 0 < stateOccupancy hM hγ0 hγ1 hπ μ s * π s a) :
    0 < stateOccupancy hM hγ0 hγ1 hπE μ s ∧ 0 < πE s a := by
  have hd0 := stateOccupancy_nonneg hM hγ0 hγ1 hπ hμ0 s
  have hds : 0 < stateOccupancy hM hγ0 hγ1 hπ μ s := by
    by_contra h'
    have : stateOccupancy hM hγ0 hγ1 hπ μ s = 0 := le_antisymm (not_lt.1 h') hd0
    rw [this, zero_mul] at h
    exact lt_irrefl 0 h
  have hπs : π s a ≠ 0 := fun h' => by rw [h', mul_zero] at h; exact lt_irrefl 0 h
  refine ⟨(stateOccupancy_nonneg hM hγ0 hγ1 hπE hμ0 s).lt_of_ne' fun h' => ?_,
    (hπE.1 s a).lt_of_ne' fun h' => hπs (hac s a hds h')⟩
  exact hds.ne' (occupancy_ac hM hγ0 hγ1 hπ hπE hμ0 hac s h')

-- The chain rule: the relative entropy of the pair occupancies is that of the state
-- occupancies plus the averaged relative entropy of the policies.
private lemma kl_occupancy_eq :
    kl (occupancy M γ hM hγ0 hγ1 π hπ μ) (occupancy M γ hM hγ0 hγ1 πE hπE μ) =
      kl (stateOccupancy hM hγ0 hγ1 hπ μ) (stateOccupancy hM hγ0 hγ1 hπE μ) +
        policyGap hM hγ0 hγ1 hπ πE μ := by
  set d := stateOccupancy hM hγ0 hγ1 hπ μ with hd
  set e := stateOccupancy hM hγ0 hγ1 hπE μ with he
  have hterm : ∀ s a, d s * π s a * (Real.log (d s * π s a) - Real.log (e s * πE s a)) =
      π s a * (d s * (Real.log (d s) - Real.log (e s))) +
        d s * (π s a * (Real.log (π s a) - Real.log (πE s a))) := by
    intro s a
    have hd0 : 0 ≤ d s := stateOccupancy_nonneg hM hγ0 hγ1 hπ hμ0 s
    rcases (mul_nonneg hd0 (hπ.1 s a)).lt_or_eq with h | h
    · obtain ⟨hes, hπEs⟩ : 0 < e s ∧ 0 < πE s a := pos_of_pos hM hγ0 hγ1 hπ hπE hμ0 hac s a h
      have hds : d s ≠ 0 := fun h' => by rw [h', zero_mul] at h; exact lt_irrefl 0 h
      have hπs : π s a ≠ 0 := fun h' => by rw [h', mul_zero] at h; exact lt_irrefl 0 h
      rw [Real.log_mul hds hπs, Real.log_mul hes.ne' hπEs.ne']
      ring
    · rcases mul_eq_zero.1 h.symm with h' | h'
      · rw [h']
        ring
      · rw [h']
        ring
  simp only [kl, policyGap, Fintype.sum_prod_type, occupancy_eq, ← hd, ← he, hterm,
    sum_add_distrib, ← sum_mul, hπ.2, one_mul, mul_sum]

-- One step of the flow: the relative entropy of the state occupancies is at most `γ` times that
-- of the pair occupancies.
private lemma kl_state_le :
    kl (stateOccupancy hM hγ0 hγ1 hπ μ) (stateOccupancy hM hγ0 hγ1 hπE μ) ≤
      γ * kl (occupancy M γ hM hγ0 hγ1 π hπ μ) (occupancy M γ hM hγ0 hγ1 πE hπE μ) := by
  set d := stateOccupancy hM hγ0 hγ1 hπ μ with hd
  set e := stateOccupancy hM hγ0 hγ1 hπE μ with he
  have hd0 : ∀ s, 0 ≤ d s := stateOccupancy_nonneg hM hγ0 hγ1 hπ hμ0
  have he0 : ∀ s, 0 ≤ e s := stateOccupancy_nonneg hM hγ0 hγ1 hπE hμ0
  -- The terms of the flow equations.
  set fp : S → Option (S × A) → ℝ := fun t i => match i with
    | none => (1 - γ) * μ t
    | some p => γ * (d p.1 * π p.1 p.2 * M.prob p.1 p.2 t) with hfp
  set fq : S → Option (S × A) → ℝ := fun t i => match i with
    | none => (1 - γ) * μ t
    | some p => γ * (e p.1 * πE p.1 p.2 * M.prob p.1 p.2 t) with hfq
  have hsp : ∀ t, ∑ i, fp t i = d t := fun t => by
    rw [Fintype.sum_option, hd, flow hM hγ0 hγ1 hπ hμ0 t, mul_sum]
  have hsq : ∀ t, ∑ i, fq t i = e t := fun t => by
    rw [Fintype.sum_option, he, flow hM hγ0 hγ1 hπE hμ0 t, mul_sum]
  have hfp0 : ∀ t i, 0 ≤ fp t i := fun t i => by
    rcases i with _ | p
    · exact mul_nonneg (by linarith) (hμ0 t)
    · exact mul_nonneg hγ0 (mul_nonneg (mul_nonneg (hd0 _) (hπ.1 _ _)) (hM.1 _ _ _))
  have hfq0 : ∀ t i, 0 ≤ fq t i := fun t i => by
    rcases i with _ | p
    · exact mul_nonneg (by linarith) (hμ0 t)
    · exact mul_nonneg hγ0 (mul_nonneg (mul_nonneg (he0 _) (hπE.1 _ _)) (hM.1 _ _ _))
  have hac' : ∀ t i, fq t i = 0 → fp t i = 0 := by
    intro t i hi
    rcases i with _ | ⟨s, a⟩
    · exact hi
    · by_contra hne
      have hpos : 0 < fp t (some (s, a)) := lt_of_le_of_ne (hfp0 t (some (s, a))) (Ne.symm hne)
      simp only [hfp] at hpos
      have hγp : 0 < γ := by
        rcases hγ0.lt_or_eq with h | h
        · exact h
        · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
      have hdπ : 0 < d s * π s a := by
        by_contra h'
        have h0 : d s * π s a = 0 := le_antisymm (not_lt.1 h') (mul_nonneg (hd0 _) (hπ.1 _ _))
        rw [h0, zero_mul, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      have hP : 0 < M.prob s a t := by
        by_contra h'
        have h0 : M.prob s a t = 0 := le_antisymm (not_lt.1 h') (hM.1 _ _ _)
        rw [h0, mul_zero, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨hes, hπEs⟩ : 0 < e s ∧ 0 < πE s a := pos_of_pos hM hγ0 hγ1 hπ hπE hμ0 hac s a hdπ
      simp only [hfq] at hi
      have : 0 < γ * (e s * πE s a * M.prob s a t) := by positivity
      exact this.ne' hi
  -- The log-sum inequality at each state.
  have hstep : ∀ t, d t * (Real.log (d t) - Real.log (e t)) ≤
      ∑ i, fp t i * (Real.log (fp t i) - Real.log (fq t i)) := fun t => by
    have h := log_sum_le (fp t) (fq t) (hfp0 t) (hfq0 t) (hac' t)
    rwa [hsp, hsq] at h
  -- The terms of the right side.
  set D := occupancy M γ hM hγ0 hγ1 π hπ μ with hD
  set E := occupancy M γ hM hγ0 hγ1 πE hπE μ with hE
  have hterm : ∀ t (p : S × A), fp t (some p) * (Real.log (fp t (some p)) -
      Real.log (fq t (some p))) = γ * M.prob p.1 p.2 t * (D p * (Real.log (D p) - Real.log (E p)))
      := by
    intro t p
    have hDp : D p = d p.1 * π p.1 p.2 := rfl
    have hEp : E p = e p.1 * πE p.1 p.2 := rfl
    simp only [hfp, hfq]
    rcases (mul_nonneg hγ0 (mul_nonneg (mul_nonneg (hd0 p.1) (hπ.1 p.1 p.2))
      (hM.1 p.1 p.2 t))).lt_or_eq with h | h
    · have hγp : γ ≠ 0 := fun h' => by rw [h', zero_mul] at h; exact lt_irrefl 0 h
      have hdπ : 0 < d p.1 * π p.1 p.2 := by
        by_contra h'
        have h0 : d p.1 * π p.1 p.2 = 0 :=
          le_antisymm (not_lt.1 h') (mul_nonneg (hd0 _) (hπ.1 _ _))
        rw [h0, zero_mul, mul_zero] at h
        exact lt_irrefl 0 h
      have hP : M.prob p.1 p.2 t ≠ 0 := fun h' => by
        rw [h', mul_zero, mul_zero] at h; exact lt_irrefl 0 h
      obtain ⟨hes, hπEs⟩ : 0 < e p.1 ∧ 0 < πE p.1 p.2 :=
        pos_of_pos hM hγ0 hγ1 hπ hπE hμ0 hac p.1 p.2 hdπ
      have heπ : e p.1 * πE p.1 p.2 ≠ 0 := (mul_pos hes hπEs).ne'
      rw [Real.log_mul hγp (mul_ne_zero hdπ.ne' hP), Real.log_mul hdπ.ne' hP,
        Real.log_mul hγp (mul_ne_zero heπ hP), Real.log_mul heπ hP, hDp, hEp]
      ring
    · rw [← h, zero_mul, hDp]
      have : γ * M.prob p.1 p.2 t * (d p.1 * π p.1 p.2 *
          (Real.log (d p.1 * π p.1 p.2) - Real.log (E p))) =
          γ * (d p.1 * π p.1 p.2 * M.prob p.1 p.2 t) *
            (Real.log (d p.1 * π p.1 p.2) - Real.log (E p)) := by ring
      rw [this, ← h, zero_mul]
  calc kl d e = ∑ t, d t * (Real.log (d t) - Real.log (e t)) := rfl
    _ ≤ ∑ t, ∑ i, fp t i * (Real.log (fp t i) - Real.log (fq t i)) := sum_le_sum fun t _ => hstep t
    _ = ∑ t, ∑ p : S × A, γ * M.prob p.1 p.2 t * (D p * (Real.log (D p) - Real.log (E p))) := by
        refine sum_congr rfl fun t _ => ?_
        rw [Fintype.sum_option]
        simp only [hfp, hfq, sub_self, mul_zero, zero_add]
        exact sum_congr rfl fun p _ => hterm t p
    _ = γ * kl D E := by
        rw [sum_comm]
        simp only [kl, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_mul, ← mul_sum, hM.2, mul_one]

end Bounds

/-- **Two policies close in relative entropy visit close states.** Let $S$ and $A$ be finite sets,
$P(s, a, s')$ the transition probabilities of a Markov decision process on them,
$0 \le \gamma < 1$, $\mu$ a probability law on $S$, and $\pi, \pi_E$ two stationary policies
($\pi(a \mid s) \ge 0$ with $\sum_a \pi(a \mid s) = 1$). Let
$d^\pi(s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr_{\mu, \pi}(S_t = s)$ be the normalized
discounted occupancy of the states under $\pi$ from $\mu$, $D^\pi(s, a) = d^\pi(s)\, \pi(a \mid s)$
that of the state–action pairs, and similarly for $\pi_E$. For nonnegative weights $q, r$ on a
finite set let $\mathrm{KL}(q \Vert r) = \sum q (\log q - \log r)$, with $0 \log 0 = 0$, and let
$$\varepsilon = \sum_{s \in S} d^\pi(s)\, \mathrm{KL}(\pi(\cdot \mid s) \Vert
\pi_E(\cdot \mid s)).$$
Assume that $\pi_E(a \mid s) = 0$ implies $\pi(a \mid s) = 0$ whenever $d^\pi(s) > 0$. A state with
$d^\pi(s) = 0$ contributes $0$ to $\varepsilon$, whatever the two action laws there. Then:

1. $\mathrm{KL}(d^\pi \Vert d^{\pi_E}) \le \frac{\gamma}{1 - \gamma}\, \varepsilon$;
2. $\mathrm{KL}(D^\pi \Vert D^{\pi_E}) = \mathrm{KL}(d^\pi \Vert d^{\pi_E}) + \varepsilon$;
3. $\mathrm{KL}(D^\pi \Vert D^{\pi_E}) \le \varepsilon / (1 - \gamma)$;
4. if the rewards $r(s, a)$ lie in $[0, 1]$ and $V^\pi, V^{\pi_E}$ are the discounted values, then
   $(1 - \gamma) \bigl|\sum_s \mu(s) V^\pi(s) - \sum_s \mu(s) V^{\pi_E}(s)\bigr| \le
   \sqrt{\varepsilon / (2 (1 - \gamma))}$.

Source: derived here. Background: J. Ho and S. Ermon, *Generative Adversarial Imitation
Learning*, NIPS 2016 (not read; unverified). -/
theorem occupancy_kl (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {π πE : S → A → ℝ}
    (hπ : IsRowStochastic π) (hπE : IsRowStochastic πE) {μ : S → ℝ} (hμ0 : ∀ s, 0 ≤ μ s)
    (hμ1 : ∑ s, μ s = 1)
    (hac : ∀ s a, 0 < stateOccupancy hM hγ0 hγ1 hπ μ s → πE s a = 0 → π s a = 0) :
    kl (stateOccupancy hM hγ0 hγ1 hπ μ) (stateOccupancy hM hγ0 hγ1 hπE μ) ≤
      γ / (1 - γ) * policyGap hM hγ0 hγ1 hπ πE μ ∧
    kl (occupancy M γ hM hγ0 hγ1 π hπ μ) (occupancy M γ hM hγ0 hγ1 πE hπE μ) =
      kl (stateOccupancy hM hγ0 hγ1 hπ μ) (stateOccupancy hM hγ0 hγ1 hπE μ) +
        policyGap hM hγ0 hγ1 hπ πE μ ∧
    kl (occupancy M γ hM hγ0 hγ1 π hπ μ) (occupancy M γ hM hγ0 hγ1 πE hπE μ) ≤
      policyGap hM hγ0 hγ1 hπ πE μ / (1 - γ) ∧
    ((∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) →
      (1 - γ) * |∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s -
        ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 πE hπE s| ≤
          √(policyGap hM hγ0 hγ1 hπ πE μ / (2 * (1 - γ)))) := by
  have hu : 0 < 1 - γ := by linarith
  set x := kl (stateOccupancy hM hγ0 hγ1 hπ μ) (stateOccupancy hM hγ0 hγ1 hπE μ) with hx
  set ε := policyGap hM hγ0 hγ1 hπ πE μ with hε
  set D := occupancy M γ hM hγ0 hγ1 π hπ μ with hD
  set E := occupancy M γ hM hγ0 hγ1 πE hπE μ with hE
  have hchain : kl D E = x + ε := kl_occupancy_eq hM hγ0 hγ1 hπ hπE hμ0 hac
  have hstep : x ≤ γ * kl D E := kl_state_le hM hγ0 hγ1 hπ hπE hμ0 hac
  have h1 : x ≤ γ / (1 - γ) * ε := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hu]
    rw [hchain] at hstep
    linarith
  have h3 : kl D E ≤ ε / (1 - γ) := by
    rw [hchain, le_div_iff₀ hu]
    rw [hchain] at hstep
    linarith
  refine ⟨h1, hchain, h3, fun hr => ?_⟩
  -- Pinsker's inequality for the pair occupancies.
  have hD0 : ∀ p, 0 ≤ D p := occupancy_nonneg hM hγ0 hγ1 hπ hμ0
  have hE0 : ∀ p, 0 ≤ E p := occupancy_nonneg hM hγ0 hγ1 hπE hμ0
  have hD1 : ∑ p, D p = 1 := sum_occupancy hM hγ0 hγ1 hπ hμ1
  have hE1 : ∑ p, E p = 1 := sum_occupancy hM hγ0 hγ1 hπE hμ1
  have hpos : ∀ p, 0 < D p → 0 < E p := fun p h => by
    obtain ⟨hes, hπEs⟩ := pos_of_pos hM hγ0 hγ1 hπ hπE hμ0 hac p.1 p.2 h
    exact mul_pos hes hπEs
  have hacE : ∀ p, E p = 0 → D p = 0 := fun p hp => by
    by_contra h
    exact (hpos p ((hD0 p).lt_of_ne' h)).ne' hp
  have hpin := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support D E hD0 hE0
    hD1 hE1 hacE
  have hklsum : ∑ p, D p * Real.log (D p / E p) = kl D E := by
    refine sum_congr rfl fun p _ => ?_
    rcases (hD0 p).lt_or_eq with h | h
    · rw [Real.log_div h.ne' (hpos p h).ne']
    · rw [← h, zero_mul, zero_mul]
  rw [hklsum] at hpin
  -- The normalized values are the mean rewards under the pair occupancies.
  have hV : (1 - γ) * (∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s -
      ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 πE hπE s) =
      ∑ p, (D p - E p) * (M.reward p.1 p.2 - 1 / 2) := by
    rw [sum_mul_stochPolicyValue hM hγ0 hγ1 hπ, sum_mul_stochPolicyValue hM hγ0 hγ1 hπE]
    have e1 : ∑ p, (D p - E p) * (M.reward p.1 p.2 - 1 / 2) =
        ∑ p, D p * M.reward p.1 p.2 - ∑ p, E p * M.reward p.1 p.2 -
          (∑ p, D p - ∑ p, E p) / 2 := by
      simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_div, mul_one_div]
    rw [e1, hD1, hE1]
    field_simp
    ring
  have hTV : |∑ p, (D p - E p) * (M.reward p.1 p.2 - 1 / 2)| ≤ (∑ p, |D p - E p|) / 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_div]
    refine sum_le_sum fun p _ => ?_
    rw [abs_mul]
    have : |M.reward p.1 p.2 - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hr p.1 p.2]
    nlinarith [abs_nonneg (D p - E p)]
  have hT0 : 0 ≤ ∑ p, |D p - E p| := sum_nonneg fun p _ => abs_nonneg _
  rw [← abs_of_pos hu, ← abs_mul, abs_of_pos hu, hV]
  refine hTV.trans (Real.le_sqrt_of_sq_le ?_)
  have hkl : kl D E ≤ ε / (1 - γ) := h3
  have : ε / (2 * (1 - γ)) = (ε / (1 - γ)) / 2 := by field_simp
  rw [this]
  nlinarith

/-! ### The factor cannot be improved -/

section Sharp

-- Two states and two actions: in state `0`, action `0` stays and action `1` leaves for the
-- absorbing state `1`.
private def leaveMDP : MDP (Fin 2) (Fin 2) ℝ where
  reward _ _ := 0
  prob s a s' := if s = 0 ∧ a = 0 then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 else 0)

-- This process is stochastic.
private lemma leaveMDP_stochastic : leaveMDP.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [leaveMDP]
    split_ifs <;> norm_num
  · simp only [leaveMDP, Fin.sum_univ_two]
    split_ifs <;> simp_all

-- The policy that leaves state `0` with probability `p` and is uniform in state `1`.
private noncomputable def leavePolicy (p : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun s a => if s = 0 then (if a = 0 then 1 - p else p) else 1 / 2

-- The leaving policy is a policy.
private lemma leavePolicy_row {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsRowStochastic (leavePolicy p) := by
  refine ⟨fun s a => ?_, fun s => ?_⟩
  · simp only [leavePolicy]
    split_ifs <;> linarith
  · fin_cases s <;> simp [leavePolicy, Fin.sum_univ_two]

-- The state occupancies of the leaving policy from state `0`.
private lemma leave_occupancy {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    stateOccupancy leaveMDP_stochastic hγ0 hγ1 (leavePolicy_row hp0 hp1) (Pi.single 0 1) 0 =
      (1 - γ) / (1 - γ + γ * p) ∧
    stateOccupancy leaveMDP_stochastic hγ0 hγ1 (leavePolicy_row hp0 hp1) (Pi.single 0 1) 1 =
      γ * p / (1 - γ + γ * p) := by
  set d := stateOccupancy leaveMDP_stochastic hγ0 hγ1 (leavePolicy_row hp0 hp1)
    (Pi.single (0 : Fin 2) (1 : ℝ)) with hd
  have hμ0 : ∀ s : Fin 2, 0 ≤ (Pi.single 0 1 : Fin 2 → ℝ) s := fun s => by
    by_cases h : s = 0
    · subst h; simp
    · simp [h]
  have hμ1 : ∑ s : Fin 2, (Pi.single 0 1 : Fin 2 → ℝ) s = 1 := by simp
  have hf := flow leaveMDP_stochastic hγ0 hγ1 (leavePolicy_row hp0 hp1) hμ0 0
  rw [← hd] at hf
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, leaveMDP, leavePolicy] at hf
  norm_num at hf
  have hs := sum_stateOccupancy leaveMDP_stochastic hγ0 hγ1 (leavePolicy_row hp0 hp1) hμ1
  rw [← hd, Fin.sum_univ_two] at hs
  have hden : 0 < 1 - γ + γ * p := by nlinarith
  have h0 : d 0 = (1 - γ) / (1 - γ + γ * p) := by
    rw [eq_div_iff hden.ne']
    linarith
  refine ⟨h0, ?_⟩
  rw [eq_div_iff hden.ne']
  have : d 1 = 1 - d 0 := by linarith
  rw [this, h0]
  field_simp
  ring


-- `log 2` lies between `1/2` and `1`.
private lemma log_two_bounds : 1 / 2 < Real.log 2 ∧ Real.log 2 < 1 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

-- The relative entropy of the leaving laws `(1 - 2x, 2x)` and `(1 - x, x)` lies between
-- `x (2 log 2 - 1)` and `x (2 log 2 - 1 + 2x)`.
private lemma leave_kl_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 4) :
    x * (2 * Real.log 2 - 1) ≤
      (1 - 2 * x) * (Real.log (1 - 2 * x) - Real.log (1 - x)) +
        2 * x * (Real.log (2 * x) - Real.log x) ∧
    (1 - 2 * x) * (Real.log (1 - 2 * x) - Real.log (1 - x)) +
        2 * x * (Real.log (2 * x) - Real.log x) ≤ x * (2 * Real.log 2 - 1 + 2 * x) := by
  have ha : 0 < 1 - 2 * x := by linarith
  have hb : 0 < 1 - x := by linarith
  have h2x : Real.log (2 * x) - Real.log x = Real.log 2 := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    ring
  rw [h2x, ← Real.log_div ha.ne' hb.ne']
  have hy : 0 < (1 - 2 * x) / (1 - x) := div_pos ha hb
  have hlo := Real.one_sub_inv_le_log_of_pos hy
  have hhi := Real.log_le_sub_one_of_pos hy
  have e1 : 1 - ((1 - 2 * x) / (1 - x))⁻¹ = -x / (1 - 2 * x) := by
    field_simp
    ring
  have e2 : (1 - 2 * x) / (1 - x) - 1 = -x / (1 - x) := by
    field_simp
    ring
  rw [e1] at hlo
  rw [e2] at hhi
  have l1 : (1 - 2 * x) * (-x / (1 - 2 * x)) = -x := by field_simp
  have l2 : (1 - 2 * x) * (-x / (1 - x)) ≤ -x + 2 * x ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hb]
    nlinarith
  have m1 := mul_le_mul_of_nonneg_left hlo ha.le
  have m2 := mul_le_mul_of_nonneg_left hhi ha.le
  rw [l1] at m1
  constructor <;> nlinarith

-- A lower bound for the relative entropy of the state occupancies of the two leaving policies.
private lemma leave_occ_kl_lower {γ x : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hx0 : 0 < x) :
    γ * x * ((2 * Real.log 2 - 1) * (1 - γ) - 2 * x) /
        ((1 - γ + γ * (2 * x)) * (1 - γ + γ * x)) ≤
      (1 - γ) / (1 - γ + γ * (2 * x)) * (Real.log ((1 - γ) / (1 - γ + γ * (2 * x))) -
        Real.log ((1 - γ) / (1 - γ + γ * x))) +
      γ * (2 * x) / (1 - γ + γ * (2 * x)) * (Real.log (γ * (2 * x) / (1 - γ + γ * (2 * x))) -
        Real.log (γ * x / (1 - γ + γ * x))) := by
  have hu : 0 < 1 - γ := by linarith
  have hA : 0 < 1 - γ + γ * (2 * x) := by positivity
  have hB : 0 < 1 - γ + γ * x := by positivity
  obtain ⟨hL1, hL2⟩ := log_two_bounds
  rcases hγ0.lt_or_eq with hγ | hγ
  · have hγx : 0 < γ * x := mul_pos hγ hx0
    rw [Real.log_div hu.ne' hA.ne', Real.log_div hu.ne' hB.ne',
      Real.log_div (by positivity) hA.ne', Real.log_div hγx.ne' hB.ne',
      show γ * (2 * x) = 2 * (γ * x) by ring, Real.log_mul (by norm_num) hγx.ne']
    -- The value is `log (B / A) + 2 γ x log 2 / A`.
    have hval : (1 - γ) / (1 - γ + 2 * (γ * x)) * (Real.log (1 - γ) -
        Real.log (1 - γ + 2 * (γ * x)) - (Real.log (1 - γ) - Real.log (1 - γ + γ * x))) +
        2 * (γ * x) / (1 - γ + 2 * (γ * x)) * (Real.log 2 + Real.log (γ * x) -
          Real.log (1 - γ + 2 * (γ * x)) - (Real.log (γ * x) - Real.log (1 - γ + γ * x))) =
        Real.log ((1 - γ + γ * x) / (1 - γ + 2 * (γ * x))) +
          2 * (γ * x) * Real.log 2 / (1 - γ + 2 * (γ * x)) := by
      have hA' : 0 < 1 - γ + 2 * (γ * x) := by linarith
      rw [Real.log_div hB.ne' hA'.ne']
      field_simp
      ring
    rw [hval]
    have hA' : 0 < 1 - γ + 2 * (γ * x) := by linarith
    have hr : 0 < (1 - γ + γ * x) / (1 - γ + 2 * (γ * x)) := div_pos hB hA'
    have hl := Real.one_sub_inv_le_log_of_pos hr
    have e1 : 1 - ((1 - γ + γ * x) / (1 - γ + 2 * (γ * x)))⁻¹ = -(γ * x) / (1 - γ + γ * x) := by
      field_simp
      ring
    rw [e1] at hl
    have hsum : γ * x * ((2 * Real.log 2 - 1) * (1 - γ) - 2 * x) /
        ((1 - γ + 2 * (γ * x)) * (1 - γ + γ * x)) ≤
        -(γ * x) / (1 - γ + γ * x) + 2 * (γ * x) * Real.log 2 / (1 - γ + 2 * (γ * x)) := by
      rw [div_add_div _ _ hB.ne' hA'.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 ≤ (1 - γ + γ * x) * (1 - γ + 2 * (γ * x)) := by positivity
      have hnum : γ * x * ((2 * Real.log 2 - 1) * (1 - γ) - 2 * x) ≤
          -(γ * x) * (1 - γ + 2 * (γ * x)) + (1 - γ + γ * x) * (2 * (γ * x) * Real.log 2) := by
        have hg : γ * (1 - Real.log 2) ≤ 1 := by nlinarith
        have hprod : 0 ≤ γ * x * x * (1 - γ * (1 - Real.log 2)) :=
          mul_nonneg (mul_nonneg hγx.le hx0.le) (sub_nonneg.2 hg)
        nlinarith
      have e : (1 - γ + 2 * (γ * x)) * (1 - γ + γ * x) =
          (1 - γ + γ * x) * (1 - γ + 2 * (γ * x)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hnum hpos
    linarith
  · subst hγ
    simp

-- The choice of the leaving probability: for every `c < γ / (1 - γ)` some small `x` makes the
-- bounds above beat `c`.
private lemma sharp_witness {γ c : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hc : c < γ / (1 - γ)) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 / 12 ∧ ∀ k : ℝ, x * (2 * Real.log 2 - 1) ≤ k →
      k ≤ x * (2 * Real.log 2 - 1 + 2 * x) →
      c * ((1 - γ) / (1 - γ + γ * (2 * x)) * k) <
        γ * x * ((2 * Real.log 2 - 1) * (1 - γ) - 2 * x) /
          ((1 - γ + γ * (2 * x)) * (1 - γ + γ * x)) := by
  obtain ⟨hL1, hL2⟩ := log_two_bounds
  have hu : 0 < 1 - γ := by linarith
  have hκ0 : 0 < 2 * Real.log 2 - 1 := by linarith
  have hκ1 : 2 * Real.log 2 - 1 < 1 := by linarith
  set κ := 2 * Real.log 2 - 1 with hκ
  set u := 1 - γ with hu_def
  set t := max 0 (c * u / γ) with ht_def
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t < 1 := by
    rw [ht_def, max_lt_iff]
    refine ⟨one_pos, ?_⟩
    rcases hγ0.lt_or_eq with hγ | hγ
    · rw [div_lt_one hγ]
      have := (lt_div_iff₀ hu).1 hc
      linarith
    · rw [← hγ, div_zero]
      exact one_pos
  have h1t : 0 < 1 - t := by linarith
  refine ⟨(1 - t) * κ * u / 12, by positivity, ?_, fun k hk_lo hk_hi => ?_⟩
  · have : (1 - t) * κ * u ≤ 1 := by
      have h1 : (1 - t) * κ ≤ 1 := by nlinarith
      have h2 : u ≤ 1 := by linarith
      nlinarith [mul_nonneg h1t.le hκ0.le]
    linarith
  set x := (1 - t) * κ * u / 12 with hx_def
  have hx0 : 0 < x := by positivity
  have hA : 0 < u + γ * (2 * x) := by positivity
  have hB : 0 < u + γ * x := by positivity
  have h2x : 2 * x ≤ κ * u := by
    rw [hx_def]
    nlinarith [mul_pos hκ0 hu]
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk_lo
  rcases lt_or_ge c 0 with hc0 | hc0
  · -- A negative factor: the left side is negative and the right side is not.
    have hl : c * (u / (u + γ * (2 * x)) * k) < 0 :=
      mul_neg_of_neg_of_pos hc0 (mul_pos (div_pos hu hA) hk0)
    have hr : 0 ≤ γ * x * (κ * u - 2 * x) / ((u + γ * (2 * x)) * (u + γ * x)) := by
      have : 0 ≤ κ * u - 2 * x := by linarith
      positivity
    linarith
  · -- A nonnegative factor: then `γ > 0` and `c u = t γ`.
    have hγ : 0 < γ := by
      rcases hγ0.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_div] at hc
        linarith
    have hcu : c * u = t * γ := by
      have htc : t = c * u / γ := by
        rw [ht_def]
        exact max_eq_right (by positivity)
      rw [htc]
      field_simp
    have hγ1' : γ ≤ 1 := by linarith
    have hkey2 : t * (κ + 2 * x) * (u + γ * x) < κ * u - 2 * x := by
      have hb : κ * γ + 2 * u + 2 * γ * x ≤ 4 := by nlinarith
      have hb0 : 0 ≤ κ * γ + 2 * u + 2 * γ * x := by positivity
      have h1 : t * x * (κ * γ + 2 * u + 2 * γ * x) ≤ 4 * x := by
        calc t * x * (κ * γ + 2 * u + 2 * γ * x) ≤ 1 * x * 4 :=
              mul_le_mul (mul_le_mul_of_nonneg_right ht1.le hx0.le) hb hb0 (by positivity)
          _ = 4 * x := by ring
      have h2 : 6 * x < (1 - t) * κ * u := by
        have : 0 < (1 - t) * κ * u := by positivity
        rw [hx_def]
        linarith
      have e : t * (κ + 2 * x) * (u + γ * x) =
          t * κ * u + t * x * (κ * γ + 2 * u + 2 * γ * x) := by ring
      nlinarith
    calc c * (u / (u + γ * (2 * x)) * k)
        ≤ c * (u / (u + γ * (2 * x)) * (x * (κ + 2 * x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_hi (div_pos hu hA).le) hc0
      _ = γ * x * (t * (κ + 2 * x) * (u + γ * x)) / ((u + γ * (2 * x)) * (u + γ * x)) := by
          rw [show c * (u / (u + γ * (2 * x)) * (x * (κ + 2 * x))) =
            c * u * x * (κ + 2 * x) / (u + γ * (2 * x)) by ring, hcu]
          field_simp
      _ < γ * x * (κ * u - 2 * x) / ((u + γ * (2 * x)) * (u + γ * x)) := by
          apply div_lt_div_of_pos_right _ (by positivity)
          exact mul_lt_mul_of_pos_left hkey2 (by positivity)

/-- **The factor $\gamma / (1 - \gamma)$ cannot be improved.** Let $0 \le \gamma < 1$ and
$c < \gamma / (1 - \gamma)$. There are a Markov decision process with two states and two actions,
with initial state $0$, and two stationary policies $\pi, \pi_E$, with $\pi_E(a \mid s) > 0$ for
all $s, a$, such that, with $d^\pi$, $d^{\pi_E}$ the normalized discounted occupancies of the
states, $\mathrm{KL}(q \Vert r) = \sum q (\log q - \log r)$ and
$\varepsilon = \sum_s d^\pi(s)\, \mathrm{KL}(\pi(\cdot \mid s) \Vert \pi_E(\cdot \mid s))$,

1. $\varepsilon > 0$, and
2. $\mathrm{KL}(d^\pi \Vert d^{\pi_E}) > c\, \varepsilon$.

Source: derived here. Background: J. Ho and S. Ermon, *Generative Adversarial Imitation
Learning*, NIPS 2016 (not read; unverified). -/
theorem occupancy_kl_sharp {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {c : ℝ} (hc : c < γ / (1 - γ)) :
    ∃ (M : MDP (Fin 2) (Fin 2) ℝ) (hM : M.Stochastic) (π πE : Fin 2 → Fin 2 → ℝ)
      (hπ : IsRowStochastic π) (hπE : IsRowStochastic πE),
      (∀ s a, 0 < πE s a) ∧ 0 < policyGap hM hγ0 hγ1 hπ πE (Pi.single 0 1) ∧
      c * policyGap hM hγ0 hγ1 hπ πE (Pi.single 0 1) <
        kl (stateOccupancy hM hγ0 hγ1 hπ (Pi.single 0 1))
          (stateOccupancy hM hγ0 hγ1 hπE (Pi.single 0 1)) := by
  obtain ⟨x, hx0, hx1, hwit⟩ := sharp_witness hγ0 hγ1 hc
  have h2x0 : (0 : ℝ) ≤ 2 * x := by linarith
  have h2x1 : 2 * x ≤ 1 := by linarith
  have hx1' : x ≤ 1 := by linarith
  have hπ := leavePolicy_row h2x0 h2x1
  have hπE := leavePolicy_row hx0.le hx1'
  refine ⟨leaveMDP, leaveMDP_stochastic, leavePolicy (2 * x), leavePolicy x, hπ, hπE, ?_⟩
  obtain ⟨hd0, hd1⟩ := leave_occupancy hγ0 hγ1 h2x0 h2x1
  obtain ⟨he0, he1⟩ := leave_occupancy hγ0 hγ1 hx0.le hx1'
  have hk : kl (leavePolicy (2 * x) 0) (leavePolicy x 0) =
      (1 - 2 * x) * (Real.log (1 - 2 * x) - Real.log (1 - x)) +
        2 * x * (Real.log (2 * x) - Real.log x) := by
    simp [kl, leavePolicy, Fin.sum_univ_two]
  have hk1 : kl (leavePolicy (2 * x) 1) (leavePolicy x 1) = 0 := by
    simp [kl, leavePolicy]
  obtain ⟨hk_lo, hk_hi⟩ := leave_kl_bounds hx0 (by linarith)
  have hgap : policyGap leaveMDP_stochastic hγ0 hγ1 hπ (leavePolicy x) (Pi.single 0 1) =
      (1 - γ) / (1 - γ + γ * (2 * x)) *
        ((1 - 2 * x) * (Real.log (1 - 2 * x) - Real.log (1 - x)) +
          2 * x * (Real.log (2 * x) - Real.log x)) := by
    rw [policyGap, Fin.sum_univ_two, hk, hk1, hd0, mul_zero, add_zero]
  have hKL : kl (stateOccupancy leaveMDP_stochastic hγ0 hγ1 hπ (Pi.single 0 1))
      (stateOccupancy leaveMDP_stochastic hγ0 hγ1 hπE (Pi.single 0 1)) =
      (1 - γ) / (1 - γ + γ * (2 * x)) * (Real.log ((1 - γ) / (1 - γ + γ * (2 * x))) -
        Real.log ((1 - γ) / (1 - γ + γ * x))) +
      γ * (2 * x) / (1 - γ + γ * (2 * x)) * (Real.log (γ * (2 * x) / (1 - γ + γ * (2 * x))) -
        Real.log (γ * x / (1 - γ + γ * x))) := by
    rw [kl, Fin.sum_univ_two, hd0, hd1, he0, he1]
  have hlow := leave_occ_kl_lower hγ0 hγ1 hx0
  have hu : 0 < 1 - γ := by linarith
  have hA : 0 < 1 - γ + γ * (2 * x) := by positivity
  obtain ⟨hL1, -⟩ := log_two_bounds
  refine ⟨fun s a => ?_, ?_, ?_⟩
  · fin_cases s <;> fin_cases a <;> simp [leavePolicy] <;> linarith
  · rw [hgap]
    exact mul_pos (div_pos hu hA) (lt_of_lt_of_le (by nlinarith) hk_lo)
  · rw [hgap, hKL]
    exact lt_of_lt_of_le (hwit _ hk_lo hk_hi) hlow

end Sharp

end Cslib.Algorithms.Lean.MarkovDecision.OccupancyRelativeEntropy
