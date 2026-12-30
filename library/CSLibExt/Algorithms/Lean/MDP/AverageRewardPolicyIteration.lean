/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.AverageReward
import MathlibExt.Probability.FiniteMarkovChainConvergence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Policy iteration for average rewards

For a finite stochastic Markov decision process in which the chain of every deterministic
stationary policy has exactly one stationary distribution, policy iteration for the long-run
average reward evaluates a policy `μ` by its gain `g` and bias `h`, the solution of
`g + h = r_μ + P_μ h` whose stationary average `∑ d_μ(s) h(s)` is zero, and improves it greedily
for `h`, keeping the current action where it is already greedy. The evaluation exists and is
unique, the gain does not decrease, the bias does not decrease when the gain stays equal, and if
neither changes the policy is greedy for its own bias, so that the average-reward optimality
equation (`IsACOE`) holds and the policy attains the optimal average reward `optimalGain`
(`average_reward_policy_improvement`). Policy iteration therefore stops, after fewer steps than
there are deterministic policies, at an optimal policy (`average_reward_policy_iteration`).

## References

* [B. Van Roy, *Markov Decision Processes, Lecture Notes 06: Policy Iteration*, MS&E 235A,
  Stanford University, 2025][vanroy2025policyiteration] (read: Section 4, Theorems 5, 7 and 8).
* [J. Huang, *Recent Progress on the Complexity of Solving Markov Decision Processes*, Cornell
  ORIE survey, 2014][huang2014progress] (read: Section 1.3.4).
* R. A. Howard, *Dynamic Programming and Markov Processes*, MIT Press, 1960 (not read;
  unverified).
* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley,
  1994 (not read; unverified).
-/

@[expose] public section

open Finset Module

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

variable {S A : Type u} [Fintype S] [Nonempty S] {M : MDP S A ℝ}

-- A stationary distribution of the chain of the deterministic policy `μ`.
private def IsStat (M : MDP S A ℝ) (μ : S → A) (d : S → ℝ) : Prop :=
  (∀ x, 0 ≤ d x) ∧ ∑ x, d x = 1 ∧ ∀ y, ∑ x, d x * M.prob x (μ x) y = d y

-- Every nonempty set of states that the chain of `μ` cannot leave carries a stationary
-- distribution: `exists_stationary` for the chain sent from outside the set to one of its
-- states.
private theorem exists_isStat_of_closed (hM : M.Stochastic) (μ : S → A) {Z : Set S} {z₀ : S}
    (hz₀ : z₀ ∈ Z) (hZ : ∀ x ∈ Z, ∀ y, M.prob x (μ x) y ≠ 0 → y ∈ Z) :
    ∃ d, IsStat M μ d ∧ ∀ y ∉ Z, d y = 0 := by
  classical
  set Q : Matrix S S ℝ := Matrix.of fun x y =>
    if x ∈ Z then M.prob x (μ x) y else if y = z₀ then 1 else 0
  have hQ : Q ∈ Matrix.rowStochastic ℝ S := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [Q, Matrix.of_apply]
      split_ifs
      · exact hM.1 _ _ _
      · norm_num
      · norm_num
    · simp only [Q, Matrix.of_apply]
      split_ifs
      · exact hM.2 _ _
      · simp
  obtain ⟨d, hd0, hd1, hdQ⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hQ
  have hdQ' : ∀ y, ∑ x, d x * Q x y = d y := fun y => by
    simpa [Matrix.vecMul, dotProduct] using congrFun hdQ y
  have hout : ∀ y ∉ Z, d y = 0 := fun y hy => by
    rw [← hdQ' y]
    refine sum_eq_zero fun x _ => ?_
    simp only [Q, Matrix.of_apply]
    split_ifs with hx hyz
    · have : M.prob x (μ x) y = 0 := by
        by_contra h
        exact hy (hZ x hx y h)
      rw [this, mul_zero]
    · exact absurd (hyz ▸ hz₀) hy
    · rw [mul_zero]
  refine ⟨d, ⟨hd0, hd1, fun y => ?_⟩, hout⟩
  rw [← hdQ' y]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ Z
  · simp [Q, hx]
  · simp [hout x hx]

private theorem exists_isStat (hM : M.Stochastic) (μ : S → A) : ∃ d, IsStat M μ d :=
  (exists_isStat_of_closed hM μ (Set.mem_univ (Classical.arbitrary S))
    fun _ _ _ _ => Set.mem_univ _).imp fun _ h => h.1

-- Under a stationary distribution, averaging `P_μ f` is averaging `f`.
omit [Nonempty S] in
private theorem sum_mul_sum_prob {μ : S → A} {d : S → ℝ} (hd : IsStat M μ d) (f : S → ℝ) :
    ∑ x, d x * ∑ y, M.prob x (μ x) y * f y = ∑ y, d y * f y := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  exact sum_congr rfl fun y _ => by rw [hd.2.2 y]

-- If the stationary distribution is unique, a function `u` with `P_μ u ≤ u` is minimal on its
-- support: the set where `u` is minimal cannot be left, so it carries the stationary
-- distribution.
private theorem eq_inf'_of_superharmonic (hM : M.Stochastic) {μ : S → A}
    (hU : ∀ d d', IsStat M μ d → IsStat M μ d' → d = d') {d : S → ℝ} (hd : IsStat M μ d)
    {u : S → ℝ} (hu : ∀ x, ∑ y, M.prob x (μ x) y * u y ≤ u x) {y : S} (hy : d y ≠ 0) :
    u y = univ.inf' univ_nonempty u := by
  set m := univ.inf' univ_nonempty u
  have hm : ∀ x, m ≤ u x := fun x => inf'_le _ (mem_univ x)
  obtain ⟨z₀, -, hz₀⟩ := exists_mem_eq_inf' univ_nonempty u
  have hclosed : ∀ x ∈ {x | u x = m}, ∀ y, M.prob x (μ x) y ≠ 0 → y ∈ {x | u x = m} := by
    intro x hx y hy
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hnn : ∀ y' ∈ univ, 0 ≤ M.prob x (μ x) y' * (u y' - m) := fun y' _ =>
      mul_nonneg (hM.1 _ _ _) (sub_nonneg.2 (hm y'))
    have hsum : ∑ y', M.prob x (μ x) y' * (u y' - m) = 0 := by
      refine le_antisymm ?_ (sum_nonneg hnn)
      have e : ∑ y', M.prob x (μ x) y' * (u y' - m) = ∑ y', M.prob x (μ x) y' * u y' - m := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hM.2 x (μ x), one_mul]
      rw [e]
      linarith [hu x]
    rcases mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hnn).1 hsum y (mem_univ y)) with h | h
    · exact absurd h hy
    · linarith
  obtain ⟨d', hd', hd'0⟩ := exists_isStat_of_closed hM μ (Z := {x | u x = m}) hz₀.symm hclosed
  rw [hU d d' hd hd'] at hy
  by_contra hne
  exact hy (hd'0 y hne)

-- If the stationary distribution is unique, the functions `u` with `P_μ u = u` are constant.
private theorem eq_of_harmonic (hM : M.Stochastic) {μ : S → A}
    (hU : ∀ d d', IsStat M μ d → IsStat M μ d' → d = d') {u : S → ℝ}
    (hu : ∀ x, ∑ y, M.prob x (μ x) y * u y = u x) (x y : S) : u x = u y := by
  obtain ⟨d, hd⟩ := exists_isStat hM μ
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, d y₀ ≠ 0 := by
    by_contra h
    push Not at h
    have := hd.2.1
    simp [h] at this
  have hmin := eq_inf'_of_superharmonic hM hU hd (fun x => (hu x).le) hy₀
  have hmax := eq_inf'_of_superharmonic hM hU hd (u := fun x => -u x) (fun x => by
    simp only [mul_neg, sum_neg_distrib, hu x, le_refl]) hy₀
  have key : ∀ z, u z = u y₀ := fun z => by
    have h1 : univ.inf' univ_nonempty u ≤ u z := inf'_le _ (mem_univ z)
    have h2 : univ.inf' univ_nonempty (fun x => -u x) ≤ -u z := inf'_le (fun x => -u x)
      (mem_univ z)
    linarith
  rw [key x, key y]

-- The gain of an evaluation is the stationary average of the rewards.
omit [Nonempty S] in
private theorem gain_eq {μ : S → A} {d : S → ℝ} (hd : IsStat M μ d) {g : ℝ} {h : S → ℝ}
    (heval : ∀ s, g + h s = M.reward s (μ s) + ∑ y, M.prob s (μ s) y * h y) :
    g = ∑ s, d s * M.reward s (μ s) := by
  have e : ∑ s, d s * (g + h s) =
      ∑ s, d s * (M.reward s (μ s) + ∑ y, M.prob s (μ s) y * h y) :=
    sum_congr rfl fun s _ => by rw [heval s]
  simp only [mul_add, sum_add_distrib, sum_mul_sum_prob hd] at e
  rw [← sum_mul, hd.2.1, one_mul] at e
  linarith

-- Existence of the evaluation, by rank-nullity: `u ↦ u - P_μ u` has the constants as kernel, so
-- its range is the hyperplane of functions with stationary average zero.
private theorem exists_eval (hM : M.Stochastic) {μ : S → A}
    (hU : ∀ d d', IsStat M μ d → IsStat M μ d' → d = d') :
    ∃ (g : ℝ) (h : S → ℝ), (∀ s, g + h s = M.reward s (μ s) + ∑ y, M.prob s (μ s) y * h y) ∧
      ∀ d, IsStat M μ d → ∑ s, d s * h s = 0 := by
  obtain ⟨d, hd⟩ := exists_isStat hM μ
  set g := ∑ s, d s * M.reward s (μ s)
  set L : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun u x => u x - ∑ y, M.prob x (μ x) y * u y
      map_add' := fun u v => by
        funext x
        simp only [Pi.add_apply, mul_add, sum_add_distrib]
        ring
      map_smul' := fun c u => by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_sum]
        congr 1
        exact sum_congr rfl fun y _ => by ring }
  set φ : (S → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ x, d x * v x
      map_add' := fun u v => by simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun y _ => by ring }
  -- the kernel of `L` lies in the constants
  have hker : LinearMap.ker L ≤ Submodule.span ℝ {fun _ => (1 : ℝ)} := fun u hu => by
    have hu' : ∀ x, ∑ y, M.prob x (μ x) y * u y = u x := fun x => by
      have := congrFun (LinearMap.mem_ker.1 hu) x
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      linarith
    obtain ⟨x₀⟩ := ‹Nonempty S›
    refine Submodule.mem_span_singleton.2 ⟨u x₀, funext fun x => ?_⟩
    simp [eq_of_harmonic hM hU hu' x₀ x]
  -- the range of `L` lies in the kernel of `φ`
  have hrange : LinearMap.range L ≤ LinearMap.ker φ := by
    rintro _ ⟨u, rfl⟩
    simp only [LinearMap.mem_ker, φ, L, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, sum_sub_distrib,
      sum_mul_sum_prob hd, sub_self]
  have hφ : LinearMap.range φ = ⊤ := by
    refine eq_top_iff.2 fun c _ => ⟨fun _ => c, ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← sum_mul, hd.2.1, one_mul]
  have hdim : finrank ℝ (LinearMap.ker φ) ≤ finrank ℝ (LinearMap.range L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ, finrank_top, finrank_self] at h2
    have h3 : finrank ℝ (LinearMap.ker L) ≤ 1 :=
      (Submodule.finrank_mono hker).trans ((finrank_span_le_card _).trans (by simp))
    omega
  have heq := Submodule.eq_of_le_of_finrank_le hrange hdim
  -- `r_μ - g` has stationary average zero, so it is `L h₀` for some `h₀`
  have hv : (fun x => M.reward x (μ x) - g) ∈ LinearMap.range L := by
    rw [heq, LinearMap.mem_ker]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, sum_sub_distrib]
    rw [← sum_mul, hd.2.1, one_mul, sub_self]
  obtain ⟨h₀, hh₀⟩ := hv
  set c := ∑ y, d y * h₀ y
  refine ⟨g, fun x => h₀ x - c, fun s => ?_, fun d' hd' => ?_⟩
  · have := congrFun hh₀ s
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at this
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hM.2 s (μ s), one_mul]
    linarith
  · rw [hU d' d hd' hd]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hd.2.1, one_mul]
    exact sub_self _

-- Uniqueness of the evaluation: the gains are both the stationary average of the rewards, and the
-- difference of the biases is harmonic, hence constant, hence zero.
private theorem eval_unique (hM : M.Stochastic) {μ : S → A}
    (hU : ∀ d d', IsStat M μ d → IsStat M μ d' → d = d') {g g' : ℝ} {h h' : S → ℝ}
    (he : ∀ s, g + h s = M.reward s (μ s) + ∑ y, M.prob s (μ s) y * h y)
    (hn : ∀ d, IsStat M μ d → ∑ s, d s * h s = 0)
    (he' : ∀ s, g' + h' s = M.reward s (μ s) + ∑ y, M.prob s (μ s) y * h' y)
    (hn' : ∀ d, IsStat M μ d → ∑ s, d s * h' s = 0) : g' = g ∧ h' = h := by
  obtain ⟨d, hd⟩ := exists_isStat hM μ
  have hg : g' = g := by rw [gain_eq hd he, gain_eq hd he']
  refine ⟨hg, ?_⟩
  have hu : ∀ x, ∑ y, M.prob x (μ x) y * (h' y - h y) = h' x - h x := fun x => by
    simp only [mul_sub, sum_sub_distrib]
    linarith [he x, he' x]
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have hc : ∀ x, h' x - h x = h' x₀ - h x₀ := fun x =>
    eq_of_harmonic hM hU (u := fun x => h' x - h x) hu x x₀
  have h0 : h' x₀ - h x₀ = 0 := by
    have e : ∑ s, d s * (h' s - h s) = 0 := by
      simp only [mul_sub, sum_sub_distrib, hn d hd, hn' d hd, sub_self]
    simp only [hc, ← sum_mul, hd.2.1, one_mul] at e
    exact e
  funext x
  linarith [hc x]

variable [Fintype A] [Nonempty A]

-- One step of policy improvement.
private theorem improve (hM : M.Stochastic)
    (hU : ∀ μ d d', IsStat M μ d → IsStat M μ d' → d = d') {μ μ' : S → A} {g g' : ℝ}
    {h h' : S → ℝ}
    (he : ∀ s, g + h s = M.reward s (μ s) + ∑ y, M.prob s (μ s) y * h y)
    (hn : ∀ d, IsStat M μ d → ∑ s, d s * h s = 0)
    (hgr : ∀ s, qValue M 1 h s (μ' s) = bellman M 1 h s)
    (htie : ∀ s, qValue M 1 h s (μ s) = bellman M 1 h s → μ' s = μ s)
    (he' : ∀ s, g' + h' s = M.reward s (μ' s) + ∑ y, M.prob s (μ' s) y * h' y)
    (hn' : ∀ d, IsStat M μ' d → ∑ s, d s * h' s = 0) :
    g ≤ g' ∧ (g' = g → h ≤ h') ∧ (g' = g → h' = h → IsACOE M g h ∧ IsGreedySelector M h μ) := by
  -- the gain of the improvement over the evaluation equation of `μ`
  set ψ : S → ℝ := fun s => qValue M 1 h s (μ' s) - (g + h s)
  have hqμ : ∀ s, qValue M 1 h s (μ s) = g + h s := fun s => by
    simp only [qValue, one_mul]
    exact (he s).symm
  have hψ0 : ∀ s, 0 ≤ ψ s := fun s => by
    have := Finset.le_sup' (qValue M 1 h s) (mem_univ (μ s))
    simp only [ψ, sub_nonneg, ← hqμ s, hgr s]
    exact this
  obtain ⟨d', hd'⟩ := exists_isStat hM μ'
  have hψsum : ∑ s, d' s * ψ s = g' - g := by
    have e : ∀ s, ψ s = M.reward s (μ' s) + ∑ y, M.prob s (μ' s) y * h y - g - h s := fun s => by
      simp only [ψ, qValue, one_mul]
      ring
    simp only [e, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, sum_mul_sum_prob hd']
    rw [← gain_eq hd' he', ← sum_mul, hd'.2.1, one_mul]
    ring
  have h1 : g ≤ g' := by
    have := sum_nonneg fun s (_ : s ∈ univ) => mul_nonneg (hd'.1 s) (hψ0 s)
    linarith
  -- the bias difference `u` satisfies `u = ψ + (g - g') + P_μ' u`
  have hu : ∀ s, h' s - h s = ψ s + (g - g') + ∑ y, M.prob s (μ' s) y * (h' y - h y) := by
    intro s
    simp only [ψ, qValue, one_mul, mul_sub, sum_sub_distrib]
    linarith [he' s]
  have h2 : g' = g → h ≤ h' := by
    intro hgg s
    -- on the support of `d'`, `ψ = 0`, so `μ' = μ` there and `d'` is stationary for `μ` too
    have hψ : ∀ s, d' s ≠ 0 → ψ s = 0 := fun s hs => by
      have hz := (sum_eq_zero_iff_of_nonneg fun s (_ : s ∈ univ) =>
        mul_nonneg (hd'.1 s) (hψ0 s)).1 (by rw [hψsum, hgg, sub_self]) s (mem_univ s)
      exact (mul_eq_zero.1 hz).resolve_left hs
    have hμ : ∀ s, d' s ≠ 0 → μ' s = μ s := fun s hs => by
      refine htie s ?_
      have := hψ s hs
      simp only [ψ, sub_eq_zero] at this
      rw [hqμ s, ← this, hgr s]
    have hd'μ : IsStat M μ d' := ⟨hd'.1, hd'.2.1, fun y => by
      rw [← hd'.2.2 y]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : d' x = 0
      · simp [hx]
      · rw [hμ x hx]⟩
    -- `u` is minimal on the support of `d'`, and its stationary average is zero
    have hsup : ∀ x, ∑ y, M.prob x (μ' x) y * (h' y - h y) ≤ h' x - h x := fun x => by
      linarith [hu x, hψ0 x]
    have hmin := fun y (hy : d' y ≠ 0) =>
      eq_inf'_of_superharmonic hM (hU μ') hd' (u := fun x => h' x - h x) hsup hy
    set m := univ.inf' univ_nonempty fun x => h' x - h x
    have havg : ∑ x, d' x * (h' x - h x) = m := by
      have e : ∑ x, d' x * (h' x - h x) = ∑ x, d' x * m := sum_congr rfl fun x _ => by
        by_cases hx : d' x = 0
        · simp [hx]
        · rw [hmin x hx]
      rw [e, ← sum_mul, hd'.2.1, one_mul]
    have hm0 : m = 0 := by
      rw [← havg]
      simp only [mul_sub, sum_sub_distrib, hn' d' hd', hn d' hd'μ, sub_self]
    have : m ≤ h' s - h s := inf'_le (fun x => h' x - h x) (mem_univ s)
    linarith
  refine ⟨h1, h2, fun hgg hhh => ?_⟩
  -- if nothing changes, `ψ = 0`: the evaluation equation is the optimality equation
  have hψ : ∀ s, ψ s = 0 := fun s => by
    have := hu s
    simp only [hhh, hgg, sub_self, mul_zero, sum_const_zero, add_zero] at this
    linarith
  have hacoe : IsACOE M g h := fun s => by
    have := hψ s
    simp only [ψ, sub_eq_zero] at this
    rw [← this, hgr s]
  exact ⟨hacoe, fun s => by rw [hqμ s, hacoe s]⟩

variable [DecidableEq S]

/-- **Policy improvement for average rewards.** Let $M$ be a Markov decision process with a nonempty
finite set of states and a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $P(s, a, y)$, nonnegative and summing to one over $y$. For a deterministic stationary
policy $\mu$ write $P_\mu(x, y) = P(x, \mu(x), y)$ and $r_\mu(x) = r(x, \mu(x))$, and assume that
for every $\mu$ the chain $P_\mu$ has exactly one stationary distribution $d_\mu$. Call a number $g$
and a function $h$ an evaluation of $\mu$ if $g + h(s) = r_\mu(s) + \sum_y P_\mu(s, y) h(y)$ for
every state $s$ and $\sum_s d_\mu(s) h(s) = 0$. Then:

0. every policy $\mu$ has exactly one evaluation $(g_\mu, h_\mu)$;
1. if $\mu'$ maximizes $r(s, a) + \sum_y P(s, a, y) h_\mu(y)$ over $a$ in every state $s$, and
   $\mu'(s) = \mu(s)$ whenever $\mu(s)$ is a maximizer, then $g_\mu \le g_{\mu'}$;
2. if moreover $g_{\mu'} = g_\mu$, then $h_\mu \le h_{\mu'}$;
3. if moreover $h_{\mu'} = h_\mu$, then $\mu' = \mu$, the pair $(g_\mu, h_\mu)$ solves the
   average-reward optimality equation
   $g_\mu + h_\mu(s) = \max_a \bigl(r(s, a) + \sum_y P(s, a, y) h_\mu(y)\bigr)$, $g_\mu$ is the
   optimal long-run average reward, and $\mu$ attains it from every initial state.

Source: Theorems 5 and 7 of [B. Van Roy, *Markov Decision Processes, Lecture Notes 06: Policy
Iteration*, MS&E 235A, Stanford University, 2025][vanroy2025policyiteration] (read), where Theorem
5 comes with an argument for the existence only, and Theorem 7 without a proof and for any finite
model, with a gain that may depend on the state; and Section 1.3.4 of [J. Huang, *Recent Progress
on the Complexity of Solving Markov Decision Processes*, Cornell ORIE survey,
2014][huang2014progress] (read), which proves that the gain is the stationary average of the
rewards and states 1 and 2 after Puterman, *Markov Decision Processes*, Wiley, 1994 (not read;
unverified). Derived here: the proofs, from the uniqueness of the stationary distributions:
existence of the evaluation by counting dimensions, and 2 from the fact that the difference of the
biases is minimal on the support of the stationary distribution of $\mu'$, where $\mu'$ agrees
with $\mu$. -/
theorem average_reward_policy_improvement (hM : M.Stochastic)
    (hU : ∀ (μ : S → A) (d d' : S → ℝ), (∀ x, 0 ≤ d x) → ∑ x, d x = 1 →
      (∀ y, ∑ x, d x * M.prob x (μ x) y = d y) → (∀ x, 0 ≤ d' x) → ∑ x, d' x = 1 →
      (∀ y, ∑ x, d' x * M.prob x (μ x) y = d' y) → d = d') :
    (∀ μ : S → A, ∃ (g : ℝ) (h : S → ℝ),
      ((∀ s, g + h s = M.reward s (μ s) + ∑ y, M.prob s (μ s) y * h y) ∧
        ∀ d : S → ℝ, (∀ x, 0 ≤ d x) → ∑ x, d x = 1 →
          (∀ y, ∑ x, d x * M.prob x (μ x) y = d y) → ∑ s, d s * h s = 0) ∧
      ∀ (g' : ℝ) (h' : S → ℝ),
        (∀ s, g' + h' s = M.reward s (μ s) + ∑ y, M.prob s (μ s) y * h' y) →
        (∀ d : S → ℝ, (∀ x, 0 ≤ d x) → ∑ x, d x = 1 →
          (∀ y, ∑ x, d x * M.prob x (μ x) y = d y) → ∑ s, d s * h' s = 0) →
        g' = g ∧ h' = h) ∧
    ∀ (μ μ' : S → A) (g g' : ℝ) (h h' : S → ℝ),
      (∀ s, g + h s = M.reward s (μ s) + ∑ y, M.prob s (μ s) y * h y) →
      (∀ d : S → ℝ, (∀ x, 0 ≤ d x) → ∑ x, d x = 1 →
        (∀ y, ∑ x, d x * M.prob x (μ x) y = d y) → ∑ s, d s * h s = 0) →
      (∀ s, qValue M 1 h s (μ' s) = bellman M 1 h s) →
      (∀ s, qValue M 1 h s (μ s) = bellman M 1 h s → μ' s = μ s) →
      (∀ s, g' + h' s = M.reward s (μ' s) + ∑ y, M.prob s (μ' s) y * h' y) →
      (∀ d : S → ℝ, (∀ x, 0 ≤ d x) → ∑ x, d x = 1 →
        (∀ y, ∑ x, d x * M.prob x (μ' x) y = d y) → ∑ s, d s * h' s = 0) →
      g ≤ g' ∧ (g' = g → h ≤ h') ∧
        (g' = g → h' = h → μ' = μ ∧ IsACOE M g h ∧ g = optimalGain M hM ∧
          ∀ s₀, upperGain M hM (HistoryPolicy.ofStationary μ) s₀ = optimalGain M hM) := by
  have hU' : ∀ μ d d', IsStat M μ d → IsStat M μ d' → d = d' := fun μ d d' hd hd' =>
    hU μ d d' hd.1 hd.2.1 hd.2.2 hd'.1 hd'.2.1 hd'.2.2
  refine ⟨fun μ => ?_, fun μ μ' g g' h h' he hn hgr htie he' hn' => ?_⟩
  · obtain ⟨g, h, he, hn⟩ := exists_eval hM (hU' μ)
    refine ⟨g, h, ⟨he, fun d hd0 hd1 hd => hn d ⟨hd0, hd1, hd⟩⟩, fun g' h' he' hn' =>
      eval_unique hM (hU' μ) he hn he' fun d hd => hn' d hd.1 hd.2.1 hd.2.2⟩
  · obtain ⟨h1, h2, h3⟩ := improve hM hU' he (fun d hd => hn d hd.1 hd.2.1 hd.2.2) hgr htie he'
      fun d hd => hn' d hd.1 hd.2.1 hd.2.2
    refine ⟨h1, h2, fun hgg hhh => ?_⟩
    obtain ⟨hacoe, hgreedy⟩ := h3 hgg hhh
    obtain ⟨-, -, hopt, hgain⟩ := average_reward_verification_of_isGreedySelector hM hacoe hgreedy
    exact ⟨funext fun s => htie s (hgreedy s), hacoe, hopt, hgain⟩

/-- **In a finite Markov decision process where every deterministic stationary policy has a unique
stationary distribution, average-reward policy iteration terminates at an optimal policy if it keeps
the current action whenever it maximizes.** Let $M$ be a Markov decision process with a nonempty
finite set $S$ of states, a nonempty finite set $A$ of actions, real rewards $r(s, a)$ and
transition probabilities $P(x, a, y)$, nonnegative and summing to one over $y$, in which, for every
deterministic stationary policy $\mu$, the chain $P_\mu(x, y) = P(x, \mu(x), y)$ has exactly one
stationary distribution $d_\mu$. Let $\mu_0, \mu_1, \dots$ be a sequence of such policies, $(g_k,
h_k)$ the evaluation of $\mu_k$ (the solution of $g_k + h_k(s) = r(s, \mu_k(s)) + \sum_y
P_{\mu_k}(s, y) h_k(y)$ with $\sum_s d_{\mu_k}(s) h_k(s) = 0$), and assume that $\mu_{k+1}(s)$
maximizes $r(s, a) + \sum_y P(s, a, y) h_k(y)$ over $a$, with $\mu_{k+1}(s) = \mu_k(s)$ whenever
$\mu_k(s)$ is a maximizer. Then $g_k \le g_{k+1}$, and $h_k \le h_{k+1}$ when $g_{k+1} = g_k$.
Moreover there is an index $K$ smaller than the number $|A|^{|S|}$ of deterministic policies such
that: the policy changes at every step before $K$, and the pair $(g_k, h_k)$ increases strictly
($g_k < g_{k+1}$, or $g_k = g_{k+1}$ and $h_k \le h_{k+1}$ with $h_k \ne h_{k+1}$); $\mu_k = \mu_K$
for every $k \ge K$; $(g_K, h_K)$ solves the average-reward optimality equation; and $g_K$ is the
optimal long-run average reward, which $\mu_K$ attains from every initial state.

Source: Theorem 8 of [B. Van Roy, *Markov Decision Processes, Lecture Notes 06: Policy Iteration*,
MS&E 235A, Stanford University, 2025][vanroy2025policyiteration] (read) and the paragraph after it,
and Section 1.3.4 of [J. Huang, *Recent Progress on the Complexity of Solving Markov Decision
Processes*, Cornell ORIE survey, 2014][huang2014progress] (read), where it is deduced in words from
the improvement property and the finite number of policies, and where a change of policy at equal
gains is stated to give a larger bias, after M. L. Puterman, *Markov Decision Processes*, Wiley,
1994, Sections 8.6.2–8.6.3 (not read; unverified). Derived here: the proof. -/
theorem average_reward_policy_iteration (hM : M.Stochastic)
    (hU : ∀ (μ : S → A) (d d' : S → ℝ), (∀ x, 0 ≤ d x) → ∑ x, d x = 1 →
      (∀ y, ∑ x, d x * M.prob x (μ x) y = d y) → (∀ x, 0 ≤ d' x) → ∑ x, d' x = 1 →
      (∀ y, ∑ x, d' x * M.prob x (μ x) y = d' y) → d = d')
    (μ : ℕ → S → A) (g : ℕ → ℝ) (h : ℕ → S → ℝ)
    (heval : ∀ k s, g k + h k s = M.reward s (μ k s) + ∑ y, M.prob s (μ k s) y * h k y)
    (hnorm : ∀ k (d : S → ℝ), (∀ x, 0 ≤ d x) → ∑ x, d x = 1 →
      (∀ y, ∑ x, d x * M.prob x (μ k x) y = d y) → ∑ s, d s * h k s = 0)
    (hgreedy : ∀ k s, qValue M 1 (h k) s (μ (k + 1) s) = bellman M 1 (h k) s)
    (htie : ∀ k s, qValue M 1 (h k) s (μ k s) = bellman M 1 (h k) s → μ (k + 1) s = μ k s) :
    (∀ k, g k ≤ g (k + 1) ∧ (g (k + 1) = g k → h k ≤ h (k + 1))) ∧
    ∃ K < Fintype.card (S → A),
      (∀ k < K, μ (k + 1) ≠ μ k ∧ (g k < g (k + 1) ∨ (g (k + 1) = g k ∧ h k < h (k + 1)))) ∧
      (∀ k ≥ K, μ k = μ K) ∧ IsACOE M (g K) (h K) ∧ g K = optimalGain M hM ∧
      ∀ s₀, upperGain M hM (HistoryPolicy.ofStationary (μ K)) s₀ = optimalGain M hM := by
  obtain ⟨hev, himp⟩ := average_reward_policy_improvement hM hU
  have step := fun k => himp (μ k) (μ (k + 1)) (g k) (g (k + 1)) (h k) (h (k + 1)) (heval k)
    (hnorm k) (hgreedy k) (htie k) (heval (k + 1)) (hnorm (k + 1))
  -- equal policies have equal evaluations
  have hsame : ∀ i j, μ i = μ j → g i = g j ∧ h i = h j := fun i j hij => by
    obtain ⟨g₀, h₀, -, huniq⟩ := hev (μ j)
    have hi := huniq (g i) (h i) (hij ▸ heval i) (hij ▸ hnorm i)
    have hj := huniq (g j) (h j) (heval j) (hnorm j)
    exact ⟨hi.1.trans hj.1.symm, hi.2.trans hj.2.symm⟩
  -- a step that changes the policy increases the pair strictly
  set R : ℕ → ℕ → Prop := fun i j => g i < g j ∨ (g j = g i ∧ h i < h j)
  have hstep : ∀ k, μ (k + 1) ≠ μ k → R k (k + 1) := fun k hne => by
    obtain ⟨h1, h2, h3⟩ := step k
    by_cases hgg : g (k + 1) = g k
    · refine Or.inr ⟨hgg, lt_of_le_of_ne (h2 hgg) fun hhh => hne (h3 hgg hhh.symm).1⟩
    · exact Or.inl (lt_of_le_of_ne h1 (Ne.symm hgg))
  have hR_ne : ∀ i j, R i j → μ i ≠ μ j := fun i j hR hij => by
    obtain ⟨hg, hh⟩ := hsame i j hij
    rcases hR with hlt | ⟨-, hlt⟩
    · exact hlt.ne hg
    · exact hlt.ne hh
  have hR_trans : ∀ i j l, R i j → R j l → R i l := fun i j l hij hjl => by
    rcases hij with hij | ⟨hij, hij'⟩ <;> rcases hjl with hjl | ⟨hjl, hjl'⟩
    · exact Or.inl (hij.trans hjl)
    · exact Or.inl (hjl ▸ hij)
    · exact Or.inl (hij ▸ hjl)
    · exact Or.inr ⟨hjl.trans hij, hij'.trans hjl'⟩
  -- along steps that change the policy, the pair increases strictly
  have hchain : ∀ K, (∀ k < K, μ (k + 1) ≠ μ k) → ∀ i j, i < j → j ≤ K → R i j := by
    intro K hK i j hij hjK
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij' | rfl
      · exact hR_trans i j (j + 1) (ih hij' (by omega)) (hstep j (hK j (by omega)))
      · exact hstep i (hK i (by omega))
  -- the policy stops changing
  have hstop : ∃ k, μ (k + 1) = μ k := by
    by_contra hcon
    push Not at hcon
    exact not_injective_infinite_finite μ (Function.Injective.of_lt_imp_ne fun i j hij =>
      hR_ne i j (hchain j (fun k _ => hcon k) i j hij le_rfl))
  classical
  set K := Nat.find hstop
  have hK : ∀ k < K, μ (k + 1) ≠ μ k := fun k hk => Nat.find_min hstop hk
  have hKstop : μ (K + 1) = μ K := Nat.find_spec hstop
  -- at `K` the evaluation does not change, so the policy is greedy for its own bias
  obtain ⟨hgK, hhK⟩ := hsame (K + 1) K hKstop
  obtain ⟨-, -, hfin⟩ := step K
  obtain ⟨-, hacoe, hopt, hgain⟩ := hfin hgK hhK
  have hgrK : ∀ s, qValue M 1 (h K) s (μ K s) = bellman M 1 (h K) s := fun s => by
    have := hgreedy K s
    rwa [hKstop] at this
  have hlater : ∀ n, μ (K + n) = μ K := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨-, hh⟩ := hsame (K + n) K ih
      funext s
      rw [← add_assoc, htie (K + n) s (by rw [ih, hh]; exact hgrK s), ih]
  -- fewer than `|A| ^ |S|` steps, as the policies before `K` are distinct
  have hcard : K < Fintype.card (S → A) := by
    have hinj : Function.Injective fun i : Fin (K + 1) => μ i :=
      Function.Injective.of_lt_imp_ne fun i j hij => hR_ne i j (hchain K hK i j hij (by omega))
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    omega
  refine ⟨fun k => ⟨(step k).1, (step k).2.1⟩, K, hcard, fun k hk => ⟨hK k hk, hstep k (hK k hk)⟩,
    fun k hk => ?_, hacoe, hopt, hgain⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact hlater n

end Cslib.Algorithms.Lean.MarkovDecision
