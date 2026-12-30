/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
public import CSLibExt.MachineLearning.StochasticApproximation.AsyncIteration

/-!
# Asynchronous iterations: one factor of the modulus per sweep

An asynchronous iteration updates, at each time `t`, the coordinates in a set `U_t` of states by
an operator `F` and keeps the others: `x_{t+1}(s) = F(x_t)(s)` for `s ∈ U_t` and
`x_{t+1}(s) = x_t(s)` otherwise. A *sweep* is a time interval in which every state is updated at
least once. If `F` contracts towards a point `x*` with modulus `β ≤ 1` in a weighted maximum
norm, the distance to `x*` never increases and is multiplied by at most `β` over every sweep,
however often states are updated within it. For the Bellman operator of a finite discounted
Markov decision process started below its image, the iterates increase, stay below the optimal
value, and after `K` sweeps are at least the `K`-th value iterate: updating states one after the
other is at least as fast as value iteration.

## Implementation notes

The weighted maximum norm is `weightedMaxNorm ξ`, `max_s |x(s)| / ξ(s)`. The update sets are
arbitrary sets of states, and the iterates are any sequence obeying the update rule. A
Gauss–Seidel sweep along a list of states is the left fold of the one-coordinate updates. Over
a sweep the order of the times is not assumed: every state being updated in the interval forces
it unless there are no states.

## References

* D. P. Bertsekas, *Distributed dynamic programming*, IEEE Transactions on Automatic Control 27(3),
  610–616, 1982, Proposition 1 (p. 613) and its proof (p. 614) (not read; unverified).
* [D. P. Bertsekas, *Distributed asynchronous computation of fixed points*, Mathematical Programming
  27, 107–120, 1983][bertsekas1983distributed] (not read; unverified).
* D. P. Bertsekas and J. N. Tsitsiklis, *Parallel and Distributed Computation: Numerical Methods*,
  Prentice-Hall, 1989, Section 3.1.2 (Propositions 1.4 and 1.5, pp. 186–187), the proof of
  Proposition 2.1 (p. 432), Section 6.3 (p. 434) and Section 6.4 (p. 445) (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology Cslib.MachineLearning.StochasticApproximation.AsyncIteration

variable {S : Type*}

section Core

variable [Finite S]

variable {ξ : S → ℝ} {F : (S → ℝ) → S → ℝ} {β : ℝ} {U : ℕ → Set S} {x y : ℕ → S → ℝ}

-- One step of two asynchronous trajectories with the same update sets does not increase their
-- weighted distance.
private theorem dist_succ_le (hξ : ∀ s, 0 < ξ s) (hβ1 : β ≤ 1)
    (hF : ∀ t, weightedMaxNorm ξ (F (x t) - F (y t)) ≤ β * weightedMaxNorm ξ (x t - y t))
    (hxu : ∀ t s, s ∈ U t → x (t + 1) s = F (x t) s)
    (hxk : ∀ t s, s ∉ U t → x (t + 1) s = x t s)
    (hyu : ∀ t s, s ∈ U t → y (t + 1) s = F (y t) s)
    (hyk : ∀ t s, s ∉ U t → y (t + 1) s = y t s) (t : ℕ) :
    weightedMaxNorm ξ (x (t + 1) - y (t + 1)) ≤ weightedMaxNorm ξ (x t - y t) := by
  refine weightedMaxNorm_le hξ (weightedMaxNorm_nonneg hξ _) fun s => ?_
  by_cases hs : s ∈ U t
  · rw [Pi.sub_apply, hxu t s hs, hyu t s hs]
    calc |F (x t) s - F (y t) s| ≤ ξ s * weightedMaxNorm ξ (F (x t) - F (y t)) :=
          abs_le_mul_weightedMaxNorm hξ (F (x t) - F (y t)) s
      _ ≤ ξ s * (β * weightedMaxNorm ξ (x t - y t)) :=
          mul_le_mul_of_nonneg_left (hF t) (hξ s).le
      _ ≤ ξ s * weightedMaxNorm ξ (x t - y t) :=
          mul_le_mul_of_nonneg_left (by nlinarith [weightedMaxNorm_nonneg hξ (x t - y t)])
            (hξ s).le
  · rw [Pi.sub_apply, hxk t s hs, hyk t s hs]
    exact abs_le_mul_weightedMaxNorm hξ (x t - y t) s

-- Over a sweep, the weighted distance between two asynchronous trajectories is multiplied by at
-- most `β`.
private theorem dist_sweep_le (hξ : ∀ s, 0 < ξ s) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF : ∀ t, weightedMaxNorm ξ (F (x t) - F (y t)) ≤ β * weightedMaxNorm ξ (x t - y t))
    (hxu : ∀ t s, s ∈ U t → x (t + 1) s = F (x t) s)
    (hxk : ∀ t s, s ∉ U t → x (t + 1) s = x t s)
    (hyu : ∀ t s, s ∈ U t → y (t + 1) s = F (y t) s)
    (hyk : ∀ t s, s ∉ U t → y (t + 1) s = y t s) {t₀ t₁ : ℕ}
    (hsweep : ∀ s, ∃ u, t₀ ≤ u ∧ u < t₁ ∧ s ∈ U u) :
    weightedMaxNorm ξ (x t₁ - y t₁) ≤ β * weightedMaxNorm ξ (x t₀ - y t₀) := by
  have hanti : Antitone fun t => weightedMaxNorm ξ (x t - y t) :=
    antitone_nat_of_succ_le (dist_succ_le hξ hβ1 hF hxu hxk hyu hyk)
  have hD0 : 0 ≤ β * weightedMaxNorm ξ (x t₀ - y t₀) :=
    mul_nonneg hβ0 (weightedMaxNorm_nonneg hξ _)
  -- an update at a time `v ≥ t₀` brings the coordinate within `ξ s β D(t₀)`
  have hupd : ∀ s v, t₀ ≤ v → s ∈ U v →
      |x (v + 1) s - y (v + 1) s| ≤ ξ s * (β * weightedMaxNorm ξ (x t₀ - y t₀)) := by
    intro s v hv hs
    rw [hxu v s hs, hyu v s hs]
    calc |F (x v) s - F (y v) s| ≤ ξ s * weightedMaxNorm ξ (F (x v) - F (y v)) :=
          abs_le_mul_weightedMaxNorm hξ (F (x v) - F (y v)) s
      _ ≤ ξ s * (β * weightedMaxNorm ξ (x v - y v)) :=
          mul_le_mul_of_nonneg_left (hF v) (hξ s).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hanti hv) hβ0) (hξ s).le
  -- and the coordinate stays there until the end of the sweep
  have key : ∀ s u, t₀ ≤ u → s ∈ U u → ∀ t, u + 1 ≤ t →
      |x t s - y t s| ≤ ξ s * (β * weightedMaxNorm ξ (x t₀ - y t₀)) := by
    intro s u hu hsu t ht
    induction t, ht using Nat.le_induction with
    | base => exact hupd s u hu hsu
    | succ t ht ih =>
        by_cases hs : s ∈ U t
        · exact hupd s t (by omega) hs
        · rw [hxk t s hs, hyk t s hs]
          exact ih
  refine weightedMaxNorm_le hξ hD0 fun s => ?_
  obtain ⟨u, hu0, hu1, hsu⟩ := hsweep s
  exact key s u hu0 hsu t₁ hu1

end Core

section Monotone

variable {F : (S → ℝ) → S → ℝ} {U : ℕ → Set S} {x : ℕ → S → ℝ}

-- Asynchronous iteration of a monotone operator from below its image: the iterates increase,
-- stay below their image, and after `K` sweeps are at least the `K`-th iterate of the operator.
private theorem monotone_async (hF : Monotone F) (hxu : ∀ t s, s ∈ U t → x (t + 1) s = F (x t) s)
    (hxk : ∀ t s, s ∉ U t → x (t + 1) s = x t s) (h0 : x 0 ≤ F (x 0)) :
    (∀ t, x t ≤ x (t + 1) ∧ x t ≤ F (x t)) ∧
    ∀ τ : ℕ → ℕ, (∀ j s, ∃ u, τ j ≤ u ∧ u < τ (j + 1) ∧ s ∈ U u) →
      ∀ K, F^[K] (x 0) ≤ x (τ K) := by
  have hstep : ∀ t, x t ≤ F (x t) → x t ≤ x (t + 1) ∧ x (t + 1) ≤ F (x t) := fun t ht => by
    refine ⟨fun s => ?_, fun s => ?_⟩ <;> by_cases hs : s ∈ U t
    · rw [hxu t s hs]; exact ht s
    · rw [hxk t s hs]
    · rw [hxu t s hs]
    · rw [hxk t s hs]; exact ht s
  have hinv : ∀ t, x t ≤ F (x t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact (hstep t ih).2.trans (hF (hstep t ih).1)
  have hmono : Monotone x := monotone_nat_of_le_succ fun t => (hstep t (hinv t)).1
  refine ⟨fun t => ⟨(hstep t (hinv t)).1, hinv t⟩, fun τ hτ K => ?_⟩
  have hsweep : ∀ j, F (x (τ j)) ≤ x (τ (j + 1)) := fun j s => by
    obtain ⟨u, hu0, hu1, hsu⟩ := hτ j s
    calc F (x (τ j)) s ≤ F (x u) s := hF (hmono hu0) s
      _ = x (u + 1) s := (hxu u s hsu).symm
      _ ≤ x (τ (j + 1)) s := hmono (Nat.succ_le_of_lt hu1) s
  induction K with
  | zero => exact hmono (Nat.zero_le _)
  | succ K ih =>
      rw [Function.iterate_succ_apply']
      exact (hF ih).trans (hsweep K)

end Monotone

/-- **Over every sweep, the distance of an asynchronous iteration to a point towards which the map
contracts with modulus $\beta \le 1$ in a weighted maximum norm is multiplied by at most $\beta$,
and, for a map that is Lipschitz with modulus $\beta$ in this norm, a sweep in a fixed order is
Lipschitz with the same modulus.** Let $S$ be a finite set of states, $\xi$ a positive function on
$S$, and $\|u\|_\xi = \max_s |u(s)| / \xi(s)$ for real functions $u$ on $S$. Let $F$ map real
functions on $S$ to real functions on $S$ and $0 \le \beta \le 1$. Given sets $U_t \subseteq S$ of
updated states, $t = 0, 1, \dots$, call a sequence $(x_t)$ of real functions on $S$ an asynchronous
iteration of $F$ if $x_{t+1}(s) = F(x_t)(s)$ for $s \in U_t$ and $x_{t+1}(s) = x_t(s)$ for $s \notin
U_t$, and call the times $t_0 \le t < t_1$ a sweep if every state lies in some $U_t$ with $t_0 \le t
< t_1$.

1. Suppose $\|F(y) - x^*\|_\xi \le \beta \|y - x^*\|_\xi$ for every $y$. For every
   asynchronous iteration $(x_t)$:
   * $\|x_{t+1} - x^*\|_\xi \le \|x_t - x^*\|_\xi$ for every $t$;
   * $\|x_{t_1} - x^*\|_\xi \le \beta \|x_{t_0} - x^*\|_\xi$ after every sweep, even if states are
     updated several times in it;
   * if every interval $\tau_j \le t < \tau_{j+1}$ is a sweep, then
     $\|x_t - x^*\|_\xi \le \beta^K \|x_0 - x^*\|_\xi$ for every $K$ and every $t \ge \tau_K$;
   * if $\beta < 1$ and every state lies in $U_t$ for infinitely many $t$, then $x_t$ tends to
     $x^*$.
2. Suppose $\|F(y) - F(z)\|_\xi \le \beta \|y - z\|_\xi$ for all $y, z$. Let $s_1, \dots, s_n$ be
   a list of states in which every state occurs, and let $G$ update the states one after the
   other in this order: $G(y) = y_n$, where $y_0 = y$ and $y_i$ equals $y_{i-1}$ except at $s_i$,
   where it equals $F(y_{i-1})(s_i)$. Then $\|G(y) - G(z)\|_\xi \le \beta \|y - z\|_\xi$ for all
   $y, z$, and, if every state occurs exactly once, $G(y) = y$ exactly when $F(y) = y$.

Source: for $\beta < 1$, item 2 is D. P. Bertsekas and J. N. Tsitsiklis, *Parallel and Distributed
Computation: Numerical Methods*, Prentice-Hall, 1989, Section 3.1.2, p. 186, Proposition 1.4, for a
contraction in a block-maximum norm and a sweep that updates every component once, with the equality
of the fixed points in the sentence before it (not read; unverified). The bound over a sweep in item
1 is the step of the proof of Proposition 2.1, p. 432, of the same book: once the iterate lies in
the weighted maximum-norm ball $X(k)$ of Section 6.3, p. 434, it lies in $X(k+1)$ after every
component has been updated (not read; unverified); for a Gauss–Seidel sweep it is also Proposition
1.5, p. 187, the case of a pseudocontraction (not read; unverified). The convergence in item 1 is
the case without delays of the asynchronous convergence theorem of [D. P. Bertsekas, *Distributed
asynchronous computation of fixed points*, Mathematical Programming 27, 107–120,
1983][bertsekas1983distributed] (not read; unverified). Derived here: the modulus $\beta = 1$,
update sets of any size and lists with repetitions, and sweeps that start at any time.
-/
theorem weightedMaxNorm_asynchronous_iteration [Finite S] [DecidableEq S] {ξ : S → ℝ}
    (hξ : ∀ s, 0 < ξ s)
    {F : (S → ℝ) → S → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∀ xstar : S → ℝ,
      (∀ y, weightedMaxNorm ξ (F y - xstar) ≤ β * weightedMaxNorm ξ (y - xstar)) →
      ∀ (U : ℕ → Set S) (x : ℕ → S → ℝ), (∀ t s, s ∈ U t → x (t + 1) s = F (x t) s) →
        (∀ t s, s ∉ U t → x (t + 1) s = x t s) →
        (∀ t, weightedMaxNorm ξ (x (t + 1) - xstar) ≤ weightedMaxNorm ξ (x t - xstar)) ∧
        (∀ t₀ t₁, (∀ s, ∃ u, t₀ ≤ u ∧ u < t₁ ∧ s ∈ U u) →
          weightedMaxNorm ξ (x t₁ - xstar) ≤ β * weightedMaxNorm ξ (x t₀ - xstar)) ∧
        (∀ τ : ℕ → ℕ, (∀ j s, ∃ u, τ j ≤ u ∧ u < τ (j + 1) ∧ s ∈ U u) → ∀ K t, τ K ≤ t →
          weightedMaxNorm ξ (x t - xstar) ≤ β ^ K * weightedMaxNorm ξ (x 0 - xstar)) ∧
        (β < 1 → (∀ s T, ∃ t, T ≤ t ∧ s ∈ U t) → Tendsto x atTop (𝓝 xstar))) ∧
    ((∀ y z, weightedMaxNorm ξ (F y - F z) ≤ β * weightedMaxNorm ξ (y - z)) →
      ∀ L : List S, (∀ s, s ∈ L) →
        (∀ y z, weightedMaxNorm ξ (L.foldl (fun w s => Function.update w s (F w s)) y -
            L.foldl (fun w s => Function.update w s (F w s)) z) ≤
          β * weightedMaxNorm ξ (y - z)) ∧
        (L.Nodup → ∀ y, L.foldl (fun w s => Function.update w s (F w s)) y = y ↔ F y = y)) := by
  refine ⟨fun xstar hstar U x hxu hxk => ?_, fun hLip L hL => ?_⟩
  · -- contraction towards a point: compare with the constant trajectory at `x*`
    have hfix : F xstar = xstar := by
      have h0 : weightedMaxNorm ξ (xstar - xstar) ≤ 0 :=
        weightedMaxNorm_le hξ le_rfl fun s => by simp
      have h1 : weightedMaxNorm ξ (F xstar - xstar) ≤ 0 :=
        (hstar xstar).trans (mul_nonpos_of_nonneg_of_nonpos hβ0 h0)
      funext s
      have h := (abs_le_mul_weightedMaxNorm hξ (F xstar - xstar) s).trans
        (mul_le_mul_of_nonneg_left h1 (hξ s).le)
      rw [mul_zero] at h
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
    have hF : ∀ t, weightedMaxNorm ξ (F (x t) - F ((fun _ => xstar) t)) ≤
        β * weightedMaxNorm ξ (x t - (fun _ => xstar) t) := fun t => by
      simpa only [hfix] using hstar (x t)
    have hyu : ∀ t s, s ∈ U t → (fun _ => xstar) (t + 1) s = F ((fun _ => xstar) t) s :=
      fun t s _ => by simp only [hfix]
    have hyk : ∀ t s, s ∉ U t → (fun _ : ℕ => xstar) (t + 1) s = (fun _ : ℕ => xstar) t s :=
      fun _ _ _ => rfl
    have hsucc := dist_succ_le hξ hβ1 hF hxu hxk hyu hyk
    have hanti : Antitone fun t => weightedMaxNorm ξ (x t - xstar) := antitone_nat_of_succ_le hsucc
    have hsweep : ∀ t₀ t₁, (∀ s, ∃ u, t₀ ≤ u ∧ u < t₁ ∧ s ∈ U u) →
        weightedMaxNorm ξ (x t₁ - xstar) ≤ β * weightedMaxNorm ξ (x t₀ - xstar) :=
      fun t₀ t₁ h => dist_sweep_le hξ hβ0 hβ1 hF hxu hxk hyu hyk h
    have hD0 := weightedMaxNorm_nonneg hξ (x 0 - xstar)
    refine ⟨hsucc, hsweep, fun τ hτ K => ?_, fun hβ hinf => ?_⟩
    · induction K with
      | zero => exact fun t _ => by simpa using hanti (Nat.zero_le t)
      | succ K ih =>
          intro t ht
          calc weightedMaxNorm ξ (x t - xstar) ≤ weightedMaxNorm ξ (x (τ (K + 1)) - xstar) :=
                hanti ht
            _ ≤ β * weightedMaxNorm ξ (x (τ K) - xstar) := hsweep _ _ (hτ K)
            _ ≤ β * (β ^ K * weightedMaxNorm ξ (x 0 - xstar)) :=
                mul_le_mul_of_nonneg_left (ih (τ K) le_rfl) hβ0
            _ = _ := by ring
    · -- a sweep starts at every time, so the distance tends to `0`
      have hsw : ∀ t₀, ∃ t₁, ∀ s, ∃ u, t₀ ≤ u ∧ u < t₁ ∧ s ∈ U u := by
        intro t₀
        have := Fintype.ofFinite S
        choose u hu1 hu2 using fun s => hinf s t₀
        exact ⟨Finset.univ.sup u + 1, fun s =>
          ⟨u s, hu1 s, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ s)), hu2 s⟩⟩
      have hK : ∀ K : ℕ, ∃ T, ∀ t, T ≤ t →
          weightedMaxNorm ξ (x t - xstar) ≤ β ^ K * weightedMaxNorm ξ (x 0 - xstar) := by
        intro K
        induction K with
        | zero => exact ⟨0, fun t _ => by simpa using hanti (Nat.zero_le t)⟩
        | succ K ih =>
            obtain ⟨T, hT⟩ := ih
            obtain ⟨t₁, ht₁⟩ := hsw T
            refine ⟨t₁, fun t ht => ?_⟩
            calc weightedMaxNorm ξ (x t - xstar) ≤ weightedMaxNorm ξ (x t₁ - xstar) := hanti ht
              _ ≤ β * weightedMaxNorm ξ (x T - xstar) := hsweep _ _ ht₁
              _ ≤ β * (β ^ K * weightedMaxNorm ξ (x 0 - xstar)) :=
                  mul_le_mul_of_nonneg_left (hT T le_rfl) hβ0
              _ = _ := by ring
      have hD : Tendsto (fun t => weightedMaxNorm ξ (x t - xstar)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ).mul_const
          (weightedMaxNorm ξ (x 0 - xstar))
        rw [zero_mul] at hlim
        obtain ⟨K, hKε⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
        obtain ⟨T, hT⟩ := hK K
        refine ⟨T, fun t ht => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedMaxNorm_nonneg hξ _)]
        exact (hT t ht).trans_lt hKε
      refine tendsto_pi_nhds.2 fun s => ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) (by
        simpa using hD.const_mul (ξ s))
      exact abs_le_mul_weightedMaxNorm hξ (x t - xstar) s
  · -- the Gauss–Seidel sweep, as an asynchronous iteration updating `s_{t+1}` at time `t`
    set f : (S → ℝ) → S → S → ℝ := fun w s => Function.update w s (F w s) with hf
    let U : ℕ → Set S := fun t => {s | L[t]? = some s}
    let traj : (S → ℝ) → ℕ → S → ℝ := fun y t => (L.take t).foldl f y
    have hu : ∀ y t s, s ∈ U t → traj y (t + 1) s = F (traj y t) s := by
      intro y t s hs
      change L[t]? = some s at hs
      simp only [traj, List.take_add_one, List.foldl_append, hs, Option.toList_some,
        List.foldl_cons, List.foldl_nil, hf, Function.update_self]
    have hk : ∀ y t s, s ∉ U t → traj y (t + 1) s = traj y t s := by
      intro y t s hs
      change ¬ L[t]? = some s at hs
      cases h : L[t]? with
      | none => simp only [traj, List.take_add_one, List.foldl_append, h, Option.toList_none,
          List.foldl_nil]
      | some a =>
          have ha : s ≠ a := fun e => hs (e ▸ h)
          simp only [traj, List.take_add_one, List.foldl_append, h, Option.toList_some,
            List.foldl_cons, List.foldl_nil, hf, Function.update_of_ne ha]
    have h0 : ∀ y, traj y 0 = y := fun y => rfl
    have hlen : ∀ y, traj y L.length = L.foldl f y := fun y => by
      simp only [traj, List.take_length]
    have hsweep : ∀ s, ∃ u, 0 ≤ u ∧ u < L.length ∧ s ∈ U u := fun s => by
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (hL s)
      exact ⟨n, Nat.zero_le n, (List.getElem?_eq_some_iff.1 hn).1, hn⟩
    refine ⟨fun y z => ?_, fun hnd y => ⟨fun hG => ?_, fun hFy => ?_⟩⟩
    · have h := dist_sweep_le hξ hβ0 hβ1 (x := traj y) (y := traj z)
        (fun t => hLip (traj y t) (traj z t)) (hu y) (hk y) (hu z) (hk z) hsweep
      rwa [hlen, hlen, h0, h0] at h
    · -- if `G y = y` and every state occurs once, no coordinate ever moves
      have hconst : ∀ s a b, a ≤ b → (∀ t, a ≤ t → t < b → s ∉ U t) →
          traj y b s = traj y a s := by
        intro s a b hab h
        induction b, hab using Nat.le_induction with
        | base => rfl
        | succ b hab ih =>
            rw [hk y b s (h b hab (Nat.lt_succ_self b)), ih fun t ht htb => h t ht (by omega)]
      have hidx : ∀ s, ∃ i, i < L.length ∧ L[i]? = some s ∧ ∀ t, L[t]? = some s → t = i := by
        intro s
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (hL s)
        have hil : i < L.length := (List.getElem?_eq_some_iff.1 hi).1
        exact ⟨i, hil, hi, fun t ht =>
          ((List.Nodup.getElem?_inj hil hnd).1 (hi.trans ht.symm)).symm⟩
      have hall : ∀ j, j ≤ L.length → traj y j = y := by
        intro j hj
        funext s
        obtain ⟨i, hil, hi, huniq⟩ := hidx s
        rcases le_or_gt j i with hji | hij
        · rw [hconst s 0 j (Nat.zero_le j) fun t _ htj ht => by
            have := huniq t ht; omega]
          rfl
        · rw [← hconst s j L.length hj fun t hjt _ ht => by have := huniq t ht; omega, hlen, hG]
      funext s
      obtain ⟨i, hil, hi, -⟩ := hidx s
      have h := hu y i s hi
      rw [hall (i + 1) (by omega), hall i hil.le] at h
      exact h.symm
    · exact List.foldl_fixed' (fun s => by simp only [hf, hFy, Function.update_eq_self]) L

/-- **Asynchronous value iteration.** Let $M$ be a Markov decision process with finitely many
states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let $0 \le \gamma < 1$. Let
$T$ be the Bellman optimality operator,
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$, and $V^*$ the optimal
value. Given sets $U_t$ of updated states, let $x_{t+1}(s) = (Tx_t)(s)$ for $s \in U_t$ and
$x_{t+1}(s) = x_t(s)$ otherwise, and call the times $t_0 \le t < t_1$ a sweep if every state
lies in some $U_t$ with $t_0 \le t < t_1$.

1. If $x_0 \le Tx_0$, then for every $t$: $x_t \le x_{t+1}$, $x_t \le Tx_t$, $x_t \le V^*$, and the
   value of every policy greedy for $x_t$ (choosing in each state an action that maximizes
   $r(s, a) + \gamma \sum_{s'} P(s, a, s') x_t(s')$) is at least $x_t$. If moreover every interval
   $\tau_j \le t < \tau_{j+1}$ is a sweep, then $T^K x_0 \le x_{\tau_K}$ for every $K$.
2. If $Tx_0 \le x_0$, then for every $t$: $x_{t+1} \le x_t$, $Tx_t \le x_t$ and $V^* \le x_t$; if
   moreover every interval $\tau_j \le t < \tau_{j+1}$ is a sweep, then $x_{\tau_K} \le T^K x_0$
   for every $K$.

Inequalities between functions hold in every state. Source: without the greedy policies, the
statement is D. P. Bertsekas, *Distributed dynamic programming*, IEEE Transactions on Automatic
Control 27(3), 610–616, 1982, Proposition 1 (p. 613) and its proof (p. 614, equations (24)–(30))
(not read; unverified): from below and from above the iterates are monotone, and after the $k$-th
round they lie beyond $T^k$ of the starting point, on the side of $V^*$; also D. P. Bertsekas and J.
N. Tsitsiklis, *Parallel and Distributed Computation: Numerical Methods*, Prentice-Hall, 1989,
Section 6.4, p. 445 (not read; unverified). Derived here: the bound by the value of every greedy
policy in item 1, and rounds that are arbitrary sweeps starting at any time. -/
theorem asynchronous_valueIteration [Fintype S] {A : Type*} [Fintype A] [Nonempty A]
    {M : MDP S A ℝ}
    {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (U : ℕ → Set S) (x : ℕ → S → ℝ)
    (hxu : ∀ t s, s ∈ U t → x (t + 1) s = bellman M γ (x t) s)
    (hxk : ∀ t s, s ∉ U t → x (t + 1) s = x t s) :
    (x 0 ≤ bellman M γ (x 0) →
      (∀ t, x t ≤ x (t + 1) ∧ x t ≤ bellman M γ (x t) ∧
        (∀ π : S → A, policyBellman M γ π (x t) = bellman M γ (x t) →
          x t ≤ policyValue M γ hM hγ0 hγ1 π) ∧
        x t ≤ optimalValue M γ hM hγ0 hγ1) ∧
      ∀ τ : ℕ → ℕ, (∀ j s, ∃ u, τ j ≤ u ∧ u < τ (j + 1) ∧ s ∈ U u) →
        ∀ K, valueIteration M γ K (x 0) ≤ x (τ K)) ∧
    (bellman M γ (x 0) ≤ x 0 →
      (∀ t, x (t + 1) ≤ x t ∧ bellman M γ (x t) ≤ x t ∧ optimalValue M γ hM hγ0 hγ1 ≤ x t) ∧
      ∀ τ : ℕ → ℕ, (∀ j s, ∃ u, τ j ≤ u ∧ u < τ (j + 1) ∧ s ∈ U u) →
        ∀ K, x (τ K) ≤ valueIteration M γ K (x 0)) := by
  have hT : Monotone (bellman M γ) := fun V W h => bellman_mono hM hγ0 h
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨hstep, hK⟩ := monotone_async hT hxu hxk h0
    refine ⟨fun t => ?_, hK⟩
    have hg : ∀ π : S → A, policyBellman M γ π (x t) = bellman M γ (x t) →
        x t ≤ policyValue M γ hM hγ0 hγ1 π := fun π hπ =>
      le_policyValue_of_le_policyBellman hM hγ0 hγ1 _ (by rw [hπ]; exact (hstep t).2)
    exact ⟨(hstep t).1, (hstep t).2, hg,
      (hg _ (policyBellman_greedy _)).trans (policyValue_le_optimalValue hM hγ0 hγ1 _)⟩
  · -- from above: the same argument for `y ↦ -T(-y)` and `-x`
    have hvi : ∀ n V, valueIteration M γ (n + 1) V = bellman M γ (valueIteration M γ n V) :=
      fun n V => Function.iterate_succ_apply' _ _ _
    have hGm : Monotone fun y : S → ℝ => -bellman M γ (-y) :=
      fun y z h => neg_le_neg (hT (neg_le_neg h))
    obtain ⟨hstep, hK⟩ := monotone_async hGm (x := fun t => -x t) (U := U)
      (fun t s hs => by simp only [neg_neg, Pi.neg_apply, hxu t s hs])
      (fun t s hs => by simp only [Pi.neg_apply, hxk t s hs])
      (by rw [neg_neg]; exact neg_le_neg h0)
    have hiter : ∀ K, (fun y : S → ℝ => -bellman M γ (-y))^[K] (-x 0) =
        -valueIteration M γ K (x 0) := by
      intro K
      induction K with
      | zero => rfl
      | succ K ih =>
          rw [Function.iterate_succ_apply', ih, hvi]
          simp only [neg_neg]
    have hdown : ∀ t, x (t + 1) ≤ x t ∧ bellman M γ (x t) ≤ x t := fun t => by
      have h1 := (hstep t).1
      have h2 := (hstep t).2
      rw [neg_neg] at h2
      exact ⟨neg_le_neg_iff.1 h1, neg_le_neg_iff.1 h2⟩
    refine ⟨fun t => ⟨(hdown t).1, (hdown t).2, ?_⟩, fun τ hτ K => ?_⟩
    · -- a function above its image is above the optimal value
      have hle : ∀ n, valueIteration M γ n (x t) ≤ x t := by
        intro n
        induction n with
        | zero => exact le_rfl
        | succ n ih =>
            rw [hvi]
            exact (hT ih).trans (hdown t).2
      intro s
      exact le_of_tendsto' ((continuous_apply s).continuousAt.tendsto.comp
        (tendsto_valueIteration hM hγ0 hγ1 (x t))) fun n => hle n s
    · have h := hK τ hτ K
      rw [hiter] at h
      exact neg_le_neg_iff.1 h

end Cslib.Algorithms.Lean.MarkovDecision
