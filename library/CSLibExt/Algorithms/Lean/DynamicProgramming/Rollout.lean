/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-!
# Rollout with a base heuristic

A deterministic problem chooses decisions `u₀, …, u_{N-1}` one at a time, a partial solution being
the list of the decisions chosen so far, and pays a cost `G(u)` for each complete solution `u`.
The decisions admissible after a partial solution `y` form a finite set `A(y)`. A base heuristic
completes every partial solution `y` of length at most `N` to a complete solution `H(y)` that
extends `y`, and `J(y) = G(H(y))` is the cost of that completion. Rollout starts from the empty
solution and, at stage `k`, appends to its partial solution `y_k` an admissible decision `u` that
minimizes `J(y_k u)`.

* `rollout_cost_le`: if the heuristic is sequentially improving, that is, if
  `min_{u ∈ A(y)} J(y u) ≤ J(y)` for every partial solution `y` shorter than `N`, then the costs
  `J(y_k)` decrease along rollout and the rollout solution costs at most the heuristic's solution
  and every completion examined. Heuristics that are sequentially consistent, in particular
  heuristics that follow a policy, are sequentially improving, and so is the best of several
  sequentially improving heuristics.
* `fortifiedRollout_cost_le`: fortified rollout, which also keeps the best complete solution found
  so far, costs at most the heuristic's solution and every completion examined, for every
  heuristic.

## References

* [D. P. Bertsekas, J. N. Tsitsiklis and C. Wu, *Rollout Algorithms for Combinatorial
  Optimization*, Journal of Heuristics 3, 245–262, 1997][bertsekas1997rollout] (read: Sections 2
  to 4).
* [D. P. Bertsekas, *Constrained Multiagent Rollout and Multidimensional Assignment with the
  Auction Algorithm*, arXiv:2002.07407v2, 2020][bertsekas2020constrained] (read: Sections 2
  and 3).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Rollout

variable {U : Type*}

-- A partial solution shorter than its completion is extended by one decision of the completion.
private lemma exists_append_prefix {z w : List U} (hz : z <+: w) (hlen : z.length < w.length) :
    ∃ u, z ++ [u] <+: w := by
  obtain ⟨t, rfl⟩ := hz
  cases t with
  | nil => simp at hlen
  | cons u t => exact ⟨u, t, by simp⟩

-- Two one-decision extensions of the same partial solution that are prefixes of the same list
-- are equal.
private lemma eq_of_append_prefix {z w : List U} {u v : U} (hu : z ++ [u] <+: w)
    (hv : z ++ [v] <+: w) : u = v := by
  have h := List.prefix_of_prefix_length_le hu hv (by simp)
  have h' := h.eq_of_length (by simp)
  simpa using h'

-- The completion that appends the decision `μ` chooses, `n` times.
private lemma prefix_iterate (μ : List U → U) (n : ℕ) (z : List U) :
    z <+: (fun w => w ++ [μ w])^[n] z ∧ ((fun w => w ++ [μ w])^[n] z).length = z.length + n := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih (z ++ [μ z])
    exact ⟨(List.prefix_append z [μ z]).trans h1, by rw [h2]; simp; omega⟩

/-- **Rollout costs at most its base heuristic when the heuristic is sequentially improving.** Let
$U$ be a set of decisions and $N \ge 0$ an integer. A partial solution is a finite sequence
$y = (u_0, \dots, u_{k-1})$ of decisions, of length $k$; a complete solution is one of length $N$;
$y u$ denotes $y$ followed by the decision $u$. Let $A(y) \subseteq U$ be finite sets, the decisions
admissible after $y$, and $G$ a real function of the complete solutions, their cost. A base
heuristic $H$ sends each partial solution $y$ of length at most $N$ to a complete solution $H(y)$
that extends $y$; write $J(y) = G(H(y))$. The heuristic is *sequentially improving* if for every
partial solution $y$ of length less than $N$ there is $u \in A(y)$ with $J(y u) \le J(y)$. It is
*sequentially consistent* if for every partial solution $y$ of length less than $N$, the decision
$u$ that follows $y$ in $H(y)$ lies in $A(y)$ and satisfies $H(y u) = H(y)$. A rollout sequence is a
sequence $y_0, y_1, \dots, y_N$ of partial solutions with $y_0$ empty and, for every $k < N$,
$y_{k+1} = y_k u_k$ for some $u_k \in A(y_k)$ such that $J(y_k u_k) \le J(y_k v)$ for every
$v \in A(y_k)$. Then:

1. if $H$ is sequentially improving, every rollout sequence satisfies
   $J(y_{k+1}) \le J(y_k)$ for every $k < N$, $G(y_N) = J(y_N) \le J(y_0)$, and
   $G(y_N) \le J(y_k v)$ for every $k < N$ and every $v \in A(y_k)$;
2. if $H$ is sequentially consistent, it is sequentially improving;
3. if $\mu$ sends each partial solution $y$ of length less than $N$ to a decision
   $\mu(y) \in A(y)$, and $H(y)$ is obtained from $y$ by appending, $N - k$ times, the decision
   that $\mu$ chooses for the current partial solution, where $k$ is the length of $y$, then $H$
   is a base heuristic and is sequentially consistent;
4. if $H_i$, for $i$ in an index set $I$, send partial solutions to complete solutions, which need
   not extend them, and are sequentially improving with the costs $J_i(y) = G(H_i(y))$, and
   $H(y) = H_{\sigma(y)}(y)$ where $\sigma(y) \in I$ satisfies $J_{\sigma(y)}(y) \le J_i(y)$ for
   every $i \in I$, then $H$ is sequentially improving.

Source: [D. P. Bertsekas, J. N. Tsitsiklis and C. Wu, *Rollout Algorithms for Combinatorial
Optimization*, Journal of Heuristics 3, 245–262, 1997][bertsekas1997rollout] (read: Sections 2 to
4), on graphs: item 1 is their Proposition 2, with the cost sorting (17), by the argument of the
proof of their Proposition 1, for their Definition 2, a stronger condition that compares $J(y)$ with
$J(y u)$ for the decision $u$ that follows $y$ in $H(y)$; item 2 is the remark after that
definition; and the choice of the best heuristic in item 4 is in their Section 4.4, (22). Also [D.
P. Bertsekas, *Constrained Multiagent Rollout and Multidimensional Assignment with the Auction
Algorithm*, arXiv:2002.07407v2, 2020][bertsekas2020constrained] (read: Sections 2 and 3), for
constrained deterministic problems: its Definition 2.2 is the condition used here, item 1 is its
Proposition 2.1 and its proof, item 2 the remark after its Definition 2.2, and the remark after its
Definition 2.1 states item 3; Section 3, “Rollout Without States”, gives the formulation with
partial solutions. Derived here: the proof of item 3, and the statement of item 4 with its proof. -/
theorem rollout_cost_le (N : ℕ) (A : List U → Finset U) (G : List U → ℝ)
    (H : List U → List U) :
    ((∀ z : List U, z.length ≤ N → z <+: H z ∧ (H z).length = N) →
      (∀ z : List U, z.length < N → ∃ v ∈ A z, G (H (z ++ [v])) ≤ G (H z)) →
      ∀ y : ℕ → List U, y 0 = [] →
        (∀ k < N, ∃ u ∈ A (y k), y (k + 1) = y k ++ [u] ∧
          ∀ v ∈ A (y k), G (H (y k ++ [u])) ≤ G (H (y k ++ [v]))) →
        (∀ k < N, G (H (y (k + 1))) ≤ G (H (y k))) ∧ G (y N) = G (H (y N)) ∧
          G (y N) ≤ G (H (y 0)) ∧ ∀ k < N, ∀ v ∈ A (y k), G (y N) ≤ G (H (y k ++ [v]))) ∧
    ((∀ z : List U, z.length ≤ N → z <+: H z ∧ (H z).length = N) →
      (∀ z : List U, z.length < N → ∀ u, z ++ [u] <+: H z → u ∈ A z ∧ H (z ++ [u]) = H z) →
      ∀ z : List U, z.length < N → ∃ v ∈ A z, G (H (z ++ [v])) ≤ G (H z)) ∧
    (∀ μ : List U → U, (∀ z : List U, z.length < N → μ z ∈ A z) →
      (∀ z : List U, z.length ≤ N → H z = (fun w => w ++ [μ w])^[N - z.length] z) →
      (∀ z : List U, z.length ≤ N → z <+: H z ∧ (H z).length = N) ∧
      ∀ z : List U, z.length < N → ∀ u, z ++ [u] <+: H z → u ∈ A z ∧ H (z ++ [u]) = H z) ∧
    (∀ {I : Type*} (Hs : I → List U → List U) (σ : List U → I),
      (∀ i, ∀ z : List U, z.length < N → ∃ v ∈ A z, G (Hs i (z ++ [v])) ≤ G (Hs i z)) →
      (∀ z i, G (Hs (σ z) z) ≤ G (Hs i z)) → (∀ z, H z = Hs (σ z) z) →
      ∀ z : List U, z.length < N → ∃ v ∈ A z, G (H (z ++ [v])) ≤ G (H z)) := by
  refine ⟨fun hH hSI y hy0 hstep => ?_, fun hH hcons z hz => ?_, fun μ hμ hHμ => ?_,
    fun Hs σ hSI hσ hHσ z hz => ?_⟩
  · -- item 1
    have hlen : ∀ k ≤ N, (y k).length = k := by
      intro k hk
      induction k with
      | zero => simp [hy0]
      | succ k ih =>
        obtain ⟨u, -, hu, -⟩ := hstep k (by omega)
        rw [hu, List.length_append, ih (by omega)]
        simp
    have hdec : ∀ k < N, G (H (y (k + 1))) ≤ G (H (y k)) := by
      intro k hk
      obtain ⟨u, hu, hy, hmin⟩ := hstep k hk
      obtain ⟨v, hv, hJ⟩ := hSI (y k) (by rw [hlen k hk.le]; exact hk)
      rw [hy]
      exact (hmin v hv).trans hJ
    have hchain : ∀ j k, k + j ≤ N → G (H (y (k + j))) ≤ G (H (y k)) := by
      intro j
      induction j with
      | zero => intro k _; simp
      | succ j ih =>
        intro k hkj
        exact (hdec (k + j) (by omega)).trans (ih k (by omega))
    have hfin : G (y N) = G (H (y N)) := by
      have h := hH (y N) (hlen N le_rfl).le
      rw [← h.1.eq_of_length (by rw [h.2, hlen N le_rfl])]
    refine ⟨hdec, hfin, ?_, fun k hk v hv => ?_⟩
    · rw [hfin]
      simpa using hchain N 0 (by omega)
    · obtain ⟨u, -, hy, hmin⟩ := hstep k hk
      rw [hfin]
      calc G (H (y N)) ≤ G (H (y (k + 1))) := by
            have := hchain (N - (k + 1)) (k + 1) (by omega)
            rwa [show k + 1 + (N - (k + 1)) = N by omega] at this
        _ = G (H (y k ++ [u])) := by rw [hy]
        _ ≤ G (H (y k ++ [v])) := hmin v hv
  · -- item 2
    have h := hH z hz.le
    obtain ⟨u, hu⟩ := exists_append_prefix h.1 (by rw [h.2]; exact hz)
    obtain ⟨hA, hHu⟩ := hcons z hz u hu
    exact ⟨u, hA, by rw [hHu]⟩
  · -- item 3
    have hH : ∀ z : List U, z.length ≤ N → z <+: H z ∧ (H z).length = N := by
      intro z hz
      obtain ⟨h1, h2⟩ := prefix_iterate μ (N - z.length) z
      rw [hHμ z hz]
      exact ⟨h1, by rw [h2]; omega⟩
    refine ⟨hH, fun z hz u hu => ?_⟩
    have hsucc : H z = (fun w => w ++ [μ w])^[N - (z ++ [μ z]).length] (z ++ [μ z]) := by
      rw [hHμ z hz.le, show N - z.length = N - (z ++ [μ z]).length + 1 by simp; omega,
        Function.iterate_succ_apply]
    have hμpre : z ++ [μ z] <+: H z := by
      rw [hsucc]
      exact (prefix_iterate μ _ _).1
    have huμ : u = μ z := eq_of_append_prefix hu hμpre
    rw [huμ]
    refine ⟨hμ z hz, ?_⟩
    rw [hsucc, hHμ (z ++ [μ z]) (by simp; omega)]
  · -- item 4
    obtain ⟨v, hv, hJ⟩ := hSI (σ z) z hz
    refine ⟨v, hv, ?_⟩
    rw [hHσ, hHσ]
    exact (hσ (z ++ [v]) (σ z)).trans hJ

/-- **Fortified rollout costs at most its base heuristic.** Let $U$ be a set of decisions and
$N \ge 0$ an integer. A partial solution is a finite sequence $y = (u_0, \dots, u_{k-1})$ of
decisions, of length $k$; a complete solution is one of length $N$; $y u$ denotes $y$ followed by
the decision $u$. Let $A(y) \subseteq U$ be finite sets, the decisions admissible after $y$, and
$G$ a real function of the complete solutions, their cost. Let $H$ send each partial solution
$y$ of length at most $N$ to a complete solution $H(y)$ that extends $y$, and write
$J(y) = G(H(y))$. Let $y_0, \dots, y_N$ be partial solutions and $T_0, \dots, T_N$ complete
solutions with $y_0$ empty and $T_0 = H(y_0)$ such that, for every $k < N$, one of the following
holds:

* some $u \in A(y_k)$ satisfies $J(y_k u) \le J(y_k v)$ for every $v \in A(y_k)$ and
  $J(y_k u) < G(T_k)$, and $y_{k+1} = y_k u$ and $T_{k+1} = H(y_k u)$;
* $G(T_k) \le J(y_k v)$ for every $v \in A(y_k)$, $y_{k+1}$ is $y_k$ followed by one decision
  and extends to $T_k$, and $T_{k+1} = T_k$.

Then $T_k$ extends $y_k$ for every $k \le N$, $G(T_{k+1}) \le G(T_k)$ for every $k < N$,
$T_N = y_N$, $G(y_N) \le J(y_0)$, and $G(y_N) \le J(y_k v)$ for every $k < N$ and every
$v \in A(y_k)$.

Source: [D. P. Bertsekas, J. N. Tsitsiklis and C. Wu, *Rollout Algorithms for Combinatorial
Optimization*, Journal of Heuristics 3, 245–262, 1997][bertsekas1997rollout] (read: Sections 2
to 4), on graphs: Section 4.3 defines fortified rollout with this strict test and states its cost
sorting property. Also [D. P. Bertsekas, *Constrained Multiagent Rollout and Multidimensional
Assignment with the Auction Algorithm*, arXiv:2002.07407v2, 2020][bertsekas2020constrained] (read:
Sections 2 and 3): Section 3, “Rollout Without the Sequential Improvement Assumption – Fortified
Rollout”, replaces the tentative best trajectory when a completion of no larger cost is found,
and argues that the costs of the tentative best trajectories do not increase. -/
theorem fortifiedRollout_cost_le (N : ℕ) (A : List U → Finset U) (G : List U → ℝ)
    (H : List U → List U) (hH : ∀ z : List U, z.length ≤ N → z <+: H z ∧ (H z).length = N)
    (y T : ℕ → List U) (hy0 : y 0 = []) (hT0 : T 0 = H (y 0))
    (hstep : ∀ k < N,
      (∃ u ∈ A (y k), (∀ v ∈ A (y k), G (H (y k ++ [u])) ≤ G (H (y k ++ [v]))) ∧
        G (H (y k ++ [u])) < G (T k) ∧ y (k + 1) = y k ++ [u] ∧ T (k + 1) = H (y k ++ [u])) ∨
      ((∀ v ∈ A (y k), G (T k) ≤ G (H (y k ++ [v]))) ∧ (∃ w, y (k + 1) = y k ++ [w]) ∧
        y (k + 1) <+: T k ∧ T (k + 1) = T k)) :
    (∀ k ≤ N, y k <+: T k) ∧ (∀ k < N, G (T (k + 1)) ≤ G (T k)) ∧ T N = y N ∧
      G (y N) ≤ G (H (y 0)) ∧ ∀ k < N, ∀ v ∈ A (y k), G (y N) ≤ G (H (y k ++ [v])) := by
  -- the invariant: lengths and prefixes
  have hinv : ∀ k ≤ N, (y k).length = k ∧ y k <+: T k ∧ (T k).length = N := by
    intro k hk
    induction k with
    | zero =>
      have h := hH (y 0) (by simp [hy0])
      exact ⟨by simp [hy0], hT0 ▸ h.1, hT0 ▸ h.2⟩
    | succ k ih =>
      obtain ⟨hl, hp, hT⟩ := ih (by omega)
      rcases hstep k (by omega) with ⟨u, -, -, -, hy, hTk⟩ | ⟨-, ⟨w, hy⟩, hpre, hTk⟩
      · have hlen : (y (k + 1)).length = k + 1 := by rw [hy]; simp [hl]
        have h := hH (y k ++ [u]) (by simp [hl]; omega)
        refine ⟨hlen, ?_, ?_⟩
        · rw [hTk, hy]; exact h.1
        · rw [hTk]; exact h.2
      · have hlen : (y (k + 1)).length = k + 1 := by rw [hy]; simp [hl]
        exact ⟨hlen, hTk ▸ hpre, hTk ▸ hT⟩
  have hdec : ∀ k < N, G (T (k + 1)) ≤ G (T k) := by
    intro k hk
    rcases hstep k hk with ⟨u, -, -, hlt, -, hTk⟩ | ⟨-, -, -, hTk⟩
    · rw [hTk]; exact hlt.le
    · rw [hTk]
  have hsort : ∀ k < N, ∀ v ∈ A (y k), G (T (k + 1)) ≤ G (H (y k ++ [v])) := by
    intro k hk v hv
    rcases hstep k hk with ⟨u, -, hmin, -, -, hTk⟩ | ⟨hle, -, -, hTk⟩
    · rw [hTk]; exact hmin v hv
    · rw [hTk]; exact hle v hv
  have hchain : ∀ j k, k + j ≤ N → G (T (k + j)) ≤ G (T k) := by
    intro j
    induction j with
    | zero => intro k _; simp
    | succ j ih =>
      intro k hkj
      exact (hdec (k + j) (by omega)).trans (ih k (by omega))
  have hTN : T N = y N := by
    obtain ⟨hl, hp, hT⟩ := hinv N le_rfl
    exact (hp.eq_of_length (by rw [hl, hT])).symm
  refine ⟨fun k hk => (hinv k hk).2.1, hdec, hTN, ?_, fun k hk v hv => ?_⟩
  · rw [← hTN, ← hT0]
    simpa using hchain N 0 (by omega)
  · rw [← hTN]
    have := hchain (N - (k + 1)) (k + 1) (by omega)
    rw [show k + 1 + (N - (k + 1)) = N by omega] at this
    exact this.trans (hsort k hk v hv)

end Cslib.Algorithms.Lean.Rollout
