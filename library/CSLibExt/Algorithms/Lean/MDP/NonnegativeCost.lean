/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.FixedPoints

/-!
# Dynamic programming with nonnegative costs

A decision process has a set of states `S` (any type), a nonempty finite set of actions `A`,
costs `c s a` in `[0, ∞]` (an infinite cost forbids an action) and transition laws `P s a`, and
the total cost is not discounted. The Bellman operator is
`T J s = min_a (c s a + ∑' y, P s a y * J y)` on functions `S → [0, ∞]`, and a deterministic
stationary policy `μ : S → A` has the operator `T_μ J s = c s (μ s) + ∑' y, P s (μ s) y * J y`.
No contraction and no proper policy are assumed.

* `nonnegativeCost_optimal`: value iteration from `0` increases to `J* = ⨆ k, T^[k] 0`, which
  solves `T J* = J*` and is the least `J` with `T J ≤ J`; value iteration from any `J₀ ≤ J*`
  converges to `J*`; every policy, which may depend on the past and randomize, costs at least
  `J*` after any history; and some deterministic stationary policy costs exactly `J*`.
* `nonnegativeCost_stationary`: the cost `J_μ = ⨆ k, T_μ^[k] 0` of a deterministic stationary
  policy is the least `J` with `T_μ J ≤ J`, and `J_μ = J*` if and only if `T_μ J* = T J*`.

The cost of a policy after a history is taken as a hypothesis through its recursion over the
number of remaining steps, which determines it.

## Implementation notes

The proofs use only monotone convergence: the sums `∑' y` and the minimum over the finitely
many actions commute with limits of increasing sequences, so `T` and `T_μ` do, and value
iteration from `0` reaches the least fixed point by Kleene's fixed point theorem
(`fixedPoints.lfp_eq_sSup_iterate`).

## References

* D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time Case*,
  Academic Press, 1978 (read in the copy on the first author's web page: Sections 5.1 to 5.4, 9.1,
  9.4 and 9.5).
* R. E. Strauch, *Negative dynamic programming*, The Annals of Mathematical Statistics 37(4),
  871–890, 1966 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology
open scoped ENNReal

universe u

-- Monotone convergence for sums in `[0, ∞]`.
private theorem tsum_iSup_of_monotone {α : Type*} {F : ℕ → α → ℝ≥0∞} (hF : Monotone F) :
    ∑' y, ⨆ k, F k y = ⨆ k, ∑' y, F k y := by
  simp only [tsum_eq_iSup_sum]
  rw [iSup_comm (f := fun k s => ∑ y ∈ s, F k y)]
  exact iSup_congr fun s => ENNReal.finsetSum_iSup_of_monotone fun y i j hij => hF hij y

-- The minimum over finitely many increasing sequences commutes with their limits.
private theorem inf'_iSup_of_monotone {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → ℕ → ℝ≥0∞}
    (hg : ∀ a, Monotone (g a)) :
    Finset.univ.inf' Finset.univ_nonempty (fun a => ⨆ k, g a k) =
      ⨆ k, Finset.univ.inf' Finset.univ_nonempty fun a => g a k := by
  refine le_antisymm (le_of_forall_lt fun x hx => ?_) (iSup_le fun k =>
    Finset.le_inf' _ _ fun a _ => (Finset.inf'_le _ (Finset.mem_univ a)).trans (le_iSup (g a) k))
  rw [Finset.lt_inf'_iff] at hx
  choose K hK using fun a => lt_iSup_iff.1 (hx a (Finset.mem_univ a))
  refine lt_of_lt_of_le ?_ (le_iSup _ (Finset.univ.sup K))
  rw [Finset.lt_inf'_iff]
  exact fun a _ => (hK a).trans_le (hg a (Finset.le_sup (Finset.mem_univ a)))

-- Value iteration from `0` for a monotone operator that commutes with limits of increasing
-- sequences increases to a fixed point, which is the least `J` with `F J ≤ J`: Kleene's fixed
-- point theorem, with the supremum of a chain computed pointwise.
private theorem iterate_kleene {S : Type*} {F : (S → ℝ≥0∞) → S → ℝ≥0∞} (hmono : Monotone F)
    (hcont : ∀ f : ℕ → S → ℝ≥0∞, Monotone f →
      F (fun s => ⨆ k, f k s) = fun s => ⨆ k, F (f k) s) :
    Monotone (fun k => F^[k] 0) ∧ F (fun s => ⨆ k, F^[k] 0 s) = (fun s => ⨆ k, F^[k] 0 s) ∧
      ∀ J, F J ≤ J → (fun s => ⨆ k, F^[k] 0 s) ≤ J := by
  set f : (S → ℝ≥0∞) →o (S → ℝ≥0∞) := ⟨F, hmono⟩
  have hω : ∀ c : OmegaCompletePartialOrder.Chain (S → ℝ≥0∞),
      OmegaCompletePartialOrder.ωSup c = fun s => ⨆ k, c k s := fun c =>
    le_antisymm (OmegaCompletePartialOrder.ωSup_le _ _ fun k s => le_iSup (fun k => c k s) k)
      fun s => iSup_le fun k => OmegaCompletePartialOrder.le_ωSup c k s
  have hf : OmegaCompletePartialOrder.ωScottContinuous f :=
    OmegaCompletePartialOrder.ωScottContinuous.of_map_ωSup_of_orderHom fun c => by
      rw [hω, hω]
      exact hcont c c.monotone
  have hit : ∀ k, f^[k] ⊥ = F^[k] 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
  have hlfp : f.lfp = fun s => ⨆ k, F^[k] 0 s := by
    rw [fixedPoints.lfp_eq_sSup_iterate f hf]
    funext s
    simp only [iSup_apply, hit]
  refine ⟨hmono.monotone_iterate_of_le_map fun s => zero_le, ?_, fun J hJ => ?_⟩
  · rw [← hlfp]
    exact f.map_lfp
  · rw [← hlfp]
    exact f.lfp_le hJ

-- The properties of the two operators used by both theorems.
private theorem nonnegativeCost_props {S A : Type u} [Fintype A] [Nonempty A]
    (c : S → A → ℝ≥0∞) (P : S → A → PMF S) :
    let T : (S → ℝ≥0∞) → S → ℝ≥0∞ := fun J s =>
      Finset.univ.inf' Finset.univ_nonempty fun a => c s a + ∑' y, P s a y * J y
    let Tμ : (S → A) → (S → ℝ≥0∞) → S → ℝ≥0∞ := fun μ J s =>
      c s (μ s) + ∑' y, P s (μ s) y * J y
    (Monotone T ∧ ∀ f : ℕ → S → ℝ≥0∞, Monotone f →
      T (fun s => ⨆ k, f k s) = fun s => ⨆ k, T (f k) s) ∧
    (∀ μ, Monotone (Tμ μ) ∧ ∀ f : ℕ → S → ℝ≥0∞, Monotone f →
      Tμ μ (fun s => ⨆ k, f k s) = fun s => ⨆ k, Tμ μ (f k) s) ∧
    ∀ μ J, T J ≤ Tμ μ J := by
  intro T Tμ
  -- One action: monotone and commutes with limits of increasing sequences.
  have hone_mono : ∀ s a, Monotone fun J : S → ℝ≥0∞ => c s a + ∑' y, P s a y * J y :=
    fun s a J J' h => add_le_add le_rfl (tsum_le_tsum fun y => mul_le_mul_right (h y) _)
  have hone_cont : ∀ s a (f : ℕ → S → ℝ≥0∞), Monotone f →
      c s a + ∑' y, P s a y * ⨆ k, f k y = ⨆ k, (c s a + ∑' y, P s a y * f k y) := by
    intro s a f hf
    simp_rw [ENNReal.mul_iSup]
    rw [tsum_iSup_of_monotone (F := fun k y => P s a y * f k y)
      fun i j hij y => mul_le_mul_right (hf hij y) _, ENNReal.add_iSup]
  refine ⟨⟨fun J J' h s => Finset.inf'_mono_fun fun a _ => hone_mono s a h,
    fun f hf => funext fun s => ?_⟩,
    fun μ => ⟨fun J J' h s => hone_mono s (μ s) h, fun f hf => funext fun s =>
      hone_cont s (μ s) f hf⟩, fun μ J s => Finset.inf'_le _ (Finset.mem_univ (μ s))⟩
  · change Finset.univ.inf' _ (fun a => c s a + ∑' y, P s a y * ⨆ k, f k y) =
      ⨆ k, Finset.univ.inf' _ fun a => c s a + ∑' y, P s a y * f k y
    simp_rw [hone_cont s _ f hf]
    exact inf'_iSup_of_monotone fun a i j hij => hone_mono s a (hf hij)

-- Comparison of two such operators `F ≤ G`: if `G` and `F` agree at the limit of value iteration
-- for `F`, the two limits are equal.
private theorem iSup_iterate_eq_of {S : Type*} {F G : (S → ℝ≥0∞) → S → ℝ≥0∞}
    (hFm : Monotone F) (hFc : ∀ f : ℕ → S → ℝ≥0∞, Monotone f →
      F (fun s => ⨆ k, f k s) = fun s => ⨆ k, F (f k) s)
    (hGm : Monotone G) (hGc : ∀ f : ℕ → S → ℝ≥0∞, Monotone f →
      G (fun s => ⨆ k, f k s) = fun s => ⨆ k, G (f k) s)
    (hFG : ∀ J, F J ≤ G J) (h : G (fun s => ⨆ k, F^[k] 0 s) = F (fun s => ⨆ k, F^[k] 0 s)) :
    (fun s => ⨆ k, G^[k] 0 s) = fun s => ⨆ k, F^[k] 0 s := by
  obtain ⟨-, hF, -⟩ := iterate_kleene hFm hFc
  obtain ⟨-, -, hG⟩ := iterate_kleene hGm hGc
  have hle : ∀ k, F^[k] 0 ≤ G^[k] 0 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hFm ih).trans (hFG _)
  exact le_antisymm (hG _ (h.trans hF).le) fun s => iSup_mono fun k => hle k s

/-- **Dynamic programming with nonnegative costs.** Let $S$ be a set of states, $A$ a nonempty
finite set of actions, $c(s, a) \in [0, \infty]$ the cost of the action $a$ in the state $s$
(an infinite cost forbids the action), and $P(s, a, \cdot)$ a probability law on $S$, the law
of the next state. Costs are not discounted. For $J : S \to [0, \infty]$ let
$$(TJ)(s) = \min_{a \in A} \Big(c(s, a) + \sum_{y \in S} P(s, a, y) J(y)\Big),$$
and for a map $\mu : S \to A$ let
$(T_\mu J)(s) = c(s, \mu(s)) + \sum_y P(s, \mu(s), y) J(y)$. Let
$J^*(s) = \sup_k (T^k 0)(s)$, the limit of value iteration from $0$, which increases. Then:

1. $T J^* = J^*$, and $J^* \le J$ for every $J : S \to [0, \infty]$ with $TJ \le J$; so
   $J^*$ is the least solution of $TJ = J$;
2. for every $J_0$ with $J_0 \le J^*$ and every state $s$, $(T^k J_0)(s) \to J^*(s)$ as
   $k \to \infty$;
3. let a policy choose, after every finite history $h$ of states and actions, a probability
   law $\pi(\cdot \mid h)$ on $A$, and let $J^\pi_k(h)$ be its expected cost over the next $k$
   steps after $h$, defined by $J^\pi_0 = 0$ and
   $J^\pi_{k+1}(h) = \sum_a \pi(a \mid h) \big(c(s, a) + \sum_y P(s, a, y)
   J^\pi_k(h, a, y)\big)$, where $s$ is the last state of $h$ and $(h, a, y)$ is $h$ followed
   by $a$ and $y$; then $J^*(s) \le \sup_k J^\pi_k(h)$;
4. there is a map $\mu : S \to A$ with $\sup_k (T_\mu^k 0)(s) = J^*(s)$ for every state $s$.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time Case*,
Academic Press, 1978, Chapter 5, for policies that do not depend on the past, with
$H(s, a, J) = c(s, a) + \sum_y P(s, a, y) J(y)$ and $J_0 = 0$, which satisfy their assumptions
I, I.1 and I.2: item 1 is Proposition 5.2 (p. 73), and value iteration from $0$ and item 4 are
Proposition 5.10 (p. 86), a finite set of actions being compact. Chapter 9 gives the same
results for Borel models and policies that depend on the past and randomize (Propositions 9.8,
p. 225, 9.10, p. 226, and 9.17, p. 234). Item 2 for $J_0 \ne 0$, and the bound after an
arbitrary history in item 3, are derived here. Background: R. E. Strauch, *Negative dynamic
programming*, The Annals of Mathematical Statistics 37(4), 871–890, 1966 (not read;
unverified). -/
theorem nonnegativeCost_optimal {S A : Type u} [Fintype A] [Nonempty A] (c : S → A → ℝ≥0∞)
    (P : S → A → PMF S) :
    let T : (S → ℝ≥0∞) → S → ℝ≥0∞ := fun J s =>
      Finset.univ.inf' Finset.univ_nonempty fun a => c s a + ∑' y, P s a y * J y
    let Tμ : (S → A) → (S → ℝ≥0∞) → S → ℝ≥0∞ := fun μ J s =>
      c s (μ s) + ∑' y, P s (μ s) y * J y
    let Jstar : S → ℝ≥0∞ := fun s => ⨆ k, T^[k] 0 s
    T Jstar = Jstar ∧ (∀ J, T J ≤ J → Jstar ≤ J) ∧
    (∀ J₀, J₀ ≤ Jstar → ∀ s, Tendsto (fun k => T^[k] J₀ s) atTop (𝓝 (Jstar s))) ∧
    (∀ {available : S → Set A} (π : HistoryPolicy available)
      (Jπ : ℕ → (t : ℕ) → History S A t → ℝ≥0∞), (∀ t h, Jπ 0 t h = 0) →
      (∀ k t h, Jπ (k + 1) t h = ∑ a, π.actionLaw t h a *
        (c (History.last t h) a + ∑' y, P (History.last t h) a y *
          Jπ k (t + 1) ((h, (a, y)) : History S A (t + 1)))) →
      ∀ t h, Jstar (History.last t h) ≤ ⨆ k, Jπ k t h) ∧
    ∃ μ : S → A, (fun s => ⨆ k, (Tμ μ)^[k] 0 s) = Jstar := by
  intro T Tμ Jstar
  obtain ⟨⟨hTm, hTc⟩, hμ, hle⟩ := nonnegativeCost_props c P
  obtain ⟨hmono, hfix, hleast⟩ := iterate_kleene hTm hTc
  refine ⟨hfix, hleast, fun J₀ hJ₀ s => ?_, fun {available} π Jπ hJ0 hJ t h => ?_, ?_⟩
  · -- Value iteration from `J₀` lies between value iteration from `0` and `J*`.
    have hup : ∀ k, T^[k] J₀ ≤ Jstar := fun k =>
      (hTm.iterate k hJ₀).trans_eq (Function.iterate_fixed hfix k)
    have hlow : ∀ k, T^[k] 0 ≤ T^[k] J₀ := fun k => hTm.iterate k fun s => zero_le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_atTop_iSup fun i j hij => hmono hij s) tendsto_const_nhds
      (fun k => hlow k s) fun k => hup k s
  · -- Each step of value iteration from `0` is below the cost of the policy.
    have key : ∀ k t (h : History S A t), T^[k] 0 (History.last t h) ≤ Jπ k t h := by
      intro k
      induction k with
      | zero => intro t h; simp
      | succ k ih =>
        intro t h
        rw [hJ k t h, Function.iterate_succ_apply']
        have hsum : ∑ a, π.actionLaw t h a = 1 := by
          rw [← tsum_fintype (L := SummationFilter.unconditional A)]
          exact PMF.tsum_coe _
        calc T (T^[k] 0) (History.last t h)
            = ∑ a, π.actionLaw t h a * T (T^[k] 0) (History.last t h) := by
              rw [← Finset.sum_mul, hsum, one_mul]
          _ ≤ ∑ a, π.actionLaw t h a * (c (History.last t h) a +
              ∑' y, P (History.last t h) a y * T^[k] 0 y) :=
              Finset.sum_le_sum fun a _ => mul_le_mul_right (Finset.inf'_le _ (Finset.mem_univ a)) _
          _ ≤ _ := Finset.sum_le_sum fun a _ => mul_le_mul_right (add_le_add le_rfl
              (tsum_le_tsum fun y => mul_le_mul_right (ih (t + 1) (h, (a, y))) _)) _
    exact iSup_le fun k => (key k t h).trans (le_iSup (fun k => Jπ k t h) k)
  · -- A policy attaining the minimum in the equation of `J*`.
    choose μ _ hμeq using fun s => Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a => c s a + ∑' y, P s a y * Jstar y)
    refine ⟨μ, iSup_iterate_eq_of hTm hTc (hμ μ).1 (hμ μ).2 (hle μ) (funext fun s => ?_)⟩
    exact (hμeq s).symm

/-- **Optimality of stationary policies with nonnegative costs.** Let $S$ be a set of states,
$A$ a nonempty finite set of actions, $c(s, a) \in [0, \infty]$ the cost of the action $a$ in
the state $s$, and $P(s, a, \cdot)$ a probability law on $S$, the law of the next state; costs
are not discounted. For $J : S \to [0, \infty]$ let
$(TJ)(s) = \min_{a \in A} \big(c(s, a) + \sum_y P(s, a, y) J(y)\big)$ and
$J^*(s) = \sup_k (T^k 0)(s)$, the optimal cost. For a map $\mu : S \to A$ let
$(T_\mu J)(s) = c(s, \mu(s)) + \sum_y P(s, \mu(s), y) J(y)$ and
$J_\mu(s) = \sup_k (T_\mu^k 0)(s)$, the total cost of the deterministic stationary policy
$\mu$. Then:

1. $T_\mu J_\mu = J_\mu$, and $J_\mu \le J$ for every $J : S \to [0, \infty]$ with
   $T_\mu J \le J$;
2. $J_\mu = J^*$ if and only if $T_\mu J^* = T J^*$, that is, if and only if $\mu(s)$ attains
   the minimum in the equation $J^* = T J^*$ at every state $s$.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time Case*,
Academic Press, 1978, Chapter 5, with $H(s, a, J) = c(s, a) + \sum_y P(s, a, y) J(y)$ and
$J_0 = 0$: item 1 is Corollary 5.2.1 (p. 75), and item 2 is Proposition 5.4 (p. 78). Chapter 9
gives the same results for Borel models (Propositions 9.9 and 9.11, pp. 226–227, and 9.12,
p. 227). Background: R. E. Strauch, *Negative dynamic programming*, The Annals of Mathematical
Statistics 37(4), 871–890, 1966 (not read; unverified). -/
theorem nonnegativeCost_stationary {S A : Type u} [Fintype A] [Nonempty A] (c : S → A → ℝ≥0∞)
    (P : S → A → PMF S) (μ : S → A) :
    let T : (S → ℝ≥0∞) → S → ℝ≥0∞ := fun J s =>
      Finset.univ.inf' Finset.univ_nonempty fun a => c s a + ∑' y, P s a y * J y
    let Tμ : (S → ℝ≥0∞) → S → ℝ≥0∞ := fun J s => c s (μ s) + ∑' y, P s (μ s) y * J y
    let Jstar : S → ℝ≥0∞ := fun s => ⨆ k, T^[k] 0 s
    let Jμ : S → ℝ≥0∞ := fun s => ⨆ k, Tμ^[k] 0 s
    (Tμ Jμ = Jμ ∧ ∀ J, Tμ J ≤ J → Jμ ≤ J) ∧ (Jμ = Jstar ↔ Tμ Jstar = T Jstar) := by
  intro T Tμ Jstar Jμ
  obtain ⟨⟨hTm, hTc⟩, hμ, hle⟩ := nonnegativeCost_props c P
  obtain ⟨-, hfix, -⟩ := iterate_kleene hTm hTc
  obtain ⟨-, hfixμ, hleastμ⟩ := iterate_kleene (hμ μ).1 (hμ μ).2
  refine ⟨⟨hfixμ, hleastμ⟩, fun h => ?_, fun h => ?_⟩
  · have e : Tμ Jstar = Jstar := by
      have := hfixμ
      rw [show (fun s => ⨆ k, (fun J s => c s (μ s) + ∑' y, P s (μ s) y * J y)^[k] 0 s) =
        Jstar from h] at this
      exact this
    exact e.trans hfix.symm
  · exact iSup_iterate_eq_of hTm hTc (hμ μ).1 (hμ μ).2 (hle μ) h

end Cslib.Algorithms.Lean.MarkovDecision
