/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Open-loop planning: uniform exploration and a lower bound

An open-loop planner chooses sequences of actions without observing states. The mean reward
`μ(a_1 … a_t) ∈ [0, 1]` after the actions `a_1 … a_t` depends only on this sequence, and with a
discount `γ` the value of an infinite sequence of actions is `∑_{t ≥ 1} γ^t μ(a_1 … a_t)`
(`seqValue`). The value `V(x)` of an action `x` is the supremum of the values of the sequences
that start with `x` (`value`), and the loss of recommending `x` is `max_y V(y) - V(x)` (`loss`).

* `integral_loss_uniform_le`: uniform planning plays each of the `K^H` sequences of `H` actions
  in `m` episodes, estimates every mean reward by an average (`estimate`), and recommends the
  first action of a sequence with the largest estimated discounted sum (`score`). Its expected
  loss is at most `γ^(H+1)/(1-γ) + ∑_{t=1}^H γ^t √(2 log(2K^t)/(m K^(H-t)))`, of order
  `γ^H √(H+1)` when `m = 1` and `γ√K > 1`.
* `exists_needle_loss_ge`: a planner, adaptive and possibly random, asks queries (`SeqQuery`: a
  sequence of actions, answered by the rewards along it) and outputs an action. If it asks at
  most `M` queries when every reward is `0`, then in one of the `K^h` environments `needle b`,
  where only the sequence `b` of `h` actions is rewarded, its expected loss is at least
  `γ^h (1 - 1/K - M/K^h)`; for `M ≤ K^H` and `h = H + 2` this is at least `γ^(H+2)/4`.

Together, for `γ√K > 1` the smallest worst-case expected loss of a planner with `K^H` episodes lies
between `γ^(H+2)/4` and `C √(H+1) γ^H`, where `C` depends only on `γ` and `K`.

Planners are programs of `Cslib.FreeM`, and their queries are counted by
`Cslib.FreeM.countQueries`.

Proofs. For uniform planning, the loss is at most `γ^(H+1)/(1-γ) + 2 ∑_{t=1}^H γ^t D_t`, where
`D_t` is the largest error of an estimate over the sequences of `t` actions. Each error is an
average of `m K^(H-t)` independent centred variables with values in an interval of length `1`, so
Hoeffding's bound on their moment generating functions and the convexity of the exponential give
`E D_t ≤ √(log(2K^t)/(2 m K^(H-t)))`. For the lower bound, run the planner with every reward `0`,
and let `x₀` be its output. If no query starts with `b_1 … b_h`, the needle of `b` gives the same
answers, so the planner outputs `x₀` there too, and its loss is `γ^h` when `b_1 ≠ x₀`. At most `M`
needles start a query, and `(K - 1) K^(h-1)` needles have `b_1 ≠ x₀`.

## References

* S. Bubeck and R. Munos, *Open Loop Optimistic Planning*, COLT 2010 (not read; unverified)
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Cslib.Algorithms.Lean.OpenLoopPlanning

variable {K : ℕ}

/-! ### Values of sequences of actions -/

-- The discounted sum `∑_{t ≥ 1} γ^t μ(α_1 … α_t)` of the mean rewards along an infinite sequence
-- of actions `α`, the mean reward after the actions `α_1 … α_t` being `μ [α_1, …, α_t]`.
@[nolint docBlame]
noncomputable def seqValue (μ : List (Fin K) → ℝ) (γ : ℝ) (α : ℕ → Fin K) : ℝ :=
  ∑' t, γ ^ (t + 1) * μ (List.ofFn fun i : Fin (t + 1) ↦ α i)

-- The value `V(x) = sup {seqValue μ γ α : α_1 = x}` of the first action `x`.
@[nolint docBlame]
noncomputable def value (μ : List (Fin K) → ℝ) (γ : ℝ) (x : Fin K) : ℝ :=
  ⨆ α : {α : ℕ → Fin K // α 0 = x}, seqValue μ γ α.1

-- The loss `max_y V(y) - V(x)` of recommending the first action `x`.
@[nolint docBlame]
noncomputable def loss (μ : List (Fin K) → ℝ) (γ : ℝ) (x : Fin K) : ℝ :=
  (⨆ y, value μ γ y) - value μ γ x

/-! ### Planners as query programs -/

-- The query `play α`: play the infinite sequence of actions `α` and observe the rewards along it.
@[nolint docBlame]
inductive SeqQuery (K : ℕ) : Type → Type
  /-- Play the sequence of actions `α`; the answer is the sequence of rewards along it. -/
  | play (α : ℕ → Fin K) : SeqQuery K (ℕ → ℝ)

-- The deterministic environment with mean rewards `μ`: the answer to `play α` is
-- `t ↦ μ(α_1 … α_{t+1})`.
@[nolint docBlame]
def rewardOracle (μ : List (Fin K) → ℝ) : {ι : Type} → SeqQuery K ι → ι
  | _, .play α => fun t ↦ μ (List.ofFn fun i : Fin (t + 1) ↦ α i)

-- The environment with reward `1` after the actions `b_1 … b_h` and `0` after every other
-- sequence of actions.
@[nolint docBlame]
def needle {h : ℕ} (b : Fin h → Fin K) : List (Fin K) → ℝ :=
  fun l ↦ if l = List.ofFn b then 1 else 0

-- The sequences queried, in order, along the run of the planner `A` against `μ`.
private def queries (μ : List (Fin K) → ℝ) {β : Type} : FreeM (SeqQuery K) β → List (ℕ → Fin K)
  | .pure _ => []
  | .liftBind (.play α) cont => α :: queries μ (cont (rewardOracle μ (.play α)))

private theorem length_queries (μ : List (Fin K) → ℝ) {β : Type} (A : FreeM (SeqQuery K) β) :
    (queries μ A).length = A.countQueries (rewardOracle μ) := by
  induction A with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | play α =>
      change (α :: queries μ (cont (rewardOracle μ (.play α)))).length =
        1 + (cont (rewardOracle μ (.play α))).countQueries (rewardOracle μ)
      rw [List.length_cons, ih]
      omega

-- If `ν` answers every query of the run against `μ` as `μ` does, the run against `ν` returns the
-- same output.
private theorem eval_eq_of_agree {β : Type} (A : FreeM (SeqQuery K) β)
    {μ ν : List (Fin K) → ℝ}
    (h : ∀ α ∈ queries μ A, rewardOracle μ (.play α) = rewardOracle ν (.play α)) :
    A.eval (rewardOracle ν) = A.eval (rewardOracle μ) := by
  induction A with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | play α =>
      change ∀ α' ∈ α :: queries μ (cont (rewardOracle μ (.play α))),
        rewardOracle μ (.play α') = rewardOracle ν (.play α') at h
      have hα := h α List.mem_cons_self
      have hrest : ∀ α' ∈ queries μ (cont (rewardOracle μ (.play α))),
          rewardOracle μ (.play α') = rewardOracle ν (.play α') :=
        fun α' hα' ↦ h α' (List.mem_cons_of_mem _ hα')
      change (cont (rewardOracle ν (.play α))).eval (rewardOracle ν) =
        (cont (rewardOracle μ (.play α))).eval (rewardOracle μ)
      rw [← hα]
      exact ih _ hrest

private theorem ofFn_eq_ofFn_iff {n h : ℕ} (α : ℕ → Fin K) (b : Fin h → Fin K) :
    (List.ofFn fun i : Fin n ↦ α i) = List.ofFn b ↔ n = h ∧ ∀ i : Fin h, α i = b i := by
  constructor
  · intro heq
    have hn : n = h := by simpa using congrArg List.length heq
    subst hn
    have := List.ofFn_injective heq
    exact ⟨rfl, fun i ↦ congrFun this i⟩
  · rintro ⟨rfl, hb⟩
    congr 1
    funext i
    exact hb i

-- The value of a sequence in the needle environment.
private theorem seqValue_needle {h : ℕ} (hh : 1 ≤ h) (b : Fin h → Fin K) (γ : ℝ)
    (α : ℕ → Fin K) :
    seqValue (needle b) γ α = if ∀ i : Fin h, α i = b i then γ ^ h else 0 := by
  unfold seqValue
  rw [tsum_eq_single (h - 1)]
  · have key : (List.ofFn fun i : Fin (h - 1 + 1) ↦ α i) = List.ofFn b ↔
        ∀ i : Fin h, α i = b i := by
      rw [ofFn_eq_ofFn_iff]
      exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨by omega, h'⟩⟩
    simp only [needle]
    split_ifs with h1 h2 h2
    · rw [mul_one, show h - 1 + 1 = h by omega]
    · exact absurd (key.1 h1) h2
    · exact absurd (key.2 h2) h1
    · rw [mul_zero]
  · intro t ht
    have hne : ¬ (List.ofFn fun i : Fin (t + 1) ↦ α i) = List.ofFn b := fun hc ↦
      ht (by have := ((ofFn_eq_ofFn_iff α b).1 hc).1; omega)
    simp only [needle, hne, ↓reduceIte, mul_zero]

-- The value of a first action in the needle environment.
private theorem value_needle {h : ℕ} (hh : 1 ≤ h) (b : Fin h → Fin K) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : Fin K) :
    value (needle b) γ x = if x = b ⟨0, hh⟩ then γ ^ h else 0 := by
  unfold value
  simp only [seqValue_needle hh]
  have : Nonempty {α : ℕ → Fin K // α 0 = x} := ⟨⟨fun _ ↦ x, rfl⟩⟩
  split_ifs with hx
  · refine le_antisymm (ciSup_le fun α ↦ ?_) ?_
    · split_ifs
      · exact le_rfl
      · exact pow_nonneg hγ h
    · set β : ℕ → Fin K := fun n ↦ if hn : n < h then b ⟨n, hn⟩ else x
      have hβ0 : β 0 = x := by simp [β, hx]
      have hβ : ∀ i : Fin h, β i = b i := fun i ↦ by simp [β, i.isLt]
      refine le_trans (le_of_eq ?_) (le_ciSup (f := fun α : {α : ℕ → Fin K // α 0 = x} ↦
        if ∀ i : Fin h, α.1 i = b i then γ ^ h else 0) ?_ ⟨β, hβ0⟩)
      · simp [hβ]
      · refine ⟨γ ^ h, ?_⟩
        rintro _ ⟨α, rfl⟩
        dsimp only
        split_ifs
        · exact le_rfl
        · exact pow_nonneg hγ h
  · have h0 : ∀ α : {α : ℕ → Fin K // α 0 = x},
        (if ∀ i : Fin h, α.1 i = b i then γ ^ h else (0 : ℝ)) = 0 := fun α ↦ by
      have hnot : ¬ ∀ i : Fin h, α.1 i = b i := by
        intro hb
        have := hb ⟨0, hh⟩
        rw [show ((⟨0, hh⟩ : Fin h) : ℕ) = 0 from rfl, α.2] at this
        exact hx this
      simp only [hnot, ↓reduceIte]
    simp only [h0, ciSup_const]

-- The loss of a first action in the needle environment.
theorem loss_needle {h : ℕ} (hh : 1 ≤ h) (b : Fin h → Fin K) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : Fin K) :
    loss (needle b) γ x = if x = b ⟨0, hh⟩ then 0 else γ ^ h := by
  have hsup : (⨆ y, value (needle b) γ y) = γ ^ h := by
    simp only [value_needle hh b hγ]
    have : Nonempty (Fin K) := ⟨x⟩
    refine le_antisymm (ciSup_le fun y ↦ ?_) ?_
    · split_ifs
      · exact le_rfl
      · exact pow_nonneg hγ h
    · refine le_trans (le_of_eq ?_) (le_ciSup (f := fun y : Fin K ↦
        if y = b ⟨0, hh⟩ then γ ^ h else 0) (Set.finite_range _).bddAbove (b ⟨0, hh⟩))
      simp
  unfold loss
  rw [hsup, value_needle hh b hγ]
  split_ifs <;> ring

private theorem loss_needle_nonneg {h : ℕ} (hh : 1 ≤ h) (b : Fin h → Fin K) {γ : ℝ}
    (hγ : 0 ≤ γ) (x : Fin K) : 0 ≤ loss (needle b) γ x := by
  rw [loss_needle hh b hγ]
  split_ifs
  · exact le_rfl
  · exact pow_nonneg hγ h

-- The number of sequences `b ∈ (Fin h → Fin K)` with `b_1 ≠ x` is `K^h - K^(h-1)`.
private theorem card_filter_ne {h : ℕ} (hh : 1 ≤ h) (x : Fin K) :
    ((univ.filter fun b : Fin h → Fin K ↦ b ⟨0, hh⟩ ≠ x).card : ℝ) =
      (K : ℝ) ^ h - (K : ℝ) ^ (h - 1) := by
  classical
  have heq : (univ.filter fun b : Fin h → Fin K ↦ b ⟨0, hh⟩ = x) =
      Fintype.piFinset fun j : Fin h ↦ if j = ⟨0, hh⟩ then {x} else univ := by
    ext b
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hb j
      split_ifs with hj
      · rw [hj, hb]
        exact mem_singleton_self x
      · exact mem_univ _
    · intro hb
      have := hb ⟨0, hh⟩
      simpa using this
  have hcard : ((univ.filter fun b : Fin h → Fin K ↦ b ⟨0, hh⟩ = x).card : ℝ) =
      (K : ℝ) ^ (h - 1) := by
    rw [heq, Fintype.card_piFinset]
    have : ∏ j : Fin h, (if j = ⟨0, hh⟩ then ({x} : Finset (Fin K)) else univ).card =
        ∏ j ∈ univ.erase (⟨0, hh⟩ : Fin h), K := by
      rw [← mul_prod_erase univ _ (mem_univ (⟨0, hh⟩ : Fin h))]
      simp only [↓reduceIte, card_singleton, one_mul]
      exact prod_congr rfl fun j hj ↦ by
        simp only [ne_of_mem_erase hj, ↓reduceIte, card_univ, Fintype.card_fin]
    rw [this, prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    push_cast
    rfl
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin h → Fin K)))
    (fun b ↦ b ⟨0, hh⟩ = x)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at htot
  have htot' : ((univ.filter fun b : Fin h → Fin K ↦ b ⟨0, hh⟩ = x).card : ℝ) +
      ((univ.filter fun b : Fin h → Fin K ↦ ¬ b ⟨0, hh⟩ = x).card : ℝ) = (K : ℝ) ^ h := by
    exact_mod_cast htot
  rw [hcard] at htot'
  simp only [ne_eq]
  linarith

-- **The deterministic core.** For a planner with at most `M` queries on the run where every
-- reward is `0`, the losses in the `K^h` needle environments add up to at least
-- `γ^h (K^h - K^(h-1) - M)`.
private theorem sum_loss_needle_ge {h M : ℕ} (hh : 1 ≤ h) {γ : ℝ} (hγ : 0 ≤ γ)
    (A : FreeM (SeqQuery K) (Fin K)) (hA : A.countQueries (rewardOracle 0) ≤ M) :
    γ ^ h * ((K : ℝ) ^ h - (K : ℝ) ^ (h - 1) - M) ≤
      ∑ b : Fin h → Fin K, loss (needle b) γ (A.eval (rewardOracle (needle b))) := by
  classical
  set x₀ := A.eval (rewardOracle 0)
  set Q := queries 0 A
  set Vis : Finset (Fin h → Fin K) := Q.toFinset.image fun α i ↦ α i
  have hVis : (Vis.card : ℝ) ≤ M := by
    have h1 : Vis.card ≤ Q.toFinset.card := card_image_le
    have h2 : Q.toFinset.card ≤ Q.length := List.toFinset_card_le _
    have h3 : Q.length = A.countQueries (rewardOracle 0) := length_queries 0 A
    exact_mod_cast (h1.trans h2).trans (h3 ▸ hA)
  -- an unvisited needle is not seen
  have hsame : ∀ b ∉ Vis, A.eval (rewardOracle (needle b)) = x₀ := by
    intro b hb
    refine eval_eq_of_agree A fun α hα ↦ ?_
    funext t
    simp only [rewardOracle, needle, Pi.zero_apply]
    have hne : ¬ (List.ofFn fun i : Fin (t + 1) ↦ α i) = List.ofFn b := by
      rw [ofFn_eq_ofFn_iff]
      rintro ⟨rfl, hαb⟩
      exact hb (mem_image.2 ⟨α, List.mem_toFinset.2 hα, funext hαb⟩)
    simp only [hne, ↓reduceIte]
  set G := (univ.filter fun b : Fin h → Fin K ↦ b ⟨0, hh⟩ ≠ x₀) \ Vis
  have hG : ((univ.filter fun b : Fin h → Fin K ↦ b ⟨0, hh⟩ ≠ x₀).card : ℝ) - M ≤ G.card := by
    have := le_card_sdiff Vis (univ.filter fun b : Fin h → Fin K ↦ b ⟨0, hh⟩ ≠ x₀)
    have h' : ((univ.filter fun b : Fin h → Fin K ↦ b ⟨0, hh⟩ ≠ x₀).card : ℝ) - Vis.card ≤
        G.card := by
      have := card_sdiff_add_card_inter (univ.filter fun b : Fin h → Fin K ↦ b ⟨0, hh⟩ ≠ x₀) Vis
      have h4 : ((univ.filter fun b : Fin h → Fin K ↦ b ⟨0, hh⟩ ≠ x₀) ∩ Vis).card ≤ Vis.card :=
        card_le_card inter_subset_right
      have : ((univ.filter fun b : Fin h → Fin K ↦ b ⟨0, hh⟩ ≠ x₀).card : ℝ) =
          G.card + ((univ.filter fun b : Fin h → Fin K ↦ b ⟨0, hh⟩ ≠ x₀) ∩ Vis).card := by
        exact_mod_cast this.symm
      have h5 : (((univ.filter fun b : Fin h → Fin K ↦ b ⟨0, hh⟩ ≠ x₀) ∩ Vis).card : ℝ) ≤
          Vis.card := by exact_mod_cast h4
      linarith
    linarith
  have hloss : ∀ b ∈ G, loss (needle b) γ (A.eval (rewardOracle (needle b))) = γ ^ h := by
    intro b hb
    obtain ⟨hb1, hb2⟩ := mem_sdiff.1 hb
    rw [hsame b hb2, loss_needle hh b hγ]
    simp only [Ne.symm (mem_filter.1 hb1).2, ↓reduceIte]
  calc γ ^ h * ((K : ℝ) ^ h - (K : ℝ) ^ (h - 1) - M)
      ≤ γ ^ h * G.card := by
        rw [← card_filter_ne hh x₀]
        exact mul_le_mul_of_nonneg_left hG (pow_nonneg hγ h)
    _ = ∑ b ∈ G, loss (needle b) γ (A.eval (rewardOracle (needle b))) := by
        rw [sum_congr rfl hloss, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ b, loss (needle b) γ (A.eval (rewardOracle (needle b))) :=
        sum_le_univ_sum_of_nonneg fun b ↦ loss_needle_nonneg hh b hγ _

/-- **In open-loop planning with $K^H$ queries, some environment gives an expected loss of at least
$\gamma^{H+2}/4$.** Let $K$ actions be given, a discount $\gamma \ge 0$ and mean rewards
$\mu(a_1 \dots a_t)$ that depend only on the sequence of actions $a_1 \dots a_t$ played so far. The
value $V(x)$ of an action $x$ is the supremum, over the infinite sequences of actions $\alpha$ with
$\alpha_1 = x$, of $\sum_{t \ge 1} \gamma^t \mu(\alpha_1 \dots \alpha_t)$, and the loss of
recommending $x$ is $\max_y V(y) - V(x)$. A planner asks queries, each an infinite sequence of
actions answered by the rewards $\mu(\alpha_1 \dots \alpha_t)$, $t \ge 1$, along it; it may choose
each query from the earlier answers, and at the end it outputs an action. A random planner chooses
the planner $P_\theta$ with probability $w_\theta$, $\theta$ ranging over a finite set. For
$h \ge 1$ and a sequence $b$ of $h$ actions, the needle environment of $b$ has mean reward $1$ after
the actions $b_1 \dots b_h$ and $0$ after every other sequence, and $E_b$ is the expected loss of
the action output by the random planner in this environment. Suppose that every $P_\theta$ asks at
most $M$ queries when every reward is $0$, as it does if it asks at most $M$ queries in every
environment. Then:

1. $\sum_b E_b \ge \gamma^h (K^h - K^{h-1} - M)$, the sum running over the $K^h$ sequences $b$;
2. if $K \ge 1$, some $b$ has $E_b \ge \gamma^h (1 - 1/K - M/K^h)$;
3. if $K \ge 2$, $M \le K^H$ and $h = H + 2$, some $b$ has $E_b \ge \gamma^{H+2}/4$.

A query reveals the rewards along a whole sequence, which is more than an episode of $H$ actions
does, so the bound also applies to planners with $M$ episodes.

Source: derived here. Background: S. Bubeck and R. Munos, *Open Loop Optimistic Planning*, COLT 2010
(not read; unverified). -/
theorem exists_needle_loss_ge {h M : ℕ} (hh : 1 ≤ h) {γ : ℝ} (hγ : 0 ≤ γ) {Θ : Type*}
    [Fintype Θ] (w : Θ → ℝ) (hw0 : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    (A : Θ → FreeM (SeqQuery K) (Fin K)) (hA : ∀ θ, (A θ).countQueries (rewardOracle 0) ≤ M) :
    γ ^ h * ((K : ℝ) ^ h - (K : ℝ) ^ (h - 1) - M) ≤
        ∑ b : Fin h → Fin K, ∑ θ, w θ * loss (needle b) γ ((A θ).eval (rewardOracle (needle b))) ∧
      (1 ≤ K → ∃ b : Fin h → Fin K, γ ^ h * (1 - 1 / (K : ℝ) - M / (K : ℝ) ^ h) ≤
        ∑ θ, w θ * loss (needle b) γ ((A θ).eval (rewardOracle (needle b)))) ∧
      (∀ H : ℕ, 2 ≤ K → M ≤ K ^ H → h = H + 2 → ∃ b : Fin h → Fin K, γ ^ (H + 2) / 4 ≤
        ∑ θ, w θ * loss (needle b) γ ((A θ).eval (rewardOracle (needle b)))) := by
  have hsum : γ ^ h * ((K : ℝ) ^ h - (K : ℝ) ^ (h - 1) - M) ≤
      ∑ b : Fin h → Fin K, ∑ θ, w θ * loss (needle b) γ ((A θ).eval (rewardOracle (needle b))) := by
    rw [sum_comm]
    calc γ ^ h * ((K : ℝ) ^ h - (K : ℝ) ^ (h - 1) - M)
        = ∑ θ, w θ * (γ ^ h * ((K : ℝ) ^ h - (K : ℝ) ^ (h - 1) - M)) := by
          rw [← sum_mul, hw1, one_mul]
      _ ≤ ∑ θ, w θ *
            ∑ b : Fin h → Fin K, loss (needle b) γ ((A θ).eval (rewardOracle (needle b))) :=
          sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left
            (sum_loss_needle_ge hh hγ (A θ) (hA θ)) (hw0 θ)
      _ = _ := sum_congr rfl fun θ _ ↦ by rw [mul_sum]
  have hex : 1 ≤ K → ∃ b : Fin h → Fin K, γ ^ h * (1 - 1 / (K : ℝ) - M / (K : ℝ) ^ h) ≤
      ∑ θ, w θ * loss (needle b) γ ((A θ).eval (rewardOracle (needle b))) := by
    intro hK
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have hKh : (0 : ℝ) < (K : ℝ) ^ h := pow_pos hK0 h
    by_contra hcon
    push Not at hcon
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    have hlt := sum_lt_sum_of_nonempty univ_nonempty fun b (_ : b ∈ univ) ↦ hcon b
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at hlt
    have e : ((K ^ h : ℕ) : ℝ) * (γ ^ h * (1 - 1 / (K : ℝ) - M / (K : ℝ) ^ h)) =
        γ ^ h * ((K : ℝ) ^ h - (K : ℝ) ^ (h - 1) - M) := by
      have hpow : (K : ℝ) ^ h = (K : ℝ) * (K : ℝ) ^ (h - 1) := by
        rw [← pow_succ', show h - 1 + 1 = h by omega]
      push_cast
      field_simp
      rw [hpow]
      ring
    rw [e] at hlt
    linarith
  refine ⟨hsum, hex, fun H hK hMH hhH ↦ ?_⟩
  obtain ⟨b, hb⟩ := hex (by omega)
  refine ⟨b, le_trans ?_ hb⟩
  subst hhH
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have h1 : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
  have h2 : (M : ℝ) / (K : ℝ) ^ (H + 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (pow_pos hK0 _)]
    have hM : (M : ℝ) ≤ (K : ℝ) ^ H := by exact_mod_cast hMH
    have hK4 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have : (K : ℝ) ^ (H + 2) = (K : ℝ) ^ H * (K : ℝ) ^ 2 := pow_add _ _ _
    rw [this]
    nlinarith [pow_pos hK0 H]
  have hγh : 0 ≤ γ ^ (H + 2) := pow_nonneg hγ _
  nlinarith



/-! ### The expected maximum of sub-Gaussian variables -/

-- If `t E ≤ a + b t²` for every `t > 0`, with `a, b ≥ 0`, then `E ≤ √(4 a b)`.
private theorem le_sqrt_of_forall {E a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t * E ≤ a + b * t ^ 2) : E ≤ √(4 * a * b) := by
  rcases le_or_gt E 0 with hE | hE
  · exact hE.trans (Real.sqrt_nonneg _)
  rcases hb.eq_or_lt with hb0 | hbpos
  · have := h ((a + 1) / E) (by positivity)
    rw [← hb0, zero_mul, add_zero, div_mul_cancel₀ _ hE.ne'] at this
    linarith
  · have := h (E / (2 * b)) (by positivity)
    have e1 : E / (2 * b) * E = E ^ 2 / (2 * b) := by ring
    have e2 : b * (E / (2 * b)) ^ 2 = E ^ 2 / (4 * b) := by field_simp; ring
    rw [e1, e2] at this
    have h4 : E ^ 2 ≤ 4 * a * b := by
      have : E ^ 2 / (4 * b) ≤ a := by
        have : E ^ 2 / (2 * b) = 2 * (E ^ 2 / (4 * b)) := by field_simp; ring
        linarith
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    exact Real.le_sqrt_of_sq_le h4

-- The expected maximum of finitely many sub-Gaussian variables with parameter `c` is at most
-- `√(2 c log N)`, `N` being their number.
private theorem integral_sup'_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) {Z : ι → Ω → ℝ}
    (hZm : ∀ j, Measurable (Z j)) {c : ℝ≥0} (hZ : ∀ j ∈ J, HasSubgaussianMGF (Z j) c P) :
    ∫ ω, J.sup' hJ (fun j ↦ Z j ω) ∂P ≤ √(2 * c * Real.log #J) := by
  set Mx : Ω → ℝ := fun ω ↦ J.sup' hJ (fun j ↦ Z j ω) with hMx
  have hMeq : Mx = J.sup' hJ Z := by
    funext ω
    rw [Finset.sup'_apply]
  have hMm : Measurable Mx := by
    rw [hMeq]
    exact Finset.measurable_sup' hJ fun j _ ↦ hZm j
  have hint : ∀ j ∈ J, Integrable (Z j) P := fun j hj ↦ (hZ j hj).integrable
  have hMi : Integrable Mx P := by
    refine Integrable.mono' (g := fun ω ↦ ∑ j ∈ J, |Z j ω|)
      (integrable_finsetSum _ fun j hj ↦ (hint j hj).abs) hMm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨j₀, hj₀⟩ := hJ
    constructor
    · have h1 : Z j₀ ω ≤ Mx ω := Finset.le_sup' (fun j ↦ Z j ω) hj₀
      have h2 : |Z j₀ ω| ≤ ∑ j ∈ J, |Z j ω| :=
        single_le_sum (f := fun j ↦ |Z j ω|) (fun _ _ ↦ abs_nonneg _) hj₀
      linarith [neg_abs_le (Z j₀ ω)]
    · exact Finset.sup'_le _ _ fun j hj ↦ (le_abs_self _).trans
        (single_le_sum (f := fun j ↦ |Z j ω|) (fun _ _ ↦ abs_nonneg _) hj)
  have hN : (0 : ℝ) < #J := by exact_mod_cast hJ.card_pos
  have key : ∀ t : ℝ, 0 < t → t * ∫ ω, Mx ω ∂P ≤ Real.log #J + c / 2 * t ^ 2 := by
    intro t ht
    have hexp_le : ∀ ω, Real.exp (t * Mx ω) ≤ ∑ j ∈ J, Real.exp (t * Z j ω) := by
      intro ω
      obtain ⟨j, hj, hjM⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ Z j ω)
      have : Mx ω = Z j ω := hjM
      rw [this]
      exact single_le_sum (f := fun j ↦ Real.exp (t * Z j ω)) (fun _ _ ↦ (Real.exp_pos _).le) hj
    have hsumi : Integrable (fun ω ↦ ∑ j ∈ J, Real.exp (t * Z j ω)) P :=
      integrable_finsetSum _ fun j hj ↦ (hZ j hj).integrable_exp_mul t
    have hexpi : Integrable (fun ω ↦ Real.exp (t * Mx ω)) P :=
      Integrable.mono' hsumi (hMm.const_mul t).exp.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hexp_le ω)
    have hJen : Real.exp (∫ ω, t * Mx ω ∂P) ≤ ∫ ω, Real.exp (t * Mx ω) ∂P :=
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ ↦ Set.mem_univ _) (hMi.const_mul t) hexpi
    have hbound : ∫ ω, Real.exp (t * Mx ω) ∂P ≤ #J * Real.exp (c * t ^ 2 / 2) := by
      calc ∫ ω, Real.exp (t * Mx ω) ∂P ≤ ∫ ω, ∑ j ∈ J, Real.exp (t * Z j ω) ∂P :=
            integral_mono hexpi hsumi hexp_le
        _ = ∑ j ∈ J, mgf (Z j) P t := by
            rw [integral_finsetSum _ fun j hj ↦ (hZ j hj).integrable_exp_mul t]
            rfl
        _ ≤ ∑ _j ∈ J, Real.exp (c * t ^ 2 / 2) := sum_le_sum fun j hj ↦ (hZ j hj).mgf_le t
        _ = #J * Real.exp (c * t ^ 2 / 2) := by rw [sum_const, nsmul_eq_mul]
    have h3 := hJen.trans hbound
    rw [integral_const_mul] at h3
    have h4 := Real.log_le_log (Real.exp_pos _) h3
    rw [Real.log_exp, Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at h4
    linarith
  have hlog : 0 ≤ Real.log #J := Real.log_nonneg (by exact_mod_cast hJ.card_pos)
  have h := le_sqrt_of_forall hlog (by positivity : (0 : ℝ) ≤ c / 2) key
  rw [show 4 * Real.log #J * (c / 2) = 2 * c * Real.log #J by ring] at h
  exact h

-- The same bound for the maximum of the absolute values, with `2 N` in place of `N`.
private theorem integral_sup'_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) {Z : ι → Ω → ℝ}
    (hZm : ∀ j, Measurable (Z j)) {c : ℝ≥0} (hZ : ∀ j ∈ J, HasSubgaussianMGF (Z j) c P) :
    ∫ ω, J.sup' hJ (fun j ↦ |Z j ω|) ∂P ≤ √(2 * c * Real.log (2 * #J)) := by
  set Z' : ι × Bool → Ω → ℝ := fun p ω ↦ if p.2 then Z p.1 ω else -Z p.1 ω
  have hJ' : (J ×ˢ (univ : Finset Bool)).Nonempty := hJ.product univ_nonempty
  have hZ'm : ∀ p, Measurable (Z' p) := fun p ↦ by
    by_cases hp : p.2
    · simp only [Z', hp, ↓reduceIte]
      exact hZm p.1
    · simp only [Z', hp, Bool.false_eq_true, ↓reduceIte]
      exact (hZm p.1).neg
  have hZ' : ∀ p ∈ J ×ˢ (univ : Finset Bool), HasSubgaussianMGF (Z' p) c P := fun p hp ↦ by
    have hp1 := (mem_product.1 hp).1
    by_cases hp2 : p.2
    · simp only [Z', hp2, ↓reduceIte]
      exact hZ p.1 hp1
    · simp only [Z', hp2, Bool.false_eq_true, ↓reduceIte]
      exact (hZ p.1 hp1).neg
  have h := integral_sup'_le hJ' hZ'm hZ'
  have hcard : (#(J ×ˢ (univ : Finset Bool)) : ℝ) = 2 * #J := by
    rw [card_product, card_univ, Fintype.card_bool]
    push_cast
    ring
  rw [hcard] at h
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ ?_) ?_
    (ae_of_all _ fun ω ↦ ?_)) h
  · obtain ⟨j₀, hj₀⟩ := hJ
    exact (abs_nonneg (Z j₀ ω)).trans (Finset.le_sup' (fun j ↦ |Z j ω|) hj₀)
  · have hmeq : (fun ω ↦ (J ×ˢ (univ : Finset Bool)).sup' hJ' fun p ↦ Z' p ω) =
        (J ×ˢ (univ : Finset Bool)).sup' hJ' Z' := by
      funext ω
      rw [Finset.sup'_apply]
    have hm : Measurable fun ω ↦ (J ×ˢ (univ : Finset Bool)).sup' hJ' fun p ↦ Z' p ω := by
      rw [hmeq]
      exact Finset.measurable_sup' hJ' fun p _ ↦ hZ'm p
    refine Integrable.mono' (g := fun ω ↦ ∑ p ∈ J ×ˢ (univ : Finset Bool), |Z' p ω|)
      (integrable_finsetSum _ fun p hp ↦ (hZ' p hp).integrable.abs) hm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨p₀, hp₀⟩ := hJ'
    constructor
    · have h1 : Z' p₀ ω ≤ (J ×ˢ (univ : Finset Bool)).sup' _ fun p ↦ Z' p ω :=
        Finset.le_sup' (fun p ↦ Z' p ω) hp₀
      have h2 : |Z' p₀ ω| ≤ ∑ p ∈ J ×ˢ (univ : Finset Bool), |Z' p ω| :=
        single_le_sum (f := fun p ↦ |Z' p ω|) (fun _ _ ↦ abs_nonneg _) hp₀
      linarith [neg_abs_le (Z' p₀ ω)]
    · exact Finset.sup'_le _ _ fun p hp ↦ (le_abs_self _).trans
        (single_le_sum (f := fun p ↦ |Z' p ω|) (fun _ _ ↦ abs_nonneg _) hp)
  · refine Finset.sup'_le _ _ fun j hj ↦ ?_
    rcases le_total 0 (Z j ω) with h0 | h0
    · rw [abs_of_nonneg h0]
      have := Finset.le_sup' (fun p ↦ Z' p ω)
        (show (j, true) ∈ J ×ˢ (univ : Finset Bool) from mem_product.2 ⟨hj, mem_univ _⟩)
      simpa [Z'] using this
    · rw [abs_of_nonpos h0]
      have := Finset.le_sup' (fun p ↦ Z' p ω)
        (show (j, false) ∈ J ×ˢ (univ : Finset Bool) from mem_product.2 ⟨hj, mem_univ _⟩)
      simpa [Z'] using this



/-! ### Prefixes -/

private theorem take_ofFn_eq {H s : ℕ} (hs : s ≤ H) (α : ℕ → Fin K) :
    (List.ofFn fun j : Fin H ↦ α j).take s = List.ofFn fun i : Fin s ↦ α i := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]
    omega
  · intro n h1 h2
    simp [List.getElem_take, List.getElem_ofFn]

-- Two sequences of `H` actions have the same prefix of length `s ≤ H` exactly when they agree
-- below `s`.
private theorem take_eq_take_iff {H s : ℕ} (hs : s ≤ H) (a a₀ : Fin H → Fin K) :
    (List.ofFn a).take s = (List.ofFn a₀).take s ↔ ∀ j : Fin H, (j : ℕ) < s → a j = a₀ j := by
  constructor
  · intro heq j hj
    have := congrArg (fun l : List (Fin K) ↦ l[(j : ℕ)]?) heq
    simpa [List.getElem?_take, hj] using this
  · intro h
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      simp only [List.getElem_take, List.getElem_ofFn]
      have hn : n < s := by simp at h1; omega
      exact h ⟨n, by omega⟩ hn

-- `K^(H - s)` sequences of `H` actions have a given prefix of length `s ≤ H`.
private theorem card_filter_take_eq {H s : ℕ} (hs : s ≤ H) (a₀ : Fin H → Fin K) :
    (univ.filter fun a : Fin H → Fin K ↦ (List.ofFn a).take s = (List.ofFn a₀).take s).card =
      K ^ (H - s) := by
  classical
  have heq : (univ.filter fun a : Fin H → Fin K ↦ (List.ofFn a).take s = (List.ofFn a₀).take s) =
      Fintype.piFinset fun j : Fin H ↦ if (j : ℕ) < s then {a₀ j} else univ := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, take_eq_take_iff hs]
    constructor
    · intro h j
      split_ifs with hj
      · rw [h j hj]
        exact mem_singleton_self _
      · exact mem_univ _
    · intro h j hj
      have := h j
      simp only [hj, ↓reduceIte, mem_singleton] at this
      exact this
  rw [heq, Fintype.card_piFinset]
  have hprod : ∏ j : Fin H, (if (j : ℕ) < s then ({a₀ j} : Finset (Fin K)) else univ).card =
      ∏ j : Fin H, (if (j : ℕ) < s then 1 else K) :=
    prod_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hprod, prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have hlt : (univ.filter fun j : Fin H ↦ (j : ℕ) < s).card = s := by
    have : (univ.filter fun j : Fin H ↦ (j : ℕ) < s).map Fin.valEmbedding = range s := by
      ext n
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
      exact ⟨fun ⟨j, hj, he⟩ ↦ he ▸ hj, fun hn ↦ ⟨⟨n, by omega⟩, hn, rfl⟩⟩
    rw [← card_map Fin.valEmbedding, this, card_range]
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin H)))
    (fun j : Fin H ↦ (j : ℕ) < s)
  rw [card_univ, Fintype.card_fin, hlt] at this
  omega

-- The prefixes of length `t + 1 ≤ H` of the sequences of `H` actions.
private noncomputable def prefixes (H t : ℕ) : Finset (List (Fin K)) :=
  univ.image fun a : Fin H → Fin K ↦ (List.ofFn a).take (t + 1)

private theorem mem_prefixes (H t : ℕ) (a : Fin H → Fin K) :
    (List.ofFn a).take (t + 1) ∈ prefixes (K := K) H t :=
  mem_image_of_mem (fun a : Fin H → Fin K ↦ (List.ofFn a).take (t + 1)) (mem_univ a)

private theorem card_prefixes_le {H t : ℕ} (ht : t + 1 ≤ H) :
    (prefixes (K := K) H t).card ≤ K ^ (t + 1) := by
  classical
  have hsub : prefixes (K := K) H t ⊆
      univ.image fun c : Fin (t + 1) → Fin K ↦ List.ofFn c := by
    intro l hl
    obtain ⟨a, -, rfl⟩ := mem_image.1 hl
    refine mem_image.2 ⟨fun i ↦ a ⟨i, by omega⟩, mem_univ _, ?_⟩
    set α : ℕ → Fin K := fun n ↦ if hn : n < H then a ⟨n, hn⟩ else a ⟨0, by omega⟩
    have hα : (fun j : Fin H ↦ α j) = a := funext fun j ↦ by simp [α, j.isLt]
    have := take_ofFn_eq ht α
    rw [hα] at this
    rw [this]
    congr 1
    funext i
    simp [α, show (i : ℕ) < H by omega]
  calc (prefixes (K := K) H t).card ≤ (univ.image fun c : Fin (t + 1) → Fin K ↦ List.ofFn c).card :=
        card_le_card hsub
    _ ≤ (univ : Finset (Fin (t + 1) → Fin K)).card := card_image_le
    _ = K ^ (t + 1) := by rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-! ### The deterministic bound -/

private theorem summable_term {μ : List (Fin K) → ℝ} (hμ : ∀ l, 0 ≤ μ l ∧ μ l ≤ 1) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (α : ℕ → Fin K) :
    Summable fun t ↦ γ ^ (t + 1) * μ (List.ofFn fun i : Fin (t + 1) ↦ α i) := by
  refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hγ0 _) (hμ _).1)
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg hγ0 _) (hμ _).2) ?_
  simpa [pow_succ] using (summable_geometric_of_lt_one hγ0 hγ1).mul_right γ

-- The value of a sequence is its first `H` terms plus a tail in `[0, γ^(H+1) / (1 - γ)]`.
private theorem seqValue_split {μ : List (Fin K) → ℝ} (hμ : ∀ l, 0 ≤ μ l ∧ μ l ≤ 1) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (H : ℕ) (α : ℕ → Fin K) :
    ∃ r, 0 ≤ r ∧ r ≤ γ ^ (H + 1) / (1 - γ) ∧
      seqValue μ γ α =
        ∑ t ∈ range H, γ ^ (t + 1) * μ ((List.ofFn fun j : Fin H ↦ α j).take (t + 1)) + r := by
  have hs := summable_term hμ hγ0 hγ1 α
  refine ⟨∑' t, γ ^ (t + H + 1) * μ (List.ofFn fun i : Fin (t + H + 1) ↦ α i), ?_, ?_, ?_⟩
  · exact tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ0 _) (hμ _).1
  · have hs' : Summable fun t ↦ γ ^ (t + H + 1) * μ (List.ofFn fun i : Fin (t + H + 1) ↦ α i) :=
      (summable_nat_add_iff H).2 hs
    have hg : Summable fun t : ℕ ↦ γ ^ (H + 1) * γ ^ t :=
      (summable_geometric_of_lt_one hγ0 hγ1).mul_left _
    calc ∑' t, γ ^ (t + H + 1) * μ (List.ofFn fun i : Fin (t + H + 1) ↦ α i)
        ≤ ∑' t : ℕ, γ ^ (H + 1) * γ ^ t := hs'.tsum_le_tsum (fun t ↦ by
          rw [show γ ^ (H + 1) * γ ^ t = γ ^ (t + H + 1) by ring]
          exact mul_le_of_le_one_right (pow_nonneg hγ0 _) (hμ _).2) hg
      _ = γ ^ (H + 1) / (1 - γ) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv]
  · rw [seqValue, ← hs.sum_add_tsum_nat_add H]
    congr 1
    refine sum_congr rfl fun t ht ↦ ?_
    rw [take_ofFn_eq (by have := mem_range.1 ht; omega) α]

private theorem seqValue_le {μ : List (Fin K) → ℝ} (hμ : ∀ l, 0 ≤ μ l ∧ μ l ≤ 1) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (α : ℕ → Fin K) : seqValue μ γ α ≤ γ ^ (0 + 1) / (1 - γ) := by
  obtain ⟨r, -, hr, he⟩ := seqValue_split hμ hγ0 hγ1 0 α
  rw [he]
  simpa using hr

-- **The deterministic bound.** If the estimates `e` are within `D t` of the means at every
-- prefix of length `t + 1`, a maximizer of the estimated score has loss at most
-- `γ^(H+1) / (1 - γ) + 2 ∑_t γ^(t+1) D t`.
private theorem loss_le_of_maximizer {H : ℕ} (hH : 1 ≤ H) {μ : List (Fin K) → ℝ}
    (hμ : ∀ l, 0 ≤ μ l ∧ μ l ≤ 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (e : ℕ → List (Fin K) → ℝ) (D : ℕ → ℝ)
    (hD : ∀ t < H, ∀ a : Fin H → Fin K,
      |e t ((List.ofFn a).take (t + 1)) - μ ((List.ofFn a).take (t + 1))| ≤ D t)
    (â : Fin H → Fin K)
    (hâ : ∀ a : Fin H → Fin K, ∑ t ∈ range H, γ ^ (t + 1) * e t ((List.ofFn a).take (t + 1)) ≤
      ∑ t ∈ range H, γ ^ (t + 1) * e t ((List.ofFn â).take (t + 1))) :
    loss μ γ (â ⟨0, hH⟩) ≤ γ ^ (H + 1) / (1 - γ) + 2 * ∑ t ∈ range H, γ ^ (t + 1) * D t := by
  set F : (Fin H → Fin K) → ℝ := fun a ↦
    ∑ t ∈ range H, γ ^ (t + 1) * μ ((List.ofFn a).take (t + 1))
  set S : (Fin H → Fin K) → ℝ := fun a ↦
    ∑ t ∈ range H, γ ^ (t + 1) * e t ((List.ofFn a).take (t + 1))
  set B := ∑ t ∈ range H, γ ^ (t + 1) * D t
  have hFS : ∀ a, |S a - F a| ≤ B := fun a ↦ by
    simp only [S, F, B, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
    exact mul_le_mul_of_nonneg_left (hD t (mem_range.1 ht) a) (pow_nonneg hγ0 _)
  set T := γ ^ (H + 1) / (1 - γ)
  set xh : Fin K := â ⟨0, hH⟩
  -- the value of the recommended action is at least the score of the maximizer
  set αh : ℕ → Fin K := fun n ↦ if hn : n < H then â ⟨n, hn⟩ else xh
  have hαh : (fun j : Fin H ↦ αh j) = â := funext fun j ↦ by simp [αh, j.isLt]
  have hαh0 : αh 0 = xh := by simp [αh, xh]
  have hbdd : ∀ x : Fin K, BddAbove (Set.range fun α : {α : ℕ → Fin K // α 0 = x} ↦
      seqValue μ γ α.1) := fun x ↦
    ⟨γ ^ (0 + 1) / (1 - γ), by rintro _ ⟨α, rfl⟩; exact seqValue_le hμ hγ0 hγ1 α.1⟩
  have hval : F â ≤ value μ γ xh := by
    obtain ⟨r, hr0, -, he⟩ := seqValue_split hμ hγ0 hγ1 H αh
    rw [hαh] at he
    have : seqValue μ γ αh ≤ value μ γ xh :=
      le_ciSup (f := fun α : {α : ℕ → Fin K // α 0 = xh} ↦ seqValue μ γ α.1) (hbdd xh) ⟨αh, hαh0⟩
    change F â ≤ _
    linarith
  -- every sequence has value at most that of the recommended action, plus the error terms
  have hall : ∀ α : ℕ → Fin K, seqValue μ γ α ≤ value μ γ xh + T + 2 * B := by
    intro α
    obtain ⟨r, -, hr, he⟩ := seqValue_split hμ hγ0 hγ1 H α
    set a : Fin H → Fin K := fun j ↦ α j
    have h1 := hFS a
    have h2 := hFS â
    have h3 := hâ a
    rw [abs_le] at h1 h2
    change seqValue μ γ α = F a + r at he
    change S a ≤ S â at h3
    linarith
  have hy : ∀ y, value μ γ y ≤ value μ γ xh + T + 2 * B := fun y ↦ by
    have : Nonempty {α : ℕ → Fin K // α 0 = y} := ⟨⟨fun _ ↦ y, rfl⟩⟩
    exact ciSup_le fun α ↦ hall α.1
  have : Nonempty (Fin K) := ⟨xh⟩
  have hsup := ciSup_le hy
  unfold loss
  linarith



/-! ### Uniform planning -/

-- The estimate of `μ l` for a prefix `l` of length `t + 1`: the average of the rewards `Y a i t`
-- at the step `t + 1` of the `m K^(H - (t + 1))` episodes whose actions start with `l`.
@[nolint docBlame]
noncomputable def estimate {H m : ℕ} {Ω : Type*} (Y : (Fin H → Fin K) → Fin m → ℕ → Ω → ℝ)
    (t : ℕ) (l : List (Fin K)) (ω : Ω) : ℝ :=
  (∑ a ∈ univ.filter (fun a : Fin H → Fin K ↦ (List.ofFn a).take (t + 1) = l),
    ∑ i, Y a i t ω) / (m * (K : ℝ) ^ (H - (t + 1)))

-- The estimated score `∑_{t ≤ H} γ^t μ̂(a_1 … a_t)` of a sequence of `H` actions.
@[nolint docBlame]
noncomputable def score {H m : ℕ} {Ω : Type*} (γ : ℝ) (Y : (Fin H → Fin K) → Fin m → ℕ → Ω → ℝ)
    (a : Fin H → Fin K) (ω : Ω) : ℝ :=
  ∑ t ∈ range H, γ ^ (t + 1) * estimate Y t ((List.ofFn a).take (t + 1)) ω

section Uniform

variable {H m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

-- The estimate at a prefix is the average of `m K^(H - (t + 1))` rewards.
omit [MeasurableSpace Ω] in
private theorem estimate_eq (Y : (Fin H → Fin K) → Fin m → ℕ → Ω → ℝ) (t : ℕ)
    (a₀ : Fin H → Fin K) (ω : Ω) :
    estimate Y t ((List.ofFn a₀).take (t + 1)) ω =
      (1 / ((m * K ^ (H - (t + 1)) : ℕ) : ℝ)) *
        ∑ p ∈ (univ.filter fun a : Fin H → Fin K ↦
          (List.ofFn a).take (t + 1) = (List.ofFn a₀).take (t + 1)) ×ˢ (univ : Finset (Fin m)),
          Y p.1 p.2 t ω := by
  rw [estimate, sum_product]
  push_cast
  ring

private theorem card_episodes {t : ℕ} (ht : t < H) (a₀ : Fin H → Fin K) :
    ((univ.filter fun a : Fin H → Fin K ↦
      (List.ofFn a).take (t + 1) = (List.ofFn a₀).take (t + 1)) ×ˢ (univ : Finset (Fin m))).card =
      m * K ^ (H - (t + 1)) := by
  rw [card_product, card_filter_take_eq (by omega), card_univ, Fintype.card_fin, mul_comm]

omit [MeasurableSpace Ω] in
-- The estimate at a prefix lies in `[0, 1]`.
private theorem estimate_mem (hK : 1 ≤ K) (hm : 1 ≤ m) {Y : (Fin H → Fin K) → Fin m → ℕ → Ω → ℝ}
    (hY01 : ∀ a i t ω, Y a i t ω ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : t < H)
    (a₀ : Fin H → Fin K) (ω : Ω) :
    estimate Y t ((List.ofFn a₀).take (t + 1)) ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [estimate_eq Y t a₀ ω]
  set T := (univ.filter fun a : Fin H → Fin K ↦
    (List.ofFn a).take (t + 1) = (List.ofFn a₀).take (t + 1)) ×ˢ (univ : Finset (Fin m))
  have hk : (0 : ℝ) < ((m * K ^ (H - (t + 1)) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hm (pow_pos hK _)
  have hcard : (T.card : ℝ) = ((m * K ^ (H - (t + 1)) : ℕ) : ℝ) := by
    exact_mod_cast card_episodes (K := K) (m := m) ht a₀
  constructor
  · exact mul_nonneg (by positivity) (sum_nonneg fun p _ ↦ (hY01 _ _ _ _).1)
  · rw [one_div, inv_mul_le_iff₀ hk, mul_one, ← hcard]
    calc ∑ p ∈ T, Y p.1 p.2 t ω ≤ ∑ _p ∈ T, (1 : ℝ) := sum_le_sum fun p _ ↦ (hY01 _ _ _ _).2
      _ = T.card := by rw [sum_const, nsmul_one]

private theorem measurable_estimate {Y : (Fin H → Fin K) → Fin m → ℕ → Ω → ℝ}
    (hYm : ∀ a i t, Measurable (Y a i t)) (t : ℕ) (l : List (Fin K)) :
    Measurable (estimate Y t l) :=
  (Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun i _ ↦ hYm a i t).div_const _

-- The error of the estimate at a prefix is sub-Gaussian with parameter `1 / (4 m K^(H - t - 1))`.
private theorem hasSubgaussianMGF_estimate [IsProbabilityMeasure P] (hK : 1 ≤ K) (hm : 1 ≤ m)
    {μ : List (Fin K) → ℝ} {Y : (Fin H → Fin K) → Fin m → ℕ → Ω → ℝ}
    (hY01 : ∀ a i t ω, Y a i t ω ∈ Set.Icc (0 : ℝ) 1) (hYm : ∀ a i t, Measurable (Y a i t))
    (hYμ : ∀ a i t, t < H → ∫ ω, Y a i t ω ∂P = μ ((List.ofFn a).take (t + 1)))
    {t : ℕ} (ht : t < H) (hind : iIndepFun (fun p : (Fin H → Fin K) × Fin m ↦ Y p.1 p.2 t) P)
    (a₀ : Fin H → Fin K) :
    HasSubgaussianMGF (fun ω ↦ estimate Y t ((List.ofFn a₀).take (t + 1)) ω -
        μ ((List.ofFn a₀).take (t + 1)))
      ((4 * ((m * K ^ (H - (t + 1)) : ℕ) : ℝ≥0))⁻¹) P := by
  set T := (univ.filter fun a : Fin H → Fin K ↦
    (List.ofFn a).take (t + 1) = (List.ofFn a₀).take (t + 1)) ×ˢ (univ : Finset (Fin m))
    with hTdef
  set k : ℕ := m * K ^ (H - (t + 1)) with hkdef
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.mul_pos hm (pow_pos hK _)
  have hcard : T.card = k := card_episodes (m := m) ht a₀
  set X : (Fin H → Fin K) × Fin m → Ω → ℝ := fun p ω ↦ Y p.1 p.2 t ω - ∫ ω, Y p.1 p.2 t ω ∂P
  have hX : ∀ p, HasSubgaussianMGF (X p) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun p ↦
    hasSubgaussianMGF_of_mem_Icc (hYm p.1 p.2 t).aemeasurable (ae_of_all _ (hY01 p.1 p.2 t))
  have hindX : iIndepFun X P :=
    hind.comp (fun p x ↦ x - ∫ ω, Y p.1 p.2 t ω ∂P) fun p ↦ measurable_id.sub_const _
  have hsum := (HasSubgaussianMGF.sum_of_iIndepFun hindX (s := T) fun p _ ↦ hX p).const_mul
    (1 / (k : ℝ))
  have hmeanT : ∀ p ∈ T, ∫ ω, Y p.1 p.2 t ω ∂P = μ ((List.ofFn a₀).take (t + 1)) :=
      fun p hp ↦ by
    rw [hYμ p.1 p.2 t ht]
    exact congrArg μ (mem_filter.1 (mem_product.1 hp).1).2
  have heq : (fun ω ↦ 1 / (k : ℝ) * ∑ p ∈ T, X p ω) =
      fun ω ↦ estimate Y t ((List.ofFn a₀).take (t + 1)) ω - μ ((List.ofFn a₀).take (t + 1)) := by
    funext ω
    rw [estimate_eq Y t a₀ ω, ← hkdef, ← hTdef]
    simp only [X, sum_sub_distrib, sum_congr rfl hmeanT, sum_const, hcard, nsmul_eq_mul]
    field_simp
  rw [heq] at hsum
  convert hsum using 1
  apply NNReal.eq
  change ((4 * (k : ℝ≥0))⁻¹ : ℝ) =
    (1 / (k : ℝ)) ^ 2 * ((∑ p ∈ T, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)
  rw [NNReal.coe_sum, sum_const, hcard, nsmul_eq_mul]
  simp only [NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm,
    sub_zero, norm_one]
  field_simp
  ring



-- The sum of the bound of the uniform planner with one episode per sequence, when `γ √K > 1`.
private theorem sum_sqrt_le {H : ℕ} (hK : 2 ≤ K) {γ : ℝ} (hγ0 : 0 ≤ γ) (hq : 1 < γ * √K) :
    ∑ t ∈ range H, γ ^ (t + 1) *
        √(2 * Real.log (2 * (K : ℝ) ^ (t + 1)) / (K : ℝ) ^ (H - (t + 1))) ≤
      γ ^ H * (γ * √K / (γ * √K - 1) * √(2 * (H + 1) * Real.log K)) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set sK := √(K : ℝ) with hsK
  have hsK0 : 0 < sK := Real.sqrt_pos.2 hK0
  have hsK2 : sK ^ 2 = K := Real.sq_sqrt hK0.le
  set q := γ * sK
  have hq1 : 0 < q - 1 := by linarith
  set A := √(2 * (H + 1) * Real.log K)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hterm : ∀ t ∈ range H, γ ^ (t + 1) *
      √(2 * Real.log (2 * (K : ℝ) ^ (t + 1)) / (K : ℝ) ^ (H - (t + 1))) ≤
        A / sK ^ H * q ^ (t + 1) := by
    intro t ht
    have ht' := mem_range.1 ht
    have hlog : Real.log (2 * (K : ℝ) ^ (t + 1)) ≤ (H + 1) * Real.log K := by
      calc Real.log (2 * (K : ℝ) ^ (t + 1)) ≤ Real.log ((K : ℝ) ^ (t + 2)) := by
            apply Real.log_le_log (by positivity)
            rw [pow_succ (K : ℝ) (t + 1)]
            nlinarith [pow_pos hK0 (t + 1)]
        _ = (t + 2) * Real.log K := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (H + 1) * Real.log K := by
            apply mul_le_mul_of_nonneg_right _ hlogK
            have : (t : ℝ) + 1 ≤ H := by exact_mod_cast ht'
            linarith
    have hpowK : (K : ℝ) ^ (H - (t + 1)) = (sK ^ (H - (t + 1))) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, hsK2]
    have hsq : √(2 * Real.log (2 * (K : ℝ) ^ (t + 1)) / (K : ℝ) ^ (H - (t + 1))) ≤
        A / sK ^ (H - (t + 1)) := by
      calc √(2 * Real.log (2 * (K : ℝ) ^ (t + 1)) / (K : ℝ) ^ (H - (t + 1)))
          ≤ √(2 * (H + 1) * Real.log K / (K : ℝ) ^ (H - (t + 1))) := by
            apply Real.sqrt_le_sqrt
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith
        _ = A / sK ^ (H - (t + 1)) := by
            rw [Real.sqrt_div' _ (by positivity), hpowK, Real.sqrt_sq (by positivity)]
    have hsplit : sK ^ H = sK ^ (t + 1) * sK ^ (H - (t + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    calc γ ^ (t + 1) * √(2 * Real.log (2 * (K : ℝ) ^ (t + 1)) / (K : ℝ) ^ (H - (t + 1)))
        ≤ γ ^ (t + 1) * (A / sK ^ (H - (t + 1))) :=
          mul_le_mul_of_nonneg_left hsq (pow_nonneg hγ0 _)
      _ = A / sK ^ H * q ^ (t + 1) := by
          rw [hsplit, mul_pow]
          field_simp
  have hgeom : ∑ t ∈ range H, q ^ (t + 1) ≤ q ^ (H + 1) / (q - 1) := by
    have h1 : ∑ t ∈ range H, q ^ (t + 1) = q * ((q ^ H - 1) / (q - 1)) := by
      rw [← geom_sum_eq (by linarith), mul_sum]
      exact sum_congr rfl fun t _ ↦ by ring
    rw [h1, le_div_iff₀ hq1, mul_div_assoc', div_mul_cancel₀ _ hq1.ne', pow_succ]
    have : 0 < q := by linarith
    nlinarith
  calc ∑ t ∈ range H, γ ^ (t + 1) *
        √(2 * Real.log (2 * (K : ℝ) ^ (t + 1)) / (K : ℝ) ^ (H - (t + 1)))
      ≤ ∑ t ∈ range H, A / sK ^ H * q ^ (t + 1) := sum_le_sum hterm
    _ = A / sK ^ H * ∑ t ∈ range H, q ^ (t + 1) := by rw [mul_sum]
    _ ≤ A / sK ^ H * (q ^ (H + 1) / (q - 1)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = γ ^ H * (q / (q - 1) * A) := by
        rw [pow_succ, mul_pow]
        field_simp

-- The largest error of the estimates at the prefixes of length `t + 1`.
private theorem two_mul_integral_maxError_le [IsProbabilityMeasure P] (hK : 1 ≤ K) (hm : 1 ≤ m)
    {μ : List (Fin K) → ℝ} {Y : (Fin H → Fin K) → Fin m → ℕ → Ω → ℝ}
    (hY01 : ∀ a i t ω, Y a i t ω ∈ Set.Icc (0 : ℝ) 1) (hYm : ∀ a i t, Measurable (Y a i t))
    (hYμ : ∀ a i t, t < H → ∫ ω, Y a i t ω ∂P = μ ((List.ofFn a).take (t + 1)))
    {t : ℕ} (ht : t < H) (hind : iIndepFun (fun p : (Fin H → Fin K) × Fin m ↦ Y p.1 p.2 t) P)
    (hne : (prefixes (K := K) H t).Nonempty) :
    2 * ∫ ω, (prefixes H t).sup' hne (fun l ↦ |estimate Y t l ω - μ l|) ∂P ≤
      √(2 * Real.log (2 * (K : ℝ) ^ (t + 1)) / (m * (K : ℝ) ^ (H - (t + 1)))) := by
  have hsub : ∀ l ∈ prefixes (K := K) H t, HasSubgaussianMGF
      (fun ω ↦ estimate Y t l ω - μ l) ((4 * ((m * K ^ (H - (t + 1)) : ℕ) : ℝ≥0))⁻¹) P := by
    intro l hl
    obtain ⟨a₀, -, rfl⟩ := mem_image.1 hl
    exact hasSubgaussianMGF_estimate hK hm hY01 hYm hYμ ht hind a₀
  have h := integral_sup'_abs_le hne (Z := fun l ω ↦ estimate Y t l ω - μ l)
    (fun l ↦ (measurable_estimate hYm t l).sub_const _) hsub
  have hcard : ((prefixes (K := K) H t).card : ℝ) ≤ (K : ℝ) ^ (t + 1) := by
    exact_mod_cast card_prefixes_le (K := K) (by omega)
  have hcard1 : (1 : ℝ) ≤ (prefixes (K := K) H t).card := by
    exact_mod_cast hne.card_pos
  have hk : (0 : ℝ) < m * (K : ℝ) ^ (H - (t + 1)) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    positivity
  set N : ℝ := ((prefixes (K := K) H t).card : ℝ)
  set k : ℝ := m * (K : ℝ) ^ (H - (t + 1))
  have hc : (((4 * ((m * K ^ (H - (t + 1)) : ℕ) : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) = 1 / (4 * k) := by
    simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, k]
    push_cast
    ring
  rw [hc] at h
  have h4 : 2 * √(2 * (1 / (4 * k)) * Real.log (2 * N)) = √(2 * Real.log (2 * N) / k) := by
    have : 2 * (1 / (4 * k)) * Real.log (2 * N) = (2 * Real.log (2 * N) / k) / 4 := by
      field_simp
    rw [this, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  calc 2 * ∫ ω, (prefixes H t).sup' hne (fun l ↦ |estimate Y t l ω - μ l|) ∂P
      ≤ 2 * √(2 * (1 / (4 * k)) * Real.log (2 * N)) := by linarith
    _ = √(2 * Real.log (2 * N) / k) := h4
    _ ≤ √(2 * Real.log (2 * (K : ℝ) ^ (t + 1)) / k) := by
        apply Real.sqrt_le_sqrt
        apply div_le_div_of_nonneg_right _ hk.le
        have := Real.log_le_log (by positivity) (by linarith : 2 * N ≤ 2 * (K : ℝ) ^ (t + 1))
        linarith

omit [MeasurableSpace Ω] in
private theorem maxError_mem (hK : 1 ≤ K) (hm : 1 ≤ m)
    {μ : List (Fin K) → ℝ} (hμ : ∀ l, 0 ≤ μ l ∧ μ l ≤ 1) {Y : (Fin H → Fin K) → Fin m → ℕ → Ω → ℝ}
    (hY01 : ∀ a i t ω, Y a i t ω ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : t < H)
    (hne : (prefixes (K := K) H t).Nonempty) (ω : Ω) :
    (prefixes H t).sup' hne (fun l ↦ |estimate Y t l ω - μ l|) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨l, hl⟩ := hne
  refine ⟨(abs_nonneg _).trans (Finset.le_sup' (fun l ↦ |estimate Y t l ω - μ l|) hl), ?_⟩
  refine Finset.sup'_le _ _ fun l hl ↦ ?_
  obtain ⟨a₀, -, rfl⟩ := mem_image.1 hl
  have h1 := estimate_mem hK hm hY01 ht a₀ ω
  have h2 := hμ ((List.ofFn a₀).take (t + 1))
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

private theorem integrable_maxError [IsProbabilityMeasure P] (hK : 1 ≤ K) (hm : 1 ≤ m)
    {μ : List (Fin K) → ℝ} (hμ : ∀ l, 0 ≤ μ l ∧ μ l ≤ 1) {Y : (Fin H → Fin K) → Fin m → ℕ → Ω → ℝ}
    (hY01 : ∀ a i t ω, Y a i t ω ∈ Set.Icc (0 : ℝ) 1) (hYm : ∀ a i t, Measurable (Y a i t))
    {t : ℕ} (ht : t < H) (hne : (prefixes (K := K) H t).Nonempty) :
    Integrable (fun ω ↦ (prefixes H t).sup' hne (fun l ↦ |estimate Y t l ω - μ l|)) P := by
  have hm' : Measurable fun ω ↦ (prefixes H t).sup' hne (fun l ↦ |estimate Y t l ω - μ l|) := by
    have : (fun ω ↦ (prefixes H t).sup' hne (fun l ↦ |estimate Y t l ω - μ l|)) =
        (prefixes H t).sup' hne (fun l ω ↦ |estimate Y t l ω - μ l|) := by
      funext ω
      rw [Finset.sup'_apply]
    rw [this]
    exact Finset.measurable_sup' _ fun l _ ↦
      continuous_abs.measurable.comp ((measurable_estimate hYm t l).sub_const (μ l))
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm'.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have h := maxError_mem hK hm hμ hY01 ht hne ω
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- **Uniform exploration in open-loop planning has expected loss of order at most
$\gamma^H\sqrt{H+1}$ with $K^H$ episodes, for $\gamma\sqrt K > 1$.** Let $K$ actions be given, a
discount $0 \le \gamma < 1$ and mean rewards $\mu(a_1 \dots a_t) \in [0, 1]$ that depend only on the
sequence of actions $a_1 \dots a_t$ played so far. The value $V(x)$ of an action $x$ is the
supremum, over the infinite sequences of actions $\alpha$ with $\alpha_1 = x$, of
$\sum_{t \ge 1} \gamma^t \mu(\alpha_1 \dots \alpha_t)$, and the loss of recommending $x$ is
$\max_y V(y) - V(x)$.

Let $H \ge 1$ and $m \ge 1$. Uniform planning plays each of the $K^H$ sequences $a$ of $H$ actions
in $m$ episodes. The episode $(a, i)$, $i < m$, receives at its step $t \le H$ a random reward
$Y_{a,i,t} \in [0, 1]$ with mean $\mu(a_1 \dots a_t)$, and for each step $t$ the rewards $Y_{a,i,t}$
of the $m K^H$ episodes are independent. For a sequence $b$ of $t \le H$ actions, the estimate
$\hat\mu(b)$ is the average of the $m K^{H-t}$ rewards at step $t$ of the episodes whose actions
start with $b$. The planner recommends the first action $\hat x$ of a sequence $\hat a$ of $H$
actions that maximizes $\sum_{t=1}^H \gamma^t \hat\mu(\hat a_1 \dots \hat a_t)$, with any measurable
rule for ties. Then:

1. the expected loss of $\hat x$ is at most
   $\gamma^{H+1}/(1-\gamma) + \sum_{t=1}^H \gamma^t \sqrt{2 \log(2 K^t) / (m K^{H-t})}$;
2. if $\gamma \sqrt K > 1$ (hence $K \ge 2$) and $m = 1$, so that the planner uses $K^H$ episodes,
   the expected loss of $\hat x$ is at most
   $\gamma^H \left(\gamma/(1-\gamma) + \frac{\gamma \sqrt K}{\gamma \sqrt K - 1}
   \sqrt{2 (H+1) \log K}\right)$.

Source: derived here. Background: S. Bubeck and R. Munos, *Open Loop Optimistic Planning*, COLT 2010
(not read; unverified). -/
theorem integral_loss_uniform_le [IsProbabilityMeasure P] (hH : 1 ≤ H) (hm : 1 ≤ m)
    {μ : List (Fin K) → ℝ} (hμ : ∀ l, 0 ≤ μ l ∧ μ l ≤ 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {Y : (Fin H → Fin K) → Fin m → ℕ → Ω → ℝ} (hY01 : ∀ a i t ω, Y a i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hYm : ∀ a i t, Measurable (Y a i t))
    (hYμ : ∀ a i t, t < H → ∫ ω, Y a i t ω ∂P = μ ((List.ofFn a).take (t + 1)))
    (hind : ∀ t < H, iIndepFun (fun p : (Fin H → Fin K) × Fin m ↦ Y p.1 p.2 t) P)
    (â : Ω → Fin H → Fin K) (hâ : ∀ ω a, score γ Y a ω ≤ score γ Y (â ω) ω) :
    ∫ ω, loss μ γ (â ω ⟨0, hH⟩) ∂P ≤
        γ ^ (H + 1) / (1 - γ) + ∑ t ∈ range H, γ ^ (t + 1) *
          √(2 * Real.log (2 * (K : ℝ) ^ (t + 1)) / (m * (K : ℝ) ^ (H - (t + 1)))) ∧
      (1 < γ * √K → m = 1 → ∫ ω, loss μ γ (â ω ⟨0, hH⟩) ∂P ≤
        γ ^ H * (γ / (1 - γ) + γ * √K / (γ * √K - 1) * √(2 * (H + 1) * Real.log K))) := by
  have hK : 1 ≤ K := by
    have : Nonempty Ω := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := P)
      rw [Set.univ_eq_empty_iff.2 h, measure_empty] at this
      exact zero_ne_one this
    obtain ⟨ω⟩ := this
    exact Fin.pos (â ω ⟨0, hH⟩)
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hne : ∀ t, (prefixes (K := K) H t).Nonempty := fun t ↦ univ_nonempty.image _
  have hpt : ∀ ω, loss μ γ (â ω ⟨0, hH⟩) ≤ γ ^ (H + 1) / (1 - γ) + 2 * ∑ t ∈ range H,
      γ ^ (t + 1) * (prefixes H t).sup' (hne t) (fun l ↦ |estimate Y t l ω - μ l|) := by
    intro ω
    refine loss_le_of_maximizer hH hμ hγ0 hγ1 (fun t l ↦ estimate Y t l ω)
      (fun t ↦ (prefixes H t).sup' (hne t) (fun l ↦ |estimate Y t l ω - μ l|))
      (fun t _ a ↦ Finset.le_sup' (fun l ↦ |estimate Y t l ω - μ l|) (mem_prefixes H t a))
      (â ω) ?_
    intro a
    exact hâ ω a
  have hDi : ∀ t < H, Integrable
      (fun ω ↦ (prefixes H t).sup' (hne t) (fun l ↦ |estimate Y t l ω - μ l|)) P :=
    fun t ht ↦ integrable_maxError hK hm hμ hY01 hYm ht (hne t)
  have hloss0 : ∀ ω, 0 ≤ loss μ γ (â ω ⟨0, hH⟩) := fun ω ↦ by
    unfold loss
    have := le_ciSup (Set.finite_range fun y ↦ value μ γ y).bddAbove (â ω ⟨0, hH⟩)
    linarith
  have hSi : Integrable (fun ω ↦ ∑ t ∈ range H,
      γ ^ (t + 1) * (prefixes H t).sup' (hne t) (fun l ↦ |estimate Y t l ω - μ l|)) P :=
    integrable_finsetSum _ fun t ht ↦ (hDi t (mem_range.1 ht)).const_mul _
  have hbound : ∫ ω, loss μ γ (â ω ⟨0, hH⟩) ∂P ≤
      γ ^ (H + 1) / (1 - γ) + ∑ t ∈ range H, γ ^ (t + 1) *
        √(2 * Real.log (2 * (K : ℝ) ^ (t + 1)) / (m * (K : ℝ) ^ (H - (t + 1)))) := by
    calc ∫ ω, loss μ γ (â ω ⟨0, hH⟩) ∂P
        ≤ ∫ ω, (γ ^ (H + 1) / (1 - γ) + 2 * ∑ t ∈ range H, γ ^ (t + 1) *
            (prefixes H t).sup' (hne t) (fun l ↦ |estimate Y t l ω - μ l|)) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ hloss0)
            ((integrable_const _).add (hSi.const_mul 2)) (ae_of_all _ hpt)
      _ = γ ^ (H + 1) / (1 - γ) + ∑ t ∈ range H, γ ^ (t + 1) *
            (2 * ∫ ω, (prefixes H t).sup' (hne t) (fun l ↦ |estimate Y t l ω - μ l|) ∂P) := by
          rw [integral_add (integrable_const _) (hSi.const_mul 2), integral_const,
            integral_const_mul,
            integral_finsetSum _ fun t ht ↦ (hDi t (mem_range.1 ht)).const_mul _, mul_sum]
          simp only [probReal_univ, one_smul, integral_const_mul]
          congr 1
          exact sum_congr rfl fun t _ ↦ by ring
      _ ≤ _ := by
          gcongr with t ht
          exact two_mul_integral_maxError_le hK hm hY01 hYm hYμ (mem_range.1 ht)
            (hind t (mem_range.1 ht)) (hne t)
  refine ⟨hbound, fun hq hm1 ↦ ?_⟩
  have hK2 : 2 ≤ K := by
    by_contra h
    have h1 : (K : ℝ) ≤ 1 := by exact_mod_cast (by omega : K ≤ 1)
    have h2 : √(K : ℝ) ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
    linarith [mul_le_mul_of_nonneg_left h2 hγ0]
  subst hm1
  have h2 := sum_sqrt_le (H := H) hK2 hγ0 hq
  simp only [Nat.cast_one, one_mul] at hbound
  calc ∫ ω, loss μ γ (â ω ⟨0, hH⟩) ∂P ≤ _ := hbound
    _ ≤ γ ^ (H + 1) / (1 - γ) +
        γ ^ H * (γ * √K / (γ * √K - 1) * √(2 * (H + 1) * Real.log K)) := by linarith
    _ = _ := by ring

end Uniform

end Cslib.Algorithms.Lean.OpenLoopPlanning
