/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.LeontiefResources
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The dominant resource fairness mechanism

Dominant resource fairness (DRF) applies max-min fairness to dominant shares in the Leontief
multi-resource allocation model. It runs in rounds. Each round raises the dominant shares of the
active agents at the same rate, every active agent receiving resources in proportion to its
normalized demands, until some resource is saturated; the agents that use a saturated resource
are then frozen. With `n` agents there are at most `n` rounds in which some agent is active.
When every agent demands every resource, a single round gives every agent the dominant share
`1 / max_r ∑ i, d i r`.

## Main definitions

* `drf`: the dominant resource fairness mechanism.

## Main results

* `drf_rounds`: every round with an active agent raises their dominant shares by a positive
  amount and saturates a resource some active agent demands, which freezes that agent; after `n`
  rounds no agent is active; and the allocation is non-wasteful, every agent's utility being its
  dominant share.
* `drf_of_forall_pos`: with a nonempty set of agents and positive normalized demands, DRF gives
  every agent the dominant share `x = 1 / max_r ∑ i, d i r`, the largest `x` with
  `∑ i, x * d i r ≤ 1` for every resource `r`.

## Implementation notes

The rounds are computed from a state, the set of active agents and the surpluses of the
resources (`DRF.state`), with round `t + 1` of the source computed from `DRF.state D t`. A round
with no active agent changes nothing, so the allocation sums the first `n` rounds, `n` the
number of agents, and `drf_rounds` shows that no agent is active after them.

## References

* A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, *Dominant resource
  fairness: fair allocation of multiple resource types*, 8th USENIX Symposium on Networked
  Systems Design and Implementation (NSDI 11), 2011, Sections 4 and 4.1, Appendix A.1.
* D. C. Parkes, A. D. Procaccia and N. Shah, *Beyond dominant resource fairness: extensions,
  limitations, and indivisibilities*, ACM Transactions on Economics and Computation 3(1),
  Article 3 (2015), Sections 2.1 and 3, Algorithm 1.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace MathlibExt.GameTheory.FairDivision.Leontief

variable {ι ρ : Type*}

namespace DRF

-- The state of the mechanism at the start of a round: the active agents and the surplus of each
-- resource.
structure State (ι ρ : Type*) where
  /-- The active agents. -/
  active : Finset ι
  /-- The surplus of each resource. -/
  surplus : ρ → ℝ

section Load

variable (D : TaskDemands ι ρ)

-- The total normalized demand of the active agents for resource `r`.
noncomputable def load (σ : State ι ρ) (r : ρ) : ℝ := ∑ i ∈ σ.active, D.normalized i r

-- Loads are nonnegative.
theorem load_nonneg (σ : State ι ρ) (r : ρ) : 0 ≤ load D σ r :=
  sum_nonneg fun i _ => D.normalized_nonneg i r

-- An active agent with a positive normalized demand for `r` makes the load of `r` positive.
theorem load_pos_of_mem {σ : State ι ρ} {i : ι} (hi : i ∈ σ.active) {r : ρ}
    (hr : 0 < D.normalized i r) : 0 < load D σ r :=
  hr.trans_le (single_le_sum (fun j _ => D.normalized_nonneg j r) hi)

end Load

section Round

variable [Fintype ρ] (D : TaskDemands ι ρ)

-- The resources the active agents demand.
noncomputable def demanded (σ : State ι ρ) : Finset ρ := univ.filter fun r => 0 < load D σ r

-- The increase of the dominant shares in a round: the least ratio of surplus to load over the
-- resources the active agents demand, and `0` when they demand none.
noncomputable def increment (σ : State ι ρ) : ℝ :=
  if h : (demanded D σ).Nonempty then (demanded D σ).inf' h fun r => σ.surplus r / load D σ r
  else 0

-- One round: the active agents' shares rise by the increment, the surpluses drop by what they
-- receive, and an agent stays active when every resource it demands keeps a positive surplus.
noncomputable def step (σ : State ι ρ) : State ι ρ where
  active := σ.active.filter fun i =>
    ∀ r, 0 < D.normalized i r → 0 < σ.surplus r - increment D σ * load D σ r
  surplus r := σ.surplus r - increment D σ * load D σ r

-- A resource is demanded exactly when its load is positive.
theorem mem_demanded {σ : State ι ρ} {r : ρ} : r ∈ demanded D σ ↔ 0 < load D σ r := by
  simp [demanded]

-- The increment is at most the ratio of surplus to load of every demanded resource.
theorem increment_le {σ : State ι ρ} {r : ρ} (hr : 0 < load D σ r) :
    increment D σ ≤ σ.surplus r / load D σ r := by
  have hmem : r ∈ demanded D σ := (mem_demanded D).2 hr
  rw [increment, dite_eq_left ⟨r, hmem⟩]
  exact inf'_le _ hmem

-- With nonnegative surpluses the increment is nonnegative.
theorem increment_nonneg {σ : State ι ρ} (hs : ∀ r, 0 ≤ σ.surplus r) : 0 ≤ increment D σ := by
  unfold increment
  split_ifs with h
  · exact le_inf' h _ fun r hr => div_nonneg (hs r) ((mem_demanded D).1 hr).le
  · exact le_rfl

-- No surplus drops below zero.
theorem surplus_step_nonneg {σ : State ι ρ} (hs : ∀ r, 0 ≤ σ.surplus r) (r : ρ) :
    0 ≤ (step D σ).surplus r := by
  change 0 ≤ σ.surplus r - increment D σ * load D σ r
  rcases (load_nonneg D σ r).lt_or_eq with h | h
  · have := increment_le D h
    rw [le_div_iff₀ h] at this
    linarith
  · rw [← h, mul_zero, sub_zero]
    exact hs r

-- The active agents only shrink.
theorem active_step_subset (σ : State ι ρ) : (step D σ).active ⊆ σ.active :=
  filter_subset _ _

end Round

variable [Fintype ι] [Fintype ρ] (D : TaskDemands ι ρ)

-- The state at the start of round `t + 1`: every agent active and every surplus `1` at first.
noncomputable def state : ℕ → State ι ρ
  | 0 => ⟨univ, fun _ => 1⟩
  | t + 1 => step D (state t)

-- Surpluses stay nonnegative in every round.
theorem surplus_nonneg (t : ℕ) (r : ρ) : 0 ≤ (state D t).surplus r := by
  induction t generalizing r with
  | zero => exact zero_le_one
  | succ t ih => exact surplus_step_nonneg D ih r

-- Every resource an active agent demands has a positive surplus.
theorem surplus_pos_of_active (t : ℕ) {i : ι} (hi : i ∈ (state D t).active) {r : ρ}
    (hr : 0 < D.normalized i r) : 0 < (state D t).surplus r := by
  cases t with
  | zero => exact zero_lt_one
  | succ t =>
    simp only [state, step, mem_filter] at hi
    exact hi.2 r hr

-- A round with an active agent: the increment is positive, some demanded resource is saturated,
-- and some active agent, which demands it, is frozen.
theorem round_of_nonempty (t : ℕ) (h : (state D t).active.Nonempty) :
    0 < increment D (state D t) ∧
      ∃ r, 0 < load D (state D t) r ∧ (state D (t + 1)).surplus r = 0 ∧
        (state D (t + 1)).active ⊂ (state D t).active := by
  set σ := state D t with hσ
  obtain ⟨i, hi⟩ := h
  obtain ⟨r₁, hr₁⟩ := (D.normalized_spec i).2.2
  have hd₁ : 0 < D.normalized i r₁ := by
    rw [((D.normalized_spec i).2.1 r₁).2 hr₁]; exact one_pos
  have hne : (demanded D σ).Nonempty := ⟨r₁, (mem_demanded D).2 (load_pos_of_mem D hi hd₁)⟩
  obtain ⟨r, hr, hmin⟩ := exists_mem_eq_inf' hne fun r => σ.surplus r / load D σ r
  have hL : 0 < load D σ r := (mem_demanded D).1 hr
  have hinc : increment D σ = σ.surplus r / load D σ r := by
    rw [increment, dite_eq_left hne, hmin]
  -- The increment is positive.
  have hpos : 0 < increment D σ := by
    rw [increment, dite_eq_left hne]
    refine (lt_inf'_iff hne).2 fun r' hr' => ?_
    have hL' := (mem_demanded D).1 hr'
    obtain ⟨j, hj, hdj⟩ := (sum_pos_iff_of_nonneg fun j _ => D.normalized_nonneg j r').1 hL'
    exact div_pos (surplus_pos_of_active D t hj hdj) hL'
  -- The resource attaining the least ratio is saturated.
  have hsat : (state D (t + 1)).surplus r = 0 := by
    change σ.surplus r - increment D σ * load D σ r = 0
    rw [hinc, div_mul_cancel₀ _ hL.ne', sub_self]
  refine ⟨hpos, r, hL, hsat, ?_⟩
  obtain ⟨j, hj, hdj⟩ := (sum_pos_iff_of_nonneg fun j _ => D.normalized_nonneg j r).1 hL
  refine filter_ssubset.2 ⟨j, hj, fun hall => ?_⟩
  have := hall r hdj
  change 0 < (state D (t + 1)).surplus r at this
  rw [hsat] at this
  exact lt_irrefl _ this

-- After `t` rounds at most `n - t` agents are active.
theorem card_active_le (t : ℕ) : #(state D t).active ≤ Fintype.card ι - t := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rcases (state D t).active.eq_empty_or_nonempty with h | h
    · have : (state D (t + 1)).active = ∅ := subset_empty.1 (h ▸ active_step_subset D _)
      simp [this]
    · obtain ⟨-, r, -, -, hss⟩ := round_of_nonempty D t h
      have := card_lt_card hss
      omega

-- No agent is active after `n` rounds.
theorem active_card_eq_empty : (state D (Fintype.card ι)).active = ∅ := by
  have := card_active_le D (Fintype.card ι)
  rw [Nat.sub_self, Nat.le_zero, card_eq_zero] at this
  exact this

variable [DecidableEq ι]

-- The fraction of resource `r` agent `i` receives in round `t + 1`.
noncomputable def roundShare (t : ℕ) (i : ι) (r : ρ) : ℝ :=
  if i ∈ (state D t).active then increment D (state D t) * D.normalized i r else 0

-- The fraction of resource `r` agent `i` receives in the first `n` rounds, `n` the number of
-- agents.
noncomputable def share (i : ι) (r : ρ) : ℝ := ∑ t ∈ range (Fintype.card ι), roundShare D t i r

-- What the agents receive in a round is what the surpluses lose.
theorem sum_roundShare (t : ℕ) (r : ρ) :
    ∑ i, roundShare D t i r = (state D t).surplus r - (state D (t + 1)).surplus r := by
  simp only [roundShare, state, step]
  rw [← sum_filter, ← mul_sum]
  simp [load]

-- Every round gives nonnegative fractions.
theorem roundShare_nonneg (t : ℕ) (i : ι) (r : ρ) : 0 ≤ roundShare D t i r := by
  unfold roundShare
  split_ifs
  · exact mul_nonneg (increment_nonneg D (surplus_nonneg D t)) (D.normalized_nonneg i r)
  · exact le_rfl

-- The fractions DRF allocates are nonnegative.
theorem share_nonneg (i : ι) (r : ρ) : 0 ≤ share D i r :=
  sum_nonneg fun t _ => roundShare_nonneg D t i r

-- The fractions of a resource DRF allocates sum to `1` minus its final surplus.
theorem sum_share (r : ρ) : ∑ i, share D i r = 1 - (state D (Fintype.card ι)).surplus r := by
  simp only [share]
  rw [sum_comm]
  simp only [sum_roundShare]
  rw [sum_range_sub' (fun t => (state D t).surplus r)]
  rfl

-- The fractions of a resource DRF allocates sum to at most `1`.
theorem sum_share_le_one (r : ρ) : ∑ i, share D i r ≤ 1 := by
  rw [sum_share]
  linarith [surplus_nonneg D (Fintype.card ι) r]

-- Agent `i`'s dominant share: the sum of the increments of the rounds in which it is active.
noncomputable def dominantShare (i : ι) : ℝ :=
  ∑ t ∈ range (Fintype.card ι), if i ∈ (state D t).active then increment D (state D t) else 0

-- Every agent receives its dominant share times its normalized demands.
theorem share_eq (i : ι) (r : ρ) : share D i r = dominantShare D i * D.normalized i r := by
  simp only [share, dominantShare, roundShare, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

-- Dominant shares are nonnegative.
theorem dominantShare_nonneg (i : ι) : 0 ≤ dominantShare D i :=
  sum_nonneg fun t _ => by
    split_ifs
    · exact increment_nonneg D (surplus_nonneg D t)
    · exact le_rfl

end DRF

variable [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- **Dominant resource fairness in rounds.** For reported task demands `D` with normalized
demands `d`, DRF allocates in rounds `t = 1, 2, …`. It starts with the surplus `s r 1 = 1` of
every resource `r` and the set `S 1` of all agents active. In round `t`, let
`θ t = min {s r t / ∑ i ∈ S t, d i r : r with ∑ i ∈ S t, d i r > 0}`, or `θ t = 0` when there is
no such `r`; every active agent `i ∈ S t` receives the fraction `A i r t = θ t * d i r` of every
resource `r`, and every other agent nothing; the surpluses become
`s r (t + 1) = s r t - ∑ i ∈ S t, A i r t`; and `S (t + 1)` is the set of agents of `S t` all of
whose demanded resources, those `r` with `d i r > 0`, keep a positive surplus `s r (t + 1)`.
DRF gives agent `i` the fraction `A i r = ∑ t, A i r t` of resource `r`, summed over the rounds
`t = 1, …, n`, where `n` is the number of agents.

Source: introduced here, for ExtendedDRF of Parkes, Procaccia and Shah, ACM Transactions on
Economics and Computation 3(1), Article 3 (2015), Section 3, Algorithm 1 (the authors' copy of
the journal version, the version read), with all weights equal, which is stated there with
rounds repeated while some agent is active, and the progressive filling of Ghodsi, Zaharia,
Hindman, Konwinski, Shenker and Stoica, *Dominant resource fairness: fair allocation of multiple
resource types*, NSDI 2011, Section 4 and Appendix A.1. -/
noncomputable def drf : AllocationMechanism ι ρ := fun D =>
  { share := DRF.share D
    share_nonneg := DRF.share_nonneg D
    sum_share_le_one := DRF.sum_share_le_one D }

/-- **Rounds of dominant resource fairness.** For reported task demands $D$ with normalized
demands $d$ and $n$ agents, let $S_t$, $s_{rt}$ and $\theta_t$ be the active sets, surpluses and
increments of the rounds of dominant resource fairness, in which every active agent $i \in S_t$
receives $\theta_t d_{ir}$ of every resource $r$. Then:
1. in every round $t$ with an active agent, $\theta_t > 0$;
2. in every such round some resource $r$ with $\sum_{i \in S_t} d_{ir} > 0$ is saturated,
   $s_{r,t+1} = 0$, and $S_{t+1}$ is a proper subset of $S_t$;
3. no agent is active in round $n + 1$;
4. every agent $i$ receives $A_{ir} = y_i d_{ir}$ of every resource $r$, with $y_i \ge 0$, and
   its utility is $u_i(A_i) = y_i$: the allocation is non-wasteful and $y_i$ is agent $i$'s
   dominant share.

Source: Parkes, Procaccia and Shah, ACM Transactions on Economics and Computation 3(1),
Article 3 (2015), Section 3: Algorithm 1, the proof of Theorem 3.1 (the mechanism is
non-wasteful, item 4) and the remark after it (each round exhausts a resource that at least one
agent demanded, which bounds the number of rounds by the number of agents; items 2 and 3) (the
authors' copy of the journal version, the version read); Ghodsi, Zaharia, Hindman, Konwinski,
Shenker and Stoica, *Dominant resource fairness: fair allocation of multiple resource types*,
NSDI 2011, Appendix A.1 (progressive filling raises the dominant shares until a resource is
saturated and freezes the users of that resource); derived here: item 1. -/
theorem drf_rounds (D : TaskDemands ι ρ) :
    (∀ t, (DRF.state D t).active.Nonempty →
        0 < DRF.increment D (DRF.state D t) ∧
          ∃ r, 0 < ∑ i ∈ (DRF.state D t).active, D.normalized i r ∧
            (DRF.state D (t + 1)).surplus r = 0 ∧
              (DRF.state D (t + 1)).active ⊂ (DRF.state D t).active) ∧
      (DRF.state D (Fintype.card ι)).active = ∅ ∧
      ∀ i, ∃ y : ℝ, 0 ≤ y ∧ (∀ r, (drf D).share i r = y * D.normalized i r) ∧
        D.utility i ((drf D).share i) = y := by
  refine ⟨fun t h => DRF.round_of_nonempty D t h, DRF.active_card_eq_empty D, fun i => ?_⟩
  refine ⟨DRF.dominantShare D i, DRF.dominantShare_nonneg D i, fun r => DRF.share_eq D i r, ?_⟩
  have : (drf D).share i = fun r => DRF.dominantShare D i * D.normalized i r :=
    funext fun r => DRF.share_eq D i r
  rw [this]
  exact (D.utility_spec i).2 _ (DRF.dominantShare_nonneg D i)

/-- **Dominant resource fairness with positive demands.** For reported task demands $D$ with
normalized demands $d$, a nonempty set of agents, and $d_{ir} > 0$ for every agent $i$ and
resource $r$, let $x = 1 / \max_r \sum_i d_{ir}$. Then:
1. $x$ is the largest real number with $\sum_i x\,d_{ir} \le 1$ for every resource $r$;
2. DRF allocates $A_{ir} = x\,d_{ir}$ to every agent $i$ and resource $r$;
3. every agent's utility, its dominant share, is $u_i(A_i) = x$.

Source: Parkes, Procaccia and Shah, ACM Transactions on Economics and Computation 3(1),
Article 3 (2015), Section 2.1, Eq. (1), and Section 3 (with positive demands DRF is a single
allocation by Eq. (1)) (the authors' copy of the journal version, the version read); Ghodsi,
Zaharia, Hindman, Konwinski, Shenker and Stoica, NSDI 2011, Section 4.1 (the two-user example)
and Appendix A.2, Theorem 13 (with strictly positive demands every user gets the same dominant
share). -/
theorem drf_of_forall_pos [Nonempty ι] (D : TaskDemands ι ρ)
    (hpos : ∀ i r, 0 < D.normalized i r) :
    IsGreatest {z : ℝ | ∀ r, ∑ i, z * D.normalized i r ≤ 1} (1 / ⨆ r, ∑ i, D.normalized i r) ∧
      (∀ i r, (drf D).share i r = (1 / ⨆ r, ∑ i, D.normalized i r) * D.normalized i r) ∧
      ∀ i, D.utility i ((drf D).share i) = 1 / ⨆ r, ∑ i, D.normalized i r := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨r₀, -⟩ := (D.normalized_spec i₀).2.2
  have : Nonempty ρ := ⟨r₀⟩
  set L : ρ → ℝ := fun r => ∑ i, D.normalized i r with hLdef
  have hLpos : ∀ r, 0 < L r := fun r =>
    sum_pos (fun i _ => hpos i r) univ_nonempty
  obtain ⟨rs, hrs⟩ := exists_eq_ciSup_of_finite (f := L)
  have hLle : ∀ r, L r ≤ L rs := fun r => hrs ▸ le_ciSup (Set.finite_range L).bddAbove r
  set x : ℝ := 1 / ⨆ r, L r with hxdef
  have hx : x = 1 / L rs := by rw [hxdef, hrs]
  have hxpos : 0 < x := by rw [hx]; exact one_div_pos.2 (hLpos rs)
  -- The first round: all agents active, every resource demanded, increment `x`.
  have hstate0 : DRF.state D 0 = ⟨univ, fun _ => 1⟩ := rfl
  have hload0 : ∀ r, DRF.load D (DRF.state D 0) r = L r := fun r => by
    simp [DRF.load, hstate0, hLdef]
  have hdem0 : DRF.demanded D (DRF.state D 0) = univ := by
    ext r
    simp only [mem_univ, iff_true]
    exact (DRF.mem_demanded D).2 (by rw [hload0]; exact hLpos r)
  have hinc0 : DRF.increment D (DRF.state D 0) = x := by
    have hne : (DRF.demanded D (DRF.state D 0)).Nonempty := by rw [hdem0]; exact univ_nonempty
    rw [DRF.increment, dite_eq_left hne]
    apply le_antisymm
    · rw [hx]
      have hrs_mem : rs ∈ DRF.demanded D (DRF.state D 0) := by rw [hdem0]; exact mem_univ rs
      refine (inf'_le _ hrs_mem).trans_eq ?_
      rw [hload0]
      rfl
    · refine le_inf' hne _ fun r _ => ?_
      rw [hx, hload0, hstate0]
      exact one_div_le_one_div_of_le (hLpos r) (hLle r)
  -- After the first round no agent is active.
  have hact1 : (DRF.state D 1).active = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    change i ∈ (DRF.step D (DRF.state D 0)).active at hi
    simp only [DRF.step, mem_filter] at hi
    have := hi.2 rs (hpos i rs)
    rw [hinc0, hload0, hx, hstate0, one_div, inv_mul_cancel₀ (hLpos rs).ne', sub_self] at this
    exact lt_irrefl _ this
  have hactt : ∀ t, 1 ≤ t → (DRF.state D t).active = ∅ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hact1
    | succ t _ ih =>
      exact subset_empty.1 (ih ▸ DRF.active_step_subset D (DRF.state D t))
  have hshare : ∀ i r, (drf D).share i r = x * D.normalized i r := by
    intro i r
    change DRF.share D i r = _
    have hn : 0 < Fintype.card ι := Fintype.card_pos
    simp only [DRF.share]
    rw [← Nat.succ_pred_eq_of_pos hn, sum_range_succ']
    have hrest : ∑ t ∈ range (Fintype.card ι).pred, DRF.roundShare D (t + 1) i r = 0 :=
      sum_eq_zero fun t _ => by
        simp [DRF.roundShare, hactt (t + 1) (Nat.le_add_left 1 t)]
    rw [hrest, zero_add]
    have hmem : i ∈ (DRF.state D 0).active := by rw [hstate0]; exact mem_univ i
    rw [DRF.roundShare, ite_eq_left hmem, hinc0]
  refine ⟨⟨fun r => ?_, fun z hz => ?_⟩, hshare, fun i => ?_⟩
  · rw [← mul_sum]
    calc x * L r ≤ x * L rs := mul_le_mul_of_nonneg_left (hLle r) hxpos.le
      _ = 1 := by rw [hx, one_div, inv_mul_cancel₀ (hLpos rs).ne']
  · have := hz rs
    rw [← mul_sum] at this
    rw [hx, le_div_iff₀ (hLpos rs)]
    exact this
  · have : (drf D).share i = fun r => x * D.normalized i r := funext (hshare i)
    rw [this]
    exact (D.utility_spec i).2 x hxpos.le

end MathlibExt.GameTheory.FairDivision.Leontief
