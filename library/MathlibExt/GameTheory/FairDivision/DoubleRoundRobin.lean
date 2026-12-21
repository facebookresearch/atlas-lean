/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.RoundRobin
import Mathlib.Tactic.Linarith

/-!
# The double round-robin algorithm for goods and chores

Agents value items additively, with values of either sign. The double round-robin algorithm of
Aziz, Caragiannis, Igarashi and Walsh lets the agents, in a fixed order, first pick the items that
no agent values positively, padded with dummy items worth `0` so that every agent picks equally
often. Then the agents pick the other items in the reverse order, passing when no remaining item
is worth more than `0` to them. The allocation it produces is EF1 for goods and chores: envy is
removed by erasing one item of the two bundles from both of them.

## Main results

* `IsDoubleRoundRobinRun`: a run of the algorithm, with any tie-breaking.
* `doubleRoundRobinAllocation`: the allocation of a run, without the dummy items.
* `ef1_doubleRoundRobinAllocation`: the allocation of every run is EF1 for goods and chores.
* `exists_isDoubleRoundRobinRun`: the algorithm can be run to the end, with fewer than `n` dummy
  items in the first phase.

## Implementation notes

Each phase of a run is a draft in the sense of `IsRoundRobinDraft`: a bijection from turns to the
items of that phase and the dummy items, in which every turn takes an item that the agent values
at least as much as every later one. A dummy item is worth `0` to every agent. In the second
phase the agent at turn `t` is the agent at position `n - 1 - t % n` of the order, and a real item
is taken only if the agent values it positively; a turn that takes a dummy item is a pass. Passes
after the last item are allowed and change nothing.

A run is more general than the source's Algorithm 1, which pads the first phase with fewer than `n`
dummy items and stops the second phase once every item is allocated: a run may have more dummy
items in the first phase, and passes after the last item. `exists_isDoubleRoundRobinRun` gives a
run with the source's padding. The source also bounds the running time of the algorithm, which is
not stated here.

The proof follows the source's inequalities (1)–(4) for two agents `i` and `j`, with `i` before
`j` in the order. In each phase, the turns of `j` are matched with turns of `i` in the same round,
or in the previous one, and every match compares two items available at the earlier turn. This
bounds the envy of `i` by the value of the first item that `j` takes in the second phase, and the
envy of `j` by the value to `j` of the last item that `j` takes in the first phase. When that
item is a dummy item, or there is none, there is no envy, and an item of either bundle with a
suitable sign can be erased.

A run exists: the first phase is a draft of `exists_roundRobinDraft`. For the second phase, take
`n` dummy items for each good and draft with the values that an agent does not value positively
lowered by `1`. Then an agent takes such an item only if no dummy item remains, but the agent who
values a remaining good positively takes a good in every round, so the dummy items cannot run out
first. With only positive goods taken, the draft for the lowered values is also a draft for the
values themselves.

The fairness notion is stated as the model page's specification of EF1 reads. That page is the
`def_wanted` placeholder `mixedFairDivisionNotions` in `WantedExt`, which is not used here.

## References

* H. Aziz, I. Caragiannis, A. Igarashi and T. Walsh, *Fair allocation of indivisible goods and
  chores*, Autonomous Agents and Multi-Agent Systems 36 (2022), article 3; Proceedings of the
  28th International Joint Conference on Artificial Intelligence (IJCAI 2019), 53–59;
  arXiv:1807.10684v4: Algorithm 1 and Theorem 1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι γ : Type*} {n : ℕ} [NeZero n]

/-- **Run of the double round-robin algorithm.** Let `order` list $n \ge 1$ agents, and let the
agents value the items additively, with values $v_i(o)$ of either sign. A run is a pair of drafts.

* The first phase allocates the items that no agent values positively ($v_i(o) \le 0$ for every
  agent $i$), together with $k$ dummy items worth $0$ to every agent, in $a n$ turns: `chores t` is
  the item taken at turn $t$, by the agent at position $t \bmod n$ of `order`, and that agent values
  it at least as much as every item taken later in the phase.
* The second phase allocates the items that some agent values positively, in the reverse order:
  `goods t` is the item taken at turn $t$, by the agent at position $n - 1 - (t \bmod n)$ of
  `order`, who values it at least as much as every item taken later, dummy items worth $0$
  included, and, if it is not a dummy item, values it positively. If no remaining item is worth
  more than $0$ to that agent, the agent takes one of the $D$ dummy items, that is, passes.

Ties may be broken in any way.

Source: introduced here, for the double round-robin algorithm of H. Aziz, I. Caragiannis,
A. Igarashi and T. Walsh, *Fair allocation of indivisible goods and chores*, Autonomous Agents and
Multi-Agent Systems 36 (2022), article 3; Proceedings of the 28th International Joint Conference
on Artificial Intelligence (IJCAI 2019), 53–59 (numbering of arXiv:1807.10684v4, the version read:
Algorithm 1, p. 8), which is stated there with fewer than $n$ dummy items in the first phase and
stops once every item is allocated. -/
def IsDoubleRoundRobinRun (order : Fin n ≃ ι) (v : ι → γ → ℝ) {a k T D : ℕ}
    (chores : Fin (a * n) ≃ ({o : γ // ∀ i, v i o ≤ 0} ⊕ Fin k))
    (goods : Fin T ≃ ({o : γ // ∃ i, 0 < v i o} ⊕ Fin D)) : Prop :=
  IsRoundRobinDraft order (fun i => Sum.elim (fun o => v i o.1) fun _ => 0) chores ∧
    IsRoundRobinDraft (Fin.revPerm.trans order) (fun i => Sum.elim (fun o => v i o.1) fun _ => 0)
      goods ∧
    ∀ (t : Fin T) (o : {o : γ // ∃ i, 0 < v i o}), goods t = Sum.inl o →
      0 < v (order (Fin.rev (Fin.ofNat n t.val))) o.1

open Classical in
/-- **Allocation of a run of the double round-robin algorithm.** Each item goes to the agent who
took it in the run `chores`, `goods` of `IsDoubleRoundRobinRun`; the dummy items are dropped.

Source: H. Aziz, I. Caragiannis, A. Igarashi and T. Walsh, *Fair allocation of indivisible goods
and chores*, Autonomous Agents and Multi-Agent Systems 36 (2022), article 3; Proceedings of the
28th International Joint Conference on Artificial Intelligence (IJCAI 2019), 53–59; numbering of
arXiv:1807.10684v4 (the version read): Algorithm 1, line 6 (p. 8). -/
noncomputable def doubleRoundRobinAllocation (order : Fin n ≃ ι) (v : ι → γ → ℝ) {a k T D : ℕ}
    (chores : Fin (a * n) ≃ ({o : γ // ∀ i, v i o ≤ 0} ⊕ Fin k))
    (goods : Fin T ≃ ({o : γ // ∃ i, 0 < v i o} ⊕ Fin D)) (o : γ) : ι :=
  if h : ∀ i, v i o ≤ 0 then roundRobinAllocation order chores (Sum.inl ⟨o, h⟩)
  else roundRobinAllocation (Fin.revPerm.trans order) goods
    (Sum.inl ⟨o, by simpa using h⟩)

end MathlibExt.GameTheory.FairDivision.Indivisible

end

namespace MathlibExt.GameTheory.FairDivision.Indivisible

open Finset

variable {ι γ β : Type*} {n m : ℕ} [NeZero n]

-- The value, under `f`, of the item taken at turn `t`, and zero past the last turn.
noncomputable def turnValue (pick : Fin m ≃ β) (f : β → ℝ) (t : ℕ) : ℝ :=
  if h : t < m then f (pick ⟨t, h⟩) else 0

theorem turnValue_of_le {pick : Fin m ≃ β} {f : β → ℝ} {t : ℕ} (h : m ≤ t) :
    turnValue pick f t = 0 := by
  simp [turnValue, not_lt.2 h]

-- The items of the agent at position `p` are those taken at the turns `r * n + p`.
theorem sum_bundle_roundRobin [Fintype β] [DecidableEq ι] (σ : Fin n ≃ ι) (pick : Fin m ≃ β)
    (f : β → ℝ) (p : Fin n) :
    ∑ b ∈ bundle (roundRobinAllocation σ pick) (σ p), f b =
      ∑ r ∈ range m, turnValue pick f (r * n + p) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  -- Sum over the turns of position `p`.
  have h1 : ∑ b ∈ bundle (roundRobinAllocation σ pick) (σ p), f b =
      ∑ t ∈ (range m).filter (fun t => t % n = p.val), turnValue pick f t := by
    refine Finset.sum_bij' (fun b _ => (pick.symm b).val)
      (fun t ht => pick ⟨t, mem_range.1 (mem_filter.1 ht).1⟩) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      simp only [bundle, roundRobinAllocation, mem_filter, mem_univ, true_and,
        EmbeddingLike.apply_eq_iff_eq] at hb
      simp only [mem_filter, mem_range, (pick.symm b).isLt, true_and]
      rw [← hb]
      simp [Fin.ofNat]
    · intro t ht
      simp only [mem_filter, mem_range] at ht
      simp only [bundle, roundRobinAllocation, mem_filter, mem_univ, true_and,
        Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
      exact Fin.ext (by simp [Fin.ofNat, ht.2])
    · intro b _
      simp
    · intro t _
      simp
    · intro b _
      simp [turnValue]
  rw [h1]
  -- Reindex the turns `t ≡ p (mod n)` by their rounds `t / n`.
  symm
  rw [← Finset.sum_filter_of_ne (p := fun r => r * n + p.val < m)
    (fun r _ hr => by_contra fun h => hr (turnValue_of_le (not_lt.1 h)))]
  refine Finset.sum_nbij' (fun r => r * n + p.val) (fun t => t / n) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_range] at hr ⊢
    refine ⟨hr.2, ?_⟩
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt p.isLt]
  · intro t ht
    simp only [mem_filter, mem_range] at ht ⊢
    have := Nat.div_add_mod' t n
    refine ⟨lt_of_le_of_lt (Nat.div_le_self _ _) ht.1, ?_⟩
    rw [← ht.2, this]
    exact ht.1
  · intro r _
    rw [add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt p.isLt, zero_add]
  · intro t ht
    simp only [mem_filter, mem_range] at ht
    rw [← ht.2]
    exact Nat.div_add_mod' t n
  · intro r _
    rfl


theorem ofNat_turn (r : ℕ) (p : Fin n) : Fin.ofNat n (r * n + p.val) = p :=
  Fin.ext (by simp [Fin.ofNat, Nat.add_mod, Nat.mod_eq_of_lt p.isLt])

@[deprecated "Use `Fin.ofNat_val_eq_self`." (since := "2026-12-15")]
theorem ofNat_val (p : Fin n) : Fin.ofNat n p.val = p :=
  Fin.ofNat_val_eq_self p

-- A draft picks, at each turn, an item the agent values at least as much as any later pick.
theorem turnValue_le_of_draft {σ : Fin n ≃ ι} {w : ι → β → ℝ} {pick : Fin m ≃ β}
    (h : IsRoundRobinDraft σ w pick) {t u : ℕ} (htu : t ≤ u) (hu : u < m) :
    turnValue pick (w (σ (Fin.ofNat n t))) u ≤ turnValue pick (w (σ (Fin.ofNat n t))) t := by
  have ht : t < m := lt_of_le_of_lt htu hu
  simp only [turnValue, hu, ht, ↓reduceDIte]
  exact h ⟨t, ht⟩ ⟨u, hu⟩ (Fin.mk_le_mk.2 htu)

-- In each round the agent at position `p` picks before the agent at position `q > p`.
theorem sum_turnValue_le_same_round {σ : Fin n ≃ ι} {w : ι → β → ℝ} {pick : Fin m ≃ β}
    (h : IsRoundRobinDraft σ w pick) {p q : Fin n} (hpq : p < q)
    (hnn : ∀ r, m ≤ r * n + q → r * n + p < m → 0 ≤ turnValue pick (w (σ p)) (r * n + p)) :
    ∑ r ∈ range m, turnValue pick (w (σ p)) (r * n + q) ≤
      ∑ r ∈ range m, turnValue pick (w (σ p)) (r * n + p) := by
  refine sum_le_sum fun r _ => ?_
  by_cases hq : r * n + q < m
  · have := turnValue_le_of_draft h (t := r * n + p) (u := r * n + q)
      (Nat.add_le_add_left (Fin.lt_def.1 hpq).le _) hq
    rwa [ofNat_turn] at this
  · rw [turnValue_of_le (not_lt.1 hq)]
    by_cases hp : r * n + p < m
    · exact hnn r (not_lt.1 hq) hp
    · rw [turnValue_of_le (not_lt.1 hp)]

-- Each turn of position `p` after the first round comes after the turn of position `q` in the
-- previous round.
theorem sum_turnValue_le_prev_round {σ : Fin n ≃ ι} {w : ι → β → ℝ} {pick : Fin m ≃ β}
    (h : IsRoundRobinDraft σ w pick) (p q : Fin n) :
    ∑ r ∈ range m, turnValue pick (w (σ q)) ((r + 1) * n + p) ≤
      ∑ r ∈ range m,
        if (r + 1) * n + p < m then turnValue pick (w (σ q)) (r * n + q) else 0 := by
  refine sum_le_sum fun r _ => ?_
  split_ifs with hm
  · have hq := q.isLt
    have := turnValue_le_of_draft h (t := r * n + q) (u := (r + 1) * n + p)
      (by rw [Nat.succ_mul]; omega) hm
    rwa [ofNat_turn] at this
  · rw [turnValue_of_le (not_lt.1 hm)]

-- Split off the first round.
theorem sum_turnValue_eq_first_add (pick : Fin m ≃ β) (f : β → ℝ) (p : Fin n) :
    ∑ r ∈ range m, turnValue pick f (r * n + p) =
      turnValue pick f p + ∑ r ∈ range m, turnValue pick f ((r + 1) * n + p) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hlast : turnValue pick f (m * n + p) = 0 :=
    turnValue_of_le (le_trans (Nat.le_mul_of_pos_right m hn) (Nat.le_add_right _ _))
  have := sum_range_succ (fun r => turnValue pick f (r * n + p)) m
  rw [hlast, add_zero] at this
  rw [← this, sum_range_succ']
  simp [add_comm]

-- With complete rounds, the turns of position `q` before the last round.
theorem sum_turnValue_add_last {a : ℕ} (pick : Fin (a * n) ≃ β) (f : β → ℝ) (p q : Fin n) :
    (∑ r ∈ range (a * n),
        if (r + 1) * n + p < a * n then turnValue pick f (r * n + q) else 0) +
      turnValue pick f ((a - 1) * n + q) =
      ∑ r ∈ range (a * n), turnValue pick f (r * n + q) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp := p.isLt
  have hq := q.isLt
  -- Only the rounds `r < a` have a turn of position `q`.
  have hrange : ∑ r ∈ range (a * n), turnValue pick f (r * n + q) =
      ∑ r ∈ range a, turnValue pick f (r * n + q) := by
    symm
    refine sum_subset (fun r hr => mem_range.2 ?_) fun r _ hr => turnValue_of_le ?_
    · exact lt_of_lt_of_le (mem_range.1 hr) (Nat.le_mul_of_pos_right a hn)
    · exact le_trans (Nat.mul_le_mul_right n (not_lt.1 (mt mem_range.2 hr)))
        (Nat.le_add_right _ _)
  have hcond (r : ℕ) : (r + 1) * n + p < a * n ↔ r + 1 < a := by
    constructor
    · intro h
      by_contra hc
      exact absurd h (not_lt.2 (le_trans (Nat.mul_le_mul_right n (not_lt.1 hc))
        (Nat.le_add_right _ _)))
    · intro h
      calc (r + 1) * n + p < (r + 1) * n + n := Nat.add_lt_add_left hp _
        _ = (r + 2) * n := (Nat.succ_mul (r + 1) n).symm
        _ ≤ a * n := Nat.mul_le_mul_right n h
  simp_rw [hcond]
  rw [hrange]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [turnValue]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [sum_range_succ, Nat.add_sub_cancel]
  congr 1
  rw [← sum_filter]
  congr 1
  ext r
  simp only [mem_filter, mem_range]
  constructor
  · intro h
    omega
  · intro h
    exact ⟨lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ hn), by omega⟩


omit [NeZero n] in
-- With complete rounds, a turn of position `q` in a round reaching past the end has no turn of
-- position `p` in that round either.
theorem false_of_complete_round {a r : ℕ} {p q : Fin n} (hq : a * n ≤ r * n + q)
    (hp : r * n + p < a * n) : False := by
  have hr : r < a := by
    by_contra h
    exact absurd hp (not_lt.2 (le_trans (Nat.mul_le_mul_right n (not_lt.1 h))
      (Nat.le_add_right _ _)))
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at this
  have := q.isLt
  omega

-- An agent never envies a bundle it values at most as much as its own, and then some item of
-- the two bundles can be erased from both.
theorem exists_erase_le_of_le [Fintype γ] [DecidableEq γ] [DecidableEq ι] {v : ι → γ → ℝ}
    {A : γ → ι} {i j : ι} (hle : bundleValue v i (bundle A j) ≤ bundleValue v i (bundle A i))
    (hne : (bundle A i ∪ bundle A j).Nonempty) :
    ∃ o ∈ bundle A i ∪ bundle A j,
      bundleValue v i ((bundle A j).erase o) ≤ bundleValue v i ((bundle A i).erase o) := by
  have hmem (o : γ) (x : ι) : o ∈ bundle A x ↔ A o = x := by simp [bundle]
  by_cases hij : i = j
  · subst hij
    obtain ⟨o, ho⟩ := hne
    exact ⟨o, ho, le_rfl⟩
  by_cases hj : ∃ o ∈ bundle A j, 0 ≤ v i o
  · obtain ⟨o, ho, hv⟩ := hj
    have hoi : o ∉ bundle A i := fun h => hij (((hmem o i).1 h).symm.trans ((hmem o j).1 ho))
    refine ⟨o, mem_union_right _ ho, ?_⟩
    rw [erase_eq_of_notMem hoi]
    unfold bundleValue at hle ⊢
    rw [sum_erase_eq_sub ho]
    linarith
  by_cases hi : ∃ o ∈ bundle A i, v i o ≤ 0
  · obtain ⟨o, ho, hv⟩ := hi
    have hoj : o ∉ bundle A j := fun h => hij (((hmem o i).1 ho).symm.trans ((hmem o j).1 h))
    refine ⟨o, mem_union_left _ ho, ?_⟩
    rw [erase_eq_of_notMem hoj]
    unfold bundleValue at hle ⊢
    rw [sum_erase_eq_sub ho]
    linarith
  push Not at hj hi
  obtain ⟨o, ho⟩ := hne
  refine ⟨o, ho, ?_⟩
  unfold bundleValue
  exact (sum_nonpos fun x hx => (hj x (mem_of_mem_erase hx)).le).trans
    (sum_nonneg fun x hx => (hi x (mem_of_mem_erase hx)).le)

section Run

variable [Fintype γ] [DecidableEq ι] {order : Fin n ≃ ι} {v : ι → γ → ℝ} {a k T D : ℕ}
  {chores : Fin (a * n) ≃ ({o : γ // ∀ i, v i o ≤ 0} ⊕ Fin k)}
  {goods : Fin T ≃ ({o : γ // ∃ i, 0 < v i o} ⊕ Fin D)}

omit [Fintype γ] [DecidableEq ι] in
-- The agent who picked a chore receives it.
theorem doubleRoundRobinAllocation_of_chores {t : Fin (a * n)} {c : {o : γ // ∀ i, v i o ≤ 0}}
    (hc : chores t = Sum.inl c) :
    doubleRoundRobinAllocation order v chores goods c.1 = order (Fin.ofNat n t.val) := by
  have ht : chores.symm (Sum.inl c) = t := chores.symm_apply_eq.2 hc.symm
  simp [doubleRoundRobinAllocation, c.2, roundRobinAllocation, ht]

omit [Fintype γ] [DecidableEq ι] in
-- The agent who picked a good receives it.
theorem doubleRoundRobinAllocation_of_goods {t : Fin T} {g : {o : γ // ∃ i, 0 < v i o}}
    (hg : goods t = Sum.inl g) :
    doubleRoundRobinAllocation order v chores goods g.1 = order (Fin.rev (Fin.ofNat n t.val)) := by
  have ht : goods.symm (Sum.inl g) = t := goods.symm_apply_eq.2 hg.symm
  have hng : ¬ ∀ i, v i g.1 ≤ 0 := by
    obtain ⟨i, hi⟩ := g.2
    exact fun h => absurd (h i) (not_le.2 hi)
  simp [doubleRoundRobinAllocation, hng, roundRobinAllocation, ht]

-- The value of a bundle is the value of its picks in the two phases.
theorem bundleValue_doubleRoundRobin (x y : ι) :
    bundleValue v y (bundle (doubleRoundRobinAllocation order v chores goods) x) =
      ∑ r ∈ range (a * n), turnValue chores (Sum.elim (fun o => v y o.1) fun _ => 0)
          (r * n + order.symm x) +
        ∑ r ∈ range T, turnValue goods (Sum.elim (fun o => v y o.1) fun _ => 0)
          (r * n + Fin.rev (order.symm x)) := by
  classical
  have h1 := sum_bundle_roundRobin order chores (Sum.elim (fun o => v y o.1) fun _ => 0)
    (order.symm x)
  have h2 := sum_bundle_roundRobin (Fin.revPerm.trans order) goods
    (Sum.elim (fun o => v y o.1) fun _ => 0) (Fin.rev (order.symm x))
  simp only [Equiv.apply_symm_apply, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] at h1 h2
  rw [← h1, ← h2]
  unfold bundleValue bundle
  rw [sum_filter, ← Fintype.sum_subtype_add_sum_subtype (fun o => ∀ i, v i o ≤ 0), sum_filter,
    sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ite_self, sum_const_zero, add_zero]
  congr 1
  · refine Fintype.sum_congr _ _ fun c => ?_
    simp [doubleRoundRobinAllocation, c.2]
  · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun o => by simp) _ _ fun g => ?_
    have hng : ¬ ∀ i, v i g.1 ≤ 0 := g.2
    simp only [doubleRoundRobinAllocation, hng, ↓reduceDIte]
    rfl

omit [Fintype γ] [DecidableEq ι] [NeZero n] in
-- No agent values a chore or a dummy positively.
theorem turnValue_chores_nonpos (y : ι) (t : ℕ) :
    turnValue chores (Sum.elim (fun o => v y o.1) fun _ => 0) t ≤ 0 := by
  unfold turnValue
  split_ifs with ht
  · rcases chores ⟨t, ht⟩ with c | d
    · exact c.2 y
    · exact le_rfl
  · exact le_rfl

omit [Fintype γ] [DecidableEq ι] in
-- In the second phase every agent values its own picks at least `0`.
theorem turnValue_goods_nonneg
    (hpos : ∀ (t : Fin T) (o : {o : γ // ∃ i, 0 < v i o}), goods t = Sum.inl o →
      0 < v (order (Fin.rev (Fin.ofNat n t.val))) o.1) (p : Fin n) (r : ℕ) :
    0 ≤ turnValue goods (Sum.elim (fun o => v (order (Fin.rev p)) o.1) fun _ => 0) (r * n + p) := by
  unfold turnValue
  split_ifs with ht
  · rcases hg : goods ⟨r * n + p, ht⟩ with g | d
    · have := hpos _ g hg
      rw [ofNat_turn] at this
      exact this.le
    · exact le_rfl
  · exact le_rfl

end Run


section Existence

variable [Finite γ]

-- The first phase can always be run: pad the chores with fewer than `n` dummy items to a
-- multiple of `n`, and draft them.
theorem exists_choresDraft (order : Fin n ≃ ι) (v : ι → γ → ℝ) :
    ∃ (a k : ℕ) (chores : Fin (a * n) ≃ ({o : γ // ∀ i, v i o ≤ 0} ⊕ Fin k)), k < n ∧
      IsRoundRobinDraft order (fun i => Sum.elim (fun o => v i o.1) fun _ => 0) chores := by
  classical
  have := Fintype.ofFinite γ
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  -- The fewest rounds holding all the chores.
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card {o : γ // ∀ i, v i o ≤ 0} = c := ⟨_, rfl⟩
  obtain ⟨a, hca, hac⟩ : ∃ a, c ≤ a * n ∧ a * n < c + n := ⟨(c + n - 1) / n, by
    have := Nat.lt_div_mul_add (a := c + n - 1) hn
    omega, by
    have := Nat.div_mul_le_self (c + n - 1) n
    omega⟩
  obtain ⟨pick, hpick⟩ := exists_roundRobinDraft order
    (fun i => Sum.elim (fun o : {o : γ // ∀ i, v i o ≤ 0} => v i o.1)
      fun _ : Fin (a * n - c) => (0 : ℝ))
  have hcard : Fintype.card ({o : γ // ∀ i, v i o ≤ 0} ⊕ Fin (a * n - c)) = a * n := by
    rw [Fintype.card_sum, Fintype.card_fin, hc]
    omega
  exact ⟨a, a * n - c, (finCongr hcard.symm).trans pick, by omega, fun t u htu =>
    hpick (finCongr hcard.symm t) (finCongr hcard.symm u) htu⟩

-- The second phase can always be run with `n` dummy items for each good. Drafting with every
-- item an agent does not value positively lowered by `1`, an agent takes such an item only once
-- the dummy items are gone; but the agent valuing a remaining good positively takes a good in
-- every round, so this happens only after more than `n` turns per good.
theorem exists_goodsDraft (order : Fin n ≃ ι) (v : ι → γ → ℝ) :
    ∃ (T D : ℕ) (goods : Fin T ≃ ({o : γ // ∃ i, 0 < v i o} ⊕ Fin D)),
      IsRoundRobinDraft (Fin.revPerm.trans order) (fun i => Sum.elim (fun o => v i o.1) fun _ => 0)
        goods ∧
      ∀ (t : Fin T) (o : {o : γ // ∃ i, 0 < v i o}), goods t = Sum.inl o →
        0 < v (order (Fin.rev (Fin.ofNat n t.val))) o.1 := by
  classical
  have := Fintype.ofFinite γ
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set g := Fintype.card {o : γ // ∃ i, 0 < v i o}
  set σ : Fin n ≃ ι := Fin.revPerm.trans order
  let w : ι → {o : γ // ∃ i, 0 < v i o} ⊕ Fin (n * g) → ℝ := fun i =>
    Sum.elim (fun o => if 0 < v i o.1 then v i o.1 else v i o.1 - 1) fun _ => 0
  obtain ⟨pick, hpick⟩ := exists_roundRobinDraft σ w
  have hpos : ∀ (t : Fin _) (o : {o : γ // ∃ i, 0 < v i o}), pick t = Sum.inl o →
      0 < v (σ (Fin.ofNat n t.val)) o.1 := by
    intro t o ht
    by_contra hneg
    have hwt : w (σ (Fin.ofNat n t.val)) (pick t) < 0 := by
      simp only [w, ht, Sum.elim_inl, hneg, ↓reduceIte]
      linarith [not_lt.1 hneg]
    -- Every dummy item is taken before `t`.
    have hdum (d : Fin (n * g)) : pick.symm (Sum.inr d) < t := by
      by_contra hle
      have := hpick t (pick.symm (Sum.inr d)) (not_lt.1 hle)
      simp only [Equiv.apply_symm_apply, w, Sum.elim_inr] at this
      linarith
    have hD : n * g ≤ t.val := by
      have := Finset.card_le_card_of_injOn (fun d : Fin (n * g) => (pick.symm (Sum.inr d)).val)
        (s := univ) (t := range t.val) (fun d _ => mem_range.2 (hdum d))
        (fun d _ d' _ h => by simpa using Fin.ext h)
      simpa using this
    -- The agent `y` valuing `o` positively takes a good in each round before the round of `t`.
    obtain ⟨y, hy⟩ := o.2
    set p := σ.symm y
    have hσp : σ p = y := σ.apply_symm_apply y
    have hturn {r : ℕ} (hr : r < t.val / n) : r * n + p.val < t.val := by
      have h1 := Nat.div_add_mod t.val n
      have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul, mul_comm (t.val / n) n] at this
      have := p.isLt
      omega
    have hgood {r : ℕ} (hr : r < t.val / n) :
        ∃ o' : {o : γ // ∃ i, 0 < v i o}, o' ≠ o ∧
          pick ⟨r * n + p.val, (hturn hr).trans t.isLt⟩ = Sum.inl o' := by
      have hle := hpick ⟨r * n + p.val, (hturn hr).trans t.isLt⟩ t (Fin.mk_le_mk.2 (hturn hr).le)
      simp only [ofNat_turn, ht] at hle
      rw [hσp] at hle
      rcases hs : pick ⟨r * n + p.val, (hturn hr).trans t.isLt⟩ with o' | d
      · refine ⟨o', fun h => ?_, rfl⟩
        rw [h, ← ht] at hs
        exact absurd (congrArg Fin.val (pick.injective hs)) (hturn hr).ne
      · rw [hs] at hle
        simp only [w, Sum.elim_inl, Sum.elim_inr, hy, ↓reduceIte] at hle
        linarith
    have hround : t.val / n < g := by
      let f : ℕ → {o : γ // ∃ i, 0 < v i o} := fun r =>
        if h : r * n + p.val < Fintype.card ({o : γ // ∃ i, 0 < v i o} ⊕ Fin (n * g)) then
          Sum.elim id (fun _ => o) (pick ⟨_, h⟩) else o
      have hf {r : ℕ} (hr : r < t.val / n) : ∃ o', o' ≠ o ∧ f r = o' ∧
          pick ⟨r * n + p.val, (hturn hr).trans t.isLt⟩ = Sum.inl o' := by
        obtain ⟨o', hne, hs⟩ := hgood hr
        refine ⟨o', hne, ?_, hs⟩
        simp only [f, (hturn hr).trans t.isLt, ↓reduceDIte, hs, Sum.elim_inl, id]
      have := Finset.card_le_card_of_injOn f (s := range (t.val / n)) (t := univ.erase o)
        (fun r hr => by
          obtain ⟨o', hne, hfr, -⟩ := hf (mem_range.1 hr)
          exact mem_erase.2 ⟨hfr ▸ hne, mem_univ _⟩)
        (fun r hr r' hr' h => by
          obtain ⟨o₁, -, hf₁, hs₁⟩ := hf (mem_range.1 hr)
          obtain ⟨o₂, -, hf₂, hs₂⟩ := hf (mem_range.1 hr')
          have h12 : o₁ = o₂ := hf₁ ▸ hf₂ ▸ h
          rw [h12, ← hs₂] at hs₁
          have := congrArg Fin.val (pick.injective hs₁)
          simp only at this
          exact Nat.eq_of_mul_eq_mul_right hn (by omega))
      rw [card_range, card_erase_of_mem (mem_univ _), card_univ] at this
      have : 0 < g := Fintype.card_pos_iff.2 ⟨o⟩
      omega
    -- So `t` comes before the `n * g`-th turn, a contradiction.
    have h1 := Nat.div_add_mod t.val n
    have h2 := Nat.mod_lt t.val hn
    have h3 := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hround)
    rw [Nat.mul_succ] at h3
    omega
  refine ⟨_, n * g, pick, fun t u htu => ?_, hpos⟩
  -- With the goods taken positive, the draft for the lowered values is a draft.
  have hle := hpick t u htu
  rcases ht : pick t with o | d
  · have hto := hpos t o ht
    rw [ht] at hle
    rcases hu : pick u with o' | d'
    · rw [hu] at hle
      simp only [w, Sum.elim_inl, hto, ↓reduceIte] at hle ⊢
      split_ifs at hle with h'
      · exact hle
      · linarith [not_lt.1 h']
    · simp only [Sum.elim_inl, Sum.elim_inr]
      exact hto.le
  · rw [ht] at hle
    rcases hu : pick u with o' | d'
    · rw [hu] at hle
      simp only [w, Sum.elim_inl, Sum.elim_inr] at hle ⊢
      split_ifs at hle with h'
      · linarith
      · linarith [not_lt.1 h']
    · simp

end Existence

end MathlibExt.GameTheory.FairDivision.Indivisible

public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

open Finset

variable {ι γ : Type*} {n : ℕ} [NeZero n]

/-- **The double round-robin algorithm gives EF1 for mixed items.** Let $n \ge 1$ agents, listed
by `order`, value finitely many items additively, with values $v_i(o)$ of either sign. Let
$M^- = \{o : v_i(o) \le 0 \text{ for all } i\}$ be the items that no agent values positively. The
double round-robin algorithm pads $M^-$ with dummy items of value $0$ so that its size is a
multiple of $n$, and lets the agents pick items of $M^-$ in the order $1, \dots, n$, round after
round. Then the agents pick the remaining items in the order $n, \dots, 1$, each agent passing
(picking a dummy item of value $0$) when no remaining item has positive value for it. Every agent
picks an item it values most among those remaining, with any tie-breaking (`IsDoubleRoundRobinRun`).
Then the allocation $X$ that gives each item to the agent who picked it is EF1: for all agents $i$
and $j$ with $X_i \cup X_j \ne \emptyset$, there is an item $o \in X_i \cup X_j$ with
$v_i(X_j \setminus \{o\}) \le v_i(X_i \setminus \{o\})$.

Source: H. Aziz, I. Caragiannis, A. Igarashi and T. Walsh, *Fair allocation of indivisible goods
and chores*, Autonomous Agents and Multi-Agent Systems 36 (2022), article 3; Proceedings of the
28th International Joint Conference on Artificial Intelligence (IJCAI 2019), 53–59; numbering of
arXiv:1807.10684v4 (the version read): Algorithm 1 and Theorem 1 (pp. 7–9). -/
theorem ef1_doubleRoundRobinAllocation [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    {order : Fin n ≃ ι} {v : ι → γ → ℝ} {a k T D : ℕ}
    {chores : Fin (a * n) ≃ ({o : γ // ∀ i, v i o ≤ 0} ⊕ Fin k)}
    {goods : Fin T ≃ ({o : γ // ∃ i, 0 < v i o} ⊕ Fin D)}
    (h : IsDoubleRoundRobinRun order v chores goods) :
    ∀ i j : ι, (bundle (doubleRoundRobinAllocation order v chores goods) i ∪
        bundle (doubleRoundRobinAllocation order v chores goods) j).Nonempty →
      ∃ o ∈ bundle (doubleRoundRobinAllocation order v chores goods) i ∪
          bundle (doubleRoundRobinAllocation order v chores goods) j,
        bundleValue v i ((bundle (doubleRoundRobinAllocation order v chores goods) j).erase o) ≤
          bundleValue v i
            ((bundle (doubleRoundRobinAllocation order v chores goods) i).erase o) := by
  intro i j hne
  obtain ⟨h1, h2, h3⟩ := h
  set A := doubleRoundRobinAllocation order v chores goods with hA
  have hmem (o : γ) (x : ι) : o ∈ bundle A x ↔ A o = x := by simp [bundle]
  have hVi := bundleValue_doubleRoundRobin (order := order) (chores := chores) (goods := goods) i i
  have hVj := bundleValue_doubleRoundRobin (order := order) (chores := chores) (goods := goods) j i
  rw [← hA] at hVi hVj
  rcases lt_trichotomy (order.symm i) (order.symm j) with hij | hij | hij
  · -- `i` picks before `j` among the chores and after `j` among the goods.
    have e1 := sum_turnValue_le_same_round h1 hij fun r hq hp =>
      (false_of_complete_round hq hp).elim
    simp only [Equiv.apply_symm_apply] at e1
    have hrev : Fin.rev (order.symm j) < Fin.rev (order.symm i) := Fin.rev_lt_rev.2 hij
    have e2 := sum_turnValue_le_prev_round h2 (Fin.rev (order.symm j)) (Fin.rev (order.symm i))
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, Equiv.apply_symm_apply] at e2
    have e3 : ∑ r ∈ range T, (if (r + 1) * n + (Fin.rev (order.symm j)).val < T then
        turnValue goods (Sum.elim (fun o => v i o.1) fun _ => 0) (r * n + Fin.rev (order.symm i))
        else 0) ≤ ∑ r ∈ range T,
        turnValue goods (Sum.elim (fun o => v i o.1) fun _ => 0)
          (r * n + Fin.rev (order.symm i)) := by
      refine sum_le_sum fun r _ => ?_
      split_ifs
      · exact le_rfl
      · have := turnValue_goods_nonneg h3 (Fin.rev (order.symm i)) r
        simpa only [Fin.rev_rev, Equiv.apply_symm_apply] using this
    have e4 := sum_turnValue_eq_first_add goods (Sum.elim (fun o => v i o.1) fun _ => 0)
      (Fin.rev (order.symm j))
    -- `i` values `j`'s bundle at most its own plus `j`'s first pick among the goods.
    have key : bundleValue v i (bundle A j) ≤ bundleValue v i (bundle A i) +
        turnValue goods (Sum.elim (fun o => v i o.1) fun _ => 0) (Fin.rev (order.symm j)) := by
      rw [hVi, hVj]
      linarith
    by_cases hT : (Fin.rev (order.symm j)).val < T
    · rcases hg : goods ⟨_, hT⟩ with g | d
      · have hgj : A g.1 = j := by
          rw [hA, doubleRoundRobinAllocation_of_goods hg]
          simp only [Fin.ofNat_val_eq_self, Fin.rev_rev, Equiv.apply_symm_apply]
        have hgi : g.1 ∉ bundle A i := fun hx => (by
          rw [hmem, hgj] at hx
          exact hij.ne (congrArg order.symm hx.symm))
        refine ⟨g.1, mem_union_right _ ((hmem _ _).2 hgj), ?_⟩
        rw [erase_eq_of_notMem hgi]
        have hval : turnValue goods (Sum.elim (fun o => v i o.1) fun _ => 0)
            (Fin.rev (order.symm j)) = v i g.1 := by
          simp only [turnValue, hT, ↓reduceDIte, hg, Sum.elim_inl]
        unfold bundleValue at key ⊢
        rw [sum_erase_eq_sub ((hmem _ _).2 hgj)]
        linarith
      · have hval : turnValue goods (Sum.elim (fun o => v i o.1) fun _ => 0)
            (Fin.rev (order.symm j)) = 0 := by
          simp only [turnValue, hT, ↓reduceDIte, hg, Sum.elim_inr]
        exact exists_erase_le_of_le (by linarith) hne
    · rw [turnValue_of_le (not_lt.1 hT), add_zero] at key
      exact exists_erase_le_of_le key hne
  · -- The same agent.
    have hji : i = j := order.symm.injective hij
    subst hji
    obtain ⟨o, ho⟩ := hne
    exact ⟨o, ho, le_rfl⟩
  · -- `j` picks before `i` among the chores and after `i` among the goods.
    have e1 := sum_turnValue_le_prev_round h1 (order.symm j) (order.symm i)
    simp only [Equiv.apply_symm_apply] at e1
    have e2 := sum_turnValue_add_last chores (Sum.elim (fun o => v i o.1) fun _ => 0)
      (order.symm j) (order.symm i)
    have e3 := sum_turnValue_eq_first_add chores (Sum.elim (fun o => v i o.1) fun _ => 0)
      (order.symm j)
    have e4 := turnValue_chores_nonpos (chores := chores) i (order.symm j)
    have hrev : Fin.rev (order.symm i) < Fin.rev (order.symm j) := Fin.rev_lt_rev.2 hij
    have e5 := sum_turnValue_le_same_round h2 hrev fun r _ _ => by
      have := turnValue_goods_nonneg h3 (Fin.rev (order.symm i)) r
      simpa only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, Equiv.apply_symm_apply]
        using this
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, Equiv.apply_symm_apply] at e5
    -- `i` values `j`'s bundle at most its own less its last pick among the chores.
    have key : bundleValue v i (bundle A j) ≤ bundleValue v i (bundle A i) -
        turnValue chores (Sum.elim (fun o => v i o.1) fun _ => 0) ((a - 1) * n + order.symm i) := by
      rw [hVi, hVj]
      linarith
    by_cases hL : (a - 1) * n + (order.symm i).val < a * n
    · rcases hc : chores ⟨_, hL⟩ with c | d
      · have hci : A c.1 = i := by
          rw [hA, doubleRoundRobinAllocation_of_chores hc]
          simp only [ofNat_turn, Equiv.apply_symm_apply]
        have hcj : c.1 ∉ bundle A j := fun hx => (by
          rw [hmem, hci] at hx
          exact hij.ne' (congrArg order.symm hx))
        refine ⟨c.1, mem_union_left _ ((hmem _ _).2 hci), ?_⟩
        rw [erase_eq_of_notMem hcj]
        have hval : turnValue chores (Sum.elim (fun o => v i o.1) fun _ => 0)
            ((a - 1) * n + order.symm i) = v i c.1 := by
          simp only [turnValue, hL, ↓reduceDIte, hc, Sum.elim_inl]
        unfold bundleValue at key ⊢
        rw [sum_erase_eq_sub ((hmem _ _).2 hci)]
        linarith
      · have hval : turnValue chores (Sum.elim (fun o => v i o.1) fun _ => 0)
            ((a - 1) * n + order.symm i) = 0 := by
          simp only [turnValue, hL, ↓reduceDIte, hc, Sum.elim_inr]
        exact exists_erase_le_of_le (by linarith) hne
    · rw [turnValue_of_le (not_lt.1 hL), sub_zero] at key
      exact exists_erase_le_of_le key hne


/-- **The double round-robin algorithm allocates every item.** Let $n \ge 1$ agents, listed by
`order`, value finitely many items additively, with values $v_i(o)$ of either sign. Then the
double round-robin algorithm can be run to the end (`IsDoubleRoundRobinRun`): the items that no
agent values positively are padded with fewer than $n$ dummy items of value $0$, so that their
number is a multiple of $n$, and in the second phase every remaining item is positive for some
agent, so all the items are allocated.

Source: H. Aziz, I. Caragiannis, A. Igarashi and T. Walsh, *Fair allocation of indivisible goods
and chores*, Autonomous Agents and Multi-Agent Systems 36 (2022), article 3; Proceedings of the
28th International Joint Conference on Artificial Intelligence (IJCAI 2019), 53–59; numbering of
arXiv:1807.10684v4 (the version read): Algorithm 1 (p. 8) and the running time in the proof of
Theorem 1, with at most as many iterations as items (p. 9). -/
theorem exists_isDoubleRoundRobinRun [Finite γ] (order : Fin n ≃ ι) (v : ι → γ → ℝ) :
    ∃ (a k T D : ℕ) (chores : Fin (a * n) ≃ ({o : γ // ∀ i, v i o ≤ 0} ⊕ Fin k))
      (goods : Fin T ≃ ({o : γ // ∃ i, 0 < v i o} ⊕ Fin D)),
      k < n ∧ IsDoubleRoundRobinRun order v chores goods := by
  obtain ⟨a, k, chores, hk, h1⟩ := exists_choresDraft order v
  obtain ⟨T, D, goods, h2, h3⟩ := exists_goodsDraft order v
  exact ⟨a, k, T, D, chores, goods, hk, h1, h2, h3⟩

end MathlibExt.GameTheory.FairDivision.Indivisible

end
