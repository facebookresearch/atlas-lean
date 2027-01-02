/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# RESOURCE CONSTRAINED SCHEDULING with precedence and 0-or-B requirements is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS10] RESOURCE CONSTRAINED
SCHEDULING, p. 239, comment: "If each resource requirement is restricted to be either 0 or
B_i, the problem is NP-complete for m = 2, r = 1, and < arbitrary [Ullman, 1976]";
J. D. Ullman, "Complexity of sequencing problems", in E. G. Coffman, Jr. (ed.), *Computer and
Job/Shop Scheduling Theory*, John Wiley & Sons, New York (1976), 139-164.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBoundDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.Nat.Count

/-!
# RESOURCE CONSTRAINED SCHEDULING with precedence and 0-or-B requirements is NP-complete

The problem RESOURCE CONSTRAINED SCHEDULING
(`MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling`) with a partial order `<`
on the tasks added, in the case `m = 2`, `r = 1`, each resource requirement either `0` or `B_1`,
and `<` arbitrary. INSTANCE: a set `T` of tasks, each having length `l(t) = 1`, `m = 2`
processors, `r = 1` resource with bound `B_1 ∈ ℤ⁺`, a resource requirement `R_1(t) ∈ {0, B_1}`
for each task `t`, a partial order `<` on `T`, and an overall deadline `D ∈ ℤ⁺`. QUESTION: is
there an `m`-processor schedule `σ` for `T` that meets the overall deadline `D`, obeys the
precedence constraints (`t < t'` implies `σ(t') ≥ σ(t) + l(t) = σ(t) + 1`, as in PRECEDENCE
CONSTRAINED SCHEDULING, [SS9]) and obeys the resource constraints, i.e., such that for all
`u ≥ 0`, if `S(u)` is the set of all `t ∈ T` for which `σ(t) ≤ u < σ(t) + l(t)`, then for each
resource `i` the sum of `R_i(t)` over all `t ∈ S(u)` is at most `B_i`?

An instance is a RESOURCE CONSTRAINED SCHEDULING instance (the numbers `m` and `r`, the bounds,
one requirement row per task, and `D`; tasks are `Fin n`, resources `Fin r`) together with the
list of the pairs `(t, t')` with `t < t'`, required to name tasks and to form a strict order
(Mathlib's `IsStrictOrder`: irreflexive and transitive), as in
`MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling`. The schedule, `S(u)`
(`running`), the requirements (`req`) and the bounds (`bound`) are those of
`ResourceConstrainedScheduling`. `PrecedenceWellFormed` and `PrecedenceFeasible` state the
problem with a partial order for arbitrary `m` and `r`; `WellFormed` adds `m = 2`, `r = 1` and
`R_1(t) ∈ {0, B_1}`. Numbers use the binary encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The reduction from SAT (`Cslib.CookLevin.satDec`) is proved here. Membership in
`Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBoundMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound

open ResourceConstrainedScheduling (Task req bound running)
open DensestKSubgraph (DensestKSubgraphInstance DensestKSubgraphFeasible densestKSubgraphDec)

variable {n k t x y : ℕ} {es : List (ℕ × ℕ)}

/-! ### The instance -/

-- The deadline, which is also the number of clock tasks.
private def slots (n : ℕ) (es : List (ℕ × ℕ)) : ℕ := n + 1 + es.length

-- The clock tasks come first, then one task for each of the `n` vertices, then one for each edge.
private def tasks (n : ℕ) (es : List (ℕ × ℕ)) : ℕ := slots n es + n + es.length

-- The tasks that need the resource, for `k ≤ n` and `t ≤ es.length`: every edge task, and the
-- clock tasks outside `[k, k + t)` and `[n + 1 + t, slots n es)`.
private def heavy (n : ℕ) (es : List (ℕ × ℕ)) (k t x : ℕ) : Bool :=
  decide (x < k) || (decide (k + t ≤ x) && decide (x < n + 1 + t)) || decide (slots n es + n ≤ x)

-- The clock tasks are ordered as numbers, and an edge task comes after both of its endpoints.
private def precs (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range (slots n es)).flatMap fun y => (List.range (slots n es)).flatMap fun x =>
      if decide (x < y) then [(x, y)] else []) ++
    es.zipIdx.flatMap fun p =>
      [(slots n es + p.1.1, slots n es + n + p.2), (slots n es + p.1.2, slots n es + n + p.2)]

private def inst (n : ℕ) (es : List (ℕ × ℕ)) (k t : ℕ) : PrecedenceResourceSchedulingInstance :=
  ((2, 1, [1], (List.range (tasks n es)).map fun x => [if heavy n es k t x then 1 else 0],
    slots n es), precs n es)

private theorem heavy_iff : heavy n es k t x = true ↔
    x < k ∨ (k + t ≤ x ∧ x < n + 1 + t) ∨ slots n es + n ≤ x := by
  simp [heavy, or_assoc]

private theorem mem_precs : (x, y) ∈ precs n es ↔ (x < y ∧ y < slots n es) ∨
    ∃ q e, es[q]? = some e ∧ y = slots n es + n + q ∧
      (x = slots n es + e.1 ∨ x = slots n es + e.2) := by
  rw [precs, List.mem_append]
  refine or_congr ?_ ?_
  · simp only [List.mem_flatMap, List.mem_range, List.mem_ite_nil_right, List.mem_singleton,
      Prod.mk.injEq, decide_eq_true_eq]
    constructor
    · rintro ⟨y, hy, x, -, h, rfl, rfl⟩
      exact ⟨h, hy⟩
    · exact fun ⟨h, hy⟩ => ⟨y, hy, x, h.trans hy, h, rfl, rfl⟩
  · simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨e, q⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [⟨q, e, he, rfl, Or.inl rfl⟩, ⟨q, e, he, rfl, Or.inr rfl⟩]
    · rintro ⟨q, e, he, rfl, rfl | rfl⟩
      exacts [⟨(e, q), he, Or.inl ⟨rfl, rfl⟩⟩, ⟨(e, q), he, Or.inr ⟨rfl, rfl⟩⟩]

private theorem precs_lt (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (h : (x, y) ∈ precs n es) :
    x < y ∧ y < tasks n es := by
  have hT : tasks n es = slots n es + n + es.length := rfl
  rcases mem_precs.mp h with h | ⟨q, e, he, rfl, h⟩
  · omega
  · have := hb e (List.mem_of_getElem? he)
    have := (List.getElem?_eq_some_iff.mp he).1
    omega

private theorem length_inst : (inst n es k t).1.2.2.2.1.length = tasks n es := by simp [inst]

private theorem req_inst (τ : Task (inst n es k t).1) :
    req (inst n es k t).1 τ 0 = if heavy n es k t τ then 1 else 0 := by
  have h : (τ : ℕ) < tasks n es := τ.isLt.trans_eq length_inst
  simp [req, inst, h]

private theorem wellFormed_inst (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (inst n es k t) := by
  refine ⟨⟨⟨Nat.two_pos, Nat.one_pos, rfl, by simp [inst], ?_, by simp [inst, slots]⟩, ?_, ?_⟩,
    rfl, rfl, fun τ => ?_⟩
  · intro row hrow
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hrow
    refine ⟨rfl, fun j hj => ?_⟩
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    dsimp only [inst, List.getD_cons_zero]
    split_ifs <;> simp
  · intro p hp
    have := precs_lt hb hp
    rw [length_inst]
    omega
  · refine { irrefl := fun a h => (precs_lt hb h).1.false, trans := fun a b c hab hbc => ?_ }
    rcases mem_precs.mp hab with h | ⟨q, e, he, h, -⟩ <;>
      rcases mem_precs.mp hbc with h' | ⟨q', e', he', h', h''⟩
    · exact mem_precs.mpr (Or.inl ⟨h.1.trans h'.1, h'.2⟩)
    · omega
    · omega
    · have := hb e' (List.mem_of_getElem? he')
      omega
  · rw [req_inst]
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]

/-! ### Schedules on task numbers -/

-- No three tasks share a slot (`procs`), and no two tasks that need the resource (`resource`).
private structure Sched (n : ℕ) (es : List (ℕ × ℕ)) (k t : ℕ) (s : ℕ → ℕ) : Prop where
  deadline : ∀ x < tasks n es, s x < slots n es
  procs : ∀ x < tasks n es, ∀ y < tasks n es, ∀ z < tasks n es,
    x ≠ y → x ≠ z → y ≠ z → s x = s y → s x ≠ s z
  resource : ∀ x < tasks n es, ∀ y < tasks n es, x ≠ y →
    heavy n es k t x = true → heavy n es k t y = true → s x ≠ s y
  prec : ∀ x y, (x, y) ∈ precs n es → s x < s y

private theorem feasible_iff (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    PrecedenceFeasible (inst n es k t) ↔ ∃ s, Sched n es k t s := by
  have hrun (σ : Task (inst n es k t).1 → ℕ) (u : ℕ) (τ : Task (inst n es k t).1) :
      τ ∈ running (inst n es k t).1 σ u ↔ σ τ = u := by
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  constructor
  · rintro ⟨σ, hD, hc, hp, hr⟩
    have hval {x : ℕ} (hx : x < tasks n es) : x < (inst n es k t).1.2.2.2.1.length :=
      hx.trans_eq length_inst.symm
    obtain ⟨s, rfl⟩ : ∃ s : ℕ → ℕ, σ = fun τ : Task (inst n es k t).1 => s τ :=
      ⟨fun x => if h : x < (inst n es k t).1.2.2.2.1.length then σ ⟨x, h⟩ else 0,
        funext fun τ => by simp⟩
    refine ⟨s, fun x hx => hD ⟨x, hval hx⟩, ?_, ?_, fun x y h => ?_⟩
    · intro x hx y hy z hz hxy hxz hyz h₁ h₂
      refine (hc (s x)).not_gt (Finset.two_lt_card.mpr ⟨⟨x, hval hx⟩, (hrun _ _ _).mpr rfl,
        ⟨y, hval hy⟩, (hrun _ _ _).mpr h₁.symm, ⟨z, hval hz⟩, (hrun _ _ _).mpr h₂.symm, ?_⟩)
      simpa using ⟨hxy, hxz, hyz⟩
    · intro x hx y hy hxy h₁ h₂ h
      have hs : ({⟨x, hval hx⟩, ⟨y, hval hy⟩} : Finset (Task (inst n es k t).1)) ⊆
          running (inst n es k t).1 (fun τ => s τ) (s x) := by
        simp [Finset.insert_subset_iff, hrun, h]
      have hle := (Finset.sum_le_sum_of_subset hs).trans (hr (s x) 0 Nat.one_pos)
      rw [Finset.sum_pair (by simpa using hxy), req_inst, req_inst, ite_eq_left h₁,
        ite_eq_left h₂] at hle
      exact absurd hle (by decide : ¬ 1 + 1 ≤ 1)
    · have := precs_lt hb h
      exact hp ⟨x, hval (this.1.trans this.2)⟩ ⟨y, hval this.2⟩ h
  · rintro ⟨s, hs⟩
    have hlt (τ : Task (inst n es k t).1) : (τ : ℕ) < tasks n es := τ.isLt.trans_eq length_inst
    refine ⟨fun τ => s τ, fun τ => hs.deadline τ (hlt τ), fun u => ?_,
      fun τ τ' h => hs.prec _ _ h, fun u j hj => ?_⟩
    · by_contra! hc
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hc
      rw [hrun] at ha hb hc
      exact hs.procs a (hlt a) b (hlt b) c (hlt c) (Fin.val_ne_of_ne hab) (Fin.val_ne_of_ne hac)
        (Fin.val_ne_of_ne hbc) (ha.trans hb.symm) (ha.trans hc.symm)
    · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      simp only [req_inst, Finset.sum_boole, Nat.cast_id]
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      rw [Finset.mem_filter, hrun] at ha hb
      by_contra hab
      exact hs.resource a (hlt a) b (hlt b) (Fin.val_ne_of_ne hab) ha.2 hb.2
        (ha.1.trans hb.1.symm)

/-! ### From a schedule to a dense vertex set -/

private theorem densest_of_sched {s : ℕ → ℕ} (hk : k ≤ n) (ht : t ≤ es.length) (hd : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hs : Sched n es k t s) :
    DensestKSubgraphFeasible (n, es, k, t) := by
  have hT : tasks n es = slots n es + n + es.length := rfl
  have hD : slots n es = n + 1 + es.length := rfl
  have clock {u : ℕ} (hu : u < slots n es) : s u = u := by
    have step (d : ℕ) : ∀ u, u + d < slots n es → s u + d ≤ s (u + d) := by
      induction d with
      | zero => exact fun u _ => le_rfl
      | succ d ih =>
        intro u hu
        have h := ih u (by omega)
        have h' := hs.prec (u + d) (u + (d + 1)) (mem_precs.mpr (Or.inl ⟨by omega, hu⟩))
        omega
    have h := step u 0 (by omega)
    have h' := step (slots n es - 1 - u) u (by omega)
    have h'' := hs.deadline (u + (slots n es - 1 - u)) (by omega)
    rw [zero_add] at h
    omega
  -- The edge tasks fill the slots whose clock task does not need the resource.
  have edge (q : ℕ) : heavy n es k t (slots n es + n + q) = true := heavy_iff.mpr (by omega)
  let I := Finset.Ico k (k + t) ∪ Finset.Ico (n + 1 + t) (slots n es)
  have maps : Set.MapsTo (fun q => s (slots n es + n + q)) (Finset.range es.length) I := by
    intro q hq
    rw [Finset.coe_range, Set.mem_Iio] at hq
    have h := hs.deadline (slots n es + n + q) (by omega)
    have h' : ¬ heavy n es k t (s (slots n es + n + q)) = true := fun hh =>
      hs.resource _ (by omega) _ (by omega) (by omega) hh (edge q) (clock h)
    rw [heavy_iff] at h'
    simp only [I, Finset.coe_union, Finset.coe_Ico, Set.mem_union, Set.mem_Ico]
    omega
  have inj : Set.InjOn (fun q => s (slots n es + n + q)) (Finset.range es.length) := by
    intro q hq q' hq' h
    rw [Finset.coe_range, Set.mem_Iio] at hq hq'
    by_contra hne
    exact hs.resource _ (by omega) _ (by omega) (by omega) (edge q) (edge q') h
  have card : I.card ≤ (Finset.range es.length).card := by
    refine (Finset.card_union_le _ _).trans ?_
    simp only [Nat.card_Ico, Finset.card_range]
    omega
  have fill (u : ℕ) (hu : u ∈ Finset.Ico k (k + t)) :
      ∃ q < es.length, s (slots n es + n + q) = u := by
    obtain ⟨q, hq, h⟩ := Finset.surjOn_of_injOn_of_card_le _ maps inj card
      (Finset.mem_coe.mpr (Finset.mem_union_left _ hu))
    exact ⟨q, by simpa using hq, h⟩
  choose! p hp hp' using fill
  have vert {v : ℕ} (hv : v < n) (h : s (slots n es + v) < k + t) : s (slots n es + v) < k := by
    by_contra hlt
    have hu := Finset.mem_Ico.mpr ⟨not_lt.mp hlt, h⟩
    have := hp _ hu
    have hc := clock (hs.deadline (slots n es + v) (by omega))
    exact hs.procs _ (by omega) _ (by omega) _ (by omega) (by omega) (by omega) (by omega) hc
      (hc.trans (hp' _ hu).symm)
  let S := (Finset.range n).filter fun v => s (slots n es + v) < k
  have hS : S.card ≤ k := by
    rw [← Finset.card_range k]
    refine Finset.card_le_card_of_injOn (fun v => s (slots n es + v))
      (fun v hv => by simpa using (Finset.mem_filter.mp hv).2) fun v hv w hw h => ?_
    have hv := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    have hw := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
    have hlt := hs.deadline (slots n es + v) (by omega)
    by_contra hne
    exact hs.procs _ (by omega) _ (by omega) (slots n es + w) (by omega) (by omega)
      (by dsimp only at h; omega) (by omega) (clock hlt) ((clock hlt).trans h)
  obtain ⟨S', hSS, hSn, hSk⟩ := Finset.exists_subsuperset_card_eq
    (Finset.filter_subset _ _ : S ⊆ Finset.range n) hS (by simpa using hk)
  refine ⟨S', fun v hv => Finset.mem_range.mp (hSn hv), hSk,
    es.filter fun e => decide (e.1 ∈ S' ∧ e.2 ∈ S'), List.filter_sublist, ?_, by simp⟩
  have hget {u : ℕ} (hu : u ∈ Finset.Ico k (k + t)) : es[p u]? = some (es.getD (p u) (0, 0)) := by
    rw [List.getD_eq_getElem _ _ (hp u hu), List.getElem?_eq_getElem]
  rw [← List.toFinset_card_of_nodup (hd.filter _)]
  calc t = (Finset.Ico k (k + t)).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn (fun u => es.getD (p u) (0, 0)) (fun u hu => ?_) ?_
  · have hu : u ∈ Finset.Ico k (k + t) := hu
    have he := List.mem_of_getElem? (hget hu)
    have hlt := (Finset.mem_Ico.mp hu).2
    have h₁ := hs.prec _ _ (mem_precs.mpr (Or.inr ⟨_, _, hget hu, rfl, Or.inl rfl⟩))
    have h₂ := hs.prec _ _ (mem_precs.mpr (Or.inr ⟨_, _, hget hu, rfl, Or.inr rfl⟩))
    rw [hp' u hu] at h₁ h₂
    have hb := hb _ he
    simp only [List.coe_toFinset, List.mem_filter, decide_eq_true_eq, Set.mem_ofPred_eq]
    exact ⟨he, hSS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb.1, vert hb.1 (by omega)⟩),
      hSS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb.2, vert hb.2 (by omega)⟩)⟩
  · intro u hu w hw h
    have hu : u ∈ Finset.Ico k (k + t) := hu
    have hw : w ∈ Finset.Ico k (k + t) := hw
    dsimp only at h
    rw [List.getD_eq_getElem _ _ (hp u hu), List.getD_eq_getElem _ _ (hp w hw),
      hd.getElem_inj_iff] at h
    rw [← hp' u hu, ← hp' w hw, h]

/-! ### From a dense vertex set to a schedule -/

-- Place the members of `S` from `a` on and the other numbers below `N` from `b` on.
private theorem exists_slots {N a b : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range N)
    (hab : a + S.card ≤ b) : ∃ g : ℕ → ℕ, Set.InjOn g (Finset.range N) ∧
      (∀ v ∈ S, a ≤ g v ∧ g v < a + S.card) ∧
      ∀ v < N, v ∉ S → b ≤ g v ∧ g v + S.card < b + N := by
  have hlt {T : Finset ℕ} {v : ℕ} (hv : v ∈ T) : Nat.count (· ∈ T) v < T.card := by
    simpa using Nat.count_lt_card (p := (· ∈ T)) T.finite_toSet hv
  have hN : (Finset.range N \ S).card + S.card = N := by
    rw [Finset.card_sdiff_add_card_eq_card hS, Finset.card_range]
  have hmem {v : ℕ} (hv : v < N) (h : v ∉ S) : v ∈ Finset.range N \ S := by simp [hv, h]
  refine ⟨fun v => if v ∈ S then a + Nat.count (· ∈ S) v
    else b + Nat.count (· ∈ Finset.range N \ S) v, ?_, fun v hv => ?_, fun v hv h => ?_⟩
  · intro v hv w hw h
    rw [Finset.coe_range, Set.mem_Iio] at hv hw
    by_cases hvS : v ∈ S <;> by_cases hwS : w ∈ S <;>
      simp only [hvS, hwS, ↓reduceIte] at h
    · exact Nat.count_injective (p := (· ∈ S)) hvS hwS (by omega)
    · have := hlt hvS
      omega
    · have := hlt hwS
      omega
    · exact Nat.count_injective (p := (· ∈ Finset.range N \ S)) (hmem hv hvS) (hmem hw hwS)
        (by omega)
  · have := hlt hv
    simp only [hv, ↓reduceIte]
    omega
  · have := hlt (hmem hv h)
    simp only [h, ↓reduceIte]
    omega

private theorem sched_of_densest (hk : k ≤ n) (ht : t ≤ es.length) (hd : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (h : DensestKSubgraphFeasible (n, es, k, t)) :
    ∃ s, Sched n es k t s := by
  have hT : tasks n es = slots n es + n + es.length := rfl
  have hD : slots n es = n + 1 + es.length := rfl
  obtain ⟨S, hSn, hSk, E, hE, htE, hES⟩ := h
  change S.card = k at hSk
  let Q := (Finset.range es.length).filter fun q => ∀ e, es[q]? = some e → e.1 ∈ S ∧ e.2 ∈ S
  have hQ : t ≤ Q.card := by
    rw [← List.toFinset_card_of_nodup (hd.sublist hE)] at htE
    refine le_trans htE (Finset.card_le_card_of_injOn es.idxOf (fun e he => ?_)
      fun e he e' _ h => (List.idxOf_inj (hE.subset (by simpa using he))).mp h)
    have he : e ∈ E := by simpa using he
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (List.idxOf_lt_length_iff.mpr (hE.subset he)), fun e' h => ?_⟩)
    rw [List.getElem?_idxOf (hE.subset he), Option.some.injEq] at h
    exact h ▸ hES e he
  obtain ⟨A, hA, hAt⟩ := Finset.exists_subset_card_eq hQ
  obtain ⟨g, hg, hg₁, hg₂⟩ := exists_slots (N := n) (a := 0) (b := k + t) (S := S)
    (fun v hv => Finset.mem_range.mpr (hSn v hv)) (by omega)
  obtain ⟨f, hf, hf₁, hf₂⟩ := exists_slots (N := es.length) (a := k) (b := n + 1 + t) (S := A)
    (hA.trans (Finset.filter_subset _ _)) (by omega)
  rw [hSk] at hg₁ hg₂
  rw [hAt] at hf₁ hf₂
  have hgv {v : ℕ} (hv : v < n) : g v < k ∨ (k + t ≤ g v ∧ g v < n + t) := by
    by_cases h : v ∈ S
    · have := hg₁ v h
      omega
    · have := hg₂ v hv h
      omega
  have hfq {q : ℕ} (hq : q < es.length) : (q ∈ A ∧ k ≤ f q ∧ f q < k + t) ∨
      (n + 1 + t ≤ f q ∧ f q < slots n es) := by
    by_cases h : q ∈ A
    · exact Or.inl ⟨h, hf₁ q h⟩
    · have := hf₂ q hq h
      omega
  let s (x : ℕ) : ℕ := if x < slots n es then x else
    if x < slots n es + n then g (x - slots n es) else f (x - (slots n es + n))
  have sc {x : ℕ} (hx : x < slots n es) : s x = x := ite_eq_left hx
  have sv {x : ℕ} (hx : slots n es ≤ x) (hx' : x < slots n es + n) :
      s x = g (x - slots n es) := by simp [s, hx.not_gt, hx']
  have se {x : ℕ} (hx : slots n es + n ≤ x) : s x = f (x - (slots n es + n)) := by
    simp [s, hx.not_gt, show ¬ x < slots n es by omega]
  -- Two tasks share a slot only if exactly one of them is a clock task.
  have share {x y : ℕ} (hx : x < tasks n es) (hy : y < tasks n es) (hxy : x ≠ y)
      (h : s x = s y) : x < slots n es ↔ slots n es ≤ y := by
    rcases lt_or_ge x (slots n es) with hx₁ | hx₁ <;>
      rcases lt_or_ge y (slots n es) with hy₁ | hy₁
    · rw [sc hx₁, sc hy₁] at h
      omega
    · omega
    · omega
    · rcases lt_or_ge x (slots n es + n) with hx₂ | hx₂ <;>
        rcases lt_or_ge y (slots n es + n) with hy₂ | hy₂
      · rw [sv hx₁ hx₂, sv hy₁ hy₂] at h
        have := hg (by simp; omega) (by simp; omega) h
        omega
      · rw [sv hx₁ hx₂, se hy₂] at h
        have := hgv (v := x - slots n es) (by omega)
        have := hfq (q := y - (slots n es + n)) (by omega)
        omega
      · rw [se hx₂, sv hy₁ hy₂] at h
        have := hgv (v := y - slots n es) (by omega)
        have := hfq (q := x - (slots n es + n)) (by omega)
        omega
      · rw [se hx₂, se hy₂] at h
        have := hf (by simp; omega) (by simp; omega) h
        omega
  have apart {x y : ℕ} (hx : x < slots n es) (hy : slots n es ≤ y) (hy' : y < tasks n es)
      (h₁ : heavy n es k t x = true) (h₂ : heavy n es k t y = true) : s x ≠ s y := by
    rw [heavy_iff] at h₁ h₂
    rw [sc hx, se (by omega)]
    have := hfq (q := y - (slots n es + n)) (by omega)
    omega
  refine ⟨s, fun x hx => ?_, fun x hx y hy z hz hxy hxz hyz h₁ h₂ => ?_,
    fun x hx y hy hxy h₁ h₂ h => ?_, fun x y h => ?_⟩
  · rcases lt_or_ge x (slots n es) with h | h
    · rwa [sc h]
    · rcases lt_or_ge x (slots n es + n) with h' | h'
      · rw [sv h h']
        have := hgv (v := x - slots n es) (by omega)
        omega
      · rw [se h']
        have := hfq (q := x - (slots n es + n)) (by omega)
        omega
  · have := share hx hy hxy h₁
    have := share hx hz hxz h₂
    have := share hy hz hyz (h₁.symm.trans h₂)
    omega
  · rcases lt_or_ge x (slots n es) with h' | h'
    · exact apart h' ((share hx hy hxy h).mp h') hy h₁ h₂ h
    · exact apart (not_le.mp (mt (share hx hy hxy h).mpr h'.not_gt)) h' hx h₂ h₁ h.symm
  · rcases mem_precs.mp h with ⟨h, h'⟩ | ⟨q, e, he, rfl, hx⟩
    · rwa [sc h', sc (h.trans h')]
    · have hq := (List.getElem?_eq_some_iff.mp he).1
      have hen := hb e (List.mem_of_getElem? he)
      have hAS (hqA : q ∈ A) := (Finset.mem_filter.mp (hA hqA)).2 e he
      have hv {v : ℕ} (hv : v < n) (hvS : q ∈ A → v ∈ S) :
          s (slots n es + v) < s (slots n es + n + q) := by
        rw [sv (by omega) (by omega), se (by omega), Nat.add_sub_cancel_left,
          Nat.add_sub_cancel_left]
        have := hgv hv
        rcases hfq hq with ⟨hqA, h⟩ | h
        · have := hg₁ v (hvS hqA)
          omega
        · omega
      rcases hx with rfl | rfl
      exacts [hv hen.1 fun hqA => (hAS hqA).1, hv hen.2 fun hqA => (hAS hqA).2]

/-! ### Polynomial time -/

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open PolyRaw (const fst snd snd_fst snd_snd)

private theorem polyLt {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

private theorem polyLe {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun a => decide (f a ≤ g a) :=
  (hf.pair hg).comp BinaryNatArith.natLe_raw

private theorem polyInst {α : Type} [BitstringEncoding α] {n k t : α → ℕ}
    {es : α → List (ℕ × ℕ)} (hn : PolyRaw n) (hes : PolyRaw es) (hk : PolyRaw k)
    (ht : PolyRaw t) (r : Polynomial ℕ)
    (hr : ∀ a, tasks (n a) (es a) ≤ r.eval (bitEncode a).length) :
    PolyRaw fun a => inst (n a) (es a) (k a) (t a) := by
  have hs : PolyRaw fun a => slots (n a) (es a) :=
    (hn.natAdd (const 1)).natAdd (hes.comp PolyRaw.length)
  have hT : PolyRaw fun a => tasks (n a) (es a) :=
    (hs.natAdd hn).natAdd (hes.comp PolyRaw.length)
  have hslots : PolyRaw fun a => List.range (slots (n a) (es a)) :=
    hs.range r fun a => ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (hr a)
  have hheavy : PolyRaw fun p : α × ℕ => heavy (n p.1) (es p.1) (k p.1) (t p.1) p.2 :=
    .boolOp or (.boolOp or (polyLt snd (fst.comp hk))
      (.boolOp and (polyLe (fst.comp (hk.natAdd ht)) snd)
        (polyLt snd (fst.comp ((hn.natAdd (const 1)).natAdd ht)))))
      (polyLe (fst.comp (hs.natAdd hn)) snd)
  have hrows := PolyRaw.listMap
    (f := fun a x => [if heavy (n a) (es a) (k a) (t a) x then 1 else 0]) (hT.range r hr)
    (.singleton (.ite hheavy (const 1) (const 0)))
  have hclock := PolyRaw.listFlatMap
    (f := fun a y => (List.range (slots (n a) (es a))).flatMap fun x =>
      if decide (x < y) then [(x, y)] else []) hslots
    (.listFlatMap (h := fun p : α × ℕ => List.range (slots (n p.1) (es p.1)))
      (f := fun p x => if decide (x < p.2) then [(x, p.2)] else []) (fst.comp hslots)
      (.ite (polyLt snd (fst.comp snd)) (.singleton (snd.pair (fst.comp snd))) .nil))
  have hedge : PolyRaw fun p : α × (ℕ × ℕ) × ℕ => slots (n p.1) (es p.1) + n p.1 + p.2.2 :=
    (fst.comp (hs.natAdd hn)).natAdd snd_snd
  have hends := PolyRaw.listFlatMapIdx
    (f := fun a p => [(slots (n a) (es a) + p.1.1, slots (n a) (es a) + n a + p.2),
      (slots (n a) (es a) + p.1.2, slots (n a) (es a) + n a + p.2)]) hes
    (.cons (((fst.comp hs).natAdd (snd_fst.comp fst)).pair hedge)
      (.singleton (((fst.comp hs).natAdd (snd_fst.comp snd)).pair hedge)))
  exact ((const 2).pair ((const 1).pair ((const [1]).pair (hrows.pair hs)))).pair
    (hclock.append hends)

-- The bit string serves only to bound the number of vertices, which the instance gives in binary.
private abbrev Input := List Bool × DensestKSubgraphInstance

private def build (a : Input) : PrecedenceResourceSchedulingInstance :=
  if decide (a.2.2.2.1 ≤ a.2.1) && decide (a.2.2.2.2 ≤ a.2.2.1.length) then
    inst (min a.2.1 a.1.length) a.2.2.1 a.2.2.2.1 a.2.2.2.2
  else ((2, 1, [1], [], 0), [])

private theorem polyBuild : PolyRaw build := by
  have hn : PolyRaw fun a : Input => a.2.1 := snd_fst
  have hes : PolyRaw fun a : Input => a.2.2.1 := snd_snd.comp fst
  have hk : PolyRaw fun a : Input => a.2.2.2.1 := snd_snd.comp snd_fst
  have ht : PolyRaw fun a : Input => a.2.2.2.2 := snd_snd.comp snd_snd
  have hmin : PolyRaw fun a : Input => min a.2.1 a.1.length :=
    (hn.natSub (hn.natSub (fst.comp PolyRaw.length))).congr fun _ => Nat.sub_sub_eq_min _ _
  refine .ite (.boolOp and (polyLe hk hn) (polyLe ht (hes.comp PolyRaw.length)))
    (polyInst hmin hes hk ht Polynomial.X fun a => ?_) (const _)
  have h₁ := PolyRaw.length_le_encode_list a.1
  have h₂ := PolyRaw.length_le_encode_list a.2.2.1
  simp only [PolyRaw.encode_prod, List.length_append, length_delimit, Polynomial.eval_X, tasks,
    slots]
  omega

private theorem build_correct {w : List Bool} (hw : n ≤ w.length)
    (hwf : DensestKSubgraph.WellFormed (n, es, k, t)) :
    densestKSubgraphDec (bitEncode (n, es, k, t)) =
      resourceConstrainedSchedulingPrecedenceZeroOrBoundDec
        (bitEncode (build (w, n, es, k, t))) := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hwf.2 e he).1, (hwf.2 e he).2.1⟩
  simp only [densestKSubgraphDec, resourceConstrainedSchedulingPrecedenceZeroOrBoundDec,
    bitDecode_bitEncode, build, min_eq_left hw]
  refine decide_eq_decide.mpr ((and_iff_right hwf).trans ?_)
  by_cases h : k ≤ n ∧ t ≤ es.length
  · rw [ite_eq_left (by simpa using h), and_iff_right (wellFormed_inst hb), feasible_iff hb]
    exact ⟨sched_of_densest h.1 h.2 hwf.1 hb, fun ⟨s, hs⟩ => densest_of_sched h.1 h.2 hwf.1 hb hs⟩
  · rw [ite_eq_right (by simpa using h)]
    refine iff_of_false (fun ⟨S, hSn, hSk, E, hE, htE, _⟩ => h ⟨?_, htE.trans hE.length_le⟩)
      fun h' => (lt_irrefl 0 h'.1.1.1.2.2.2.2.2).elim
    change S.card = k at hSk
    rw [← hSk, ← Finset.card_range n]
    exact Finset.card_le_card fun v hv => Finset.mem_range.mpr (hSn v hv)

/-! ### The reduction -/

open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

/-- **SAT reduces to RESOURCE CONSTRAINED SCHEDULING with an arbitrary partial order, `m = 2`, `r
= 1` and every requirement `0` or `B_1`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS10], comment; Ullman (1976).
-/
public theorem satDec_polyManyOneRed_resourceConstrainedSchedulingPrecedenceZeroOrBound :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec resourceConstrainedSchedulingPrecedenceZeroOrBoundDec := by
  obtain ⟨F, hF, he⟩ := polyBuild
  refine ⟨fun x => F (delimit (bitEncode (reduceClique x)) ++
    CliqueCorrect.cliqueToDensest (reduceClique x)), (isPolyTime_reduceClique.comp
      (polyPack polyEncode CliqueReduction.isPolyTime_cliqueToDensest)).comp hF, fun x => ?_⟩
  obtain ⟨k, n, bits, hx, hb⟩ : ∃ k n bits, reduceClique x = encodeKG k n bits ∧
      bits.length = (pairs n).length := by
    unfold reduceClique
    split
    · exact ⟨_, _, _, rfl, List.length_map _⟩
    · exact ⟨1, 0, [], rfl, rfl⟩
  have hi : CliqueCorrect.cliqueToDensest (reduceClique x) =
      bitEncode (n, CliqueCorrect.edgesOfBits n bits, k, k.choose 2) := by
    simp [CliqueCorrect.cliqueToDensest, hx, hb]
  rw [satDec_eq_cliqueDec_reduceClique, CliqueCorrect.cliqueDec_eq_densestKSubgraphDec]
  dsimp only
  rw [hi, ← PolyRaw.encode_pair, he]
  refine build_correct ?_ (CliqueCorrect.wellFormed_edges n k bits)
  rw [hx]
  simp only [encodeKG, List.length_append, List.length_cons, List.length_replicate]
  omega

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound
