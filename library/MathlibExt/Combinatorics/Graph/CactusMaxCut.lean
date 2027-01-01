/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
public import MathlibExt.Combinatorics.Graph.WeightedCactus
public import Mathlib.Combinatorics.Graph.Simple
import MathlibExt.Combinatorics.SimpleGraph.SignedCycleBalance
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Maximum cuts of finite loopless cacti

Every odd cycle forces at least one uncut edge. In a cactus the odd cycles are
edge-disjoint, and any choice of one exception in each odd cycle is simultaneously
realizable. With nonnegative weights, choosing lightest exceptions gives a maximum cut.
-/

@[expose] public section

namespace WeightedCactus

open Finset

variable {V E : Type*} {H : Graph V E}

/-- **Cut edges of a vertex coloring.** An edge belongs to the cut if it links two
vertices of different colors. Parallel edges retain their separate identities.

Source: Nikolaev, [§2, pp. 2–3](https://arxiv.org/pdf/2402.13591v1#page=2), for the weighted
cut objective and cut incidence vector. -/
abbrev InCut (H : Graph V E) (side : V → Fin 2) (e : E) : Prop :=
  e ∈ H.edgeCut {v | side v = 0}

/-- **Cut membership from the endpoints of a given edge.** Once a link is known, its
orientation makes no difference: the edge crosses exactly when the colors disagree.

Source: Nikolaev, [§2, pp. 2–3](https://arxiv.org/pdf/2402.13591v1#page=2), for cut incidence. -/
theorem inCut_iff_of_isLink {s : V → Fin 2} {e : E} {x y : V} (h : H.IsLink e x y) :
    InCut H s e ↔ s x ≠ s y := by
  rw [InCut, h.mem_edgeCut_iff]; simp only [Set.mem_ofPred_eq]
  exact (by decide : ∀ a b : Fin 2, (a = 0 ∧ ¬ b = 0) ∨ (b = 0 ∧ ¬ a = 0) ↔ a ≠ b) _ _

/-- **Odd cycles indexed by distinct edge sets.** A cycle has the existing injective
cyclic traversal, with odd edge count. Rotations and reversals give the same index.

Source: Nikolaev, [§4.2, p. 6](https://arxiv.org/pdf/2402.13591v1#page=6), for unique cycles
through cactus edges. The indexing here uses the existing multigraph cycle definition. -/
def OddCycle (H : Graph V E) := {C : Finset E // IsCycle H (C : Set E) ∧ Odd C.card}

private theorem cycle_edges {C : Finset E} (hc : IsCycle H (C : Set E)) :
    C.Nonempty ∧ ∀ e ∈ C, e ∈ H.edgeSet := by
  obtain ⟨n,v,e,_,_,links,eq⟩ := hc
  have mem (i) : e i ∈ C := by change e i ∈ (C : Set E); rw [←eq]; exact Set.mem_range_self i
  refine ⟨⟨e 0, mem _⟩, ?_⟩
  intro f hf; change f ∈ (C : Set E) at hf; rw [← eq] at hf
  obtain ⟨i,rfl⟩ := hf; exact (links i).edge_mem

private theorem odd_misses (s : V → Fin 2) (C : OddCycle H) : ∃ e ∈ C.val, ¬InCut H s e := by
  classical
  obtain ⟨n,v,e,_,inj,links,eq⟩ := C.property.1
  have setEq : Finset.univ.image e = C.val := by ext f; simpa using Set.ext_iff.mp eq f
  have len : C.val.card = n + 2 := by rw [← setEq, Finset.card_image_of_injective _ inj]; simp
  by_contra! all
  have flip (i : Fin (n + 2)) : (s (v i)).val + (s (v (i + 1))).val = 1 := by
    apply (by decide : ∀ a b : Fin 2, a ≠ b → a.val + b.val = 1)
    apply (inCut_iff_of_isLink (links i)).mp; apply all
    rw [← setEq]; exact mem_image_of_mem _ (mem_univ _)
  have perm := Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 2))) (fun i => (s (v i)).val)
  change (∑ i : Fin (n + 2), (s (v (i + 1))).val) = _ at perm
  have total := Finset.sum_congr (s₁ := (univ : Finset (Fin (n + 2)))) rfl (fun i _ => flip i)
  rw [Finset.sum_add_distrib, perm] at total
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at total
  obtain ⟨k,hk⟩ := C.property.2; omega

private def remaining (H : Graph V E) (keep : E → Prop) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e, keep e ∧ H.IsLink e x y
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, by obtain ⟨e,k,l⟩ := h.2; exact ⟨e,k,l.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem cycle_of_sized {m : ℕ} [NeZero m] (two : 2 ≤ m) (v : Fin m → V) (e : Fin m → E)
    (vi : Function.Injective v) (ei : Function.Injective e)
    (link : ∀ i, H.IsLink (e i) (v i) (v (i + 1))) : IsCycle H (Set.range e) := by
  cases m with
  | zero => omega
  | succ m => cases m with
    | zero => omega
    | succ n => exact ⟨n,v,e,vi,ei,link,rfl⟩

private theorem lift_cycle {keep : E → Prop} {x : V} {p : (remaining H keep).Walk x x}
    (hp : p.IsCycle) : ∃ C : Finset E, IsCycle H (C : Set E) ∧ C.card = p.length ∧
      ∀ e ∈ C, keep e := by
  classical
  have len := hp.three_le_length
  let _ : NeZero p.length := ⟨by omega⟩
  let v := fun i : Fin p.length => p.getVert i.val
  have next (i : Fin p.length) : v (i + 1) = p.getVert (i.val + 1) := by
    have one : (1 : Fin p.length).val = 1 := Nat.mod_eq_of_lt (show 1 < p.length by omega)
    by_cases lt : i.val + 1 < p.length
    · change p.getVert ((i + 1 : Fin p.length).val) = _
      have hlt : i.val + (1 : Fin p.length).val < p.length := by rw [one]; exact lt
      rw [Fin.val_add_eq_of_add_lt hlt, one]
    · have eq : i.val + 1 = p.length := by omega
      have back : i + 1 = 0 := by apply Fin.ext; simp [Fin.val_add, eq]
      simp [v, back, eq]
  have adj (i : Fin p.length) : (remaining H keep).Adj (v i) (v (i + 1)) := by
    rw [next]; exact p.adj_getVert_succ i.isLt
  choose e ok link using fun i => (adj i).2
  have vi : Function.Injective v := fun a b eq => Fin.ext (hp.getVert_injOn'
    (show a.val ≤ p.length - 1 by omega) (show b.val ≤ p.length - 1 by omega) eq)
  have ei : Function.Injective e := by
    intro i j eq
    have hj : H.IsLink (e i) (v j) (v (j+1)) := eq ▸ link j
    have pairs := (link i).isLink_iff_sym2_eq.mp hj
    simp only [next] at pairs
    have get (k : Fin p.length) : p.edges[k.val]'(by simp) =
        s(v k, p.getVert (k.val + 1)) := SimpleGraph.Walk.getElem_edges ..
    rw [← get i, ← get j] at pairs
    exact Fin.ext (hp.isTrail.edges_nodup.getElem_inj_iff.mp pairs)
  refine ⟨univ.image e, ?_, by rw [card_image_of_injective _ ei]; simp, ?_⟩
  · have hc := cycle_of_sized (by omega : 2 ≤ p.length) v e vi ei link
    simpa using hc
  · intro f hf; obtain ⟨i,_,rfl⟩ := mem_image.mp hf; exact ok i

private theorem chosen_inj (hc : IsCactus H) (pick : OddCycle H → E) (mem : ∀ C, pick C ∈ C.val) :
    Function.Injective pick := by
  intro C D eq
  apply Subtype.ext; apply Finset.coe_injective
  exact hc.2.2 (pick C) _ _ C.property.1 D.property.1 (mem C) (eq ▸ mem D)

/-- **Prescribed odd-cycle omissions are jointly realizable.** In a finite loopless
cactus choose any one edge from each odd cycle. There is a vertex two-coloring whose uncut
edges are precisely these chosen edges: all bridges and every edge of every even cycle
are cut. The choices on different odd cycles are independent.

Source: Nikolaev, [§4.2, p. 6](https://arxiv.org/pdf/2402.13591v1#page=6), discusses cut parity
on cactus cycles. The prescribed-omission assertion is proved here. -/
theorem exists_cut_omitting_exactly (hc : IsCactus H) [H.Loopless]
    (pick : OddCycle H → E) (mem : ∀ C, pick C ∈ C.val) :
    ∃ s : V → Fin 2, ∀ e ∈ H.edgeSet, ¬InCut H s e ↔ e ∈ Set.range pick := by
  classical
  let G := remaining H (fun e => e ∉ Set.range pick)
  have bip : G.IsBipartite := by
    apply SimpleGraph.isBipartite_iff_forall_isCycle_even.mpr
    intro v p hp
    by_contra notEven
    obtain ⟨A, cyc, len, keep⟩ := lift_cycle hp
    let C : OddCycle H := ⟨A, cyc, len ▸ Nat.not_even_iff_odd.mp notEven⟩
    exact keep (pick C) (mem C) (Set.mem_range_self C)
  obtain ⟨s⟩ := bip
  have force (e : E) (he : e ∈ H.edgeSet) (h : e ∉ Set.range pick) : InCut H s e := by
    obtain ⟨u,v,link⟩ := Graph.exists_isLink_of_mem_edgeSet he
    exact (inCut_iff_of_isLink link).mpr (s.valid (show G.Adj u v from ⟨link.ne, e, h, link⟩))
  refine ⟨s, fun e he => ⟨fun miss => by by_contra absent; exact miss (force e he absent), ?_⟩⟩
  rintro ⟨C,rfl⟩
  obtain ⟨f, fc, miss⟩ := odd_misses s C
  have hg := (cycle_edges C.property.1).2 f fc
  have inR : f ∈ Set.range pick := by by_contra no; exact miss (force f hg no)
  obtain ⟨D,rfl⟩ := inR
  have same := hc.2.2 (pick D) _ _ D.property.1 C.property.1 (mem D) fc
  have : D = C := Subtype.ext (Finset.coe_injective same)
  exact this ▸ miss

/-- **The finite index of odd cycles.** Enumerate by edge subsets; a cyclic traversal
with another starting point does not generate a second term in a cycle sum.

Source: Nikolaev, [§4.2, p. 6](https://arxiv.org/pdf/2402.13591v1#page=6), for the cactus
cycle convention. The edge-set indexing instance is supplied here. -/
noncomputable instance oddCycleFintype [Finite E] : Fintype (OddCycle H) := by
  classical
  let _ := Fintype.ofFinite E
  exact inferInstanceAs (Fintype {C : Finset E // IsCycle H (C : Set E) ∧ Odd C.card})

/-- **Finite set of crossing edge identities.** A given edge counts once if its
endpoints have different colors, regardless of parallel edges with the same endpoints.

Source: Nikolaev, [§2, pp. 2–3](https://arxiv.org/pdf/2402.13591v1#page=2), for the cut set. -/
noncomputable abbrev cutEdges [Finite E] (H : Graph V E) (s : V → Fin 2) : Finset E :=
  (H.edgeCut {v | s v = 0}).toFinite.toFinset

/-- **Objective of a weighted cut.** Sum the real weights of the crossing edges. Only
weights on actual graph edges matter.

Source: Nikolaev, [§2, p. 2](https://arxiv.org/pdf/2402.13591v1#page=2), states the weighted
objective with integer weights. Here it is defined for real weights. -/
noncomputable def cutWeight [Finite E] (H : Graph V E) (w : E → ℝ) (s : V → Fin 2) : ℝ :=
  ∑ e ∈ cutEdges H s, w e

/-- **Lightest odd-cycle edge weight.** Every odd cycle has at least one edge, so this
minimum does not need a default value or tie-breaking rule.

Source: Nikolaev, [§4.2, p. 6](https://arxiv.org/pdf/2402.13591v1#page=6), for cactus cycle
structure. This per-cycle penalty for MaxCut is proved correct here. -/
noncomputable def cyclePenalty (w : E → ℝ) (C : OddCycle H) : ℝ :=
  C.val.inf' (Finset.card_pos.mp (by obtain ⟨k,eq⟩ := C.property.2; omega)) w

open Classical in
private theorem cut_balance [Finite E] (w : E → ℝ) (s : V → Fin 2) :
    cutWeight H w s + ∑ e ∈ H.edgeSet.toFinite.toFinset.filter (fun e => ¬InCut H s e), w e =
      ∑ e ∈ H.edgeSet.toFinite.toFinset, w e := by
  classical
  have eq : cutEdges H s = H.edgeSet.toFinite.toFinset.filter (InCut H s) := by
    ext e; simp only [cutEdges, Set.Finite.mem_toFinset, mem_filter, InCut]
    exact (and_iff_right_of_imp (fun h => H.edgeCut_subset_edgeSet h)).symm
  unfold cutWeight; rw [eq]
  exact sum_filter_add_sum_filter_not H.edgeSet.toFinite.toFinset (InCut H s) w

/-- **Weight of a cut with prescribed omissions on a finite loopless cactus.** Choose one
edge of each odd cycle. Some cut omits exactly those edges, so its weight is the total
minus their weight sum, even for signed weights. When all edge weights are nonnegative,
any choice of a lightest edge on each odd cycle attains the maximum.

Source: Nikolaev, [§4.2, p. 6](https://arxiv.org/pdf/2402.13591v1#page=6), for cactus cycle
structure. The exact prescription with real weights is proved here. -/
theorem exists_prescribed_cutWeight [Finite E] (hc : IsCactus H)
    [H.Loopless] (w : E → ℝ) (pick : OddCycle H → E)
    (mem : ∀ C, pick C ∈ C.val) :
    ∃ s : V → Fin 2, (∀ e ∈ H.edgeSet, ¬InCut H s e ↔ e ∈ Set.range pick) ∧
      cutWeight H w s = (∑ e ∈ H.edgeSet.toFinite.toFinset, w e) - ∑ C, w (pick C) := by
  classical
  let edges := H.edgeSet.toFinite.toFinset
  have inEdges (e : E) : e ∈ edges ↔ e ∈ H.edgeSet := Set.Finite.mem_toFinset _
  obtain ⟨s, exactCut⟩ := exists_cut_omitting_exactly hc pick mem
  have skip : edges.filter (fun e => ¬InCut H s e) = univ.image pick := by
    ext e; simp only [mem_filter, mem_image, mem_univ, true_and, inEdges]
    constructor
    · rintro ⟨he,no⟩; exact (exactCut _ he).mp no
    · rintro ⟨C,rfl⟩; have he := (cycle_edges C.property.1).2 _ (mem C)
      exact ⟨he, (exactCut _ he).mpr ⟨C,rfl⟩⟩
  refine ⟨s, exactCut, ?_⟩
  have sum := cut_balance (H := H) w s
  change cutWeight H w s + (∑ e ∈ edges.filter _, w e) = ∑ e ∈ edges, w e at sum
  rw [skip, sum_image (chosen_inj hc pick mem).injOn] at sum
  exact eq_sub_of_add_eq sum

/-- **Exact weight of a maximum cut of a finite loopless cactus.** Subtract from the
total weight the minimum edge weight of each distinct odd cycle, once. With nonnegative
weights on graph edges, this is the greatest weight over all vertex two-colorings,
including when there are no odd cycles or no edges.

Source: Nikolaev, [§2 and §4.2, pp. 2, 6](https://arxiv.org/pdf/2402.13591v1#page=6), for the
weighted objective and cactus cut parity. The exact odd-cycle penalty formula is proved here. -/
theorem isGreatest_cutWeight [Finite E] (hc : IsCactus H) [H.Loopless]
    (w : E → ℝ) (nonneg : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    IsGreatest (Set.range (cutWeight H w))
      ((∑ e ∈ H.edgeSet.toFinite.toFinset, w e) - ∑ C : OddCycle H, cyclePenalty w C) := by
  classical
  let edges := H.edgeSet.toFinite.toFinset
  have inEdges (e : E) : e ∈ edges ↔ e ∈ H.edgeSet := Set.Finite.mem_toFinset _
  choose pick mem cost using fun (C : OddCycle H) => Finset.exists_mem_eq_inf'
    (cycle_edges C.property.1).1 w
  constructor
  · obtain ⟨s, _, eq⟩ := exists_prescribed_cutWeight hc w pick mem
    have h (C : OddCycle H) : w (pick C) = cyclePenalty w C := (cost C).symm
    exact ⟨s, by simpa only [h] using eq⟩
  · rintro _ ⟨t,rfl⟩
    choose bad belongs uncut using odd_misses t (H := H)
    have incl : univ.image bad ⊆ edges.filter (fun e => ¬InCut H t e) := by
      intro e he; obtain ⟨C,_,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨(inEdges _).mpr ((cycle_edges C.property.1).2 _ (belongs C)), uncut C⟩
    have bound := sum_le_sum_of_subset_of_nonneg (f := w) incl
      (fun e he _ => nonneg _ ((inEdges _).mp (mem_filter.mp he).1))
    rw [sum_image (chosen_inj hc bad belongs).injOn] at bound
    have le := Finset.sum_le_sum (s := (univ : Finset (OddCycle H))) (fun C _ =>
      (show cyclePenalty w C ≤ w (bad C) from Finset.inf'_le _ (belongs C)))
    have sum := cut_balance (H := H) w t
    change cutWeight H w t + (∑ e ∈ edges.filter _, w e) = ∑ e ∈ edges, w e at sum
    change cutWeight H w t ≤ (∑ e ∈ edges, w e) - _; linarith [le.trans bound]

/-- **Unweighted cactus MaxCut.** In a finite loopless cactus, the maximum cut size is the number
of graph edges minus the number of odd cycles. Distinct parallel edges are counted
separately; their two-edge cycle is even.

Source: Nikolaev, [§4.2, p. 6](https://arxiv.org/pdf/2402.13591v1#page=6), for cut parity.
The cardinality formula is the unit-weight specialization proved here. -/
theorem isGreatest_card_cutEdges [Finite E] (hc : IsCactus H) [H.Loopless] :
    IsGreatest (Set.range (fun s => (cutEdges H s).card))
      (H.edgeSet.toFinite.toFinset.card - Fintype.card (OddCycle H)) := by
  have h := isGreatest_cutWeight hc (fun _ => 1) (by simp)
  have pen (C : OddCycle H) : cyclePenalty (fun _ => 1) C = 1 := by simp [cyclePenalty]
  simp only [pen, Finset.sum_const, nsmul_eq_mul, mul_one, card_univ] at h
  obtain ⟨⟨s, hs⟩, best⟩ := h
  have val (t : V → Fin 2) : cutWeight H (fun _ => 1) t = ((cutEdges H t).card : ℝ) := by
    simp [cutWeight]
  rw [val] at hs
  have eq := (eq_sub_iff_add_eq.mp hs)
  have eq' : (cutEdges H s).card + Fintype.card (OddCycle H) =
      H.edgeSet.toFinite.toFinset.card := by
    exact_mod_cast eq
  have bestSize : (cutEdges H s).card = H.edgeSet.toFinite.toFinset.card -
      Fintype.card (OddCycle H) := by omega
  refine ⟨⟨s, bestSize⟩, ?_⟩
  rintro _ ⟨t,rfl⟩
  have ub := best (Set.mem_range_self t); rw [val, ← hs] at ub
  have ub' : (cutEdges H t).card ≤ (cutEdges H s).card := by exact_mod_cast ub
  exact ub'.trans_eq bestSize

end WeightedCactus
