/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.PlaceTransitionNet
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# Petri nets with possibly infinitely many places and transitions

`Cslib.PetriNet` is a net with unit arc weights whose places and transitions may form infinite
types, as unfoldings need; the presets and postsets of transitions stay finite. Markings are those
of `Cslib.PlaceTransitionNet`, and a net with finitely many nodes, and at least one, gives an
ordinary marked place/transition net with the same firing relation
(`PetriNet.toMarkedPlaceTransitionNet`).

The file defines reachable markings and safe nets, the causal order, conflict and concurrency
of nodes, occurrence nets, and homomorphisms of nets with their action on markings.

## Main results

* `PetriNet.IsOccurrenceNet.wellFounded_flow`: the flow relation of an occurrence net is
  well-founded, so its nodes can be reached by induction on their causal past.
* `PetriNet.Hom.reachable_mapMarking`: a homomorphism from a net with a finite initial marking
  maps reachable markings to reachable markings.

## References

* P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF 2023,
  Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, §2, pp. 116–117,
  <https://arxiv.org/abs/2310.01000v1> (not read; unverified).
-/

@[expose] public section

namespace Cslib

open Function
open PlaceTransitionNet (Marking)

/-- **Petri net.** A Petri net $N = (\mathcal P, \mathcal T, \mathit{pre}, \mathit{post},
\mathit{In})$ has a type `P` of places and a type `T` of transitions, either of which may be
infinite, a nonempty finite preset and a finite, possibly empty, postset of places for every
transition, and a set of initially marked places. Places and transitions are disjoint because
they form separate types.

Source: P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF
2023, EPTCS 390, §2, pp. 116–117, <https://arxiv.org/abs/2310.01000v1> (not read; unverified). -/
structure PetriNet (P T : Type*) where
  /-- The preset of a transition: the places it takes a token from. -/
  pre : T → Finset P
  /-- The postset of a transition: the places it puts a token on. -/
  post : T → Finset P
  /-- The places marked initially. -/
  initial : Set P
  /-- Every transition takes a token from some place. -/
  pre_nonempty : ∀ t, (pre t).Nonempty

namespace PetriNet

section Firing

variable {P T : Type*} (N : PetriNet P T)

/-- The preset $\mathit{pre}(p)$ of a place $p$: the transitions with $p$ in their postset. -/
def placePre (p : P) : Set T := {t | p ∈ N.post t}

/-- The postset $\mathit{post}(p)$ of a place $p$: the transitions with $p$ in their preset. -/
def placePost (p : P) : Set T := {t | p ∈ N.pre t}

/-- The weight of the arc from a place to a transition: one if the place is in the preset of the
transition, and zero otherwise. -/
noncomputable def input (p : P) (t : T) : ℕ := Set.indicator (N.pre t : Set P) 1 p

/-- The weight of the arc from a transition to a place: one if the place is in the postset of the
transition, and zero otherwise. -/
noncomputable def output (t : T) (p : P) : ℕ := Set.indicator (N.post t : Set P) 1 p

/-- The initial marking as a token count: one token on each place of `N.initial`, and none
elsewhere. -/
noncomputable def initialMarking : Marking P := Set.indicator N.initial 1

/-- A transition is enabled at a marking when every place of its preset carries a token. -/
def Enabled (M : Marking P) (t : T) : Prop := ∀ p ∈ N.pre t, 0 < M p

/-- The firing relation: a transition `t` enabled at `M` leads to the marking
$M - \mathit{pre}(t) + \mathit{post}(t)$. The subtraction is exact, since `t` is enabled at `M`. -/
noncomputable def toLTS : LTS (Marking P) T where
  Tr M t M' := N.Enabled M t ∧ ∀ p, M' p = M p - N.input p t + N.output t p

/-- A marking is reachable when a finite, possibly empty, sequence of successively enabled
transitions leads to it from the initial marking. -/
def Reachable (M : Marking P) : Prop := N.toLTS.CanReach N.initialMarking M

/-- A net is safe when every reachable marking puts at most one token on each place. -/
def IsSafe : Prop := ∀ M, N.Reachable M → ∀ p, M p ≤ 1

/-- The initial marking is reachable, by the empty firing sequence. -/
theorem reachable_initialMarking : N.Reachable N.initialMarking := LTS.CanReach.refl _ _

variable {N} in
/-- Firing a transition at a reachable marking gives a reachable marking. -/
theorem Reachable.tr {M M' : Marking P} {t : T} (hM : N.Reachable M) (h : N.toLTS.Tr M t M') :
    N.Reachable M' :=
  let ⟨_, hs⟩ := hM
  ⟨_, hs.stepR _ h⟩

variable {N} in
/-- A property of markings that holds initially and is preserved by every firing holds at every
reachable marking. -/
theorem Reachable.induction {motive : Marking P → Prop} (h0 : motive N.initialMarking)
    (hstep : ∀ M t M', N.toLTS.Tr M t M' → motive M → motive M') {M : Marking P}
    (hM : N.Reachable M) : motive M :=
  let ⟨_, hs⟩ := hM
  LTS.mtrInv_of_trInv (lts := N.toLTS) hstep _ _ _ hs h0

private theorem input_of_mem {p : P} {t : T} (h : p ∈ N.pre t) : N.input p t = 1 :=
  Set.indicator_of_mem (Finset.mem_coe.2 h) _

private theorem input_of_notMem {p : P} {t : T} (h : p ∉ N.pre t) : N.input p t = 0 :=
  Set.indicator_of_notMem (mt Finset.mem_coe.1 h) _

private theorem input_pos_iff {p : P} {t : T} : 0 < N.input p t ↔ p ∈ N.pre t := by
  by_cases h : p ∈ N.pre t
  · simp [N.input_of_mem h, h]
  · simp [N.input_of_notMem h, h]

private theorem output_pos_iff {t : T} {p : P} : 0 < N.output t p ↔ p ∈ N.post t := by
  by_cases h : p ∈ N.post t <;> simp [output, h]

/-- A net with finitely many places and transitions, and at least one of them, as a marked
place/transition net with unit arc weights. -/
noncomputable def toMarkedPlaceTransitionNet [Fintype P] [Fintype T] (h : Nonempty (P ⊕ T)) :
    MarkedPlaceTransitionNet P T where
  nonempty := h
  input := N.input
  output := N.output
  initial := N.initialMarking

/-- For a net with finitely many nodes, and at least one, enabling and firing agree with those of
the associated place/transition net. -/
theorem toLTS_toMarkedPlaceTransitionNet [Fintype P] [Fintype T] (h : Nonempty (P ⊕ T)) :
    (N.toMarkedPlaceTransitionNet h).toLTS = N.toLTS := by
  ext M t M'
  refine and_congr_left fun _ => forall_congr' fun p => ?_
  change N.input p t ≤ M p ↔ _
  by_cases hp : p ∈ N.pre t
  · simp [N.input_of_mem hp, hp, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  · simp [N.input_of_notMem hp, hp]

/-- The marked place/transition net of a net with finitely many nodes, and at least one, is
ordinary: every arc has weight one. -/
theorem isOrdinary_toMarkedPlaceTransitionNet [Fintype P] [Fintype T] (h : Nonempty (P ⊕ T)) :
    (N.toMarkedPlaceTransitionNet h).IsOrdinary := by
  rintro (p | t) (q | s) hxy
  · exact (lt_irrefl 0 hxy).elim
  · exact Set.indicator_of_mem (Finset.mem_coe.2 (N.input_pos_iff.1 hxy)) _
  · exact Set.indicator_of_mem (Finset.mem_coe.2 (N.output_pos_iff.1 hxy)) _
  · exact (lt_irrefl 0 hxy).elim

variable {N} in
/-- If the initial marking of a net is finite, every reachable marking marks finitely many
places. -/
theorem Reachable.finite_support {M : Marking P} (hM : N.Reachable M) (hN : N.initial.Finite) :
    (support M).Finite := by
  refine hM.induction (motive := fun M => (support M).Finite)
    (hN.subset (Set.support_indicator_subset)) fun M t M' h ih => ?_
  refine (ih.union (N.post t).finite_toSet).subset fun p hp => ?_
  by_contra hcon
  obtain ⟨hMp, hpost⟩ := not_or.1 hcon
  refine hp ?_
  rw [h.2 p, notMem_support.1 hMp, Nat.zero_sub, zero_add]
  exact Set.indicator_of_notMem hpost _

end Firing

section Causality

variable {P T : Type*} (N : PetriNet P T)

/-- One flow step between nodes: from each place of the preset of a transition to that
transition, and from each transition to each place of its postset. -/
def Flow : P ⊕ T → P ⊕ T → Prop
  | .inl p, .inr t => p ∈ N.pre t
  | .inr t, .inl p => p ∈ N.post t
  | _, _ => False

/-- **Causal predecessors.** The node `x` is a causal predecessor of the node `y`, written
$x \le y$, when `x = y` or a nonempty chain of flow steps leads from `x` to `y`.

Source: P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF
2023, EPTCS 390, §2, pp. 116–117, <https://arxiv.org/abs/2310.01000v1> (not read; unverified). -/
def CausalLE (x y : P ⊕ T) : Prop := Relation.ReflTransGen N.Flow x y

/-- **Conflict.** Two nodes $x_1$ and $x_2$, which may be equal, are in conflict when some distinct
transitions $t_1 \le x_1$ and $t_2 \le x_2$ share a place of their presets.

Source: P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF
2023, EPTCS 390, §2, pp. 116–117, <https://arxiv.org/abs/2310.01000v1> (not read; unverified). -/
def InConflict (x₁ x₂ : P ⊕ T) : Prop :=
  ∃ t₁ t₂ : T, t₁ ≠ t₂ ∧ N.CausalLE (.inr t₁) x₁ ∧ N.CausalLE (.inr t₂) x₂ ∧
    ∃ p, p ∈ N.pre t₁ ∧ p ∈ N.pre t₂

/-- **Concurrency.** Two nodes are concurrent when neither is a causal predecessor of the other
and they are not in conflict.

Source: P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF
2023, EPTCS 390, §2, pp. 116–117, <https://arxiv.org/abs/2310.01000v1> (not read; unverified). -/
def Concurrent (x₁ x₂ : P ⊕ T) : Prop :=
  ¬N.CausalLE x₁ x₂ ∧ ¬N.CausalLE x₂ x₁ ∧ ¬N.InConflict x₁ x₂

/-- **Occurrence net.** An occurrence net is an acyclic net in which every node has finitely many
causal predecessors, every place has at most one transition in its preset, no transition is in
conflict with itself, and the initial marking consists of the places with empty preset.

Source: P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF
2023, EPTCS 390, §2, pp. 116–117, <https://arxiv.org/abs/2310.01000v1> (not read; unverified). -/
structure IsOccurrenceNet : Prop where
  /-- No nonempty chain of flow steps returns to its starting node. -/
  acyclic : ∀ x, ¬Relation.TransGen N.Flow x x
  /-- Every node has finitely many causal predecessors. -/
  finite_causalPast : ∀ x, {y | N.CausalLE y x}.Finite
  /-- Every place is in the postset of at most one transition. -/
  placePre_subsingleton : ∀ p, (N.placePre p).Subsingleton
  /-- No transition is in conflict with itself. -/
  not_inConflict_self : ∀ t, ¬N.InConflict (.inr t) (.inr t)
  /-- The initially marked places are those in the postset of no transition. -/
  initial_eq : N.initial = {p | N.placePre p = ∅}

variable {N}

/-- If the nodes `x₁` and `x₂` are in conflict, `x₁` is a causal predecessor of `y₁` and `x₂` is a
causal predecessor of `y₂`, then `y₁` and `y₂` are in conflict. -/
theorem InConflict.mono {x₁ x₂ y₁ y₂ : P ⊕ T} (h : N.InConflict x₁ x₂) (h₁ : N.CausalLE x₁ y₁)
    (h₂ : N.CausalLE x₂ y₂) : N.InConflict y₁ y₂ :=
  let ⟨t₁, t₂, hne, hx₁, hx₂, hp⟩ := h
  ⟨t₁, t₂, hne, hx₁.trans h₁, hx₂.trans h₂, hp⟩

/-- For a net with finitely many nodes, and at least one, the flow steps are the arcs of positive
weight of the associated place/transition net. -/
theorem flow_iff_weight_pos [Fintype P] [Fintype T] (h : Nonempty (P ⊕ T)) (x y : P ⊕ T) :
    N.Flow x y ↔ 0 < (N.toMarkedPlaceTransitionNet h).weight x y := by
  rcases x with p | t <;> rcases y with q | s
  · exact iff_of_false id (lt_irrefl 0)
  · exact N.input_pos_iff.symm
  · exact N.output_pos_iff.symm
  · exact iff_of_false id (lt_irrefl 0)

/-- A place in the preset of a transition is a causal predecessor of it. -/
theorem causalLE_of_mem_pre {p : P} {t : T} (h : p ∈ N.pre t) : N.CausalLE (.inl p) (.inr t) :=
  .single h

/-- A transition is a causal predecessor of each place of its postset. -/
theorem causalLE_of_mem_post {p : P} {t : T} (h : p ∈ N.post t) :
    N.CausalLE (.inr t) (.inl p) :=
  .single h

/-- In an occurrence net a place is marked initially exactly when no transition has it in its
postset. -/
theorem IsOccurrenceNet.mem_initial_iff (hN : N.IsOccurrenceNet) {p : P} :
    p ∈ N.initial ↔ ∀ t, p ∉ N.post t := by
  rw [hN.initial_eq]
  exact Set.eq_empty_iff_forall_notMem

/-- In an occurrence net a place is in the postset of at most one transition. -/
theorem IsOccurrenceNet.eq_of_mem_post (hN : N.IsOccurrenceNet) {p : P} {t t' : T}
    (h : p ∈ N.post t) (h' : p ∈ N.post t') : t = t' :=
  hN.placePre_subsingleton p h h'

/-- The flow relation of an occurrence net is well-founded: a flow step strictly enlarges the
finite set of causal predecessors. -/
theorem IsOccurrenceNet.wellFounded_flow (hN : N.IsOccurrenceNet) : WellFounded N.Flow := by
  refine Subrelation.wf (r := InvImage (· < ·) fun x => {y | N.CausalLE y x}.ncard)
    (fun {x y} hxy => ?_) (InvImage.wf _ wellFounded_lt)
  refine Set.ncard_lt_ncard ⟨fun z hz => Relation.ReflTransGen.tail hz hxy, fun hsub => ?_⟩
    (hN.finite_causalPast y)
  exact hN.acyclic y (.tail' (hsub (Relation.ReflTransGen.refl : N.CausalLE y y)) hxy)

/-- A net satisfies the first two conditions on occurrence nets as soon as its places have finite
presets and some natural-number rank of its nodes increases along every flow step. -/
theorem acyclic_and_finite_causalPast_of_rank (hpre : ∀ p, (N.placePre p).Finite)
    (rank : P ⊕ T → ℕ) (hrank : ∀ x y, N.Flow x y → rank x < rank y) :
    (∀ x, ¬Relation.TransGen N.Flow x x) ∧ ∀ x, {y | N.CausalLE y x}.Finite := by
  constructor
  · intro x hx
    have key : ∀ y, Relation.TransGen N.Flow x y → rank x < rank y := by
      intro y hy
      induction hy with
      | single h => exact hrank _ _ h
      | tail _ h ih => exact ih.trans (hrank _ _ h)
    exact lt_irrefl _ (key x hx)
  · intro x
    induction h : rank x using Nat.strong_induction_on generalizing x with
    | _ n ih =>
    subst h
    have hfin : {y | N.Flow y x}.Finite := by
      rcases x with p | t
      · refine ((hpre p).image Sum.inr).subset ?_
        rintro (q | t) hy
        · exact hy.elim
        · exact ⟨t, hy, rfl⟩
      · refine ((N.pre t).finite_toSet.image Sum.inl).subset ?_
        rintro (q | s) hy
        · exact ⟨q, hy, rfl⟩
        · exact hy.elim
    refine ((hfin.biUnion fun y hy => ih _ (hrank y x hy) y rfl).union
      (Set.finite_singleton x)).subset fun z hz => ?_
    rcases Relation.ReflTransGen.cases_tail hz with h | ⟨y, hzy, hyx⟩
    · exact Or.inr h.symm
    · exact Or.inl (Set.mem_biUnion (x := y) hyx hzy)

end Causality

/-- **Homomorphism of Petri nets.** A homomorphism from $N_1$ to $N_2$ maps places to places and
transitions to transitions so that it restricts to a bijection from the preset of every
transition $t$ onto the preset of the image of $t$, from the postset of $t$ onto the postset of
the image of $t$, and from the initial marking of $N_1$ onto the initial marking of $N_2$.

Source: P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF
2023, EPTCS 390, §2, pp. 116–117, <https://arxiv.org/abs/2310.01000v1> (not read; unverified). -/
@[ext]
structure Hom {P₁ T₁ P₂ T₂ : Type*} (N₁ : PetriNet P₁ T₁) (N₂ : PetriNet P₂ T₂) where
  /-- The map on places. -/
  onPlaces : P₁ → P₂
  /-- The map on transitions. -/
  onTransitions : T₁ → T₂
  /-- The map on places restricts to a bijection between presets. -/
  bijOn_pre : ∀ t, Set.BijOn onPlaces (N₁.pre t) (N₂.pre (onTransitions t))
  /-- The map on places restricts to a bijection between postsets. -/
  bijOn_post : ∀ t, Set.BijOn onPlaces (N₁.post t) (N₂.post (onTransitions t))
  /-- The map on places restricts to a bijection between the initial markings. -/
  bijOn_initial : Set.BijOn onPlaces N₁.initial N₂.initial

namespace Hom

section Category

variable {P₁ T₁ P₂ T₂ P₃ T₃ : Type*} {N₁ : PetriNet P₁ T₁} {N₂ : PetriNet P₂ T₂}
  {N₃ : PetriNet P₃ T₃}

/-- The identity homomorphism of a net. -/
protected def id (N₁ : PetriNet P₁ T₁) : N₁.Hom N₁ where
  onPlaces := _root_.id
  onTransitions := _root_.id
  bijOn_pre _ := Set.bijOn_id _
  bijOn_post _ := Set.bijOn_id _
  bijOn_initial := Set.bijOn_id _

/-- The composite of two homomorphisms, the second argument acting first. -/
def comp (g : N₂.Hom N₃) (f : N₁.Hom N₂) : N₁.Hom N₃ where
  onPlaces := g.onPlaces ∘ f.onPlaces
  onTransitions := g.onTransitions ∘ f.onTransitions
  bijOn_pre t := (g.bijOn_pre _).comp (f.bijOn_pre t)
  bijOn_post t := (g.bijOn_post _).comp (f.bijOn_post t)
  bijOn_initial := g.bijOn_initial.comp f.bijOn_initial

/-- A homomorphism preserves flow steps. -/
theorem flow_map (f : N₁.Hom N₂) {x y : P₁ ⊕ T₁} (h : N₁.Flow x y) :
    N₂.Flow (x.map f.onPlaces f.onTransitions) (y.map f.onPlaces f.onTransitions) := by
  rcases x with p | t <;> rcases y with q | s
  · exact h.elim
  · exact (f.bijOn_pre s).mapsTo h
  · exact (f.bijOn_post t).mapsTo h
  · exact h.elim

/-- A homomorphism preserves causal predecessors. -/
theorem causalLE_map (f : N₁.Hom N₂) {x y : P₁ ⊕ T₁} (h : N₁.CausalLE x y) :
    N₂.CausalLE (x.map f.onPlaces f.onTransitions) (y.map f.onPlaces f.onTransitions) :=
  Relation.ReflTransGen.lift (Sum.map f.onPlaces f.onTransitions) (fun _ _ => f.flow_map) _ _ h

/-- A homomorphism that is injective on transitions preserves conflict. -/
theorem inConflict_map (f : N₁.Hom N₂) (hf : Injective f.onTransitions) {x y : P₁ ⊕ T₁}
    (h : N₁.InConflict x y) :
    N₂.InConflict (x.map f.onPlaces f.onTransitions) (y.map f.onPlaces f.onTransitions) :=
  let ⟨_, _, hne, hx, hy, _, hp₁, hp₂⟩ := h
  ⟨_, _, hf.ne hne, f.causalLE_map hx, f.causalLE_map hy, _, (f.bijOn_pre _).mapsTo hp₁,
    (f.bijOn_pre _).mapsTo hp₂⟩

/-- A net is an occurrence net if there are mutually inverse homomorphisms between it and an
occurrence net. -/
theorem isOccurrenceNet_of_inverse {f : N₁.Hom N₂} {g : N₂.Hom N₁} (hgf : g.comp f = Hom.id N₁)
    (hfg : f.comp g = Hom.id N₂) (hN : N₁.IsOccurrenceNet) : N₂.IsOccurrenceNet := by
  have hgfP (p : P₁) : g.onPlaces (f.onPlaces p) = p := congrFun (congrArg onPlaces hgf) p
  have hfgP (p : P₂) : f.onPlaces (g.onPlaces p) = p := congrFun (congrArg onPlaces hfg) p
  have hfgT (t : T₂) : f.onTransitions (g.onTransitions t) = t :=
    congrFun (congrArg onTransitions hfg) t
  have hinjP : Injective g.onPlaces := LeftInverse.injective hfgP
  have hinjT : Injective g.onTransitions := LeftInverse.injective hfgT
  refine ⟨fun x hx => ?_, fun x => ?_, fun p t ht t' ht' => ?_, fun t ht => ?_, Set.ext fun p => ?_⟩
  · exact hN.acyclic _
      (Relation.TransGen.lift (Sum.map g.onPlaces g.onTransitions) (fun _ _ => g.flow_map) _ _ hx)
  · exact ((hN.finite_causalPast _).preimage (hinjP.sumMap hinjT).injOn).subset
      fun y hy => g.causalLE_map hy
  · exact hinjT (hN.eq_of_mem_post ((g.bijOn_post t).mapsTo ht) ((g.bijOn_post t').mapsTo ht'))
  · exact hN.not_inConflict_self _ (g.inConflict_map hinjT ht)
  · have hp : p ∈ N₂.initial ↔ g.onPlaces p ∈ N₁.initial :=
      ⟨fun h => g.bijOn_initial.mapsTo h, fun h => hfgP p ▸ f.bijOn_initial.mapsTo h⟩
    rw [hp, hN.mem_initial_iff]
    refine ⟨fun h => Set.eq_empty_iff_forall_notMem.2 fun t ht => h _ ((g.bijOn_post t).mapsTo ht),
      fun h t ht => Set.eq_empty_iff_forall_notMem.1 h (f.onTransitions t) ?_⟩
    exact hfgP p ▸ (f.bijOn_post t).mapsTo ht

end Category

section Marking

variable {P₁ T₁ P₂ T₂ : Type*} {N₁ : PetriNet P₁ T₁} {N₂ : PetriNet P₂ T₂}

/-- The image of a marking `M` under a homomorphism `h`, as a multiset of places: the number of
tokens on `q` is the sum of `M p` over the places `p` that `h` maps to `q`. When infinitely many
of these places carry a token, the finite sum `∑ᶠ` is zero by convention; this does not happen at
a marking with finite support, such as every reachable marking of a net whose initial marking is
finite (`Reachable.finite_support`). -/
noncomputable def mapMarking (h : N₁.Hom N₂) (M : Marking P₁) : Marking P₂ :=
  fun q => ∑ᶠ p ∈ h.onPlaces ⁻¹' {q}, M p

/-- The image of a marking with finite support has a token exactly on the images of the marked
places. -/
theorem mapMarking_pos_iff (h : N₁.Hom N₂) {M : Marking P₁} (hM : (support M).Finite) (q : P₂) :
    0 < h.mapMarking M q ↔ ∃ p, h.onPlaces p = q ∧ 0 < M p := by
  rw [mapMarking, finsum_mem_eq_sum M (hM.inter_of_right _), Finset.sum_pos_iff]
  simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_support]
  exact ⟨fun ⟨p, hp, h0⟩ => ⟨p, hp.1, h0⟩, fun ⟨p, hp, h0⟩ => ⟨p, ⟨hp, h0.ne'⟩, h0⟩⟩

/-- The image of the sum of two markings with finite support is the sum of their images. -/
theorem mapMarking_add (h : N₁.Hom N₂) {M M' : Marking P₁} (hM : (support M).Finite)
    (hM' : (support M').Finite) :
    h.mapMarking (M + M') = h.mapMarking M + h.mapMarking M' :=
  funext fun _ => finsum_mem_add_distrib' (hM.inter_of_right _) (hM'.inter_of_right _)

/-- If a homomorphism restricts to a bijection from the set of places `s` onto `s'`, it maps the
marking with one token on each place of `s` to the marking with one token on each place of
`s'`. -/
theorem mapMarking_indicator (h : N₁.Hom N₂) {s : Set P₁} {s' : Set P₂}
    (hs : Set.BijOn h.onPlaces s s') :
    h.mapMarking (Set.indicator s 1) = Set.indicator s' 1 := by
  funext q
  by_cases hq : q ∈ s'
  · obtain ⟨p, hp, rfl⟩ := hs.surjOn hq
    rw [Set.indicator_of_mem hq, mapMarking,
      finsum_mem_inter_support_eq' _ _ {p} fun x hx => ?_, finsum_mem_singleton,
      Set.indicator_of_mem hp]
    · rfl
    · have hxs : x ∈ s := Set.support_indicator_subset hx
      exact ⟨fun hxp => hs.injOn hxs hp hxp, fun hxp => congrArg h.onPlaces hxp⟩
  · rw [Set.indicator_of_notMem hq, mapMarking]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx =>
      Set.indicator_of_notMem (fun hxs => ?_) _
    exact hq (Set.mem_singleton_iff.1 hx ▸ hs.mapsTo hxs)

/-- A homomorphism maps the firing of a transition at a marking with finite support to the firing
of the image of this transition. -/
theorem tr_mapMarking (h : N₁.Hom N₂) {M M' : Marking P₁} {t : T₁} (hM : (support M).Finite)
    (ht : N₁.toLTS.Tr M t M') :
    N₂.toLTS.Tr (h.mapMarking M) (h.onTransitions t) (h.mapMarking M') := by
  obtain ⟨hen, hM'⟩ := ht
  set A : Marking P₁ := fun p => M p - N₁.input p t with hA
  have hAfin : (support A).Finite := hM.subset fun p hp h0 => hp (by simp [hA, h0])
  have hfin (s : Finset P₁) : (support (Set.indicator (s : Set P₁) (1 : P₁ → ℕ))).Finite :=
    s.finite_toSet.subset Set.support_indicator_subset
  have hMA : M = A + Set.indicator (N₁.pre t : Set P₁) 1 := by
    funext p
    change M p = M p - N₁.input p t + N₁.input p t
    by_cases hp : p ∈ N₁.pre t
    · rw [N₁.input_of_mem hp, Nat.sub_add_cancel (hen p hp)]
    · rw [N₁.input_of_notMem hp, Nat.sub_zero, Nat.add_zero]
  have hMA' : M' = A + Set.indicator (N₁.post t : Set P₁) 1 := funext hM'
  constructor
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := (h.bijOn_pre t).surjOn hq
    exact (h.mapMarking_pos_iff hM _).2 ⟨p, rfl, hen p hp⟩
  · intro q
    rw [hMA', h.mapMarking_add hAfin (hfin _), h.mapMarking_indicator (h.bijOn_post t)]
    conv_rhs => rw [hMA, h.mapMarking_add hAfin (hfin _), h.mapMarking_indicator (h.bijOn_pre t)]
    exact congrArg (· + N₂.output (h.onTransitions t) q) (Nat.add_sub_cancel _ _).symm

/-- A homomorphism from a net with a finite initial marking maps reachable markings to reachable
markings. -/
theorem reachable_mapMarking (h : N₁.Hom N₂) (hN : N₁.initial.Finite) {M : Marking P₁}
    (hM : N₁.Reachable M) : N₂.Reachable (h.mapMarking M) := by
  refine (hM.induction (motive := fun M => N₁.Reachable M ∧ N₂.Reachable (h.mapMarking M))
    ⟨N₁.reachable_initialMarking, ?_⟩ fun M t M' htr ih =>
      ⟨ih.1.tr htr, ih.2.tr (h.tr_mapMarking (ih.1.finite_support hN) htr)⟩).2
  rw [initialMarking, h.mapMarking_indicator h.bijOn_initial]
  exact N₂.reachable_initialMarking

end Marking

end Hom

end PetriNet

end Cslib
