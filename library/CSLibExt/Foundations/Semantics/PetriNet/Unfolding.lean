/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.PetriNet.BranchingProcess
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Small.Basic

/-!
# Every Petri net has an unfolding

This file constructs an unfolding of an arbitrary Petri net `N` and shows that it is unique up to
isomorphism.

A place of the unfolding is a place `p` of `N` together with its *history*: either `p` is marked
initially, or the history names a transition `t` of `N` with `p` in its postset and, recursively,
a history of each place in the preset of `t`. A transition of the unfolding is a transition of
`N` with a history of each place in its preset. The net of all histories has every property of a
branching process except that a transition may be in conflict with itself. Removing the
transitions in conflict with themselves, and the places they produce, gives the unfolding: every
node of a branching process of `N` has a history, and it is not removed.

## Main results

* `exists_isUnfolding`: every Petri net has an unfolding.
* `BranchingProcess.IsUnfolding.embeds`: every branching process, with places and transitions in
  any universes, is below each unfolding.
* `BranchingProcess.IsUnfolding.isomorphic`: any two unfoldings of a net are isomorphic.
* `BranchingProcess.exists_isomorphic`: every branching process is isomorphic to one whose places
  and transitions form types in the universe where the unfolding lives.

## References

* P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF 2023,
  Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, the definition of the
  unfolding in §2, pp. 116–117, <https://arxiv.org/abs/2310.01000v1> (not read; unverified). The
  construction and the proofs are given here.
-/

@[expose] public section

namespace Cslib.PetriNet

open Function

universe u v

section Restrict

variable {P T P' T' : Type*} {N : PetriNet P T} {N' : PetriNet P' T'} {A : Set P} {B : Set T}

/-- The subnet of `N` on the places `A` and the transitions `B`, when `A` contains the presets and
postsets of the transitions in `B`. -/
private def restrict (N : PetriNet P T) (A : Set P) (B : Set T)
    (hpre : ∀ t ∈ B, ∀ p ∈ N.pre t, p ∈ A) (hpost : ∀ t ∈ B, ∀ p ∈ N.post t, p ∈ A) :
    PetriNet A B where
  pre t := (N.pre t).attach.map
    ⟨fun p : N.pre t => ⟨p.1, hpre t t.2 p.1 p.2⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun q : A => (q : P)) h)⟩
  post t := (N.post t).attach.map
    ⟨fun p : N.post t => ⟨p.1, hpost t t.2 p.1 p.2⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun q : A => (q : P)) h)⟩
  initial := {p | p.1 ∈ N.initial}
  pre_nonempty t := by simpa using N.pre_nonempty t

variable {hpre : ∀ t ∈ B, ∀ p ∈ N.pre t, p ∈ A} {hpost : ∀ t ∈ B, ∀ p ∈ N.post t, p ∈ A}

private theorem mem_restrict_pre {p : A} {t : B} :
    p ∈ (N.restrict A B hpre hpost).pre t ↔ p.1 ∈ N.pre t := by
  simp only [restrict, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, hq, h⟩ => h ▸ hq, fun hp => ⟨p.1, hp, rfl⟩⟩

private theorem mem_restrict_post {p : A} {t : B} :
    p ∈ (N.restrict A B hpre hpost).post t ↔ p.1 ∈ N.post t := by
  simp only [restrict, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, hq, h⟩ => h ▸ hq, fun hp => ⟨p.1, hp, rfl⟩⟩

private theorem mem_restrict_initial {p : A} :
    p ∈ (N.restrict A B hpre hpost).initial ↔ p.1 ∈ N.initial :=
  Iff.rfl

/-- The inclusion of a subnet that contains the initially marked places is a homomorphism. -/
private def restrictHom (hinit : N.initial ⊆ A) : (N.restrict A B hpre hpost).Hom N where
  onPlaces := Subtype.val
  onTransitions := Subtype.val
  bijOn_pre t := ⟨fun _ hp => mem_restrict_pre.1 hp, Subtype.val_injective.injOn,
    fun p hp => ⟨⟨p, hpre t t.2 p hp⟩, mem_restrict_pre.2 hp, rfl⟩⟩
  bijOn_post t := ⟨fun _ hp => mem_restrict_post.1 hp, Subtype.val_injective.injOn,
    fun p hp => ⟨⟨p, hpost t t.2 p hp⟩, mem_restrict_post.2 hp, rfl⟩⟩
  bijOn_initial := ⟨fun _ hp => mem_restrict_initial.1 hp, Subtype.val_injective.injOn,
    fun p hp => ⟨⟨p, hinit hp⟩, mem_restrict_initial.2 hp, rfl⟩⟩

/-- A homomorphism to `N` whose image lies in a subnet is a homomorphism to this subnet. -/
private def homRestrict (f : N'.Hom N) (hA : ∀ p, f.onPlaces p ∈ A)
    (hB : ∀ t, f.onTransitions t ∈ B) : N'.Hom (N.restrict A B hpre hpost) where
  onPlaces p := ⟨f.onPlaces p, hA p⟩
  onTransitions t := ⟨f.onTransitions t, hB t⟩
  bijOn_pre t := ⟨fun _ hp => mem_restrict_pre.2 ((f.bijOn_pre t).mapsTo hp),
    fun _ hp _ hq h => (f.bijOn_pre t).injOn hp hq (congrArg Subtype.val h), fun _ hp =>
      let ⟨q, hq, h⟩ := (f.bijOn_pre t).surjOn (mem_restrict_pre.1 hp)
      ⟨q, hq, Subtype.ext h⟩⟩
  bijOn_post t := ⟨fun _ hp => mem_restrict_post.2 ((f.bijOn_post t).mapsTo hp),
    fun _ hp _ hq h => (f.bijOn_post t).injOn hp hq (congrArg Subtype.val h), fun _ hp =>
      let ⟨q, hq, h⟩ := (f.bijOn_post t).surjOn (mem_restrict_post.1 hp)
      ⟨q, hq, Subtype.ext h⟩⟩
  bijOn_initial := ⟨fun _ hp => mem_restrict_initial.2 (f.bijOn_initial.mapsTo hp),
    fun _ hp _ hq h => f.bijOn_initial.injOn hp hq (congrArg Subtype.val h), fun _ hp =>
      let ⟨q, hq, h⟩ := f.bijOn_initial.surjOn (mem_restrict_initial.1 hp)
      ⟨q, hq, Subtype.ext h⟩⟩

end Restrict

section Histories

variable {P : Type u} {T : Type v}

/-- The histories of a place of `N`: it is marked initially, or it is in the postset of a
transition `t` and each place in the preset of `t` has a history. -/
private inductive History (N : PetriNet P T) : P → Type (max u v)
  | initial (p : P) (hp : p ∈ N.initial) : History N p
  | output (t : T) (c : ∀ p, p ∈ N.pre t → History N p) (q : P) (hq : q ∈ N.post t) :
      History N q

variable (N : PetriNet P T)

/-- The net whose places are the places of `N` with a history, and whose transitions are the
transitions of `N` with a history of each place in their preset. -/
private def historyNet :
    PetriNet (Σ p, History N p) (Σ t, ∀ p, p ∈ N.pre t → History N p) where
  pre e := (N.pre e.1).attach.map
    ⟨fun p => ⟨p.1, e.2 p.1 p.2⟩, fun _ _ h => Subtype.ext (congrArg Sigma.fst h)⟩
  post e := (N.post e.1).attach.map
    ⟨fun p => ⟨p.1, .output e.1 e.2 p.1 p.2⟩, fun _ _ h => Subtype.ext (congrArg Sigma.fst h)⟩
  initial := {x | ∃ hp : x.1 ∈ N.initial, x = ⟨x.1, .initial x.1 hp⟩}
  pre_nonempty e := by simpa using N.pre_nonempty e.1

variable {N}

private theorem mem_historyNet_pre {x : Σ p, History N p}
    {e : Σ t, ∀ p, p ∈ N.pre t → History N p} :
    x ∈ N.historyNet.pre e ↔ ∃ hp : x.1 ∈ N.pre e.1, x = ⟨x.1, e.2 x.1 hp⟩ := by
  simp only [historyNet, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨p, hp, h⟩ => h ▸ ⟨hp, rfl⟩, fun ⟨hp, h⟩ => ⟨x.1, hp, h.symm⟩⟩

private theorem mem_historyNet_post {x : Σ p, History N p}
    {e : Σ t, ∀ p, p ∈ N.pre t → History N p} :
    x ∈ N.historyNet.post e ↔ ∃ hp : x.1 ∈ N.post e.1, x = ⟨x.1, .output e.1 e.2 x.1 hp⟩ := by
  simp only [historyNet, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨p, hp, h⟩ => h ▸ ⟨hp, rfl⟩, fun ⟨hp, h⟩ => ⟨x.1, hp, h.symm⟩⟩

private theorem historyNet_eq_of_mem_post {x : Σ p, History N p}
    {e e' : Σ t, ∀ p, p ∈ N.pre t → History N p} (h : x ∈ N.historyNet.post e)
    (h' : x ∈ N.historyNet.post e') : e = e' := by
  obtain ⟨hp, h⟩ := mem_historyNet_post.1 h
  obtain ⟨hp', h'⟩ := mem_historyNet_post.1 h'
  have := eq_of_heq (Sigma.mk.inj (h.symm.trans h')).2
  rw [History.output.injEq] at this
  exact Sigma.ext this.1 this.2

private theorem mem_historyNet_initial_iff {x : Σ p, History N p} :
    x ∈ N.historyNet.initial ↔ ∀ e, x ∉ N.historyNet.post e := by
  constructor
  · rintro ⟨hp, h⟩ e he
    obtain ⟨hp', h'⟩ := mem_historyNet_post.1 he
    exact nomatch eq_of_heq (Sigma.mk.inj (h.symm.trans h')).2
  · obtain ⟨p, _ | ⟨t, c, _, hq⟩⟩ := x
    · exact fun _ => ⟨‹_›, rfl⟩
    · exact fun h => (h ⟨t, c⟩ (mem_historyNet_post.2 ⟨hq, rfl⟩)).elim

/-- Forgetting the histories is a homomorphism. -/
private def historyHom (N : PetriNet P T) : N.historyNet.Hom N where
  onPlaces := Sigma.fst
  onTransitions := Sigma.fst
  bijOn_pre e := by
    refine ⟨fun x hx => (mem_historyNet_pre.1 hx).1, fun x hx y hy hxy => ?_, fun p hp =>
      ⟨⟨p, e.2 p hp⟩, mem_historyNet_pre.2 ⟨hp, rfl⟩, rfl⟩⟩
    obtain ⟨hp, h⟩ := mem_historyNet_pre.1 hx
    obtain ⟨hq, h'⟩ := mem_historyNet_pre.1 hy
    obtain ⟨p, a⟩ := x
    obtain ⟨q, b⟩ := y
    obtain rfl : p = q := hxy
    exact h.trans h'.symm
  bijOn_post e := by
    refine ⟨fun x hx => (mem_historyNet_post.1 hx).1, fun x hx y hy hxy => ?_, fun p hp =>
      ⟨⟨p, .output e.1 e.2 p hp⟩, mem_historyNet_post.2 ⟨hp, rfl⟩, rfl⟩⟩
    obtain ⟨hp, h⟩ := mem_historyNet_post.1 hx
    obtain ⟨hq, h'⟩ := mem_historyNet_post.1 hy
    obtain ⟨p, a⟩ := x
    obtain ⟨q, b⟩ := y
    obtain rfl : p = q := hxy
    exact h.trans h'.symm
  bijOn_initial := by
    refine ⟨fun x hx => hx.1, fun x hx y hy hxy => ?_, fun p hp =>
      ⟨⟨p, .initial p hp⟩, ⟨hp, rfl⟩, rfl⟩⟩
    obtain ⟨hp, h⟩ := hx
    obtain ⟨hq, h'⟩ := hy
    obtain ⟨p, a⟩ := x
    obtain ⟨q, b⟩ := y
    obtain rfl : p = q := hxy
    exact h.trans h'.symm

/-- The depth of a history: zero for an initially marked place, and otherwise two more than the
largest depth among the histories of the preset. -/
private def History.depth : {p : P} → History N p → ℕ
  | _, .initial _ _ => 0
  | _, .output t c _ _ => (N.pre t).attach.sup (fun p => (c p.1 p.2).depth) + 2

/-- The rank of a node of the net of histories: the depth of its history for a place, and one more
than the largest depth in its preset for a transition. -/
private def historyRank :
    (Σ p, History N p) ⊕ (Σ t, ∀ p, p ∈ N.pre t → History N p) → ℕ
  | .inl x => x.2.depth
  | .inr e => (N.pre e.1).attach.sup (fun p => (e.2 p.1 p.2).depth) + 1

private theorem historyRank_lt {x y : (Σ p, History N p) ⊕ (Σ t, ∀ p, p ∈ N.pre t → History N p)}
    (h : N.historyNet.Flow x y) : historyRank x < historyRank y := by
  rcases x with x | e <;> rcases y with y | f
  · exact h.elim
  · obtain ⟨hp, h⟩ := mem_historyNet_pre.1 h
    rw [h]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun p : {p // p ∈ N.pre f.1} =>
      (f.2 p.1 p.2).depth) (Finset.mem_attach _ ⟨x.1, hp⟩))
  · obtain ⟨hp, h⟩ := mem_historyNet_post.1 h
    rw [h]
    exact Nat.lt_succ_self _
  · exact h.elim

variable (N) in
/-- The transitions of the net of histories that are not in conflict with themselves. -/
private def unfoldingTransitions : Set (Σ t, ∀ p, p ∈ N.pre t → History N p) :=
  {e | ¬N.historyNet.InConflict (.inr e) (.inr e)}

variable (N) in
/-- The places of the net of histories that are not produced by a transition in conflict with
itself. -/
private def unfoldingPlaces : Set (Σ p, History N p) :=
  {x | ∀ e, x ∈ N.historyNet.post e → e ∈ N.unfoldingTransitions}

private theorem unfoldingPlaces_of_mem_pre (e : Σ t, ∀ p, p ∈ N.pre t → History N p)
    (he : e ∈ N.unfoldingTransitions) (x : Σ p, History N p) (hx : x ∈ N.historyNet.pre e) :
    x ∈ N.unfoldingPlaces := fun _ he' hc =>
  have h := (causalLE_of_mem_post he').trans (causalLE_of_mem_pre hx)
  he (hc.mono h h)

private theorem unfoldingPlaces_of_mem_post (e : Σ t, ∀ p, p ∈ N.pre t → History N p)
    (he : e ∈ N.unfoldingTransitions) (x : Σ p, History N p) (hx : x ∈ N.historyNet.post e) :
    x ∈ N.unfoldingPlaces := fun _ he' =>
  historyNet_eq_of_mem_post hx he' ▸ he

variable (N) in
/-- The net of histories without the transitions in conflict with themselves and the places they
produce. -/
private def unfoldingNet : PetriNet N.unfoldingPlaces N.unfoldingTransitions :=
  N.historyNet.restrict _ _ unfoldingPlaces_of_mem_pre unfoldingPlaces_of_mem_post

variable (N) in
/-- The inclusion of the unfolding in the net of histories. -/
private def unfoldingHom : N.unfoldingNet.Hom N.historyNet :=
  restrictHom fun _ hx e he => (mem_historyNet_initial_iff.1 hx e he).elim

private theorem isOccurrenceNet_unfoldingNet : N.unfoldingNet.IsOccurrenceNet := by
  have hpost (x : N.unfoldingPlaces) : (N.unfoldingNet.placePre x).Subsingleton :=
    fun e he e' he' => Subtype.ext
      (historyNet_eq_of_mem_post (mem_restrict_post.1 he) (mem_restrict_post.1 he'))
  obtain ⟨h₁, h₂⟩ := acyclic_and_finite_causalPast_of_rank (fun x => (hpost x).finite)
    (fun x => historyRank (x.map N.unfoldingHom.onPlaces N.unfoldingHom.onTransitions))
    fun x y h => historyRank_lt (N.unfoldingHom.flow_map h)
  refine ⟨h₁, h₂, hpost, fun e he => ?_, Set.ext fun x => ?_⟩
  · obtain ⟨e₁, e₂, hne, he₁, he₂, x, hx₁, hx₂⟩ := he
    exact e.2 ⟨e₁, e₂, fun h => hne (Subtype.ext h), N.unfoldingHom.causalLE_map he₁,
      N.unfoldingHom.causalLE_map he₂, x, mem_restrict_pre.1 hx₁, mem_restrict_pre.1 hx₂⟩
  · refine mem_restrict_initial.trans <|
      mem_historyNet_initial_iff.trans ⟨fun h => ?_, fun h e he => ?_⟩
    · exact Set.eq_empty_iff_forall_notMem.2 fun e he => h e (mem_restrict_post.1 he)
    · exact Set.eq_empty_iff_forall_notMem.1 h ⟨e, x.2 e he⟩ (mem_restrict_post.2 he)

variable (N) in
/-- The unfolding of `N` built from histories. -/
private def unfolding : BranchingProcess N N.unfoldingPlaces N.unfoldingTransitions where
  net := N.unfoldingNet
  proj := N.historyHom.comp N.unfoldingHom
  isOccurrenceNet := isOccurrenceNet_unfoldingNet
  eq_of_pre_eq := by
    rintro ⟨⟨t, c⟩, he⟩ ⟨⟨t', c'⟩, he'⟩ h (rfl : t = t')
    refine Subtype.ext (congrArg (Sigma.mk t) (funext fun p => funext fun hp => ?_))
    have hx : (⟨p, c p hp⟩ : Σ p, History N p) ∈ N.historyNet.pre ⟨t, c⟩ :=
      mem_historyNet_pre.2 ⟨hp, rfl⟩
    have hx' := mem_restrict_pre.1 (h ▸ mem_restrict_pre.2 hx :
      (⟨⟨p, c p hp⟩, unfoldingPlaces_of_mem_pre _ he _ hx⟩ : N.unfoldingPlaces) ∈
        N.unfoldingNet.pre ⟨⟨t, c'⟩, he'⟩)
    obtain ⟨_, h⟩ := mem_historyNet_pre.1 hx'
    exact eq_of_heq (Sigma.mk.inj h).2

end Histories

namespace BranchingProcess

variable {P₀ : Type u} {T₀ : Type v} {N₀ : PetriNet P₀ T₀}

section Embedding

variable {P T : Type*} (β : BranchingProcess N₀ P T)

/-- On the places of a branching process, the relation that some transition has the first place in
its preset and the second in its postset is well-founded. -/
private theorem wellFounded_parent :
    WellFounded fun p' p : P => ∃ t, p' ∈ β.net.pre t ∧ p ∈ β.net.post t :=
  Subrelation.wf (r := InvImage (Relation.TransGen β.net.Flow) Sum.inl)
    (fun ⟨t, h, h'⟩ => .tail (.single (show β.net.Flow _ (.inr t) from h)) h')
    (InvImage.wf _ β.isOccurrenceNet.wellFounded_flow.transGen)

/-- Histories of the places in the preset of a transition of `β` give histories of the places in
the preset of its image. -/
private noncomputable def preHistory (t : T)
    (ih : ∀ p, p ∈ β.net.pre t → History N₀ (β.proj.onPlaces p)) (q : P₀)
    (hq : q ∈ N₀.pre (β.proj.onTransitions t)) : History N₀ q :=
  ((β.proj.bijOn_pre t).surjOn hq).choose_spec.2 ▸
    ih _ ((β.proj.bijOn_pre t).surjOn hq).choose_spec.1

open Classical in
/-- The history of a place of a branching process. -/
private noncomputable def history : ∀ p : P, History N₀ (β.proj.onPlaces p) :=
  β.wellFounded_parent.fix fun p ih =>
    if h : ∃ t, p ∈ β.net.post t then
      .output (β.proj.onTransitions h.choose)
        (β.preHistory h.choose fun p' hp' => ih p' ⟨_, hp', h.choose_spec⟩) _
        ((β.proj.bijOn_post _).mapsTo h.choose_spec)
    else .initial _ (β.proj.bijOn_initial.mapsTo
      (β.isOccurrenceNet.mem_initial_iff.2 (not_exists.1 h)))

/-- The place of the net of histories that corresponds to a place of `β`. -/
private noncomputable def toPlace (p : P) : Σ p, History N₀ p := ⟨_, β.history p⟩

/-- The transition of the net of histories that corresponds to a transition of `β`. -/
private noncomputable def toTransition (t : T) : Σ t, ∀ p, p ∈ N₀.pre t → History N₀ p :=
  ⟨_, β.preHistory t fun p _ => β.history p⟩

private theorem toPlace_of_mem_post {p : P} {t : T} (h : p ∈ β.net.post t) :
    β.toPlace p ∈ N₀.historyNet.post (β.toTransition t) := by
  have hex : ∃ t, p ∈ β.net.post t := ⟨t, h⟩
  obtain rfl : hex.choose = t := β.isOccurrenceNet.eq_of_mem_post hex.choose_spec h
  refine mem_historyNet_post.2 ⟨(β.proj.bijOn_post _).mapsTo h, ?_⟩
  refine congrArg (Sigma.mk _) ?_
  rw [history, WellFounded.fix_eq, dite_eq_left hex]
  rfl

private theorem toPlace_of_mem_initial {p : P} (h : p ∈ β.net.initial) :
    β.toPlace p ∈ N₀.historyNet.initial := by
  refine ⟨β.proj.bijOn_initial.mapsTo h, congrArg (Sigma.mk _) ?_⟩
  rw [history, WellFounded.fix_eq,
    dite_eq_right (not_exists.2 (β.isOccurrenceNet.mem_initial_iff.1 h))]
  rfl

private theorem exists_toPlace_eq {t : T} {q : P₀} (hq : q ∈ N₀.pre (β.proj.onTransitions t)) :
    ∃ p ∈ β.net.pre t, β.toPlace p = ⟨q, (β.toTransition t).2 q hq⟩ := by
  have hs := (β.proj.bijOn_pre t).surjOn hq
  refine ⟨hs.choose, hs.choose_spec.1, ?_⟩
  have key : ∀ {p q : P₀} (h : p = q) (x : History N₀ p),
      (⟨p, x⟩ : Σ p, History N₀ p) = ⟨q, h ▸ x⟩ := by
    rintro p _ rfl x
    rfl
  exact key hs.choose_spec.2 _

private theorem toPlace_of_mem_pre {p : P} {t : T} (h : p ∈ β.net.pre t) :
    β.toPlace p ∈ N₀.historyNet.pre (β.toTransition t) := by
  have hq := (β.proj.bijOn_pre t).mapsTo h
  obtain ⟨p', hp', h'⟩ := β.exists_toPlace_eq hq
  obtain rfl := (β.proj.bijOn_pre t).injOn hp' h (congrArg Sigma.fst h')
  exact mem_historyNet_pre.2 ⟨hq, h'⟩

/-- The homomorphism from a branching process to the net of histories. -/
private noncomputable def toHistoryNet : β.net.Hom N₀.historyNet where
  onPlaces := β.toPlace
  onTransitions := β.toTransition
  bijOn_pre t := by
    refine ⟨fun _ => β.toPlace_of_mem_pre, fun p hp q hq h =>
      (β.proj.bijOn_pre t).injOn hp hq (congrArg Sigma.fst h), fun x hx => ?_⟩
    obtain ⟨hq, h⟩ := mem_historyNet_pre.1 hx
    obtain ⟨p, hp, h'⟩ := β.exists_toPlace_eq hq
    exact ⟨p, hp, h'.trans h.symm⟩
  bijOn_post t := by
    refine ⟨fun _ => β.toPlace_of_mem_post, fun p hp q hq h =>
      (β.proj.bijOn_post t).injOn hp hq (congrArg Sigma.fst h), fun x hx => ?_⟩
    obtain ⟨p, hp, h⟩ := (β.proj.bijOn_post t).surjOn (mem_historyNet_post.1 hx).1
    exact ⟨p, hp, (N₀.historyHom.bijOn_post _).injOn (β.toPlace_of_mem_post hp) hx h⟩
  bijOn_initial := by
    refine ⟨fun _ => β.toPlace_of_mem_initial, fun p hp q hq h =>
      β.proj.bijOn_initial.injOn hp hq (congrArg Sigma.fst h), fun x hx => ?_⟩
    obtain ⟨p, hp, h⟩ := β.proj.bijOn_initial.surjOn hx.1
    exact ⟨p, hp, N₀.historyHom.bijOn_initial.injOn (β.toPlace_of_mem_initial hp) hx h⟩

private theorem toHistoryNet_injective (x y : P ⊕ T)
    (h : x.map β.toHistoryNet.onPlaces β.toHistoryNet.onTransitions =
      y.map β.toHistoryNet.onPlaces β.toHistoryNet.onTransitions) : x = y := by
  induction x using β.isOccurrenceNet.wellFounded_flow.induction generalizing y with
  | _ x ih =>
  rcases x with p | t <;> rcases y with q | s
  · have hpq : β.toPlace p = β.toPlace q := Sum.inl_injective h
    refine congrArg Sum.inl ?_
    by_cases hp : p ∈ β.net.initial
    · refine β.toHistoryNet.bijOn_initial.injOn hp ?_ hpq
      refine β.isOccurrenceNet.mem_initial_iff.2 fun s hs => ?_
      exact mem_historyNet_initial_iff.1 (β.toPlace_of_mem_initial hp) _
        (hpq ▸ β.toPlace_of_mem_post hs)
    · rw [β.isOccurrenceNet.mem_initial_iff, not_forall_not] at hp
      obtain ⟨t, ht⟩ := hp
      by_cases hq : q ∈ β.net.initial
      · exact (mem_historyNet_initial_iff.1 (β.toPlace_of_mem_initial hq) _
          (hpq ▸ β.toPlace_of_mem_post ht)).elim
      · rw [β.isOccurrenceNet.mem_initial_iff, not_forall_not] at hq
        obtain ⟨s, hs⟩ := hq
        obtain rfl : t = s := Sum.inr_injective (ih (.inr t) ht (.inr s) (congrArg Sum.inr
          (historyNet_eq_of_mem_post (hpq ▸ β.toPlace_of_mem_post ht)
            (β.toPlace_of_mem_post hs))))
        exact (β.toHistoryNet.bijOn_post t).injOn ht hs hpq
  · exact nomatch h
  · exact nomatch h
  · have hts : β.toTransition t = β.toTransition s := Sum.inr_injective h
    refine congrArg Sum.inr (β.eq_of_pre_eq _ _ (Finset.coe_injective ?_)
      (congrArg Sigma.fst hts))
    refine Set.Subset.antisymm (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨q, hq, hqp⟩ := (β.toHistoryNet.bijOn_pre s).surjOn
        (show β.toPlace p ∈ (N₀.historyNet.pre (β.toTransition s) : Set _) from
          hts ▸ β.toPlace_of_mem_pre hp)
      rwa [Sum.inl_injective (ih (.inl p) hp (.inl q) (congrArg Sum.inl hqp.symm))]
    · obtain ⟨q, hq, hqp⟩ := (β.toHistoryNet.bijOn_pre t).surjOn
        (show β.toPlace p ∈ (N₀.historyNet.pre (β.toTransition t) : Set _) from
          hts ▸ β.toPlace_of_mem_pre hp)
      rwa [← Sum.inl_injective (ih (.inl q) hq (.inl p) (congrArg Sum.inl hqp))]

private theorem exists_of_causalLE_toHistoryNet {x : P ⊕ T}
    {z : (Σ p, History N₀ p) ⊕ (Σ t, ∀ p, p ∈ N₀.pre t → History N₀ p)}
    (h : N₀.historyNet.CausalLE z
      (x.map β.toHistoryNet.onPlaces β.toHistoryNet.onTransitions)) :
    ∃ y, β.net.CausalLE y x ∧
      y.map β.toHistoryNet.onPlaces β.toHistoryNet.onTransitions = z := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨x, .refl, rfl⟩
  | @head a b hab _ ih =>
    obtain ⟨y, hy, rfl⟩ := ih
    rcases y with p | t <;> rcases a with q | e
    · exact hab.elim
    · have hp : p ∉ β.net.initial := fun hp =>
        mem_historyNet_initial_iff.1 (β.toPlace_of_mem_initial hp) e hab
      rw [β.isOccurrenceNet.mem_initial_iff, not_forall_not] at hp
      obtain ⟨t, ht⟩ := hp
      exact ⟨.inr t, .head (show β.net.Flow (.inr t) (.inl p) from ht) hy,
        congrArg Sum.inr (historyNet_eq_of_mem_post (β.toPlace_of_mem_post ht) hab)⟩
    · obtain ⟨p, hp, rfl⟩ := (β.toHistoryNet.bijOn_pre t).surjOn hab
      exact ⟨.inl p, .head (show β.net.Flow (.inl p) (.inr t) from hp) hy, rfl⟩
    · exact hab.elim

private theorem toTransition_mem (t : T) : β.toTransition t ∈ N₀.unfoldingTransitions := by
  rintro ⟨e₁, e₂, hne, he₁, he₂, x, hx₁, hx₂⟩
  obtain ⟨y₁, hy₁, h₁⟩ := β.exists_of_causalLE_toHistoryNet (x := .inr t) he₁
  obtain ⟨y₂, hy₂, h₂⟩ := β.exists_of_causalLE_toHistoryNet (x := .inr t) he₂
  rcases y₁ with p₁ | t₁
  · exact nomatch h₁
  rcases y₂ with p₂ | t₂
  · exact nomatch h₂
  obtain rfl := Sum.inr_injective h₁
  obtain rfl := Sum.inr_injective h₂
  obtain ⟨p₁, hp₁, rfl⟩ := (β.toHistoryNet.bijOn_pre t₁).surjOn hx₁
  obtain ⟨p₂, hp₂, h⟩ := (β.toHistoryNet.bijOn_pre t₂).surjOn hx₂
  obtain rfl := Sum.inl_injective
    (β.toHistoryNet_injective (.inl p₂) (.inl p₁) (congrArg Sum.inl h))
  exact β.isOccurrenceNet.not_inConflict_self t
    ⟨t₁, t₂, fun h => hne (congrArg _ h), hy₁, hy₂, p₂, hp₁, hp₂⟩

private theorem toPlace_mem (p : P) : β.toPlace p ∈ N₀.unfoldingPlaces := by
  intro e he
  have hp : p ∉ β.net.initial := fun hp =>
    mem_historyNet_initial_iff.1 (β.toPlace_of_mem_initial hp) e he
  rw [β.isOccurrenceNet.mem_initial_iff, not_forall_not] at hp
  obtain ⟨t, ht⟩ := hp
  rw [← historyNet_eq_of_mem_post (β.toPlace_of_mem_post ht) he]
  exact β.toTransition_mem t

private theorem embeds_unfolding : β.Embeds N₀.unfolding := by
  let f : β.net.Hom N₀.unfoldingNet := homRestrict β.toHistoryNet β.toPlace_mem β.toTransition_mem
  have hP (p : P) : (f.onPlaces p).1 = β.toPlace p := rfl
  have hT (t : T) : (f.onTransitions t).1 = β.toTransition t := rfl
  refine ⟨f, fun p q h => ?_, fun t s h => ?_, rfl⟩
  · refine Sum.inl_injective (β.toHistoryNet_injective (.inl p) (.inl q) (congrArg Sum.inl ?_))
    change β.toPlace p = β.toPlace q
    rw [← hP, h, hP]
  · refine Sum.inr_injective (β.toHistoryNet_injective (.inr t) (.inr s) (congrArg Sum.inr ?_))
    change β.toTransition t = β.toTransition s
    rw [← hT, h, hT]

end Embedding

end BranchingProcess

/-- **Existence of the unfolding.** Every Petri net, with places in the universe `u` and
transitions in the universe `v`, has an unfolding whose places and transitions form types in the
universe `max u v`. The construction is given here. -/
theorem exists_isUnfolding {P₀ : Type u} {T₀ : Type v} (N₀ : PetriNet P₀ T₀) :
    ∃ (P T : Type (max u v)) (β : BranchingProcess N₀ P T), β.IsUnfolding :=
  ⟨_, _, N₀.unfolding, fun _ _ β' => β'.embeds_unfolding⟩

namespace BranchingProcess

variable {P₀ : Type u} {T₀ : Type v} {N₀ : PetriNet P₀ T₀} {P T P' T' : Type*}

/-- Every branching process of a net, with places and transitions in any universes, is below each
unfolding of this net. -/
theorem IsUnfolding.embeds {β : BranchingProcess N₀ P T} (hβ : β.IsUnfolding)
    (β' : BranchingProcess N₀ P' T') : β'.Embeds β :=
  β'.embeds_unfolding.trans (hβ _ _ N₀.unfolding)

/-- **Uniqueness of the unfolding.** Any two unfoldings of a Petri net are isomorphic, by mutually
inverse homomorphisms that commute with the maps to the net. -/
theorem IsUnfolding.isomorphic {β : BranchingProcess N₀ P T} {β' : BranchingProcess N₀ P' T'}
    (hβ : β.IsUnfolding) (hβ' : β'.IsUnfolding) : β.Isomorphic β' :=
  (hβ'.embeds β).antisymm (hβ.embeds β')

/-- Every branching process of a net with places in the universe `u` and transitions in the
universe `v` is isomorphic to one whose places and transitions form types in the universe
`max u v`. -/
theorem exists_isomorphic (β : BranchingProcess N₀ P T) :
    ∃ (P' T' : Type (max u v)) (β' : BranchingProcess N₀ P' T'), β.Isomorphic β' := by
  obtain ⟨h, hP, hT, -⟩ := β.embeds_unfolding
  have : Small.{max u v} P := small_of_injective hP
  have : Small.{max u v} T := small_of_injective hT
  let e := equivShrink.{max u v} P
  let e' := equivShrink.{max u v} T
  let N : PetriNet (Shrink.{max u v} P) (Shrink.{max u v} T) :=
    { pre := fun t => (β.net.pre (e'.symm t)).map e.toEmbedding
      post := fun t => (β.net.post (e'.symm t)).map e.toEmbedding
      initial := e '' β.net.initial
      pre_nonempty := fun t => (β.net.pre_nonempty _).map }
  have hbij (s : Finset P) : Set.BijOn e s (s.map e.toEmbedding) := by
    rw [Finset.coe_map]
    exact e.injective.injOn.bijOn_image
  have hbij' {s : Set P} {s' : Set (Shrink.{max u v} P)} (hs : Set.BijOn e s s') :
      Set.BijOn e.symm s' s :=
    hs.symm ⟨fun p _ => e.apply_symm_apply p, fun p _ => e.symm_apply_apply p⟩
  let f : β.net.Hom N :=
    { onPlaces := e
      onTransitions := e'
      bijOn_pre := fun t => by simpa [N] using hbij (β.net.pre t)
      bijOn_post := fun t => by simpa [N] using hbij (β.net.post t)
      bijOn_initial := e.injective.injOn.bijOn_image }
  let g : N.Hom β.net :=
    { onPlaces := e.symm
      onTransitions := e'.symm
      bijOn_pre := fun t => hbij' (hbij _)
      bijOn_post := fun t => hbij' (hbij _)
      bijOn_initial := hbij' e.injective.injOn.bijOn_image }
  have hgf : g.comp f = Hom.id β.net :=
    Hom.ext (funext e.symm_apply_apply) (funext e'.symm_apply_apply)
  have hfg : f.comp g = Hom.id N :=
    Hom.ext (funext e.apply_symm_apply) (funext e'.apply_symm_apply)
  let β' : BranchingProcess N₀ (Shrink.{max u v} P) (Shrink.{max u v} T) :=
    { net := N
      proj := β.proj.comp g
      isOccurrenceNet := Hom.isOccurrenceNet_of_inverse hgf hfg β.isOccurrenceNet
      eq_of_pre_eq := fun t t' h h' =>
        e'.symm.injective (β.eq_of_pre_eq _ _ (Finset.map_injective _ h) h') }
  refine ⟨_, _, β', f, g, hgf, hfg, ?_, rfl⟩
  change β.proj.comp (g.comp f) = β.proj
  rw [hgf]
  rfl

end BranchingProcess

end Cslib.PetriNet
