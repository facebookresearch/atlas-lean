/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.PetriNet.BranchingProcess
import CSLibExt.Foundations.Semantics.PetriNet.Unfolding

/-!
# Petri games and winning strategies

A Petri game (`PetriGame`) is a finite safe Petri net whose places belong to the system or to the
environment, with a set of bad markings. A winning strategy (`PetriGame.IsWinningStrategy`) is a
branching process of the net with the following properties. It leaves out a transition of the net
at a set of concurrent places only if one of these is a system place whose postset has no
transition with that image. No reachable marking has an image that contains a bad marking. At
every reachable marking at most one transition in the postset of each marked system place is
enabled, and some transition is enabled if the net enables one at the image of the marking. The
synthesis problem asks whether a Petri game has a winning strategy
(`PetriGame.HasWinningStrategy`).

## Main results

* `PetriGame.IsWinningStrategy.of_isomorphic`: a branching process isomorphic to a winning
  strategy is a winning strategy.
* `PetriGame.IsWinningStrategy.hasWinningStrategy`: a winning strategy with places and transitions
  in any universes shows that the game has a winning strategy.
* `PetriGame.IsWinningStrategy.mapMarking_eq_zero`: a winning strategy never marks a place that
  forms a bad marking by itself, as every bad marking of a local safety condition does.

## References

* P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF 2023,
  Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, §1, p. 115, §2,
  p. 118, §3, p. 120, and §4, p. 129, <https://arxiv.org/abs/2310.01000v1> (not read; unverified).
-/

@[expose] public section

namespace Cslib

open Function PetriNet
open PlaceTransitionNet (Marking)

universe u v

/-- **Petri game.** A Petri game is a finite safe Petri net whose places are divided into system
places and environment places, together with a set of bad markings, each a set of places. The
places outside `system` are the environment places (`PetriGame.environment`).

Source: P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF
2023, EPTCS 390, §2, p. 118, <https://arxiv.org/abs/2310.01000v1> (not read; unverified). -/
structure PetriGame (P T : Type*) extends PetriNet P T where
  /-- There are finitely many places. -/
  finite_places : Finite P
  /-- There are finitely many transitions. -/
  finite_transitions : Finite T
  /-- The net is safe. -/
  isSafe : toPetriNet.IsSafe
  /-- The system places. -/
  system : Set P
  /-- The bad markings: sets of places that must not be marked together. -/
  bad : Set (Set P)

namespace PetriGame

section Players

variable {P T : Type*} (G : PetriGame P T)

/-- The environment places of a Petri game: the places that are not system places. -/
def environment : Set P := G.systemᶜ

/-- The number of system players at a marking: the tokens on system places. -/
noncomputable def systemPlayers (M : Marking P) : ℕ := ∑ᶠ p ∈ G.system, M p

/-- The number of environment players at a marking: the tokens on environment places. -/
noncomputable def environmentPlayers (M : Marking P) : ℕ := ∑ᶠ p ∈ G.environment, M p

/-- Every token of a marking of a Petri game is a system player or an environment player, and not
both. -/
theorem systemPlayers_add_environmentPlayers (M : Marking P) :
    G.systemPlayers M + G.environmentPlayers M = ∑ᶠ p, M p := by
  have := G.finite_places
  rw [systemPlayers, environmentPlayers, environment,
    ← finsum_mem_union disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
    Set.union_compl_self, finsum_mem_univ]

/-- **$K$-player Petri game.** A Petri game is a $K$-player Petri game when every reachable
marking has at most $K$ tokens, counted over its finitely many places.

Source: P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF
2023, EPTCS 390, §3, p. 120, <https://arxiv.org/abs/2310.01000v1> (not read; unverified). -/
def IsKPlayer (K : ℕ) : Prop := ∀ M, G.Reachable M → ∑ᶠ p, M p ≤ K

/-- **Local safety condition.** The bad markings of a Petri game form a local safety condition
when each of them consists of a single place. Without this restriction they form a global safety
condition.

Source: P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF
2023, EPTCS 390, §1, p. 115, and §4, p. 129,
<https://arxiv.org/abs/2310.01000v1> (not read; unverified). -/
def IsLocalSafety : Prop := ∀ b ∈ G.bad, ∃ p, b = {p}

end Players

variable {P₀ : Type u} {T₀ : Type v} (G : PetriGame P₀ T₀)

/-- **Winning strategy of a Petri game.** A winning strategy for a Petri game with net $N_0$ is a
branching process $\sigma = (N, \pi)$ of $N_0$ with four properties: justified refusal, safety,
determinism and deadlock avoidance. The image $\pi(M)$ of a marking $M$ of $N$ is
`σ.proj.mapMarking M`; it marks exactly the images of the places marked by $M$ when $M$ is
reachable (`support_mapMarking`). Safety excludes every reachable marking whose image contains a
bad marking, not only those whose image equals one.

Source: P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF
2023, EPTCS 390, §2, p. 118, <https://arxiv.org/abs/2310.01000v1> (not read; unverified). -/
structure IsWinningStrategy {P T : Type*} (σ : BranchingProcess G.toPetriNet P T) : Prop where
  /-- *Justified refusal.* Let `C` be a set of places of the strategy, any two of which are
  concurrent, that $\pi$ maps onto the preset of a transition `t` of the game. If no transition
  of the strategy with image `t` has preset `C`, then `C` contains a place `p` with a system
  place as image such that `t` is the image of no transition in the postset of `p`. -/
  justified_refusal : ∀ (C : Set P) (t : T₀),
    C.Pairwise (fun p q => σ.net.Concurrent (.inl p) (.inl q)) →
    σ.proj.onPlaces '' C = G.pre t →
    (¬∃ t', σ.proj.onTransitions t' = t ∧ (σ.net.pre t' : Set P) = C) →
    ∃ p ∈ C, σ.proj.onPlaces p ∈ G.system ∧ t ∉ σ.proj.onTransitions '' σ.net.placePost p
  /-- *Safety.* No reachable marking of the strategy has an image that marks every place of a bad
  marking. -/
  safety : ∀ M, σ.net.Reachable M → ∀ b ∈ G.bad, ¬b ⊆ support (σ.proj.mapMarking M)
  /-- *Determinism.* At a reachable marking of the strategy, at most one transition in the postset
  of a marked place with a system place as image is enabled. -/
  determinism : ∀ p, σ.proj.onPlaces p ∈ G.system → ∀ M, σ.net.Reachable M → 0 < M p →
    {t | t ∈ σ.net.placePost p ∧ σ.net.Enabled M t}.Subsingleton
  /-- *Deadlock avoidance.* At a reachable marking of the strategy some transition of the strategy
  is enabled whenever some transition of the game is enabled at the image of the marking. -/
  deadlock_avoidance : ∀ M, σ.net.Reachable M → (∃ t, G.Enabled (σ.proj.mapMarking M) t) →
    ∃ t, σ.net.Enabled M t

/-- **Synthesis problem for Petri games.** The synthesis problem asks whether a Petri game has a
winning strategy. For a game with places in the universe `u` and transitions in the universe `v`,
this definition ranges over the strategies whose places and transitions form types in the universe
`max u v`; by `IsWinningStrategy.hasWinningStrategy` strategies in other universes give nothing
new.

Source: P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF
2023, EPTCS 390, §2, p. 118, <https://arxiv.org/abs/2310.01000v1> (not read; unverified). -/
def HasWinningStrategy : Prop :=
  ∃ (P T : Type (max u v)) (σ : BranchingProcess G.toPetriNet P T), G.IsWinningStrategy σ

variable {G}

section Strategies

variable {P T : Type*} {σ : BranchingProcess G.toPetriNet P T}

/-- A branching process of the net of a Petri game marks finitely many places at every reachable
marking. -/
theorem finite_support_of_reachable {M : Marking P} (hM : σ.net.Reachable M) :
    (support M).Finite := by
  have := G.finite_places
  exact hM.finite_support ((σ.proj.bijOn_initial.finite_iff_finite).2 (Set.toFinite _))

/-- For a branching process of the net of a Petri game, the image of a reachable marking marks
exactly the images of the marked places. -/
theorem support_mapMarking {M : Marking P} (hM : σ.net.Reachable M) :
    support (σ.proj.mapMarking M) = σ.proj.onPlaces '' support M := by
  ext q
  rw [mem_support, ← Nat.pos_iff_ne_zero,
    σ.proj.mapMarking_pos_iff (finite_support_of_reachable hM)]
  exact ⟨fun ⟨p, h, hp⟩ => ⟨p, hp.ne', h⟩, fun ⟨p, hp, h⟩ => ⟨p, h, Nat.pos_of_ne_zero hp⟩⟩

/-- For a branching process of the net of a Petri game, the image of a reachable marking is a
reachable marking of the game. -/
theorem reachable_mapMarking {M : Marking P} (hM : σ.net.Reachable M) :
    G.Reachable (σ.proj.mapMarking M) := by
  have := G.finite_places
  exact σ.proj.reachable_mapMarking
    ((σ.proj.bijOn_initial.finite_iff_finite).2 (Set.toFinite _)) hM

/-- If `{p}` is a bad marking of a Petri game, then no reachable marking of a winning strategy has
an image with a token on `p`. For a local safety condition every bad marking has this form. -/
theorem IsWinningStrategy.mapMarking_eq_zero (hσ : G.IsWinningStrategy σ) {p : P₀}
    (hp : {p} ∈ G.bad) {M : Marking P} (hM : σ.net.Reachable M) : σ.proj.mapMarking M p = 0 := by
  by_contra h
  exact hσ.safety M hM _ hp (Set.singleton_subset_iff.2 h)

/-- A branching process isomorphic to a winning strategy is a winning strategy. -/
theorem IsWinningStrategy.of_isomorphic {P' T' : Type*} {σ' : BranchingProcess G.toPetriNet P' T'}
    (hσ : G.IsWinningStrategy σ) (h : σ.Isomorphic σ') : G.IsWinningStrategy σ' := by
  obtain ⟨f, g, hgf, hfg, hf, hg⟩ := h
  have hgfP (p : P) : g.onPlaces (f.onPlaces p) = p := congrFun (congrArg Hom.onPlaces hgf) p
  have hfgP (p : P') : f.onPlaces (g.onPlaces p) = p := congrFun (congrArg Hom.onPlaces hfg) p
  have hfgT (t : T') : f.onTransitions (g.onTransitions t) = t :=
    congrFun (congrArg Hom.onTransitions hfg) t
  have hgfT (t : T) : g.onTransitions (f.onTransitions t) = t :=
    congrFun (congrArg Hom.onTransitions hgf) t
  have hπP (p : P') : σ.proj.onPlaces (g.onPlaces p) = σ'.proj.onPlaces p :=
    congrFun (congrArg Hom.onPlaces hg) p
  have hπT (t : T') : σ.proj.onTransitions (g.onTransitions t) = σ'.proj.onTransitions t :=
    congrFun (congrArg Hom.onTransitions hg) t
  have hreach {M : Marking P'} (hM : σ'.net.Reachable M) : σ.net.Reachable (g.mapMarking M) := by
    have := G.finite_places
    exact g.reachable_mapMarking
      ((σ'.proj.bijOn_initial.finite_iff_finite).2 (Set.toFinite _)) hM
  have hpos {M : Marking P'} (hM : σ'.net.Reachable M) (p : P') :
      0 < g.mapMarking M (g.onPlaces p) ↔ 0 < M p := by
    rw [g.mapMarking_pos_iff (finite_support_of_reachable hM)]
    refine ⟨fun ⟨q, hq, h⟩ => ?_, fun h => ⟨p, rfl, h⟩⟩
    rwa [← hfgP p, ← hq, hfgP]
  have hsupp {M : Marking P'} (hM : σ'.net.Reachable M) :
      support (σ.proj.mapMarking (g.mapMarking M)) = support (σ'.proj.mapMarking M) := by
    rw [support_mapMarking (hreach hM), support_mapMarking hM]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨f.onPlaces p, ((hpos hM _).1 ?_).ne', by rw [← hπP, hgfP]⟩
      rw [hgfP]
      exact Nat.pos_of_ne_zero hp
    · rintro ⟨p, hp, rfl⟩
      exact ⟨g.onPlaces p, ((hpos hM p).2 (Nat.pos_of_ne_zero hp)).ne', hπP p⟩
  refine ⟨fun C t hC ht hno => ?_, fun M hM b hb hbM => ?_, fun p hp M hM hMp t ht t' ht' => ?_,
    fun M hM ⟨t, ht⟩ => ?_⟩
  · have hC' : (g.onPlaces '' C).Pairwise
        fun p q => σ.net.Concurrent (.inl p) (.inl q) := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      obtain ⟨h₁, h₂, h₃⟩ := hC hp hq fun h => hpq (congrArg _ h)
      refine ⟨fun h => h₁ ?_, fun h => h₂ ?_, fun h => h₃ ?_⟩
      · simpa [hfgP] using f.causalLE_map h
      · simpa [hfgP] using f.causalLE_map h
      · simpa [hfgP] using f.inConflict_map (LeftInverse.injective hgfT) h
    have himage : σ.proj.onPlaces '' (g.onPlaces '' C) = G.pre t := by
      rw [← ht, Set.image_image]
      exact Set.image_congr fun p _ => hπP p
    have hno' : ¬∃ s, σ.proj.onTransitions s = t ∧ (σ.net.pre s : Set P) = g.onPlaces '' C := by
      rintro ⟨s, hs, hsC⟩
      refine hno ⟨f.onTransitions s, by rw [← hπT, hgfT, hs], ?_⟩
      rw [← (f.bijOn_pre s).image_eq, hsC, Set.image_image]
      exact (Set.image_congr fun p _ => hfgP p).trans (Set.image_id' C)
    obtain ⟨_, ⟨p, hp, rfl⟩, hsys, hpost⟩ := hσ.justified_refusal _ t hC' himage hno'
    refine ⟨p, hp, hπP p ▸ hsys, ?_⟩
    rintro ⟨s, hs, rfl⟩
    exact hpost ⟨g.onTransitions s, (g.bijOn_pre s).mapsTo hs, hπT s⟩
  · exact hσ.safety _ (hreach hM) b hb (hsupp hM ▸ hbM)
  · have henabled {s : T'} (hs : σ'.net.Enabled M s) :
        σ.net.Enabled (g.mapMarking M) (g.onTransitions s) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := (g.bijOn_pre s).surjOn hq
      exact (hpos hM p).2 (hs p hp)
    exact LeftInverse.injective hfgT (hσ.determinism (g.onPlaces p) (by rwa [hπP]) _ (hreach hM)
      ((hpos hM p).2 hMp) ⟨(g.bijOn_pre t).mapsTo ht.1, henabled ht.2⟩
      ⟨(g.bijOn_pre t').mapsTo ht'.1, henabled ht'.2⟩)
  · obtain ⟨s, hs⟩ := hσ.deadlock_avoidance _ (hreach hM) ⟨t, fun q hq =>
      Nat.pos_of_ne_zero (hsupp hM ▸ (ht q hq).ne' : q ∈ support (σ.proj.mapMarking _))⟩
    refine ⟨f.onTransitions s, fun q hq => ?_⟩
    obtain ⟨p, hp, rfl⟩ := (f.bijOn_pre s).surjOn hq
    rw [← hpos hM, hgfP]
    exact hs p hp

/-- A winning strategy whose places and transitions form types in any universes shows that the
Petri game has a winning strategy. -/
theorem IsWinningStrategy.hasWinningStrategy (hσ : G.IsWinningStrategy σ) :
    G.HasWinningStrategy :=
  let ⟨_, _, σ', h⟩ := σ.exists_isomorphic
  ⟨_, _, σ', hσ.of_isomorphic h⟩

end Strategies

end PetriGame

end Cslib
