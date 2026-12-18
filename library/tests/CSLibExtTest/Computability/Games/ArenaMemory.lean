/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Games.ArenaMemory

/-! # Two loops that cannot be distinguished by their endpoints

Figure 1.4 of Fijalkow, *Games on Graphs*, Chapter 1: Eve must visit both edge colors
infinitely often. The memory state selects the **next** loop. Both displayed transition
equations extend to the total update below, even on histories the strategy would not play.
-/

namespace Cslib.Games.Arena.Tests

open Filter

private def loops : Arena where
  Vertex := Unit
  Edge := Bool
  source _ := ()
  target _ := ()
  total _ := ⟨false, rfl⟩
  owner _ := .even

private def both : Set (ωSequence Bool) := {s | false ∈ s.infOcc ∧ true ∈ s.infOcc}
private def game := loops.memoryGameSemantics id both
private def memory : loops.Memory Bool := ⟨⟨fun _ e => !e⟩, false⟩
private def select : loops.Policy .even Bool := fun _ _ b => ⟨b, rfl⟩
private def alternate := game.strategyOf memory select
private def idle : loops.Strategy .odd := fun _ h => nomatch h
private def actual := (game.playFrom alternate idle ()).val

private theorem zeroHistory : (History.nil loops ()).length = 0 := rfl
private theorem prefixFour : actual.edges.take 4 = [false, true, false, true] := rfl
private theorem switchEquations : memory.tr false false = true ∧ memory.tr true true = false :=
  ⟨rfl, rfl⟩
private theorem followsBoth : Consistent alternate actual ∧ Consistent idle actual :=
  ⟨(game.playFrom alternate idle ()).property.2.1, (game.playFrom alternate idle ()).property.2.2.1⟩

private theorem first {π : loops.Play} (h : Consistent alternate π) : π.edges 0 = false :=
  (h 0 rfl).symm

private theorem switches {π : loops.Play} (h : Consistent alternate π) (n : ℕ) :
    π.edges (n + 1) = !(π.edges n) := by
  rw [← h (n + 1) rfl]
  change memory.read (π.prefix (n + 1)) = _
  rw [Play.prefix_succ, Memory.read_snoc]
  rfl

private theorem period {π : loops.Play} (h : Consistent alternate π) (n : ℕ) :
    π.edges (2 * n) = false ∧ π.edges (2 * n + 1) = true := by
  induction n with
  | zero => exact ⟨first h, by rw [switches h 0, first h]; rfl⟩
  | succ n ih =>
    have even : π.edges (2 * (n + 1)) = false := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, switches h, ih.2]
      rfl
    exact ⟨even, by rw [switches h, even]; rfl⟩

/-- Both colors recur in *every* play following the two-state strategy, not only in a
sample prefix of the chosen outcome. -/
private theorem alternate_wins : WinsFrom (condition id both) alternate () := by
  intro π _ h
  change (∃ᶠ n in atTop, π.edges n = false) ∧ ∃ᶠ n in atTop, π.edges n = true
  constructor
  · exact frequently_atTop.mpr fun n => ⟨2 * n, by omega, (period h n).1⟩
  · exact frequently_atTop.mpr fun n => ⟨2 * n + 1, by omega, (period h n).2⟩

private theorem alternateBound : UsesAtMost alternate 2 := by
  rw [show alternate = memory.strategy select from game.strategyOf_eq memory select]
  exact memory.usesAtMost_of_equiv select finTwoEquiv.symm

/-- The opponent cannot win from the start won by the alternating strategy. -/
private theorem adamLoses : () ∉ winningRegion (condition (A := loops) id both) .odd :=
  Set.disjoint_left.mp game.exclusive ⟨alternate, alternate_wins⟩

/-- Every positional policy repeats just one loop, so neither possible choice wins. -/
private theorem positional_fails (σ : loops.Strategy .even) (hp : IsPositional σ) :
    ¬ WinsFrom (condition id both) σ () := by
  let π := (game.playFrom σ idle ()).val
  obtain ⟨h0, hσ, _, _⟩ := (game.playFrom σ idle ()).property
  have same (n : ℕ) : π.edges n = π.edges 0 :=
    (hσ n rfl).symm.trans ((hp (π.prefix n) (π.prefix 0) rfl rfl rfl).trans (hσ 0 rfl))
  intro hw
  obtain ⟨hf, ht⟩ := hw π h0 hσ
  obtain ⟨i, hi⟩ := hf.exists
  obtain ⟨j, hj⟩ := ht.exists
  change π.edges i = false at hi
  change π.edges j = true at hj
  exact Bool.noConfusion (hi.symm.trans ((same i).trans ((same j).symm.trans hj)))

private theorem oneInsufficient : ¬ UsesAtMost alternate 1 :=
  fun h => positional_fails _ ((game.oneState _).mp h) alternate_wins

private theorem zeroImpossible : ¬ UsesAtMost alternate 0 := not_usesAtMost_zero _

private def stay : loops.Strategy .even := fun _ _ => ⟨false, rfl⟩
private theorem constantBound : UsesAtMost stay 1 := (game.oneState stay).mpr fun _ _ _ _ _ => rfl

-- On this arena each edge records its departure vertex. Adam moves from false to true;
-- Eve moves back. Remembering the last edge distinguishes the two traversal orders.
private def alternatingOwners : Arena where
  Vertex := Bool
  Edge := Bool
  source := id
  target := (!·)
  total v := ⟨v, rfl⟩
  owner v := if v then .even else .odd

private def lastEdge : alternatingOwners.Memory Bool := ⟨⟨fun _ e => e⟩, true⟩
private def fromAdam := (History.nil alternatingOwners false).snoc ⟨false, rfl⟩
private def fromEve := (History.nil alternatingOwners true).snoc ⟨true, rfl⟩

private theorem observeOpponent :
    alternatingOwners.owner (History.nil alternatingOwners false).last = .odd ∧
    lastEdge.read (History.nil alternatingOwners false) = true ∧ lastEdge.read fromAdam = false :=
  ⟨rfl, rfl, rfl⟩

private theorem orderMatters : lastEdge.read (fromAdam.append fromEve rfl) = true ∧
    lastEdge.read (fromEve.append fromAdam rfl) = false := ⟨rfl, rfl⟩

private theorem concatenates (u v : alternatingOwners.History) (h : u.last = v.first) :
    lastEdge.read (u.append v h) = lastEdge.mtr (lastEdge.read u) (edgeList v.path) :=
  lastEdge.read_append u v h

private theorem uniquePlay (ρ : loops.Play) (he : Consistent alternate ρ)
    (ho : Consistent idle ρ) : ρ = actual :=
  (game.playFrom alternate idle ()).property.2.2.2 ρ rfl he ho

private theorem biNeedsCoverage (h : BiPositionallyDetermined both) :
    BiPositional both ∧ ObjectiveDetermined both := game.biPositional.mp h
private theorem positionalWithCoverage (h : PositionalFor .even both)
    (d : ObjectiveDetermined both) : PositionallyDetermined both := game.positional.mpr ⟨h, d⟩
private theorem boundOnlyEve (h : DeterminedWithMemory both 2) (v : loops.Vertex) :
    winsWith (condition id both) .even (UsesAtMost · 2) v ∨
      v ∈ winningRegion (condition id both) .odd :=
  h loops (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Bool)) id v

private theorem actualSatisfies : actual.edges.map id ∈ both :=
  (game.eveWins alternate ()).mp alternate_wins idle

-- Finite does not mean small: vary the vertex and edge universes independently.
private inductive High : Type 1 where | tip
private instance : Subsingleton High := ⟨fun x y => by cases x; cases y; rfl⟩
private instance : Finite High :=
  Finite.of_injective (fun _ : High => ()) (fun _ _ _ => Subsingleton.elim _ _)

private def highVertex : Arena where
  Vertex := High
  Edge := Bool
  source _ := .tip
  target _ := .tip
  total x := ⟨false, Subsingleton.elim _ x⟩
  owner _ := .even

private def highEdge : Arena where
  Vertex := Bool
  Edge := High × Bool
  source := Prod.snd
  target := Prod.snd
  total x := ⟨(.tip, x), rfl⟩
  owner _ := .odd

private instance : Finite highVertex.Vertex := inferInstanceAs (Finite High)
private instance : Finite highVertex.Edge := inferInstanceAs (Finite Bool)
private instance : Finite highEdge.Vertex := inferInstanceAs (Finite Bool)
private instance : Finite highEdge.Edge := inferInstanceAs (Finite (High × Bool))

private def full (C : Type*) : Set (ωSequence C) := Set.univ

-- An actual global theorem, independent of the universe of the colors.
private theorem fullBi (C : Type*) : BiPositionallyDetermined (full C) := by
  intro G _ _ c x
  left
  classical
  let move (y : G.Vertex) : G.Move y := ⟨(G.total y).choose, (G.total y).choose_spec⟩
  refine ⟨fun h _ => move h.last, ?_, ?_⟩
  · intro h k _ _ hk
    exact congrArg (fun y => (move y).val) hk
  · intro π _ _
    exact Set.mem_univ _

private theorem fullDetermined (C : Type*) : ObjectiveDetermined (full C) :=
  ((biPositionallyDetermined_iff _).mp (fullBi C)).2

private theorem fullBounded (C : Type*) : DeterminedWithMemory (full C) 1 := by
  have h := (biPositionallyDetermined_iff _).mp (fullBi C)
  exact (determinedWithMemory_one_iff _).mpr ((positionallyDetermined_iff _).mpr ⟨h.1.1, h.2⟩)

private theorem highVertexCovered : Determined (condition (A := highVertex) id (full Bool)) :=
  (fullDetermined Bool).onArena highVertex id

private theorem highEdgeCovered :
    Determined (condition (A := highEdge) Prod.snd (full Bool)) :=
  (fullDetermined Bool).onArena highEdge Prod.snd

private theorem finiteUniverseClients (G : Arena) [Finite G.Vertex] [Finite G.Edge] {C : Type*}
    (c : G.Edge → C) (x : G.Vertex) : winsWith (condition c (full C)) .even (UsesAtMost · 1) x ∨
      x ∈ winningRegion (condition c (full C)) .odd :=
  (fullBounded C).onArena G c x

private theorem lowEdgesHighVertex : winsWith (condition (A := highVertex) id (full Bool))
    .even (UsesAtMost · 1) High.tip ∨
    High.tip ∈ winningRegion (condition (A := highVertex) id (full Bool)) .odd :=
  finiteUniverseClients highVertex id High.tip

private theorem highEdgesLowVertex : winsWith (condition (A := highEdge) Prod.snd (full Bool))
    .even (UsesAtMost · 1) false ∨
    false ∈ winningRegion (condition (A := highEdge) Prod.snd (full Bool)) .odd :=
  finiteUniverseClients highEdge Prod.snd false

private theorem highPositional {C : Type*} (c : highVertex.Edge → C) (p : Player)
    (h : High.tip ∈ winningRegion (condition c (full C)) p) :
    winsWith (condition c (full C)) p IsPositional High.tip :=
  ((biPositionallyDetermined_iff _).mp (fullBi C)).1.onArena highVertex c High.tip p h

private theorem highEither : winsWith (condition (A := highEdge) Prod.snd (full Bool))
    .even IsPositional false ∨ winsWith (condition (A := highEdge) Prod.snd (full Bool))
    .odd IsPositional false := (fullBi Bool).onArena highEdge Prod.snd false

private theorem independentCarriers {C M : Type*} (c : highEdge.Edge → C) (μ : highEdge.Memory M)
    (f : highEdge.Policy .even M) : (highEdge.memoryGameSemantics c (full C)).strategyOf μ f =
      μ.strategy f := (highEdge.memoryGameSemantics c (full C)).strategyOf_eq μ f

-- Transport a *nonconstant* objective and its bound: the higher singleton is the very
-- same two-loop game, and numbering it must not introduce a positional winning strategy.
private def renameLoops : Iso highVertex loops where
  vertex := ⟨fun _ => (), fun _ => High.tip, fun (v : High) => Subsingleton.elim _ v, fun _ => rfl⟩
  edge := Equiv.refl Bool
  source_eq _ := rfl
  target_eq _ := rfl
  owner_eq _ := rfl

private theorem highAlternates : winsWith (condition (A := highVertex) id both) .even
    (UsesAtMost · 2) High.tip :=
  renameLoops.winsWith_pull (b := id) (fun _ => rfl) (fun _ => renameLoops.usesAtMost_pull)
    ⟨alternate, alternateBound, alternate_wins⟩

private theorem highStillNeedsMemory :
    ¬ winsWith (condition (A := highVertex) id both) .even IsPositional High.tip := by
  intro win
  obtain ⟨σ, hp, hw⟩ := renameLoops.symm.winsWith_pull (a := id) (b := id) (v := ())
    (fun _ => rfl) (fun _ => renameLoops.symm.positional_pull) win
  exact positional_fails σ hp hw

end Cslib.Games.Arena.Tests
