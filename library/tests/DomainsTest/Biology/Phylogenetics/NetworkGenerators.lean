/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.NetworkGenerators

/-! Tests for phylogenetic network generators: the cherry grown by one speciation from a planted
single-leaf tree; an m-type event at its two leaves, whose result is checked to be a binary
temporal tree-child network with an explicit rank and temporal labelling; and two n-type events
at the same two leaves, whose result is orchard but not tree-child. -/

namespace DomainsTest.Biology.Phylogenetics.NetworkGenerators

open Phylogenetics.CherryCover Domains.Biology.Phylogenetics.NetworkGenerators

/-- The cherry below the root `0`: the leaves `1` and `3` below the tree vertex `2`. -/
private def cherry : Finset (ℕ × ℕ) := {(0, 2), (2, 1), (2, 3)}

/-- One speciation at the leaf `1` of the planted single-leaf tree, with new names `2` and `3`,
grows the cherry. -/
private theorem generated_cherry (E : Set Event) (hE : Event.speciation ∈ E) :
    Generated 0 E cherry := by
  have h := Generated.step hE (Generated.single (ρ := 0) (E := E) 1 (by decide))
    (Step.speciation (p := 0) (x := 1) (s := 2) (a := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide))
  have heq : insert ((0 : ℕ), (2 : ℕ)) (insert (2, 1) (insert (2, 3)
      (({(0, 1)} : Finset (ℕ × ℕ)).erase (0, 1)))) = cherry := by decide
  rwa [heq] at h

/-- The m-type event at the leaves `1` and `3` of the cherry, with new names `4`, `5`, `6`
and `7`: the reticulation `6` has parents `4` and `5` and the leaf child `7`. -/
private def hybrid : Finset (ℕ × ℕ) :=
  {(0, 2), (2, 4), (4, 1), (2, 5), (5, 3), (4, 6), (5, 6), (6, 7)}

private theorem generated_hybrid : Generated 0 {Event.speciation, Event.mType} hybrid := by
  have h := Generated.step (by simp) (generated_cherry {Event.speciation, Event.mType} (by simp))
    (Step.mType (p := 2) (q := 2) (x := 1) (y := 3) (s := 4) (t := 5) (r := 6) (z := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
  have heq : insert ((2 : ℕ), (4 : ℕ)) (insert (4, 1) (insert (2, 5) (insert (5, 3)
      (insert (4, 6) (insert (5, 6) (insert (6, 7) ((cherry.erase (2, 1)).erase (2, 3)))))))) =
      hybrid := by decide
  rwa [heq] at h

example : parents hybrid 6 = {4, 5} ∧ children hybrid 6 = {7} := by decide

/-- The time labels of the vertices of `hybrid`: `0` at the root, `1` at the tree vertex `2`,
`2` at the reticulation `6` and its parents, `3` at the leaves. -/
private def hybridTime (v : ℕ) : ℕ :=
  if v = 0 then 0 else if v = 2 then 1 else if v = 4 ∨ v = 5 ∨ v = 6 then 2 else 3

-- The m-type event gives a binary temporal tree-child network, checked with an explicit rank
-- and the temporal labelling `hybridTime`.
example : IsTemporalTreeChild 0 hybrid := by
  refine ⟨⟨⟨fun v => if v = 0 then 0 else if v = 2 then 1 else if v = 4 ∨ v = 5 then 2
      else if v = 7 then 4 else 3, by decide⟩, by decide, by decide, by decide⟩, by decide,
    by decide, fun v => (hybridTime v : ℝ), fun v => Nat.cast_nonneg _, ?_⟩
  simp only [Nat.cast_inj, Nat.cast_lt]
  decide

example : IsTemporalTreeChild 0 hybrid := isTemporalTreeChild_of_generated generated_hybrid

/-- Two n-type events at the leaves `1` and `3` of the cherry: first with new names `4` and `5`,
then with new names `6` and `7`. The reticulation `5` has the reticulation `7` as its only
child. -/
private def transfers : Finset (ℕ × ℕ) :=
  {(0, 2), (2, 4), (2, 5), (4, 5), (4, 6), (6, 1), (5, 7), (7, 3), (6, 7)}

private theorem generated_transfers : Generated 0 {Event.speciation, Event.nType} transfers := by
  have h₁ := Generated.step (by simp) (generated_cherry {Event.speciation, Event.nType} (by simp))
    (Step.nType (p := 2) (q := 2) (x := 1) (y := 3) (s := 4) (t := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have heq₁ : insert ((2 : ℕ), (4 : ℕ)) (insert (4, 1) (insert (2, 5) (insert (5, 3)
      (insert (4, 5) ((cherry.erase (2, 1)).erase (2, 3)))))) =
      {(0, 2), (2, 4), (4, 1), (2, 5), (5, 3), (4, 5)} := by decide
  rw [heq₁] at h₁
  have h₂ := Generated.step (by simp) h₁
    (Step.nType (p := 4) (q := 5) (x := 1) (y := 3) (s := 6) (t := 7) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have heq₂ : insert ((4 : ℕ), (6 : ℕ)) (insert (6, 1) (insert (5, 7) (insert (7, 3)
      (insert (6, 7) ((({(0, 2), (2, 4), (4, 1), (2, 5), (5, 3), (4, 5)} :
        Finset (ℕ × ℕ)).erase (4, 1)).erase (5, 3)))))) = transfers := by decide
  rwa [heq₂] at h₂

-- Speciation and n-type events give an orchard network that is not tree-child: the vertex `5`
-- has no child with at most one parent. So it is not a temporal tree-child network either.
example : Orchard 0 transfers := orchard_of_generated generated_transfers

example : ¬ ∀ v ∈ transfers.image Prod.fst, ∃ w ∈ children transfers v,
    (parents transfers w).card ≤ 1 := by
  decide

example : ¬ IsTemporalTreeChild 0 transfers := fun h =>
  (by decide : ¬ ∀ v ∈ transfers.image Prod.fst, ∃ w ∈ children transfers v,
    (parents transfers w).card ≤ 1) h.2.2.1

end DomainsTest.Biology.Phylogenetics.NetworkGenerators
