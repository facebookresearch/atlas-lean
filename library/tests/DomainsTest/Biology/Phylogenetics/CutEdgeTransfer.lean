/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.CutEdgeTransfer
import DomainsTest.Biology.Phylogenetics.TreeOfBlobs

open Domains.Biology.Phylogenetics.CutEdgeTransfer
open DomainsTest.Biology.Phylogenetics.TreeOfBlobs

private def stem : Planted Unit Unit Empty :=
  .single () (fun _ => rfl) inferInstance ⟨inferInstance, inferInstance⟩

-- Deleting the only edge leaves the labelled vertex, with no need to suppress it.
example : stem.trimmed.IsSemidirectedLevelOne :=
  ⟨stem, ⟨stem.trimmed, rfl, Equiv.refl _, Equiv.refl _, fun _ => Iff.rfl,
    fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl⟩, trivial⟩

private abbrev pair := Planted.binary singleTaxonNetwork

example : pair.view.graph.IsLink (some 1) (some 0) (some 1) :=
  (Planted.view_isLink singleTaxonNetwork 1 0 1).2 (.inl ⟨rfl, rfl⟩)

example : pair.trimmed.tip (some 0) (some 1) := by
  apply (Planted.trimmed_tip_iff singleTaxonNetwork 0).2
  simp only [Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork.IsHybridEdge,
    Nat.card_eq_fintype_card]
  decide

-- The two old edges out of the root have the same child, so the new link is a loop.
example (H : Network (Fin 1) (Fin 3) (Fin 3)) (h : pair.Forms H) :
    ∃ d, H.graph.IsLoopAt d (some 1) := by
  have child : ∀ e x, pair.trimmed.graph.IsLink e (some 0) x → x = some 1 := by
    intro e x hx
    obtain ⟨he, -, hne⟩ := (Graph.deleteVerts_isLink _ _).1 hx
    have check : ∀ (i : Option (Fin 3)) (v : Option (Fin 3)),
        ((pair.parent i = some 0 ∧ pair.target i = v) ∨
          (pair.parent i = v ∧ pair.target i = some 0)) → v ≠ none → v = some 1 := by decide
    exact check e x he hne
  obtain ⟨d, a, b, x, y, -, -, -, -, ha, hb, -, -, -, -, hd, -⟩ := h
  exact ⟨d, (hd d _ _).2 (.inr ⟨rfl, .inl ⟨(child a x ha).symm, (child b y hb).symm⟩⟩)⟩
