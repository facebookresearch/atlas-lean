/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.MonodromyFibreMaps
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.Topology.Covering.DeckTransformations
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

open Set Function Topology FundamentalGroup

-- On a path-connected total space, no map over the base can collapse an entire nontrivial fibre.
example {X E : Type*} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [TopologicalSpace E] [PathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p) (x : X)
    (a b : p ⁻¹' {x}) (hab : a ≠ b) :
    ¬ ∃ F : C(E, E), p ∘ F = p ∧ ∀ e : p ⁻¹' {x}, F e.val = a.val := by
  rintro ⟨F, hF, hc⟩
  obtain ⟨R, hR⟩ := hp.exists_fibreRestrictionEquiv hp x
  let f := R ⟨F, hF⟩
  have h (e) : f.val e = a := Subtype.ext ((hR ⟨F, hF⟩ e).trans (hc e))
  obtain ⟨γ, hγ⟩ := hp.exists_monodromy_eq a b
  have he := f.2 (fromPath γ) a
  change f.val (hp.monodromy γ a) = hp.monodromy γ (f.val a) at he
  rw [hγ, h b, h a, hγ] at he
  exact hab he

universe u

-- Regard the identity cover as the source: a fixed point of monodromy gives a global section.
example {X E : Type u} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [TopologicalSpace E] {p : E → X} (hp : IsCoveringMap p) (x : X) (a : p ⁻¹' {x})
    (ha : ∀ g : FundamentalGroup X x, hp.monodromy g.asHom a = a) :
    ∃ s : C(X, E), RightInverse s p ∧ s x = a.val := by
  have hi : IsCoveringMap (id : X → X) := (Homeomorph.refl X).isCoveringMap
  obtain ⟨R, hR⟩ := hi.exists_fibreRestrictionEquiv hp x
  let f : {f : id ⁻¹' {x} → p ⁻¹' {x} // ∀ (g : FundamentalGroup X x) e,
      f (hi.monodromy g.asHom e) = hp.monodromy g.asHom (f e)} :=
    ⟨fun _ ↦ a, fun g _ ↦ (ha g).symm⟩
  obtain ⟨s, hs⟩ := R.surjective f
  refine ⟨s.val, fun y ↦ congrFun s.2 y, ?_⟩
  have h := hR s ⟨x, rfl⟩
  rw [hs] at h
  exact h.symm

-- The three-point cover is disconnected: its deck group contains all six fibre permutations.
example : Nat.card (deck (fun _ : Fin 3 ↦ ())) = 6 := by
  let p : Fin 3 → Unit := fun _ ↦ ()
  let hp := IsCoveringMap.of_discreteTopology p
  let A := p ⁻¹' {()}
  obtain ⟨R, _⟩ := hp.exists_deckEquivMonodromyCentralizer ()
  have htop : Subgroup.centralizer (Set.range (hp.monodromyPerm ())) = ⊤ := by
    apply top_unique
    rintro σ _ _ ⟨g, rfl⟩
    rw [Subsingleton.elim g 1, map_one, one_mul, mul_one]
  let e : A ≃ Fin 3 := Equiv.subtypeUnivEquiv fun _ ↦ rfl
  calc
    Nat.card (deck p) = Nat.card (Subgroup.centralizer (Set.range (hp.monodromyPerm ()))) :=
      Nat.card_congr R.toEquiv
    _ = Nat.card (Equiv.Perm A) := by rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
    _ = Nat.card (Equiv.Perm (Fin 3)) := Nat.card_congr e.permCongr
    _ = 6 := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
