/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.RealizationProductWeakEquiv
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence
import Mathlib.Topology.Homotopy.Product

/-!
# Products of realization weak equivalences

If two simplicial maps are weak equivalences on geometric realization, their binary product
is a weak equivalence on realization. In a commuting square with vertical isomorphisms,
weak equivalence of the bottom map implies weak equivalence of the top map.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

universe u

namespace SSet

private def loopPair {X Y : TopCat.{u}} {n : ℕ} {x : X} {y : Y}
    (p : GenLoop (Fin n) X x) (q : GenLoop (Fin n) Y y) : GenLoop (Fin n) (X × Y) (x, y) :=
  ⟨p.1.prodMk q.1, fun t ht => Prod.ext (p.2 t ht) (q.2 t ht)⟩

private theorem weakTopTensor {X Y Z W : TopCat.{u}} {f : X ⟶ Y} {g : Z ⟶ W}
    (hf : IsWeakHomotopyEquivalence f) (hg : IsWeakHomotopyEquivalence g) :
    IsWeakHomotopyEquivalence (f ⊗ₘ g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨a, ha⟩ := hf.1 y.1
    obtain ⟨b, hb⟩ := hg.1 y.2
    exact ⟨(a, b), ⟨ha.some.prod hb.some⟩⟩
  · intro x y h
    exact ⟨((hf.2.1 _ _ (h.map continuous_fst)).some).prod
      ((hg.2.1 _ _ (h.map continuous_snd)).some)⟩
  · intro n hn x
    constructor
    · intro a
      obtain ⟨b, hb⟩ := (hf.2.2 n hn x.1).1 (GenLoop.mapOfEq ContinuousMap.fst rfl a)
      obtain ⟨c, hc⟩ := (hg.2.2 n hn x.2).1 (GenLoop.mapOfEq ContinuousMap.snd rfl a)
      exact ⟨loopPair b c, Quotient.sound
        ⟨(Quotient.exact hb).some.prod (Quotient.exact hc).some⟩⟩
    · intro a b h
      have h₁ := congrArg (HomotopyGroup.mapOfEq (N := Fin n) (ContinuousMap.fst : C(Y × W, Y))
        (x := (f x.1, g x.2)) rfl) h
      have h₂ := congrArg (HomotopyGroup.mapOfEq (N := Fin n) (ContinuousMap.snd : C(Y × W, W))
        (x := (f x.1, g x.2)) rfl) h
      have h₁' := (hf.2.2 n hn x.1).2 (GenLoop.mapOfEq ContinuousMap.fst rfl a)
        (GenLoop.mapOfEq ContinuousMap.fst rfl b) h₁
      have h₂' := (hg.2.2 n hn x.2).2 (GenLoop.mapOfEq ContinuousMap.snd rfl a)
        (GenLoop.mapOfEq ContinuousMap.snd rfl b) h₂
      exact Quotient.sound ⟨(Quotient.exact h₁').some.prod (Quotient.exact h₂').some⟩

private theorem compCancel {X Y Z : TopCat.{u}} {f : X ⟶ Y} (g : Y ⟶ Z)
    (hg : IsWeakHomotopyEquivalence g) :
    IsWeakHomotopyEquivalence (f ≫ g) ↔ IsWeakHomotopyEquivalence f := by
  obtain ⟨h₀, hπ⟩ := (isWeakHomotopyEquivalence_iff_bijective g).1 hg
  rw [isWeakHomotopyEquivalence_iff_bijective, isWeakHomotopyEquivalence_iff_bijective]
  refine and_congr ?_ (forall_congr' fun x => forall_congr' fun n => ?_)
  · rw [show TopCat.zerothHomotopyMap (f ≫ g) =
      TopCat.zerothHomotopyMap g ∘ TopCat.zerothHomotopyMap f from
      funext (TopCat.zerothHomotopyMap_comp_apply f g)]
    exact Function.Bijective.of_comp_iff' h₀ _
  · change Function.Bijective (HomotopyGroup.mapOfEq (N := Fin (n + 1))
      (g.hom.comp f.hom) (x := x) rfl) ↔ _
    rw [HomotopyGroup.mapOfEq_comp _ _ rfl rfl]
    exact Function.Bijective.of_comp_iff' (hπ (f x) n) _

/-- The degreewise product of two simplicial maps that are weak equivalences on geometric
realization is again a weak equivalence on geometric realization. -/
theorem weakEquivalence_tensorHom {X Y Z W : SSet.{u}} {f : X ⟶ Y} {g : Z ⟶ W}
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) : WeakEquivalence (f ⊗ₘ g) := by
  apply (compCancel _ (isWeakHomotopyEquivalence_realizationProdComparison Y W)).1
  rw [CartesianMonoidalCategory.prodComparison_natural]
  exact (compCancel _ (weakTopTensor hf hg)).2
    (isWeakHomotopyEquivalence_realizationProdComparison X Z)

private theorem weakIso {S T : SSet.{u}} (e : S ≅ T) : WeakEquivalence e.hom := by
  let E := SSet.toTop.mapIso e
  apply (isWeakHomotopyEquivalence_iff_bijective E.hom).2
  exact ⟨(TopCat.zerothHomotopyFunctor.mapIso E).toEquiv.bijective,
    fun x n => ((TopCat.homeoOfIso E).homotopyGroupEquiv (Fin (n + 1)) x).bijective⟩

/-- A commuting square with vertical simplicial isomorphisms transports weak equivalence of
its bottom map to its top map. -/
theorem weakEquivalence_of_iso_square {S T S' T' : SSet.{u}} (f : S ⟶ T) (g : S' ⟶ T')
    (e : S ≅ S') (d : T ≅ T') (h : f ≫ d.hom = e.hom ≫ g) (hg : WeakEquivalence g) :
    WeakEquivalence f := by
  have H := congrArg toTop.map h
  simp only [Functor.map_comp] at H
  apply (compCancel _ (weakIso d)).1
  rw [H]
  exact (compCancel _ hg).2 (weakIso e)

end SSet
