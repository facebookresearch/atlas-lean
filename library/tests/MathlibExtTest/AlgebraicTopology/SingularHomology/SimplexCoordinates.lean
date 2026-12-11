/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.SimplexCoordinates
import MathlibExt.Algebra.Homology.ChainComplex.HomologyZero
import Mathlib.Data.ZMod.Basic

/-! # Colliding and vanishing coordinates for a map of discrete pairs -/

open CategoryTheory Limits HomologicalComplex AlgebraicTopology RelativeSimplexCoordinates
open scoped Simplicial

noncomputable section

private abbrev X := TopCat.of (Fin 4)
private abbrev Y := TopCat.of Bool
private abbrev A : Set X := {3}
private abbrev B : Set Y := {false}
private abbrev G := AddCommGrpCat.of (ZMod 4)
private def f : X ⟶ Y := TopCat.ofHom ⟨fun i => decide (i < 2), continuous_of_discreteTopology⟩
private lemma hf : Set.MapsTo f A B := by
  intro x hx
  change x = 3 at hx
  subst x
  rfl

private abbrev K := (relativeSingularChainFunctor _ G).obj (TopPair.ofSubset A)
private abbrev L := (relativeSingularChainFunctor _ G).obj (TopPair.ofSubset B)
private def φ : TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
  TopPair.ofHom f (subspaceMap f hf) (subspaceMap_comp_subspaceIncl f hf)
private abbrev m := (relativeSingularChainFunctor _ G).map φ

private def src (i : Fin 4) (hi : i ≠ 3) : Outside A 0 :=
  ⟨TopCat.toSSetObj₀Equiv.symm i, fun h => hi (h ⟨default, rfl⟩)⟩
private def dst : Outside B 0 :=
  ⟨TopCat.toSSetObj₀Equiv.symm true, fun h => Bool.noConfusion (h ⟨default, rfl⟩)⟩
private def input : Outside A 0 →₀ G :=
  Finsupp.single (src 0 (by decide)) 1 + Finsupp.single (src 1 (by decide)) 2 +
    Finsupp.single (src 2 (by decide)) 1

-- 0 and 1 both map to true, while 2 maps into B. The last 1 must be dropped, not added.
private lemma output : push A G 0 B f input dst = 3 := by
  change (Finsupp.mapDomain (fun σ : Outside A 0 => (TopCat.toSSet.map f).app _ σ.val) input)
    dst.val = _
  simp only [input, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply]
  have hn : (TopCat.toSSet.map f).app _ (src 2 (by decide)).val ≠ dst.val :=
    fun e => Bool.noConfusion (congrArg TopCat.toSSetObj₀Equiv e)
  rw [Finsupp.single_eq_of_ne' hn]
  change (Finsupp.single dst.val (1 : G)) dst.val + (Finsupp.single dst.val (2 : G)) dst.val + 0 = 3
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same, add_zero]
  rfl

private lemma mapped : (coordinates B G 0).hom (m.f 0 ((coordinates A G 0).inv input)) =
    push A G 0 B f input := ConcreteCategory.congr_hom (coordinate_push A G 0 B hf) input

-- The same coefficient 3 survives on homology, not just on the underlying chain groups.
example : ∃ ε : L.homology 0 ⟶ G,
    ε (inducedMap A G 0 B f hf (K.homologyZeroClass ((coordinates A G 0).inv input))) = 3 ∧
      ε 0 = 0 := by
  let S := (singularPairShortComplexFunctor _ G).obj (TopPair.ofSubset B)
  have hrel : L.d 1 0 = 0 := by
    have : Epi (S.g.f 1) :=
      ((singularPairShortComplex_shortExact _ G (TopPair.ofSubset B)).map_of_exact
        (eval _ _ 1)).epi_g
    apply (cancel_epi (S.g.f 1)).mp
    change S.g.f 1 ≫ S.X₃.d 1 0 = S.g.f 1 ≫ 0
    rw [comp_zero, S.g.comm]
    let e := singularChainComplexFunctorIsoOfTotallyDisconnectedSpace AddCommGrpCat.{0} G Y
    have h : S.X₂.d 1 0 = 0 := by
      apply (cancel_mono (e.hom.f 0)).mp
      erw [← e.hom.comm, zero_comp]
      change _ ≫ 0 = 0
      exact comp_zero
    rw [h, zero_comp]
  let p : L.X 0 ⟶ G := (coordinates B G 0).hom ≫ AddCommGrpCat.ofHom (Finsupp.applyAddHom dst)
  let ε := L.homologyZeroIsoCokernel.hom ≫ cokernel.desc (L.d 1 0) p (by rw [hrel, zero_comp])
  have fac : L.homologyZeroClass ≫ ε = p := by
    dsimp only [ε]
    rw [L.homologyZeroIsoCokernel_class_assoc, cokernel.π_desc]
  refine ⟨ε, ?_, map_zero _⟩
  have he := ConcreteCategory.congr_hom (ChainComplex.homologyZeroClass_naturality m)
    ((coordinates A G 0).inv input)
  rw [inducedMap_eq]
  change ε (homologyMap m 0 (K.homologyZeroClass ((coordinates A G 0).inv input))) = _
  rw [show homologyMap m 0 (K.homologyZeroClass ((coordinates A G 0).inv input)) =
    L.homologyZeroClass (m.f 0 ((coordinates A G 0).inv input)) from he]
  refine (ConcreteCategory.congr_hom fac _).trans ?_
  exact (congrArg (fun t : Outside B 0 →₀ G => t dst) mapped).trans output
