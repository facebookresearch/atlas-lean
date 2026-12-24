/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.SkeletalHomology
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-! # Tests for the simplicial skeletal filtration -/

open CategoryTheory Limits SSet SSet.stdSimplex Preadditive
open scoped Simplicial

noncomputable section

namespace SkeletalHomologyTest

private abbrev T : SSet.{0} := Δ[2]
private abbrev A := AddCommGrpCat.of (ZMod 5)
private abbrev t : T _⦋2⦌ := objEquiv.symm (𝟙 ⦋2⦌)
private abbrev face (i : Fin 3) := T.δ i t
private def weight (s : T.nonDegenerate 1) : A ⟶ A :=
  if s.val 0 = 0 ∧ s.val 1 = 2 then 𝟙 A else 0
private def readEdge : (T.normalizedChainComplex A).X 1 ⟶ A :=
  Cofan.IsColimit.desc (T.isColimitCofanNormalizedChainComplex A 1) weight

private lemma edge_nd (i : Fin 3) : face i ∈ T.nonDegenerate 1 := by
  apply (mem_nonDegenerate_iff_mono _).mpr
  exact inferInstanceAs (Mono (SimplexCategory.δ i))

private lemma read_face (i : Fin 3) : T.ιNormalizedChainComplex (face i) ≫ readEdge =
    weight ⟨face i, edge_nd i⟩ :=
  Cofan.IsColimit.fac (T.isColimitCofanNormalizedChainComplex A 1) weight ⟨_, edge_nd i⟩

-- Read the coefficient of the long edge [0,2] on the *cellular* boundary of the identity
-- triangle: the connecting map, followed by relativization, must return -1 = 4 modulo 5.
private abbrev triangleCell := T.ιNormalizedChainComplex t ≫ (T.skeletalTopHomologyIso A 2).inv

private lemma triangle_read : triangleCell ≫ (T.skeletalChainComplex A).d 2 1 ≫
    (T.skeletalTopHomologyIso A 1).hom ≫ readEdge = -𝟙 A := by
  have h := T.skeletalTopHomologyIso_boundary A 1
  change (_ ≫ _) ≫ (T.skeletalChainComplex A).d (1 + 1) 1 ≫ _ ≫ _ = _
  erw [T.skeletalChainComplex_d, Category.assoc, Category.assoc]
  trans T.ιNormalizedChainComplex t ≫ (T.normalizedChainComplex A).d 2 1 ≫ readEdge
  · erw [← Category.assoc ((T.skeletalPair 1).homologyπ A 1),
      ← Category.assoc ((T.skeletalPair 2).homologyδ A 2 1),
      ← Category.assoc (T.skeletalTopHomologyIso A 2).inv, h]
  erw [← Category.assoc, ιNormalizedChainComplex_d, sum_comp]
  simp only [zsmul_comp]
  change (∑ i : Fin 3, (-1 : ℤ) ^ i.val • (T.ιNormalizedChainComplex (face i) ≫ readEdge)) = _
  simp only [read_face, Fin.sum_univ_three]
  have h₀ : weight ⟨face 0, edge_nd 0⟩ = 0 := rfl
  have h₁ : weight ⟨face 1, edge_nd 1⟩ = 𝟙 A := rfl
  have h₂ : weight ⟨face 2, edge_nd 2⟩ = 0 := rfl
  norm_num [h₀, h₁, h₂]

example : (triangleCell ≫ (T.skeletalChainComplex A).d 2 1 ≫
    (T.skeletalTopHomologyIso A 1).hom ≫ readEdge) (1 : ZMod 5) = 4 := by
  rw [triangle_read]; decide

-- Attaching the triangle kills the cycle in its one-skeleton: the top-degree inclusion
-- surjects but is not injective. One degree lower it really is an isomorphism.
example : Epi (SSet.homologyMap (T.skeleton 2).ι A 1) ∧
    ¬ Mono (SSet.homologyMap (T.skeleton 2).ι A 1) ∧
      IsIso (SSet.homologyMap (T.skeleton 2).ι A 0) := by
  refine ⟨T.epi_skeletonHomologyMap A (le_refl 1), ?_, T.isIso_skeletonHomologyMap A (by decide)⟩
  intro hm
  let P := T.skeletalPair 2
  have he : SSet.homologyMap P.hom A 1 ≫ SSet.homologyMap (T.skeleton 3).ι A 1 =
      SSet.homologyMap (T.skeleton 2).ι A 1 := (SSet.homologyMap_comp ..).symm
  have hmono : Mono (SSet.homologyMap P.hom A 1) := @mono_of_mono_fac _ _ _ _ _ _ _ _ hm he
  have hz : P.homologyδ A 2 1 = 0 := (cancel_mono (SSet.homologyMap P.hom A 1)).mp
    ((P.homologyδ_comp A 2 1 rfl).trans zero_comp.symm)
  have hd : (T.skeletalChainComplex A).d 2 1 = 0 := by
    rw [T.skeletalChainComplex_d A 1]; exact (congrArg (· ≫ _) hz).trans zero_comp
  have e := triangle_read
  erw [hd, zero_comp, comp_zero] at e
  have bad : (0 : ZMod 5) = -1 := ConcreteCategory.congr_hom e (1 : ZMod 5)
  exact (by decide : (0 : ZMod 5) ≠ -1) bad

-- A degenerate edge still gives a nonzero summand of unnormalized chains upstairs; its
-- image in the degree-one chains relative to the vertices is zero.
example :
    let v : T _⦋0⦌ := obj₀Equiv.symm 2
    let s : (T.skeleton 2 : SSet) _⦋1⦌ := ⟨T.σ 0 v, T.mem_skeleton _⟩
    let c := (T.skeleton 2 : SSet).ιChainComplex (R := A) s
    c ≠ 0 ∧ c ≫ ((T.skeletalPair 1).chainComplexπ A).f 1 = 0 := by
  intro v s c
  constructor
  · intro h
    have e : c ≫ Sigma.desc (fun _ => 𝟙 A) = 𝟙 A := Sigma.ι_comp_desc _ _
    rw [h, zero_comp] at e
    exact (by decide : (0 : ZMod 5) ≠ 1) (ConcreteCategory.congr_hom e 1)
  · apply (cancel_mono (T.skeletalTopChainIso A 1).hom).mp
    erw [zero_comp, Category.assoc, T.skeletalTopChainIso_ι A 1 s]
    exact T.ιNormalizedChainComplex_eq_zero _ (T.σ_mem_degenerate 0 v)

-- Cellular homology is ordinary, not reduced: the point has nonzero cellular H₀ while
-- its degree-one cellular chain group itself vanishes.
example :
    let P : SSet.{0} := Δ[0]
    ¬ IsZero ((P.skeletalChainComplex A).homology 0) ∧ IsZero ((P.skeletalChainComplex A).X 1) := by
  intro P
  refine ⟨fun hz => ?_, ((P.isZero_normalizedChainComplex_X_of_hasDimensionLT A 1 1).of_iso
    (P.skeletalTopHomologyIso A 1))⟩
  have h := hz.of_iso (P.skeletalHomologyIso A 0).symm
  let y : P _⦋0⦌ := objEquiv.symm (𝟙 ⦋0⦌)
  have e := P.liftCycles_ιChainComplex_homologyπ_homology₀ε A y
  rw [h.eq_zero_of_src (P.homology₀ε A), comp_zero, comp_zero] at e
  exact (by decide : (0 : ZMod 5) ≠ 1) (ConcreteCategory.congr_hom e 1)

private abbrev G := Multiplicative (ZMod 2)
private abbrev B := nerve (SingleObj G)
private abbrev a : SingleObj.star G ⟶ SingleObj.star G := Multiplicative.ofAdd (1 : ZMod 2)
private abbrev edge : B _⦋1⦌ := ComposableArrows.mk₁ a

-- In the nerve of the group of order two, the two outer faces of [a|a] coincide. The middle
-- face is the identity and is degenerate. The resulting cellular incidence coefficient is 2.
example :
    let evaluate := Cofan.IsColimit.desc (B.isColimitCofanNormalizedChainComplex A 1) (fun _ => 𝟙 A)
    let cell := B.ιNormalizedChainComplex (ComposableArrows.mk₂ a a) ≫
      (B.skeletalTopHomologyIso A 2).inv
    (cell ≫ (B.skeletalChainComplex A).d 2 1 ≫ (B.skeletalTopHomologyIso A 1).hom ≫ evaluate)
      (1 : ZMod 5) = 2 := by
  intro evaluate cell
  have hn : edge ∈ B.nonDegenerate 1 := by
    intro hd
    rw [B.degenerate_eq_iUnion_range_σ] at hd
    obtain ⟨i, v, hv⟩ := Set.mem_iUnion.mp hd
    obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
    obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective v
    rw [nerve.σ_zero_nerveEquiv_symm] at hv
    have h : (0 : ZMod 2) = 1 := congrArg (fun s : B _⦋1⦌ => Multiplicative.toAdd s.hom) hv
    exact (by decide : (0 : ZMod 2) ≠ 1) h
  have ha : B.ιNormalizedChainComplex edge ≫ evaluate = 𝟙 A :=
    Cofan.IsColimit.fac (B.isColimitCofanNormalizedChainComplex A 1) _ ⟨edge, hn⟩
  have haa : a ≫ a = 𝟙 _ := by
    change (1 : ZMod 2) + 1 = 0
    decide
  have hi : B.ιNormalizedChainComplex (R := A) (ComposableArrows.mk₁ (𝟙 (SingleObj.star G))) = 0 :=
    B.ιNormalizedChainComplex_eq_zero _ (nerve.σ_zero_nerveEquiv_symm (SingleObj.star G) ▸
      B.σ_mem_degenerate 0 (nerveEquiv.symm (SingleObj.star G)))
  have hd : cell ≫ (B.skeletalChainComplex A).d 2 1 ≫ (B.skeletalTopHomologyIso A 1).hom =
      B.ιNormalizedChainComplex (ComposableArrows.mk₂ a a) ≫
        (B.normalizedChainComplex A).d 2 1 := by
    dsimp only [cell]
    erw [B.skeletalChainComplex_d A 1, Category.assoc, Category.assoc,
      B.skeletalTopHomologyIso_boundary A 1]
  have h : cell ≫ (B.skeletalChainComplex A).d 2 1 ≫ (B.skeletalTopHomologyIso A 1).hom ≫ evaluate =
      𝟙 A + 𝟙 A := by
    erw [← Category.assoc (B.skeletalChainComplex A |>.d 2 1), ← Category.assoc cell,
      ← Category.assoc, hd, ιNormalizedChainComplex_d, Fin.sum_univ_three]
    simp only [nerve.δ₀_mk₂_eq, nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq, haa, hi]
    norm_num [add_comp, ha, edge]
  rw [h]; decide

end SkeletalHomologyTest
