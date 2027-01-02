/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Data.Finsupp.Basic

/-!
# Gluing finitely supported coefficient families

Consider a comparison from finitely supported families of sections of a sheaf of abelian groups
to sections of a presheaf of abelian groups. Suppose it commutes with restrictions. It is
bijective on global sections if, on a finite open cover, it is bijective on the pieces,
injective on pairwise intersections, and target sections are determined by their restrictions.
-/

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.LineSectionBaseChange

variable {X : TopCat.{0}} (F : TopCat.Sheaf Ab X) {I J : Type}

/-- Sectionwise finitely supported families satisfy the equalizer condition on a finite
cover: their supports lie in the union of the supports on the pieces. -/
public theorem bijective_of_finite_cover [Finite I] (V : I → Opens X) (hV : ⊤ ≤ iSup V)
    (G : TopCat.Presheaf Ab X)
    (τ : (U : Opens X) → (J →₀ F.obj.obj (op U)) → G.obj (op U))
    (nat : ∀ {U W : Opens X} (h : W ≤ U) (s : J →₀ F.obj.obj (op U)),
      G.map (homOfLE h).op (τ U s) = τ W (s.mapRange (F.obj.map (homOfLE h).op)
        (map_zero (F.obj.map (homOfLE h).op).hom)))
    (hinj : ∀ i j, Function.Injective (τ (V i ⊓ V j))) (hpiece : ∀ i, Function.Bijective (τ (V i)))
    (sep : Function.Injective (fun s : G.obj (op ⊤) ↦ fun i ↦ G.map (V i).leTop.op s)) :
    Function.Bijective (τ ⊤) := by
  classical
  let _index : Fintype I := Fintype.ofFinite I
  constructor
  · intro a b hab
    ext j
    apply F.eq_of_locally_eq' V ⊤ (fun i ↦ (V i).leTop) hV
    intro i
    have eqn := congrArg (G.map (V i).leTop.op) hab
    simp only [Opens.leTop, nat] at eqn
    exact DFunLike.congr_fun ((hpiece i).injective eqn) j
  · intro s
    choose a ha using fun i ↦ (hpiece i).surjective (G.map (V i).leTop.op s)
    have compat (j : J) : TopCat.Presheaf.IsCompatible F.obj V (fun i ↦ a i j) := by
      intro i k
      have e₁ := nat (inf_le_left : V i ⊓ V k ≤ V i) (a i)
      have e₂ := nat (inf_le_right : V i ⊓ V k ≤ V k) (a k)
      rw [ha i] at e₁
      rw [ha k] at e₂
      have common : G.map (homOfLE inf_le_left).op (G.map (V i).leTop.op s) =
          G.map (homOfLE (inf_le_right : V i ⊓ V k ≤ V k)).op (G.map (V k).leTop.op s) := by
        change (G.map _ ≫ G.map _) s = (G.map _ ≫ G.map _) s
        rw [← G.map_comp, ← G.map_comp]
        rfl
      exact DFunLike.congr_fun (hinj i k (e₁.symm.trans (common.trans e₂))) j
    choose v hv using fun j ↦ (F.existsUnique_gluing' V ⊤ (fun i ↦ (V i).leTop) hV
      (fun i ↦ a i j) (compat j)).exists
    let support := Finset.univ.biUnion fun i ↦ (a i).support
    have small (j : J) (hn : v j ≠ 0) : j ∈ support := by
      by_contra h
      apply hn
      apply F.eq_of_locally_eq' V ⊤ (fun i ↦ (V i).leTop) hV
      intro i
      rw [hv j i, map_zero]
      by_contra hai
      exact h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hai⟩)
    let z := Finsupp.onFinset support v small
    refine ⟨z, sep (funext fun i ↦ ?_)⟩
    change G.map (homOfLE le_top).op (τ ⊤ z) = G.map (V i).leTop.op s
    rw [nat, ← ha i]
    apply congrArg (τ (V i))
    ext j
    exact hv j i

end AlgebraicGeometry.LineSectionBaseChange
