/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import MathlibExt.AlgebraicTopology.ModuleMooreComplex
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleDifferential.Maps
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleUnit

/-!
# Positive faces of the tensor shuffle

For two simplicial modules over a commutative ring, the shuffle has vanishing positive faces
when both inputs do. Mixed faces cancel with opposite signs; every unmixed positive face
factors through a positive face of one input. In degree zero there is no face condition.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite HomologicalComplex
open AlgebraicTopology.ModuleMooreComplex
open scoped Simplicial TensorProduct

namespace AlgebraicTopology.EilenbergZilber

universe u
variable {k : Type u} [CommRing k]

private def del (X : SimplicialObject (ModuleCat.{u} k)) {d n : ℕ} (h : d = n + 1)
    (i : Fin (d + 1)) : X.obj (op ⦋d⦌) ⟶ X.obj (op ⦋n⦌) :=
  eqToHom (by rw [h]) ≫ X.δ (Fin.cast (by omega) i)

private def faceTerm (X Y : SimplicialObject (ModuleCat.{u} k)) {p q n : ℕ}
    (h : p + q = n + 1) (s : Shuffle p q) (i : Fin (p + q + 1))
    (x : X.obj (op ⦋p⦌)) (y : Y.obj (op ⦋q⦌)) :
    TensorProduct k (X.obj (op ⦋n⦌)) (Y.obj (op ⦋n⦌)) :=
  ((X.map s.leftHom.op ≫ del X h i) x) ⊗ₜ[k] ((Y.map s.rightHom.op ≫ del Y h i) y)

private theorem left_face_zero (X Y : SimplicialObject (ModuleCat.{u} k)) {p q n : ℕ}
    (h : (p + 1) + q = n + 1) (t : Shuffle p q) (a : Fin (p + 2))
    (ha : Shuffle.leftBoundaryIndex t a ≠ 0) (x : normalizedSubmodule X (p + 1))
    (y : Y.obj (op ⦋q⦌)) : faceTerm X Y h (Shuffle.leftBoundaryShuffle t a)
      (Shuffle.leftBoundaryIndex t a) x.val y = 0 := by
  obtain rfl : n = p + q := by omega
  cases a using Fin.cases with
  | zero => exact (ha (Shuffle.leftBoundaryIndex_zero t)).elim
  | succ a =>
    simp only [faceTerm, del, leftBoundaryShuffle_left_map,
      ModuleCat.comp_apply, (mem_normalizedSubmodule X p x.val).mp x.property a,
      map_zero, TensorProduct.zero_tmul]

private theorem right_face_zero (X Y : SimplicialObject (ModuleCat.{u} k)) {p q n : ℕ}
    (h : p + (q + 1) = n + 1) (t : Shuffle p q) (b : Fin (q + 2))
    (hb : Shuffle.rightBoundaryIndex t b ≠ 0) (x : X.obj (op ⦋p⦌))
    (y : normalizedSubmodule Y (q + 1)) : faceTerm X Y h (Shuffle.rightBoundaryShuffle t b)
      (Shuffle.rightBoundaryIndex t b) x y.val = 0 := by
  obtain rfl : n = p + q := by omega
  cases b using Fin.cases with
  | zero => exact (hb (Shuffle.rightBoundaryIndex_zero t)).elim
  | succ b =>
    simp only [faceTerm, del, eqToHom_refl, Category.id_comp, rightBoundaryShuffle_right_map,
      ModuleCat.comp_apply, (mem_normalizedSubmodule Y q y.val).mp y.property b,
      map_zero, TensorProduct.tmul_zero]

private theorem shuffle_face_zero_pos (X Y : SimplicialObject (ModuleCat.{u} k)) (p q : ℕ)
    (j : Fin (((p + 1) + (q + 1)) + 1)) (hj : j ≠ 0)
    (x : normalizedSubmodule X (p + 1)) (y : normalizedSubmodule Y (q + 1)) :
    ∑ s : Shuffle (p + 1) (q + 1), shuffleSignZ s •
      faceTerm X Y (p := p + 1) (q := q + 1) rfl s j x.val y.val = 0 := by
  classical
  let F := fun (s : Shuffle (p + 1) (q + 1)) (i : Fin (((p + 1) + (q + 1)) + 1)) ↦
    if i = j then faceTerm X Y (p := p + 1) (q := q + 1) rfl s i x.val y.val else 0
  have hm (z : Shuffle.MixedFace (p + 1) (q + 1)) :
      F z.partner.shuffle z.partner.faceIndex = F z.shuffle z.faceIndex := by
    dsimp only [F, Shuffle.MixedFace.partner_faceIndex]
    split_ifs
    · have he := congrArg (fun g ↦ ModuleCat.Hom.hom g (x.val ⊗ₜ[k] y.val))
        (mixedFace_tensor_map_eq X Y z)
      simp only [faceTerm, del, eqToHom_refl, Category.id_comp]
      exact he
    · rfl
  have H := (Shuffle.sum_boundary_eq_sum_nonmixedBoundaryFaces F hm).trans
    (Shuffle.sum_nonmixedBoundaryFaces_positive (fun s i ↦ shuffleSignZ s • F s i))
  have hL : ∀ a : Fin (p + 2) × Shuffle p (q + 1),
      F (Shuffle.leftBoundaryPair a).1 (Shuffle.leftBoundaryPair a).2 = 0 := by
    rintro ⟨a, t⟩
    dsimp only [F, Shuffle.leftBoundaryPair]
    split_ifs with ha
    · exact left_face_zero X Y (p := p) (q := q + 1) (n := (p + 1) + q) rfl t a
        (fun h ↦ hj (ha.symm.trans h)) x y.val
    · rfl
  have hR : ∀ b : Fin (q + 2) × Shuffle (p + 1) q,
      F (Shuffle.rightBoundaryPair b).1 (Shuffle.rightBoundaryPair b).2 = 0 := by
    rintro ⟨b, t⟩
    dsimp only [F, Shuffle.rightBoundaryPair]
    split_ifs with hb
    · exact right_face_zero X Y (p := p + 1) (q := q) (n := (p + 1) + q) rfl t b
        (fun h ↦ hj (hb.symm.trans h)) x.val y
    · rfl
  simp only [hL, hR, smul_zero, Finset.sum_const_zero, zero_add] at H
  simpa [Fintype.sum_prod_type, F, smul_ite] using H

/-- Evaluate a finite signed sum of module morphisms at one element. -/
lemma signedSum_apply {V W : ModuleCat.{u} k} {I : Type*} [Fintype I]
    (e : I → ℤ) (g : I → (V ⟶ W)) (x : V) : (∑ s, e s • g s) x = ∑ s, e s • g s x := by
  change (∑ s, e s • g s).hom x = ∑ s, e s • (g s).hom x
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- The bidegree shuffle of two normalized module elements is normalized in the tensor product. -/
lemma shuffleBidegree_mem (X Y : SimplicialObject (ModuleCat.{u} k)) (p q : ℕ)
    (x : normalizedSubmodule X p) (y : normalizedSubmodule Y q) :
    shuffleBidegree X Y p q (x.val ⊗ₜ[k] y.val) ∈ normalizedSubmodule (X ⊗ Y) (p + q) := by
  classical
  cases p with
  | zero =>
    cases q with
    | zero => exact Submodule.mem_top
    | succ q =>
      let d := 0 + q
      apply (mem_normalizedSubmodule (X ⊗ Y) d _).mpr
      intro j
      rw [shuffleBidegree_left_zero_eq_summand]
      simp only [shuffleSummand, Shuffle.leftUnitShuffle_sign, one_smul,
        Shuffle.leftUnitShuffle_rightHom]
      have hY := (mem_normalizedSubmodule Y q y.val).mp y.property
      have he : ∀ (q' : ℕ) (h : q = q') (j' : Fin (q' + 1)),
          Y.δ j'.succ (Y.map (eqToHom (by rw [h]) : ⦋q' + 1⦌ ⟶ ⦋q + 1⦌).op y.val) = 0 := by
        rintro _ rfl j'
        simpa using hY j'
      change (_ : X.obj (op ⦋d⦌)) ⊗ₜ[k]
        (Y.δ j.succ (Y.map (eqToHom (by simp [d]) : ⦋d + 1⦌ ⟶ ⦋q + 1⦌).op y.val)) = 0
      rw [he d (by simp [d]) j, TensorProduct.tmul_zero]
  | succ p =>
    cases q with
    | zero =>
      apply (mem_normalizedSubmodule (X ⊗ Y) p _).mpr
      intro j
      rw [shuffleBidegree_right_zero_eq_summand]
      simp only [shuffleSummand, Shuffle.rightUnitShuffle_sign, one_smul,
        Shuffle.rightUnitShuffle_leftHom, eqToHom_refl, op_id]
      change X.δ j.succ (X.map (𝟙 _) x.val) ⊗ₜ[k] (_ : Y.obj (op ⦋p⦌)) = 0
      rw [X.map_id, ModuleCat.id_apply, (mem_normalizedSubmodule X p x.val).mp x.property j,
        TensorProduct.zero_tmul]
    | succ q =>
      apply (mem_normalizedSubmodule (X ⊗ Y) ((p + 1) + q) _).mpr
      intro j
      rw [shuffleBidegree]
      unfold shuffleSummand
      erw [signedSum_apply]
      simp only [map_sum, map_zsmul]
      exact shuffle_face_zero_pos X Y p q j.succ (Fin.succ_ne_zero _) x y

end AlgebraicTopology.EilenbergZilber
