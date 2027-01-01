/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicRaw

/-!
# Recovering a twist presentation from the generic coordinates

For `Raw a s m x y t u z` with `a ≠ 0` and `SimpleTwist s`, adjoin the four surface coordinates.
The remaining family is a transcendence basis giving a purely transcendental extension.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial IntermediateField Elliptic

variable {k K σ : Type} [Field k] [Field K] [Algebra k K]
  {a : k} {s : k[X]} {m : ℕ} {x y t u : K} {z : σ → K}

private theorem pure_part (h : Raw a s m x y t u z) (ha : a ≠ 0) (hs : SimpleTwist s) :
    PureOver (IntermediateField.adjoin k {x, y, t, u}) K := by
  let F := k⟮x, t⟯
  let A := IntermediateField.adjoin k ({x, y, t, u} : Set K)
  have hle : F ≤ A := by
    apply adjoin_le_iff.mpr
    rintro _ (rfl | h')
    · exact subset_adjoin k _ (by simp)
    · rw [Set.mem_singleton_iff] at h'
      subst_vars
      exact subset_adjoin k _ (by simp)
  let alg := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have hT : IsScalarTower F A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨hy, hu⟩ := h.algebraic ha hs
  let L := algebraicClosure F K
  have hAL : A ≤ L.restrictScalars k := by
    apply adjoin_le_iff.mpr
    refine Set.insert_subset ?_ (Set.insert_subset hy
      (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr hu)))
    · exact L.algebraMap_mem (⟨x, subset_adjoin k _ (by simp)⟩ : F)
    · exact L.algebraMap_mem (⟨t, subset_adjoin k _ (by simp)⟩ : F)
  have hAlg : Algebra.IsAlgebraic F A := by
    constructor
    intro b
    apply (isAlgebraic_algebraMap_iff (algebraMap A K).injective).mp
    exact mem_algebraicClosure_iff.mp (hAL b.property)
  have hz : AlgebraicIndependent A z := (independent_extra h.indep).extendScalars A
  let E := IntermediateField.adjoin A (Set.range z)
  have hAE (q : K) (hq : q ∈ A) : q ∈ E.restrictScalars k := E.algebraMap_mem (⟨q, hq⟩ : A)
  have htop := h.gen (E.restrictScalars k) (hAE _ (subset_adjoin k _ (by simp)))
    (hAE _ (subset_adjoin k _ (by simp))) (hAE _ (subset_adjoin k _ (by simp)))
    (hAE _ (subset_adjoin k _ (by simp))) (fun j => subset_adjoin A _ ⟨j, rfl⟩)
  exact pure_of_basis hz (top_unique (fun b _ =>
    show b ∈ E.restrictScalars k from htop.symm ▸ mem_top))

private theorem trans_over_cubic (i : CubicField a →ₐ[k] K)
    (hx : i (Xf (model a)) = x) (hy : i (Yf (model a)) = y)
    (ht : Transcendental k⟮x⟯ t) :
    let _alg := i.toRingHom.toAlgebra; Transcendental (CubicField a) t := by
  intro alg
  let A := k⟮x⟯
  let L := algebraicClosure A K
  have hxy := image_model i
  rw [hx, hy] at hxy
  have hx' : i (Xf (model a)) ∈ L.restrictScalars k := by
    rw [hx]; exact L.algebraMap_mem (AdjoinSimple.gen k x)
  have hy' : i (Yf (model a)) ∈ L.restrictScalars k := by
    rw [hy]
    exact mem_algebraicClosure_iff.mpr
      (second_algebraic A (A.algebraMap_mem a) (mem_adjoin_simple_self _ _) hxy)
  have hi := contains_model _ i hx' hy'
  let j : CubicField a →ₐ[k] L.restrictScalars k :=
    i.codRestrict (L.restrictScalars k).toSubalgebra hi
  let alg' : Algebra (CubicField a) L := j.toRingHom.toAlgebra
  have hT : IsScalarTower (CubicField a) L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact fun h => ht ((h.tower_top L).restrictScalars A)

private theorem make_surface (ha : a ≠ 0) (he : OnModel (algebraMap k K a) x y)
    (hw : weight (algebraMap k K a) x y = algebraMap k K a * (aeval t s ^ m * u ^ 5))
    (hi : AlgebraicIndependent k (![x, t] : Fin 2 → K))
    (hg : ∀ L : IntermediateField k K, x ∈ L → y ∈ L → t ∈ L → u ∈ L → L = ⊤) :
    ∃ i : CubicField a →ₐ[k] K, Surface i t u ∧ Transcendental k⟮t⟯ (i (Xf (model a))) ∧
      i (w a) = aeval t s ^ m * u ^ 5 := by
  have hx : Transcendental k x := hi.transcendental 0
  have ht : Transcendental k⟮x⟯ t := by
    have h := hi.transcendental_adjoin (s := {0}) (i := 1) (by simp)
    rw [Set.image_singleton] at h
    exact transcendental_adjoin_iff.mpr h
  have hxt : Transcendental k⟮t⟯ x := by
    have h := hi.transcendental_adjoin (s := {1}) (i := 0) (by simp)
    rw [Set.image_singleton] at h
    exact transcendental_adjoin_iff.mpr h
  obtain ⟨i, hix, hiy⟩ := map_of_model he hx
  refine ⟨i, ⟨trans_over_cubic i hix hiy ht, ?_⟩, hix.symm ▸ hxt, ?_⟩
  · let alg := i.toRingHom.toAlgebra
    have hT : IsScalarTower k (CubicField a) K :=
      IsScalarTower.of_algebraMap_eq (fun c => (i.commutes c).symm)
    intro L h₁ h₂
    have h := hg (L.restrictScalars k) (by rw [← hix]; exact L.algebraMap_mem _)
      (by rw [← hiy]; exact L.algebraMap_mem _) h₁ h₂
    exact top_unique (fun b _ => show b ∈ L.restrictScalars k from h.symm ▸ mem_top)
  · rw [image_weight, hix, hiy, hw, mul_div_cancel_left₀ _ ((_root_.map_ne_zero _).mpr ha)]

/-- Given `Raw a s m x y t u z`, `a ≠ 0` and `SimpleTwist s`, there is an intermediate field `A`
with `Presentation a s m A`. -/
theorem Raw.presentation (h : Raw a s m x y t u z) (ha : a ≠ 0) (hs : SimpleTwist s) :
    ∃ A : IntermediateField k K, Presentation a s m A := by
  let A := IntermediateField.adjoin k ({x, y, t, u} : Set K)
  let x' : A := ⟨x, subset_adjoin k _ (by simp)⟩
  let y' : A := ⟨y, subset_adjoin k _ (by simp)⟩
  let t' : A := ⟨t, subset_adjoin k _ (by simp)⟩
  let u' : A := ⟨u, subset_adjoin k _ (by simp)⟩
  have he : OnModel (algebraMap k A a) x' y' := by
    unfold OnModel
    apply A.val.injective
    simp only [map_sub, map_add, map_pow, map_mul, map_one, map_zero]
    exact h.curve
  have hw : weight (algebraMap k A a) x' y' = algebraMap k A a * (aeval t' s ^ m * u' ^ 5) := by
    have hinj : Function.Injective A.val := A.val.injective
    apply hinj
    simp only [weight, map_sub, map_add, map_pow, map_mul, map_one, A.val.commutes,
      ← aeval_algHom_apply A.val]
    exact h.twist
  have hi : AlgebraicIndependent k (![x', t'] : Fin 2 → A) := by
    apply AlgebraicIndependent.of_comp A.val
    let e : Fin 2 → Option (Option σ) := ![none, some none]
    have hinj : Function.Injective e := by
      intro i j heq
      fin_cases i <;> fin_cases j
      · rfl
      · have hbad : (none : Option (Option σ)) = some none := heq
        cases hbad
      · have hbad : (none : Option (Option σ)) = some none := heq.symm
        cases hbad
      · rfl
    have he' : A.val ∘ ![x', t'] = parameters x t z ∘ e := by
      funext l; fin_cases l <;> rfl
    rw [he']; exact h.indep.comp e hinj
  have hg (L : IntermediateField k A) (hx : x' ∈ L) (hy : y' ∈ L) (ht : t' ∈ L)
      (hu : u' ∈ L) : L = ⊤ := by
    have hle : A ≤ L.map A.val := by
      apply adjoin_le_iff.mpr
      refine Set.insert_subset ⟨x', hx, rfl⟩ (Set.insert_subset ⟨y', hy, rfl⟩
        (Set.insert_subset ⟨t', ht, rfl⟩ (Set.singleton_subset_iff.mpr ⟨u', hu, rfl⟩)))
    refine top_unique (fun b _ => ?_)
    obtain ⟨c, hc, hcb⟩ := hle b.property
    exact (show c = b from Subtype.ext hcb) ▸ hc
  obtain ⟨i, h₁, h₂, h₃⟩ := make_surface ha he hw hi hg
  exact ⟨A, pure_part h ha hs, i, t', u', h₁, h₂, h₃⟩

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
