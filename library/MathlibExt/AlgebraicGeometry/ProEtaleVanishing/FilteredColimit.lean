/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Filtered colimits of weakly étale algebras

A filtered colimit of flat (weakly étale) algebras is flat (weakly étale).
-/

@[expose] public section

universe u

open CategoryTheory Limits TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

-- Flatness of the multiplication `A ⊗[R] A → A` can be checked on finite families of elements of `A
-- ⊗[R] A` coming from an algebra `A'` for which `A` is flat over `A' ⊗[R] A'`.
theorem flat_lmul'_of_finite_descent {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (h : ∀ {l : ℕ} (b : Fin l → A ⊗[R] A), ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra R A')
      (φ : A' →ₐ[R] A),
        (φ.toRingHom.comp (Algebra.TensorProduct.lmul' R (S := A')).toRingHom).Flat ∧
        ∀ i, ∃ b', Algebra.TensorProduct.map φ φ b' = b i) :
    (Algebra.TensorProduct.lmul' R (S := A)).Flat := by
  algebraize [(Algebra.TensorProduct.lmul' R (S := A)).toRingHom]
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx ↦ ?_
  obtain ⟨A', _, _, φ, hφ, hf⟩ := h f
  choose f' hf' using hf
  let ρ := φ.toRingHom.comp (Algebra.TensorProduct.lmul' R (S := A')).toRingHom
  have hρ : ∀ z, Algebra.TensorProduct.lmul' R (S := A) (Algebra.TensorProduct.map φ φ z) =
      ρ z := by
    intro z
    induction z with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul x y =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
      change φ x * φ y = φ (Algebra.TensorProduct.lmul' R (S := A') (x ⊗ₜ y))
      rw [Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
  let _ : Algebra (A' ⊗[R] A') A := ρ.toAlgebra
  have : Module.Flat (A' ⊗[R] A') A := hφ
  have h1 : ∑ i, f' i • x i = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hfx
    rw [← hf' i, Algebra.smul_def, Algebra.smul_def]
    congr 1
    exact (hρ (f' i)).symm
  obtain ⟨n, a, z, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h1
  refine ⟨n, fun i p ↦ Algebra.TensorProduct.map φ φ (a i p), z, fun i ↦ ?_, fun p ↦ ?_⟩
  · rw [hz i]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def]
    congr 1
    exact (hρ (a i p)).symm
  · have h2 := congrArg (Algebra.TensorProduct.map φ φ) (ha p)
    rw [map_sum, map_zero] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hf' i]

variable {J : Type u} [Category.{u} J] [IsFiltered J] {F : J ⥤ CommRingCat.{u}} {c : Cocone F}
  (hc : IsColimit c)

include hc

theorem exists_rep (x : c.pt) : ∃ (j : J) (y : F.obj j), (c.ι.app j).hom y = x :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget CommRingCat.{u}) hc) x

theorem exists_map_eq {j : J} (x y : F.obj j) (h : (c.ι.app j).hom x = (c.ι.app j).hom y) :
    ∃ (k : J) (f : j ⟶ k), (F.map f).hom x = (F.map f).hom y :=
  (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (forget CommRingCat.{u}) hc) x y).1 h

omit [IsFiltered J] hc in
theorem ι_map {j k : J} (f : j ⟶ k) (x : F.obj j) :
    (c.ι.app k).hom ((F.map f).hom x) = (c.ι.app j).hom x :=
  congrArg (fun t : F.obj j ⟶ c.pt ↦ t.hom x) (c.w f)

-- Finitely many elements of a filtered colimit come from one stage.
theorem exists_rep_finite {ι : Type*} [Finite ι] (x : ι → c.pt) (j : J) :
    ∃ (k : J) (_ : j ⟶ k) (y : ι → F.obj k), ∀ i, (c.ι.app k).hom (y i) = x i := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ (k : J) (_ : j ⟶ k) (y : ι → F.obj k),
      ∀ i ∈ s, (c.ι.app k).hom (y i) = x i by
    obtain ⟨k, f, y, hy⟩ := h Finset.univ
    exact ⟨k, f, y, fun i ↦ hy i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨j, 𝟙 j, fun _ ↦ 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨k, f, y, hy⟩ := ih
    obtain ⟨l, z, hz⟩ := exists_rep hc (x a)
    refine ⟨IsFiltered.max k l, f ≫ IsFiltered.leftToMax k l,
      Function.update (fun i ↦ (F.map (IsFiltered.leftToMax k l)).hom (y i)) a
        ((F.map (IsFiltered.rightToMax k l)).hom z), fun i hi ↦ ?_⟩
    by_cases h : i = a
    · subst h
      rw [Function.update_self, ι_map, hz]
    · rw [Function.update_of_ne h, ι_map, hy i ((Finset.mem_insert.1 hi).resolve_left h)]

-- The maps to a filtered colimit with flat transition maps are flat.
theorem flat_ι (hF : ∀ ⦃j k : J⦄ (f : j ⟶ k), (F.map f).hom.Flat) (j : J) :
    (c.ι.app j).hom.Flat := by
  algebraize [(c.ι.app j).hom]
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx ↦ ?_
  obtain ⟨k, g, y, hy⟩ := exists_rep_finite hc x j
  have h1 : (c.ι.app k).hom (∑ i, (F.map g).hom (f i) * y i) = (c.ι.app k).hom 0 := by
    rw [map_sum, map_zero, ← hfx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, ι_map, hy]
    rfl
  obtain ⟨m, g', hg'⟩ := exists_map_eq hc _ _ h1
  have hflat := hF (g ≫ g')
  algebraize [(F.map (g ≫ g')).hom]
  have h2 : ∑ i, f i • (F.map g').hom (y i) = 0 := by
    rw [map_sum, map_zero] at hg'
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hg'
    rw [map_mul, Algebra.smul_def]
    congr 1
    change (F.map (g ≫ g')).hom (f i) = _
    rw [F.map_comp]
    rfl
  obtain ⟨n, a, z, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h2
  refine ⟨n, a, fun i ↦ (c.ι.app m).hom (z i), fun i ↦ ?_, ha⟩
  have hz' : (F.map g').hom (y i) = ∑ p, a i p • z p := hz i
  rw [← hy i, ← ι_map g', hz', map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  exact ι_map (g ≫ g') (a i p)

-- A filtered colimit of weakly étale algebras is weakly étale.
theorem weaklyEtale_colimit {R : Type u} [CommRing R] (α : ∀ j, R →+* F.obj j)
    (β : R →+* c.pt) (hβ : ∀ j, (c.ι.app j).hom.comp (α j) = β)
    (hF : ∀ ⦃j k : J⦄ (f : j ⟶ k), (F.map f).hom.Flat)
    (hw : ∀ j, @Algebra.WeaklyEtale R (F.obj j) _ _ (α j).toAlgebra) :
    @Algebra.WeaklyEtale R c.pt _ _ β.toAlgebra := by
  let _ := β.toAlgebra
  have j₀ : J := (IsFiltered.nonempty (C := J)).some
  refine ⟨?_, ?_⟩
  · have h1 := flat_ι hc hF j₀
    have h2 : (α j₀).Flat := by
      let _ := (α j₀).toAlgebra
      exact (hw j₀).flat
    have h3 : β.Flat := by
      rw [← hβ j₀]
      exact h2.comp h1
    exact h3
  · refine flat_lmul'_of_finite_descent fun b ↦ ?_
    -- a stage containing the components of all the `b i`
    choose S hS using fun i ↦ TensorProduct.exists_finset (b i)
    obtain ⟨j, -, y, hy⟩ := exists_rep_finite hc
      (fun p : Σ i, S i ↦ p.2.1.1) j₀
    obtain ⟨k, f, z, hz⟩ := exists_rep_finite hc (fun p : Σ i, S i ↦ p.2.1.2) j
    let _ := (α k).toAlgebra
    have := hw k
    let ιk : F.obj k →ₐ[R] c.pt :=
      { toRingHom := (c.ι.app k).hom
        commutes' := fun r ↦ congrArg (fun t : R →+* c.pt ↦ t r) (hβ k) }
    refine ⟨F.obj k, inferInstance, inferInstance, ιk, ?_, fun i ↦
      ⟨∑ p : S i, (F.map f).hom (y ⟨i, p⟩) ⊗ₜ z ⟨i, p⟩, ?_⟩⟩
    · exact (Algebra.WeaklyEtale.flat_lmul' R (F.obj k)).comp (flat_ι hc hF k)
    · rw [map_sum, hS i, ← Finset.sum_coe_sort (S i)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Algebra.TensorProduct.map_tmul]
      congr 1
      · exact (ι_map f _).trans (hy ⟨i, p⟩)
      · exact hz ⟨i, p⟩

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
