/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Dévissage for bounded objects of a derived category

A class of objects of the derived category that is closed under extensions contains every object
with finitely many nonzero homology objects as soon as it contains these homology objects, placed in
their degrees (`prop_of_finite`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace MathlibExt.BoundedDevissage

universe w

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

-- The first map of a triangle is an isomorphism on homology where the third object vanishes.
lemma isIso_homology₁ {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) (n : ℤ)
    (h : IsZero ((homologyFunctor C n).obj T.obj₃))
    (h' : IsZero ((homologyFunctor C (n - 1)).obj T.obj₃)) :
    IsIso ((homologyFunctor C n).map T.mor₁) := by
  have h1 : Epi ((homologyFunctor C n).map T.mor₁) :=
    (HomologySequence.epi_homologyMap_mor₁_iff T hT n).2 (h.eq_of_tgt _ _)
  have h2 : Mono ((homologyFunctor C n).map T.mor₁) :=
    (HomologySequence.mono_homologyMap_mor₁_iff T hT (n - 1) n (by omega)).2 (h'.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

-- The second map of a triangle is an isomorphism on homology where the first object vanishes.
lemma isIso_homology₂ {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) (n : ℤ)
    (h : IsZero ((homologyFunctor C n).obj T.obj₁))
    (h' : IsZero ((homologyFunctor C (n + 1)).obj T.obj₁)) :
    IsIso ((homologyFunctor C n).map T.mor₂) := by
  have h1 : Mono ((homologyFunctor C n).map T.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff T hT n).2 (h.eq_of_src _ _)
  have h2 : Epi ((homologyFunctor C n).map T.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff T hT n (n + 1) (by omega)).2 (h'.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

-- An object with homology in one degree.
lemma exists_iso_single (M : DerivedCategory C) (n : ℤ) [M.IsGE n] [M.IsLE n] :
    Nonempty (M ≅ (singleFunctor C n).obj ((homologyFunctor C n).obj M)) := by
  obtain ⟨Y, ⟨e⟩⟩ := M.exists_iso_singleFunctor_obj_of_isGE_of_isLE n
  exact ⟨e ≪≫ (singleFunctor C n).mapIso
    (((singleFunctorCompHomologyFunctorIso C n).app Y).symm ≪≫
      (homologyFunctor C n).mapIso e.symm)⟩

/-- **Dévissage for bounded objects.** Let `P` be a class of objects of the derived category of an
abelian category that is closed under isomorphisms, contains the zero objects, and contains the
second object of every distinguished triangle whose first and third objects it contains. Let `M` be
an object whose homology is concentrated in the degrees `a, …, a + N - 1`. If `P` contains every
homology object `Hⁿ M` placed in degree `n`, then `P` contains `M`. -/
theorem prop_of_isGE_of_isLE (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
    (hzero : ∀ X, IsZero X → P X)
    (hext : ∀ T ∈ distTriang (DerivedCategory C), P T.obj₁ → P T.obj₃ → P T.obj₂) (a : ℤ) (N : ℕ) :
    ∀ (M : DerivedCategory C), M.IsGE a → M.IsLE (a + N - 1) →
      (∀ n, P ((singleFunctor C n).obj ((homologyFunctor C n).obj M))) → P M := by
  induction N with
  | zero =>
    intro M h1 h2 _
    exact hzero _ (TStructure.t.isZero M (a + (0 : ℕ) - 1) a (by simp))
  | succ N ih =>
    intro M h1 h2 h
    obtain ⟨M', M'', hM', hM'', f, g, δ, hT⟩ :=
      TStructure.t.exists_triangle M (a + N - 1) (a + N) (by omega)
    have h3 : M'.IsLE (a + N - 1) := ⟨hM'⟩
    have h4 : M''.IsGE (a + N) := ⟨hM''⟩
    have e₁ : ∀ i, i ≤ a + N - 1 → IsIso ((homologyFunctor C i).map f) := fun i hi =>
      isIso_homology₁ hT i (M''.isZero_of_isGE (a + N) i (by omega))
        (M''.isZero_of_isGE (a + N) _ (by omega))
    have e₂ : ∀ i, a + N ≤ i → IsIso ((homologyFunctor C i).map g) := fun i hi =>
      isIso_homology₂ hT i (M'.isZero_of_isLE (a + N - 1) i (by omega))
        (M'.isZero_of_isLE (a + N - 1) _ (by omega))
    have h5 : M'.IsGE a := by
      rw [isGE_iff]
      intro i hi
      have := e₁ i (by omega)
      exact (M.isZero_of_isGE a i hi).of_iso (asIso ((homologyFunctor C i).map f))
    have h6 : M''.IsLE (a + N) := by
      rw [isLE_iff]
      intro i hi
      have := e₂ i (by omega)
      exact (M.isZero_of_isLE (a + (N + 1 : ℕ) - 1) i (by push_cast; omega)).of_iso
        (asIso ((homologyFunctor C i).map g)).symm
    refine hext _ hT (ih M' h5 h3 fun n => ?_) ?_
    · by_cases hn : n ≤ a + N - 1
      · have := e₁ n hn
        exact P.prop_of_iso ((singleFunctor C n).mapIso
          (asIso ((homologyFunctor C n).map f)).symm) (h n)
      · exact hzero _ ((singleFunctor C n).map_isZero (M'.isZero_of_isLE (a + N - 1) n (by omega)))
    · obtain ⟨e⟩ := exists_iso_single M'' (a + N)
      have := e₂ (a + N) le_rfl
      exact P.prop_of_iso (((singleFunctor C (a + N)).mapIso
        (asIso ((homologyFunctor C (a + N)).map g))) ≪≫ e.symm) (h _)

/-- **Dévissage for objects with finitely many homology objects.** Let `P` be a class of objects of
the derived category of an abelian category that is closed under isomorphisms, contains the zero
objects, and contains the second object of every distinguished triangle whose first and third
objects it contains. Let `M` be an object with only finitely many nonzero homology objects. If `P`
contains every homology object `Hⁿ M` placed in degree `n`, then `P` contains `M`. -/
theorem prop_of_finite (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
    (hzero : ∀ X, IsZero X → P X)
    (hext : ∀ T ∈ distTriang (DerivedCategory C), P T.obj₁ → P T.obj₃ → P T.obj₂)
    (M : DerivedCategory C) (hM : {n : ℤ | ¬ IsZero ((homologyFunctor C n).obj M)}.Finite)
    (h : ∀ n, P ((singleFunctor C n).obj ((homologyFunctor C n).obj M))) : P M := by
  obtain ⟨a, ha⟩ := hM.bddBelow
  obtain ⟨b, hb⟩ := hM.bddAbove
  refine prop_of_isGE_of_isLE P hzero hext a (b - a + 1).toNat M ?_ ?_ h
  · rw [isGE_iff]
    intro i hi
    by_contra h1
    exact absurd (ha h1) (by omega)
  · rw [isLE_iff]
    intro i hi
    by_contra h1
    have h2 := hb h1
    have h3 := ha h1
    omega

end MathlibExt.BoundedDevissage
