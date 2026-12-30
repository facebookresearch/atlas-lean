/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.FlasqueAcyclic
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.VectorBundleOfSections

@[expose] public noncomputable section

/-!
# Frames in short exact sequences of sheaves
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentClosure MathlibExt.AlgebraicGeometry.AffineVanishing

universe u

-- On an affine open set, if the first term of a short exact sequence is quasi-coherent, finite
-- bases of the sections of the outer terms give a finite basis of the sections of the middle term
-- that starts with the images of the basis of the first term.
theorem exists_basis_of_shortExact {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₁ : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) S.X₁)
    {W : X.Opens} (hW : IsAffineOpen W) {a b : ℕ}
    (α : Module.Basis (Fin a) Γ(X, W) Γ(S.X₁, W)) (β : Module.Basis (Fin b) Γ(X, W) Γ(S.X₃, W)) :
    ∃ B : Module.Basis (Fin (a + b)) Γ(X, W) Γ(S.X₂, W),
      ∀ i, B (Fin.castAdd b i) = S.f.app W (α i) := by
  have hsurj : Function.Surjective (S.g.app W) :=
    SectionExt.surjective_of_van hS (acy_of_isAffineOpen _ h₁ hW 1 le_rfl)
  have hinj : Function.Injective (S.f.app W) := by
    have := hS.mono_f
    exact SectionExt.injective_app_of_mono _ W
  choose ε hε using fun j ↦ hsurj (β j)
  let fW := appLin S.f W
  let gW := appLin S.g W
  have hex : LinearMap.range fW = LinearMap.ker gW := by
    ext m
    constructor
    · rintro ⟨y, rfl⟩
      exact congr($(congrArg (fun φ ↦ Scheme.Modules.Hom.app φ W) S.zero) y)
    · intro hm
      exact Scheme.Modules.exists_app_eq_of_shortExact hS W m hm
  let v : Fin (a + b) → Γ(S.X₂, W) := Fin.append (fun i ↦ fW (α i)) ε
  refine ⟨Module.Basis.mk (v := v) ?_ ?_, fun i ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ i, c (Fin.castAdd b i) • fW (α i) + ∑ j, c (Fin.natAdd a j) • ε j = 0 := by
      rw [← hc, Fin.sum_univ_add]
      simp [v]
    have h1 : ∀ j, c (Fin.natAdd a j) = 0 := by
      have h2 := congrArg gW hc'
      rw [map_add, map_sum, map_sum, map_zero] at h2
      have h3 : ∑ i, c (Fin.castAdd b i) • gW (fW (α i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [show gW (fW (α i)) = 0 from LinearMap.mem_ker.mp (hex ▸ ⟨α i, rfl⟩), smul_zero]
      simp only [map_smul] at h2
      rw [h3, zero_add] at h2
      have h4 : ∑ j, c (Fin.natAdd a j) • β j = 0 := by
        rw [← h2]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← hε j]; rfl
      exact Fintype.linearIndependent_iff.mp β.linearIndependent _ h4
    have h5 : ∀ i, c (Fin.castAdd b i) = 0 := by
      simp only [h1, zero_smul, Finset.sum_const_zero, add_zero] at hc'
      have h6 : fW (∑ i, c (Fin.castAdd b i) • α i) = 0 := by
        rw [map_sum]
        simpa only [map_smul] using hc'
      have h7 : ∑ i, c (Fin.castAdd b i) • α i = 0 := hinj (h6.trans (map_zero fW).symm)
      exact Fintype.linearIndependent_iff.mp α.linearIndependent _ h7
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact h5 i
    · exact h1 j
  · rintro m -
    obtain ⟨c, hc⟩ : ∃ c : Fin b → Γ(X, W), gW m = ∑ j, c j • β j := ⟨β.repr (gW m), by
      rw [β.sum_repr]⟩
    have hker : m - ∑ j, c j • ε j ∈ LinearMap.ker gW := by
      rw [LinearMap.mem_ker, map_sub, map_sum, hc]
      simp only [map_smul]
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← hε j]; rfl
    rw [← hex] at hker
    obtain ⟨y, hy⟩ := hker
    have hm : m = ∑ i, α.repr y i • fW (α i) + ∑ j, c j • ε j := by
      have h8 : fW y = ∑ i, α.repr y i • fW (α i) := by
        conv_lhs => rw [← α.sum_repr y]
        rw [map_sum]
        simp only [map_smul]
      rw [← h8, hy, sub_add_cancel]
    rw [hm]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Fin.castAdd b i, by simp [v]⟩))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Fin.natAdd a j, by simp [v]⟩))
  · rw [Module.Basis.mk_apply]
    simp [v]
    rfl

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
