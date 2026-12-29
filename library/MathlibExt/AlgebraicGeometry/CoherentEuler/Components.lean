/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Mix
public import MathlibExt.AlgebraicGeometry.CoherentEuler.Multiplicity
public import MathlibExt.AlgebraicGeometry.SchemeComponentIntersectionModels

/-!
# Additivity over the irreducible components

* `mix_structureModule`: on a proper scheme of pure dimension `d` over a field, the mixed difference
  of the structure sheaf in `d` line bundles is the sum over the irreducible components of the
  length of the local ring at the generic point times the mixed difference of the structure sheaf
  of the reduced component.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian CategoryTheory.MonoidalCategory

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries SchemeComponentIntersectionModels RelativeDeterminantPairings

variable {X : Scheme.{0}}

/-! ### Components -/

section Components

variable {C : Component X} (T : ReducedComponent X C)

-- The generic point of a component, as a point of the scheme.
private def compPt : X := T.inclusion T.genericPoint

private theorem closure_compPt : closure {compPt T} = C.val := by
  have h := T.inclusion.isClosedEmbedding.closure_image_eq {T.genericPoint}
  rw [T.generic, Set.image_singleton, Set.image_univ, T.image] at h
  exact h

-- The structure sheaf of a component, as a sheaf on the scheme.
def compSheaf : X.Modules := (Scheme.Modules.pushforward T.inclusion).obj (structureModule T.scheme)

-- The multiplicity at a component of the structure sheaf of an integral closed subscheme.
private theorem mult_integral {V : X.Opens} (hV : IsAffineOpen V) (hη : compPt T ∈ V)
    {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z] (h : Set.range i ≠ C.val) :
    mult (⟨compPt T, hη⟩ : V) ((Scheme.Modules.pushforward i).obj (structureModule Z)) = 0 := by
  have hR : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
  refine mult_eq_zero hV _ (isCoh_structureModule.pushforward i).isQC hR
    (suppIn_pushforward_structureModule i) fun hmem ↦ h ?_
  have hsub : C.val ⊆ Set.range i := by
    rw [← closure_compPt T]
    exact closure_minimal (Set.singleton_subset_iff.2 hmem) hR
  exact subset_antisymm (C.2.2 (isIrreducible_range i) hsub) hsub

end Components

/-! ### Decomposition of an additive function -/

-- Additivity over the components. An additive function of coherent sheaves which vanishes on
-- the structure sheaves of the integral closed subschemes that are not components is the sum over
-- the components of the multiplicities times its values on the reduced components.
private theorem eq_sum_components [IsLocallyNoetherian X] [CompactSpace X] (hX : AffInf X)
    (S : ComponentSources X) (φ : X.Modules → ℤ) (iso : ∀ {F G : X.Modules}, (F ≅ G) → φ F = φ G)
    (zero : ∀ F : X.Modules, IsZero F → φ F = 0)
    (add : ∀ S : ShortComplex X.Modules, S.ShortExact → IsCoh S.X₁ → IsCoh S.X₂ → IsCoh S.X₃ →
      φ S.X₂ = φ S.X₁ + φ S.X₃)
    (small : ∀ (Z : Scheme.{0}) (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z],
      Set.range i ∉ irreducibleComponents X →
        φ ((Scheme.Modules.pushforward i).obj (structureModule Z)) = 0) :
    letI := S.finite
    φ (structureModule X) =
      ∑ C : Component X, ((componentLength (S.frame C)).toNat : ℤ) * φ (compSheaf (S.frame C)) := by
  let _ := S.finite
  have hV (C : Component X) : ∃ V : X.Opens, IsAffineOpen V ∧ compPt (S.frame C) ∈ V := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (compPt (S.frame C))) isOpen_univ
    exact ⟨V, hV, hxV⟩
  choose V hV hη using hV
  let m (C : Component X) (F : X.Modules) : ℕ∞ := mult (⟨compPt (S.frame C), hη C⟩ : V C) F
  have hm (C : Component X) {F : X.Modules} (hF : IsCoh F) : m C F ≠ ⊤ :=
    mult_ne_top (hV C) _ hF (S.lengthFinite C)
  let ψ (F : X.Modules) : ℤ := ∑ C : Component X, ((m C F).toNat : ℤ) * φ (compSheaf (S.frame C))
  have hψ (S' : ShortComplex X.Modules) (hS : S'.ShortExact) (h₁ : IsCoh S'.X₁)
      (h₃ : IsCoh S'.X₃) : ψ S'.X₂ = ψ S'.X₁ + ψ S'.X₃ := by
    simp only [ψ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have h : m C S'.X₂ = m C S'.X₁ + m C S'.X₃ := mult_add (hV C) _ hS h₁.isQC
    rw [h, ENat.toNat_add (hm C h₁) (hm C h₃)]
    push_cast
    ring
  have key : φ (structureModule X) = ψ (structureModule X) := by
    refine coherent_devissage hX Set.univ (fun F ↦ φ F = ψ F) (fun {F G} e h ↦ ?_)
      (fun S' hS h₁ h₂ h₃ _ e₁ e₃ ↦ ?_) (fun S' hS h₁ h₂ h₃ _ e₂ e₃ ↦ ?_)
      (fun Z i _ _ _ _ ↦ ?_) (fun F hF ↦ ?_) isClosed_univ isCoh_structureModule (suppIn_univ _)
    · have h₁ : ψ F = ψ G := Finset.sum_congr rfl fun C _ ↦ by
        rw [show m C F = m C G from mult_congr _ e]
      rw [← iso e, ← h₁, h]
    · rw [add S' hS h₁ h₂ h₃, hψ S' hS h₁ h₃, e₁, e₃]
    · have h := add S' hS h₁ h₂ h₃
      rw [e₂, e₃, hψ S' hS h₁ h₃] at h
      exact (add_right_cancel h).symm
    · by_cases hR : Set.range i ∈ irreducibleComponents X
      · let C₀ : Component X := ⟨Set.range i, hR⟩
        have h₁ : φ ((Scheme.Modules.pushforward i).obj (structureModule Z)) =
            φ (compSheaf (S.frame C₀)) :=
          iso (pushIso i (S.frame C₀).inclusion (S.frame C₀).image.symm)
        have h₂ : m C₀ ((Scheme.Modules.pushforward i).obj (structureModule Z)) = 1 :=
          mult_closure (hV C₀) _ i (closure_compPt (S.frame C₀)).symm
        have h₃ : ψ ((Scheme.Modules.pushforward i).obj (structureModule Z)) =
            φ (compSheaf (S.frame C₀)) := by
          refine (Finset.sum_eq_single C₀ (fun C _ hC ↦ ?_)
            fun h ↦ (h (Finset.mem_univ _)).elim).trans ?_
          · have h₄ : m C ((Scheme.Modules.pushforward i).obj (structureModule Z)) = 0 :=
              mult_integral (S.frame C) (hV C) (hη C) i fun h ↦ hC (Subtype.ext h.symm)
            rw [h₄, ENat.toNat_zero, Nat.cast_zero, zero_mul]
          · rw [h₂, ENat.toNat_one, Nat.cast_one, one_mul]
        rw [h₁, h₃]
      · rw [small Z i hR]
        refine (Finset.sum_eq_zero fun C _ ↦ ?_).symm
        have h₄ : m C ((Scheme.Modules.pushforward i).obj (structureModule Z)) = 0 :=
          mult_integral (S.frame C) (hV C) (hη C) i fun h ↦ hR (h ▸ C.2)
        rw [h₄, ENat.toNat_zero, Nat.cast_zero, zero_mul]
    · rw [zero F hF]
      refine (Finset.sum_eq_zero fun C _ ↦ ?_).symm
      have h₄ : m C F = 0 := mult_eq_zero (hV C) _ (IsQC.of_zero hF) isClosed_empty
        (fun U _ ↦ subsingleton_of_isZero hF U) (Set.notMem_empty _)
      rw [h₄, ENat.toNat_zero, Nat.cast_zero, zero_mul]
  rw [key]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have h : m C (structureModule X) = componentLength (S.frame C) := mult_structureModule _
  rw [h]

/-! ### Pure dimension -/

-- The irreducible components of a scheme of pure dimension over a field have this dimension.
private theorem dim_component {K : Type} [Field K] (f : X ⟶ Spec (.of K)) {d : ℕ}
    (hd : IsPureRelativeDimension f d) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    topologicalKrullDim C = d := by
  let y : Spec (.of K) := default
  have hy (x : X) : f x = y := Subsingleton.elim _ _
  have hs : Function.Surjective (f.fiberι y) := by
    rw [← Set.range_eq_univ, f.range_fiberι y]
    exact Set.eq_univ_of_forall hy
  let e : f.fiber y ≃ₜ X := (f.fiberι y).isEmbedding.toHomeomorphOfSurjective hs
  have hC' : e.symm '' C ∈ irreducibleComponents (f.fiber y) := by
    refine ⟨hC.1.image _ e.symm.continuous.continuousOn, fun Z hZ hle ↦ ?_⟩
    have h₁ := hC.2 (hZ.image e e.continuous.continuousOn) fun x hx ↦
      ⟨e.symm x, hle ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
    exact fun z hz ↦ ⟨e z, h₁ ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩
  rw [← hd y _ hC']
  exact (e.symm.image C).isHomeomorph.topologicalKrullDim_eq

/-- **The mixed difference is additive over the components.** Let `f : X ⟶ Spec K` be a proper
morphism of schemes of pure relative dimension `d` with `K` a field, and `L₁, …, L_d` line bundles
on `X`. Let `S` be component data for `X`: `X` has finitely many irreducible components, each is
given as the underlying set of an integral closed subscheme, and the local rings of `X` at their
generic points have finite length. Then the mixed difference (`mix`) in `L₁, …, L_d` of the
structure sheaf of `X` is the sum over the components of the length of the local ring of `X` at the
generic point of the component times the mixed difference of the direct image of the structure sheaf
of the component. -/
theorem mix_structureModule {K : Type} [Field K] (f : X ⟶ Spec (.of K)) [IsProper f] (d : ℕ)
    (hd : IsPureRelativeDimension f d) (L : Fin d → X.Modules) (hL : ∀ j, IsLineBundle (L j))
    (S : ComponentSources X) :
    letI := S.finite
    mix f d L (structureModule X) = ∑ C : Component X,
      ((componentLength (S.frame C)).toNat : ℤ) * mix f d L (compSheaf (S.frame C)) := by
  have := isSeparated_of_isProper f
  have := isLocallyNoetherian_of_locallyOfFiniteType f
  have := compactSpace_of_quasiCompact f
  refine eq_sum_components affInf_of_isSeparated S (mix f d L) (mix_congr f d L)
    (fun F hF ↦ mix_of_isZero f d L hF) (mix_add f d L hL) fun Z i _ _ hR ↦ ?_
  have hcl : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
  refine mix_eq_zero f d L hL (isCoh_structureModule.pushforward i) hcl
    (suppIn_pushforward_structureModule i) ?_
  obtain ⟨C, hC, hle⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (isIrreducible_range i)
  have h₁ := hC.1.topologicalKrullDim_add_one_le_of_isClosed_of_ne hcl hle fun h ↦ hR (h ▸ hC)
  rw [dim_component f hd hC] at h₁
  by_contra h
  have h₂ : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ (d : ℕ) := by
    push_cast
    exact (add_le_add_left (not_lt.1 h) 1).trans h₁
  exact absurd (by exact_mod_cast h₂ : d + 1 ≤ d) (Nat.not_succ_le_self d)

end MathlibExt.AlgebraicGeometry.ModulesCohomology
