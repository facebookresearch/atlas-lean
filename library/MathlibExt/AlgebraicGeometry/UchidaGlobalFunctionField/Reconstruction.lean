/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.Topology.Homeomorph.Defs
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.DecompositionDeterminesPrime
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.InertiaCorrespondence
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Henselian
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.ReconstructionSteps

/-!
# Existence in Uchida's theorem

Let `K₁` and `K₂` be global function fields with separable closures `K₁'` and `K₂'`. A topological
isomorphism `ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)` maps the decomposition group of every nontrivial
valuation subring of `K₁'` onto that of exactly one nontrivial valuation subring of `K₂'`, and maps
the inertia groups of matched valuation subrings onto each other. It is induced by a ring
isomorphism `σ : K₂' ≃+* K₁'`, in the sense that `σ (ϕ g y) = g (σ y)`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open scoped Pointwise

-- Decomposition groups go into decomposition groups. A topological isomorphism `ϕ` of the
-- absolute Galois groups of two global function fields maps the decomposition group of every
-- nontrivial valuation subring of `K₁'` into the decomposition group of some nontrivial valuation
-- subring of `K₂'`.
private theorem exists_decompositionSubgroup_map_le
    {F₁ F₂ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
    (he : IsHomeomorph ϕ) (A : ValuationSubring K₁') (hA : A ≠ ⊤) :
    ∃ B : ValuationSubring K₂', B ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom ≤ B.decompositionSubgroup K₂ :=
  exists_decompositionSubgroup_map_le_of_localGlobal (F₁ := F₁) (F₂ := F₂) ϕ he A hA

-- Decomposition groups go to decomposition groups. A topological isomorphism `ϕ` of the
-- absolute Galois groups of two global function fields maps the decomposition group of every
-- nontrivial valuation subring of `K₁'` onto the decomposition group of some nontrivial valuation
-- subring of `K₂'`.
private theorem exists_decompositionSubgroup_map_eq
    {F₁ F₂ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
    (he : IsHomeomorph ϕ) (A : ValuationSubring K₁') (hA : A ≠ ⊤) :
    ∃ B : ValuationSubring K₂', B ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ := by
  obtain ⟨B, hB, h₁⟩ := exists_decompositionSubgroup_map_le (F₁ := F₁) (F₂ := F₂) ϕ he A hA
  have he' : IsHomeomorph ϕ.symm := by
    set h := he.homeomorph ϕ
    have hfun : (⇑h.symm : Gal(K₂'/K₂) → Gal(K₁'/K₁)) = ⇑ϕ.symm := by
      funext x
      apply ϕ.injective
      rw [MulEquiv.apply_symm_apply]
      exact h.apply_symm_apply x
    rw [← hfun]
    exact h.symm.isHomeomorph
  obtain ⟨A', hA', h₂⟩ :=
    exists_decompositionSubgroup_map_le (F₁ := F₂) (F₂ := F₁) ϕ.symm he' B hB
  have hAA' : A = A' := by
    refine eq_of_decompositionSubgroup_le (F := F₁) (K := K₁) A A' hA hA' fun g hg => ?_
    have h3 : ϕ g ∈ B.decompositionSubgroup K₂ := h₁ (Subgroup.mem_map_of_mem _ hg)
    have h4 := h₂ (Subgroup.mem_map_of_mem ϕ.symm.toMonoidHom h3)
    simpa using h4
  subst hAA'
  refine ⟨B, hB, le_antisymm h₁ fun h hh => ?_⟩
  refine Subgroup.mem_map.mpr ⟨ϕ.symm h, h₂ (Subgroup.mem_map_of_mem _ hh), by simp⟩

-- Local correspondence. A topological isomorphism `ϕ` of the absolute Galois groups of two
-- global function fields maps the decomposition group of every nontrivial valuation subring of
-- `K₁'` onto the decomposition group of exactly one nontrivial valuation subring of `K₂'`.
private theorem existsUnique_decompositionSubgroup_map_eq
    {F₁ F₂ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
    (he : IsHomeomorph ϕ) (A : ValuationSubring K₁') (hA : A ≠ ⊤) :
    ∃! B : ValuationSubring K₂', B ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ := by
  obtain ⟨B, hB, hAB⟩ := exists_decompositionSubgroup_map_eq (F₁ := F₁) (F₂ := F₂) ϕ he A hA
  exact ⟨B, ⟨hB, hAB⟩, fun B' ⟨hB', hAB'⟩ =>
    eq_of_decompositionSubgroup_le (F := F₂) (K := K₂) B' B hB' hB (hAB'.symm.trans hAB).le⟩

-- Inertia correspondence. If a topological isomorphism `ϕ` of the absolute Galois groups of two
-- global function fields maps the decomposition group of a nontrivial valuation subring `A` of
-- `K₁'` onto that of a nontrivial valuation subring `B` of `K₂'`, it maps the inertia group of `A`
-- onto that of `B`.
private theorem inertiaSubgroup_map_eq
    {F₁ F₂ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ)
    (A : ValuationSubring K₁') (B : ValuationSubring K₂') (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hAB : (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂) :
    (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂ := by
  have hs : ringChar F₁ * ringChar F₂ ≠ 0 :=
    mul_ne_zero (CharP.char_is_prime F₁ _).ne_zero (CharP.char_is_prime F₂ _).ne_zero
  have he' : IsHomeomorph ϕ.symm := by
    set h := he.homeomorph ϕ
    have hfun : (⇑h.symm : Gal(K₂'/K₂) → Gal(K₁'/K₁)) = ⇑ϕ.symm := by
      funext x
      apply ϕ.injective
      rw [MulEquiv.apply_symm_apply]
      exact h.apply_symm_apply x
    rw [← hfun]
    exact h.symm.isHomeomorph
  have h₁ : IsNormalProPowCommutator (ringChar F₁ * ringChar F₂) (B.decompositionSubgroup K₂)
      ((A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom) := by
    rw [← hAB]
    exact (isNormalProPowCommutator_inertiaSubgroupIn (F := F₁) A hA
      (dvd_mul_right _ _)).map ϕ he
  have hBA : (B.decompositionSubgroup K₂).map ϕ.symm.toMonoidHom = A.decompositionSubgroup K₁ := by
    rw [← hAB, Subgroup.map_map]
    convert Subgroup.map_id _
    ext g
    simp
  have h₂ : IsNormalProPowCommutator (ringChar F₁ * ringChar F₂) (A.decompositionSubgroup K₁)
      ((B.inertiaSubgroupIn K₂).map ϕ.symm.toMonoidHom) := by
    rw [← hBA]
    exact (isNormalProPowCommutator_inertiaSubgroupIn (F := F₂) B hB
      (dvd_mul_left _ _)).map ϕ.symm he'
  have le₁ := le_inertiaSubgroupIn_of_isNormalProPowCommutator (F := F₂) B hB hs h₁
  have le₂ := le_inertiaSubgroupIn_of_isNormalProPowCommutator (F := F₁) A hA hs h₂
  refine le_antisymm le₁ fun h hh => ?_
  exact Subgroup.mem_map.mpr ⟨ϕ.symm h, le₂ (Subgroup.mem_map_of_mem _ hh), by simp⟩

-- Reconstruction from the local correspondence. A topological isomorphism `ϕ` of the absolute
-- Galois groups of two global function fields that matches decomposition groups and inertia groups
-- of nontrivial valuation subrings is induced by a ring isomorphism `σ : K₂' ≃+* K₁'`, in the sense
-- that `σ (ϕ g y) = g (σ y)`.
private theorem exists_equivariant_of_local_correspondence
    {F₁ F₂ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂))
    (he : IsHomeomorph ϕ)
    (hD : ∀ A : ValuationSubring K₁', A ≠ ⊤ → ∃! B : ValuationSubring K₂', B ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hD' : ∀ B : ValuationSubring K₂', B ≠ ⊤ → ∃ A : ValuationSubring K₁', A ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hI : ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
      (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂) :
    ∃ σ : K₂' ≃+* K₁', ∀ (g : Gal(K₁'/K₁)) (y : K₂'), σ (ϕ g y) = g (σ y) := by
  have hDe : ∀ A : ValuationSubring K₁', A ≠ ⊤ → ∃ B : ValuationSubring K₂', B ≠ ⊤ ∧
      (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ :=
    fun A hA => (hD A hA).exists
  have hp := Internal.ringChar_eq_of_local_correspondence (F₁ := F₁) (F₂ := F₂) ϕ he hDe hI
  exact Internal.exists_equivariant_of_cyclotomic (F₁ := F₁) (F₂ := F₂) ϕ he hDe hD' hI hp
    (fun hm₁ hm₂ _ _ hζ hζ' g _ hk =>
      Internal.pow_eq_of_local_correspondence (F₁ := F₁) (F₂ := F₂) ϕ he hDe hI hm₁ hm₂ hζ hζ'
        g hk)

-- Existence. A topological isomorphism `ϕ` of the absolute Galois groups of two global function
-- fields is induced by some ring isomorphism `σ : K₂' ≃+* K₁'`, in the sense that
-- `σ (ϕ g y) = g (σ y)`.
theorem exists_equivariant_ringEquiv
    {F₁ F₂ K₁ K₂ K₁' K₂' : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁'] [IsSepClosure K₂ K₂']
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ) :
    ∃ σ : K₂' ≃+* K₁', ∀ (g : Gal(K₁'/K₁)) (y : K₂'), σ (ϕ g y) = g (σ y) :=
  exists_equivariant_of_local_correspondence (F₁ := F₁) (F₂ := F₂) ϕ he
    (fun A hA => existsUnique_decompositionSubgroup_map_eq (F₁ := F₁) (F₂ := F₂) ϕ he A hA)
    (fun B hB => by
      obtain ⟨A, ⟨hA, hBA⟩, -⟩ := existsUnique_decompositionSubgroup_map_eq (F₁ := F₂)
        (F₂ := F₁) ϕ.symm
        (ϕ.toEquiv.symm.isHomeomorph_iff.mpr (ϕ.toEquiv.isHomeomorph_iff.mp he).symm) B hB
      refine ⟨A, hA, ?_⟩
      rw [← hBA, Subgroup.map_map]
      convert Subgroup.map_id _
      ext g
      simp)
    (fun A B hA hB hAB => inertiaSubgroup_map_eq (F₁ := F₁) (F₂ := F₂) ϕ he A B hA hB hAB)

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
