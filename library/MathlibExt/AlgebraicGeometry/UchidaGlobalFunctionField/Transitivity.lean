/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import MathlibExt.RingTheory.Valuation.GaloisConjugacy

/-!
# Conjugacy of valuation subrings in an infinite Galois extension

In a (possibly infinite) Galois extension `K'/E`, two valuation subrings of `K'` lying over the
same discrete valuation subring of `E` are conjugate under `Gal(K'/E)`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open scoped Pointwise

-- Two valuation subrings of a Galois extension of `E` with the same restriction to `E`, a discrete
-- valuation ring, are conjugate over `E`.
theorem exists_smul_eq_of_comap_eq {E K' : Type*} [Field E] [Field K'] [Algebra E K']
    [IsGalois E K'] (A A' : ValuationSubring K')
    [IsDiscreteValuationRing (A.comap (algebraMap E K'))]
    (h : A.comap (algebraMap E K') = A'.comap (algebraMap E K')) :
    ∃ g : Gal(K'/E), g • A = A' := by
  classical
  let T : FiniteGaloisIntermediateField E K' → Set Gal(K'/E) := fun N =>
    {g | ∀ x : N.toIntermediateField, (x : K') ∈ A' ↔ g⁻¹ (x : K') ∈ A}
  have hres : ∀ (N : FiniteGaloisIntermediateField E K') (g : Gal(K'/E))
      (x : N.toIntermediateField),
      ((AlgEquiv.restrictNormalHom (F := E) (K₁ := K') N.toIntermediateField g x :
        N.toIntermediateField) : K') = g x :=
    fun N g x => AlgEquiv.restrictNormal_commutes g N.toIntermediateField x
  have hT_closed : ∀ N, IsClosed (T N) := by
    intro N
    have hpre : T N = (AlgEquiv.restrictNormalHom (F := E) (K₁ := K') N.toIntermediateField) ⁻¹'
        {τ | ∀ x : N.toIntermediateField,
          (x : K') ∈ A' ↔ ((τ⁻¹ x : N.toIntermediateField) : K') ∈ A} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, ← map_inv, hres]
    rw [hpre]
    exact (isClosed_discrete _).preimage (InfiniteGalois.restrictNormalHom_continuous _)
  have hT_ne : ∀ N, (T N).Nonempty := by
    intro N
    let V := A.comap (algebraMap E K')
    let B : ValuationSubring N.toIntermediateField := A.comap (algebraMap N.toIntermediateField K')
    let B' : ValuationSubring N.toIntermediateField :=
      A'.comap (algebraMap N.toIntermediateField K')
    have hB : ∀ x : E, algebraMap E N.toIntermediateField x ∈ B ↔ x ∈ V := by
      intro x
      simp only [B, V, ValuationSubring.mem_comap]
      rfl
    have hB' : ∀ x : E, algebraMap E N.toIntermediateField x ∈ B' ↔ x ∈ V := by
      intro x
      simp only [B', V, h, ValuationSubring.mem_comap]
      rfl
    obtain ⟨σ, hσ⟩ := ValuationSubring.exists_algEquiv_comap_eq_of_isGalois V B B' hB hB'
    refine ⟨σ.symm.liftNormal K', fun x => ?_⟩
    have hg : (σ.symm.liftNormal K')⁻¹ (x : K') = ((σ x : N.toIntermediateField) : K') := by
      apply (σ.symm.liftNormal K').injective
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      have := AlgEquiv.liftNormal_commutes σ.symm K' (σ x)
      rw [AlgEquiv.symm_apply_apply] at this
      exact this.symm
    rw [hg]
    have hx : x ∈ B' ↔ σ x ∈ B := by rw [hσ]; rfl
    simp only [B, B', ValuationSubring.mem_comap] at hx
    exact hx
  have hdir : Directed (· ⊇ ·) T := by
    intro N₁ N₂
    refine ⟨N₁ ⊔ N₂, fun g hg x => ?_, fun g hg x => ?_⟩
    · exact hg ⟨x, (le_sup_left : N₁ ≤ N₁ ⊔ N₂) x.2⟩
    · exact hg ⟨x, (le_sup_right : N₂ ≤ N₁ ⊔ N₂) x.2⟩
  have : Nonempty (FiniteGaloisIntermediateField E K') :=
    ⟨FiniteGaloisIntermediateField.adjoin E (∅ : Set K')⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hdir hT_ne
    (fun N => (hT_closed N).isCompact) hT_closed
  refine ⟨g, ?_⟩
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  have hxN : x ∈ (FiniteGaloisIntermediateField.adjoin E ({x} : Set K')).toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin E ({x} : Set K') (Set.mem_singleton x)
  exact ((Set.mem_iInter.mp hg _) ⟨x, hxN⟩).symm

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
