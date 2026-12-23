/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import MathlibExt.CategoryTheory.Abelian.RightDerived.UpperAmplitude

/-!
# Quasi-isomorphisms and cochains with values in K-injective complexes

Let `φ : K ⟶ L` be a map of cochain complexes. A cocycle on the mapping cone of `φ` with values
in `J` consists of a cochain `β` on `L` with `δ β = 0` and a cochain `α` on `K` with
`δ α = φ ≫ β`; it is a coboundary when `β = δ β'` and `φ ≫ β' - α = δ α'` for some `β'`
and `α'`. If `φ` is a quasi-isomorphism and `J` is K-injective, every such cocycle is a
coboundary. Conversely, in a Grothendieck abelian category, `φ` is a quasi-isomorphism as soon as
this holds in degree zero for every K-injective `J`.
-/

public section

open CategoryTheory Limits CochainComplex.HomComplex

universe w v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {K L : CochainComplex C ℤ} (φ : K ⟶ L)

/-- Cocycles on the mapping cone of a quasi-isomorphism of complexes in an abelian category with
values in a K-injective complex are coboundaries. -/
theorem exists_δ_eq_of_isKInjective [QuasiIso φ] (J : CochainComplex C ℤ) [J.IsKInjective]
    {l m n : ℤ} (hl : l + 1 = m) (hm : m + 1 = n) (β : Cochain L J n) (α : Cochain K J m)
    (hβ : δ n (n + 1) β = 0)
    (hα : δ m n α = (Cochain.ofHom φ).comp β (zero_add n)) :
    ∃ (β' : Cochain L J m) (α' : Cochain K J l), δ m n β' = β ∧
      δ l m α' = (Cochain.ofHom φ).comp β' (zero_add m) - α := by
  let z : Cocycle (mappingCone φ) J n :=
    mappingCone.descCocycle φ (n.negOnePow • α) (Cocycle.mk β _ rfl hβ) hm (by
      rw [δ_units_smul, hα, Cocycle.mk_coe])
  obtain ⟨y, hy⟩ := IsKInjective.eq_δ_of_cocycle z
    ((CategoryTheory.Functor.quasiIso_iff_mappingCone_acyclic φ).1 inferInstance) m hm
  refine ⟨(Cochain.ofHom (mappingCone.inr φ)).comp y (zero_add m),
    m.negOnePow • (mappingCone.inl φ).comp y (by omega), ?_, ?_⟩
  · rw [δ_ofHom_comp, hy]
    exact mappingCone.inr_descCochain φ _ _ hm
  · rw [δ_units_smul, δ_comp _ _ _ 0 n m hl (by omega) hm, hy, mappingCone.δ_inl,
      Cochain.ofHom_comp, Cochain.comp_assoc_of_first_is_zero_cochain, smul_add, smul_smul,
      Int.units_mul_self, one_smul]
    have := mappingCone.inl_descCochain φ (n.negOnePow • α) β hm
    rw [show (mappingCone.inl φ).comp z.1 _ = n.negOnePow • α from this, smul_smul, ← hm,
      Int.negOnePow_succ, mul_neg, Int.units_mul_self, Units.neg_smul, one_smul]
    abel

/-- Let `φ` be a map of cochain complexes in a Grothendieck abelian category. If every cocycle of
degree zero on the mapping cone of `φ` with values in a K-injective complex is a coboundary, then
`φ` is a quasi-isomorphism. -/
theorem quasiIso_of_forall_isKInjective [IsGrothendieckAbelian.{w} C]
    (h : ∀ (J : CochainComplex C ℤ) [J.IsKInjective] (β : Cochain L J 0) (α : Cochain K J (-1)),
      δ 0 1 β = 0 → δ (-1) 0 α = (Cochain.ofHom φ).comp β (zero_add 0) →
      ∃ (β' : Cochain L J (-1)) (α' : Cochain K J (-2)), δ (-1) 0 β' = β ∧
        δ (-2) (-1) α' = (Cochain.ofHom φ).comp β' (zero_add (-1)) - α) : QuasiIso φ := by
  obtain ⟨J, i, hJ, hi⟩ := exists_quasiIso_isKInjective_of_isGrothendieckAbelian C (mappingCone φ)
  obtain ⟨β', α', hβ', hα'⟩ := h J (Cochain.ofHom (mappingCone.inr φ ≫ i))
    ((mappingCone.inl φ).comp (Cochain.ofHom i) (add_zero _)) (by simp) (by simp)
  have hz : Cochain.ofHom i = δ (-1) 0 (mappingCone.descCochain φ (-α') β' (by omega)) +
      Cochain.ofHom 0 := by
    rw [Cochain.ofHom_zero, add_zero, mappingCone.δ_descCochain φ _ _ _ 0 (by omega), hβ', δ_neg,
      hα', Int.negOnePow_zero, one_smul, mappingCone.ext_cochain_from_iff φ (-1) 0 (by omega)]
    simp
  rw [CategoryTheory.Functor.quasiIso_iff_mappingCone_acyclic]
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have h₀ := ((Cochain.equivHomotopy i 0).symm ⟨_, hz⟩).homologyMap_eq n
  rw [HomologicalComplex.homologyMap_zero] at h₀
  exact (IsZero.iff_id_eq_zero _).2 (by
    rw [← cancel_mono (HomologicalComplex.homologyMap i n), h₀, comp_zero, comp_zero])

end CochainComplex
