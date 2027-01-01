/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeModels
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The associated graded of the polynomial cyclic complex

Given a DG algebra over a commutative ring and models for its mixed Hochschild complex,
polynomial cyclic complex and Hodge filtration, we construct the associated-graded comparison.
On the step spanned by `u⁻ⁱ` for `i ≤ j`, projection onto `u⁻ʲ` kills the Connes term. The
kernel of this projection is the preceding step, so the cone of the inclusion maps
quasi-isomorphically to the Hochschild complex shifted by `2j`.

## References

* [D. Kaledin, *Non-commutative Hodge-to-de Rham degeneration via the method of Deligne-Illusie*
  (arXiv:math/0611623v4, (1.17) and Definition 5.1)][KaledinHodgeV4] (not read; unverified).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted

open CategoryTheory Opposite
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels

universe u

variable {k : Type u} [CommRing k] {A : DGAlgebra k} {M : HochschildMixedModel A}
  {C : PolynomialCyclicModel M}

private lemma single_mem_step (r n : ℤ) (i : ℕ) (hi : (i : ℤ) ≤ n) (y : CyclicSummand M r i) :
    includeCoefficient M r i y ∈ hodgeSubmodule M r n := by
  rw [hodgeSubmodule, ite_eq_right (by omega)]
  exact Submodule.mem_iSup_of_mem ⟨i, by omega⟩ ⟨y, rfl⟩

private lemma mem_step_iff {r n : ℤ} {x : CyclicValues M r} :
    x ∈ hodgeSubmodule M r n ↔ ∀ i : ℕ, n < (i : ℤ) → x i = 0 := by
  classical
  constructor
  · intro hx i hi
    change x ∈ LinearMap.ker (DirectSum.component k ℕ (CyclicSummand M r) i)
    suffices h : hodgeSubmodule M r n ≤ LinearMap.ker (DirectSum.component k ℕ _ i) from h hx
    unfold hodgeSubmodule
    split_ifs with hn
    · exact bot_le
    · apply iSup_le
      rintro ⟨a, ha⟩ _ ⟨v, rfl⟩
      simp [LinearMap.mem_ker, includeCoefficient, DirectSum.component.of, show a ≠ i by omega]
  · intro hx
    rw [← DirectSum.sum_support_of x]
    apply Submodule.sum_mem
    intro i hi
    apply single_mem_step r n i
    exact le_of_not_gt fun h => (DFinsupp.mem_support_iff.mp hi) (hx i h)

private lemma component_d_single (r : ℤ) (i j : ℕ) (hi : i ≤ j) (y : CyclicSummand M r i) :
    DirectSum.component k ℕ _ j (cyclicDifferential M r (includeCoefficient M r i y)) =
      M.total.complex.d (r + 2 * (j : ℤ)) (r + 1 + 2 * (j : ℤ))
        (DirectSum.component k ℕ _ j (includeCoefficient M r i y)) := by
  have hB : DirectSum.component k ℕ _ j (connesBlock M r i y) = 0 := by
    cases i with
    | zero => simp [connesBlock]
    | succ i =>
      simp [connesBlock, includeCoefficient, DirectSum.component.of, show i ≠ j by omega]
  simp only [cyclicDifferential, includeCoefficient, DirectSum.toModule_lof, LinearMap.add_apply,
    map_add, hB, add_zero, MathlibExt.Algebra.Homology.DGCyclicHodgeModels.internalBlock,
    LinearMap.comp_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [DirectSum.component.of, hij]

private lemma component_d_step (r : ℤ) (j : ℕ) (x : CyclicValues M r)
    (hx : x ∈ hodgeSubmodule M r j) :
    DirectSum.component k ℕ _ j (cyclicDifferential M r x) =
      M.total.complex.d (r + 2 * (j : ℤ)) (r + 1 + 2 * (j : ℤ)) (x j) := by
  let P := LinearMap.eqLocus ((DirectSum.component k ℕ _ j).comp (cyclicDifferential M r))
    ((M.total.complex.d (r + 2 * (j : ℤ)) (r + 1 + 2 * (j : ℤ))).hom.comp
      (DirectSum.component k ℕ (CyclicSummand M r) j))
  suffices h : hodgeSubmodule M r j ≤ P from h hx
  rw [hodgeSubmodule, ite_eq_right (by omega)]
  apply iSup_le
  rintro ⟨i, hi⟩ _ ⟨y, rfl⟩
  exact component_d_single r i j (by omega) y

variable (H : HodgeFiltrationModel C)

private abbrev entries (p r : ℤ) :
    (H.filtered.filtration.obj (op p)).X r ⟶ ModuleCat.of k (CyclicValues M r) :=
  (H.filtered.filtration.ι.app (op p) ≫ H.baseIso.hom).f r ≫ (C.termIso r).hom

private lemma entries_apply (p r : ℤ) (x : (H.filtered.filtration.obj (op p)).X r) :
    entries H p r x = ((H.stepIso p r).hom x).val :=
  ConcreteCategory.congr_hom (H.inclusion_eq p r) x

private lemma entries_mem (p r : ℤ) (x : (H.filtered.filtration.obj (op p)).X r) :
    entries H p r x ∈ hodgeSubmodule M r (-p) := by
  rw [entries_apply]
  exact ((H.stepIso p r).hom x).property

private lemma entries_injective (p r : ℤ) : Function.Injective (entries H p r) := by
  intro x y hxy
  apply (H.stepIso p r).toLinearEquiv.injective
  apply Subtype.ext
  exact (entries_apply H p r x).symm.trans (hxy.trans (entries_apply H p r y))

private lemma entries_surjOn (p r : ℤ) (y : CyclicValues M r) (hy : y ∈ hodgeSubmodule M r (-p)) :
    ∃ x, entries H p r x = y := by
  obtain ⟨x, hx⟩ := (H.stepIso p r).toLinearEquiv.surjective ⟨y, hy⟩
  exact ⟨x, (entries_apply H p r x).trans (congrArg Subtype.val hx)⟩

private lemma entries_d (p r : ℤ) :
    (H.filtered.filtration.obj (op p)).d r (r + 1) ≫ entries H p (r + 1) =
      entries H p r ≫ ModuleCat.ofHom (cyclicDifferential M r) := by
  unfold entries
  rw [← Category.assoc, ← HomologicalComplex.Hom.comm, Category.assoc, C.differential_eq,
    Category.assoc]

private lemma entries_inclusion (j : ℕ) (r : ℤ) :
    (consecutiveInclusion H j).f r ≫ entries H (-(j : ℤ)) r =
      entries H (-(j : ℤ) + 1) r := by
  have h : consecutiveInclusion H j ≫ H.filtered.filtration.ι.app (op (-(j : ℤ))) =
      H.filtered.filtration.ι.app (op (-(j : ℤ) + 1)) := by
    simpa [consecutiveInclusion] using H.filtered.filtration.ι.naturality
      (homOfLE (show -(j : ℤ) ≤ -(j : ℤ) + 1 by omega)).op
  simp only [entries, HomologicalComplex.comp_f, ← Category.assoc]
  rw [← HomologicalComplex.comp_f, h]

private def topProjection (j : ℕ) : H.filtered.filtration.obj (op (-(j : ℤ))) ⟶
    M.total.complex⟦2 * (j : ℤ)⟧ where
  f r := coefficientProjection H j r
  comm' r s hrs := by
    obtain rfl : r + 1 = s := hrs
    rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_two_mul, one_smul]
    ext x
    change M.total.complex.d _ _ ((entries H (-(j : ℤ)) r x) j) =
      (entries H (-(j : ℤ)) (r + 1) ((H.filtered.filtration.obj _).d r (r + 1) x)) j
    rw [show entries H (-(j : ℤ)) (r + 1) ((H.filtered.filtration.obj _).d r (r + 1) x) =
      cyclicDifferential M r (entries H (-(j : ℤ)) r x) from
        ConcreteCategory.congr_hom (entries_d H _ r) x]
    apply (component_d_step r j _ _).symm
    simpa only [neg_neg] using entries_mem H (-(j : ℤ)) r x

private lemma inclusion_apply (j : ℕ) (r : ℤ)
    (x : (H.filtered.filtration.obj (op (-(j : ℤ) + 1))).X r) :
    entries H (-(j : ℤ)) r ((consecutiveInclusion H j).f r x) =
      entries H (-(j : ℤ) + 1) r x :=
  ConcreteCategory.congr_hom (entries_inclusion H j r) x

private def coefficientSequence (j : ℕ) :=
  ShortComplex.mk (consecutiveInclusion H j) (topProjection H j) (by
    ext r x
    change (entries H (-(j : ℤ)) r ((consecutiveInclusion H j).f r x)) j = 0
    rw [inclusion_apply]
    exact mem_step_iff.mp (entries_mem H _ r x) j (by omega))

private lemma coefficientSequence_shortExact (j : ℕ) : (coefficientSequence H j).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro r
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change (entries H (-(j : ℤ)) r x) j = 0 at hx
    obtain ⟨y, hy⟩ := entries_surjOn H (-(j : ℤ) + 1) r (entries H (-(j : ℤ)) r x) (by
      apply mem_step_iff.mpr
      intro i hi
      obtain rfl | hne := eq_or_ne i j
      · exact hx
      · exact mem_step_iff.mp (entries_mem H _ r x) i (by omega))
    exact ⟨y, entries_injective H (-(j : ℤ)) r ((inclusion_apply H j r y).trans hy)⟩
  · apply (ModuleCat.mono_iff_injective _).mpr
    change Function.Injective ((consecutiveInclusion H j).f r)
    intro x y hxy
    apply entries_injective H (-(j : ℤ) + 1) r
    rw [← inclusion_apply H j r x, ← inclusion_apply H j r y, hxy]
  · apply (ModuleCat.epi_iff_surjective _).mpr
    change Function.Surjective (coefficientProjection H j r)
    intro y
    obtain ⟨x, hx⟩ := entries_surjOn H (-(j : ℤ)) r (includeCoefficient M r j y)
      (single_mem_step r _ j (by omega) y)
    refine ⟨x, ?_⟩
    change (entries H (-(j : ℤ)) r x) j = y
    rw [hx]
    simp [includeCoefficient]

public section

/-- The actual associated-graded map is the fixed u^-j cone projection to Hochschild. -/
@[nolint defsWithUnderscore]
def dg_cyclic_associated_graded_comparison (k : Type u) [CommRing k]
    (A : DGAlgebra k) (M : HochschildMixedModel A)
    (C : PolynomialCyclicModel M) (H : HodgeFiltrationModel C) (j : ℕ) :
  AssociatedGradedComparison H j where
  map := CochainComplex.mappingCone.descShortComplex (coefficientSequence H j)
  right_eq r := by
    change _ ≫ _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact CochainComplex.mappingCone.inr_f_descShortComplex_f (coefficientSequence H j) r
  left_eq r := CochainComplex.mappingCone.inl_v_descShortComplex_f
    (coefficientSequence H j) (r + 1) r (by omega)
  quasiIso := CochainComplex.mappingCone.quasiIso_descShortComplex
    (coefficientSequence_shortExact H j)

end

end WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted
