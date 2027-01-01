/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import MathlibExt.Analysis.FunctionalAnalysis.CompactOperatorNotUnit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.Choose

/-!
# Spectrum of finite-rank operators

A linear operator `T` has finite rank if its range is finite-dimensional.
The point of this file is that such an operator has very little spectrum:
its nonzero eigenvalues are the only possible nonzero spectral values, and
there are at most `finrank (range T)` of them, because eigenvectors for
distinct eigenvalues are linearly independent and all lie in the range.
In particular the spectrum is finite, and on an infinite-dimensional space
it is exactly `{0} ∪ {eigenvalues}`.

This is a companion to the spectral material of
`v1/Atlas/IntroductionToFunctionalAnalysis/code/SpectralTheory.lean`
(the Fredholm alternative for compact self-adjoint operators and the spectral
theorem for compact self-adjoint operators), not one of the 72 v1 targets:
v1 never discusses finite-rank operators. The spectrum statements are proved
directly, so they hold over any complete nontrivially normed field and need no
completeness of `E`. For a Banach space over `ℝ` or `ℂ`,
`spectrum_subset_insert_zero_hasEigenvalue` is a special case of Mathlib's Fredholm alternative
for compact operators (`IsCompactOperator.hasEigenvalue_iff_mem_spectrum`). Compactness of a
finite-rank operator needs only a scalar field whose closed balls are compact.
The new content is the finite-rank compactness (factorization through the
finite-dimensional range) and the eigenvalue-count bound, which is neither in
the pinned Mathlib nor in base MathlibExt: Mathlib has the per-eigenspace
finiteness for compact self-adjoint operators and the statement that the
eigenvalues of a compact operator accumulate only at `0`, but no bound on the
number of distinct nonzero eigenvalues of a finite-rank operator, and no
finiteness of its spectrum. See e.g. Reed–Simon, *Methods of Modern
Mathematical Physics I: Functional Analysis*, Theorem VI.14, for the classical
statements; those for Banach spaces over `ℝ` or `ℂ` are the special case of a
complete `E` and `RCLike` scalars.

## Main declarations

* `Module.End.eigenvector_mem_range_of_hasEigenvector` : an eigenvector for a
  nonzero eigenvalue lies in the range.
* `Module.End.exists_linearIndependent_eigenvectors` : one eigenvector per
  nonzero eigenvalue, forming a linearly independent family in the range.
* `Module.End.finite_nonzero_hasEigenvalue_of_finiteDimensional_range` : the
  set of nonzero eigenvalues of a finite-rank operator is finite.
* `Module.End.ncard_nonzero_hasEigenvalue_le_finrank_range` : there are at
  most `finrank (range T)` distinct nonzero eigenvalues.
* `isCompactOperator_of_finiteDimensional_range` : a finite-rank operator is
  compact.
* `spectrum_subset_insert_zero_hasEigenvalue` : the spectrum is contained in
  `{0} ∪ {eigenvalues}`.
* `finite_spectrum_of_finiteDimensional_range` : the spectrum of a
  finite-rank operator is finite.
* `ncard_spectrum_le_finrank_range_add_one` : the spectrum has at most
  `finrank (range T) + 1` points.
* `spectrum_eq_insert_zero_hasEigenvalue` : on an infinite-dimensional space,
  the spectrum is exactly `{0} ∪ {eigenvalues}`.
-/

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis.FiniteRankSpectrum

section LinearAlgebra

variable {𝕜 : Type*} [Field 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
variable {T : Module.End 𝕜 E}

/-- An eigenvector for a nonzero eigenvalue lies in the range: if
`T v = μ • v` with `μ ≠ 0`, then `v = T (μ⁻¹ • v)`. -/
theorem Module.End.eigenvector_mem_range_of_hasEigenvector {μ : 𝕜} {v : E}
    (h : T.HasEigenvector μ v) (hμ : μ ≠ 0) : v ∈ LinearMap.range T := by
  have hTv : T v = μ • v := Module.End.mem_eigenspace_iff.mp h.1
  refine ⟨μ⁻¹ • v, ?_⟩
  rw [map_smul, hTv, smul_smul, inv_mul_cancel₀ hμ, one_smul]

/-- Choose one eigenvector for each nonzero eigenvalue of `T`. The chosen
eigenvectors are linearly independent (eigenvectors for distinct eigenvalues)
and all lie in the range of `T`. -/
theorem Module.End.exists_linearIndependent_eigenvectors :
    ∃ xs : {μ // Module.End.HasEigenvalue T μ ∧ μ ≠ 0} → E,
      LinearIndependent 𝕜 xs ∧
        (∀ μ, xs μ ∈ LinearMap.range T) ∧
        ∀ μ : {μ // T.HasEigenvalue μ ∧ μ ≠ 0}, T.HasEigenvector (μ : 𝕜) (xs μ) := by
  have hex : ∀ μ : {μ // Module.End.HasEigenvalue T μ ∧ μ ≠ 0},
      ∃ v, T.HasEigenvector μ v := by
    intro μ
    exact μ.2.1.exists_hasEigenvector
  choose xs hxs using hex
  refine ⟨xs, Module.End.eigenvectors_linearIndependent' T Subtype.val Subtype.val_injective xs hxs,
    (fun μ ↦ ?_), hxs⟩
  exact Module.End.eigenvector_mem_range_of_hasEigenvector (hxs μ) μ.2.2

/-- **Eigenvalue finiteness for finite-rank operators.** A finite-rank
operator has only finitely many distinct nonzero eigenvalues. -/
theorem Module.End.finite_nonzero_hasEigenvalue_of_finiteDimensional_range
    (hF : FiniteDimensional 𝕜 (LinearMap.range T)) :
    ({μ | Module.End.HasEigenvalue T μ ∧ μ ≠ 0} : Set 𝕜).Finite := by
  have : FiniteDimensional 𝕜 (LinearMap.range T) := hF
  obtain ⟨xs, hli, hmem, _⟩ := Module.End.exists_linearIndependent_eigenvectors (T := T)
  have hli_w := hli.codRestrict (LinearMap.range T) hmem
  have hcard : Cardinal.mk {μ // Module.End.HasEigenvalue T μ ∧ μ ≠ 0} <
      Cardinal.aleph0 :=
    hli_w.lt_aleph0_of_finite
  exact Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp hcard)

/-- **Eigenvalue-count bound for finite-rank operators.** There are at most
`finrank (range T)` distinct nonzero eigenvalues. -/
theorem Module.End.ncard_nonzero_hasEigenvalue_le_finrank_range
    (hF : FiniteDimensional 𝕜 (LinearMap.range T)) :
    ({μ | Module.End.HasEigenvalue T μ ∧ μ ≠ 0} : Set 𝕜).ncard ≤
      Module.finrank 𝕜 (LinearMap.range T) := by
  have : FiniteDimensional 𝕜 (LinearMap.range T) := hF
  have hfin := Module.End.finite_nonzero_hasEigenvalue_of_finiteDimensional_range
    (T := T) hF
  have hFiniteSub : Finite {μ // Module.End.HasEigenvalue T μ ∧ μ ≠ 0} :=
    Set.finite_coe_iff.mpr hfin
  have hFintypeSub : Fintype {μ // Module.End.HasEigenvalue T μ ∧ μ ≠ 0} :=
    Fintype.ofFinite _
  obtain ⟨xs, hli, hmem, _⟩ := Module.End.exists_linearIndependent_eigenvectors (T := T)
  have hli_w := hli.codRestrict (LinearMap.range T) hmem
  calc ({μ | Module.End.HasEigenvalue T μ ∧ μ ≠ 0} : Set 𝕜).ncard
      = Fintype.card {μ // Module.End.HasEigenvalue T μ ∧ μ ≠ 0} :=
        (@Set.fintypeCard_eq_ncard 𝕜 {μ | Module.End.HasEigenvalue T μ ∧ μ ≠ 0} hFintypeSub).symm
    _ ≤ Module.finrank 𝕜 (LinearMap.range T) := hli_w.fintype_card_le_finrank

end LinearAlgebra

section Compactness

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {T : E →L[𝕜] E}

/-- A finite-rank operator is compact: it factors through its
finite-dimensional range, and every continuous linear map out of a
finite-dimensional (hence locally compact) space is compact. The scalar field
only needs compact closed balls; `ℝ` and `ℂ` are special cases. -/
theorem isCompactOperator_of_finiteDimensional_range
    (hF : FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] E))) :
    IsCompactOperator T := by
  have : FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] E)) := hF
  have hproper : ProperSpace ↥(LinearMap.range (T : E →ₗ[𝕜] E)) :=
    FiniteDimensional.proper 𝕜 _
  have hloc : LocallyCompactSpace ↥(LinearMap.range (T : E →ₗ[𝕜] E)) :=
    locallyCompact_of_proper
  have hsub : IsCompactOperator
      (LinearMap.range (T : E →ₗ[𝕜] E)).subtypeL :=
    isCompactOperator_of_locallyCompactSpace_rng _
  have hT : IsCompactOperator
      ((LinearMap.range (T : E →ₗ[𝕜] E)).subtypeL ∘
        T.codRestrict (LinearMap.range (T : E →ₗ[𝕜] E))
          (fun x ↦ LinearMap.mem_range_self _ x)) :=
    hsub.comp_clm _
  have hEq : (LinearMap.range (T : E →ₗ[𝕜] E)).subtypeL ∘
        T.codRestrict (LinearMap.range (T : E →ₗ[𝕜] E))
          (fun x ↦ LinearMap.mem_range_self _ x) = T := by
    funext x
    rfl
  rw [hEq] at hT
  exact hT

end Compactness

section Spectrum

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {T : E →L[𝕜] E}

/-- The spectrum of a finite-rank operator is contained in
`{0} ∪ {eigenvalues}`. For `μ ≠ 0` not an eigenvalue, `S = μ - T` is
injective and restricts to a bijection `e` of the finite-dimensional range
`R`, and `y ↦ μ⁻¹ • (y + e⁻¹ (T y))` is a continuous two-sided inverse of `S`.
This needs no completeness of `E`. For a Banach space over `ℝ` or `ℂ` it is a
special case of the Fredholm alternative for compact operators. -/
theorem spectrum_subset_insert_zero_hasEigenvalue
    (hF : FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] E))) :
    spectrum 𝕜 T ⊆ insert 0
      {μ | Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) μ} := by
  intro μ hμ
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  refine Or.inr ?_
  by_contra hne
  rw [spectrum.mem_iff] at hμ
  apply hμ
  have := hF
  set R := LinearMap.range (T : E →ₗ[𝕜] E) with hR
  set S : E →L[𝕜] E := algebraMap 𝕜 (E →L[𝕜] E) μ - T with hSdef
  have hS : ∀ x, S x = μ • x - T x := fun x => rfl
  have hSinj : Function.Injective S := by
    intro x y hxy
    by_contra hxy'
    apply hne
    have hv : x - y ≠ 0 := sub_ne_zero.mpr hxy'
    have hTv : (T : E →ₗ[𝕜] E) (x - y) = μ • (x - y) := by
      rw [hS, hS, sub_eq_sub_iff_sub_eq_sub] at hxy
      rw [ContinuousLinearMap.coe_coe, map_sub, smul_sub]
      exact hxy.symm
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hTv, hv⟩)
  have hSR : ∀ x ∈ R, (S : E →ₗ[𝕜] E) x ∈ R := by
    rintro _ ⟨z, rfl⟩
    refine ⟨μ • z - T z, ?_⟩
    simp [hS, map_sub, map_smul]
  let SR : R →ₗ[𝕜] R := (S : E →ₗ[𝕜] E).restrict hSR
  have hSRinj : Function.Injective SR := by
    intro a b hab
    apply Subtype.ext
    apply hSinj
    exact congrArg Subtype.val hab
  have hSRsurj : Function.Surjective SR := LinearMap.injective_iff_surjective.mp hSRinj
  let e : R ≃ₗ[𝕜] R := LinearEquiv.ofBijective SR ⟨hSRinj, hSRsurj⟩
  have he : ∀ r, ((e r : R) : E) = S r := fun r => rfl
  let einv : R →L[𝕜] R := LinearMap.toContinuousLinearMap (e.symm : R →ₗ[𝕜] R)
  let Tc : E →L[𝕜] R := T.codRestrict R (fun x => LinearMap.mem_range_self _ x)
  let Inv : E →L[𝕜] E :=
    μ⁻¹ • (ContinuousLinearMap.id 𝕜 E + R.subtypeL.comp (einv.comp Tc))
  have hInv : ∀ y, Inv y =
      μ⁻¹ • (y + ((e.symm ⟨T y, LinearMap.mem_range_self _ y⟩ : R) : E)) := fun y => rfl
  have h1 : ∀ y, S (Inv y) = y := by
    intro y
    have hw : S ((e.symm ⟨T y, LinearMap.mem_range_self _ y⟩ : R) : E) = T y := by
      rw [← he, LinearEquiv.apply_symm_apply]
    rw [hInv, map_smul, map_add, hw, hS, sub_add_cancel, smul_smul,
      inv_mul_cancel₀ hμ0, one_smul]
  have h2 : ∀ x, Inv (S x) = x := by
    intro x
    have hT : (⟨T (S x), LinearMap.mem_range_self _ (S x)⟩ : R) =
        e ⟨T x, LinearMap.mem_range_self _ x⟩ := by
      apply Subtype.ext
      rw [he]
      simp only [hS, map_sub, map_smul]
    rw [hInv, hT, LinearEquiv.symm_apply_apply]
    change μ⁻¹ • (S x + T x) = x
    rw [hS, sub_add_cancel, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
  exact ⟨⟨S, Inv, ContinuousLinearMap.ext h1, ContinuousLinearMap.ext h2⟩, rfl⟩

omit [CompleteSpace 𝕜] in
/-- Every eigenvalue of a bounded operator lies in its spectrum: if `μ - T`
were a unit, it would send an eigenvector for `μ` to `0`. No completeness of
`𝕜` or `E` is needed. -/
theorem hasEigenvalue_subset_spectrum :
    {μ | Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) μ} ⊆ spectrum 𝕜 T := by
  intro μ hμ hu
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
  obtain ⟨hvmem, hv0⟩ := Module.End.hasEigenvector_iff.mp hv
  have hTv : (T : E →ₗ[𝕜] E) v = μ • v := Module.End.mem_eigenspace_iff.mp hvmem
  have hSv : (algebraMap 𝕜 (E →L[𝕜] E) μ - T) v = 0 := by
    change μ • v - T v = 0
    rw [show T v = μ • v from hTv, sub_self]
  obtain ⟨u, hu'⟩ := hu
  apply hv0
  have h := congrArg (fun L : E →L[𝕜] E => L v) u.inv_val
  change ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) ((u : E →L[𝕜] E) v) = v at h
  rw [hu', hSv, map_zero] at h
  exact h.symm

/-- The spectrum of a finite-rank operator is finite. -/
theorem finite_spectrum_of_finiteDimensional_range
    (hF : FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] E))) :
    (spectrum 𝕜 T).Finite := by
  have hfin := Module.End.finite_nonzero_hasEigenvalue_of_finiteDimensional_range
    (T := (T : E →ₗ[𝕜] E)) hF
  have hsub := spectrum_subset_insert_zero_hasEigenvalue (T := T) hF
  rw [← Set.insert_sdiff_singleton] at hsub
  exact (hfin.insert 0).subset hsub

/-- The spectrum of a finite-rank operator has at most
`finrank (range T) + 1` points. -/
theorem ncard_spectrum_le_finrank_range_add_one
    (hF : FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] E))) :
    (spectrum 𝕜 T).ncard ≤ Module.finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] E)) + 1 := by
  have hfinIns : (insert 0
      {μ | Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) μ ∧ μ ≠ 0} : Set 𝕜).Finite :=
    (Module.End.finite_nonzero_hasEigenvalue_of_finiteDimensional_range
      (T := (T : E →ₗ[𝕜] E)) hF).insert 0
  have hsub := spectrum_subset_insert_zero_hasEigenvalue (T := T) hF
  rw [← Set.insert_sdiff_singleton] at hsub
  calc (spectrum 𝕜 T).ncard
      ≤ (insert 0 {μ | Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) μ ∧ μ ≠ 0}).ncard :=
        Set.ncard_le_ncard hsub hfinIns
    _ ≤ ({μ | Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) μ ∧ μ ≠ 0} : Set 𝕜).ncard + 1 :=
        Set.ncard_insert_le _ _
    _ ≤ Module.finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] E)) + 1 := by
        exact Nat.add_le_add_right
          (Module.End.ncard_nonzero_hasEigenvalue_le_finrank_range (T := (T : E →ₗ[𝕜] E)) hF) 1

/-- **Spectrum of a finite-rank operator on an infinite-dimensional space.**
The spectrum is exactly `{0} ∪ {eigenvalues}`. Here `0` is an eigenvalue:
an injective `T` would embed `E` into its finite-dimensional range. -/
theorem spectrum_eq_insert_zero_hasEigenvalue
    (hF : FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] E)))
    (hInf : ¬ FiniteDimensional 𝕜 E) :
    spectrum 𝕜 T = insert 0
      {μ | Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) μ} := by
  apply Set.Subset.antisymm
  · exact spectrum_subset_insert_zero_hasEigenvalue hF
  · intro μ hμ
    rw [Set.mem_insert_iff] at hμ
    rcases hμ with h | h
    · rw [h]
      apply hasEigenvalue_subset_spectrum
      change Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) 0
      rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero]
      intro hker
      apply hInf
      have := hF
      have hinj : Function.Injective (T : E →ₗ[𝕜] E).rangeRestrict := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_rangeRestrict]
        exact hker
      exact FiniteDimensional.of_injective _ hinj
    · exact hasEigenvalue_subset_spectrum h

end Spectrum

end MathlibExt.Analysis.FunctionalAnalysis.FiniteRankSpectrum
