/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Projective resolutions from exact free differentials

The pointwise kernel and image tests for an augmented complex of free modules
supply the quasi-isomorphism to the single target object in degree zero.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ThompsonHomology

/-- Package exact augmented differentials between free modules as a projective resolution. -/
@[expose] def freeResolution {R : Type} [Ring R] (M : ModuleCat.{0} R) (I : ℕ → Type)
    (d : (n : ℕ) → (I (n + 1) →₀ R) →ₗ[R] (I n →₀ R))
    (sq : ∀ n x, d n (d (n + 1) x) = 0) (ε : (I 0 →₀ R) →ₗ[R] M)
    (εd : ∀ x, ε (d 0 x) = 0) (surj : Function.Surjective ε)
    (ex₀ : ∀ x, ε x = 0 → ∃ y, d 0 y = x)
    (ex : ∀ n x, d n x = 0 → ∃ y, d (n + 1) y = x) : ProjectiveResolution M := by
  let P := ChainComplex.of (fun n ↦ ModuleCat.of R (I n →₀ R)) (fun n ↦ ModuleCat.ofHom (d n))
    (fun n ↦ ModuleCat.hom_ext (LinearMap.ext (sq n)))
  have hd (n : ℕ) : P.d (n + 1) n = ModuleCat.ofHom (d n) := by simp [P, ChainComplex.of_d]
  let aug : P ⟶ (ChainComplex.single₀ (ModuleCat R)).obj M := (ChainComplex.toSingle₀Equiv P M).symm
    ⟨ModuleCat.ofHom ε, by rw [hd]; exact ModuleCat.hom_ext (LinearMap.ext εd)⟩
  have ha : aug.f 0 = ModuleCat.ofHom ε := ChainComplex.toSingle₀Equiv_symm_apply_f_zero ..
  refine {
    complex := P
    π := aug
    projective := fun n ↦ ModuleCat.projective_of_free (Finsupp.basisSingleOne (R := R) (ι := I n))
    quasiIso := ⟨?_⟩ }
  intro n
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
    constructor
    · apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro x hx
      change aug.f 0 x = 0 at hx
      rw [ha] at hx
      obtain ⟨y, hy⟩ := ex₀ x hx
      exact ⟨y, by change P.d 1 0 y = x; rw [hd]; exact hy⟩
    · change Epi (aug.f 0)
      rw [ha]
      exact (ModuleCat.epi_iff_surjective (ModuleCat.ofHom ε)).mpr surj
  | succ n =>
    rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)]
    rw [HomologicalComplex.exactAt_iff' P (n + 2) (n + 1) n (by simp) (by simp)]
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    change P.d (n + 1) n x = 0 at hx
    rw [hd] at hx
    obtain ⟨y, hy⟩ := ex n x hx
    exact ⟨y, by change P.d (n + 2) (n + 1) y = x; rw [hd]; exact hy⟩

end ThompsonHomology
