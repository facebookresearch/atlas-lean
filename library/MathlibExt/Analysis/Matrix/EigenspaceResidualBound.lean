/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import MathlibExt.Analysis.InnerProductSpace.CourantFischer

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Residual bound on the angle to an eigenspace

For a finite Hermitian complex matrix and a unit vector, we expand the squared Rayleigh
residual over the distinct eigenspaces. For any closest eigenvalue, the part orthogonal to its
whole eigenspace is bounded in norm by the residual norm divided by the positive distance
from the Rayleigh quotient to the other eigenvalues, when there are any. If there are none,
the selected eigenspace is the whole space. For a one-dimensional eigenspace, the sine of
the subspace angle agrees with the sine of the acute angle to a unit vector on that line.

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM, 2011,
  §3.2.2, Theorem 3.9, equation (3.25) and its proof, p. 63. The bound here projects onto
  the whole eigenspace rather than onto a chosen eigenvector.
  <https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf>
-/

public section

open scoped BigOperators InnerProductSpace
open MathlibExt.Analysis.InnerProductSpace.CourantFischer (rayleighForm)
open Module.End

namespace Matrix.IsHermitian

open Classical in
/-- **Residual bound on the angle to an eigenspace.** Let `A` be a Hermitian complex matrix indexed
by a finite type with decidable equality. For a unit vector `u`, take its Rayleigh form `ρ`
(which is its Rayleigh quotient), and let `r = A u - ρ • u`. Write `S` for the set of distinct
real eigenvalues and `Q μ` for orthogonal projection onto the whole eigenspace at `μ`.
Then `‖r‖² = ∑ μ ∈ S, |μ - ρ|² * ‖Q μ u‖²`.

For any `lam` in `S` closest to `ρ` (ties are allowed), the sine of the acute angle to its
eigenspace is `‖u - Q lam u‖`. If there are other eigenvalues and their minimum distance `δ`
from `ρ` is positive, `δ² * ‖u - Q lam u‖² ≤ ‖r‖²` and `‖u - Q lam u‖ ≤ ‖r‖ / δ`.
If there are no other eigenvalues, the eigenspace is the whole space and the sine is zero,
with no division. If the eigenspace has complex dimension one, this sine is the sine of the
acute angle to any unit eigenvector `v` for `lam`, namely `sin (arccos ‖⟪v, u⟫‖)`.

Source: Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition,
SIAM, 2011, §3.2.2, Theorem 3.9 and its proof, p. 63, using the whole eigenspace for
multiple eigenvalues. -/
theorem residual_bound_eigenspace {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : EuclideanSpace ℂ n) (hu : ‖u‖ = 1) :
    let T : Module.End ℂ (EuclideanSpace ℂ n) := A.toEuclideanLin
    let ρ := rayleighForm T u
    let r := T u - (ρ : ℂ) • u
    let S := Finset.univ.image hA.eigenvalues
    let E := fun μ : ℝ ↦ eigenspace T (μ : ℂ)
    let Q := fun μ : ℝ ↦ (E μ).starProjection
    ‖r‖ ^ 2 = (∑ μ ∈ S, |μ - ρ| ^ 2 * ‖Q μ u‖ ^ 2) ∧
      ∀ lam ∈ S, (∀ μ ∈ S, |lam - ρ| ≤ |μ - ρ|) →
        (S.erase lam = ∅ → E lam = ⊤ ∧ ‖u - Q lam u‖ = 0) ∧
        (∀ hne : (S.erase lam).Nonempty,
          let δ := ((S.erase lam).image (fun μ ↦ |μ - ρ|)).min' (hne.image _)
          0 < δ → δ ^ 2 * ‖u - Q lam u‖ ^ 2 ≤ ‖r‖ ^ 2 ∧ ‖u - Q lam u‖ ≤ ‖r‖ / δ) ∧
        (Module.finrank ℂ (E lam) = 1 → ∀ v ∈ E lam, ‖v‖ = 1 →
          ‖u - Q lam u‖ = Real.sin (Real.arccos ‖⟪v, u⟫_ℂ‖)) := by
  intro T ρ r S E Q
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hortho : OrthogonalFamily ℂ (fun μ ↦ E μ) (fun μ ↦ (E μ).subtypeₗᵢ) :=
    hT.orthogonalFamily_eigenspaces.comp Complex.ofReal_injective
  have hspan : (⨆ μ : S, E μ) = ⊤ := by
    apply top_unique
    rw [← hA.eigenvectorBasis.toBasis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : hA.eigenvalues i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    refine (le_iSup (fun μ : S ↦ E μ) ⟨_, hi⟩) ?_
    change hA.eigenvectorBasis i ∈ T.eigenspace (hA.eigenvalues i : ℂ)
    rw [mem_eigenspace_iff]
    apply WithLp.ofLp_injective 2
    exact hA.mulVec_eigenvectorBasis i
  have hsum (x : EuclideanSpace ℂ n) : (∑ μ ∈ S, Q μ x) = x := by
    have hx : x ∈ ⨆ μ : S, E μ := hspan ▸ Submodule.mem_top
    have h := (hortho.comp (f := ((↑) : S → ℝ)) Subtype.coe_injective)
      |>.sum_projection_of_mem_iSup x hx
    rw [← Finset.sum_attach S (fun μ ↦ Q μ x)]
    exact h
  have hnorm (s : Finset ℝ) (f : ∀ μ, E μ) :
      ‖∑ μ ∈ s, (f μ : EuclideanSpace ℂ n)‖ ^ 2 = ∑ μ ∈ s, ‖(f μ : EuclideanSpace ℂ n)‖ ^ 2 :=
    hortho.norm_sum f s
  have herr : r = ∑ μ ∈ S, (↑(μ - ρ) : ℂ) • Q μ u := by
    calc
      r = T (∑ μ ∈ S, Q μ u) - (ρ : ℂ) • (∑ μ ∈ S, Q μ u) := by rw [hsum]
      _ = ∑ μ ∈ S, (↑(μ - ρ) : ℂ) • Q μ u := by
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        have hm : T (Q μ u) = (μ : ℂ) • Q μ u :=
          mem_eigenspace_iff.mp ((E μ).starProjection_apply_mem u)
        rw [hm, Complex.ofReal_sub, sub_smul]
  have hexp : ‖r‖ ^ 2 = ∑ μ ∈ S, |μ - ρ| ^ 2 * ‖Q μ u‖ ^ 2 := by
    rw [herr]
    let f (μ : ℝ) : E μ := (↑(μ - ρ) : ℂ) • (E μ).orthogonalProjectionOnto u
    calc
      _ = ∑ μ ∈ S, ‖(f μ : EuclideanSpace ℂ n)‖ ^ 2 := hnorm S f
      _ = _ := by
        simp only [Q, f, Submodule.coe_smul_of_tower,
          Submodule.coe_orthogonalProjectionOnto_apply, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow]
  refine ⟨hexp, fun lam hlam _ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro hempty
    have hsingle : S = {lam} := by
      simpa [hempty] using (Finset.insert_erase hlam).symm
    have htop : E lam = ⊤ := by
      refine top_unique (hspan ▸ iSup_le fun μ ↦ ?_)
      have hm : (μ : ℝ) = lam := Finset.mem_singleton.mp (hsingle ▸ μ.property)
      simp only [hm, le_refl]
    exact ⟨htop, by simp [Q, htop, Submodule.starProjection_top]⟩
  · intro hne δ hδ
    have htail : (∑ μ ∈ S.erase lam, Q μ u) = u - Q lam u := by
      apply eq_sub_of_add_eq
      rw [Finset.sum_erase_add _ _ hlam, hsum]
    have htailSq : ‖u - Q lam u‖ ^ 2 = ∑ μ ∈ S.erase lam, ‖Q μ u‖ ^ 2 := by
      rw [← htail]
      exact hnorm _ (fun μ ↦ (E μ).orthogonalProjectionOnto u)
    have hsq : δ ^ 2 * ‖u - Q lam u‖ ^ 2 ≤ ‖r‖ ^ 2 := calc
      _ = ∑ μ ∈ S.erase lam, δ ^ 2 * ‖Q μ u‖ ^ 2 := by rw [htailSq, Finset.mul_sum]
      _ ≤ ∑ μ ∈ S.erase lam, |μ - ρ| ^ 2 * ‖Q μ u‖ ^ 2 := by
        refine Finset.sum_le_sum fun μ hm ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ hδ.le (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm)) 2
      _ ≤ ‖r‖ ^ 2 := by
        rw [hexp]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ ↦ by positivity)
    refine ⟨hsq, (le_div_iff₀ hδ).mpr ?_⟩
    apply le_of_sq_le_sq _ (norm_nonneg r)
    simpa only [mul_pow, mul_comm (‖u - Q lam u‖ ^ 2)] using hsq
  · intro hdim v hv hvnorm
    have hv₀ : v ≠ 0 := by
      intro he
      simp [he] at hvnorm
    have hline : E lam = ℂ ∙ v := eq_span_singleton_of_mem_of_finrank_eq_one hdim hv hv₀
    have hproj : ‖Q lam u‖ = ‖⟪v, u⟫_ℂ‖ := by
      change ‖(E lam).starProjection u‖ = _
      rw [hline, Submodule.starProjection_unit_singleton ℂ hvnorm, norm_smul, hvnorm, mul_one]
    have hpyth := (E lam).norm_sq_eq_add_norm_sq_starProjection u
    change ‖u‖ ^ 2 = ‖Q lam u‖ ^ 2 + ‖(E lam)ᗮ.starProjection u‖ ^ 2 at hpyth
    rw [hu, hproj, Submodule.starProjection_orthogonal_val] at hpyth
    rw [Real.sin_arccos, ← Real.sqrt_sq (norm_nonneg (u - Q lam u))]
    congr 1
    linarith

end Matrix.IsHermitian
