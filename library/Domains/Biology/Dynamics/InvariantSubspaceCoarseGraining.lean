/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.InvariantCompression
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Invariant-subspace coarse-graining of a transition matrix

For a row-stochastic transition matrix `P` on `N` cells, positive definite weights `D`,
and a full-column-rank membership matrix `χ` with `P * χ = χ * Λ`, the weighted
compression `P_c = (χᵀ * D * χ)⁻¹ * (χᵀ * D * P * χ)` equals `Λ`, independently of `D`;
projection commutes with propagation at every time; the complex spectrum of `P_c` is the
spectrum of `P` restricted to the complexified column space of `χ`; and a partition of unity
`χ` gives unit row sums, hence a Markov chain when entries are nonnegative.

Row-stochasticity of `P` supplies the unit row sums used
for the compression. Positive definiteness of `D` gives the compression identity. Full
column rank of `χ` (over `ℝ`, hence over `ℂ`) and the invariance `P * χ = χ * Λ` give the
identification with `Λ` and the invariant subspace.

## Main results

* `invariantSubspaceCoarseGraining`:
  the five-part coarse-graining theorem above.

## References

* M. Lange, V. Bergen, M. Klein et al., "CellRank for directed single-cell fate mapping",
  Nature Methods 19 (2022), 159–170, Methods, "Invariant subspaces of the transition
  matrix", "Projecting the transition matrix" and "Properties of the invariant subspace
  projection", https://doi.org/10.1038/s41592-021-01346-6.
* B. Reuter, K. Fackeldey and M. Weber, "Generalized Markov modeling of nonreversible
  molecular kinetics", Journal of Chemical Physics 150 (2019), 174103,
  https://doi.org/10.1063/1.5064530.
-/

namespace Domains.Biology.InvariantSubspaceCoarseGraining

open Matrix

/-- The invariance `P * χ = χ * Λ` survives entrywise complexification. -/
private theorem map_invariance (N n : ℕ) (P : Matrix (Fin N) (Fin N) ℝ)
    (χ : Matrix (Fin N) (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hInv : P * χ = χ * Λ) :
    P.map (algebraMap ℝ ℂ) * χ.map (algebraMap ℝ ℂ) =
      χ.map (algebraMap ℝ ℂ) * Λ.map (algebraMap ℝ ℂ) := by
  have h := congrArg (fun M : Matrix (Fin N) (Fin n) ℝ => M.map (algebraMap ℝ ℂ)) hInv
  rwa [Matrix.map_mul, Matrix.map_mul] at h

/-- The restriction of the complexified transition matrix to the complexified column space
of `χ`, with its spectrum. The column space is invariant by the complexified invariance;
conjugating by the membership embedding identifies the restriction with the operator
associated to `Λ`, and algebra equivalences preserve their spectra. -/
private theorem exists_invariantRestrict_spectrum (N n : ℕ)
    (P : Matrix (Fin N) (Fin N) ℝ) (χ : Matrix (Fin N) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hχ : Function.Injective χ.mulVec) (hInv : P * χ = χ * Λ) :
    ∃ f : LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin →ₗ[ℂ]
      LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin,
      (∀ v : LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin,
        (f v : Fin N → ℂ) = (P.map (algebraMap ℝ ℂ)) *ᵥ (v : Fin N → ℂ)) ∧
      spectrum ℂ (Λ.map (algebraMap ℝ ℂ)) = spectrum ℂ f := by
  have hA : Function.Injective (χ.map (algebraMap ℝ ℂ)).mulVec :=
    Matrix.mulVec_injective_iff.mpr ((linearIndependent_algebraMap_comp_iff (S := ℂ)
      (v := χ.col)).mpr (Matrix.mulVec_injective_iff.mp hχ))
  have hInvC : P.map (algebraMap ℝ ℂ) * χ.map (algebraMap ℝ ℂ) =
      χ.map (algebraMap ℝ ℂ) * Λ.map (algebraMap ℝ ℂ) :=
    map_invariance N n P χ Λ hInv
  have hmem : ∀ v : ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin),
      (P.map (algebraMap ℝ ℂ)).mulVecLin (v : Fin N → ℂ) ∈
        LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin := by
    intro v
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp v.2
    refine LinearMap.mem_range.mpr ⟨(Λ.map (algebraMap ℝ ℂ)) *ᵥ w, ?_⟩
    have hcongr := congrArg
      (fun M : Matrix (Fin N) (Fin n) ℂ => M *ᵥ w) hInvC
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hcongr
    rw [← hw]
    change (χ.map (algebraMap ℝ ℂ)) *ᵥ ((Λ.map (algebraMap ℝ ℂ)) *ᵥ w) =
      (P.map (algebraMap ℝ ℂ)) *ᵥ ((χ.map (algebraMap ℝ ℂ)) *ᵥ w)
    exact hcongr.symm
  let f : ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin) →ₗ[ℂ]
      ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin) :=
    LinearMap.codRestrict _ ((P.map (algebraMap ℝ ℂ)).mulVecLin.comp
      (LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin).subtype) hmem
  have hf_apply : ∀ v : ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin),
      (f v : Fin N → ℂ) = (P.map (algebraMap ℝ ℂ)) *ᵥ (v : Fin N → ℂ) :=
    fun v => rfl
  let e : (Fin n → ℂ) →ₗ[ℂ] ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin) :=
    LinearMap.codRestrict _ (χ.map (algebraMap ℝ ℂ)).mulVecLin
      (fun w => LinearMap.mem_range.mpr ⟨w, rfl⟩)
  have he_inj : Function.Injective e := by
    intro w₁ w₂ h
    apply hA
    have hcoe := congrArg
      (fun v : ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin) => (v : Fin N → ℂ)) h
    exact hcoe
  have he_surj : Function.Surjective e := by
    intro v
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp v.2
    exact ⟨w, Subtype.ext hw⟩
  let E : (Fin n → ℂ) ≃ₗ[ℂ] ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin) :=
    LinearEquiv.ofBijective e ⟨he_inj, he_surj⟩
  have hinter : ∀ w : Fin n → ℂ, f (E w) = E ((Λ.map (algebraMap ℝ ℂ)).mulVecLin w) := by
    intro w
    apply Subtype.ext
    change (P.map (algebraMap ℝ ℂ)) *ᵥ ((χ.map (algebraMap ℝ ℂ)) *ᵥ w) =
      (χ.map (algebraMap ℝ ℂ)) *ᵥ ((Λ.map (algebraMap ℝ ℂ)) *ᵥ w)
    have hcongr := congrArg
      (fun M : Matrix (Fin N) (Fin n) ℂ => M *ᵥ w) hInvC
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hcongr
    exact hcongr
  have hf_conj : f = E.conjAlgEquiv ℂ (Λ.map (algebraMap ℝ ℂ)).mulVecLin := by
    apply LinearMap.ext
    intro v
    simpa only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, E.apply_symm_apply] using hinter (E.symm v)
  refine ⟨f, hf_apply, ?_⟩
  rw [hf_conj, AlgEquiv.spectrum_eq, ← Matrix.toLin'_apply']
  exact (Matrix.spectrum_toLin' _).symm

/-- For finite numbers of cells `N` and macrostates `n`, let `P` be real and row-stochastic,
let `D` be positive definite, and let `χ` have full column rank, expressed by
injectivity of `χ.mulVec`. If `P * χ = χ * Λ`, the projected matrix
`P_c = (χᵀ * D * χ)⁻¹ * (χᵀ * D * P * χ)` equals `Λ` independently of the positive definite
weights. Projection commutes with every natural-number propagation time and every
real row vector. The complex spectrum of `P_c` is exactly the spectrum of `P` restricted to
the complexified column space of `χ`, including nonreal eigenvalues. The restricted operator
is specified by its action on every vector in that subspace. If `χ` is a partition of unity,
`P_c` has unit row sums; if `P_c` is also entrywise nonnegative, it is row-stochastic.

Sources: M. Lange, V. Bergen, M. Klein et al., "CellRank for directed single-cell fate mapping",
Nature Methods 19 (2022), 159–170, Methods, "Invariant subspaces of the transition matrix",
"Projecting the transition matrix" and "Properties of the invariant subspace projection",
https://doi.org/10.1038/s41592-021-01346-6; B. Reuter, K. Fackeldey and M. Weber,
"Generalized Markov modeling of nonreversible molecular kinetics", Journal of Chemical
Physics 150 (2019), 174103, https://doi.org/10.1063/1.5064530. -/
public theorem invariantSubspaceCoarseGraining
    (N n : ℕ)
    (P D : Matrix (Fin N) (Fin N) ℝ) (χ : Matrix (Fin N) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hP : P ∈ rowStochastic ℝ (Fin N))
    (hD : D.PosDef)
    (hχ : Function.Injective χ.mulVec) (hInv : P * χ = χ * Λ) :
    let P_c := invariantCompression P D χ
    let S := LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin
    P_c = Λ ∧
      (∀ D' : Matrix (Fin N) (Fin N) ℝ,
        D'.PosDef → D' = diagonal (diag D') → invariantCompression P D' χ = P_c) ∧
      (∀ (ρ : Fin N → ℝ) (t : ℕ),
        (ρ ᵥ* (P ^ t)) ᵥ* χ = (ρ ᵥ* χ) ᵥ* (P_c ^ t)) ∧
      (∃ f : S →ₗ[ℂ] S,
        (∀ v : S, (f v : Fin N → ℂ) = (P.map (algebraMap ℝ ℂ)) *ᵥ (v : Fin N → ℂ)) ∧
          spectrum ℂ (P_c.map (algebraMap ℝ ℂ)) = spectrum ℂ f) ∧
      (χ *ᵥ 1 = 1 →
        (∀ i : Fin n, ∑ j : Fin n, P_c i j = 1) ∧
          ((∀ i j : Fin n, 0 ≤ P_c i j) → P_c ∈ rowStochastic ℝ (Fin n))) := by
  have hPc : invariantCompression P D χ = Λ :=
    Matrix.invariantCompression_eq_of_mul_eq hD hχ hInv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hPc
  · intro D' hD' _
    calc invariantCompression P D' χ
        = Λ := Matrix.invariantCompression_eq_of_mul_eq hD' hχ hInv
      _ = invariantCompression P D χ := hPc.symm
  · intro ρ t
    exact Matrix.vecMul_pow_invariantCompression hD hχ hInv ρ t
  · obtain ⟨f, hf, hspec⟩ := exists_invariantRestrict_spectrum N n P χ Λ hχ hInv
    refine ⟨f, hf, ?_⟩
    rw [hPc]
    exact hspec
  · intro hχ₁
    have hP1 : P *ᵥ 1 = 1 := (mem_rowStochastic.mp hP).2
    have hPc1 : invariantCompression P D χ *ᵥ 1 = 1 :=
      Matrix.invariantCompression_mulVec_one hD hχ hP1 hχ₁
    refine ⟨?_, ?_⟩
    · intro i
      have hi := congrFun hPc1 i
      simpa [Matrix.mulVec, dotProduct] using hi
    · intro hnonneg
      exact Matrix.invariantCompression_mem_rowStochastic hD hχ hP1 hχ₁ hnonneg

end Domains.Biology.InvariantSubspaceCoarseGraining
