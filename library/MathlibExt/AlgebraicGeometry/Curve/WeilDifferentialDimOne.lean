/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.RatFuncGenusExists

/-!
# The Weil differentials form a one-dimensional space over the function field

Under `RiemannGenusReachedAt γ D₀` (`deg D - ℓ(D)` attains its maximum `γ - 1`), the space of
Weil differentials `weilDifferentialModule K F` is nonzero, and it has a basis over `F` consisting
of one nonzero Weil differential `φ`, for the action `(f φ)(α) = φ(f α)`
(`AlgebraicCurve.weilSmul`): every `f φ` is a Weil differential, and every Weil differential is
`f φ` for a unique `f ∈ F`.

## Main statement

* `AlgebraicCurve.exists_weilDifferential_basis_of_genusReached`
-/

public section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))]

-- The Weil differentials are nonzero: for `D = -n P` with `n = |γ| + 2`, Riemann's theorem in
-- index form gives `i(D) = ℓ(D) - (deg D + 1 - γ) > 0`, and `dim Ω(D) = i(D)`.
theorem weilDifferentialModule_ne_bot_of_genusReached {γ : ℤ} {D₀ : Divisor K F}
    (h : RiemannGenusReachedAt γ D₀) : weilDifferentialModule K F ≠ ⊥ := by
  obtain ⟨P⟩ := ‹Nonempty (Place K F)›
  set n : ℕ := γ.natAbs + 2 with hn
  set D : Divisor K F := -Finsupp.single P (n : ℤ) with hD
  have hdeg : Divisor.degree D = -(n : ℤ) * (P.deg : ℤ) := by
    rw [hD, map_neg, Divisor.degree_single]; ring
  have hPdeg : 1 ≤ (P.deg : ℤ) := by exact_mod_cast IsCurveOver.one_le_deg P
  have hnγ : (n : ℤ) = |γ| + 2 := by rw [hn]; push_cast [Int.natCast_natAbs]; ring
  have hpos : (0 : ℤ) < indexOfSpecialty D := by
    rw [(indexOfSpecialty_eq_of_genusReached h D).2, hdeg]
    have hell : (0 : ℤ) ≤ ell D := Int.natCast_nonneg _
    have hnn : (0 : ℤ) ≤ n := Int.natCast_nonneg _
    nlinarith [neg_abs_le γ]
  have hpos' : 0 < Module.finrank K (omegaSpace D) := by
    rw [finrank_omegaSpace_eq_indexOfSpecialty]; exact_mod_cast hpos
  intro hbot
  have hD0 : omegaSpace D = ⊥ := eq_bot_iff.mpr (hbot ▸ omegaSpace_le_weilDifferentialModule D)
  rw [hD0, finrank_bot] at hpos'
  exact lt_irrefl 0 hpos'

/-- **The Weil differentials form a one-dimensional space over `F`.** On a curve over `K` with a
place and `L(0)` finite-dimensional, assume that `deg D - ℓ(D)` attains its maximum `γ - 1` at
`D₀` (`RiemannGenusReachedAt γ D₀`). Then there is a nonzero Weil differential `φ` such that
`f φ` (`weilSmul K F f φ`, the map `α ↦ φ(f α)`) is a Weil differential for every `f ∈ F`, and
every Weil differential `μ` is `f φ` for a unique `f ∈ F`.

Source: A. V. Sutherland, *Introduction to Arithmetic Geometry* (MIT 18.782), Lecture #22 notes,
21 November 2013 (<https://math.mit.edu/classes/18.782/2023sp/LectureNotes22.pdf>). Page 4
makes the space $\Omega$ of Weil differentials an $F$-vector space by
$(f\omega)(\alpha) = \omega(f\alpha)$. Theorem 22.14 and its proof, p. 5: "Let $F/k$ be a function
field and let $\Omega$ be its space of Weil differentials. Then $\dim_F \Omega = 1$", with the
proof beginning "Clearly $\Omega \neq 0$". -/
theorem exists_weilDifferential_basis_of_genusReached {γ : ℤ} {D₀ : Divisor K F}
    (h : RiemannGenusReachedAt γ D₀) :
    ∃ φ ∈ weilDifferentialModule K F, φ ≠ 0 ∧
      (∀ f : F, weilSmul K F f φ ∈ weilDifferentialModule K F) ∧
      ∀ μ ∈ weilDifferentialModule K F, ∃! f : F, μ = weilSmul K F f φ := by
  obtain ⟨φ, hφ, hφ0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (weilDifferentialModule_ne_bot_of_genusReached h)
  refine ⟨φ, hφ, hφ0, fun f => ?_, fun μ hμ =>
    weilDifferentialRankOne_of_genusReached h hφ hφ0 hμ⟩
  obtain ⟨W, hφW⟩ := mem_weilDifferentialModule_iff.mp hφ
  rcases eq_or_ne f 0 with rfl | hf
  · exact omegaSpace_le_weilDifferentialModule W
      (weilSmul_mem_omegaSpace_of_mem_lSpace (D := W) hφW (Submodule.zero_mem _))
  · obtain ⟨P, hP, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
    exact omegaSpace_le_weilDifferentialModule _ (weilSmul_mem_omegaSpace_add hf hP hφW)

end AlgebraicCurve
