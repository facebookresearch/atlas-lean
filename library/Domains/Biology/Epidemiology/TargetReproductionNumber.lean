/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.HouseholdReproductionNumber
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Data.Matrix.Basic

/-!
# The target reproduction number

Let `K = [k_{ij}]` be a nonnegative next-generation matrix (`k_{ij}` is the expected number of new
infections of type `i` produced by one infected of type `j`), `R₀ = ρ(K)` its spectral radius
(`HouseholdReproductionNumber.spectralRadiusReal K`), and `S` a set of entries targeted by a control
measure. `targetedPart K S` is the matrix `K_S` that agrees with `K` on `S` and vanishes elsewhere.
If `ρ(K - K_S) < 1`, the **target reproduction number** is `T_S = ρ(K_S (I - K + K_S)⁻¹)`
(`targetReproductionNumber`), the next-generation reproduction number of the decomposition into the
targeted infections `K_S` and the transfers `I - (K - K_S)`. Where `R₀` is differentiable in a
parameter `ω`, the sensitivity is its derivative `∂R₀/∂ω`; for positive `ω` and `R₀` the elasticity
is that derivative times `ω / R₀`, which is the point elasticity
`MathlibExt.Economics.Consumer.pointElasticity R₀ ω` of `R₀` as a function of `ω`. Elsewhere, as at
a corner of `R₀` or where `R₀ = 0`, that function returns a totalized value, not an elasticity.

Source: P. van den Driessche, "Reproduction numbers of infectious disease models", Infectious
Disease Modelling 2(3) (2017), 288–303, Sections 3 and 4.1–4.2,
<https://doi.org/10.1016/j.idm.2017.06.002>; M. G. Roberts and J. A. P. Heesterbeek, "A new method
for estimating the effort required to control an infectious disease", Proc. R. Soc. Lond. B 270
(2003), 1359–1364, equation (2.2) and Appendix A; Z. Shuai, J. A. P. Heesterbeek and
P. van den Driessche, "Extending the type reproduction number to infectious disease control
targeting contacts between types", J. Math. Biol. 67 (2013), 1067–1082, with its Erratum,
J. Math. Biol. 71 (2015), 255–257, which gives the correct form `T_S = ρ(K_S (I - K + K_S)⁻¹)`
(not the 2013 Eq. (2.1)); for targeting columns, J. W. Moon, Z. Shuai and P. van den Driessche,
Linear Algebra Appl. 451 (2014), 182–196, Section 5.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.TargetReproductionNumber

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open Domains.Biology.Epidemiology.HouseholdReproductionNumber (spectralRadiusReal)

variable {n : ℕ}

/-- The matrix `K_S` with `(K_S)_{ij} = k_{ij}` for `(i, j) ∈ S` and `0` otherwise. -/
noncomputable def targetedPart (K : Matrix (Fin n) (Fin n) ℝ) (S : Set (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => by classical exact if (i, j) ∈ S then K i j else 0

/-- The reproduction number `R₀ = ρ(K)` of a next-generation matrix `K`, its spectral radius, is the
next-generation reproduction number of the decomposition `F = K`, `V = I`. -/
theorem spectralRadiusReal_eq_R0 (K : Matrix (Fin n) (Fin n) ℝ) :
    spectralRadiusReal K = R0 K 1 := by
  simp [spectralRadiusReal, R0]

/-- The **target reproduction number** `T_S = ρ(K_S (I - K + K_S)⁻¹)` for the targeted entries
`S`: the next-generation reproduction number of the targeted infections `K_S` against the transfers
`I - K + K_S`. It is meaningful when `ρ(K - K_S) < 1`. -/
noncomputable def targetReproductionNumber (K : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (Fin n × Fin n)) : ℝ :=
  R0 (targetedPart K S) (1 - K + targetedPart K S)

/-- The projection `P_A = diag (1_A)` onto the set `A` of types. -/
noncomputable def typeProjection (A : Set (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => by classical exact if i ∈ A then 1 else 0

/-- The **type reproduction number** `T_A = ρ(P_A K (I - (I - P_A) K)⁻¹)` of Roberts and
Heesterbeek for the set `A` of types: `P_A K` keeps the rows of `K` of the types in `A` (the new
infections of those types, so it is the infections *of* the types in `A`, not those produced *by*
them) and `I - (I - P_A) K` is the transfer matrix through the remaining types. For `A = {i}`, a
nonnegative `K` and `ρ((I - P_i) K) < 1` it is `e_iᵀ K (I - (I - e_i e_iᵀ) K)⁻¹ e_i`. It is
meaningful when `ρ((I - P_A) K) < 1` (Roberts and Heesterbeek 2003, equation (2.2) and Appendix A;
the Erratum, J. Math. Biol. 71 (2015), 255–257, gives the target form
`ρ(K_S (I - K + K_S)⁻¹)`). -/
noncomputable def typeReproductionNumber (K : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n)) : ℝ :=
  R0 (typeProjection A * K) (1 - (1 - typeProjection A) * K)

/-- The entries of `K_S` are those of `K` on `S` and zero elsewhere. -/
theorem targetedPart_apply (K : Matrix (Fin n) (Fin n) ℝ) (S : Set (Fin n × Fin n))
    (i j : Fin n) [Decidable ((i, j) ∈ S)] :
    targetedPart K S i j = if (i, j) ∈ S then K i j else 0 := by
  unfold targetedPart
  simp only [Matrix.of_apply]
  congr

/-- Targeting every entry gives `K_S = K`. -/
theorem targetedPart_univ (K : Matrix (Fin n) (Fin n) ℝ) :
    targetedPart K Set.univ = K := by
  ext i j
  simp [targetedPart_apply]

/-- Targeting every entry makes the target reproduction number the reproduction number of `K`. -/
theorem targetReproductionNumber_univ (K : Matrix (Fin n) (Fin n) ℝ) :
    targetReproductionNumber K Set.univ = spectralRadiusReal K := by
  simp [targetReproductionNumber, spectralRadiusReal_eq_R0, targetedPart_univ]

/-- Targeting all entries of the rows of the types in `A` keeps those rows: `K_S = P_A K`. -/
theorem targetedPart_rows (K : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n)) :
    targetedPart K {p | p.1 ∈ A} = typeProjection A * K := by
  classical
  ext i j
  simp [targetedPart_apply, typeProjection, Matrix.diagonal_mul]

/-- Targeting all entries of the columns of the types in `A` keeps those columns: `K_S = K P_A`. -/
theorem targetedPart_columns (K : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n)) :
    targetedPart K {p | p.2 ∈ A} = K * typeProjection A := by
  classical
  ext i j
  simp [targetedPart_apply, typeProjection, Matrix.mul_diagonal]

/-- **Targeting the rows of the types in `A` gives the type reproduction number of `A`:**
`I - K + P_A K = I - (I - P_A) K`, so `T_S = T_A` for the set `S` of all entries of the rows
of `A`. -/
theorem targetReproductionNumber_rows (K : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n)) :
    targetReproductionNumber K {p | p.1 ∈ A} = typeReproductionNumber K A := by
  unfold targetReproductionNumber typeReproductionNumber
  rw [targetedPart_rows]
  congr 1
  rw [sub_mul, one_mul]
  abel

/-- Targeting no entry gives the target reproduction number `0` (a zero next-generation matrix). -/
theorem targetReproductionNumber_empty (K : Matrix (Fin n) (Fin n) ℝ) :
    targetReproductionNumber K ∅ = 0 := by
  have h : targetedPart K ∅ = 0 := by
    ext i j
    simp [targetedPart_apply]
  simp [targetReproductionNumber, h, R0]

end Domains.Biology.Epidemiology.TargetReproductionNumber
