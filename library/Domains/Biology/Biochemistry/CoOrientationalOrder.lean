/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import MathlibExt.LinearAlgebra.Matrix.PlanarRotation
public import MathlibExt.LinearAlgebra.Matrix.SpectrumFinTwo
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Orientational and co-orientational order parameters

A family of fibers in the plane, such as the actin fibers of a cell, with orientation angles
`φ₁, …, φₙ` (`n ≥ 1`), is described by the unit pseudo-vectors `kᵢ = (cos φᵢ, sin φᵢ)`, which
are defined only up to sign: the angles matter modulo `π`. Their mean order tensor
`T = ⟨2 kᵢ kᵢᵀ⟩ - I`, where `⟨·⟩` is the average over `i`, is a real symmetric matrix, and the
orientational order parameter is its largest eigenvalue, `OOP = λmax(T)`. For two fiber families
`P = {pᵢ}` and `Q = {qᵢ}` at the same `n` sites, such as actin fibers and Z-lines, the relative
orientations `fᵢ = (pᵢ · qᵢ, p_{i,x} q_{i,y} - p_{i,y} q_{i,x})` give the co-orientational order
parameter `COOP = λmax(⟨2 fᵢ fᵢᵀ⟩ - I)` (Drew et al. 2015).

With `C = ⟨cos 2φᵢ⟩` and `S = ⟨sin 2φᵢ⟩`, `T = !![C, S; S, -C]`, whose largest eigenvalue is
`OOP = √(C² + S²)` (`Matrix.IsHermitian.lambdaMax_eq_of_eq_fin_two`). Averaging over pairs,
`C² + S² = 1 - 2 ⟨⟨sin² (φᵢ - φⱼ)⟩⟩`, so `0 ≤ OOP ≤ 1`, and `OOP = 1` exactly when all the angles
agree modulo `π`. Writing `(C, S) = OOP (cos 2ψ, sin 2ψ)` gives a mean orientation `ψ` whose
pseudo-vector is a director, an eigenvector of `T` for `OOP`. The relative orientations of
`pᵢ = (cos αᵢ, sin αᵢ)` and `qᵢ = (cos βᵢ, sin βᵢ)` are `fᵢ = (cos θᵢ, sin θᵢ)` with
`θᵢ = βᵢ - αᵢ`, so `COOP` is the `OOP` of the relative angles `θᵢ`; its invariance under sign
changes, swapping and rotation, and its normalization, follow.

## Main definitions

* `meanOrderTensor v`: the mean order tensor `⟨2 vᵢ vᵢᵀ⟩ - I` of planar vectors `vᵢ`.
* `orientationalOrderParameter φ`: the orientational order parameter of fiber angles `φᵢ`.
* `coOrientationalOrderParameter α β`: the co-orientational order parameter of two fiber
  families with angles `αᵢ` and `βᵢ`.

## Main results

* `orientational_and_co_orientational_order_parameters`: the matrix form of the mean order tensor,
  `OOP = √(⟨cos 2φᵢ⟩² + ⟨sin 2φᵢ⟩²)`, its range, the alignment case and an evenly spread
  example, directors, and invariance under sign changes and rotations; and for `COOP`, the
  relative angles, its closed form, its expression through a director, its invariance under sign
  changes, swapping and rotations, and its normalization.

## References

* N. K. Drew, M. A. Eagleson, D. B. Baldo, K. K. Parker and A. Grosberg, *Metrics for assessing
  cytoskeletal orientational correlations and consistency*, PLoS Comput. Biol. 11 (2015),
  e1004190, Results ("Theoretical Results"), Eqs. (1)–(8) and Theorems 1–3, and Supplemental
  Text S1. https://doi.org/10.1371/journal.pcbi.1004190
-/

@[expose] public section

open Matrix Real
open scoped BigOperators

namespace Domains.Biology.Biochemistry.CoOrientationalOrder

open MetaMathlibExt.Matrix (planarRotation)

variable {n : ℕ}

/-! ### Pseudo-vectors and the mean order tensor -/

/-- **Unit pseudo-vector of a planar fiber.** A fiber with orientation angle $\varphi$ has the unit
pseudo-vector $k = (\cos \varphi, \sin \varphi)$.

Source: as defined on the repository page `orientational-and-co-orientational-order.md` in the
folder `co-orientational-order-of-cytoskeletal-fibers/` of `graph/roadmap/Biology/biochemistry/`
`molecular-foundations/`, which credits [N. K. Drew, M. A. Eagleson, D. B. Baldo, K. K. Parker and
A. Grosberg, *Metrics for assessing cytoskeletal orientational correlations and
consistency*][Drew2015Metrics] (Results ("Theoretical Results"): the definitions (Eqs. (1)–(6)),
items 6 and 7 (Eqs. (8) and (7)), the invariance of `COOP` under sign changes and swapping
(Theorem 1) and under a rotation of `Q` (Theorem 2), and `COOP = 1` for a family compared with
itself (Theorem 3); it states that `OOP` ranges from `0`, for isotropic fibers, to `1`, for aligned
ones, and that `COOP` was designed to range between `0` and `1`. Its Supplemental Text S1 writes
`OOP = ⟨cos 2(φᵢ - ψ)⟩` for the angle `ψ` of a director, identifies `OOP` with
`√(⟨sin 2φᵢ⟩² + ⟨cos 2φᵢ⟩²)` and shows its invariance under sign changes) (not read; unverified). -/
noncomputable def pseudoVector (φ : ℝ) : Fin 2 → ℝ :=
  ![cos φ, sin φ]

/-- **Mean order tensor of a family of planar vectors.** For vectors `v₁, …, vₙ` in `ℝ²`, the
mean order tensor is the real `2 × 2` matrix `T = ⟨2 vᵢ vᵢᵀ⟩ - I`, where `vᵢ vᵢᵀ` is the outer
product of `vᵢ` with itself, `I` is the identity matrix and `⟨·⟩` is the average over `i`
(`𝔼 i`, which is `0` when `n = 0`).

Source: N. K. Drew et al., *Metrics for assessing cytoskeletal orientational correlations and
consistency*, PLoS Comput. Biol. 11 (2015), e1004190, Eqs. (1) and (5). -/
noncomputable def meanOrderTensor (v : Fin n → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (𝔼 i, (2 : ℝ) • vecMulVec (v i) (v i)) - 1

-- The entries `T_ab = 2 ⟨v_{i,a} v_{i,b}⟩ - δ_ab` of the mean order tensor.
theorem meanOrderTensor_apply (v : Fin n → Fin 2 → ℝ) (a b : Fin 2) :
    meanOrderTensor v a b = 2 * (𝔼 i, v i a * v i b) - (1 : Matrix (Fin 2) (Fin 2) ℝ) a b := by
  have h := map_expect (entryLinearMap ℚ≥0 ℝ a b) (fun i ↦ (2 : ℝ) • vecMulVec (v i) (v i))
    Finset.univ
  simp only [entryLinearMap_apply] at h
  rw [meanOrderTensor, Matrix.sub_apply, h]
  simp [vecMulVec_apply, Finset.mul_expect]

-- The mean order tensor as an explicit `2 × 2` matrix.
theorem meanOrderTensor_eq (v : Fin n → Fin 2 → ℝ) :
    meanOrderTensor v = !![2 * (𝔼 i, v i 0 ^ 2) - 1, 2 * (𝔼 i, v i 0 * v i 1);
      2 * (𝔼 i, v i 0 * v i 1), 2 * (𝔼 i, v i 1 ^ 2) - 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [meanOrderTensor_apply, sq, mul_comm]

-- The mean order tensor is symmetric.
theorem isHermitian_meanOrderTensor (v : Fin n → Fin 2 → ℝ) :
    (meanOrderTensor v).IsHermitian := by
  rw [meanOrderTensor_eq]
  refine IsHermitian.ext fun a b ↦ ?_
  fin_cases a <;> fin_cases b <;> simp

/-- **Relative orientation of two planar fibers.** For two fiber families at the same sites, with
unit pseudo-vectors $p_i$ and $q_i$ at the site $i$, the relative orientation of the two fibers at
that site is $f_i = (p_i \cdot q_i,\ p_{i,x} q_{i,y} - p_{i,y} q_{i,x})$.

Here the relative orientation $f = (p \cdot q,\ p_x q_y - p_y q_x)$ is defined for any two vectors
$p$ and $q$ of $\mathbb{R}^2$. Allowing vectors other than unit pseudo-vectors is introduced here;
the pseudo-vectors of two fibers at a site are the intended ones.

Source: as defined on the repository page `orientational-and-co-orientational-order.md` in the
folder `co-orientational-order-of-cytoskeletal-fibers/` of `graph/roadmap/Biology/biochemistry/`
`molecular-foundations/`, which credits [N. K. Drew, M. A. Eagleson, D. B. Baldo, K. K. Parker and
A. Grosberg, *Metrics for assessing cytoskeletal orientational correlations and
consistency*][Drew2015Metrics] (Results ("Theoretical Results"): the definitions (Eqs. (1)–(6)),
items 6 and 7 (Eqs. (8) and (7)), the invariance of `COOP` under sign changes and swapping
(Theorem 1) and under a rotation of `Q` (Theorem 2), and `COOP = 1` for a family compared with
itself (Theorem 3); it states that `OOP` ranges from `0`, for isotropic fibers, to `1`, for aligned
ones, and that `COOP` was designed to range between `0` and `1`. Its Supplemental Text S1 writes
`OOP = ⟨cos 2(φᵢ - ψ)⟩` for the angle `ψ` of a director, identifies `OOP` with
`√(⟨sin 2φᵢ⟩² + ⟨cos 2φᵢ⟩²)` and shows its invariance under sign changes) (not read; unverified). -/
noncomputable def relativeOrientation (p q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p ⬝ᵥ q, p 0 * q 1 - p 1 * q 0]

/-- **Orientational order parameter of planar fibers.** For fibers with orientation angles
`φ₁, …, φₙ` and unit pseudo-vectors `kᵢ = (cos φᵢ, sin φᵢ)`, the orientational order parameter
is `OOP = λmax(T)`, the largest eigenvalue (`Matrix.IsHermitian.lambdaMax`) of the mean order
tensor `T = ⟨2 kᵢ kᵢᵀ⟩ - I` of the `kᵢ` (`meanOrderTensor`).

Source: N. K. Drew et al., *Metrics for assessing cytoskeletal orientational correlations and
consistency*, PLoS Comput. Biol. 11 (2015), e1004190, Eqs. (1) and (2). -/
noncomputable def orientationalOrderParameter (φ : Fin n → ℝ) : ℝ :=
  (isHermitian_meanOrderTensor fun i ↦ pseudoVector (φ i)).lambdaMax

-- The field `F` of the relative orientations `fᵢ` of the pseudo-vectors `pᵢ = (cos αᵢ, sin αᵢ)`
-- and `qᵢ = (cos βᵢ, sin βᵢ)` of two fiber families at the same sites.
noncomputable def relativeField (α β : Fin n → ℝ) (i : Fin n) : Fin 2 → ℝ :=
  relativeOrientation (pseudoVector (α i)) (pseudoVector (β i))

/-- **Co-orientational order parameter of two planar fiber families.** For two fiber families
at the same `n` sites, with orientation angles `αᵢ` and `βᵢ` and unit pseudo-vectors
`pᵢ = (cos αᵢ, sin αᵢ)` and `qᵢ = (cos βᵢ, sin βᵢ)`, let
`fᵢ = (pᵢ · qᵢ, p_{i,x} q_{i,y} - p_{i,y} q_{i,x})` be their relative orientations
(`relativeField`). The co-orientational order parameter is `COOP = λmax(T_PQ)`, the largest
eigenvalue (`Matrix.IsHermitian.lambdaMax`) of the mean order tensor `T_PQ = ⟨2 fᵢ fᵢᵀ⟩ - I` of
the `fᵢ` (`meanOrderTensor`).

Source: N. K. Drew et al., *Metrics for assessing cytoskeletal orientational correlations and
consistency*, PLoS Comput. Biol. 11 (2015), e1004190, Eqs. (3)–(6). -/
noncomputable def coOrientationalOrderParameter (α β : Fin n → ℝ) : ℝ :=
  (isHermitian_meanOrderTensor (relativeField α β)).lambdaMax

/-! ### The largest eigenvalue of a mean order tensor -/

-- The largest eigenvalue of the mean order tensor of any planar vectors `vᵢ`:
-- `⟨v_{i,x}²⟩ + ⟨v_{i,y}²⟩ - 1 + √((⟨v_{i,x}²⟩ - ⟨v_{i,y}²⟩)² + 4 ⟨v_{i,x} v_{i,y}⟩²)`.
theorem lambdaMax_meanOrderTensor (v : Fin n → Fin 2 → ℝ) :
    (isHermitian_meanOrderTensor v).lambdaMax =
      (𝔼 i, v i 0 ^ 2) + (𝔼 i, v i 1 ^ 2) - 1 +
        √(((𝔼 i, v i 0 ^ 2) - 𝔼 i, v i 1 ^ 2) ^ 2 + 4 * (𝔼 i, v i 0 * v i 1) ^ 2) := by
  rw [(isHermitian_meanOrderTensor v).lambdaMax_eq_of_eq_fin_two (meanOrderTensor_eq v)]
  congr 1
  · ring
  · congr 1
    ring

-- `uᵀ T u = ⟨2 (vᵢ · u)²⟩ - u · u` for the mean order tensor `T` of the vectors `vᵢ`.
theorem dotProduct_meanOrderTensor_mulVec (v : Fin n → Fin 2 → ℝ) (u : Fin 2 → ℝ) :
    u ⬝ᵥ (meanOrderTensor v *ᵥ u) = (𝔼 i, 2 * (v i ⬝ᵥ u) ^ 2) - u ⬝ᵥ u := by
  have h : ∀ i, 2 * (v i ⬝ᵥ u) ^ 2 = 2 * u 0 ^ 2 * v i 0 ^ 2 +
      4 * u 0 * u 1 * (v i 0 * v i 1) + 2 * u 1 ^ 2 * v i 1 ^ 2 := by
    intro i
    simp only [dotProduct, Fin.sum_univ_two]
    ring
  simp_rw [h, Finset.expect_add_distrib, ← Finset.mul_expect]
  rw [meanOrderTensor_eq]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one]
  ring

-- Every unit eigenvector `u` of the mean order tensor of the vectors `vᵢ`, for an eigenvalue
-- `μ`, gives `μ = ⟨2 (vᵢ · u)²⟩ - 1`.
theorem eq_expect_of_mulVec_eq_smul (v : Fin n → Fin 2 → ℝ) {u : Fin 2 → ℝ} {μ : ℝ}
    (hu : u ⬝ᵥ u = 1) (h : meanOrderTensor v *ᵥ u = μ • u) :
    μ = (𝔼 i, 2 * (v i ⬝ᵥ u) ^ 2) - 1 := by
  have key := dotProduct_meanOrderTensor_mulVec v u
  rw [h, dotProduct_smul, hu, smul_eq_mul, mul_one] at key
  exact key

-- The mean order tensor has a unit eigenvector for its largest eigenvalue.
theorem exists_unit_eigenvector (v : Fin n → Fin 2 → ℝ) : ∃ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 ∧
    meanOrderTensor v *ᵥ u = (isHermitian_meanOrderTensor v).lambdaMax • u :=
  exists_dotProduct_self_eq_one_of_mem_spectrum
    (isHermitian_meanOrderTensor v).isGreatest_spectrum_lambdaMax.1

-- Changing the signs of the vectors leaves the mean order tensor unchanged.
theorem meanOrderTensor_smul (v : Fin n → Fin 2 → ℝ) {c : Fin n → ℝ} (hc : ∀ i, c i ^ 2 = 1) :
    meanOrderTensor (fun i ↦ c i • v i) = meanOrderTensor v := by
  ext a b
  simp only [meanOrderTensor_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  refine Finset.expect_congr rfl fun i _ ↦ ?_
  linear_combination (v i a * v i b) * hc i

/-! ### Pseudo-vectors and relative orientations -/

-- Turning a fiber by `π` flips its pseudo-vector: `k(φ + π) = -k(φ)`.
theorem pseudoVector_add_pi (φ : ℝ) : pseudoVector (φ + π) = -pseudoVector φ := by
  ext i
  fin_cases i <;> simp [pseudoVector, cos_add_pi, sin_add_pi]

-- The rotation matrix `R(ν)` turns the pseudo-vector of the angle `φ` into that of `φ + ν`.
theorem planarRotation_mulVec_pseudoVector (ν φ : ℝ) :
    planarRotation ν *ᵥ pseudoVector φ = pseudoVector (φ + ν) := by
  ext i
  fin_cases i <;>
    simp [MetaMathlibExt.Matrix.planarRotation, pseudoVector, mulVec, dotProduct,
      Fin.sum_univ_two, cos_add, sin_add] <;> ring

-- The relative orientation of the pseudo-vectors of `α` and `β` is the pseudo-vector of `β - α`.
theorem relativeOrientation_pseudoVector (α β : ℝ) :
    relativeOrientation (pseudoVector α) (pseudoVector β) = pseudoVector (β - α) := by
  ext i
  fin_cases i <;>
    simp [relativeOrientation, pseudoVector, dotProduct, Fin.sum_univ_two, cos_sub, sin_sub] <;>
    ring

-- The relative orientation is bilinear.
theorem relativeOrientation_smul (a b : ℝ) (p q : Fin 2 → ℝ) :
    relativeOrientation (a • p) (b • q) = (a * b) • relativeOrientation p q := by
  ext i
  fin_cases i <;> simp [relativeOrientation, dotProduct, Fin.sum_univ_two] <;> ring

/-! ### Invariance under sign changes, and the relative angles -/

-- Changing the signs of some pseudo-vectors `kᵢ` leaves the mean order tensor unchanged.
theorem meanOrderTensor_pseudoVector_of_eq_smul {φ φ' ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (h : ∀ i, pseudoVector (φ' i) = ε i • pseudoVector (φ i)) :
    meanOrderTensor (fun i ↦ pseudoVector (φ' i)) = meanOrderTensor (fun i ↦ pseudoVector (φ i)) :=
  (congrArg meanOrderTensor (funext h)).trans
    (meanOrderTensor_smul _ fun i ↦ by rcases hε i with h₁ | h₁ <;> rw [h₁] <;> norm_num)

-- Changing the signs of some pseudo-vectors `kᵢ` leaves `OOP` unchanged.
theorem orientationalOrderParameter_of_eq_smul {φ φ' ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (h : ∀ i, pseudoVector (φ' i) = ε i • pseudoVector (φ i)) :
    orientationalOrderParameter φ' = orientationalOrderParameter φ :=
  (isHermitian_meanOrderTensor _).lambdaMax_congr _ (meanOrderTensor_pseudoVector_of_eq_smul hε h)

-- The relative orientations of `pᵢ = (cos αᵢ, sin αᵢ)` and `qᵢ = (cos βᵢ, sin βᵢ)` are
-- `fᵢ = (cos θᵢ, sin θᵢ)`, for the relative angles `θᵢ = βᵢ - αᵢ`.
theorem relativeField_eq (α β : Fin n → ℝ) (i : Fin n) :
    relativeField α β i = ![cos (β i - α i), sin (β i - α i)] :=
  relativeOrientation_pseudoVector (α i) (β i)

-- `COOP` is the orientational order parameter of the relative angles `θᵢ = βᵢ - αᵢ`.
theorem coOrientationalOrderParameter_eq (α β : Fin n → ℝ) :
    coOrientationalOrderParameter α β = orientationalOrderParameter fun i ↦ β i - α i :=
  (isHermitian_meanOrderTensor _).lambdaMax_congr _
    (congrArg meanOrderTensor (funext (relativeField_eq α β)))

-- Changing the signs of some `pᵢ` and `qᵢ` leaves `COOP` unchanged.
theorem coOrientationalOrderParameter_of_eq_smul {α β α' β' ε δ : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ i, δ i = 1 ∨ δ i = -1)
    (hα : ∀ i, pseudoVector (α' i) = ε i • pseudoVector (α i))
    (hβ : ∀ i, pseudoVector (β' i) = δ i • pseudoVector (β i)) :
    coOrientationalOrderParameter α' β' = coOrientationalOrderParameter α β := by
  have h : relativeField α' β' = fun i ↦ (ε i * δ i) • relativeField α β i :=
    funext fun i ↦ by rw [relativeField, relativeField, hα, hβ, relativeOrientation_smul]
  have hsq : ∀ i, (ε i * δ i) ^ 2 = 1 := fun i ↦ by
    rcases hε i with h₁ | h₁ <;> rcases hδ i with h₂ | h₂ <;> rw [h₁, h₂] <;> norm_num
  exact (isHermitian_meanOrderTensor _).lambdaMax_congr _
    ((congrArg meanOrderTensor h).trans (meanOrderTensor_smul _ hsq))

/-! ### The orientational order parameter -/

variable [NeZero n]

-- With `n ≥ 1` fibers, `2 ⟨cos² φᵢ⟩ - 1 = ⟨cos 2φᵢ⟩`, `2 ⟨cos φᵢ sin φᵢ⟩ = ⟨sin 2φᵢ⟩` and
-- `2 ⟨sin² φᵢ⟩ - 1 = -⟨cos 2φᵢ⟩`, so the mean order tensor of their pseudo-vectors is
-- `!![⟨cos 2φᵢ⟩, ⟨sin 2φᵢ⟩; ⟨sin 2φᵢ⟩, -⟨cos 2φᵢ⟩]`.
theorem meanOrderTensor_pseudoVector (φ : Fin n → ℝ) :
    meanOrderTensor (fun i ↦ pseudoVector (φ i)) =
      !![𝔼 i, cos (2 * φ i), 𝔼 i, sin (2 * φ i); 𝔼 i, sin (2 * φ i), -𝔼 i, cos (2 * φ i)] := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  have hc : 2 * (𝔼 i, cos (φ i) ^ 2) - 1 = 𝔼 i, cos (2 * φ i) := by
    simp_rw [cos_two_mul, Finset.expect_sub_distrib, Finset.expect_const hne, Finset.mul_expect]
  have hs : 2 * (𝔼 i, cos (φ i) * sin (φ i)) = 𝔼 i, sin (2 * φ i) := by
    simp_rw [sin_two_mul, Finset.mul_expect]
    exact Finset.expect_congr rfl fun i _ ↦ by ring
  have hc' : 2 * (𝔼 i, sin (φ i) ^ 2) - 1 = -𝔼 i, cos (2 * φ i) := by
    have h : ∀ i, cos (2 * φ i) = 1 - 2 * sin (φ i) ^ 2 := fun i ↦ by
      rw [cos_two_mul, cos_sq']
      ring
    simp_rw [h, Finset.expect_sub_distrib, Finset.expect_const hne, ← Finset.mul_expect]
    ring
  rw [meanOrderTensor_eq]
  simp only [pseudoVector, cons_val_zero, cons_val_one]
  rw [hc, hs, hc']

-- `OOP = √(⟨cos 2φᵢ⟩² + ⟨sin 2φᵢ⟩²)`.
theorem orientationalOrderParameter_eq_sqrt (φ : Fin n → ℝ) :
    orientationalOrderParameter φ = √((𝔼 i, cos (2 * φ i)) ^ 2 + (𝔼 i, sin (2 * φ i)) ^ 2) := by
  rw [orientationalOrderParameter, (isHermitian_meanOrderTensor _).lambdaMax_eq_of_eq_fin_two
    (meanOrderTensor_pseudoVector φ)]
  have h₁ : ((𝔼 i, cos (2 * φ i)) + -𝔼 i, cos (2 * φ i)) / 2 = 0 := by ring
  have h₂ : (((𝔼 i, cos (2 * φ i)) - -𝔼 i, cos (2 * φ i)) / 2) ^ 2 =
      (𝔼 i, cos (2 * φ i)) ^ 2 := by ring
  rw [h₁, h₂, zero_add]

-- `⟨cos 2φᵢ⟩² + ⟨sin 2φᵢ⟩² = 1 - 2 ⟨⟨sin² (φᵢ - φⱼ)⟩⟩`, the average running over all pairs.
theorem sq_add_sq_expect_cos_sin (φ : Fin n → ℝ) :
    (𝔼 i, cos (2 * φ i)) ^ 2 + (𝔼 i, sin (2 * φ i)) ^ 2 =
      1 - 2 * 𝔼 i, 𝔼 j, sin (φ i - φ j) ^ 2 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  have key : ∀ i j, cos (2 * φ i) * cos (2 * φ j) + sin (2 * φ i) * sin (2 * φ j) =
      1 - 2 * sin (φ i - φ j) ^ 2 := by
    intro i j
    rw [← cos_sub, ← mul_sub, cos_two_mul, cos_sq']
    ring
  rw [sq, sq, Finset.expect_mul_expect, Finset.expect_mul_expect, ← Finset.expect_add_distrib]
  simp_rw [← Finset.expect_add_distrib, key, Finset.expect_sub_distrib, Finset.expect_const hne,
    Finset.mul_expect]

-- `OOP ≥ 0`.
theorem orientationalOrderParameter_nonneg (φ : Fin n → ℝ) : 0 ≤ orientationalOrderParameter φ := by
  rw [orientationalOrderParameter_eq_sqrt]
  exact sqrt_nonneg _

-- `OOP ≤ 1`.
theorem orientationalOrderParameter_le_one (φ : Fin n → ℝ) : orientationalOrderParameter φ ≤ 1 := by
  rw [orientationalOrderParameter_eq_sqrt, sqrt_le_one, sq_add_sq_expect_cos_sin]
  have : 0 ≤ 𝔼 i, 𝔼 j, sin (φ i - φ j) ^ 2 :=
    Finset.expect_nonneg fun i _ ↦ Finset.expect_nonneg fun j _ ↦ sq_nonneg _
  linarith

-- `OOP = 1` exactly when all the orientation angles agree modulo `π`.
theorem orientationalOrderParameter_eq_one_iff (φ : Fin n → ℝ) :
    orientationalOrderParameter φ = 1 ↔ ∃ θ : ℝ, ∀ i, ∃ m : ℤ, φ i = θ + m * π := by
  rw [orientationalOrderParameter_eq_sqrt, sqrt_eq_one, sq_add_sq_expect_cos_sin]
  have hE : ∀ E : ℝ, 1 - 2 * E = 1 ↔ E = 0 := fun E ↦ by constructor <;> intro h <;> linarith
  rw [hE, Finset.expect_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.expect_nonneg fun j _ ↦ sq_nonneg _)]
  simp_rw [Finset.expect_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (sin (φ _ - φ j)))]
  simp only [Finset.mem_univ, true_imp_iff, pow_eq_zero_iff two_ne_zero, sin_eq_zero_iff]
  constructor
  · intro h
    refine ⟨φ 0, fun i ↦ ?_⟩
    obtain ⟨m, hm⟩ := h i 0
    exact ⟨m, by linarith⟩
  · rintro ⟨θ, hθ⟩ i j
    obtain ⟨a, ha⟩ := hθ i
    obtain ⟨b, hb⟩ := hθ j
    exact ⟨a - b, by push_cast; linarith⟩

-- Rotating every fiber by the same angle `ν` leaves `OOP` unchanged.
theorem orientationalOrderParameter_add_const (φ : Fin n → ℝ) (ν : ℝ) :
    orientationalOrderParameter (fun i ↦ φ i + ν) = orientationalOrderParameter φ := by
  rw [orientationalOrderParameter_eq_sqrt, orientationalOrderParameter_eq_sqrt]
  congr 1
  have hc : 𝔼 i, cos (2 * (φ i + ν)) =
      (𝔼 i, cos (2 * φ i)) * cos (2 * ν) - (𝔼 i, sin (2 * φ i)) * sin (2 * ν) := by
    simp_rw [mul_add, cos_add, Finset.expect_sub_distrib, Finset.expect_mul]
  have hs : 𝔼 i, sin (2 * (φ i + ν)) =
      (𝔼 i, sin (2 * φ i)) * cos (2 * ν) + (𝔼 i, cos (2 * φ i)) * sin (2 * ν) := by
    simp_rw [mul_add, sin_add, Finset.expect_add_distrib, Finset.expect_mul]
  rw [hc, hs]
  linear_combination
    ((𝔼 i, cos (2 * φ i)) ^ 2 + (𝔼 i, sin (2 * φ i)) ^ 2) * cos_sq_add_sin_sq (2 * ν)

-- Reflecting every fiber, `φᵢ ↦ -φᵢ`, leaves `OOP` unchanged.
theorem orientationalOrderParameter_neg (φ : Fin n → ℝ) :
    orientationalOrderParameter (fun i ↦ -φ i) = orientationalOrderParameter φ := by
  rw [orientationalOrderParameter_eq_sqrt, orientationalOrderParameter_eq_sqrt]
  simp_rw [mul_neg, cos_neg, sin_neg, Finset.expect_neg_distrib, neg_sq]

-- `(⟨cos 2φᵢ⟩, ⟨sin 2φᵢ⟩) = OOP (cos 2ψ, sin 2ψ)` for some angle `ψ`.
theorem exists_expect_cos_sin_eq (φ : Fin n → ℝ) : ∃ ψ : ℝ,
    𝔼 i, cos (2 * φ i) = orientationalOrderParameter φ * cos (2 * ψ) ∧
      𝔼 i, sin (2 * φ i) = orientationalOrderParameter φ * sin (2 * ψ) := by
  set z : ℂ := ⟨𝔼 i, cos (2 * φ i), 𝔼 i, sin (2 * φ i)⟩
  have hz : ‖z‖ = orientationalOrderParameter φ := by
    rw [orientationalOrderParameter_eq_sqrt, Complex.norm_def, Complex.normSq_apply, sq, sq]
  refine ⟨Complex.arg z / 2, ?_, ?_⟩
  · rw [show 2 * (Complex.arg z / 2) = Complex.arg z by ring, ← hz, Complex.norm_mul_cos_arg]
  · rw [show 2 * (Complex.arg z / 2) = Complex.arg z by ring, ← hz, Complex.norm_mul_sin_arg]

-- The pseudo-vector `(cos ψ, sin ψ)` of a mean orientation `ψ` is a unit eigenvector of the mean
-- order tensor for `OOP`; rotating every fiber by `-ψ` makes the mean order tensor
-- `!![OOP, 0; 0, -OOP]`, with director `(1, 0)`.
theorem exists_director (φ : Fin n → ℝ) : ∃ ψ : ℝ,
    meanOrderTensor (fun i ↦ pseudoVector (φ i)) *ᵥ pseudoVector ψ =
        orientationalOrderParameter φ • pseudoVector ψ ∧
      meanOrderTensor (fun i ↦ pseudoVector (φ i - ψ)) =
        !![orientationalOrderParameter φ, 0; 0, -orientationalOrderParameter φ] := by
  obtain ⟨ψ, hc, hs⟩ := exists_expect_cos_sin_eq φ
  refine ⟨ψ, ?_, ?_⟩
  · rw [meanOrderTensor_pseudoVector, hc, hs]
    ext i
    fin_cases i
    · simp [pseudoVector, mulVec, dotProduct, Fin.sum_univ_two, cos_two_mul, sin_two_mul]
      linear_combination 2 * orientationalOrderParameter φ * cos ψ * sin_sq_add_cos_sq ψ
    · simp [pseudoVector, mulVec, dotProduct, Fin.sum_univ_two, cos_two_mul, sin_two_mul]
      ring
  · rw [meanOrderTensor_pseudoVector]
    have hc' : 𝔼 i, cos (2 * (φ i - ψ)) = orientationalOrderParameter φ := by
      simp_rw [mul_sub, cos_sub, Finset.expect_add_distrib, ← Finset.expect_mul, hc, hs]
      linear_combination (orientationalOrderParameter φ) * cos_sq_add_sin_sq (2 * ψ)
    have hs' : 𝔼 i, sin (2 * (φ i - ψ)) = 0 := by
      simp_rw [mul_sub, sin_sub, Finset.expect_sub_distrib, ← Finset.expect_mul, hc, hs]
      ring
    rw [hc', hs']

-- Rotating every pseudo-vector `kᵢ` by the same angle `ν` leaves `OOP` unchanged.
theorem orientationalOrderParameter_of_eq_rotation {φ φ' : Fin n → ℝ} {ν : ℝ}
    (h : ∀ i, pseudoVector (φ' i) = planarRotation ν *ᵥ pseudoVector (φ i)) :
    orientationalOrderParameter φ' = orientationalOrderParameter φ := by
  have h' : (fun i ↦ pseudoVector (φ' i)) = fun i ↦ pseudoVector (φ i + ν) :=
    funext fun i ↦ by rw [h, planarRotation_mulVec_pseudoVector]
  rw [← orientationalOrderParameter_add_const φ ν]
  exact (isHermitian_meanOrderTensor _).lambdaMax_congr _ (congrArg meanOrderTensor h')

-- For `n ≥ 2` evenly spread orientations `φᵢ = φ₀ + i π / n`, `i = 0, …, n - 1`, `OOP = 0`.
theorem orientationalOrderParameter_evenlySpaced (hn : 2 ≤ n) (φ₀ : ℝ) :
    orientationalOrderParameter (fun i : Fin n ↦ φ₀ + (i : ℕ) * π / n) = 0 := by
  have hn₀ : n ≠ 0 := by omega
  have hζ : ∑ k ∈ Finset.range n, Complex.exp (2 * π * Complex.I / n) ^ k = 0 :=
    (Complex.isPrimitiveRoot_exp n hn₀).geom_sum_eq_zero (by omega)
  have hterm : ∀ k : ℕ, Complex.exp (↑(2 * (φ₀ + k * π / n)) * Complex.I) =
      Complex.exp (↑(2 * φ₀) * Complex.I) * Complex.exp (2 * π * Complex.I / n) ^ k := by
    intro k
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : ∑ k ∈ Finset.range n, Complex.exp (↑(2 * (φ₀ + k * π / n)) * Complex.I) = 0 := by
    simp_rw [hterm, ← Finset.mul_sum, hζ, mul_zero]
  have hcos : ∑ i : Fin n, cos (2 * (φ₀ + (i : ℕ) * π / n)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ cos (2 * (φ₀ + k * π / n))) n]
    have h := congrArg Complex.re hsum
    simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] at h
    exact h
  have hsin : ∑ i : Fin n, sin (2 * (φ₀ + (i : ℕ) * π / n)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ sin (2 * (φ₀ + k * π / n))) n]
    have h := congrArg Complex.im hsum
    simp only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] at h
    exact h
  rw [orientationalOrderParameter_eq_sqrt, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, hcos, hsin]
  simp

/-! ### The co-orientational order parameter -/

-- Swapping the two families leaves `COOP` unchanged.
theorem coOrientationalOrderParameter_comm (α β : Fin n → ℝ) :
    coOrientationalOrderParameter β α = coOrientationalOrderParameter α β := by
  rw [coOrientationalOrderParameter_eq, coOrientationalOrderParameter_eq,
    ← orientationalOrderParameter_neg fun i ↦ β i - α i]
  congr 1
  funext i
  ring

-- Rotating every `pᵢ` by one angle `μ` and every `qᵢ` by one angle `ν` leaves `COOP` unchanged.
theorem coOrientationalOrderParameter_of_eq_rotation {α β α' β' : Fin n → ℝ} {μ ν : ℝ}
    (hα : ∀ i, pseudoVector (α' i) = planarRotation μ *ᵥ pseudoVector (α i))
    (hβ : ∀ i, pseudoVector (β' i) = planarRotation ν *ᵥ pseudoVector (β i)) :
    coOrientationalOrderParameter α' β' = coOrientationalOrderParameter α β := by
  have h : relativeField α' β' = fun i ↦ pseudoVector ((β i - α i) + (ν - μ)) := funext fun i ↦ by
    rw [relativeField, hα, hβ, planarRotation_mulVec_pseudoVector,
      planarRotation_mulVec_pseudoVector, relativeOrientation_pseudoVector]
    congr 1
    ring
  rw [coOrientationalOrderParameter_eq α β,
    ← orientationalOrderParameter_add_const (fun i ↦ β i - α i) (ν - μ)]
  exact (isHermitian_meanOrderTensor _).lambdaMax_congr _ (congrArg meanOrderTensor h)

-- A family compared with itself has `COOP = 1`.
theorem coOrientationalOrderParameter_self (α : Fin n → ℝ) :
    coOrientationalOrderParameter α α = 1 := by
  rw [coOrientationalOrderParameter_eq, orientationalOrderParameter_eq_one_iff]
  exact ⟨0, fun i ↦ ⟨0, by simp⟩⟩

-- `0 ≤ COOP ≤ 1`.
theorem coOrientationalOrderParameter_mem_Icc (α β : Fin n → ℝ) :
    0 ≤ coOrientationalOrderParameter α β ∧ coOrientationalOrderParameter α β ≤ 1 := by
  rw [coOrientationalOrderParameter_eq]
  exact ⟨orientationalOrderParameter_nonneg _, orientationalOrderParameter_le_one _⟩

/-! ### The page -/

/-- **Orientational and co-orientational order parameters of planar fibers.** Let `n ≥ 1`. For
fiber orientation angles `φ₁, …, φₙ`, with unit pseudo-vectors `kᵢ = (cos φᵢ, sin φᵢ)`, mean
order tensor `T = ⟨2 kᵢ kᵢᵀ⟩ - I` and orientational order parameter `OOP = λmax(T)`, where
`⟨·⟩` is the average over `i`:

1. `T = !![⟨cos 2φᵢ⟩, ⟨sin 2φᵢ⟩; ⟨sin 2φᵢ⟩, -⟨cos 2φᵢ⟩]` and
   `OOP = √(⟨cos 2φᵢ⟩² + ⟨sin 2φᵢ⟩²)`;
2. `0 ≤ OOP ≤ 1`, and `OOP = 1` if and only if the fibers are aligned: some angle `θ` has
   `φᵢ - θ ∈ πℤ` for every `i`; if `n ≥ 2`, the evenly spread angles `φ₀ + i π / n`,
   `i = 0, …, n - 1`, have `OOP = 0`;
3. some angle `ψ` has a pseudo-vector `(cos ψ, sin ψ)` that is an eigenvector of `T` for `OOP`,
   and the rotated angles `φᵢ - ψ` have mean order tensor `!![OOP, 0; 0, -OOP]`;
4. angles `φ'ᵢ` whose pseudo-vectors are `± kᵢ`, with any signs, have the same mean order tensor
   and the same `OOP`; angles `φ'ᵢ` whose pseudo-vectors are `R(ν) kᵢ`, for one rotation matrix
   `R(ν)` (`planarRotation ν`), have the same `OOP`.

For two fiber families at the same `n` sites, with orientation angles `αᵢ` and `βᵢ`, unit
pseudo-vectors `pᵢ = (cos αᵢ, sin αᵢ)` and `qᵢ = (cos βᵢ, sin βᵢ)`, relative orientations
`fᵢ = (pᵢ · qᵢ, p_{i,x} q_{i,y} - p_{i,y} q_{i,x})`, their mean order tensor
`T_PQ = ⟨2 fᵢ fᵢᵀ⟩ - I` and co-orientational order parameter `COOP = λmax(T_PQ)`:

5. `fᵢ = (cos θᵢ, sin θᵢ)` for the relative angles `θᵢ = βᵢ - αᵢ`, and `COOP` is the `OOP` of
   the angles `θᵢ`;
6. `COOP = ⟨f_{i,x}²⟩ + ⟨f_{i,y}²⟩ - 1 + √((⟨f_{i,x}²⟩ - ⟨f_{i,y}²⟩)² + 4 ⟨f_{i,x} f_{i,y}⟩²)`;
7. `T_PQ` has an eigenvector `n̂` with `n̂ · n̂ = 1` for the eigenvalue `COOP`, and every such
   `n̂` has `COOP = ⟨2 (fᵢ · n̂)²⟩ - 1`;
8. angles `α'ᵢ` and `β'ᵢ` whose pseudo-vectors are `p'ᵢ = ± pᵢ` and `q'ᵢ = ± qᵢ`, with any
   signs, or `p'ᵢ = R(μ) pᵢ` and `q'ᵢ = R(ν) qᵢ`, for one angle `μ` and one angle `ν`, have the
   same `COOP`, and swapping the two families leaves `COOP` unchanged;
9. `COOP = 1` when the two families have the same angles, and `0 ≤ COOP ≤ 1`.

Source: N. K. Drew, M. A. Eagleson, D. B. Baldo, K. K. Parker and A. Grosberg, *Metrics for
assessing cytoskeletal orientational correlations and consistency*, PLoS Comput. Biol. 11 (2015),
e1004190, Results ("Theoretical Results"): the definitions (Eqs. (1)–(6)), items 6 and 7
(Eqs. (8) and (7)), the invariance of `COOP` under sign changes and swapping (Theorem 1) and
under a rotation of `Q` (Theorem 2), and `COOP = 1` for a family compared with itself
(Theorem 3); it states that `OOP` ranges from `0`, for isotropic fibers, to `1`, for aligned
ones, and that `COOP` was designed to range between `0` and `1`. Its Supplemental Text S1 writes
`OOP = ⟨cos 2(φᵢ - ψ)⟩` for the angle `ψ` of a director, identifies `OOP` with
`√(⟨sin 2φᵢ⟩² + ⟨cos 2φᵢ⟩²)` and shows its invariance under sign changes. -/
theorem orientational_and_co_orientational_order_parameters (φ α β : Fin n → ℝ) :
    meanOrderTensor (fun i ↦ pseudoVector (φ i)) =
        !![𝔼 i, cos (2 * φ i), 𝔼 i, sin (2 * φ i); 𝔼 i, sin (2 * φ i), -𝔼 i, cos (2 * φ i)] ∧
      orientationalOrderParameter φ = √((𝔼 i, cos (2 * φ i)) ^ 2 + (𝔼 i, sin (2 * φ i)) ^ 2) ∧
      (0 ≤ orientationalOrderParameter φ ∧ orientationalOrderParameter φ ≤ 1) ∧
      (orientationalOrderParameter φ = 1 ↔ ∃ θ : ℝ, ∀ i, ∃ m : ℤ, φ i = θ + m * π) ∧
      (2 ≤ n → ∀ φ₀ : ℝ,
        orientationalOrderParameter (fun i : Fin n ↦ φ₀ + (i : ℕ) * π / n) = 0) ∧
      (∃ ψ : ℝ, meanOrderTensor (fun i ↦ pseudoVector (φ i)) *ᵥ pseudoVector ψ =
          orientationalOrderParameter φ • pseudoVector ψ ∧
        meanOrderTensor (fun i ↦ pseudoVector (φ i - ψ)) =
          !![orientationalOrderParameter φ, 0; 0, -orientationalOrderParameter φ]) ∧
      (∀ φ' ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
        (∀ i, pseudoVector (φ' i) = ε i • pseudoVector (φ i)) →
        meanOrderTensor (fun i ↦ pseudoVector (φ' i)) =
            meanOrderTensor (fun i ↦ pseudoVector (φ i)) ∧
          orientationalOrderParameter φ' = orientationalOrderParameter φ) ∧
      (∀ (φ' : Fin n → ℝ) (ν : ℝ),
        (∀ i, pseudoVector (φ' i) = planarRotation ν *ᵥ pseudoVector (φ i)) →
        orientationalOrderParameter φ' = orientationalOrderParameter φ) ∧
      (∀ i, relativeField α β i = ![cos (β i - α i), sin (β i - α i)]) ∧
      coOrientationalOrderParameter α β = orientationalOrderParameter (fun i ↦ β i - α i) ∧
      coOrientationalOrderParameter α β =
        (𝔼 i, relativeField α β i 0 ^ 2) + (𝔼 i, relativeField α β i 1 ^ 2) - 1 +
          √(((𝔼 i, relativeField α β i 0 ^ 2) - 𝔼 i, relativeField α β i 1 ^ 2) ^ 2 +
            4 * (𝔼 i, relativeField α β i 0 * relativeField α β i 1) ^ 2) ∧
      (∃ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 ∧
        meanOrderTensor (relativeField α β) *ᵥ u = coOrientationalOrderParameter α β • u) ∧
      (∀ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 →
        meanOrderTensor (relativeField α β) *ᵥ u = coOrientationalOrderParameter α β • u →
        coOrientationalOrderParameter α β = (𝔼 i, 2 * (relativeField α β i ⬝ᵥ u) ^ 2) - 1) ∧
      (∀ α' β' ε δ : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) → (∀ i, δ i = 1 ∨ δ i = -1) →
        (∀ i, pseudoVector (α' i) = ε i • pseudoVector (α i)) →
        (∀ i, pseudoVector (β' i) = δ i • pseudoVector (β i)) →
        coOrientationalOrderParameter α' β' = coOrientationalOrderParameter α β) ∧
      coOrientationalOrderParameter β α = coOrientationalOrderParameter α β ∧
      (∀ (α' β' : Fin n → ℝ) (μ ν : ℝ),
        (∀ i, pseudoVector (α' i) = planarRotation μ *ᵥ pseudoVector (α i)) →
        (∀ i, pseudoVector (β' i) = planarRotation ν *ᵥ pseudoVector (β i)) →
        coOrientationalOrderParameter α' β' = coOrientationalOrderParameter α β) ∧
      coOrientationalOrderParameter α α = 1 ∧
      (0 ≤ coOrientationalOrderParameter α β ∧ coOrientationalOrderParameter α β ≤ 1) :=
  ⟨meanOrderTensor_pseudoVector φ, orientationalOrderParameter_eq_sqrt φ,
    ⟨orientationalOrderParameter_nonneg φ, orientationalOrderParameter_le_one φ⟩,
    orientationalOrderParameter_eq_one_iff φ,
    fun hn φ₀ ↦ orientationalOrderParameter_evenlySpaced hn φ₀, exists_director φ,
    fun _ _ hε h ↦ ⟨meanOrderTensor_pseudoVector_of_eq_smul hε h,
      orientationalOrderParameter_of_eq_smul hε h⟩,
    fun _ _ h ↦ orientationalOrderParameter_of_eq_rotation h, relativeField_eq α β,
    coOrientationalOrderParameter_eq α β, lambdaMax_meanOrderTensor _, exists_unit_eigenvector _,
    fun _ hu h ↦ eq_expect_of_mulVec_eq_smul _ hu h,
    fun _ _ _ _ hε hδ hα hβ ↦ coOrientationalOrderParameter_of_eq_smul hε hδ hα hβ,
    coOrientationalOrderParameter_comm α β,
    fun _ _ _ _ hα hβ ↦ coOrientationalOrderParameter_of_eq_rotation hα hβ,
    coOrientationalOrderParameter_self α, coOrientationalOrderParameter_mem_Icc α β⟩

end Domains.Biology.Biochemistry.CoOrientationalOrder
