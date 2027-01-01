/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import MathlibExt.Logic.SumOfSquaresCertificate
public import MathlibExt.RingTheory.MvPolynomial.RestrictTotalDegree
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Tensor forms and sum-of-squares bounds on the sphere

For even `q` the sphere equation uses the `q`th power of the norm: the linear functional
must kill multiples of `(∑ i, X i ^ 2) ^ (q / 2) - 1` within its domain. There are no Boolean
equations on the variables. The signs belong to the tensor entries, not the sphere coordinates.

## References

* [V. Bhattiprolu, V. Guruswami and E. Lee, *Sum-of-Squares Certificates for Maxima of Random
  Tensors on the Sphere* (arXiv:1605.00903v2, §2.2,
  pp. 4–5)][bhattiprolu2017tensors] (not read; unverified).
-/

@[expose] public section

namespace RandomTensorSoS

open MvPolynomial MathlibExt.Logic.SumOfSquaresCertificateWanted

variable {n d q : ℕ}

local notation "P[" n "]" => MvPolynomial (Fin n) ℝ

/-- Probability of `event` under independent uniform signs at the `n ^ d` ordered indices.
The bits `true` and `false` encode `1` and `-1`, respectively. -/
noncomputable def signProbability (n d : ℕ) (event : ((Fin d → Fin n) → ℝ) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter fun A : (Fin d → Fin n) → Bool =>
    event (BooleanCube.cubeVal ∘ A)).card : ℝ) / Fintype.card ((Fin d → Fin n) → Bool)

/-- The form `⟨A, x⊗ᵈ⟩`. Indices are ordered and repetitions are allowed. -/
noncomputable def form (A : (Fin d → Fin n) → ℝ) : P[n] :=
  ∑ I, C (A I) * ∏ j, X (I j)

/-- The supremum of the tensor form on the real Euclidean unit sphere, without absolute values.
In dimension zero the sphere is empty and the real supremum is zero. -/
noncomputable def sphereMax (A : (Fin d → Fin n) → ℝ) : ℝ :=
  sSup {v | ∃ x : Fin n → ℝ, (∑ i, x i ^ 2) = 1 ∧ eval x (form A) = v}

/-- The polynomial `‖x‖₂^q - 1` for even `q`, using the integer quotient `q / 2`. -/
noncomputable def sphereEquation (n q : ℕ) : P[n] :=
  (∑ i, X i ^ 2) ^ (q / 2) - 1

/-- A normalized linear functional on polynomials of degree at most `q` is a sphere
pseudo-expectation if it is nonnegative on squares of polynomials of degree at most `⌊q/2⌋`
and vanishes on every multiple of the sphere equation of total degree at most `q`.

Source: [V. Bhattiprolu, V. Guruswami and E. Lee, *Sum-of-Squares Certificates for Maxima of
Random Tensors on the Sphere* (arXiv:1605.00903v2, §2.2,
pp. 4–5)][bhattiprolu2017tensors] (not read; unverified). -/
def IsSpherePseudoExpectation (E : restrictTotalDegree (Fin n) ℝ q →ₗ[ℝ] ℝ) : Prop :=
  E ⟨1, one_mem_restrictTotalDegree q⟩ = 1 ∧
  (∀ (p : P[n]) (hp : 2 * p.totalDegree ≤ q), 0 ≤ E ⟨p ^ 2, pow_mem_restrictTotalDegree hp⟩) ∧
  ∀ (p : P[n]) (hp : (p * sphereEquation n q).totalDegree ≤ q),
    E ⟨p * sphereEquation n q, (mem_restrictTotalDegree _ _ _).mpr hp⟩ = 0

/-- A tensor of order `d ≤ q` gives a polynomial in the domain of a degree-`q`
pseudo-expectation. -/
theorem form_mem (A : (Fin d → Fin n) → ℝ) (hdq : d ≤ q) :
    form A ∈ restrictTotalDegree (Fin n) ℝ q := by
  apply (mem_restrictTotalDegree _ _ _).mpr
  apply totalDegree_finsetSum_le
  intro I _
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd ..).trans (by simpa using hdq)

/-- Objective values attained by degree-`q` pseudo-expectations for the sphere equation.
For even `q`, `IsGreatest (sosValues A hdq) B` expresses that the relaxation has maximum `B`.

Source: [V. Bhattiprolu, V. Guruswami and E. Lee, *Sum-of-Squares Certificates for Maxima of
Random Tensors on the Sphere* (arXiv:1605.00903v2,
§2.2)][bhattiprolu2017tensors] (not read; unverified). -/
noncomputable def sosValues (A : (Fin d → Fin n) → ℝ) (hdq : d ≤ q) : Set ℝ :=
  {v | ∃ E : restrictTotalDegree (Fin n) ℝ q →ₗ[ℝ] ℝ,
    IsSpherePseudoExpectation E ∧ E ⟨form A, form_mem A hdq⟩ = v}

/-- A degree-at-most-`q` sum-of-squares proof of `A(x) ≤ B` from the single equation
`(∑ i, x i ^ 2) ^ (q / 2) = 1`, with no inequality constraints. -/
def HasCertificate (A : (Fin d → Fin n) → ℝ) (q : ℕ) (B : ℝ) : Prop :=
  (sum_of_squares_certificate n 1 0 (fun _ => sphereEquation n q) Fin.elim0).val q
    (C B - form A)

/-- Evaluation at a unit vector gives a feasible objective value, for every `q ≥ d`. -/
theorem eval_mem_sosValues (A : (Fin d → Fin n) → ℝ) (hdq : d ≤ q) (x : Fin n → ℝ)
    (hx : (∑ i, x i ^ 2) = 1) : eval x (form A) ∈ sosValues A hdq := by
  let E := (aeval x : P[n] →ₐ[ℝ] ℝ).toLinearMap ∘ₗ (restrictTotalDegree (Fin n) ℝ q).subtype
  refine ⟨E, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [E]
  · intro p hp
    simpa [E] using sq_nonneg (eval x p)
  · intro p hp
    simp [E, sphereEquation, hx]
  · simp [E]

end RandomTensorSoS
