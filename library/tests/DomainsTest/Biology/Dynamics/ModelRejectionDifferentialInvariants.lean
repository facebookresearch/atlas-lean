/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ModelRejectionDifferentialInvariants

/-! Tests for `Domains.Biology.Dynamics.ModelRejectionDifferentialInvariants`.

* The invariant `-ẏ = c y` of `y = e^{-t}` with `c = 1` gives a solvable system at any times.
* With exact data (`A' = A`, `b' = b`) the augmented-matrix test gives `σ_{n+1}([A, b]) = 0` for a
  solvable system `b = A κ` (here `A` is a column of ones and `b = 2 A`).
* For `m ≤ n` the test is uninformative: `σ_{n+1}([A, b]) = 0` for every `A`, `b`.
* The first-order expansion of the coordinate `φ(x') = x'₀` at `x₀ = 3`, `z₀ = 1` has the
  derivative `x₀ z₀ = 3` at `ε = 0`.
* The hypotheses of `pvalue_bound_of_tail` are satisfiable: with zero noise on a point mass the
  Gaussian tail hypotheses hold and the conclusion is the bound for the exact data.
* The hypotheses of the Gaussian noise model are satisfiable: the coordinate matrix on the product
  of standard Gaussian laws is a standard Gaussian matrix, and `A' = A + ε C ∘ Z` satisfies
  `IsHadamardNoise`.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
open Domains.Biology.Dynamics.ModelRejectionDifferentialInvariants

namespace DomainsTest.Biology.Dynamics.ModelRejectionDifferentialInvariants

/-- The invariant `e^{-t} = c e^{-t}` with `c = 1` of `y = e^{-t}` (`-ẏ = c y`) holds at all
times, so the data system is solvable. -/
example :
    dataMatrix (fun _ : Fin 1 => fun t => Real.exp (-t)) ![0, 1 / 2, 1] *ᵥ (fun _ => 1) =
      dataVector (fun t => Real.exp (-t)) ![0, 1 / 2, 1] :=
  solvable_of_invariant (c := fun _ => 1) (fun t => by simp) _

private abbrev colOnes : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => 1

/-- The exact data `b = 2 A` is in the range of `A`. -/
private lemma colOnes_solvable : ∃ κ : Fin 1 → ℝ, colOnes *ᵥ κ = ![2, 2] :=
  ⟨fun _ => 2, by ext j; fin_cases j <;> simp [colOnes, Matrix.mulVec, dotProduct]⟩

private abbrev bVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]

/-- With exact data the second singular value of `[A, b]` vanishes, as the augmented-matrix test
(with zero noise) gives `σ_2 ≤ ‖[0, 0]‖ = 0`. -/
example : (Matrix.toEuclideanLin (augment colOnes ![2, 2])).singularValues 1 = 0 := by
  have h := (augmented_test (m := 2) (n := 1) colOnes colOnes bVec bVec colOnes_solvable).1
  have h0 : augment (colOnes - colOnes) (bVec - bVec).ofLp = 0 := by
    rw [WithLp.ofLp_sub, ← augment_sub]
    exact sub_self _
  rw [h0, norm_zero] at h
  exact le_antisymm h (LinearMap.singularValues_nonneg _ _)

/-- With `m = 1 ≤ n = 1` the test is uninformative: `σ_2([a, b]) = 0` for any `1 × 2` matrix. -/
example (a b : ℝ) :
    (Matrix.toEuclideanLin
      (augment (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => a) ![b])).singularValues 1 = 0 :=
  singularValue_augment_eq_zero_of_le le_rfl _ _

/-- The first-order expansion of the coordinate `φ(x') = x'₀ = (1 + ε z₀) x₀` at `x₀ = 3`,
`z₀ = 1` has the derivative `x₀ z₀ = 3` at `ε = 0`. -/
example : HasDerivAt (fun ε : ℝ => (fun x : Fin 1 → ℝ => x 0) (fun _ => (1 + ε * 1) * 3)) 3 0 := by
  have h := taylor_multiplicative_noise (fun x : Fin 1 → ℝ => x 0) (fun _ => 3) (fun _ => 1)
    (differentiableAt_apply 0 _)
  convert h using 1
  simp [(hasFDerivAt_apply (0 : Fin 1) (fun _ : Fin 1 => (3 : ℝ))).fderiv]

/-- The standard Gaussian matrix exists: the coordinate matrix on the product of standard Gaussian
laws has independent standard normal entries. -/
private lemma isStdGaussianMatrix_coordinates (m n : ℕ) :
    IsStdGaussianMatrix (Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 1)
      (fun ω : Fin m × Fin n → ℝ => Matrix.of fun i j => ω (i, j)) where
  hasLaw i j :=
    ⟨(measurable_pi_apply (i, j)).aemeasurable,
      (measurePreserving_eval (fun _ : Fin m × Fin n => gaussianReal 0 1) (i, j)).map_eq⟩
  indep := iIndepFun_pi (fun _ => aemeasurable_id)

/-- The Gaussian noise model is satisfiable: `A' = A + ε C ∘ Z` with the standard Gaussian matrix
of coordinates satisfies `IsHadamardNoise`. -/
example (m n : ℕ) (ε : ℝ) (C A : Matrix (Fin m) (Fin n) ℝ) :
    IsHadamardNoise (Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 1) ε C
      (fun ω : Fin m × Fin n → ℝ => Matrix.of fun i j => ω (i, j)) A
      (fun ω => A + ε • (C ⊙ Matrix.of fun i j => ω (i, j))) :=
  ⟨isStdGaussianMatrix_coordinates m n, fun _ => add_sub_cancel_left _ _⟩

/-- The noise scale of a matrix of ones is its larger dimension: the squared norm of the longer
line. -/
example : noiseScale (Matrix.of fun (_ : Fin 2) (_ : Fin 3) => (1 : ℝ)) = 3 := by
  simp [noiseScale]
  norm_num

/-- With no noise the tail of the norm of a zero matrix on a point mass is bounded by any factor
`K ≥ 1` times a Gaussian tail. -/
private lemma dirac_tail_zero {M : Type*} [NormedAddCommGroup M] (t K s : ℝ) (ht : 0 ≤ t)
    (hK : 1 ≤ K) :
    (Measure.dirac ()) {_ω : Unit | t ≤ ‖(0 : M)‖} ≤
      ENNReal.ofReal (K * Real.exp (-(t ^ 2) / (2 * s))) := by
  rcases ht.eq_or_lt with h | h
  · subst h
    simp only [norm_zero, le_refl, Set.ofPred_true, measure_univ, neg_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero, mul_one]
    exact ENNReal.one_le_ofReal.2 hK
  · simp [h.not_ge]

/-- The hypotheses of `pvalue_bound_of_tail` are satisfiable: with no noise (`Z = 0`, `Z_b = 0`) on
a point mass the Gaussian tail hypotheses hold, and the conclusion is the `p`-value bound for the
exact data. -/
example (m n : ℕ) (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hnull : ∃ κ : Fin n → ℝ, A *ᵥ κ = b) (C : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (x : ℝ) (hx : 0 ≤ x) :
    (Measure.dirac ()) {_ω : Unit |
        x ≤ (Matrix.toEuclideanLin (augment A b)).singularValues n} ≤
      ENNReal.ofReal ((m + n) * Real.exp (-(x ^ 2) / (8 * 1 ^ 2 * noiseScale C)) +
        (m + 1) * Real.exp (-(x ^ 2) / (8 * 1 ^ 2 *
          noiseScale (Matrix.of fun j (_ : Fin 1) => c j : Matrix (Fin m) (Fin 1) ℝ)))) := by
  refine pvalue_bound_of_tail A b hnull (Measure.dirac ()) (ε := 1) one_pos C
    (fun _ => 0) (fun _ => A) (fun _ => by simp) c (fun _ _ => 0) (fun _ => b)
    (fun _ _ => by simp) (fun t ht => ?_) (fun t ht => ?_) hx
  · simpa using dirac_tail_zero (M := Matrix (Fin m) (Fin n) ℝ) t ((m : ℝ) + n)
      (noiseScale C) ht (by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
  · refine (le_of_eq (congrArg (Measure.dirac ()) ?_)).trans
      (dirac_tail_zero (M := Matrix (Fin m) (Fin 1) ℝ) t ((m : ℝ) + 1)
        (noiseScale (Matrix.of fun j (_ : Fin 1) => c j : Matrix (Fin m) (Fin 1) ℝ)) ht (by
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          linarith))
    ext ω
    have h0 : (Matrix.of fun (_ : Fin m) (_ : Fin 1) => (0 : ℝ)) = 0 := rfl
    simp [h0]

end DomainsTest.Biology.Dynamics.ModelRejectionDifferentialInvariants
