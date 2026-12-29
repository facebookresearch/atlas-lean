/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.OUMeanInconsistency
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Tests for the stationary OU mean on bounded trees -/

@[expose] public section

open Phylogenetics.OrnsteinUhlenbeck Matrix

-- Zero innovations on a path of total length five attenuate the root by exp (-5α).
example (α z : ℝ) : pathResponse α (fun _ : Unit => 0) [(2, ()), (3, ())] z =
    Real.exp (-5 * α) * z := by
  simp only [pathResponse, add_zero, ← mul_assoc, ← Real.exp_add]
  rw [show -α * 3 + -α * 2 = -5 * α by ring]

-- At zero tip distance the stationary variance is recovered, even for a singleton.
example (α γ : ℝ) : treeCov α γ (fun _ _ : Unit => 0) () () = γ := by
  simp [treeCov]

-- A singleton star has just the root-to-tip marginal variance, independently of the height and fit.
example {α β T γ : ℝ} (hT : 0 < T) (hβ : 0 < β) :
    let d := fun i j : Fin 1 => if i = j then (0 : ℝ) else 2 * T
    let w := meanWeights (treeCov β 1 d)
    w = (fun _ => 1) ∧ w ⬝ᵥ (treeCov α γ d *ᵥ w) = γ := by
  simpa using finite_star_equality (Fin 1) hT hβ α γ

-- The cited wrong rate really is positive and differs from the true one; its weights and
-- quadratic variance are evaluated with the *working* and *true* matrices, respectively.
example : let α := Real.log 2 / 2
    let d := fun (i j : Fin 2) => if i = j then (0 : ℝ) else 2
    let w := meanWeights (treeCov (Real.log 2) 1 d)
    Real.log 2 ≠ α ∧ w 0 = 1 / 2 ∧ w 1 = 1 / 2 ∧ w ⬝ᵥ (treeCov α 1 d *ᵥ w) = 3 / 4 := by
  obtain ⟨hw, hv, _, _, hne⟩ := two_tip_star_equality (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  exact ⟨hne, congrFun hw 0, congrFun hw 1, hv⟩

open ProbabilityTheory MeasureTheory

-- The bound 1 need not be attained: permit the first n+1 tips to sit at height 1 - 1/(n+1).
-- Only their finite-dimensional sampling laws are supplied; both directions concern the entire
-- infinite observation, not the restriction to one prefix.
open scoped NNReal in
example {E Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {γ : ℝ≥0} (hγ : γ ≠ 0) (p : (n : ℕ) → ↥(Finset.Iic n) → List (ℝ × E))
    (hp : ∀ n i, ((p n i).map Prod.fst).sum = 1 - 1 / ((n : ℝ) + 1))
    (noise : E → Ω → ℝ) (hn : ∀ e, Measurable (noise e))
    (L : ℝ → Measure (ℕ → ℝ)) [∀ m, IsProbabilityMeasure (L m)]
    (hlaw : ∀ m n, (L m).map (Finset.Iic n).restrict = ((gaussianReal 0 γ).prod Q).map
      (fun (x : ℝ × Ω) i => m + pathResponse 1 (noise · x.2) (p n i) x.1)) :
    L 0 ≪ L 1 ∧ L 1 ≪ L 0 := by
  have hb (n : ℕ) : 1 - 1 / ((n : ℝ) + 1) ≤ 1 := sub_le_self _ (by positivity)
  exact ⟨bounded_tip_law_absolutelyContinuous Q hγ one_pos hb p hp noise hn L hlaw 0 1,
    bounded_tip_law_absolutelyContinuous Q hγ one_pos hb p hp noise hn L hlaw 1 0⟩

-- Realize the counterexample with a nondegenerate bivariate Gaussian.
example (m : EuclideanSpace ℝ (Fin 2)) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := of fun i j => if i = j then 1 else 1 / 2
    let d := fun (i j : Fin 2) => if i = j then (0 : ℝ) else 2
    Var[fun x : EuclideanSpace ℝ (Fin 2) => ∑ i, meanWeights (treeCov (Real.log 2) 1 d) i * x i;
      multivariateGaussian m S] = 3 / 4 := by
  intro S d
  have hs : S.PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j; simp [S, conjTranspose_apply, eq_comm]
    · intro x
      simp [S, mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  apply variance_two_tip_star (fun i (x : EuclideanSpace ℝ (Fin 2)) => x i)
  · intro i
    exact (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian (μ := m) (i := i) hs)
  · intro i j
    rw [covariance_eval_multivariateGaussian hs]
    by_cases hij : i = j
    · simp [S, treeCov, hij]
    · norm_num [S, treeCov, hij, show -(Real.log 2 / 2) * 2 = -Real.log 2 by ring,
        Real.exp_neg, Real.exp_log]
  · exact Real.log_pos (by norm_num)
