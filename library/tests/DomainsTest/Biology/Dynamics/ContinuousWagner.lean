/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.ContinuousWagner
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for continuous Wagner network development and viability

The one-gene network with weight `1 / 2` and gain `1`: response values and strict growth at
`±1`, the `tanh` identity at the realized input, the derivative bound at zero, cube
preservation on a nonzero vector, the normalized squared distance `1 / 16` of two distinct
cube points, the contraction bound, convergence and viability of the trajectory, and the
absence of nonzero fixed points. The above-threshold one-gene network with weight `1` and
gain `4`: a nonzero fixed point in `(0, 1)` from the intermediate value theorem and the
threshold necessity `1 ≤ 2 * ‖W‖₂`. The below-threshold two-gene swap network with
off-diagonal weights `1 / 2` and gain `1`: the operator norm bound, contraction,
convergence and viability on a genuine matrix norm.

Source: M. O. Carneiro, C. H. Taubes and D. L. Hartl, "Model transcriptional networks with
continuously varying expression levels", BMC Evolutionary Biology 11 (2011), 363,
Background and Methods, Equations (1)–(3), and Results and Discussion,
https://doi.org/10.1186/1471-2148-11-363.
-/

namespace DomainsTest.Biology.Dynamics.ContinuousWagner

open WantedExt.Biology.ContinuousWagnerWanted
open Filter
open scoped Topology

/-- The one-gene test network with weight `1 / 2`. -/
private noncomputable def W1 : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 2]

/-- A nonzero test expression vector with coordinate `1 / 2`. -/
private noncomputable def S1 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 => (1 / 2 : ℝ))

/-- The weight of the test network. -/
private theorem W1_apply : W1 0 0 = 1 / 2 := rfl

/-- The coordinate of the test vector. -/
private theorem S1_apply : S1 0 = 1 / 2 := rfl

/-- The test network is admissible. -/
private theorem admissible_W1 : AdmissibleNetwork W1 := by
  simp only [AdmissibleNetwork, Fin.forall_fin_one]
  rw [W1_apply]
  norm_num [Set.mem_Icc]

/-- The test vector lies in the expression cube. -/
private theorem S1_mem : S1 ∈ expressionCube 1 := by
  simp only [expressionCube, Set.mem_ofPred_eq, Fin.forall_fin_one]
  rw [S1_apply]
  norm_num [Set.mem_Icc]

/-- Zero lies in the expression cube. -/
private theorem zero_mem_cube : (0 : EuclideanSpace ℝ (Fin 1)) ∈ expressionCube 1 := by
  simp only [expressionCube, Set.mem_ofPred_eq, Fin.forall_fin_one]
  rw [show ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 from rfl]
  norm_num [Set.mem_Icc]

/-- The operator norm of the test network is at most `1 / 2`. -/
private theorem opNorm_W1 :
    ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) W1‖ ≤ 1 / 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hcoord : (((Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) W1)) v) 0
      = (1 / 2) * v 0 := by
    have h : ((((Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) W1)) v) 0)
        = ∑ j, W1 0 j * v j :=
      congrFun (Matrix.ofLp_toEuclideanCLM W1 v) 0
    rw [h]
    simp only [Fin.sum_univ_one]
    rw [W1_apply]
  have hnormv : ‖v‖ ^ 2 = (v 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_one]
  have hsq : ‖(Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) W1) v‖ ^ 2
      = ((1 / 2) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_one]
    rw [hcoord]
    linear_combination (-1 / 4) * hnormv
  have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  cases hcases with
  | inl h => linarith
  | inr h =>
    have h1 : (0 : ℝ) ≤ ‖(Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) W1) v‖ :=
      norm_nonneg _
    have h2 : (0 : ℝ) ≤ ‖v‖ := norm_nonneg _
    linarith

/-- The test network is below the contraction threshold. -/
private theorem contraction_W1 :
    (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) W1‖ < 1 := by
  have h := opNorm_W1
  have hnn := norm_nonneg (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) W1)
  linarith

/-- The `tanh` identity for the test response. -/
private theorem tanh_W1 : ∀ x, response 1 x = Real.tanh (1 * x / 2) :=
  (continuousWagner_development_and_viability 1 (by norm_num) 1 (by norm_num) W1
    admissible_W1).1

/-- Oddness of the test response. -/
private theorem odd_W1 : ∀ x, response 1 (-x) = -response 1 x :=
  (continuousWagner_development_and_viability 1 (by norm_num) 1 (by norm_num) W1
    admissible_W1).2.1

/-- Strict monotonicity of the test response. -/
private theorem mono_W1 : StrictMono (response 1) :=
  (continuousWagner_development_and_viability 1 (by norm_num) 1 (by norm_num) W1
    admissible_W1).2.2.1

/-- The range of the test response. -/
private theorem range_W1 : Set.range (response 1) = Set.Ioo (-1) 1 :=
  (continuousWagner_development_and_viability 1 (by norm_num) 1 (by norm_num) W1
    admissible_W1).2.2.2.1

/-- Differentiability and the derivative bound for the test response. -/
private theorem deriv_W1 :
    Differentiable ℝ (response 1) ∧ ∀ x, |deriv (response 1) x| ≤ 1 / 2 :=
  (continuousWagner_development_and_viability 1 (by norm_num) 1 (by norm_num) W1
    admissible_W1).2.2.2.2.1

/-- Development preserves the cube on the test network. -/
private theorem mapsTo_W1 :
    Set.MapsTo (development 1 W1) (expressionCube 1) (expressionCube 1) :=
  (continuousWagner_development_and_viability 1 (by norm_num) 1 (by norm_num) W1
    admissible_W1).2.2.2.2.2.1

/-- The normalized squared distance bound on the test cube. -/
private theorem nsd_W1 : ∀ X ∈ expressionCube 1, ∀ Y ∈ expressionCube 1,
    normalizedSquaredDistance X Y ∈ Set.Icc 0 1 :=
  (continuousWagner_development_and_viability 1 (by norm_num) 1 (by norm_num) W1
    admissible_W1).2.2.2.2.2.2.1

/-- The contraction conclusion on the test network. -/
private theorem contracting_W1 : ContractingWith
    (Real.toNNReal ((1 / 2 : ℝ)
      * ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) W1‖))
    (development 1 W1) :=
  ((continuousWagner_development_and_viability 1 (by norm_num) 1 (by norm_num) W1
    admissible_W1).2.2.2.2.2.2.2.1 contraction_W1).1

/-- Zero is the unique fixed point of the test development. -/
private theorem fixedPt_iff_W1 (S : EuclideanSpace ℝ (Fin 1)) :
    Function.IsFixedPt (development 1 W1) S ↔ S = 0 :=
  ((continuousWagner_development_and_viability 1 (by norm_num) 1 (by norm_num) W1
    admissible_W1).2.2.2.2.2.2.2.1 contraction_W1).2.1 S

/-- Test trajectories converge to zero and pass every viability test. -/
private theorem convVia_W1 (S₀ : EuclideanSpace ℝ (Fin 1)) (hS₀ : S₀ ∈ expressionCube 1) :
    Tendsto (trajectory 1 W1 S₀) atTop (𝓝 0) ∧
    ∀ τ : ℕ, 0 < τ → ∀ σ : ℝ, 0 < σ →
      ∃ T : ℕ, τ ≤ T ∧
        (∀ t, T ≤ t → rollingVariation (trajectory 1 W1 S₀) τ t < σ) ∧
        ∀ Lmax, T ≤ Lmax → Viable (trajectory 1 W1 S₀) τ σ Lmax :=
  ((continuousWagner_development_and_viability 1 (by norm_num) 1 (by norm_num) W1
    admissible_W1).2.2.2.2.2.2.2.1 contraction_W1).2.2 S₀ hS₀

/-- The threshold necessity on the test network. -/
private theorem nonzero_W1 : ∀ S ∈ expressionCube 1,
    Function.IsFixedPt (development 1 W1) S → S ≠ 0 →
    1 ≤ (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) W1‖ :=
  (continuousWagner_development_and_viability 1 (by norm_num) 1 (by norm_num) W1
    admissible_W1).2.2.2.2.2.2.2.2

/-- Oddness forces the test response to vanish at zero. -/
private theorem response_zero_W1 : response 1 0 = 0 := by
  have h := odd_W1 0
  rw [neg_zero] at h
  linarith

/-- The test response grows strictly from `-1` to `1`. -/
private theorem response_strict_W1 : response 1 (-1) < response 1 1 :=
  mono_W1 (by norm_num)

/-- The test response at `1` lies strictly inside `(-1, 1)`. -/
private theorem response_mem_W1 : response 1 1 ∈ Set.Ioo (-1) 1 := by
  have hmem : response 1 1 ∈ Set.range (response 1) := Set.mem_range_self _
  rwa [range_W1] at hmem

/-- The test response satisfies the `tanh` identity at the realized input. -/
private theorem response_tanh_W1 : response 1 (1 / 4) = Real.tanh (1 * (1 / 4) / 2) :=
  tanh_W1 (1 / 4)

/-- The test response derivative at zero respects the gain bound. -/
private theorem deriv_bound_W1 : |deriv (response 1) 0| ≤ 1 / 2 :=
  deriv_W1.2 0

/-- One developmental step of the test vector stays in the cube. -/
private theorem development_mem_W1 : development 1 W1 S1 ∈ expressionCube 1 :=
  mapsTo_W1 S1_mem

/-- The developmental step of the test vector applies the response to `1 / 4`. -/
private theorem development_value_W1 :
    (development 1 W1 S1) 0 = response 1 (1 / 4) := by
  have h : (development 1 W1 S1) 0 = response 1 (∑ j, W1 0 j * S1 j) := rfl
  rw [h]
  congr 1
  simp only [Fin.sum_univ_one]
  rw [W1_apply, S1_apply]
  norm_num

/-- The developmental step equals `tanh` of the scaled realized input. -/
private theorem development_tanh_W1 :
    (development 1 W1 S1) 0 = Real.tanh (1 * (1 / 4) / 2) := by
  rw [development_value_W1]
  exact response_tanh_W1

/-- The normalized squared distance of two distinct cube points lies in `[0, 1]`. -/
private theorem nsd_mem_W1 :
    normalizedSquaredDistance S1 0 ∈ Set.Icc (0 : ℝ) 1 :=
  nsd_W1 S1 S1_mem 0 zero_mem_cube

/-- The normalized squared distance of the test points is `1 / 16`. -/
private theorem nsd_value_W1 : normalizedSquaredDistance S1 0 = 1 / 16 := by
  have h : normalizedSquaredDistance S1 0
      = (∑ i, (S1 i - (0 : EuclideanSpace ℝ (Fin 1)) i) ^ 2) / (4 * ((1 : ℕ) : ℝ)) :=
    rfl
  rw [h]
  simp only [Fin.sum_univ_one]
  rw [S1_apply, show ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 from rfl]
  norm_num

/-- Zero is a fixed point of the test development. -/
private theorem fixed_zero_W1 :
    Function.IsFixedPt (development 1 W1) 0 :=
  (fixedPt_iff_W1 0).mpr rfl

/-- The test network has no nonzero fixed point in the cube. -/
private theorem no_nonzero_fixed_W1 (S : EuclideanSpace ℝ (Fin 1))
    (hS : S ∈ expressionCube 1) (hfix : Function.IsFixedPt (development 1 W1) S)
    (hne : S ≠ 0) : False := by
  have hle := nonzero_W1 S hS hfix hne
  linarith [contraction_W1]

/-- The test trajectory stays in the expression cube. -/
private theorem trajectory_mem_W1 (t : ℕ) :
    trajectory 1 W1 S1 t ∈ expressionCube 1 := by
  induction t with
  | zero =>
    have h : trajectory 1 W1 S1 0 = S1 := rfl
    rw [h]
    exact S1_mem
  | succ n ih =>
    have h : trajectory 1 W1 S1 (n + 1)
        = development 1 W1 (trajectory 1 W1 S1 n) := by
      simp only [trajectory]
      exact Function.iterate_succ_apply' _ _ _
    rw [h]
    exact mapsTo_W1 ih

/-- The test trajectory eventually enters the open unit ball. -/
private theorem eventually_bounded_W1 :
    ∀ᶠ t in Filter.atTop, ‖trajectory 1 W1 S1 t‖ < 1 := by
  have hconv := (convVia_W1 S1 S1_mem).1
  have h := (Metric.tendsto_nhds.mp hconv) 1 one_pos
  simpa [dist_eq_norm] using h

/-- The test trajectory is viable at the default window and tolerance. -/
private theorem viable_default_W1 :
    ∃ Lmax, Viable (trajectory 1 W1 S1) 10 (1 / 10000) Lmax := by
  have hvia := (convVia_W1 S1 S1_mem).2 10 (by norm_num) (1 / 10000) (by norm_num)
  obtain ⟨T, _, _, hLmax⟩ := hvia
  exact ⟨T, hLmax T le_rfl⟩

/-- The above-threshold one-gene test network with weight `1`. -/
private noncomputable def W2 : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- The weight of the above-threshold test network. -/
private theorem W2_apply : W2 0 0 = 1 := rfl

/-- The above-threshold test network is admissible. -/
private theorem admissible_W2 : AdmissibleNetwork W2 := by
  simp only [AdmissibleNetwork, Fin.forall_fin_one]
  rw [W2_apply]
  norm_num [Set.mem_Icc]

/-- `tanh` at `1` exceeds `1 / 2`, since `e ≥ 2` gives `e² > 3`. -/
private theorem tanh_one_gt : (1 / 2 : ℝ) < Real.tanh 1 := by
  have hE2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hEpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hEE : Real.exp 1 * (Real.exp 1)⁻¹ = 1 :=
    mul_inv_cancel₀ (ne_of_gt hEpos)
  have hEinv_pos : (0 : ℝ) < (Real.exp 1)⁻¹ := inv_pos.mpr hEpos
  have hEinv_le : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hE2) hEinv_pos.le
    rw [sub_mul, hEE] at h
    linarith
  have hdenom : (0 : ℝ) < Real.exp 1 + (Real.exp 1)⁻¹ :=
    add_pos hEpos hEinv_pos
  rw [Real.tanh_eq, Real.exp_neg, lt_div_iff₀ hdenom]
  linarith [hE2, hEinv_le, hEinv_pos]

/-- The hyperbolic tangent is continuous. -/
private theorem continuous_tanh : Continuous Real.tanh := by
  have htanh_eq : Real.tanh = Real.sinh / Real.cosh :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [htanh_eq]
  exact Real.continuous_sinh.div Real.continuous_cosh
    (fun x => ne_of_gt (Real.cosh_pos x))

/-- `tanh (2 * ·)` has a fixed point in `(0, 1)`. -/
private theorem exists_fixed_tanh :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, Real.tanh (2 * x) = x := by
  have hcont : ContinuousOn (fun x : ℝ => Real.tanh (2 * x) - x)
      (Set.Icc (1 / 2) 1) :=
    ((continuous_tanh.comp (continuous_const.mul continuous_id)).sub
      continuous_id).continuousOn
  have hg1 : (fun x : ℝ => Real.tanh (2 * x) - x) 1 < 0 := by
    have h := Real.tanh_lt_one 2
    norm_num at h ⊢
    linarith
  have hghalf : (0 : ℝ) < (fun x : ℝ => Real.tanh (2 * x) - x) (1 / 2) := by
    have h := tanh_one_gt
    norm_num at h ⊢
    linarith
  have hmem : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => Real.tanh (2 * x) - x) 1)
      ((fun x : ℝ => Real.tanh (2 * x) - x) (1 / 2)) :=
    ⟨hg1, hghalf⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_Ioo' (by norm_num) hcont hmem
  obtain ⟨hc_lo, hc_hi⟩ := Set.mem_Ioo.mp hc_mem
  refine ⟨c, ⟨lt_trans (by norm_num) hc_lo, hc_hi⟩, ?_⟩
  have hc0 : Real.tanh (2 * c) - c = 0 := hc_eq
  linarith

/-- The `tanh` identity for the above-threshold response. -/
private theorem tanh_W2 : ∀ x, response 4 x = Real.tanh (4 * x / 2) :=
  (continuousWagner_development_and_viability 1 (by norm_num) 4 (by norm_num) W2
    admissible_W2).1

/-- A one-gene expression vector with coordinate `x`. -/
private noncomputable def S2 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 => x)

/-- The coordinate of the parametrized test vector. -/
private theorem S2_apply (x : ℝ) : S2 x 0 = x := rfl

/-- The parametrized test vector lies in the expression cube. -/
private theorem S2_mem (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    S2 x ∈ expressionCube 1 := by
  simp only [expressionCube, Set.mem_ofPred_eq, Fin.forall_fin_one]
  rw [S2_apply, Set.mem_Icc]
  obtain ⟨hx_lo, hx_hi⟩ := Set.mem_Ioo.mp hx
  constructor <;> linarith

/-- A fixed point of `tanh (2 * ·)` gives a fixed point of the test development. -/
private theorem S2_fixed (x : ℝ) (hx : Real.tanh (2 * x) = x) :
    Function.IsFixedPt (development 4 W2) (S2 x) := by
  have hresp : ∀ y, response 4 y = Real.tanh (2 * y) := by
    intro y
    rw [tanh_W2 y]
    congr 1
    ring
  have h0 : (development 4 W2 (S2 x)) 0 = (S2 x) 0 := by
    have h : (development 4 W2 (S2 x)) 0
        = response 4 (∑ j, W2 0 j * (S2 x) j) := rfl
    rw [h]
    simp only [Fin.sum_univ_one]
    rw [W2_apply, S2_apply, one_mul, hresp, hx]
  change development 4 W2 (S2 x) = S2 x
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  exact h0

/-- The parametrized test vector is nonzero. -/
private theorem S2_ne (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : S2 x ≠ 0 := by
  intro h
  have h0 : (S2 x) 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
    congrArg (fun v => v 0) h
  rw [S2_apply, show ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 from rfl] at h0
  obtain ⟨hx_lo, _⟩ := Set.mem_Ioo.mp hx
  linarith

/-- The threshold necessity on the above-threshold test network. -/
private theorem necessity_W2 (x : ℝ) (hx_mem : x ∈ Set.Ioo (0 : ℝ) 1)
    (hx_fix : Real.tanh (2 * x) = x) :
    1 ≤ 2 * ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) W2‖ := by
  have h := (continuousWagner_development_and_viability 1 (by norm_num) 4 (by norm_num)
    W2 admissible_W2).2.2.2.2.2.2.2.2 (S2 x) (S2_mem x hx_mem) (S2_fixed x hx_fix)
    (S2_ne x hx_mem)
  have h2 : (4 : ℝ) / 2 = 2 := by norm_num
  rw [h2] at h
  exact h

/-- Threshold necessity witnessed on the above-threshold test network. -/
private theorem threshold_necessity_W2 :
    1 ≤ 2 * ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) W2‖ := by
  obtain ⟨x, hx_mem, hx_fix⟩ := exists_fixed_tanh
  exact necessity_W2 x hx_mem hx_fix

/-- The test network lies above the contraction threshold. -/
private theorem above_threshold_W2 :
    ¬ ((4 : ℝ) / 2) * ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) W2‖ < 1 := by
  have h2 : (4 : ℝ) / 2 = 2 := by norm_num
  rw [h2]
  have h := threshold_necessity_W2
  linarith

/-- The two-gene swap test network with off-diagonal weights `1 / 2`. -/
private noncomputable def W3 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]

/-- A test expression vector with coordinates `1 / 2` and `-1 / 3`. -/
private noncomputable def S3 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, -1 / 3]

/-- The `(0, 0)` entry of the swap test network. -/
private theorem W3_apply_00 : W3 0 0 = 0 := rfl

/-- The `(0, 1)` entry of the swap test network. -/
private theorem W3_apply_01 : W3 0 1 = 1 / 2 := rfl

/-- The `(1, 0)` entry of the swap test network. -/
private theorem W3_apply_10 : W3 1 0 = 1 / 2 := rfl

/-- The `(1, 1)` entry of the swap test network. -/
private theorem W3_apply_11 : W3 1 1 = 0 := rfl

/-- The first coordinate of the two-gene test vector. -/
private theorem S3_apply_0 : S3 0 = 1 / 2 := rfl

/-- The second coordinate of the two-gene test vector. -/
private theorem S3_apply_1 : S3 1 = -1 / 3 := rfl

/-- The swap test network is admissible. -/
private theorem admissible_W3 : AdmissibleNetwork W3 := by
  simp only [AdmissibleNetwork, Fin.forall_fin_two]
  rw [W3_apply_00, W3_apply_01, W3_apply_10, W3_apply_11]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [Set.mem_Icc]

/-- The test vector lies in the two-gene expression cube. -/
private theorem S3_mem : S3 ∈ expressionCube 2 := by
  simp only [expressionCube, Set.mem_ofPred_eq, Fin.forall_fin_two]
  rw [S3_apply_0, S3_apply_1]
  norm_num [Set.mem_Icc]

/-- The operator norm of the swap test network is at most `1 / 2`. -/
private theorem opNorm_W3 :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W3‖ ≤ 1 / 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hcoord0 : (((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W3)) v) 0
      = v 1 / 2 := by
    have h : ((((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W3)) v) 0)
        = ∑ j, W3 0 j * v j :=
      congrFun (Matrix.ofLp_toEuclideanCLM W3 v) 0
    rw [h]
    simp only [Fin.sum_univ_two]
    rw [W3_apply_00, W3_apply_01]
    ring
  have hcoord1 : (((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W3)) v) 1
      = v 0 / 2 := by
    have h : ((((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W3)) v) 1)
        = ∑ j, W3 1 j * v j :=
      congrFun (Matrix.ofLp_toEuclideanCLM W3 v) 1
    rw [h]
    simp only [Fin.sum_univ_two]
    rw [W3_apply_10, W3_apply_11]
    ring
  have hnormv : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
  have hsq : ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W3) v‖ ^ 2
      = ((1 / 2) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    rw [hcoord0, hcoord1]
    linear_combination (-1 / 4) * hnormv
  have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  cases hcases with
  | inl h => linarith
  | inr h =>
    have h1 : (0 : ℝ) ≤ ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W3) v‖ :=
      norm_nonneg _
    have h2 : (0 : ℝ) ≤ ‖v‖ := norm_nonneg _
    linarith

/-- The swap test network is below the contraction threshold. -/
private theorem contraction_W3 :
    (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W3‖ < 1 := by
  have h := opNorm_W3
  have hnn := norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W3)
  linarith

/-- Development preserves the cube on the swap test network. -/
private theorem mapsTo_W3 :
    Set.MapsTo (development 1 W3) (expressionCube 2) (expressionCube 2) :=
  (continuousWagner_development_and_viability 2 (by norm_num) 1 (by norm_num) W3
    admissible_W3).2.2.2.2.2.1

/-- The contraction conclusion on the swap test network. -/
private theorem contracting_W3 : ContractingWith
    (Real.toNNReal ((1 / 2 : ℝ)
      * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W3‖))
    (development 1 W3) :=
  ((continuousWagner_development_and_viability 2 (by norm_num) 1 (by norm_num) W3
    admissible_W3).2.2.2.2.2.2.2.1 contraction_W3).1

/-- Zero is the unique fixed point of the swap test development. -/
private theorem fixedPt_iff_W3 (S : EuclideanSpace ℝ (Fin 2)) :
    Function.IsFixedPt (development 1 W3) S ↔ S = 0 :=
  ((continuousWagner_development_and_viability 2 (by norm_num) 1 (by norm_num) W3
    admissible_W3).2.2.2.2.2.2.2.1 contraction_W3).2.1 S

/-- Swap test trajectories converge to zero and pass every viability test. -/
private theorem convVia_W3 (S₀ : EuclideanSpace ℝ (Fin 2)) (hS₀ : S₀ ∈ expressionCube 2) :
    Tendsto (trajectory 1 W3 S₀) atTop (𝓝 0) ∧
    ∀ τ : ℕ, 0 < τ → ∀ σ : ℝ, 0 < σ →
      ∃ T : ℕ, τ ≤ T ∧
        (∀ t, T ≤ t → rollingVariation (trajectory 1 W3 S₀) τ t < σ) ∧
        ∀ Lmax, T ≤ Lmax → Viable (trajectory 1 W3 S₀) τ σ Lmax :=
  ((continuousWagner_development_and_viability 2 (by norm_num) 1 (by norm_num) W3
    admissible_W3).2.2.2.2.2.2.2.1 contraction_W3).2.2 S₀ hS₀

/-- One developmental step of the swap test vector stays in the cube. -/
private theorem development_mem_W3 : development 1 W3 S3 ∈ expressionCube 2 :=
  mapsTo_W3 S3_mem

/-- Zero is a fixed point of the swap test development. -/
private theorem fixed_zero_W3 :
    Function.IsFixedPt (development 1 W3) 0 :=
  (fixedPt_iff_W3 0).mpr rfl

/-- The swap test trajectory converges to zero. -/
private theorem tendsto_W3 :
    Tendsto (trajectory 1 W3 S3) atTop (𝓝 0) :=
  (convVia_W3 S3 S3_mem).1

/-- The swap test trajectory is viable at the default window and tolerance. -/
private theorem viable_default_W3 :
    ∃ Lmax, Viable (trajectory 1 W3 S3) 10 (1 / 10000) Lmax := by
  have hvia := (convVia_W3 S3 S3_mem).2 10 (by norm_num) (1 / 10000) (by norm_num)
  obtain ⟨T, _, _, hLmax⟩ := hvia
  exact ⟨T, hLmax T le_rfl⟩

end DomainsTest.Biology.Dynamics.ContinuousWagner
