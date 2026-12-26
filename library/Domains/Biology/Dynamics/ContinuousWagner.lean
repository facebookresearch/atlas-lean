/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Continuous Wagner network development and viability

The continuous Wagner response with gain `a`, the developmental map of a regulatory network,
expression trajectories, the normalized squared distance, rolling means and variations, and
the viability criterion. For positive gain, the response is a bounded odd strictly increasing
sigmoid with derivative bounded by `a / 2`, and development preserves the expression cube.
Below the stability threshold `(a / 2) ‖W‖₂ < 1`, development contracts with unique fixed
point zero; every trajectory from the cube converges to zero, and for every positive window
and tolerance it passes the viability test for all sufficiently large horizons `Lmax`, while
any nonzero fixed point requires `(a / 2) ‖W‖₂ ≥ 1`.

No entry bound `W i j ∈ [-1, 1]` (`AdmissibleNetwork W`) is needed for these response,
contraction, and viability properties.

Source: M. O. Carneiro, C. H. Taubes and D. L. Hartl, "Model transcriptional networks with
continuously varying expression levels", BMC Evolutionary Biology 11 (2011), 363,
Background and Methods, Equations (1)–(3), and Results and Discussion,
https://doi.org/10.1186/1471-2148-11-363.
-/

@[expose] public section

namespace WantedExt.Biology.ContinuousWagnerWanted

open Filter
open scoped Topology

/-- Expression vectors with each coordinate in `[-1, 1]`, equipped with the Euclidean norm. -/
def expressionCube (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {S | ∀ i, S i ∈ Set.Icc (-1) 1}

/-- Each regulatory weight lies in `[-1, 1]`. -/
def AdmissibleNetwork {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j, W i j ∈ Set.Icc (-1) 1

/-- The continuous Wagner response with gain `a`, `f_a(x) = 2 / (1 + e^{-a x}) - 1`. -/
noncomputable def response (a x : ℝ) : ℝ :=
  2 / (1 + Real.exp (-a * x)) - 1

/-- One discrete developmental step, applying the response to each weighted input. -/
noncomputable def development {N : ℕ} (a : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (S : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i => response a (∑ j, W i j * S j))

/-- The expression trajectory `S_t`, the `t`-fold iterate of one developmental step
(`development a W`) started from `S₀` at time zero. -/
noncomputable def trajectory {N : ℕ} (a : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (S₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (development a W)^[t] S₀

/-- Squared coordinate distance divided by `4N`; the model assumes `N > 0`. -/
noncomputable def normalizedSquaredDistance {N : ℕ}
    (X Y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∑ i, (X i - Y i) ^ 2) / (4 * (N : ℝ))

/-- Mean of the last `τ` vectors, at times `t + 1 - τ, …, t`, for `0 < τ ≤ t`. -/
noncomputable def rollingMean {N : ℕ} (S : ℕ → EuclideanSpace ℝ (Fin N))
    (τ t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (1 / (τ : ℝ)) • ∑ k ∈ Finset.range τ, S (t + 1 - τ + k)

/-- The displayed variation formula: `τ + 1` distances at times `t - τ, …, t`,
divided by `τ`. Only complete windows, with `τ ≤ t`, are used for viability; at `τ = 0` the
division gives `0`, by the convention `x / 0 = 0`. -/
noncomputable def rollingVariation {N : ℕ} (S : ℕ → EuclideanSpace ℝ (Fin N))
    (τ t : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (τ + 1),
    normalizedSquaredDistance (S (t - τ + k)) (rollingMean S τ t)) / (τ : ℝ)

/-- A complete window passes the strict variation test by the developmental horizon.
The simulation defaults are `τ = 10`, `σ = 10⁻⁴`, and `Lmax = 100`. -/
def Viable {N : ℕ} (S : ℕ → EuclideanSpace ℝ (Fin N)) (τ : ℕ := 10)
    (σ : ℝ := 1 / 10000) (Lmax : ℕ := 100) : Prop :=
  ∃ t, τ ≤ t ∧ t ≤ Lmax ∧ rollingVariation S τ t < σ

/-- The response equals `tanh` of the scaled input. -/
private theorem response_eq_tanh (a x : ℝ) :
    response a x = Real.tanh (a * x / 2) := by
  have hE : 0 < Real.exp (a * x / 2) := Real.exp_pos _
  have hEne : Real.exp (a * x / 2) ≠ 0 := ne_of_gt hE
  have hEE : Real.exp (a * x / 2) * (Real.exp (a * x / 2))⁻¹ = 1 :=
    mul_inv_cancel₀ hEne
  have h2 : -a * x = -(a * x / 2) + -(a * x / 2) := by ring
  unfold response
  rw [Real.tanh_eq, h2, Real.exp_add, Real.exp_neg]
  set E := Real.exp (a * x / 2) with hEdef
  set u := E⁻¹ with hudef
  have hD1 : (1 : ℝ) + u * u ≠ 0 := by
    have hupos : (0 : ℝ) ≤ u * u := mul_self_nonneg u
    have h1 : (0 : ℝ) < 1 + u * u := by linarith
    exact ne_of_gt h1
  have hD2 : E + u ≠ 0 := by
    have hu : (0 : ℝ) < u := by
      rw [hudef]
      exact inv_pos.mpr hE
    exact ne_of_gt (add_pos hE hu)
  have hLHS : (2 : ℝ) / (1 + u * u) - 1 = (1 - u * u) / (1 + u * u) := by
    rw [eq_div_iff hD1, sub_mul, div_mul_cancel₀ _ hD1, one_mul]
    ring
  rw [hLHS, div_eq_div_iff hD1 hD2]
  linear_combination (-2 * u) * hEE

/-- The response is odd. -/
private theorem response_neg (a x : ℝ) : response a (-x) = -response a x := by
  rw [response_eq_tanh, response_eq_tanh, show a * -x / 2 = -(a * x / 2) by ring,
    Real.tanh_neg]

/-- The response vanishes at zero. -/
private theorem response_zero (a : ℝ) : response a 0 = 0 := by
  have h := response_neg a 0
  rw [neg_zero] at h
  linarith

/-- `tanh` as a quotient of `sinh` and `cosh`. -/
private theorem tanh_div : Real.tanh = Real.sinh / Real.cosh := by
  funext x
  exact Real.tanh_eq_sinh_div_cosh x

/-- The derivative of `tanh` is the inverse squared `cosh`. -/
private theorem deriv_tanh_eq (x : ℝ) :
    deriv Real.tanh x = 1 / (Real.cosh x) ^ 2 := by
  have hcosh : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  have hcosh2 : (Real.cosh x) ^ 2 ≠ 0 := pow_ne_zero 2 hcosh
  have hcs : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  rw [tanh_div, deriv_div Real.differentiableAt_sinh Real.differentiableAt_cosh hcosh,
    Real.deriv_sinh, Real.deriv_cosh, div_eq_div_iff hcosh2 hcosh2]
  linear_combination (Real.cosh x ^ 2) * hcs

/-- `tanh` is differentiable everywhere. -/
private theorem differentiable_tanh : Differentiable ℝ Real.tanh := by
  rw [tanh_div]
  apply Differentiable.div Real.differentiable_sinh Real.differentiable_cosh
  intro x
  exact ne_of_gt (Real.cosh_pos x)

/-- `tanh` is strictly monotone, since its derivative is positive. -/
private theorem strictMono_tanh : StrictMono Real.tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [deriv_tanh_eq]
  positivity

/-- For positive gain, the response is strictly monotone. -/
private theorem strictMono_response (a : ℝ) (ha : 0 < a) :
    StrictMono (response a) := by
  have hcomp : response a = Real.tanh ∘ fun x => a * x / 2 :=
    funext (response_eq_tanh a)
  rw [hcomp]
  apply StrictMono.comp strictMono_tanh
  intro x y hxy
  simp only
  have h := mul_lt_mul_of_pos_left hxy ha
  linarith

/-- For positive gain, the response maps onto `(-1, 1)`. -/
private theorem range_response (a : ℝ) (ha : 0 < a) :
    Set.range (response a) = Set.Ioo (-1) 1 := by
  have hane : a ≠ 0 := ne_of_gt ha
  apply Set.eq_of_subset_of_subset
  · intro y hy
    obtain ⟨x, rfl⟩ := hy
    rw [response_eq_tanh]
    exact ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  · intro y hy
    refine ⟨2 * Real.artanh y / a, ?_⟩
    rw [response_eq_tanh]
    have hax : a * (2 * Real.artanh y / a) / 2 = Real.artanh y := by
      field_simp
    rw [hax]
    exact Real.tanh_artanh hy

/-- The scaling map `x ↦ a * x / 2` has derivative `a / 2`. -/
private theorem hasDerivAt_linear (a x : ℝ) :
    HasDerivAt (fun x : ℝ => a * x / 2) (a / 2) x := by
  have hfun : (fun x : ℝ => a * x / 2) = fun x => (a / 2) * x := by
    funext y
    ring
  rw [hfun]
  simpa using (hasDerivAt_id x).const_mul (a / 2)

/-- The derivative of the response via the chain rule. -/
private theorem deriv_response_eq (a x : ℝ) :
    deriv (response a) x = (a / 2) * (1 / (Real.cosh (a * x / 2)) ^ 2) := by
  have hcomp : response a = Real.tanh ∘ fun x => a * x / 2 :=
    funext (response_eq_tanh a)
  have htan : HasDerivAt Real.tanh (deriv Real.tanh (a * x / 2)) (a * x / 2) :=
    (differentiable_tanh (a * x / 2)).hasDerivAt
  have hcompAt := htan.comp x (hasDerivAt_linear a x)
  rw [hcomp, hcompAt.deriv, deriv_tanh_eq]
  ring

/-- For positive gain, the response derivative is bounded by `a / 2`. -/
private theorem abs_deriv_response_le (a : ℝ) (ha : 0 < a) (x : ℝ) :
    |deriv (response a) x| ≤ a / 2 := by
  rw [deriv_response_eq]
  have ha2 : (0 : ℝ) < a / 2 := by linarith
  have hcosh : (1 : ℝ) ≤ Real.cosh (a * x / 2) := Real.one_le_cosh _
  have hcpos : (0 : ℝ) < Real.cosh (a * x / 2) := Real.cosh_pos _
  have hsq : (1 : ℝ) ≤ (Real.cosh (a * x / 2)) ^ 2 := by nlinarith [hcosh]
  have hpos : (0 : ℝ) < 1 / (Real.cosh (a * x / 2)) ^ 2 :=
    div_pos one_pos (pow_pos hcpos 2)
  have hle : 1 / (Real.cosh (a * x / 2)) ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos hcpos 2)]
    exact hsq
  rw [abs_mul, abs_of_pos ha2, abs_of_pos hpos]
  calc (a / 2) * (1 / (Real.cosh (a * x / 2)) ^ 2)
      ≤ (a / 2) * 1 := mul_le_mul_of_nonneg_left hle ha2.le
    _ = a / 2 := mul_one _

/-- The response is differentiable everywhere. -/
private theorem differentiable_response (a : ℝ) : Differentiable ℝ (response a) := by
  have hcomp : response a = Real.tanh ∘ fun x => a * x / 2 :=
    funext (response_eq_tanh a)
  rw [hcomp]
  apply Differentiable.comp differentiable_tanh
  intro x
  exact (hasDerivAt_linear a x).differentiableAt

/-- For positive gain, the response is `(a / 2)`-Lipschitz on the line. -/
private theorem lipschitz_response (a : ℝ) (ha : 0 < a) (u v : ℝ) :
    |response a v - response a u| ≤ (a / 2) * |v - u| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (f := response a) (C := a / 2) (fun x _ => differentiable_response a x)
    (fun x _ => by rw [Real.norm_eq_abs]; exact abs_deriv_response_le a ha x)
    convex_univ (Set.mem_univ u) (Set.mem_univ v)
  simpa [Real.norm_eq_abs] using h

/-- Coordinates of one developmental step. -/
private theorem development_apply {N : ℕ} (a : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (S : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (development a W S) i = response a (∑ j, W i j * S j) := rfl

/-- The matrix action in coordinates. -/
private theorem toEuclideanCLM_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W) v) i = ∑ j, W i j * v j :=
  congrFun (Matrix.ofLp_toEuclideanCLM W v) i

/-- Development fixes the zero expression vector. -/
private theorem development_zero {N : ℕ} (a : ℝ) (W : Matrix (Fin N) (Fin N) ℝ) :
    development a W 0 = 0 := by
  have hsum : ∀ i, (∑ j, W i j * (0 : EuclideanSpace ℝ (Fin N)) j) = 0 := by
    intro i
    exact Finset.sum_eq_zero (fun j _ => by
      rw [show (0 : EuclideanSpace ℝ (Fin N)) j = 0 from rfl, mul_zero])
  have h0 : ∀ i, ((0 : EuclideanSpace ℝ (Fin N))) i = 0 := fun i => rfl
  ext i
  rw [development_apply, hsum, response_zero, h0]

/-- Development preserves the expression cube. -/
private theorem mapsTo_development {N : ℕ} (a : ℝ) (ha : 0 < a)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    Set.MapsTo (development a W) (expressionCube N) (expressionCube N) := by
  intro S hS i
  rw [development_apply]
  have hmem : response a (∑ j, W i j * S j) ∈ Set.range (response a) :=
    Set.mem_range_self _
  rw [range_response a ha] at hmem
  exact Set.Ioo_subset_Icc_self hmem

/-- The normalized squared distance of cube points lies in `[0, 1]`. -/
private theorem nsd_mem {N : ℕ} (hN : 0 < N) (X Y : EuclideanSpace ℝ (Fin N))
    (hX : X ∈ expressionCube N) (hY : Y ∈ expressionCube N) :
    normalizedSquaredDistance X Y ∈ Set.Icc 0 1 := by
  have hNpos : (0 : ℝ) < 4 * (N : ℝ) := by
    have h : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    linarith
  have hXi : ∀ i, (-1 : ℝ) ≤ X i ∧ X i ≤ 1 := fun i => Set.mem_Icc.mp (hX i)
  have hYi : ∀ i, (-1 : ℝ) ≤ Y i ∧ Y i ≤ 1 := fun i => Set.mem_Icc.mp (hY i)
  have hterm : ∀ i, (0 : ℝ) ≤ (X i - Y i) ^ 2 ∧ (X i - Y i) ^ 2 ≤ 4 := by
    intro i
    refine ⟨sq_nonneg _, ?_⟩
    nlinarith [(hXi i).1, (hXi i).2, (hYi i).1, (hYi i).2]
  have hsum_nonneg : (0 : ℝ) ≤ ∑ i, (X i - Y i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => (hterm i).1)
  have hsum_le : (∑ i, (X i - Y i) ^ 2) ≤ 4 * (N : ℝ) := by
    have h := Finset.sum_le_card_nsmul Finset.univ (fun i => (X i - Y i) ^ 2) 4
      (fun i _ => (hterm i).2)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h.trans_eq (mul_comm _ _)
  unfold normalizedSquaredDistance
  rw [Set.mem_Icc]
  exact ⟨div_nonneg hsum_nonneg hNpos.le, (div_le_one hNpos).mpr hsum_le⟩

/-- Development is Lipschitz with constant `(a / 2) * ‖W‖₂`. -/
private theorem norm_development_sub_le {N : ℕ} (a : ℝ) (ha : 0 < a)
    (W : Matrix (Fin N) (Fin N) ℝ) (X Y : EuclideanSpace ℝ (Fin N)) :
    ‖development a W X - development a W Y‖
      ≤ ((a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖) * ‖X - Y‖ := by
  have hsub : ∀ U V : EuclideanSpace ℝ (Fin N), ∀ i, (U - V) i = U i - V i :=
    fun U V i => rfl
  have hlin : ∀ i, ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W) X) i
      - (((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W)) Y) i
      = (((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W)) (X - Y)) i := by
    intro i
    rw [map_sub]
    exact (hsub _ _ _).symm
  have hdecomp : ∀ i, ((development a W X - development a W Y) i)
      = response a ((((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W)) X) i)
        - response a ((((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W)) Y) i) := by
    intro i
    rw [hsub, development_apply, development_apply, toEuclideanCLM_apply,
      toEuclideanCLM_apply]
  set L := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W with hLdef
  have hcoord : ∀ i, ((development a W X - development a W Y) i) ^ 2
      ≤ (a / 2) ^ 2 * (((L (X - Y)) i) ^ 2) := by
    intro i
    have hresp := lipschitz_response a ha ((L Y) i) ((L X) i)
    rw [hlin i] at hresp
    calc ((development a W X - development a W Y) i) ^ 2
        = |response a ((L X) i) - response a ((L Y) i)| ^ 2 := by
          rw [hdecomp i, ← sq_abs]
      _ ≤ ((a / 2) * |(L (X - Y)) i|) ^ 2 := by gcongr
      _ = (a / 2) ^ 2 * (((L (X - Y)) i) ^ 2) := by rw [mul_pow, sq_abs]
  have hnorm_dev : ‖development a W X - development a W Y‖ ^ 2
      = ∑ i, ((development a W X - development a W Y) i) ^ 2 :=
    EuclideanSpace.real_norm_sq_eq _
  have hnorm_L : ‖L (X - Y)‖ ^ 2 = ∑ i, (((L (X - Y)) i) ^ 2) :=
    EuclideanSpace.real_norm_sq_eq _
  have hsum : (∑ i, ((development a W X - development a W Y) i) ^ 2)
      ≤ (a / 2) ^ 2 * (∑ i, (((L (X - Y)) i) ^ 2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hcoord i)
  have hop : ‖L (X - Y)‖ ≤ ‖L‖ * ‖X - Y‖ := L.le_opNorm _
  have hsq_le : ‖development a W X - development a W Y‖ ^ 2
      ≤ (((a / 2) * ‖L‖) * ‖X - Y‖) ^ 2 := by
    calc ‖development a W X - development a W Y‖ ^ 2
        = ∑ i, ((development a W X - development a W Y) i) ^ 2 := hnorm_dev
      _ ≤ (a / 2) ^ 2 * (∑ i, (((L (X - Y)) i) ^ 2)) := hsum
      _ = (a / 2) ^ 2 * ‖L (X - Y)‖ ^ 2 := by rw [← hnorm_L]
      _ ≤ (a / 2) ^ 2 * (‖L‖ * ‖X - Y‖) ^ 2 := by gcongr
      _ = (((a / 2) * ‖L‖) * ‖X - Y‖) ^ 2 := by ring
  have hK0 : (0 : ℝ) ≤ ((a / 2) * ‖L‖) * ‖X - Y‖ := by positivity
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hK0] at hsqrt
  exact hsqrt

/-- Below the threshold, development is a contraction. -/
private theorem contracting_development {N : ℕ} (a : ℝ) (ha : 0 < a)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (hK : (a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖ < 1) :
    ContractingWith
      (Real.toNNReal ((a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖))
      (development a W) := by
  have hK0 : (0 : ℝ) ≤ (a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖ := by
    positivity
  constructor
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hK0]
    simpa using hK
  · apply LipschitzWith.of_dist_le_mul
    intro X Y
    simp only [dist_eq_norm, Real.coe_toNNReal _ hK0]
    exact norm_development_sub_le a ha W X Y

/-- Below the threshold, zero is the unique fixed point of development. -/
private theorem isFixedPt_development_iff {N : ℕ} (a : ℝ) (ha : 0 < a)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (hK : (a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖ < 1)
    (S : EuclideanSpace ℝ (Fin N)) :
    Function.IsFixedPt (development a W) S ↔ S = 0 := by
  have hc := contracting_development a ha W hK
  constructor
  · intro hS
    have h0 : Function.IsFixedPt (development a W) 0 := development_zero a W
    exact hc.fixedPoint_unique' hS h0
  · intro hS
    rw [hS]
    exact development_zero a W

/-- Below the threshold, every trajectory converges to zero. -/
private theorem tendsto_trajectory {N : ℕ} (a : ℝ) (ha : 0 < a)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (hK : (a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖ < 1)
    (S₀ : EuclideanSpace ℝ (Fin N)) :
    Tendsto (trajectory a W S₀) atTop (𝓝 0) := by
  have hc := contracting_development a ha W hK
  have hconv := hc.tendsto_iterate_fixedPoint S₀
  have hfp : hc.fixedPoint (development a W) = 0 :=
    (isFixedPt_development_iff a ha W hK _).mp hc.fixedPoint_isFixedPt
  rw [hfp] at hconv
  exact hconv

/-- The normalized squared distance in terms of the norm. -/
private theorem nsd_eq_norm {N : ℕ} (X Y : EuclideanSpace ℝ (Fin N)) :
    normalizedSquaredDistance X Y = ‖X - Y‖ ^ 2 / (4 * (N : ℝ)) := by
  unfold normalizedSquaredDistance
  have h : (∑ i, (X i - Y i) ^ 2) = ‖X - Y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    have hi : ((X - Y) i) = X i - Y i := rfl
    rw [hi]
  rw [h]

/-- The rolling mean is bounded by the maximum norm on its window. -/
private theorem norm_rollingMean_le {N : ℕ} (S : ℕ → EuclideanSpace ℝ (Fin N))
    (τ t : ℕ) (hτ : 0 < τ) (M : ℝ)
    (hM : ∀ k ∈ Finset.range τ, ‖S (t + 1 - τ + k)‖ ≤ M) :
    ‖rollingMean S τ t‖ ≤ M := by
  have hτR : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hτne : (τ : ℝ) ≠ 0 := ne_of_gt hτR
  have hsum : ‖∑ k ∈ Finset.range τ, S (t + 1 - τ + k)‖ ≤ (τ : ℝ) * M := by
    have htri := norm_sum_le (Finset.range τ) (fun k => S (t + 1 - τ + k))
    have hcard := Finset.sum_le_card_nsmul (Finset.range τ)
      (fun k => ‖S (t + 1 - τ + k)‖) M (fun k hk => hM k hk)
    rw [Finset.card_range, nsmul_eq_mul] at hcard
    exact htri.trans hcard
  have h2 : (1 / (τ : ℝ)) * ((τ : ℝ) * M) = M := by
    have h : (1 / (τ : ℝ)) * (τ : ℝ) = 1 := one_div_mul_cancel hτne
    calc (1 / (τ : ℝ)) * ((τ : ℝ) * M)
        = ((1 / (τ : ℝ)) * (τ : ℝ)) * M := by ring
      _ = 1 * M := by rw [h]
      _ = M := one_mul M
  have h1 : ‖(1 / (τ : ℝ)) • ∑ k ∈ Finset.range τ, S (t + 1 - τ + k)‖
      ≤ (1 / (τ : ℝ)) * ((τ : ℝ) * M) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hτR)]
    exact mul_le_mul_of_nonneg_left hsum (div_pos one_pos hτR).le
  rw [h2] at h1
  unfold rollingMean
  exact h1

/-- Below the threshold, trajectories eventually pass every viability test. -/
private theorem eventually_viable {N : ℕ} (hN : 0 < N) (a : ℝ) (ha : 0 < a)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (hK : (a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖ < 1)
    (S₀ : EuclideanSpace ℝ (Fin N)) (τ : ℕ) (hτ : 0 < τ) (σ : ℝ) (hσ : 0 < σ) :
    ∃ T : ℕ, τ ≤ T ∧
      (∀ t, T ≤ t → rollingVariation (trajectory a W S₀) τ t < σ) ∧
      ∀ Lmax, T ≤ Lmax → Viable (trajectory a W S₀) τ σ Lmax := by
  set S := trajectory a W S₀ with hSdef
  have htend : Tendsto S atTop (𝓝 0) := tendsto_trajectory a ha W hK S₀
  have hτR : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hC : (0 : ℝ) < ((τ : ℝ) + 1) * 4 := by positivity
  set B : ℝ := σ * τ / (((τ : ℝ) + 1) * 4) with hBdef
  have hB : (0 : ℝ) < B := div_pos (mul_pos hσ hτR) hC
  set M' : ℝ := Real.sqrt B with hM'def
  have hM'pos : (0 : ℝ) < M' := Real.sqrt_pos.mpr hB
  have hM'sq : M' ^ 2 = B := Real.sq_sqrt hB.le
  have hev : ∀ᶠ t in atTop, ‖S t‖ < M' := by
    have h := (Metric.tendsto_nhds.mp htend) M' hM'pos
    simpa [dist_eq_norm] using h
  obtain ⟨T', hT'⟩ := Filter.eventually_atTop.mp hev
  have hvar_all : ∀ t, max τ (T' + τ) ≤ t → rollingVariation S τ t < σ := by
    intro t ht
    have hTt : T' + τ ≤ t := le_trans (le_max_right _ _) ht
    have hwin : ∀ k, k < τ + 1 → T' ≤ t - τ + k := by
      intro k hk
      omega
    have hwinM : ∀ k ∈ Finset.range τ, ‖S (t + 1 - τ + k)‖ ≤ M' := by
      intro k hk
      have hk' : k < τ := Finset.mem_range.mp hk
      have hle : T' ≤ t + 1 - τ + k := by omega
      exact (hT' _ hle).le
    have hmean : ‖rollingMean S τ t‖ ≤ M' :=
      norm_rollingMean_le S τ t hτ M' hwinM
    have hterm : ∀ k ∈ Finset.range (τ + 1),
        normalizedSquaredDistance (S (t - τ + k)) (rollingMean S τ t)
          < 4 * M' ^ 2 := by
      intro k hk
      have hk' : k < τ + 1 := Finset.mem_range.mp hk
      have hu : ‖S (t - τ + k)‖ < M' := hT' _ (hwin k hk')
      have hdiff : ‖S (t - τ + k) - rollingMean S τ t‖ < 2 * M' := by
        calc ‖S (t - τ + k) - rollingMean S τ t‖
            ≤ ‖S (t - τ + k)‖ + ‖rollingMean S τ t‖ := norm_sub_le _ _
          _ < M' + M' := add_lt_add_of_lt_of_le hu hmean
          _ = 2 * M' := by ring
      have hsq : ‖S (t - τ + k) - rollingMean S τ t‖ ^ 2 < (2 * M') ^ 2 := by
        apply sq_lt_sq' _ hdiff
        have hnn := norm_nonneg (S (t - τ + k) - rollingMean S τ t)
        linarith [hM'pos]
      have h4N : (1 : ℝ) ≤ 4 * (N : ℝ) := by
        have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      rw [nsd_eq_norm]
      calc ‖S (t - τ + k) - rollingMean S τ t‖ ^ 2 / (4 * (N : ℝ))
          ≤ ‖S (t - τ + k) - rollingMean S τ t‖ ^ 2 :=
            div_le_self (sq_nonneg _) h4N
        _ < (2 * M') ^ 2 := hsq
        _ = 4 * M' ^ 2 := by ring
    have hsum : (∑ k ∈ Finset.range (τ + 1),
          normalizedSquaredDistance (S (t - τ + k)) (rollingMean S τ t))
        < ((τ : ℝ) + 1) * (4 * M' ^ 2) := by
      have h := Finset.sum_lt_sum
        (s := Finset.range (τ + 1))
        (f := fun k => normalizedSquaredDistance (S (t - τ + k))
          (rollingMean S τ t))
        (g := fun _ => 4 * M' ^ 2)
        (fun k hk => (hterm k hk).le)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos τ),
          hterm 0 (Finset.mem_range.mpr (Nat.succ_pos τ))⟩
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one] at h
    have heq : (((τ : ℝ) + 1) * (4 * M' ^ 2)) / (τ : ℝ) = σ := by
      rw [hM'sq, hBdef]
      have hCne : ((τ : ℝ) + 1) * 4 ≠ 0 := ne_of_gt hC
      have hτne : (τ : ℝ) ≠ 0 := ne_of_gt hτR
      field_simp
    have h1 : rollingVariation S τ t
        < (((τ : ℝ) + 1) * (4 * M' ^ 2)) / (τ : ℝ) := by
      unfold rollingVariation
      gcongr
    rw [heq] at h1
    exact h1
  exact ⟨max τ (T' + τ), le_max_left _ _, hvar_all, fun Lmax hLmax =>
    ⟨max τ (T' + τ), le_max_left _ _, hLmax, hvar_all _ le_rfl⟩⟩

/-- Let `N > 0` be the number of genes, `W` an `N × N` real matrix with entries in `[-1, 1]`, and
`a > 0` the gain. At input `x` the response equals `tanh(a x / 2)`. It is odd, strictly increasing
and differentiable, has range `(-1, 1)`, and its derivative has absolute value at most `a / 2`.
Development preserves the expression cube, and the normalized squared distance between any two
points of the cube lies in `[0, 1]`. If `(a / 2) ‖W‖₂ < 1`, development contracts in the Euclidean
norm, zero is its unique fixed point, and every trajectory from the cube converges to zero and
eventually passes every positive-tolerance viability test with a positive, fixed window. Any nonzero
fixed point in the expression cube requires `(a / 2) ‖W‖₂ ≥ 1`.

The norm is the operator norm of `Matrix.toEuclideanCLM W`. The displayed variation formula has
`τ + 1` summands divided by `τ`, while its mean uses the last `τ` vectors; these literal conventions
are retained and complete windows are required. Positive `N`, window and tolerance exclude zero
denominators and an impossible strict zero-tolerance test. Under the contraction hypothesis, zero is
the limit; the convergence statement makes no assertion of finite-time equality with zero.

Carneiro, Taubes and Hartl supply the model and the temporal-variation test. The mean here follows
the ‘last τ’ convention immediately before Eq. (2), with τ the window length. The derivative bound,
the operator-norm contraction criterion, its fixed-point and convergence consequences, and eventual
passage of the variation test are derived here.

Source: M. O. Carneiro, C. H. Taubes and D. L. Hartl, "Model transcriptional networks with
continuously varying expression levels", BMC Evolutionary Biology 11 (2011), 363,
Background and Methods, Equations (1)–(3), and Results and Discussion,
https://doi.org/10.1186/1471-2148-11-363. -/
public theorem continuousWagner_development_and_viability (N : ℕ) (hN : 0 < N)
    (a : ℝ) (ha : 0 < a) (W : Matrix (Fin N) (Fin N) ℝ) :
    (∀ x, response a x = Real.tanh (a * x / 2)) ∧
    (∀ x, response a (-x) = -response a x) ∧
    StrictMono (response a) ∧
    Set.range (response a) = Set.Ioo (-1) 1 ∧
    (Differentiable ℝ (response a) ∧ ∀ x, |deriv (response a) x| ≤ a / 2) ∧
    Set.MapsTo (development a W) (expressionCube N) (expressionCube N) ∧
    (∀ X ∈ expressionCube N, ∀ Y ∈ expressionCube N,
      normalizedSquaredDistance X Y ∈ Set.Icc 0 1) ∧
    ((a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖ < 1 →
      ContractingWith (Real.toNNReal ((a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖))
        (development a W) ∧
      (∀ S, Function.IsFixedPt (development a W) S ↔ S = 0) ∧
      ∀ S₀ ∈ expressionCube N,
        Tendsto (trajectory a W S₀) atTop (𝓝 0) ∧
        ∀ τ : ℕ, 0 < τ → ∀ σ : ℝ, 0 < σ →
          ∃ T : ℕ, τ ≤ T ∧
            (∀ t, T ≤ t → rollingVariation (trajectory a W S₀) τ t < σ) ∧
            ∀ Lmax, T ≤ Lmax → Viable (trajectory a W S₀) τ σ Lmax) ∧
    (∀ S ∈ expressionCube N, Function.IsFixedPt (development a W) S → S ≠ 0 →
      1 ≤ (a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖)
    := by
  have hresp_tanh : ∀ x, response a x = Real.tanh (a * x / 2) := response_eq_tanh a
  have hresp_neg : ∀ x, response a (-x) = -response a x := response_neg a
  have hmono : StrictMono (response a) := strictMono_response a ha
  have hrange : Set.range (response a) = Set.Ioo (-1) 1 := range_response a ha
  have hderiv : Differentiable ℝ (response a) ∧ ∀ x, |deriv (response a) x| ≤ a / 2 :=
    ⟨differentiable_response a, abs_deriv_response_le a ha⟩
  have hmaps : Set.MapsTo (development a W) (expressionCube N) (expressionCube N) :=
    mapsTo_development a ha W
  have hnsd : ∀ X ∈ expressionCube N, ∀ Y ∈ expressionCube N,
      normalizedSquaredDistance X Y ∈ Set.Icc 0 1 :=
    fun X hX Y hY => nsd_mem hN X Y hX hY
  have hcontr : (a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖ < 1 →
      ContractingWith
        (Real.toNNReal ((a / 2)
          * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖))
        (development a W) ∧
      (∀ S, Function.IsFixedPt (development a W) S ↔ S = 0) ∧
      ∀ S₀ ∈ expressionCube N,
        Tendsto (trajectory a W S₀) atTop (𝓝 0) ∧
        ∀ τ : ℕ, 0 < τ → ∀ σ : ℝ, 0 < σ →
          ∃ T : ℕ, τ ≤ T ∧
            (∀ t, T ≤ t → rollingVariation (trajectory a W S₀) τ t < σ) ∧
            ∀ Lmax, T ≤ Lmax → Viable (trajectory a W S₀) τ σ Lmax := by
    intro hK
    refine ⟨contracting_development a ha W hK,
      fun S => isFixedPt_development_iff a ha W hK S, ?_⟩
    intro S₀ hS₀
    exact ⟨tendsto_trajectory a ha W hK S₀, fun τ hτ σ hσ =>
      eventually_viable hN a ha W hK S₀ τ hτ σ hσ⟩
  have hnonzero : ∀ S ∈ expressionCube N, Function.IsFixedPt (development a W) S →
      S ≠ 0 → 1 ≤ (a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖ := by
    intro S hS hfix hne
    by_contra hlt
    have hlt' : (a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖ < 1 :=
      lt_of_not_ge hlt
    have hS0 := (isFixedPt_development_iff a ha W hlt' S).mp hfix
    exact hne hS0
  exact ⟨hresp_tanh, hresp_neg, hmono, hrange, hderiv, hmaps, hnsd, hcontr, hnonzero⟩

end WantedExt.Biology.ContinuousWagnerWanted
