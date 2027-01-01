/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomMatrix.TracyWidom.EdgeScaling
public import MathlibExt.Probability.RandomMatrix.TracyWidom.EdgeVariables
public import MathlibExt.Probability.RandomMatrix.TracyWidom.LargestEigenvalueLaw

import Mathlib.Tactic

/-!
# The scaled edge system

A system of differential equations with two small parameters `ε`, `δ`, which for `ε = δ = 0`
contains Painlevé II, and a solution of it built from a finite Wishart matrix.

## Main definitions

* `EdgeSolution` : the solutions of the system with prescribed behaviour at `+∞`.
* `logComp` : the logarithm of an explicit comparison function.
* `edgeCentre`, `edgeScale`, `edgeEps`, `edgeDel` : the centring, the scale and the small
  parameters of a finite Wishart matrix.

## Main results

* `edgeSolution_largestEigCdf` : the distribution function of the largest eigenvalue, centred and
  scaled, belongs to a solution of the system.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MathlibExt.Probability.TracyWidom

noncomputable section

/-- The function `√(s + ε² s² / 4)`. -/
def discRoot (ε s : ℝ) : ℝ := √(s + ε ^ 2 * s ^ 2 / 4)

/-- The function `1 + ε² s / 2 - ε √(s + ε² s² / 4)`; for `ε, s ≥ 0` it is the smaller root of
`y² - (2 + ε² s) y + 1`. -/
def smallRoot (ε s : ℝ) : ℝ := 1 + ε ^ 2 * s / 2 - ε * discRoot ε s

/-- For `s ≥ 0`, the square of `discRoot ε s = √(s + ε² s² / 4)` is `s + ε² s² / 4`. -/
lemma discRoot_sq {ε s : ℝ} (hs : 0 ≤ s) : discRoot ε s ^ 2 = s + ε ^ 2 * s ^ 2 / 4 :=
  Real.sq_sqrt (by positivity)

/-- For `s > 0`, the number `discRoot ε s = √(s + ε² s² / 4)` is positive. -/
lemma discRoot_pos {ε s : ℝ} (hs : 0 < s) : 0 < discRoot ε s := Real.sqrt_pos.2 (by positivity)

/-- For all real `ε` and `s`, the number `discRoot ε s = √(s + ε² s² / 4)` is nonnegative. -/
lemma discRoot_nonneg (ε s : ℝ) : 0 ≤ discRoot ε s := Real.sqrt_nonneg _

private lemma smallRoot_quad {ε s : ℝ} (hs : 0 ≤ s) : smallRoot ε s ^ 2 - (2 + ε ^ 2 * s) *
    smallRoot ε s +
    1 = 0 := by
  have := discRoot_sq (ε := ε) hs
  unfold smallRoot
  linear_combination ε ^ 2 * this

private lemma smallRoot_mul_conj {ε s : ℝ} (hs : 0 ≤ s) : smallRoot ε s *
    (1 + ε ^ 2 * s / 2 + ε * discRoot ε s) = 1 := by
  have := discRoot_sq (ε := ε) hs
  unfold smallRoot
  linear_combination -ε ^ 2 * this

private lemma smallRoot_eq_inv {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    smallRoot ε s = (1 + ε ^ 2 * s / 2 + ε * discRoot ε s)⁻¹ := by
  have h1 : 0 < 1 + ε ^ 2 * s / 2 + ε * discRoot ε s := by
    have := discRoot_nonneg ε s; positivity
  rw [← one_div, eq_div_iff h1.ne']; exact smallRoot_mul_conj hs

/-- For `ε > 0` and `s ≥ 0`, the number `smallRoot ε s` is positive. -/
lemma smallRoot_pos {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) : 0 < smallRoot ε s := by
  rw [smallRoot_eq_inv hε hs]
  have := discRoot_nonneg ε s; positivity

/-- For `ε > 0` and `s > 0`, the number `smallRoot ε s` is less than `1`. -/
lemma smallRoot_lt_one {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) : smallRoot ε s < 1 := by
  rw [smallRoot_eq_inv hε hs.le]
  have := discRoot_pos (ε := ε) hs
  exact inv_lt_one_of_one_lt₀ (by have : 0 < ε ^ 2 * s / 2 + ε * discRoot ε s := by positivity
                                  linarith)

/-- For `s ≥ 0`, `1 - y² = 2 ε w y`, where `y = smallRoot ε s` and `w = discRoot ε s`. -/
lemma one_sub_smallRoot_sq {ε s : ℝ} (hs : 0 ≤ s) : 1 - smallRoot ε s ^ 2 = 2 * ε * discRoot ε s *
    smallRoot ε s := by
  have h1 := smallRoot_quad (ε := ε) hs
  have h2 : 2 * ε * discRoot ε s = 2 + ε ^ 2 * s - 2 * smallRoot ε s := by unfold smallRoot; ring
  rw [h2]; linear_combination h1

/-- For `s > 0`, the function `w = discRoot ε`, that is `w(s) = √(s + ε² s² / 4)`, satisfies
`w'(s) = (1 + ε² s / 2) / (2 w(s))`. -/
lemma hasDerivAt_discRoot {ε s : ℝ} (hs : 0 < s) :
    HasDerivAt (discRoot ε) ((1 + ε ^ 2 * s / 2) / (2 * discRoot ε s)) s := by
  have h1 : HasDerivAt (fun s : ℝ => s + ε ^ 2 * s ^ 2 / 4) (1 + ε ^ 2 * s / 2) s := by
    have := (hasDerivAt_id s).fun_add ((((hasDerivAt_pow 2 s).const_mul (ε ^ 2))).div_const 4)
    refine this.congr_deriv ?_
    push_cast; ring
  exact h1.sqrt (by positivity)

/-- For `s > 0`, the functions `y = smallRoot ε` and `w = discRoot ε` satisfy
`y'(s) = -ε y(s) / (2 w(s))`. -/
lemma hasDerivAt_smallRoot {ε s : ℝ} (hs : 0 < s) :
    HasDerivAt (smallRoot ε) (-(ε * smallRoot ε s) / (2 * discRoot ε s)) s := by
  have h1 := discRoot_pos (ε := ε) hs
  have h2 : HasDerivAt (fun s : ℝ => 1 + ε ^ 2 * s / 2 - ε * discRoot ε s)
      (ε ^ 2 / 2 - ε * ((1 + ε ^ 2 * s / 2) / (2 * discRoot ε s))) s := by
    have := ((((hasDerivAt_id s).const_mul (ε ^ 2)).div_const 2).const_add 1).fun_sub
      ((hasDerivAt_discRoot (ε := ε) hs).const_mul ε)
    refine this.congr_deriv ?_
    ring
  refine h2.congr_deriv ?_
  unfold smallRoot
  field_simp
  ring

/-- For `ε > 0`, `smallRoot ε s → 0` as `s → +∞`. -/
lemma tendsto_smallRoot {ε : ℝ} (hε : 0 < ε) : Tendsto (smallRoot ε) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => 1 + ε ^ 2 * s / 2 + ε * discRoot ε s) atTop atTop := by
    refine tendsto_atTop_mono' _ (f₁ := fun s => ε ^ 2 / 2 * s) ?_
      (tendsto_id.const_mul_atTop (by positivity))
    filter_upwards with s
    have := discRoot_nonneg ε s
    nlinarith [mul_nonneg hε.le this]
  refine (tendsto_inv_atTop_zero.comp h1).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  simp only [Function.comp]
  rw [smallRoot_eq_inv hε hs]

section Compare

variable {a0 t0 sg ε δ l : ℝ} (A B H : ℝ)

/-- The function `A log(1 + a0 y / A) + B log(1 + a0 y / B) - a0 y`. -/
def edgePot (a0 : ℝ) (y : ℝ) : ℝ :=
  A * Real.log (1 + a0 * y / A) + B * Real.log (1 + a0 * y / B) - a0 * y

/-- The function
`-(1/2) log H + (t0 / 2 - a0) log t - t / 2 - V(y) - (1/2) log(1 - y²) - (1/2) log δ` of `s`, where
`t = t0 + sg s`, `y = smallRoot ε s` and `V = edgePot A B a0`. Its exponential is compared with the
solutions of the edge system near `+∞`. -/
def logComp (a0 t0 sg ε δ s : ℝ) : ℝ :=
  -(1 / 2) * Real.log H + (t0 / 2 - a0) * Real.log (t0 + sg * s) - (t0 + sg * s) / 2
    - edgePot A B a0 (smallRoot ε s) - 1 / 2 * Real.log (1 - smallRoot ε s ^ 2)
    - 1 / 2 * Real.log δ

variable {A B H}

private lemma hasDerivAt_edgePot (hA : 0 < A) (hB : 0 < B) (ha : 0 < a0) (hAB : a0 ^ 2 = A * B)
    {y : ℝ} (hy : 0 < y) : HasDerivAt (edgePot A B a0)
      (a0 ^ 2 * (1 - y ^ 2) / (y * (a0 * (y + 1 / y) + A + B))) y := by
  have h1 : 0 < 1 + a0 * y / A := by positivity
  have h2 : 0 < 1 + a0 * y / B := by positivity
  have d1 : HasDerivAt (fun y => 1 + a0 * y / A) (a0 / A) y := by
    simpa using (((hasDerivAt_id y).const_mul a0).div_const A).const_add 1
  have d2 : HasDerivAt (fun y => 1 + a0 * y / B) (a0 / B) y := by
    simpa using (((hasDerivAt_id y).const_mul a0).div_const B).const_add 1
  have d3 : HasDerivAt (fun y => a0 * y) a0 y := by
    simpa using (hasDerivAt_id y).const_mul a0
  have h3 := (((d1.log h1.ne').const_mul A).fun_add ((d2.log h2.ne').const_mul B)).fun_sub d3
  refine h3.congr_deriv ?_
  have e1 : (A + a0 * y) * (B + a0 * y) = a0 * (a0 * (y ^ 2 + 1) + y * (A + B)) := by
    have : (A + a0 * y) * (B + a0 * y) = A * B + a0 * y * (A + B) + a0 ^ 2 * y ^ 2 := by ring
    rw [this, ← hAB]; ring
  have p1 : A + a0 * y ≠ 0 := by positivity
  have p2 : B + a0 * y ≠ 0 := by positivity
  have p3 : a0 * (y ^ 2 + 1) + y * (A + B) ≠ 0 := by positivity
  have l1 : A * (a0 / A / (1 + a0 * y / A)) + B * (a0 / B / (1 + a0 * y / B)) - a0
      = a0 * (A * B - a0 ^ 2 * y ^ 2) / ((A + a0 * y) * (B + a0 * y)) := by
    field_simp; ring
  have l2 : a0 ^ 2 * (1 - y ^ 2) / (y * (a0 * (y + 1 / y) + A + B))
      = a0 ^ 2 * (1 - y ^ 2) / (a0 * (y ^ 2 + 1) + y * (A + B)) := by
    congr 1; field_simp; ring
  rw [l1, l2, e1, ← hAB]
  field_simp

/-- Let the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, and let
`A > 0` and `B > 0` satisfy `a0² = A B` and `A + B = t0 - 2 a0`. For every real `H` and every
`s > 0`, the function `logComp A B H a0 t0 sg ε δ` has at `s` the derivative
`-w / (1 + δ s) - y / (4 w²)`, where `w = discRoot ε s` and `y = smallRoot ε s`. -/
lemma hasDerivAt_logComp (h : ScaleRel a0 t0 sg ε δ l) (hA : 0 < A) (hB : 0 < B)
    (hAB : a0 ^ 2 = A * B) (hsum : A + B = t0 - 2 * a0) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (logComp A B H a0 t0 sg ε δ) (-discRoot ε s / (1 + δ * s) - smallRoot ε s /
        (4 * discRoot ε s ^ 2)) s := by
  have hε := h.hε; have hδ := h.hδ
  have ha := h.a0_pos; have ht0 := h.t0_pos; have hsg := h.sg_pos
  have hw := discRoot_pos (ε := ε) hs
  have hy := smallRoot_pos hε hs.le
  have hy1 := smallRoot_lt_one hε hs
  have ht : 0 < t0 + sg * s := by positivity
  have h1y : 0 < 1 - smallRoot ε s ^ 2 := by nlinarith
  have d1 := hasDerivAt_affine t0 sg s
  have dy := hasDerivAt_smallRoot (ε := ε) hs
  have dp := (hasDerivAt_edgePot hA hB ha hAB hy).comp s dy
  have dl := ((dy.fun_pow 2).const_sub 1).log h1y.ne'
  have h3 := ((((((d1.log ht.ne').const_mul (t0 / 2 - a0)).const_add
    (-(1 / 2) * Real.log H)).fun_sub (d1.div_const 2)).fun_sub dp).fun_sub
      (dl.const_mul (1 / 2))).sub_const (1 / 2 * Real.log δ)
  refine h3.congr_deriv ?_
  have hqd := smallRoot_quad (ε := ε) hs.le
  have hq1 := one_sub_smallRoot_sq (ε := ε) hs.le
  have hyw : smallRoot ε s = 1 + ε ^ 2 * s / 2 - ε * discRoot ε s := rfl
  -- the argument of the potential derivative
  have e1 : a0 * (smallRoot ε s + 1 / smallRoot ε s) + A + B = t0 + sg * s := by
    have : smallRoot ε s + 1 / smallRoot ε s = 2 + ε ^ 2 * s := by
      field_simp; linear_combination hqd
    rw [this, add_assoc, hsum, h.sg_eq, h.a0_eq]
    field_simp; ring
  rw [e1, hq1]
  have e2 : a0 ^ 2 * (2 * ε * discRoot ε s * smallRoot ε s) / (smallRoot ε s * (t0 + sg * s))
      * (-(ε * smallRoot ε s) / (2 * discRoot ε s)) =
          -(a0 ^ 2 * ε ^ 2 * smallRoot ε s / (t0 + sg * s)) := by
    field_simp
  rw [e2]
  have e3 : 1 / 2 * (-((2 : ℕ) * smallRoot ε s ^ (2 - 1) *
      (-(ε * smallRoot ε s) / (2 * discRoot ε s)))
      / (2 * ε * discRoot ε s * smallRoot ε s)) = smallRoot ε s / (4 * discRoot ε s ^ 2) := by
    push_cast; field_simp; ring
  rw [e3]
  have e4 : (t0 / 2 - a0) * (sg / (t0 + sg * s)) - sg / 2
      - -(a0 ^ 2 * ε ^ 2 * smallRoot ε s / (t0 + sg * s)) = -discRoot ε s / (1 + δ * s) := by
    rw [h.t_eq, hyw, h.a0_eq, h.t0_eq, h.sg_eq]
    have : 1 + δ * s ≠ 0 := by positivity
    field_simp; ring
  rw [← e4]

end Compare

/-- **The scaled edge system.** `EdgeSolution ε δ q p u K F G Ki` says that `0 < ε`, `0 < δ` and
`4δ ≤ ε²`, that `q`, `p`, `u`, `K` and `F` satisfy the differential equations of the fields `dq`,
`dp`, `du`, `dK` and `dF` at every `s` with `1 + δ s > 0`, where `q > 0`, `q + ε p > 0`, `u ≥ 0` and
`0 ≤ F ≤ 1`, that `G` has the derivative given by the field `dG` for `s > 0`, and that
`log q - G → 0`, `(q + ε p) / q → 0`, `(1 + δ s) u → 0`, `K → Ki` and `F → 1` as `s → +∞`. For
`ε = δ = 0` the equations for `q` and `p` become `q' = p`, `p' = s q + 2 q³`, that is Painlevé II.
-/
structure EdgeSolution (ε δ : ℝ) (q p u K F G : ℝ → ℝ) (Ki : ℝ) : Prop where
  hε : 0 < ε
  hδ : 0 < δ
  hδε : 4 * δ ≤ ε ^ 2
  dq : ∀ s, 0 < 1 + δ * s → HasDerivAt q
    ((p s - ε * s * q s / 2) / (1 + δ * s) - ε * q s ^ 3 / 2) s
  dp : ∀ s, 0 < 1 + δ * s → HasDerivAt p
    ((s * q s + ε * s * p s / 2) / (1 + δ * s) + 2 * q s ^ 3 + 3 / 2 * ε * p s * q s ^ 2
      + δ * u s * q s) s
  du : ∀ s, 0 < 1 + δ * s → HasDerivAt u
    (-(q s ^ 2 + ε * p s * q s + δ * u s) / (1 + δ * s)) s
  dK : ∀ s, 0 < 1 + δ * s → HasDerivAt K
    ((q s + ε * p s - q s * K s ^ 2) / (2 * √(1 + δ * s)) + ε * q s ^ 2 * K s / 2) s
  dF : ∀ s, 0 < 1 + δ * s → HasDerivAt F ((u s + K s * q s / √(1 + δ * s)) * F s / 2) s
  q_pos : ∀ s, 0 < 1 + δ * s → 0 < q s
  P_pos : ∀ s, 0 < 1 + δ * s → 0 < q s + ε * p s
  u_nonneg : ∀ s, 0 < 1 + δ * s → 0 ≤ u s
  F_nonneg : ∀ s, 0 < 1 + δ * s → 0 ≤ F s
  F_le : ∀ s, 0 < 1 + δ * s → F s ≤ 1
  dG : ∀ s, 0 < s → HasDerivAt G
    (-discRoot ε s / (1 + δ * s) - smallRoot ε s / (4 * discRoot ε s ^ 2)) s
  limG : Tendsto (fun s => Real.log (q s) - G s) atTop (𝓝 0)
  limP : Tendsto (fun s => (q s + ε * p s) / q s) atTop (𝓝 0)
  limu : Tendsto (fun s => (1 + δ * s) * u s) atTop (𝓝 0)
  limK : Tendsto K atTop (𝓝 Ki)
  limF : Tendsto F atTop (𝓝 1)

section Params

variable (b j : ℕ)

/-- The number `j + 2b + 2`, that is `n - 1` for `n = j + 2b + 3`. -/
def shapeA : ℝ := j + 2 * b + 2

/-- The number `j + 1`, that is `p - 1` for `p = j + 2`. -/
def shapeB : ℝ := j + 1

/-- The geometric mean `√(A B)` of `A = shapeA b j` and `B = shapeB j`. -/
def shapeMean : ℝ := √(shapeA b j * shapeB j)

/-- The number `t₀ = A + B + 2 √(A B) = (√A + √B)²`, where `A = shapeA b j` and `B = shapeB j`. -/
def edgeCentre : ℝ := shapeA b j + shapeB j + 2 * shapeMean b j

/-- The number `σ = (t₀² / √(A B))^{1/3}`, where `A = shapeA b j`, `B = shapeB j` and
`t₀ = edgeCentre b j`. -/
def edgeScale : ℝ := (edgeCentre b j ^ 2 / shapeMean b j) ^ (1 / 3 : ℝ)

/-- The number `σ² / t₀`, where `t₀ = edgeCentre b j` and `σ = edgeScale b j`. -/
def edgeEps : ℝ := edgeScale b j ^ 2 / edgeCentre b j

/-- The number `σ / t₀`, where `t₀ = edgeCentre b j` and `σ = edgeScale b j`. -/
def edgeDel : ℝ := edgeScale b j / edgeCentre b j

/-- The number `shapeA b j = j + 2b + 2` is positive. -/
lemma shapeA_pos : 0 < shapeA b j := by unfold shapeA; positivity

/-- The number `shapeB j = j + 1` is positive. -/
lemma shapeB_pos : 0 < shapeB j := by unfold shapeB; positivity

/-- The geometric mean `shapeMean b j` of `shapeA b j` and `shapeB j` is positive. -/
lemma shapeMean_pos : 0 < shapeMean b j := Real.sqrt_pos.2 (mul_pos (shapeA_pos b j) (shapeB_pos j))

/-- The square of `shapeMean b j` is `A B`, where `A = shapeA b j` and `B = shapeB j`. -/
lemma shapeMean_sq : shapeMean b j ^ 2 = shapeA b j * shapeB j :=
  Real.sq_sqrt (mul_pos (shapeA_pos b j) (shapeB_pos j)).le

private lemma edgeCentre_ge : 4 * shapeMean b j ≤ edgeCentre b j := by
  have h1 := shapeMean_sq b j
  have h2 := shapeMean_pos b j
  have h3 := shapeA_pos b j
  have h4 := shapeB_pos j
  have h5 : 2 * shapeMean b j ≤ shapeA b j + shapeB j := by
    nlinarith [sq_nonneg (shapeA b j - shapeB j), sq_nonneg
        (shapeA b j + shapeB j - 2 * shapeMean b j)]
  unfold edgeCentre; linarith

/-- The number `t₀ = edgeCentre b j` is positive. -/
lemma edgeCentre_pos : 0 < edgeCentre b j := by
  have := shapeMean_pos b j; have := edgeCentre_ge b j; linarith

/-- The number `σ = edgeScale b j` is positive. -/
lemma edgeScale_pos : 0 < edgeScale b j :=
  Real.rpow_pos_of_pos (div_pos (pow_pos (edgeCentre_pos b j) 2) (shapeMean_pos b j)) _

/-- The numbers `σ = edgeScale b j`, `a₀ = shapeMean b j` and `t₀ = edgeCentre b j` satisfy
`σ³ a₀ = t₀²`. -/
lemma edgeScale_cube : edgeScale b j ^ 3 * shapeMean b j = edgeCentre b j ^ 2 := by
  have h1 := shapeMean_pos b j
  have h2 : edgeScale b j ^ 3 = edgeCentre b j ^ 2 / shapeMean b j := by
    unfold edgeScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := edgeCentre_pos b j; positivity)]
    norm_num
  rw [h2]; field_simp

/-- The numbers `a₀ = shapeMean b j`, `t₀ = edgeCentre b j`, `σ = edgeScale b j`, `ε = edgeEps b j`,
`δ = edgeDel b j` and `l = √δ` satisfy the relations `ScaleRel`: `ε`, `δ` and `l` are positive,
`a₀ ε δ = 1`, `t₀ δ² = ε`, `σ δ = ε` and `l² = δ`. -/
lemma scaleRel : ScaleRel (shapeMean b j) (edgeCentre b j) (edgeScale b j) (edgeEps b j)
    (edgeDel b j) (√(edgeDel b j)) := by
  have h1 := shapeMean_pos b j
  have h2 := edgeCentre_pos b j
  have h3 := edgeScale_pos b j
  have h4 := edgeScale_cube b j
  have hd : 0 < edgeDel b j := div_pos h3 h2
  refine ⟨div_pos (pow_pos h3 2) h2, hd, Real.sqrt_pos.2 hd, ?_, ?_, ?_, Real.sq_sqrt hd.le⟩
  · have : shapeMean b j * (edgeEps b j * edgeDel b j) = edgeScale b j ^ 3 * shapeMean b j /
        edgeCentre b j ^ 2 := by
      unfold edgeEps edgeDel; field_simp
    rw [this, h4, div_self (by positivity)]
  · unfold edgeEps edgeDel; field_simp
  · unfold edgeEps edgeDel; field_simp

/-- The small parameters `ε = edgeEps b j` and `δ = edgeDel b j` satisfy `4δ ≤ ε²`. -/
lemma edgeDel_le : 4 * edgeDel b j ≤ edgeEps b j ^ 2 := by
  have h1 := shapeMean_pos b j
  have h2 := edgeCentre_pos b j
  have h3 := edgeScale_pos b j
  have h4 := edgeScale_cube b j
  have h5 := edgeCentre_ge b j
  have h6 : edgeEps b j ^ 2 = edgeDel b j * (edgeCentre b j / shapeMean b j) := by
    unfold edgeEps edgeDel
    have : edgeScale b j ^ 3 = edgeCentre b j ^ 2 / shapeMean b j := by rw [← h4]; field_simp
    have e : (edgeScale b j ^ 2 / edgeCentre b j) ^ 2 = edgeScale b j ^ 3 * edgeScale b j /
        edgeCentre b j ^ 2 := by
      field_simp
    rw [e, this]; field_simp
  rw [h6]
  have h7 : 4 ≤ edgeCentre b j / shapeMean b j := by rw [le_div_iff₀ h1]; linarith
  have h8 := (scaleRel b j).hδ
  nlinarith

private lemma kappa_eq : (j : ℝ) + b + 3 / 2 = edgeCentre b j / 2 - shapeMean b j := by
  unfold edgeCentre shapeA shapeB; ring

end Params

private lemma hasDerivAt_largestEigCdf (b : ℕ) {j : ℕ} (hj : Odd (j + 1)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (largestEigCdf (j + 1 + 1 + (2 * b + 1)) (j + 1 + 1))
      (1 / 2 * (endDensity (2 * b + 1) (j + 1) t + edgeCoeff b j t * topVal b j t / √t)
        * largestEigCdf (j + 1 + 1 + (2 * b + 1)) (j + 1 + 1) t) t := by
  obtain ⟨K, hK⟩ := exists_largestEigCdf_eq (j + 1 + 1) b
  have h1 := (hasDerivAt_absVdmInt b hj ht).const_mul K
  have h2 : largestEigCdf (j + 1 + 1 + (2 * b + 1)) (j + 1 + 1) =ᶠ[𝓝 t]
      fun t => K * absVdmInt (j + 1 + 1) (halfMeasure b t) := by
    filter_upwards [lt_mem_nhds ht] with s hs using hK s hs.le
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  rw [hK t ht.le, ← twiceLogDeriv_eq ht]; ring

private lemma tendsto_compVal_div_topVal (b j : ℕ) :
    Tendsto (fun t => compVal b j t / topVal b j t) atTop
    (𝓝 0) := by
  have h1 := ((tendsto_normSqT_ratio (2 * b + 1) j).mul
    ((tendsto_endVal_ratio (2 * b + 1) j).inv₀ one_ne_zero)).mul tendsto_inv_atTop_zero
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have e1 := endVal_pos (2 * b + 1) ht j
  have e2 := endVal_pos (2 * b + 1) ht (j + 1)
  have e3 := normSqT_pos (2 * b + 1) ht j
  have e4 := normSqT_pos (2 * b + 1) ht (j + 1)
  have e5 := halfWeight_pos b ht
  have e6 := Real.sqrt_pos.2 ht
  have e7 := Real.sqrt_pos.2 e4
  have e8 : √(normSqT (2 * b + 1) (j + 1) t) ^ 2 = normSqT (2 * b + 1) (j + 1) t :=
      Real.sq_sqrt e4.le
  rw [compVal, topVal]
  generalize √(normSqT (2 * b + 1) (j + 1) t) = g at *
  rw [← e8]
  field_simp

/-- **The finite-size edge system.** Let `j + 1` be odd, `p = j + 2` and `n = p + 2b + 1`, and let
`F(s)` be the distribution function at `t₀ + σ s` of the largest eigenvalue of
`c₁ c₁ᵀ + ⋯ + c_p c_pᵀ`, for independent standard Gaussian vectors `cᵢ` in `ℝⁿ`, where
`t₀ = edgeCentre b j` and `σ = edgeScale b j`. Together with the functions of `s` obtained by
evaluating `topVal b j`, `compVal b j`, `endDensity (2 * b + 1) (j + 1)` and `edgeCoeff b j` at
`t₀ + σ s` and rescaling them as in the statement, `F` solves the scaled edge system with parameters
`ε = edgeEps b j` and `δ = edgeDel b j`. -/
theorem edgeSolution_largestEigCdf (b : ℕ) {j : ℕ} (hj : Odd (j + 1)) :
    EdgeSolution (edgeEps b j) (edgeDel b j)
      (fun s => topVal b j (edgeCentre b j + edgeScale b j * s) / √(edgeDel b j))
      (fun s => edgeDel b j * (compVal b j (edgeCentre b j + edgeScale b j * s)
        - shapeMean b j * topVal b j (edgeCentre b j + edgeScale b j * s)) / √(edgeDel b j))
      (fun s => edgeScale b j * endDensity (2 * b + 1) (j + 1) (edgeCentre b j + edgeScale b j * s))
      (fun s => edgeCoeff b j (edgeCentre b j + edgeScale b j * s) / √(shapeMean b j))
      (fun s => largestEigCdf (j + 1 + 1 + (2 * b + 1)) (j + 1 + 1)
        (edgeCentre b j + edgeScale b j * s))
      (logComp (shapeA b j) (shapeB j) (normSqLim b j) (shapeMean b j) (edgeCentre b j)
        (edgeScale b j) (edgeEps b j) (edgeDel b j))
      (√(normSqLim b j) * halfMomentLim b j
        / (2 * ((j.factorial : ℝ) * ((j + (2 * b + 1)).factorial : ℝ))) / √(shapeMean b j)) := by
  have h := scaleRel b j
  have hκ := kappa_eq b j
  have hsq := shapeMean_sq b j
  have hlim : Tendsto (fun s => edgeCentre b j + edgeScale b j * s) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (edgeScale_pos b j))
  have dQ : ∀ s, 0 < 1 + edgeDel b j * s → HasDerivAt (topVal b j)
      (((edgeCentre b j / 2 - shapeMean b j - (edgeCentre b j + edgeScale b j * s) / 2)
          * topVal b j (edgeCentre b j + edgeScale b j * s)
        + compVal b j (edgeCentre b j + edgeScale b j * s) - (edgeCentre b j + edgeScale b j * s)
          * topVal b j (edgeCentre b j + edgeScale b j * s) ^ 3 / 2) /
              (edgeCentre b j + edgeScale b j * s))
      (edgeCentre b j + edgeScale b j * s) := by
    intro s hs
    rw [← hκ]; exact hasDerivAt_topVal (h.t_pos hs) j
  have dP : ∀ s, 0 < 1 + edgeDel b j * s → HasDerivAt (compVal b j)
      ((((edgeCentre b j + edgeScale b j * s) / 2 - (edgeCentre b j / 2 - shapeMean b j))
          * compVal b j (edgeCentre b j + edgeScale b j * s)
        - shapeMean b j ^ 2 * topVal b j (edgeCentre b j + edgeScale b j * s) +
            (edgeCentre b j + edgeScale b j * s)
          * endDensity (2 * b + 1) (j + 1) (edgeCentre b j + edgeScale b j * s)
              * topVal b j (edgeCentre b j + edgeScale b j * s)
        + 3 / 2 * (edgeCentre b j + edgeScale b j * s)
            * topVal b j (edgeCentre b j + edgeScale b j * s) ^ 2
          * compVal b j (edgeCentre b j + edgeScale b j * s)) /
              (edgeCentre b j + edgeScale b j * s))
      (edgeCentre b j + edgeScale b j * s) := by
    intro s hs
    have e : shapeMean b j ^ 2 = ((j : ℝ) + 1) * (j + 2 * b + 2) := by
      rw [hsq]; unfold shapeA shapeB; ring
    rw [← hκ, e]; exact hasDerivAt_compVal (h.t_pos hs) j
  have hP : ∀ s, topVal b j (edgeCentre b j + edgeScale b j * s) / √(edgeDel b j) + edgeEps b j *
      (edgeDel b j
      * (compVal b j (edgeCentre b j + edgeScale b j * s) - shapeMean b j * topVal b j
          (edgeCentre b j + edgeScale b j * s)) / √(edgeDel b j))
      = compVal b j (edgeCentre b j + edgeScale b j * s) / (shapeMean b j * √(edgeDel b j)) := by
    intro s
    have h1 := h.hl; have h2 := h.hε; have h3 := h.hδ
    rw [h.a0_eq]; field_simp; ring
  have hl := h.hl; have hε := h.hε; have hδ := h.hδ; have ha := h.a0_pos
  refine
    { hε := hε
      hδ := hδ
      hδε := edgeDel_le b j
      dq := fun s hs => scaled_q h hs (dQ s hs)
      dp := fun s hs => scaled_p h hs (dQ s hs) (dP s hs)
      du := fun s hs => scaled_u h hs (hasDerivAt_t_mul_endDensity (h.t_pos hs) j)
      dK := fun s hs => scaled_K h hs (hasDerivAt_edgeCoeff hj (h.t_pos hs))
      dF := fun s hs => scaled_F h hs (hasDerivAt_largestEigCdf b hj (h.t_pos hs))
      q_pos := fun s hs => div_pos (topVal_pos (h.t_pos hs) j) hl
      P_pos := fun s hs => by
        rw [hP]; exact div_pos (compVal_pos (h.t_pos hs) j) (mul_pos ha hl)
      u_nonneg := fun s hs => mul_nonneg h.sg_pos.le (Finset.sum_nonneg fun i _ => by
        have h1 := laguerreWeight_pos (2 * b + 1) (h.t_pos hs)
        have h2 := normSqT_pos (2 * b + 1) (h.t_pos hs) i
        positivity)
      F_nonneg := fun s _ => measureReal_nonneg
      F_le := fun s _ => largestEigCdf_le_one _ _ _
      dG := fun s hs => hasDerivAt_logComp h (shapeA_pos b j) (shapeB_pos j) hsq
          (by unfold edgeCentre; ring) hs
      limG := ?_
      limP := ?_
      limu := ?_
      limK := ((tendsto_edgeCoeff hj).comp hlim).div_const _
      limF := (tendsto_largestEigCdf _ _).comp hlim }
  · -- normalisation at infinity
    have h1 := (tendsto_log_topVal b j).comp hlim
    have h2 : Tendsto (fun s => edgePot (shapeA b j) (shapeB j) (shapeMean b j)
        (smallRoot (edgeEps b j) s)) atTop (𝓝 0) := by
      have hc : ContinuousAt (edgePot (shapeA b j) (shapeB j) (shapeMean b j)) 0 := by
        unfold edgePot
        have e1 : (1:ℝ) + shapeMean b j * 0 / shapeA b j ≠ 0 := by simp
        have e2 : (1:ℝ) + shapeMean b j * 0 / shapeB j ≠ 0 := by simp
        fun_prop (disch := assumption)
      have h3 := hc.tendsto.comp (tendsto_smallRoot hε)
      have h4 : edgePot (shapeA b j) (shapeB j) (shapeMean b j) 0 = 0 := by simp [edgePot]
      rw [h4] at h3; exact h3
    have h3 : Tendsto (fun s => 1 / 2 * Real.log (1 - smallRoot (edgeEps b j) s ^ 2)) atTop
        (𝓝 0) := by
      have h4 : Tendsto (fun s => 1 - smallRoot (edgeEps b j) s ^ 2) atTop (𝓝 1) := by
        have := ((tendsto_smallRoot hε).pow 2).const_sub 1
        simpa using this
      have h5 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h4).const_mul (1 / 2 : ℝ)
      simpa using h5
    have h4 := ((h1.add h2).add h3).add_const (1 / 2 * Real.log (normSqLim b j))
    have h5 : -(1 / 2) * Real.log (normSqLim b j) + 0 + 0 + 1 / 2 * Real.log (normSqLim b j)
        = 0 := by
      ring
    rw [h5] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have hs' : 0 < 1 + edgeDel b j * s := by positivity
    simp only [Function.comp]
    rw [Real.log_div (topVal_pos (h.t_pos hs') j).ne' hl.ne', Real.log_sqrt hδ.le, logComp, ← hκ]
    ring
  · have h1 := ((tendsto_compVal_div_topVal b j).comp hlim).div_const (shapeMean b j)
    rw [zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have hs' : 0 < 1 + edgeDel b j * s := by positivity
    have h2 := topVal_pos (b := b) (h.t_pos hs') j
    rw [hP]
    simp only [Function.comp]
    field_simp
  · have h1 := ((tendsto_t_mul_endDensity (2 * b + 1) (j + 1)).comp hlim).const_mul
        (edgeScale b j / edgeCentre b j)
    rw [mul_zero] at h1
    refine h1.congr fun s => ?_
    simp only [Function.comp]
    have := h.t0_pos
    rw [h.t_eq]; field_simp

end

end MathlibExt.Probability.TracyWidom
