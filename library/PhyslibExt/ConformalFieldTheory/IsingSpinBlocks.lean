/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import MathlibExt.Analysis.ODE.GreenKernel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The reduced four-spin blocks of the Ising model

Explicit real blocks for the spin field of conformal weight `h = 1/16`.

## i. Overview

The reduced chiral four-spin blocks are `H±(x) = sqrt((1 ± sqrt(1-x))/2)`.
Their physical real cross-ratio domain is `0 < x < 1`. The corresponding BPZ equation is
`x(1-x)H'' + (1/2-x)H' + H/16 = 0`. We specify the functions and differential operator
using Mathlib's `deriv` and prove both channels solve it on `0 < x < 1`. The derivative
and its differentiability are proved separately on this interval. For `0 ≤ x ≤ 1`,
reflection gives `H₊(1-x) = (H₊(x)+H₋(x))/sqrt(2)` and
`H₋(1-x) = (H₊(x)-H₋(x))/sqrt(2)`. The ordered Wronskian is
`H₊H₋' - H₋H₊' = 1/(4 sqrt(x) sqrt(1-x))` on `0 < x < 1`.
Every square root is `Real.sqrt`, which is zero on negative arguments; `deriv` is zero
at points where its input function is not differentiable.

## ii. Key results

- `spinBlock_bpz`: both branches solve the second-order BPZ equation.
- `blockPlus_crossing`, `blockMinus_crossing`: the real change-of-channel identities.
- `blockWronskian_eq`, `blockWronskian_pos`: the closed form and positive Wronskian.
- `blockWronskian_eq_greenKernel`: the bridge to the two-solution Wronskian API.

## iii. Table of contents

- A. The reduced blocks.
- B. Derivatives and the BPZ equation.
- C. Crossing and channel normalizations.
- D. The two independent channels.

## iv. References

- [E. Ardonne, *CFT-course fall 2008, exercise set 6*
  (problem 2b, (1), p. 1; problem 3, pp. 1–2)][ardonne2008cftset6].
- [P. Di Francesco, P. Mathieu and D. Sénéchal, *Conformal Field Theory*][difrancesco1997cft].

Ardonne gives the BPZ equation and the reduced block formulas. The real branch calculus,
crossing identities and Wronskian normalization are derived here.
-/

@[expose] public section

namespace ConformalFieldTheory.Ising

open Filter
open scoped Topology

/-! ## A. The reduced blocks -/

/-- For real `σ` and `x`, `spinBlock σ x = √((1 + σ√(1-x))/2)`.
Each square root is `Real.sqrt`, with value zero on negative arguments. The physical
spin channels use `σ = 1` and `σ = -1`.

Source: [E. Ardonne, *CFT-course fall 2008, exercise set 6*
(problem 3, pp. 1–2)][ardonne2008cftset6]. -/
noncomputable def spinBlock (σ x : ℝ) : ℝ :=
  Real.sqrt ((1 + σ * Real.sqrt (1 - x)) / 2)

/-- The identity-channel reduced four-spin block is
`H₊(x) = blockPlus x = √((1 + √(1-x))/2)` for real `x`.
Both roots use `Real.sqrt`, which is zero on negative arguments.

Source: [E. Ardonne, *CFT-course fall 2008, exercise set 6*
(problem 3, pp. 1–2)][ardonne2008cftset6]. -/
noncomputable def blockPlus (x : ℝ) : ℝ := spinBlock 1 x

/-- The energy-channel reduced four-spin block is
`H₋(x) = blockMinus x = √((1 - √(1-x))/2)` for real `x`.
Both roots use `Real.sqrt`, which is zero on negative arguments.

Source: [E. Ardonne, *CFT-course fall 2008, exercise set 6*
(problem 3, pp. 1–2)][ardonne2008cftset6]. -/
noncomputable def blockMinus (x : ℝ) : ℝ := spinBlock (-1) x

/-- For `f : ℝ → ℝ`, the reduced Ising BPZ operator at `h = 1/16` is
`bpzOperator f x = x(1-x)f″(x) + (1/2-x)f′(x) + f(x)/16`.
Here `f′ = deriv f` and `f″ = deriv (deriv f)`. Mathlib's `deriv` has value zero
where its input function is not differentiable; the definition assumes no differentiability.

Source: [E. Ardonne, *CFT-course fall 2008, exercise set 6*
(problem 2b, (1), p. 1)][ardonne2008cftset6], specialized to `h = 1/16`. -/
noncomputable def bpzOperator (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * (1 - x) * deriv (deriv f) x + (1 / 2 - x) * deriv f x + f x / 16

/-- For all real `σ` and `x`, `√((1 + σ√(1-x))/2) ≥ 0`, with `Real.sqrt` used
for both roots, including its value zero on negative arguments. -/
lemma spinBlock_nonneg (σ x : ℝ) : 0 ≤ spinBlock σ x := Real.sqrt_nonneg _

private lemma sqrt_one_sub_lt_one {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    Real.sqrt (1 - x) < 1 := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1 - x by linarith [hx.2])
  nlinarith [Real.sqrt_nonneg (1 - x), hx.1]

/-- If `σ = 1` or `σ = -1` and `0 ≤ x ≤ 1`, the square of
`H(x) = √((1 + σ√(1-x))/2)` is `(1 + σ√(1-x))/2`, using `Real.sqrt`. -/
lemma spinBlock_sq {σ x : ℝ} (hσ : σ = 1 ∨ σ = -1) (hx : x ∈ Set.Icc 0 1) :
    spinBlock σ x ^ 2 = (1 + σ * Real.sqrt (1 - x)) / 2 := by
  apply Real.sq_sqrt
  have hu := Real.sq_sqrt (show 0 ≤ 1 - x by linarith [hx.2])
  rcases hσ with rfl | rfl <;> nlinarith [Real.sqrt_nonneg (1 - x), hx.1]

/-- If `σ = 1` or `σ = -1` and `0 < x < 1`, then
`√((1 + σ√(1-x))/2) > 0`, using `Real.sqrt` for both roots. -/
lemma spinBlock_pos {σ x : ℝ} (hσ : σ = 1 ∨ σ = -1) (hx : x ∈ Set.Ioo 0 1) :
    0 < spinBlock σ x := by
  apply Real.sqrt_pos.2
  have hu := sqrt_one_sub_lt_one hx
  rcases hσ with rfl | rfl <;> nlinarith [Real.sqrt_nonneg (1 - x)]

/-! ## B. Derivatives and the BPZ equation -/

/-- Closed form of the first derivative on the physical open interval. -/
private noncomputable def firstDerivative (σ x : ℝ) : ℝ :=
  -σ / (8 * Real.sqrt (1 - x) * spinBlock σ x)

/-- Closed form of the second derivative on the physical open interval. -/
private noncomputable def secondDerivative (σ x : ℝ) : ℝ :=
  -σ / (16 * Real.sqrt (1 - x) ^ 3 * spinBlock σ x) -
    σ ^ 2 / (64 * Real.sqrt (1 - x) ^ 2 * spinBlock σ x ^ 3)

private lemma hasDerivAt_sqrt_one_sub {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y : ℝ => Real.sqrt (1 - y)) (-1 / (2 * Real.sqrt (1 - x))) x := by
  simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).sqrt
    (by change 1 - x ≠ 0; linarith)

/-- If `σ = 1` or `σ = -1` and `0 < x < 1`, the function
`H(y) = √((1 + σ√(1-y))/2)` has real derivative `-σ/(8√(1-x)H(x))` at `x`.
All roots are `Real.sqrt`. This derivative formula is derived here from the block formula.

Source: [E. Ardonne, *CFT-course fall 2008, exercise set 6*
(problem 3, pp. 1–2)][ardonne2008cftset6]. -/
lemma hasDerivAt_spinBlock {σ x : ℝ} (hσ : σ = 1 ∨ σ = -1) (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (spinBlock σ) (-σ / (8 * Real.sqrt (1 - x) * spinBlock σ x)) x := by
  have hu := hasDerivAt_sqrt_one_sub hx.2
  have hrad : (1 + σ * Real.sqrt (1 - x)) / 2 ≠ 0 := by
    have hpos := spinBlock_pos hσ hx
    exact (Real.sqrt_pos.1 hpos).ne'
  have h := (((hasDerivAt_const x (1 : ℝ)).add (hu.const_mul σ)).div_const 2).sqrt hrad
  change HasDerivAt (spinBlock σ) _ x at h
  refine h.congr_deriv ?_
  have hu₀ := (Real.sqrt_pos.2 (show 0 < 1 - x by linarith [hx.2])).ne'
  have hb₀ := (spinBlock_pos hσ hx).ne'
  change (0 + σ * (-1 / (2 * Real.sqrt (1 - x)))) / 2 / (2 * spinBlock σ x) = _
  field_simp [hu₀, hb₀]
  ring

private lemma hasDerivAt_firstDerivative {σ x : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hx : x ∈ Set.Ioo 0 1) : HasDerivAt (firstDerivative σ) (secondDerivative σ x) x := by
  have hu := hasDerivAt_sqrt_one_sub hx.2
  have hb := hasDerivAt_spinBlock hσ hx
  have hu₀ := (Real.sqrt_pos.2 (show 0 < 1 - x by linarith [hx.2])).ne'
  have hb₀ := (spinBlock_pos hσ hx).ne'
  have hden : 8 * Real.sqrt (1 - x) * spinBlock σ x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hu₀) hb₀
  have h := (hasDerivAt_const x (-σ)).div ((hu.const_mul 8).mul hb) hden
  change HasDerivAt (firstDerivative σ) _ x at h
  refine h.congr_deriv ?_
  dsimp [secondDerivative]
  field_simp [hu₀, hb₀]
  ring

private lemma hasDerivAt_deriv_spinBlock {σ x : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hx : x ∈ Set.Ioo 0 1) : HasDerivAt (deriv (spinBlock σ)) (secondDerivative σ x) x := by
  have heq : deriv (spinBlock σ) =ᶠ[𝓝 x] firstDerivative σ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hasDerivAt_spinBlock hσ hy).deriv
  exact (hasDerivAt_firstDerivative hσ hx).congr_of_eventuallyEq heq

/-- If `σ = 1` or `σ = -1` and `0 < x < 1`, the real derivative function
`deriv H`, for `H(y) = √((1 + σ√(1-y))/2)`, is differentiable at `x`.
The roots are `Real.sqrt`; `deriv` is Mathlib's total derivative function.
This differentiability result is derived here from the block formula.

Source: [E. Ardonne, *CFT-course fall 2008, exercise set 6*
(problem 3, pp. 1–2)][ardonne2008cftset6]. -/
lemma differentiableAt_deriv_spinBlock {σ x : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hx : x ∈ Set.Ioo 0 1) : DifferentiableAt ℝ (deriv (spinBlock σ)) x :=
  (hasDerivAt_deriv_spinBlock hσ hx).differentiableAt

private lemma bpz_expression (σ x u b : ℝ) (hu : u ≠ 0) (hb : b ≠ 0)
    (huSq : u ^ 2 = 1 - x) (hσ : σ ^ 2 = 1) :
    x * (1 - x) * (-σ / (16 * u ^ 3 * b) - σ ^ 2 / (64 * u ^ 2 * b ^ 3)) +
        (1 / 2 - x) * (-σ / (8 * u * b)) + b / 16 =
      (4 * b ^ 4 - 4 * σ * u * b ^ 2 - x) / (64 * b ^ 3) := by
  have hx : x = 1 - u ^ 2 := by linarith
  rw [hx, hσ]
  field_simp [hu, hb]
  ring

/-- **The reduced Ising BPZ equation.** For `σ = 1` or `σ = -1` and `0 < x < 1`,
`H(y) = √((1 + σ√(1-y))/2)` satisfies
`x(1-x)H″(x) + (1/2-x)H′(x) + H(x)/16 = 0`.
The roots are `Real.sqrt`, `H′ = deriv H` and `H″ = deriv (deriv H)`.

Source: [E. Ardonne, *CFT-course fall 2008, exercise set 6*
(problem 2b, (1), p. 1; problem 3, pp. 1–2)][ardonne2008cftset6],
at conformal weight `h = 1/16`. -/
theorem spinBlock_bpz {σ x : ℝ} (hσ : σ = 1 ∨ σ = -1) (hx : x ∈ Set.Ioo 0 1) :
    bpzOperator (spinBlock σ) x = 0 := by
  have hu₀ := (Real.sqrt_pos.2 (show 0 < 1 - x by linarith [hx.2])).ne'
  have hb₀ := (spinBlock_pos hσ hx).ne'
  have huSq := Real.sq_sqrt (show 0 ≤ 1 - x by linarith [hx.2])
  have hbSq := spinBlock_sq hσ (show x ∈ Set.Icc 0 1 from ⟨hx.1.le, hx.2.le⟩)
  have hσSq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hnum : 4 * spinBlock σ x ^ 4 -
      4 * σ * Real.sqrt (1 - x) * spinBlock σ x ^ 2 - x = 0 := by
    calc
      _ = 1 - σ ^ 2 * Real.sqrt (1 - x) ^ 2 - x := by
        rw [show spinBlock σ x ^ 4 = (spinBlock σ x ^ 2) ^ 2 by ring, hbSq]
        ring
      _ = 0 := by rw [hσSq, huSq]; ring
  rw [bpzOperator, (hasDerivAt_deriv_spinBlock hσ hx).deriv,
    (hasDerivAt_spinBlock hσ hx).deriv]
  dsimp [secondDerivative]
  rw [bpz_expression σ x _ _ hu₀ hb₀ huSq hσSq, hnum]
  simp

/-! ## C. Crossing and channel normalizations -/

/-- For `0 ≤ x ≤ 1`, the identity-channel block `H₊(x) = √((1 + √(1-x))/2)`
satisfies `H₊(x)² = (1 + √(1-x))/2`, using `Real.sqrt`. -/
lemma blockPlus_sq {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    blockPlus x ^ 2 = (1 + Real.sqrt (1 - x)) / 2 := by
  simpa [blockPlus] using spinBlock_sq (σ := 1) (Or.inl rfl) hx

/-- For `0 ≤ x ≤ 1`, the energy-channel block `H₋(x) = √((1 - √(1-x))/2)`
satisfies `H₋(x)² = (1 - √(1-x))/2`, using `Real.sqrt`. -/
lemma blockMinus_sq {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    blockMinus x ^ 2 = (1 - Real.sqrt (1 - x)) / 2 := by
  simpa only [blockMinus, neg_one_mul, ← sub_eq_add_neg] using
    spinBlock_sq (σ := -1) (Or.inr rfl) hx

/-- For `0 ≤ x ≤ 1`, `H₋(x) ≤ H₊(x)`, where
`H₊(x) = √((1 + √(1-x))/2)` and `H₋(x) = √((1 - √(1-x))/2)` use `Real.sqrt`. -/
lemma blockMinus_le_blockPlus {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    blockMinus x ≤ blockPlus x := by
  have hp := blockPlus_sq hx
  have hm := blockMinus_sq hx
  have hp₀ : 0 ≤ blockPlus x := spinBlock_nonneg 1 x
  have hm₀ : 0 ≤ blockMinus x := spinBlock_nonneg (-1) x
  exact (sq_le_sq₀ hm₀ hp₀).mp (by nlinarith [Real.sqrt_nonneg (1 - x)])

/-- For `0 ≤ x ≤ 1`, `2H₊(x)H₋(x) = √x`, where
`H₊(x) = √((1 + √(1-x))/2)` and `H₋(x) = √((1 - √(1-x))/2)` use `Real.sqrt`. -/
lemma two_mul_blockPlus_mul_blockMinus {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    2 * blockPlus x * blockMinus x = Real.sqrt x := by
  have hsq : (2 * blockPlus x * blockMinus x) ^ 2 = x := by
    calc
      _ = 4 * blockPlus x ^ 2 * blockMinus x ^ 2 := by ring
      _ = x := by
        rw [blockPlus_sq hx, blockMinus_sq hx]
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 - x by linarith [hx.2])]
  have hpos : 0 ≤ 2 * blockPlus x * blockMinus x := by
    exact mul_nonneg (mul_nonneg (by norm_num) (spinBlock_nonneg 1 x))
      (spinBlock_nonneg (-1) x)
  nlinarith [Real.sqrt_nonneg x, Real.sq_sqrt hx.1]

/-- **Crossing of the identity channel.** For `0 ≤ x ≤ 1`,
`H₊(1-x) = (H₊(x) + H₋(x))/√2`, where `H₊(y) = √((1 + √(1-y))/2)` and
`H₋(y) = √((1 - √(1-y))/2)`. All roots are `Real.sqrt`.
This crossing identity, including its branch sign, is derived here from the block formulas.

Source: [E. Ardonne, *CFT-course fall 2008, exercise set 6*
(problem 3, pp. 1–2)][ardonne2008cftset6]. -/
theorem blockPlus_crossing {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    blockPlus (1 - x) = (blockPlus x + blockMinus x) / Real.sqrt 2 := by
  have hc : 1 - x ∈ Set.Icc 0 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h₂ := (Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num))
  apply (eq_div_iff h₂.ne').2
  have hs : (blockPlus (1 - x) * Real.sqrt 2) ^ 2 = (blockPlus x + blockMinus x) ^ 2 := by
    rw [mul_pow, blockPlus_sq hc, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have heq : 1 - (1 - x) = x := by ring
    rw [heq]
    nlinarith [blockPlus_sq hx, blockMinus_sq hx, two_mul_blockPlus_mul_blockMinus hx]
  have hp : 0 ≤ blockPlus (1 - x) * Real.sqrt 2 :=
    mul_nonneg (spinBlock_nonneg 1 (1 - x)) h₂.le
  have hq : 0 ≤ blockPlus x + blockMinus x :=
    add_nonneg (spinBlock_nonneg 1 x) (spinBlock_nonneg (-1) x)
  nlinarith

/-- **Crossing of the energy channel.** For `0 ≤ x ≤ 1`,
`H₋(1-x) = (H₊(x) - H₋(x))/√2`, where `H₊(y) = √((1 + √(1-y))/2)` and
`H₋(y) = √((1 - √(1-y))/2)`. All roots are `Real.sqrt`.
The difference is nonnegative on this interval, fixing the branch sign.
This crossing identity is derived here from the block formulas.

Source: [E. Ardonne, *CFT-course fall 2008, exercise set 6*
(problem 3, pp. 1–2)][ardonne2008cftset6]. -/
theorem blockMinus_crossing {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    blockMinus (1 - x) = (blockPlus x - blockMinus x) / Real.sqrt 2 := by
  have hc : 1 - x ∈ Set.Icc 0 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h₂ := (Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num))
  apply (eq_div_iff h₂.ne').2
  have hs : (blockMinus (1 - x) * Real.sqrt 2) ^ 2 = (blockPlus x - blockMinus x) ^ 2 := by
    rw [mul_pow, blockMinus_sq hc, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have heq : 1 - (1 - x) = x := by ring
    rw [heq]
    nlinarith [blockPlus_sq hx, blockMinus_sq hx, two_mul_blockPlus_mul_blockMinus hx]
  have hp : 0 ≤ blockMinus (1 - x) * Real.sqrt 2 :=
    mul_nonneg (spinBlock_nonneg (-1) (1 - x)) h₂.le
  have hq : 0 ≤ blockPlus x - blockMinus x := sub_nonneg.mpr (blockMinus_le_blockPlus hx)
  nlinarith

/-- The identity-channel block `H₊(x) = √((1 + √(1-x))/2)` has `H₊(0) = 1`. -/
@[simp] lemma blockPlus_zero : blockPlus 0 = 1 := by norm_num [blockPlus, spinBlock]

/-- The energy-channel block `H₋(x) = √((1 - √(1-x))/2)` has `H₋(0) = 0`. -/
@[simp] lemma blockMinus_zero : blockMinus 0 = 0 := by norm_num [blockMinus, spinBlock]

/-- The identity-channel block `H₊(x) = √((1 + √(1-x))/2)` has `H₊(1) = 1/√2`. -/
@[simp] lemma blockPlus_one : blockPlus 1 = 1 / Real.sqrt 2 := by
  simpa using blockPlus_crossing (x := 0) (by norm_num)

/-- The energy-channel block `H₋(x) = √((1 - √(1-x))/2)` has `H₋(1) = 1/√2`. -/
@[simp] lemma blockMinus_one : blockMinus 1 = 1 / Real.sqrt 2 := by
  simpa using blockMinus_crossing (x := 0) (by norm_num)

/-! ## D. The two independent channels -/

/-- For real `x`, the ordered Wronskian is
`blockWronskian x = H₊(x)H₋′(x) - H₋(x)H₊′(x)`, where
`H₊(y) = √((1 + √(1-y))/2)` and `H₋(y) = √((1 - √(1-y))/2)`.
Roots are `Real.sqrt`, zero on negative arguments, and primes are Mathlib's `deriv`,
zero at points where the respective input function is not differentiable. -/
noncomputable def blockWronskian (x : ℝ) : ℝ :=
  blockPlus x * deriv blockMinus x - blockMinus x * deriv blockPlus x

/-- For all real `x`, the ordered Ising block Wronskian
`H₊(x)H₋′(x) - H₋(x)H₊′(x)` equals `GreenKernel.wronskian H₊ H₋ x`, whose convention
is `u(x)v′(x) - u′(x)v(x)`. Here `H₊(y) = √((1 + √(1-y))/2)` and
`H₋(y) = √((1 - √(1-y))/2)` use `Real.sqrt`, and primes are Mathlib's `deriv`. -/
lemma blockWronskian_eq_greenKernel (x : ℝ) :
    blockWronskian x = GreenKernel.wronskian blockPlus blockMinus x := by
  simp only [blockWronskian, GreenKernel.wronskian]
  ring

/-- **The Ising block Wronskian.** For `0 < x < 1`,
`H₊(x)H₋′(x) - H₋(x)H₊′(x) = 1/(4√x√(1-x))`, where
`H₊(y) = √((1 + √(1-y))/2)` and `H₋(y) = √((1 - √(1-y))/2)` use `Real.sqrt`,
and primes are Mathlib's `deriv`. The ordered normalization is derived here.

Source: [E. Ardonne, *CFT-course fall 2008, exercise set 6*
(problem 3, pp. 1–2)][ardonne2008cftset6], for the block formulas. -/
lemma blockWronskian_eq {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    blockWronskian x = 1 / (4 * Real.sqrt x * Real.sqrt (1 - x)) := by
  have hp := (hasDerivAt_spinBlock (σ := 1) (Or.inl rfl) hx).deriv
  have hm : deriv blockMinus x = 1 / (8 * Real.sqrt (1 - x) * blockMinus x) := by
    change deriv (spinBlock (-1)) x =
      1 / (8 * Real.sqrt (1 - x) * spinBlock (-1) x)
    simpa only [neg_neg] using
      (hasDerivAt_spinBlock (σ := -1) (Or.inr rfl) hx).deriv
  change deriv blockPlus x = -1 / (8 * Real.sqrt (1 - x) * blockPlus x) at hp
  have hu₀ := (Real.sqrt_pos.2 (show 0 < 1 - x by linarith [hx.2])).ne'
  have hp₀ := (spinBlock_pos (σ := 1) (Or.inl rfl) hx).ne'
  have hm₀ := (spinBlock_pos (σ := -1) (Or.inr rfl) hx).ne'
  have hc : x ∈ Set.Icc 0 1 := ⟨hx.1.le, hx.2.le⟩
  have hsum : blockPlus x ^ 2 + blockMinus x ^ 2 = 1 := by
    rw [blockPlus_sq hc, blockMinus_sq hc]
    ring
  have hden : 8 * Real.sqrt (1 - x) * blockPlus x * blockMinus x =
      4 * Real.sqrt x * Real.sqrt (1 - x) := by
    rw [← two_mul_blockPlus_mul_blockMinus hc]
    ring
  rw [blockWronskian, hp, hm]
  calc
    _ = (blockPlus x ^ 2 + blockMinus x ^ 2) /
        (8 * Real.sqrt (1 - x) * blockPlus x * blockMinus x) := by
      field_simp [hu₀, hp₀, hm₀]
      ring
    _ = _ := by rw [hsum, hden]

/-- For `0 < x < 1`, `H₊(x)H₋′(x) - H₋(x)H₊′(x) > 0`, where
`H₊(y) = √((1 + √(1-y))/2)` and `H₋(y) = √((1 - √(1-y))/2)` use `Real.sqrt`,
and primes are Mathlib's `deriv`. This positivity is derived here from the closed form
`1/(4√x√(1-x))`.

Source: [E. Ardonne, *CFT-course fall 2008, exercise set 6*
(problem 3, pp. 1–2)][ardonne2008cftset6], for the block formulas. -/
lemma blockWronskian_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < blockWronskian x := by
  rw [blockWronskian_eq hx]
  exact one_div_pos.2 (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hx.1))
    (Real.sqrt_pos.2 (by linarith [hx.2])))

end ConformalFieldTheory.Ising
