/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **When does increasing the width of consecutive clock averages reduce their difference?**
Let $w,d,b$ be the nonnegative readout variance, walk-increment variance and squared slope
of a clock with independent centered noise. At integer width $j>0$, let $E_j$ be half the
raw second moment of the difference of two adjacent block averages. The squared increment
weights have numerator $j^2+2\sum_{i=0}^{j-1}i^2$ and denominator $j^2$. Then
$E_{j+1}\le E_j$ exactly when $j(j+1)[2d+3b(2j+1)]\le 6w+d$, including ties.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660, poses parameter estimation for a linear stochastic
system. Proved here: the width comparison for specified drift and noise components.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_window_drift_noise_spectrum (w d b : NNReal) (j : ℕ) (hj : 0 < j) :
    let E := fun k : ℕ => (w : ℝ)/k+(b : ℝ)*k^2/2+
      (d : ℝ)*((k : ℝ)^2+2*∑ i∈range k,(i : ℝ)^2)/(2*k^2)
    E (j+1)≤E j ↔ (j : ℝ)*(j+1)*(2*(d : ℝ)+3*(b : ℝ)*(2*j+1))≤6*(w : ℝ)+d := by
  intro E
  have sqsum (k : ℕ) : 6*(∑ i∈range k,(i : ℝ)^2)=(k : ℝ)*(k-1)*(2*k-1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ]; push_cast; linarith only [ih]
  have p : (0 : ℝ)<j := by exact_mod_cast hj
  have gap : 6*(E (j+1)-E j)*((j : ℝ)*(j+1))=
      (j : ℝ)*(j+1)*(2*(d : ℝ)+3*(b : ℝ)*(2*j+1))-(6*(w : ℝ)+d) := by
    dsimp only [E]; rw [sum_range_succ]; push_cast
    have S : (∑ i∈range j,(i : ℝ)^2)=(j : ℝ)*(j-1)*(2*j-1)/6 := by linarith only [sqsum j]
    rw [S]; field_simp; ring
  have prod : 0<6*((j : ℝ)*(j+1)) := by positivity
  constructor
  · intro h; nlinarith only [gap,mul_nonneg (sub_nonneg.mpr h) prod.le]
  · intro h; apply sub_nonpos.mp; apply nonpos_of_mul_nonpos_left (b:=6*((j : ℝ)*(j+1))) _ prod
    linarith only [gap,h]

end InformationTheory
