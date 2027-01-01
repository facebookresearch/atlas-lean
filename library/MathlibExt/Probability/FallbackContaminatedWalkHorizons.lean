/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Endpoint substitution at two walk horizons

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37. Vadhan propagates finite walks by matrix
multiplication. The whole-run replacement model and horizon inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FallbackContaminatedWalkHorizons
open Finset Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Origin-independent fallback mass table.** A failed experiment replaces its
endpoint by a sample independent of the starting state. The supplied row includes the failure
probability, so its sum is the chance that a run uses the replacement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37. Vadhan expresses transitions in row form. The
common-row endpoint substitution is defined here. -/
abbrev common (v : I → ℝ) : Matrix I I ℝ := Matrix.replicateRow I v

/-- **Two endpoint horizons identify a common fallback without observing failures.**
Suppose the same positive success fraction and fallback mass row apply at both horizons of
a finite row-stochastic walk. For each starting state, conditional on success the endpoint
has its original walk law at each horizon. Assume the observed one-step matrix is invertible
and two rows
of the observed two-step matrix differ at a known destination. Their contrast gives the
success fraction, after which one row multiplication recovers the fallback and the original
transition matrix. Without any row contrast an identity on a singleton has arbitrary success rate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37. Vadhan composes successive transitions. The
two-horizon endpoint replacement inverse is proved here. -/
theorem recover (P A B : Matrix I I ℝ) [Invertible A] (t : ℝ) (v : I → ℝ) (pos : 0 < t)
    (rows : ∀ i, (∑ j, P i j) = 1) (one : A = t • P + common v)
    (two : B = t • (P * P) + common v) (i k j : I) (ne : B i j ≠ B k j) :
    let T := ((A*A) i j-(A*A) k j)/(B i j-B k j)
    let V := (A*A-T • B)*A⁻¹
    T=t ∧ V=common v ∧ T⁻¹ • (A-V)=P ∧
      (∀ s : ℝ,0 < s → s < 1 → let Q := (1 : Matrix Unit Unit ℝ)
        s • Q+common (fun _ ↦ 1-s)=Q ∧ s • (Q*Q)+common (fun _ ↦ 1-s)=Q) := by
  intro T V
  have flat : P*common v=common v := by
    ext x y; change (∑ z,P x z*v y)=v y; rw [← sum_mul,rows,one_mul]
  have eq : A*A=t • B+common v*A := by
    calc A*A = (t • P+common v)*A := by rw [← one]
         _ = t • (P*A)+common v*A := by rw [add_mul,Matrix.smul_mul]
         _ = t • B+common v*A := by congr 1; rw [one,mul_add,Matrix.mul_smul,flat,← two]
  have independent x y : (common v*A) x y=∑ z,v z*A z y := rfl
  have contrast : T=t := by
    dsimp only [T]; apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr; rw [eq]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,independent]; ring
  have row : V=common v := by
    dsimp only [V]; rw [contrast,eq,add_sub_cancel_left,mul_assoc,mul_inv_of_invertible, mul_one]
  refine ⟨contrast,row,?_,?_⟩
  · rw [contrast,row,one,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
  · intro s _ _ Q; have h : s • Q+common (fun _ ↦ 1-s)=Q := by
      ext x y; cases x; cases y; simp [common,Q]
    exact ⟨h,by simpa [Q] using h⟩

end MathlibExt.Probability.FallbackContaminatedWalkHorizons
