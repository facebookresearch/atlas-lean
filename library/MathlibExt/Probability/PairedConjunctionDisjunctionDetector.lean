/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Calibrating one detector with paired AND and OR reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite draws, pp. 24–25; §3.5, pairwise tests, pp. 64, 68–69. Vadhan analyzes
independent draws and pair statistics. The mixed logical probes and unknown common detector
inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedConjunctionDisjunctionDetector

/-- **Two readouts for a pair of independent coins.** Use a detector with false
positive probability $f$ and gain $g$ over that floor for both logical operations. The
first component measures concurrence and the second measures at least one success.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite draws, pp. 24–25; §3.5, pairwise tests, pp. 64, 68–69. Vadhan uses
independent repetitions and pair statistics. These two matched logical probes are defined here.
-/
def readout (f g x y : ℝ) := (f+g*x*y,f+g*(x+y-x*y))

/-- **Three distinct anchor biases suffice to calibrate every coin and the detector.**
Use a common strictly positive gain and the same detector floor everywhere. Pair distinct
independent sites in both the conjunction and disjunction modes. If three specified anchor
coins have pairwise different biases, the two arrays identify every bias, the gain and the
floor. Even with valid nonzero gains two homogeneous models can instead agree on every pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite draws, pp. 24–25; §3.5, pairwise tests, pp. 64, 68–69. Vadhan analyzes
independent trials through paired observations. The calibration using both logical probes and its
homogeneous ambiguity are proved here. -/
theorem identify {I : Type*} (p : I → ℝ) (a b c : I) (ab : p a ≠ p b) (ac : p a ≠ p c)
    (bc : p b ≠ p c) (f g : ℝ) (gain : 0 < g) :
    let D := fun i j ↦ readout f g (p i) (p j)
    let S := fun i j ↦ (D i j).1+(D i j).2
    (∀ i,∃ j k,i≠j ∧ i≠k ∧ S i j≠S i k ∧ p i=((D i j).1-(D i k).1)/(S i j-S i k)) ∧
      (∀ q F G,(∀ i j,i≠j → readout F G (q i) (q j)=D i j) → q=p ∧ G=g ∧ F=f) ∧
      readout (1/4) (1/2) (1/2) (1/2)=readout (5/16) (9/16) (1/3) (1/3) := by
  intro D S
  have total (F G x y : ℝ) : (readout F G x y).1+(readout F G x y).2=2*F+G*(x+y) := by
    dsimp [readout]; ring
  have ratio (F G x y z : ℝ) :
      (readout F G x y).1-(readout F G x z).1=x*((2*F+G*(x+y))-(2*F+G*(x+z))) := by
    dsimp [readout]; ring
  have anchor i : ∃ j k,i≠j ∧ i≠k ∧ p j≠p k := by
    by_cases h : i=a
    · subst i; exact ⟨b,c,fun e ↦ ab (congrArg p e),fun e ↦ ac (congrArg p e),bc⟩
    · by_cases v : i=b
      · subst i; exact ⟨a,c,h,fun e ↦ bc (congrArg p e),ac⟩
      · exact ⟨a,b,h,v,ab⟩
  have form (i j k : I) (ne : p j≠p k) : S i j≠S i k ∧
      p i=((D i j).1-(D i k).1)/(S i j-S i k) := by
    have delta : S i j-S i k=g*(p j-p k) := by dsimp only [S,D]; rw [total,total]; ring
    have nz := mul_ne_zero gain.ne' (sub_ne_zero.mpr ne)
    refine ⟨fun eq ↦ nz (delta ▸ sub_eq_zero.mpr eq),(eq_div_iff (delta ▸ nz)).mpr ?_⟩
    dsimp only [D,S]; rw [total,total,ratio]
  refine ⟨?_,?_,by norm_num [readout]⟩
  · intro i; obtain ⟨j,k,ij,ik,ne⟩ := anchor i; exact ⟨j,k,ij,ik,form i j k ne⟩
  · intro q F G fit
    have sums i j (ij : i≠j) : 2*F+G*(q i+q j)=S i j := by rw [← total,fit _ _ ij]
    have qp : q=p := by
      funext i; obtain ⟨j,k,ij,ik,ne⟩ := anchor i; obtain ⟨nz,inv⟩ := form i j k ne
      have e := ratio F G (q i) (q j) (q k); rw [sums i j ij,sums i k ik,fit i j ij,fit i k ik] at e
      rw [inv]; exact (eq_div_iff (sub_ne_zero.mpr nz)).mpr e.symm
    subst q; obtain ⟨j,k,aj,ak,ne⟩ := anchor a
    have h := sums a j aj; have v := sums a k ak; dsimp only [S,D] at h v; rw [total] at h v
    have Gg : G=g := by apply mul_right_cancel₀ (sub_ne_zero.mpr ne); linear_combination h-v
    rw [Gg] at h; exact ⟨rfl,Gg,by linarith only [h]⟩

end MathlibExt.Probability.PairedConjunctionDisjunctionDetector
