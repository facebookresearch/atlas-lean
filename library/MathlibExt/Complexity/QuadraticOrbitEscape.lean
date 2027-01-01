/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Analysis.Mandelbrot
import Mathlib.Tactic

/-! # A finite escape test for the quadratic critical orbit -/

@[expose] public section
namespace QuadraticEscape

/-! **Iterate the quadratic update starting at the critical point.**
The parameter is fixed and complex. Index zero denotes the initial value, so index one
is the parameter itself. Only exact finite iterates occur in the escape certificate.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §14.3.3, Definition 14.24 and the escape exercise following it, p. 265,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This recurrence is the orbit in the
definition of the parameter set. -/
open MathlibExt.Analysis.MandelbrotWanted.ComplexAnalysis.MandelbrotProblem (Tc)

/-- **A large iterate above the parameter norm forces persistent growth.**
Suppose an iterate has norm $R>2$ and the parameter norm is at most $R$. Every further
step increases the running lower bound by at least $R(R-2)>0$. Consequently a single
crossing gives arbitrarily large later norms, not just the existence of an outside point.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §14.3.3, Definition 14.24 and the escape exercise following it, p. 265,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This quantitative lower estimate
supplies the escape direction of the exercise. -/
theorem growth (c : ℂ) (n : Nat) (cross : 2 < ‖(Tc c)^[n] 0‖)
    (dom : ‖c‖ ≤ ‖(Tc c)^[n] 0‖) (k : Nat) :
    ‖(Tc c)^[n] 0‖ + (k:ℝ)*(‖(Tc c)^[n] 0‖*(‖(Tc c)^[n] 0‖-2)) ≤ ‖(Tc c)^[(n+k)] 0‖ := by
  let R := ‖(Tc c)^[n] 0‖
  have pos : 0 < R*(R-2) := by dsimp [R]; positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have below : R ≤ ‖(Tc c)^[(n+k)] 0‖ := by
      apply le_trans _ ih; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) pos.le)
    have tri : ‖(Tc c)^[(n+k)] 0‖^2 ≤ ‖(Tc c)^[(n+k+1)] 0‖+‖c‖ := by
      have e := norm_add_le (((Tc c)^[(n+k)] 0)^2+c) (-c)
      rw [Function.iterate_succ_apply']
      simpa [Tc,add_assoc,norm_pow] using e
    have prod := mul_nonneg (sub_nonneg.mpr below)
      (show 0 ≤ ‖(Tc c)^[(n+k)] 0‖+R-1 by dsimp [R]; linarith)
    rw [←Nat.add_assoc]; push_cast; dsimp [R] at *; nlinarith

/-- **A radius-two witness exists exactly for unbounded critical orbits.**
Unboundedness means that for every real bound some finite iterate exceeds it. If the
parameter norm is at most two, a crossing already dominates it. Otherwise the very first
iterate supplies the dominating crossing. Equality at the threshold is deliberately not
enough: the orbit for parameter minus two reaches norm two and stays bounded.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §14.3.3, Definition 14.24 and the escape exercise following it, p. 265,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the finite escape
criterion, not any impossibility of deciding membership or a runtime bound for numerical
approximations. -/
theorem unbounded_iff (c : ℂ) : (∀ B : ℝ, ∃ k, B < ‖(Tc c)^[k] 0‖) ↔ ∃ n, 2 < ‖(Tc c)^[n] 0‖ := by
  constructor
  · exact fun all => all 2
  · rintro ⟨n,h⟩ B
    have witness : ∃ j, 2 < ‖(Tc c)^[j] 0‖ ∧ ‖c‖ ≤ ‖(Tc c)^[j] 0‖ := by
      by_cases hc : ‖c‖ ≤ 2
      · exact ⟨n,h,hc.trans h.le⟩
      · exact ⟨1,by simpa [Tc] using lt_of_not_ge hc,by simp [Tc]⟩
    obtain ⟨j,hj,hc⟩ := witness
    let d := ‖(Tc c)^[j] 0‖*(‖(Tc c)^[j] 0‖-2)
    have pos : 0 < d := by dsimp [d]; positivity
    obtain ⟨k,hk⟩ := exists_nat_gt (B/d)
    have ht : B < (k:ℝ)*d := (div_lt_iff₀ pos).mp hk
    exact ⟨j+k,lt_of_lt_of_le (by linarith [norm_nonneg ((Tc c)^[j] 0)] :
      B < ‖(Tc c)^[j] 0‖+(k:ℝ)*d) (growth c j hj hc k)⟩

end QuadraticEscape
