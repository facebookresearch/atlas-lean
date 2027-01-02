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
# One palindrome calibrates a noisy time arrow

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan propagates walks with a transition matrix. The
common time-reversal reporting error and its calibration by one backtrack are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PalindromeCalibratedWalkArrow

/-- **Directed edge report after a possible reversal of the observation order.**
With common reversal probability $r$, traffic on an ordered pair may instead be reported
under its reverse. The physical direction of the underlying transition is unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan gives the finite walk transition law. The
orientation-error readout of stationary edge traffic is defined here. -/
def arrow {I : Type*} (F : I → I → ℝ) (r : ℝ) i j := (1-r)*F i j+r*F j i

/-- **One informative palindrome fixes the reversal rate and every directed edge flow.**
For a stationary first-order Markov walk with a common edge-independent reversal probability
below one half, suppose the middle state has known positive mass and opposite directed flows
at the chosen edge differ. Record its out-and-back path probability and the full table of
noisy arrows. The squared attenuation follows from these
readings, and the sum and attenuated difference identify each true edge. Conversely any
reversal rate gives the same arrows when all flows are symmetric.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan uses successive finite transitions. The
calibration using a time-symmetric path and the reversible exception are proved here. -/
theorem identify {I : Type*} (F : I → I → ℝ) (r : ℝ) (a b : I) (m : ℝ) (mass : 0 < m)
    (bias : r < 1 / 2) (diff : F a b ≠ F b a) :
    let A := arrow F r; let h := F a b*F b a/m
    let v := (A a b+A b a)^2-4*m*h; let c := A a b-A b a
    0 < v ∧ c^2/v=(1-2*r)^2 ∧
      (∀ i j,F i j=((A i j+A j i)+(A i j-A j i)/(1-2*r))/2) ∧
      (∀ G s,s < 1/2 → arrow G s=A → G a b*G b a/m=h → s=r ∧ G=F) ∧
      (∀ G : I → I → ℝ,(∀ i j,G i j=G j i) → ∀ s,arrow G s=G) := by
  intro A h v c
  have sum (G : I → I → ℝ) s i j : arrow G s i j+arrow G s j i=G i j+G j i := by
    dsimp [arrow]; ring
  have skew (G : I → I → ℝ) s i j : arrow G s i j-arrow G s j i=(1-2*s)*(G i j-G j i) := by
    dsimp [arrow]; ring
  have variance (G : I → I → ℝ) s (eq : arrow G s=A) (ret : G a b*G b a/m=h) :
      v=(G a b-G b a)^2 := by
    dsimp only [v]; rw [← eq,sum,← ret]; field_simp [mass.ne']; ring
  have vf := variance F r rfl rfl
  have vp : 0 < v := vf ▸ sq_pos_of_ne_zero (sub_ne_zero.mpr diff)
  have power (G : I → I → ℝ) s (eq : arrow G s=A) (ret : G a b*G b a/m=h) :
      c^2/v=(1-2*s)^2 := by
    apply (div_eq_iff vp.ne').mpr; dsimp only [c]; rw [← eq,skew,variance G s eq ret]; ring
  have recover (G : I → I → ℝ) s (lt : s<1/2) (eq : arrow G s=A) i j :
      G i j=((A i j+A j i)+(A i j-A j i)/(1-2*s))/2 := by
    rw [← eq,sum,skew]; have nz : 1-2*s≠0 := by linarith
    field_simp [nz]; ring
  refine ⟨vp,power F r rfl rfl,recover F r bias rfl,?_,?_⟩
  · intro G s lt eq ret
    have z := (power G s eq ret).symm.trans (power F r rfl rfl)
    have k := (pow_left_inj₀ (by linarith : 0 ≤ 1-2*s) (by linarith : 0 ≤ 1-2*r)
      (by decide : 2≠0)).mp z
    have same : s=r := by linarith only [k]
    subst s
    refine ⟨rfl,?_⟩; funext i j
    exact (recover G r lt eq i j).trans (recover F r bias rfl i j).symm
  · intro G sym s; funext i j; dsimp [arrow]; rw [sym j i]; ring

end MathlibExt.Probability.PalindromeCalibratedWalkArrow
