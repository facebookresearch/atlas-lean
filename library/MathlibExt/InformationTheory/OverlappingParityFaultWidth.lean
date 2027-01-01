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
# Width of overlapping parity faults

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance by coordinate discrepancies. The
overlapping sign-fault mechanism and its width calibration are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OverlappingParityFaultWidth

/-- **Pair moment at a specified separation in an overlapping sign-fault window.**
Multiply each private site sign by the product of $w$ consecutive entries of a single
iid sign stream of mean $r$. Windows slide one position per site. Two distinct sites at
lag $k$ have twice the smaller of $k,w$ unshared faults. Private signs are independent
of one another and of the fault stream. The one-site mean at site $i$ is $x_i r^w$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan describes distances by coordinate disagreement. The signed
fault-window moment is defined here. -/
def pair (x : ℕ → ℝ) (w : ℕ) (r : ℝ) (i k : ℕ) := x i*x (i+k)*r^(2*min w k)

/-- **Two overlapping pairs identify the window width despite arbitrary private means.**
Both widths are at least two and both fault means lie strictly between zero and one.
At sites zero, one and two the reference private signed means are nonzero. Equality
of all one-site means and just the two pair moments from zero to one and zero to two
is equivalent to equality of widths, fault means and the whole private signed profile.
The profile may vanish elsewhere. Probability semantics bounds its magnitude by one,
but that bound is not needed for identifiability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance. Calibration of
overlapping parity faults from live local sign readings is proved here. -/
theorem identify (x y : ℕ → ℝ) (w W : ℕ) (r R : ℝ) (hw : 2 ≤ w) (hW : 2 ≤ W)
    (pr : 0 < r ∧ r < 1) (pR : 0 < R ∧ R < 1) (live : ∀ i < 3, x i ≠ 0) :
    ((∀ i,x i*r^w=y i*R^W) ∧ pair x w r 0 1=pair y W R 0 1 ∧
      pair x w r 0 2=pair y W R 0 2) ↔ w=W ∧ r=R ∧ x=y := by
  constructor
  · rintro ⟨m,p,q⟩
    let A := r^w; let B := R^W
    have a0 : A≠0 := pow_ne_zero w pr.1.ne'; have b0 : B≠0 := pow_ne_zero W pR.1.ne'
    have prod i : x 0*x i*A^2=y 0*y i*B^2 := by
      dsimp only [A,B]; linear_combination x 0*r^w*m i+y i*R^W*m 0
    have read (i k : ℕ) (active : x i≠0) (h : x 0*x i*r^k=y 0*y i*R^k) :
        B^2*r^k=A^2*R^k := by
      apply mul_left_cancel₀ (mul_ne_zero (live 0 (by decide)) active)
      linear_combination B^2*h-R^k*prod i
    dsimp only [pair] at p q
    simp only [Nat.zero_add,min_eq_right (show 1≤w by omega),min_eq_right (show 1≤W by omega)] at p
    simp only [Nat.zero_add,min_eq_right hw,min_eq_right hW] at q
    have h := read 1 2 (live 1 (by decide)) p; have k := read 2 4 (live 2 (by decide)) q
    have sq : r^2=R^2 := by
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 b0) (pow_ne_zero 2 pr.1.ne'))
      linear_combination k-R^2*h
    have rate := (pow_left_inj₀ pr.1.le pR.1.le (by decide : 2≠0)).mp sq
    subst R; have gains := mul_right_cancel₀ (pow_ne_zero 2 pr.1.ne') h
    have g := (pow_left_inj₀ (pow_pos pr.1 W).le (pow_pos pr.1 w).le (by decide : 2≠0)).mp gains
    have width : w=W := by
      rcases lt_trichotomy w W with l|l|l
      · exact ((pow_lt_pow_right_of_lt_one₀ pr.1 pr.2 l).ne g).elim
      · exact l
      · exact ((pow_lt_pow_right_of_lt_one₀ pr.1 pr.2 l).ne g.symm).elim
    subst W; exact ⟨rfl,rfl,funext (fun i ↦ mul_right_cancel₀ a0 (m i))⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨fun _ ↦ rfl,rfl,rfl⟩

end MathlibExt.InformationTheory.OverlappingParityFaultWidth
