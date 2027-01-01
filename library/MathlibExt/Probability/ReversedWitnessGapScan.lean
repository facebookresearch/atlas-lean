/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Two successive gaps in a reversed witness scan

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan counts a satisfying assignment at its first
satisfied clause. The randomized circular scan and its directional gap-inventory calibration are
derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReversedWitnessGapScan
open Finset

/-- **Residual-wait and next-gap histogram under a possibly reversed cyclic scan.**
Index a gap of length $i+1$ by $i$. Let $A_{ij}$ count clockwise adjacent gap pairs
per schedule position. Choose the origin uniformly among schedule positions and the
direction independently, with clockwise probability $(1+t)/2$. Exactly one origin in
a preceding gap of length greater than $h$ has residual wait $h$. Reversing the scan
transposes the gap-pair inventory. The fidelity $t$ is clockwise probability minus
counterclockwise probability. The sum includes only incoming gaps of length at most
$n$; it gives the full histogram when $n$ bounds every gap length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan uses the first satisfied clause as a witness. This
length-biased circular scan and reversed-direction readout are defined here. -/
noncomputable def readout (n : ℕ) (A : ℕ → ℕ → ℝ) (t : ℝ) (h j : ℕ) :=
  ∑ i∈range n,if h ≤ i then ((1+t)*A i j+(1-t)*A j i)/2 else 0

/-- **A one-way consecutive gap pair fixes the scan direction's fidelity.** Assume
both original inventories are nonnegative on the monitored square and each has at
least one positive entry with zero reverse entry. The one-way pair need not be known
or the same for both candidates. For positive fidelities, the truncated histograms
agree for $h≤n$ and $j<n$ if and only if the fidelities agree and every in-range
directed gap count agrees. Nothing about witness names or cyclic order
beyond adjacent gap types is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan chooses the earliest satisfied clause in an
ordering. Recovery under unknown scan reversal from two consecutive gap observations is derived
here. -/
theorem identify (n : ℕ) (A B : ℕ → ℕ → ℝ) (t u : ℝ) (pos : 0 < t ∧ 0 < u)
    (nn : ∀ i < n, ∀ j < n, 0 ≤ A i j ∧ 0 ≤ B i j)
    (pureA : ∃ i < n, ∃ j < n, 0 < A i j ∧ A j i = 0)
    (pureB : ∃ i < n, ∃ j < n, 0 < B i j ∧ B j i = 0) :
    (∀ h≤n,∀ j<n,readout n A t h j=readout n B u h j) ↔
      t=u ∧ ∀ i<n,∀ j<n,A i j=B i j := by
  obtain ⟨pt,pu⟩ := pos
  let mix := fun (W : ℕ → ℕ → ℝ) (s : ℝ) i j ↦ ((1+s)*W i j+(1-s)*W j i)/2
  have delta W s i j (hi : i<n) : readout n W s i j-readout n W s (i+1) j=mix W s i j := by
    dsimp only [readout]; rw [←sum_sub_distrib]
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [mix]
    · intro k _ diff; by_cases lt : k < i
      · simp [show ¬ i ≤ k by omega,show ¬ i+1 ≤ k by omega]
      · simp [show i≤k by omega,show i+1≤k by omega]
  constructor
  · intro obs
    have point i j (hi : i<n) (hj : j<n) : mix A t i j=mix B u i j := by
      rw [←delta _ _ _ _ hi,←delta _ _ _ _ hi,obs i hi.le j hj,obs _ hi j hj]
    have both i j (hi : i<n) (hj : j<n) : A i j+A j i=B i j+B j i ∧
        t*(A i j-A j i)=u*(B i j-B j i) := by
      have f := point i j hi hj; have g := point j i hj hi; dsimp only [mix] at f g
      exact ⟨by linear_combination f+g,by linear_combination f-g⟩
    have bound (X Y : ℕ → ℕ → ℝ) (a b : ℝ) (pb : 0<b)
        (pure : ∃ i<n,∃ j<n,0<X i j ∧ X j i=0) (non : ∀ i<n,∀ j<n,0≤Y i j)
        (eq : ∀ i<n,∀ j<n,X i j+X j i=Y i j+Y j i ∧ a*(X i j-X j i)=b*(Y i j-Y j i)) : a≤b := by
      obtain ⟨i,hi,j,hj,xy,yx⟩ := pure; obtain ⟨s,d⟩ := eq i hi j hj; rw [yx,add_zero] at s
      rw [yx,sub_zero] at d; apply le_of_mul_le_mul_right (a := X i j) _ xy
      rw [d,s]; exact mul_le_mul_of_nonneg_left (by linarith only [non j hj i hi]) pb.le
    have rate := le_antisymm (bound A B t u pu pureA (fun i hi j hj ↦ (nn i hi j hj).2)
      (fun i hi j hj ↦ both i j hi hj)) (bound B A u t pt pureB (fun i hi j hj ↦ (nn i hi j hj).1)
      (fun i hi j hj ↦ ⟨(both i j hi hj).1.symm,(both i j hi hj).2.symm⟩))
    subst u; refine ⟨rfl,?_⟩; intro i hi j hj; obtain ⟨s,d⟩ := both i j hi hj
    have k := mul_left_cancel₀ pt.ne' d; linarith only [s,k]
  · rintro ⟨rfl,all⟩ h _ j hj; apply sum_congr rfl; intro i hi
    rw [all i (mem_range.mp hi) j hj,all j hj i (mem_range.mp hi)]

end MathlibExt.Probability.ReversedWitnessGapScan
