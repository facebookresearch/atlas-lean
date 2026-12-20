/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfReversal

/-!
# Tests for reversal in periodic Zeckendorf collections

Exercise the finite cutoff, equality with the maximal block, and both strict comparisons.
-/

open MetaMathlibExt Finsupp

example (ε : ℕ → ℕ) (t : ℕ) : zeckendorfRev t ε t = 0 := by
  simp [zeckendorfRev_apply]

-- Equality at order one. Membership in the larger collection follows from nesting.
example {L L' : List ℕ} (hp : IsPeriodicZeckendorfPair L L') :
    zeckendorfRevBar L (zeckendorfRev 1 (periodicTheta L 1)) =
      ⇑(zeckendorfRev 1 (zeckendorfBar (periodicZeckendorfCollection L) (periodicTheta L 1))) := by
  have h := hp.subset (periodicTheta_mem (L := L) (m := 1) (by decide))
  refine (zeckendorfRevBar_zeckendorfRev_of_order hp h (t := 1) le_rfl ⟨?_, ?_⟩).1 (Or.inl rfl)
  · simpa [periodicTheta_apply] using hp.head_ne_zero
  · intro j hj
    rw [periodicTheta_apply, ite_eq_right (not_lt.mpr hj)]

-- In width three, the Fibonacci maximal block is 101. The last digit distinguishes 100.
example : zeckendorfRevBar [1, 0] (zeckendorfRev 3 (single 2 1 : ℕ →₀ ℕ)) =
    ⇑(zeckendorfRev 3 (zeckendorfBar (periodicZeckendorfCollection [1, 0]) (single 2 1))) := by
  have hs (j : ℕ) (hj : 3 ≤ j) : (single 2 1 : ℕ →₀ ℕ) j = 0 :=
    single_eq_of_ne (by omega)
  apply (zeckendorfRevBar_zeckendorfRev_of_support (L := [1, 0]) (by decide) (by decide)
    (by simp) (by decide) hs).1
  rw [periodicTheta_one_zero_three]
  refine Or.inr ⟨0, by simp, fun j hj => ?_⟩
  simp [single_eq_of_ne hj.ne']

-- A 1 in the middle position instead gives 110, so the output is the infinite block.
example : zeckendorfRevBar [1, 0] (zeckendorfRev 3 (single 2 1 + single 1 1 : ℕ →₀ ℕ)) =
    maxLStarBlock [1, 0] 0 := by
  have hs (j : ℕ) (hj : 3 ≤ j) : (single 2 1 + single 1 1 : ℕ →₀ ℕ) j = 0 := by
    simp [show 2 ≠ j by omega, show 1 ≠ j by omega]
  have hn : (single 2 1 + single 1 1 : ℕ →₀ ℕ) ≠ 0 := by
    intro h
    simpa using DFunLike.congr_fun h 2
  apply (zeckendorfRevBar_zeckendorfRev_of_support (L := [1, 0]) (by decide) (by decide)
    hn (by decide) hs).2
  rw [periodicTheta_one_zero_three]
  refine ⟨1, by simp, fun j hj => ?_⟩
  simp [single_apply, show 0 ≠ j by omega, hj.ne]
