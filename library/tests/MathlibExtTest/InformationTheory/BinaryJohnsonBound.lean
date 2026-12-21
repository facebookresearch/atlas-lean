/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryJohnsonBound

/-!
# Tests for the binary Johnson bound
-/

open MathlibExt.InformationTheory.BinaryJohnsonBoundWanted

namespace MathlibExtTest.InformationTheory.BinaryJohnsonBound

-- Two antipodal words are both at distance one from a mixed centre.
private def repetition : Finset (Fin 2 → Bool) := {fun _ => false, fun _ => true}

example : repetition.card ≤ 2 := by
  let w : Fin 2 → Bool := fun i => decide (i = 0)
  have hp : ∀ x ∈ repetition, ∀ y ∈ repetition, x ≠ y → hammingDist x y = 2 := by decide
  have hc : ∀ x ∈ repetition, hammingDist x w = 1 := by decide
  have h := (binaryJohnsonBound 2 (by decide)).1 repetition w 0 (-1) (by decide) (by norm_num)
    (fun x hx y hy hxy => by norm_num [hp x hx y hy hxy])
    (fun x hx => by norm_num [hc x hx]) (by norm_num)
  norm_num at h
  exact h

-- A singleton attains the bound even when the pairwise parameter is below -1.
example (w : Fin 1 → Bool) : (({w} : Finset _).card : ℝ) ≤ 1 := by
  have h := (binaryJohnsonBound 1 (by decide)).1 {w} w 1 (-3) (by simp) (by norm_num)
    (by simp) (by simp) (by norm_num)
  exact h.trans_eq (by norm_num)

-- Four messages encode the same word. At δ = √ε = 1/2, the ball counts the word only once.
example (w : Fin 2 → Bool) :
    (((Finset.univ.image fun _ : Fin 2 → Bool => w).filter fun c => hammingDist c w = 0).card : ℝ)
      ≤ 2 := by
  have h := (binaryJohnsonBound 2 (by decide)).2 2 (fun _ => w) (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) ((Real.sqrt_le_left (by norm_num)).2 (by norm_num))
    (fun _ _ hne => (hne rfl).elim) w
  simpa using h.trans_eq (by norm_num : 1 / (2 * (1 / 2 : ℝ) ^ 2) = 2)

-- At ε = 0 and δ = 1 the bound is below one, hence the filtered image is empty.
example (E : (Fin 1 → Bool) → (Fin 1 → Bool)) (w : Fin 1 → Bool) :
    ((Finset.univ.image E).filter fun c => (hammingDist c w : ℝ) ≤ -(1 / 2)).card = 0 := by
  have h := (binaryJohnsonBound 1 (by decide)).2 1 E 0 1 (by norm_num) (by norm_num)
    (by norm_num) (fun x y hxy => by
      have hd : (1 : ℝ) ≤ hammingDist (E x) (E y) := by
        exact_mod_cast (show 1 ≤ hammingDist (E x) (E y) from hammingDist_pos.mpr hxy)
      simpa using (show (1 / 2 : ℝ) ≤ hammingDist (E x) (E y) by linarith)) w
  norm_num at h
  by_contra hn
  have hpos := (Nat.one_le_cast_iff_ne_zero (α := ℝ)).2 hn
  linarith

end MathlibExtTest.InformationTheory.BinaryJohnsonBound
