/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClusters.PrimeClusterDetection

open MathlibExt.NumberTheory.PrimeClusters Finset

-- The strict inequality with threshold one forces both shifts in a two-slot family.
example {N L : ℕ} (hN : 0 < N) (hL : 4 * (L + 2) ≤ N) (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hgt : Real.log N * classSum N (1 : ZMod 4) w <
      ∑ i : Fin 2, classSum N (1 : ZMod 4) (fun x ↦ primeWeight N (x + 2 * i.val) * w x)) :
    ∃ x : ℕ, L < x ∧ (1 : ZMod 4) = (x : ZMod 4) ∧ x.Prime ∧ (x + 2).Prime := by
  obtain ⟨x,hx,ha,hc⟩ := detect_prime_shifts (m := 1) (fun i : Fin 2 ↦ 2 * i.val)
    (1 : ZMod 4) w hw hN L (by intro i; omega) (by simpa using hgt)
  have he := eq_of_subset_of_card_le (filter_subset _ _) (by
    rw [card_univ,Fintype.card_fin]; omega : _ ≤ #{i : Fin 2 | (x + 2 * i.val).Prime})
  have hp (i : Fin 2) := (mem_filter.mp (he.ge (mem_univ i))).2
  exact ⟨x,hx,ha,by simpa using hp 0,by simpa using hp 1⟩
