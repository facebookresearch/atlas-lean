/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.RootSupply

open MathlibExt.NumberTheory.BoundedTernary

-- Roots modulo 5 and 7 combine to a root modulo 35.
example : ∃ p : RootDatum 11, p.a = 35 := by
  classical
  apply root_of_mem_moduli (H := 35)
  have hs : Squarefree (5 * 7 : ℕ) := (Nat.squarefree_mul (by decide)).mpr
    ⟨(show Nat.Prime 5 by decide).squarefree, (show Nat.Prime 7 by decide).squarefree⟩
  refine Finset.mem_filter.mpr ⟨by decide, hs, by decide, fun p hp hd => ?_⟩
  rw [show 35 = 5 * 7 by decide, hp.dvd_mul] at hd
  rcases hd with hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd
    subst p
    exact ⟨1, by decide⟩
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hd
    subst p
    exact ⟨2, by decide⟩
