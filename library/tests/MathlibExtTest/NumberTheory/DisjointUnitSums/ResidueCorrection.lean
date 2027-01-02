/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DisjointUnitSums.ResidueCorrection

/-! # Removing all large prime powers from an initial sum -/

open MathlibExt.NumberTheory.DisjointUnitSums

example {T Y : ℕ} {R B A : Finset ℕ} {σ : ℝ}
    (hR : OddPrimes R) (hs : Sparse R) (hb : Tag R T B)
    (hc : Supply σ T) (hT : 0 < T) (hy : T ≤ Y)
    (ha : ∀ n ∈ A, Smooth Y n ∧ Free R n) :
    ∃ U : Finset ℕ, Repairs R σ T Y B U ∧
      ∃ k : ℕ, T.factorial * (mass A + mass U) = (k : ℚ) := by
  apply descent hR hs hb hc hT hy
  exact ⟨_, clear_sum (denom_pos _ _ _) fun n hn => (ha n hn).1.dvd (ha n hn).2⟩

example {T i j m : ℕ} {R B : Finset ℕ} {σ : ℝ}
    (hR : OddPrimes R) (hb : Tag R T B) (hi : 0 < i) (ht : T ≤ i) (hij : i < j)
    (ha : Correction R σ T B i m) (hc : Correction R σ T B j m) : False :=
  hij.not_ge (hc.le hi (ha.dvd hR hb ht))
