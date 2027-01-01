/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.PairEnergy
import Mathlib.Tactic.Linarith

open MathlibExt.NumberTheory.BoundedTernary

-- A single ball bounds the number of distinct moduli in it.
example {n : ℕ} {t R y : ℝ} (s : Finset (RootDatum n))
    (ht : t ^ 2 = n) (ht' : 0 < t) (hi : Irrational t) (hn : 0 < n)
    (hr : 100000000000000000000 ≤ R) (hl : R ^ 60 < t)
    (hT : ∀ d : ℕ, d ≤ 40 * n ^ 2 → (d.divisors.card : ℝ) ≤ R)
    (ha : Set.InjOn (fun p : RootDatum n => p.a) s) (hs : ∀ p ∈ s, p.InBand t R)
    (hy : ∀ p ∈ s, |p.root t - y| ≤ 1 / t) : (s.card : ℝ) ^ 2 ≤ 2 * t * R ^ 52 := by
  simpa using RootDatum.card_sq_le_cover s {y} ht ht' hi hn hr hl hT ha hs
    (fun p hp => ⟨y, by simp, hy p hp⟩)
