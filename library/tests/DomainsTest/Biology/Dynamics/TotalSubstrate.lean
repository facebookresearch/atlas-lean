/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.TotalSubstrate
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for total-substrate Michaelis–Menten kinetics

These examples exercise `WantedExt.Biology.TotalSubstrateWanted.transform_tqss` with
`k₁ = kb = k₂ = 1` and `e₀ = 2`. At total substrate `3`, the quadratic has the distinct
roots `1` and `6`; the reduced rate is `-1`. Tests check both roots and a point off the
nullcline, the discriminant, the least-root property, and derivative corollaries for
solutions at nonnegative times, both on and off the total QSSA manifold.
-/

namespace DomainsTest.Biology.TotalSubstrate

open MathlibExt.Biology.Dynamics.MichaelisMenten
open WantedExt.Biology.TotalSubstrateWanted

example : tqssComplex 2 2 3 = 1 ∧ tqssRate 1 2 2 3 = -1 := by
  norm_num [tqssComplex, tqssRate]

example (c : ℝ) : totalComplexRate 1 2 2 3 c = 0 ↔ c ^ 2 - 7 * c + 6 = 0 := by
  have h := (transform_tqss 1 1 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1 3 c
  norm_num [michaelisConstant] at h
  exact h

example : totalComplexRate 1 2 2 3 1 = 0 ∧ totalComplexRate 1 2 2 3 6 = 0 ∧
    totalComplexRate 1 2 2 3 2 ≠ 0 := by
  have h := (transform_tqss 1 1 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1 3
  norm_num [michaelisConstant] at h
  constructor
  · exact (h 1).2 (by norm_num)
  constructor
  · exact (h 6).2 (by norm_num)
  · intro hc
    have hpoly := (h 2).1 hc
    norm_num at hpoly

example : 0 ≤ (2 + michaelisConstant 1 1 1 + 3) ^ 2 - 4 * 2 * 3 ∧
    (tqssComplex 2 (michaelisConstant 1 1 1) 3) ^ 2 -
      (2 + michaelisConstant 1 1 1 + 3) * tqssComplex 2 (michaelisConstant 1 1 1) 3 +
      2 * 3 = 0 := by
  have h := (transform_tqss 1 1 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.1 3 (by norm_num)
  exact ⟨h.1, h.2.1⟩

example (c : ℝ) (hc : c ^ 2 - 7 * c + 6 = 0) : 1 ≤ c := by
  have h := (transform_tqss 1 1 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.1 3 (by norm_num)
  have hle := h.2.2 c (by norm_num [michaelisConstant]; exact hc)
  norm_num [tqssComplex, michaelisConstant] at hle
  exact hle

example : tqssComplex 2 (michaelisConstant 1 1 1) 3 ≤ 6 ∧
    tqssComplex 2 (michaelisConstant 1 1 1) 3 < 6 := by
  have h := (transform_tqss 1 1 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.1 3 (by norm_num)
  exact ⟨h.2.2 6 (by norm_num [michaelisConstant]),
    by norm_num [tqssComplex, michaelisConstant]⟩

example (s c e p : ℝ → ℝ) (t : ℝ) (h : IsSolution 1 1 1 s c e p) (ht : 0 ≤ t)
    (hs : s t = 5 / 2) (hc : c t = 1 / 2) (he : e t = 3 / 2) :
    HasDerivAt (fun t ↦ totalSubstrate (s t) (c t)) (-1 / 2) t ∧
      HasDerivAt c (11 / 4) t := by
  have hd := (transform_tqss 1 1 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1 s c e p t h ht (by rw [he, hc]; norm_num)
  norm_num [totalSubstrateRate, totalComplexRate, totalSubstrate, michaelisConstant, hs, hc]
    at hd
  simpa only [totalSubstrate, neg_div] using hd

example (s c e p : ℝ → ℝ) (t : ℝ) (h : IsSolution 1 1 1 s c e p) (ht : 0 ≤ t)
    (hs : s t = 2) (hc : c t = 1) (he : e t = 1) :
    HasDerivAt (fun t ↦ totalSubstrate (s t) (c t)) (-1) t ∧ HasDerivAt c 0 t := by
  have hd := (transform_tqss 1 1 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1 s c e p t h ht (by rw [he, hc]; norm_num)
  norm_num [totalSubstrateRate, totalComplexRate, totalSubstrate, michaelisConstant, hs, hc]
    at hd
  exact hd

example (s c e p : ℝ → ℝ) (t : ℝ) (h : IsSolution 1 1 1 s c e p) (ht : 0 ≤ t)
    (hs : s t = 2) (hc : c t = 1) (he : e t = 1) :
    HasDerivAt (fun t ↦ totalSubstrate (s t) (c t))
      (tqssRate 1 2 2 3) t := by
  have hd := (transform_tqss 1 1 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2 s c e p t h ht
    (by rw [he, hc]; norm_num)
    (by norm_num [tqssComplex, totalSubstrate, michaelisConstant, hs, hc])
  norm_num [michaelisConstant, totalSubstrate, hs, hc] at hd
  exact hd

end DomainsTest.Biology.TotalSubstrate
