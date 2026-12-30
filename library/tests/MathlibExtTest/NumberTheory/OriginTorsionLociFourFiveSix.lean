/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OriginTorsionLociFourFiveSix

import Mathlib

open WeierstrassCurve Finset

example :
    let D (a v : ZMod 11) := (tateNormalForm (-v) (1 - a)).Δ
    ((univ.filter fun t ↦ D 1 t ≠ 0).card, (univ.filter fun t ↦ D (1 + t) t ≠ 0).card,
      (univ.filter fun t ↦ D (1 - t) (-t * (1 + t)) ≠ 0).card) = (9, 8, 8) := by decide +kernel

example :
    let E := (tateNormalForm (-2 : ℚ) (1 - 3)).toAffine
    ∃ h : E.Nonsingular 0 0, addOrderOf (WeierstrassCurve.Affine.Point.some _ _ h) = 5 := by
  let elevenPrime : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro E
  obtain ⟨h, _, _, _, _, _, five, _⟩ :=
    (MetaMathlibExt.origin_torsion_loci_four_five_six (3 : ℚ) 2 (by decide) 11
      (by decide)).1 (by decide +kernel)
  exact ⟨h, five.mpr (by norm_num)⟩
