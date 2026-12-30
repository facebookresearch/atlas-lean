/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ProjectiveSpace.LineCohomology
import Mathlib.Data.ZMod.Basic

/-! # Tests for evaluation on the complex projective line -/

open AlgebraicTopology.ProjectiveLine CategoryTheory

-- With integral coefficients the normalization is sensitive to the sign of the homology
-- generator. Both signs occur on the actual line, with no prescribed generator hypothesis.
example :
    let G := AddCommGrpCat.of ℤ
    ∃ (b : chains.homology 2) (x : (cochains G).homology 2),
      (evaluationIso G 2).hom x b = 1 ∧ (evaluationIso G 2).hom x (-b) = -1 ∧
      (∀ y, (evaluationIso G 2).hom y (-b) = 1 ↔ y = -x) := by
  intro G
  obtain ⟨b, hb⟩ := exists_homologyGenerator
  obtain ⟨x, hx, _, huniq⟩ := existsUnique_normalizedGenerator b hb.2
  let e := (evaluationIso G 2).hom
  change (e x) b = 1 at hx
  refine ⟨b, x, hx, by change (e x) (-b) = -1; rw [map_neg, hx], ?_⟩
  intro y
  change (e y) (-b) = 1 ↔ y = -x
  constructor
  · intro hy
    have hxy : -y = x := huniq _ (by
      change (e (-y)) b = 1
      rw [map_neg]
      exact (map_neg (e y).hom b).symm.trans hy)
    exact neg_eq_iff_eq_neg.mp hxy
  · rintro rfl
    rw [map_neg e.hom x]
    change -((e x) (-b)) = 1
    rw [map_neg, neg_neg, hx]

-- Degree two detects torsion coefficients; degree four, the target degree of a square,
-- vanishes even with these coefficients.
example :
    let G := AddCommGrpCat.of (ZMod 4)
    (∃ x : (cochains G).homology 2, (2 : ℤ) • x ≠ 0 ∧ (4 : ℤ) • x = 0) ∧
      Subsingleton ((cochains G).homology 4) := by
  intro G
  obtain ⟨b, hb⟩ := exists_homologyGenerator
  let e := (generatorCoordinate G b hb.2).addCommGroupIsoToAddEquiv
  constructor
  · refine ⟨e.symm 1, ?_, ?_⟩
    · rw [← map_zsmul, EmbeddingLike.map_ne_zero_iff]
      decide
    · rw [← map_zsmul, show (4 : ℤ) • (1 : ZMod 4) = 0 by decide, map_zero]
  · have iso := cohomologyIso G 4
    simp only [show ¬ ((4 : ℕ) = 0 ∨ 4 = 2) by decide, ite_false] at iso
    have h := (Limits.isZero_zero _).of_iso iso
    have h₀ (x : (cochains G).homology 4) : x = 0 :=
      ConcreteCategory.congr_hom ((Limits.IsZero.iff_id_eq_zero _).mp h) x
    exact ⟨fun x y => (h₀ x).trans (h₀ y).symm⟩
