/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SemiSimplicialObject.DyadicTriangles
import Mathlib.Tactic

/-! Tests on signed edge classes and on cycles invisible to integral second homology. -/

noncomputable section
open DyadicTriangles CategoryTheory CategoryTheory.Limits
namespace DyadicTrianglesTest

-- The penultimate edge is 2 mod 8; the capped (first) edge has class zero.
example : integral 3 (edgeClass (AddCommGrpCat.of ℤ) (2 : Fin 4) 1) = 2 ∧
    integral 3 (edgeClass (AddCommGrpCat.of ℤ) (0 : Fin 4) 1) = 0 := by
  rw [integral_edge, integral_edge]; decide

-- In stage zero the loop bounds its single triangle, not twice that triangle.
example (G : AddCommGrpCat) : triangle G (0 : Fin 1) ≫ (chains G 0).d 2 1 = edge G 0 :=
  initial_d G 0

-- The marked two-chain actually realizes a nonzero class with Z/4 coefficients.
example : let G := AddCommGrpCat.of (ZMod 4)
    ∃ c : G ⟶ (chains G 2).homology 2, c ≫ (second G 2).hom ≫ kernel.ι ((2^2 : ℕ) • 𝟙 G) = 𝟙 G := by
  intro G
  have h : 𝟙 G ≫ ((2^2 : ℕ) • 𝟙 G) = 0 := by
    rw [Category.id_comp]; ext x; change (4 : ℕ) • (x : ZMod 4) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  refine ⟨(chains G 2).liftCycles (𝟙 G ≫ topChain G 2) 1 (by simp)
      (by rw [Category.assoc, top_d, ← Category.assoc, h, zero_comp]) ≫
    (chains G 2).homologyπ 2, ?_⟩
  rw [Category.assoc]; exact top_class_read G (𝟙 G) h

-- At the next stage the generator from stage 2 has residue two, not one.
example : let R := AddCommGrpCat.of ℤ
    integral 3 (HomologicalComplex.homologyMap (chainIncl R 2) 1
      (edgeClass R (Fin.last 2) 1)) = 2 := by
  intro R
  have e := CategoryTheory.ConcreteCategory.congr_hom (first_transition R 2) (1 : ℤ)
  have f := CategoryTheory.ConcreteCategory.congr_hom (edge_class_read R (2 : Fin 4)) (1 : ℤ)
  have eq : HomologicalComplex.homologyMap (chainIncl R 2) 1 (edgeClass R (Fin.last 2) 1) =
      edgeClass R (2 : Fin 4) 1 := by
    apply (ConcreteCategory.bijective_of_isIso (first R 3).hom).injective
    exact e.trans f.symm
  rw [eq, integral_edge]; decide

end DyadicTrianglesTest
