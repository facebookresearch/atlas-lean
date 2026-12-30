/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedSimplicialWalks
import Mathlib.Tactic.NormNum

/-!
# Tests for weighted face walks
-/

open MathlibExt.Combinatorics
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared (facesOfCard)
open MathlibExt.Combinatorics.PureWeightedComplexOfRank (subfaces)
open MathlibExt.Combinatorics.PureWeightedComplex

-- At a vertex the down-up walk resamples from the entire induced vertex law.
example {K : Finset (Finset ℕ)} {d : ℕ} (X : PureWeightedComplex K d)
    (f : facesOfCard K 1 → ℝ) (v : facesOfCard K 1) :
    X.downUpWalk (Nat.zero_le d) f v =
      ∑ w, (X.faceLaw (Nat.succ_le_succ (Nat.zero_le d)) w).toReal * f w := by
  have h : subfaces v 0 = {X.emptyFace} := by
    ext τ
    have he : τ.val = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp τ.property).2
    have ht : τ = X.emptyFace := Subtype.ext he
    simp [subfaces, ht, PureWeightedComplexOfRank.emptyFace]
  have hsum := X.sum_faceLaw_toReal (Nat.succ_le_succ (Nat.zero_le d))
  simp [downUpWalk, upOperator, h, downOperator, PureWeightedComplexOfRank.emptyFace] at hsum ⊢
  rw [hsum, div_one]

-- At a vertex of a triangle boundary the up-down walk sees just the two incident
-- edges, with their relative weights, and may return to the same vertex.
private def boundary := ({0, 1, 2} : Finset ℕ).powersetCard 2 ∪
  ({0, 1, 2} : Finset ℕ).powersetCard 1 ∪ {∅}
private def a : facesOfCard boundary 1 := ⟨{0}, by decide⟩
private def b : facesOfCard boundary 1 := ⟨{1}, by decide⟩
private def c : facesOfCard boundary 1 := ⟨{2}, by decide⟩
private def ab : facesOfCard boundary 2 := ⟨{0, 1}, by decide⟩
private def ac : facesOfCard boundary 2 := ⟨{0, 2}, by decide⟩

example (X : PureWeightedComplex boundary 1) (f : facesOfCard boundary 1 → ℝ) :
    X.upDownWalk (by decide : 0 < 1) f a =
      ((X.topLaw ab).toReal * ((f a + f b) / 2) + (X.topLaw ac).toReal * ((f a + f c) / 2)) /
        ((X.topLaw ab).toReal + (X.topLaw ac).toReal) := by
  have h : (Finset.univ.filter fun e : facesOfCard boundary 2 => a.val ⊆ e.val) =
      {ab, ac} := by decide
  simp only [upDownWalk, downOperator, upOperator, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_mk, AddHom.coe_mk, X.faceLaw_top, h, Finset.sum_pair (by decide : ab ≠ ac),
    show subfaces ab 1 = {a, b} by decide, show subfaces ac 1 = {a, c} by decide,
    Finset.sum_pair (by decide : a ≠ b), Finset.sum_pair (by decide : a ≠ c)]
  norm_num
