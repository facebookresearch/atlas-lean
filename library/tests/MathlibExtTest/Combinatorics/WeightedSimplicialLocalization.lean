/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedSimplicialLocalization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the localization of vertex functions to links

Two triangles with a common edge and an arbitrary weighting give the walk on the 1-skeleton explicit
transition probabilities. On constant functions the bounds of `garland_localization` in both
directions hold with constant `1`.
-/

open MathlibExt.Combinatorics
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared (facesOfCard)
open MathlibExt.Combinatorics.PureWeightedComplex
open Matrix

namespace WeightedSimplicialLocalizationTest

-- The triangles {0, 1, 2} and {1, 2, 3}.
private def twoTriangles := ({0, 1, 2} : Finset ℕ).powerset ∪ ({1, 2, 3} : Finset ℕ).powerset
private def left : facesOfCard twoTriangles 3 := ⟨{0, 1, 2}, by decide⟩
private def right : facesOfCard twoTriangles 3 := ⟨{1, 2, 3}, by decide⟩
private def v (i : ℕ) (h : {i} ∈ facesOfCard twoTriangles 1 := by decide) :
    facesOfCard twoTriangles 1 := ⟨{i}, h⟩

private theorem sum_top (g : facesOfCard twoTriangles (2 + 1) → ℝ) :
    ∑ σ, g σ = g left + g right := by
  rw [show (Finset.univ : Finset (facesOfCard twoTriangles 3)) = {left, right} by decide,
    Finset.sum_pair (by decide : left ≠ right)]

variable (X : PureWeightedComplex twoTriangles 2)

private theorem top_add_top : (X.topLaw left).toReal + (X.topLaw right).toReal = 1 := by
  rw [← sum_top fun σ => (X.topLaw σ).toReal, ← X.sum_faceLaw_toReal le_rfl, X.faceLaw_top]

-- From the vertex 1 the walk reaches 2 through either triangle, and 0 only through the first.
example : X.skeletonWalk (by decide) (v 1) (v 2) = 1 / 2 := by
  rw [skeletonWalk_apply, dite_eq_left (by decide), X.faceLaw_toReal, X.faceLaw_toReal]
  simp only [Finset.sum_filter, sum_top, show (v 1).val ∪ (v 2).val ⊆ left.val by decide,
    show (v 1).val ∪ (v 2).val ⊆ right.val by decide, show (v 1).val ⊆ left.val by decide,
    show (v 1).val ⊆ right.val by decide, ite_true, top_add_top]
  norm_num [Nat.choose]

example : X.skeletonWalk (by decide) (v 1) (v 0) = (X.topLaw left).toReal / 2 := by
  rw [skeletonWalk_apply, dite_eq_left (by decide), X.faceLaw_toReal, X.faceLaw_toReal]
  simp only [Finset.sum_filter, sum_top, show (v 1).val ∪ (v 0).val ⊆ left.val by decide,
    show ¬(v 1).val ∪ (v 0).val ⊆ right.val by decide, show (v 1).val ⊆ left.val by decide,
    show (v 1).val ⊆ right.val by decide, ite_true, ite_false, top_add_top]
  norm_num [Nat.choose]
  ring

-- The endpoints 0 and 3 are not adjacent, and the walk never stays in place.
example : X.skeletonWalk (by decide) (v 0) (v 3) = 0 := by
  rw [skeletonWalk_apply, dite_eq_right (by decide)]

example : X.skeletonWalk (by decide) (v 1) (v 1) = 0 := by
  rw [skeletonWalk_apply, dite_eq_right (by decide)]

-- The vertex 3 is not in the link of 0; the vertices 1 and 2 are, and keep their values.
example (f : facesOfCard twoTriangles 1 → ℝ) :
    restrictToLink f {0} ⟨{1}, by decide⟩ = f (v 1) := rfl

example : {3} ∉ facesOfCard (RationalSimplicialHomologyShared.link twoTriangles {0}) 1 := by decide

-- Constant functions restrict to constant functions, which every link walk fixes. Both bounds
-- apply with constant `1`, so the constant function has Rayleigh quotient `1`.
example {K : Finset (Finset ℕ)} {d : ℕ} (X : PureWeightedComplex K d) (hd : 2 ≤ d) :
    X.vertexInner (X.skeletonWalk (Nat.zero_lt_of_lt hd) *ᵥ fun _ => 1) (fun _ => 1) =
      X.vertexInner (fun _ => 1) fun _ => 1 := by
  have fixed (u : facesOfCard K 1) : (X.link u hd).operator *ᵥ (fun _ => 1) = fun _ => 1 := by
    ext w
    have h := ((X.link u hd).walk w).tsum_coe
    rw [tsum_fintype] at h
    simp only [mulVec, dotProduct, mul_one, LinkData.operator, of_apply]
    rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, h, ENNReal.toReal_one]
  have eigen (u : facesOfCard K 1) : ∀ g ∈ Submodule.span ℝ {fun _ => (1 : ℝ)},
      (X.link u hd).operator *ᵥ g = g := by
    intro g hg
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hg
    rw [mulVec_smul, fixed]
  have value (u : facesOfCard K 1) : ∀ g ∈ Submodule.span ℝ {fun _ => (1 : ℝ)}, g ≠ 0 →
      ∀ μ : ℝ, (X.link u hd).operator *ᵥ g = μ • g → μ = 1 := by
    intro g hg h0 μ h
    rw [eigen u g hg] at h
    exact smul_left_injective ℝ h0 (h.symm.trans (one_smul ℝ g).symm)
  have h := (garland_localization X hd fun _ => 1).2.2 (fun _ => Submodule.span ℝ {fun _ => 1}) 1
    (fun u g hg => by rw [eigen u g hg]; exact hg) fun u => Submodule.mem_span_singleton_self _
  rw [one_mul] at h
  exact le_antisymm (h.1 fun u g hg h0 μ hμ => (value u g hg h0 μ hμ).le)
    (h.2 fun u g hg h0 μ hμ => (value u g hg h0 μ hμ).ge)

end WeightedSimplicialLocalizationTest
