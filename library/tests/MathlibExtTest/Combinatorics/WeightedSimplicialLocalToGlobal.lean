/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedSimplicialLocalToGlobal
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of the local-to-global bound for down-up walks

The three edges of a triangle, equally weighted, attain the bound: the walk on the vertices has
second eigenvalue `-1/2`, the down-up walk on the edges has second eigenvalue `1/4`, and
`1 - 1/4 = (1 + 1/2) / 2`.
-/

open MathlibExt.Combinatorics
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared (facesOfCard IsSimplicialComplex)
open MathlibExt.Combinatorics.PureWeightedComplexOfRank (subfaces)
open Polynomial

namespace WeightedSimplicialLocalToGlobalTest

private theorem second_of_roots {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    {a b : ℝ} {t : Multiset ℝ} (h : M.charpoly.roots = a ::ₘ b ::ₘ t) (hab : b ≤ a)
    (ht : ∀ x ∈ t, x ≤ b) : secondEigenvalue (Matrix.toLin' M) = b := by
  rw [secondEigenvalue, Matrix.charpoly_toLin', h, Multiset.sort_cons, Multiset.sort_cons]
  · rfl
  · exact ht
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    exacts [hab, (ht x hx).trans hab]

-- The second entry of the sorted spectrum, wherever it sits on the diagonal.
example : secondEigenvalue (Matrix.toLin' (Matrix.diagonal ![(1 : ℝ), 3, 2])) = 2 := by
  refine second_of_roots (a := 3) (t := {1}) ?_ (by norm_num) (by simp)
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]
  change ((X - C (1 : ℝ)) * (X - C 3) * (X - C 2)).roots = _
  rw [roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
    (X_sub_C_ne_zero _)), roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C, add_assoc, add_comm]
  rfl

-- A repeated largest eigenvalue is also the second one.
example : secondEigenvalue (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) = 1 := by
  rw [← Matrix.toLin'_one]
  refine second_of_roots (a := 1) (t := 0) ?_ le_rfl (by simp)
  rw [Matrix.charpoly_one, Fintype.card_fin, ← C_1, roots_pow, roots_X_sub_C]
  rfl

-- With a single eigenvalue the value is zero, whatever that eigenvalue is.
example : secondEigenvalue (Matrix.toLin' (Matrix.diagonal ![(5 : ℝ)])) = 0 := by
  rw [secondEigenvalue, Matrix.charpoly_toLin', Matrix.charpoly_diagonal]
  simp

private def boundary := ({0, 1, 2} : Finset ℕ).powersetCard 2 ∪
  ({0, 1, 2} : Finset ℕ).powersetCard 1 ∪ {∅}

private noncomputable def triangle : PureWeightedComplex boundary 1 :=
  PureWeightedComplex.uniform (by unfold IsSimplicialComplex; decide) (by decide) (by decide)

private theorem topLaw_eq (σ : facesOfCard boundary 2) : triangle.topLaw σ = 3⁻¹ := by
  have : Nonempty (facesOfCard boundary 2) := ⟨σ⟩
  change PMF.uniformFintype _ σ = _
  rw [PMF.uniformFintype_apply]
  congr 1

-- A matrix with one value on the diagonal and one off it, on a three-element type.
private theorem second_of_two_values {n : Type*} [Fintype n] [DecidableEq n] (e : n ≃ Fin 3)
    {a b : ℝ} (hab : a + 2 * b = 1) (hb : 0 ≤ b) {M : Matrix n n ℝ}
    (hM : M = Matrix.of fun i j => if i = j then a else b) :
    secondEigenvalue (Matrix.toLin' M) = a - b := by
  refine second_of_roots (a := 1) (t := {a - b}) ?_ (by linarith) (by simp)
  rw [← Matrix.charpoly_reindex e, hM]
  have hc : (Matrix.reindex e e (Matrix.of fun i j => if i = j then a else b)).charpoly =
      (X - C 1) * ((X - C (a - b)) * (X - C (a - b))) := by
    have ha : a = 1 - b - b := by linarith
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [ha]
    ring
  rw [hc, roots_mul (mul_ne_zero (X_sub_C_ne_zero _)
    (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))),
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
  rfl

-- The empty face: every edge of the link has the same mass, so the walk moves to each of the
-- other two vertices with probability one half.
private theorem link_operator (τ : facesOfCard boundary 0) :
    (triangle.link τ Nat.one_pos).operator =
      Matrix.of fun u v => if u = v then 0 else (1 / 2 : ℝ) := by
  obtain ⟨τ, hτ⟩ := τ
  obtain rfl : τ = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hτ).2
  let Z := triangle.link ⟨∅, hτ⟩ Nat.one_pos
  have hlaw (s : facesOfCard (RationalSimplicialHomologyShared.link boundary ∅) 2) :
      Z.complex.topLaw s = 3⁻¹ := by
    change triangle.topLaw _ * (∑' t : facesOfCard
      (RationalSimplicialHomologyShared.link boundary ∅) 2, triangle.topLaw _)⁻¹ = _
    simp only [topLaw_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, show Fintype.card
      (facesOfCard (RationalSimplicialHomologyShared.link boundary ∅) 2) = 3 by decide]
    rw [nsmul_eq_mul, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp), inv_one, mul_one]
  have hg (u v : facesOfCard (RationalSimplicialHomologyShared.link boundary ∅) 1) :
      Z.graph u v = if u = v then 0 else 3⁻¹ := by
    change (if he : u.val ∪ v.val ∈ facesOfCard _ 2 then Z.complex.faceLaw (le_refl 2) ⟨_, he⟩
      else 0) = _
    simp only [PureWeightedComplexOfRank.faceLaw_top, hlaw]
    have h : ∀ u v : facesOfCard (RationalSimplicialHomologyShared.link boundary ∅) 1,
      u.val ∪ v.val ∈ facesOfCard (RationalSimplicialHomologyShared.link boundary ∅) 2 ↔ u ≠ v := by
      decide
    by_cases huv : u = v
    · rw [dite_eq_right ((h u v).not.mpr (not_not.mpr huv)), ite_eq_left huv]
    · rw [dite_eq_left ((h u v).mpr huv), ite_eq_right huv]
  ext u v
  change (Z.graph u v * (∑' w, Z.graph u w)⁻¹).toReal = _
  have hc : ∀ u : facesOfCard (RationalSimplicialHomologyShared.link boundary ∅) 1,
    (Finset.univ.filter fun w => ¬u = w).card = 2 := by decide
  simp only [hg, tsum_fintype, Matrix.of_apply, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, hc]
  by_cases huv : u = v
  · simp [huv]
  · simp [huv]

-- From an edge, delete either end and choose one of the two edges at the other end.
private theorem downUpWalk_eq : triangle.downUpWalk (le_refl 1) =
    Matrix.toLin' (Matrix.of fun σ σ' => if σ = σ' then 1 / 2 else (1 / 4 : ℝ)) := by
  refine LinearMap.ext fun f => funext fun σ => ?_
  have hd (τ : facesOfCard boundary 1) : triangle.downOperator (le_refl 1) f τ =
      (∑ σ' : facesOfCard boundary 2 with τ.val ⊆ σ'.val, f σ') / 2 := by
    have hc : ∀ τ : facesOfCard boundary 1,
      (Finset.univ.filter fun σ : facesOfCard boundary 2 => τ.val ⊆ σ.val).card = 2 := by decide
    simp only [PureWeightedComplex.downOperator, LinearMap.coe_mk, AddHom.coe_mk,
      PureWeightedComplexOfRank.faceLaw_top, topLaw_eq, Finset.sum_const, hc, ← Finset.mul_sum]
    norm_num
    ring
  have hc : ∀ σ σ' : facesOfCard boundary 2,
    ((subfaces σ 1).filter fun τ => τ.val ⊆ σ'.val).card = if σ = σ' then 2 else 1 := by decide
  simp only [PureWeightedComplex.downUpWalk, PureWeightedComplex.upOperator, LinearMap.comp_apply,
    LinearMap.coe_mk, AddHom.coe_mk, hd, ← Finset.sum_div, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_filter, Finset.sum_const, hc, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  split <;> norm_num <;> ring

private theorem maxLink_eq : triangle.maxLinkSecondEigenvalue Nat.one_pos = -1 / 2 := by
  have h (τ : facesOfCard boundary 0) :
      secondEigenvalue (Matrix.toLin' (triangle.link τ Nat.one_pos).operator) = -1 / 2 := by
    obtain ⟨τ, hτ⟩ := τ
    obtain rfl : τ = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hτ).2
    have hc : Fintype.card (facesOfCard (RationalSimplicialHomologyShared.link boundary ∅) 1) =
      3 := by decide
    refine (second_of_two_values (a := 0) (b := 1 / 2) (Fintype.equivFinOfCardEq hc)
      (by norm_num) (by norm_num) (link_operator ⟨∅, hτ⟩)).trans ?_
    norm_num
  have : Nonempty (facesOfCard boundary 0) := ⟨triangle.emptyFace⟩
  simp only [PureWeightedComplex.maxLinkSecondEigenvalue, h, ciSup_const]

private theorem walk_eq : secondEigenvalue (triangle.downUpWalk (le_refl 1)) = 1 / 4 := by
  rw [downUpWalk_eq, second_of_two_values (Fintype.equivFinOfCardEq (by decide))
    (by norm_num) (by norm_num) rfl]
  norm_num

-- The bound of the theorem is attained by the triangle.
example : (∏ i : Fin 1, (1 - triangle.maxLinkSecondEigenvalue
      (i.isLt.trans_le (le_refl 1)))) / ((1 : ℕ) + 1 : ℝ) =
    1 - secondEigenvalue (triangle.downUpWalk (le_refl 1)) := by
  rw [walk_eq, Fin.prod_univ_one]
  change (1 - triangle.maxLinkSecondEigenvalue Nat.one_pos) / _ = _
  rw [maxLink_eq]
  norm_num

-- The uniform bound at `γ = 0`: the walk on the edges has gap at least one half.
example : 1 / 2 ≤ 1 - secondEigenvalue (triangle.downUpWalk (le_refl 1)) := by
  have h := (triangle.downUpWalk_spectralGap_ge (le_refl 1)).2 0 zero_le_one fun n hn τ => by
    obtain rfl : n = 0 := by omega
    have hτ := le_ciSup (f := fun τ => secondEigenvalue (Matrix.toLin'
      (triangle.link τ hn).operator)) (Set.finite_range _).bddAbove τ
    exact hτ.trans (maxLink_eq.trans_le (by norm_num))
  norm_num at h ⊢
  exact h

end WeightedSimplicialLocalToGlobalTest
