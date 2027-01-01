/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.Forms
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Induction on homogeneous factors

For a nonzero product homogeneous of degree `d`, the two highest
homogeneous parts already multiply to the full product. If neither
factor is a unit then both highest degrees are strictly smaller than `d`.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "Poly" => MvPolynomial (Fin 4) ℝ

variable {F G : Poly} {d : ℕ}

/-- A nonzero real polynomial in four variables that is not a unit
has positive total degree. -/
public theorem degree_pos (hf : F ≠ 0) (hu : ¬IsUnit F) : 0 < F.totalDegree := by
  by_contra! h
  have e := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hc : F.coeff 0 ≠ 0 := fun he => hf (e.trans (by rw [he, map_zero]))
  exact hu (e.symm ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)

private theorem top_product (F G : Poly) :
    MvPolynomial.homogeneousComponent (F.totalDegree + G.totalDegree) (F * G) =
      MvPolynomial.homogeneousComponent F.totalDegree F *
      MvPolynomial.homogeneousComponent G.totalDegree G := by
  let d := F.totalDegree + G.totalDegree
  let Q := MvPolynomial.homogeneousComponent G.totalDegree G
  have ht : Q.IsHomogeneous G.totalDegree := MvPolynomial.homogeneousComponent_mem _ _
  have he : MvPolynomial.homogeneousComponent d (F * Q) =
      MvPolynomial.homogeneousComponent (d - G.totalDegree) F * Q :=
    MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
      (w := fun _ => 1) ht (Nat.le_add_left _ _)
  have ha := MvPolynomial.sum_homogeneousComponent G
  rw [Finset.sum_range_succ] at ha
  have hz (i) (hi : i ∈ Finset.range G.totalDegree) :
      MvPolynomial.homogeneousComponent d (F * MvPolynomial.homogeneousComponent i G) = 0 := by
    apply MvPolynomial.homogeneousComponent_eq_zero
    apply (MvPolynomial.totalDegree_mul _ _).trans_lt
    exact Nat.add_lt_add_left ((MvPolynomial.IsHomogeneous.totalDegree_le
      (show (MvPolynomial.homogeneousComponent i G).IsHomogeneous i from
        MvPolynomial.homogeneousComponent_mem _ _)).trans_lt (Finset.mem_range.mp hi)) _
  rw [show d - G.totalDegree = F.totalDegree by simp [d]] at he
  change MvPolynomial.homogeneousComponent d (F * G) = _
  rw [← congrArg (F * ·) ha]
  rw [mul_add, Finset.mul_sum, map_add, map_sum, Finset.sum_eq_zero hz, zero_add]
  exact he

/-- A property of nonzero real homogeneous forms in four variables
holds in all degrees if it holds for units and irreducible forms and
is preserved by multiplication, adding degrees. -/
public theorem form_induction (P : ℕ → Poly → Prop)
    (unit : ∀ d F, F.IsHomogeneous d → IsUnit F → P d F)
    (irr : ∀ d F, F.IsHomogeneous d → Irreducible F → P d F)
    (mul : ∀ a b F G, P a F → P b G → P (a + b) (F * G))
    (hF : F.IsHomogeneous d) (hf : F ≠ 0) : P d F := by
  induction d using Nat.strong_induction_on generalizing F with
  | ind d ih =>
    by_cases hu : IsUnit F
    · exact unit d F hF hu
    by_cases hi : Irreducible F
    · exact irr d F hF hi
    rw [irreducible_iff, and_iff_right hu] at hi
    push Not at hi
    obtain ⟨A, B, rfl, ha, hb⟩ := hi
    obtain ⟨ha', hb'⟩ := mul_ne_zero_iff.mp hf
    have hd := hF.totalDegree hf
    rw [MvPolynomial.totalDegree_mul_of_isDomain ha' hb'] at hd
    subst d
    have he := top_product A B
    rw [MvPolynomial.homogeneousComponent_eq_self hF] at he
    rw [he] at hf ⊢
    exact mul _ _ _ _ (ih _ (Nat.lt_add_of_pos_right (degree_pos hb' hb))
      (MvPolynomial.homogeneousComponent_mem _ _) (mul_ne_zero_iff.mp hf).1)
      (ih _ (Nat.lt_add_of_pos_left (degree_pos ha' ha))
      (MvPolynomial.homogeneousComponent_mem _ _) (mul_ne_zero_iff.mp hf).2)

end MathlibExt.Geometry.MotionIncidences
