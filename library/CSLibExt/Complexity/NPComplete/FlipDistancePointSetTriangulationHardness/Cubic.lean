/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Lex
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases

/-!
# A generic height with prescribed tie breaking

Resolve ties by the first three powers of an injective label. The three comparisons
cannot all tie for four distinct vertices, by the Vandermonde identity. Finiteness
allows one sufficiently small positive parameter for every quadruple at once.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry Internal.Diameter Filter Topology

variable {N : ℕ} {P : Fin N → ℝ × ℝ} {u v z : Fin N → ℝ}

/-- The excess of the last height over the plane through the first three points. -/
noncomputable def excess (P : Fin N → ℝ × ℝ) (z : Fin N → ℝ) (a b c d : Fin N) :=
  z d - planeHeight P z a b c (P d)

/-- A generic lifting which retains all strict height comparisons and resolves ties by
the linear, quadratic and cubic powers of `u`, in that order. -/
structure Refines (P : Fin N → ℝ × ℝ) (z u v : Fin N → ℝ) : Prop where
  generic : GenericHeight P v
  above : ∀ a b c d, 0 < excess P v a b c d ↔ leading (excess P z a b c d)
    (excess P u a b c d) (excess P (fun i => u i ^ 2) a b c d)
    (excess P (fun i => u i ^ 3) a b c d)
  below : ∀ a b c d, excess P z a b c d < 0 → excess P v a b c d < 0

private theorem powers {a b c d : Fin N} (gp : GeneralPosition P) (hu : Function.Injective u)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (h₁ : excess P u a b c d = 0) (h₂ : excess P (fun i => u i ^ 2) a b c d = 0)
    (h₃ : excess P (fun i => u i ^ 3) a b c d = 0) : False := by
  let f : Fin 4 → ℝ := ![u a,u b,u c,u d]
  let r := bary1 (P a) (P b) (P c) (P d)
  let s := bary2 (P a) (P b) (P c) (P d)
  let t := bary3 (P a) (P b) (P c) (P d)
  let g : Fin 4 → ℝ := ![r,s,t,-1]
  have hi : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f,hu.eq_iff] at hij ⊢ <;> grind
  have hs : r + s + t = 1 := bary_sum (orient_ne_zero gp hab hbc hac) _
  have he : g = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    change u d - (r * u a + s * u b + t * u c) = 0 at h₁
    change u d ^ 2 - (r * u a ^ 2 + s * u b ^ 2 + t * u c ^ 2) = 0 at h₂
    change u d ^ 3 - (r * u a ^ 3 + s * u b ^ 3 + t * u c ^ 3) = 0 at h₃
    intro i
    fin_cases i <;> simp [Fin.sum_univ_succ, g, f] <;> linarith
  have hv := congrFun he 3
  norm_num [g] at hv

/-- Every initial lifting of points in general position admits a generic refinement for
any injective label. Apply `Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero` for the
four distinct labels and `Filter.eventually_all` to the finite list of comparisons. -/
theorem refine_exists (gp : GeneralPosition P) (hu : Function.Injective u) (z : Fin N → ℝ) :
    ∃ v, Refines P z u v := by
  let v (x : ℝ) (i : Fin N) := z i + x * (u i + x * (u i ^ 2 + x * u i ^ 3))
  let A := excess P z
  let B := excess P u
  let C := excess P (fun i => u i ^ 2)
  let D := excess P (fun i => u i ^ 3)
  have simultaneous : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ a b c d,
      (0 < excess P (v x) a b c d ↔ leading (A a b c d) (B a b c d) (C a b c d) (D a b c d)) ∧
      (excess P (v x) a b c d < 0 ↔ leading (-(A a b c d)) (-(B a b c d)) (-(C a b c d))
        (-(D a b c d))) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_all.mpr fun c => eventually_all.mpr fun d => ?_
    have eq (x) : excess P (v x) a b c d = A a b c d + x * (B a b c d +
        x * (C a b c d + x * D a b c d)) := by
      unfold A B C D excess planeHeight v
      ring
    filter_upwards [cubic_sign (A a b c d) (B a b c d) (C a b c d) (D a b c d),
      cubic_sign (-(A a b c d)) (-(B a b c d)) (-(C a b c d)) (-(D a b c d))] with x hl hr
    rw [eq]
    refine ⟨hl,?_⟩
    rw [← hr]
    simp only [mul_neg, ← neg_add, neg_pos]
  obtain ⟨x,hx⟩ := simultaneous.exists
  refine ⟨v x,?_,fun a b c d => (hx a b c d).1,fun a b c d h =>
    (hx a b c d).2.mpr (.inl (neg_pos.mpr h))⟩
  intro a b c d hab hbc hac hda hdb hdc he
  have h : excess P (v x) a b c d = 0 := sub_eq_zero.mpr he.symm
  rcases leading_or_neg (A a b c d) _ _ _ (powers gp hu hab hbc hac hda hdb hdc) with h₁ | h₂
  · exact ((hx a b c d).1.mpr h₁).ne' h
  · exact ((hx a b c d).2.mpr h₂).ne h

/-- Refinement preserves strict comparisons with a lower plane. -/
theorem Refines.positive (h : Refines P z u v) {a b c d} (hz : 0 < excess P z a b c d) :
    0 < excess P v a b c d := by
  exact (h.above _ _ _ _).mpr (.inl hz)

/-- A strictly convex lifting remains strictly convex after refinement. -/
theorem Refines.strict (h : Refines P z u v) (hz : StrictlyConvexHeight P z) :
    StrictlyConvexHeight P v := by
  intro a b c d ho hd
  exact sub_neg.mp (h.below a b c d (sub_neg.mpr (hz _ _ _ _ ho hd)))

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
