/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
import MathlibExt.Analysis.Convex.FenchelStrongDuality
import Mathlib.Analysis.Convex.Mul

/-!
# A translated quadratic on the real line

For the identity matrix, take $f(x)=x^2/2$ and $g(y)=(y-1)^2/2$. The primal and dual
objectives are $(x-1/2)^2+1/4$ and $1/4-(z+1/2)^2$, respectively. In particular the
optimal multiplier is negative, and the primal and dual optimizers are different.
-/

namespace MathlibExt.Analysis.Convex.FenchelDuality

open FenchelMoreau Set
open scoped Matrix RealInnerProductSpace

private abbrev Line := EuclideanSpace ℝ (Fin 1)

private noncomputable def quad (a : ℝ) (x : Line) : EReal := (((x 0 - a) ^ 2 / 2 : ℝ) : EReal)

private theorem quad_convex (a : ℝ) :
    ConvexOn ℝ {x | quad a x ≠ ⊤} (fun x ↦ (quad a x).toReal) := by
  let T : Line →ᵃ[ℝ] ℝ := (PiLp.projₗ 2 (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0).toAffineMap -
    AffineMap.const ℝ _ a
  have hsq := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by decide)).comp_affineMap T
  simp only [quad, EReal.coe_ne_top, ne_eq, not_false_eq_true, ofPred_true, EReal.toReal_coe]
  simpa [T, div_eq_inv_mul] using hsq.smul (c := (2 : ℝ)⁻¹) (by positivity)

private theorem conj_quad (a : ℝ) (z : Line) :
    fenchelConj (quad a) (innerSL ℝ z) = ((a * z 0 + z 0 ^ 2 / 2 : ℝ) : EReal) := by
  have hterm (y : Line) : (innerSL ℝ z y : EReal) - quad a y =
      ((z 0 * y 0 - (y 0 - a) ^ 2 / 2 : ℝ) : EReal) := by
    rw [quad, ← EReal.coe_sub, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
      Real.inner_apply]
  apply le_antisymm
  · refine iSup_le fun y ↦ ?_
    rw [hterm, EReal.coe_le_coe_iff]
    nlinarith only [sq_nonneg (y 0 - a - z 0)]
  · let y : Line := WithLp.toLp 2 (fun _ ↦ a + z 0)
    refine le_trans ?_ (le_iSup (fun x ↦ (innerSL ℝ z x : EReal) - quad a x) y)
    rw [hterm, EReal.coe_le_coe_iff]
    change _ ≤ z 0 * (a + z 0) - (a + z 0 - a) ^ 2 / 2
    exact le_of_eq (by ring)

private noncomputable def primal (x : Line) := quad 0 x + quad 1 x

private noncomputable def dual (z : Line) :=
  -fenchelConj (quad 1) (innerSL ℝ z) - fenchelConj (quad 0) (innerSL ℝ (-z))

private theorem dual_formula (z : Line) : dual z = ((-z 0 - z 0 ^ 2 : ℝ) : EReal) := by
  rw [dual, conj_quad, conj_quad, ← EReal.coe_neg, ← EReal.coe_sub]
  congr 1
  simp only [PiLp.neg_apply]
  ring

private theorem primal_opt : (⨅ x, primal x) = ((1 / 4 : ℝ) : EReal) := by
  have hp (x : Line) : primal x = (((x 0 - 1 / 2) ^ 2 + 1 / 4 : ℝ) : EReal) := by
    rw [primal, quad, quad, ← EReal.coe_add]
    congr 1
    ring
  apply le_antisymm
  · let x : Line := WithLp.toLp 2 (fun _ ↦ 1 / 2)
    refine (iInf_le primal x).trans ?_
    rw [hp, EReal.coe_le_coe_iff]
    norm_num [x]
  · refine le_iInf fun x ↦ ?_
    rw [hp, EReal.coe_le_coe_iff]
    linarith only [sq_nonneg (x 0 - 1 / 2)]

-- Pointwise weak duality for every primal and dual argument, in scalar coordinates.
private theorem weak_quad (x z : Line) : ((-z 0 - z 0 ^ 2 : ℝ) : EReal) ≤ primal x := by
  obtain ⟨_, _, hw⟩ := proper_weak_duality_matrix (f := quad 0) (g := quad 1)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩ ⟨0, EReal.coe_ne_top _⟩ x z
  rw [← dual_formula]
  simpa [dual, primal] using hw

-- Recover the common value and identify the maximizing multiplier returned by strong duality.
private theorem strong_quad : (⨆ z, dual z) = ((1 / 4 : ℝ) : EReal) ∧
    ∃ z : Line, z 0 = -1 / 2 ∧ dual z = ⨆ w, dual w := by
  have hint (a : ℝ) (x : Line) : x ∈ interior {w | quad a w ≠ ⊤} := by
    simp only [quad, EReal.coe_ne_top, ne_eq, not_false_eq_true, ofPred_true, interior_univ,
      mem_univ]
  have hstrong := strong_duality_matrix (f := quad 0) (g := quad 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) (quad_convex 0) (quad_convex 1)
    (hint 0 0) (hint 1 _)
  have h : (⨅ x, primal x) = ⨆ z, dual z ∧
      (⊥ < ⨅ x, primal x → ∃ z, dual z = ⨆ w, dual w) := by
    simpa [primal, dual] using hstrong
  have hd := h.1.symm.trans primal_opt
  obtain ⟨z, hz⟩ := h.2 ((EReal.bot_lt_coe _).trans_eq primal_opt.symm)
  refine ⟨hd, z, ?_, hz⟩
  have he := hz.trans hd
  rw [dual_formula, EReal.coe_eq_coe_iff] at he
  nlinarith only [he, sq_nonneg (z 0 + 1 / 2)]

/-- **Fenchel duality in finite dimensions.** For $f(x)=x^2/2$, $g(y)=(y-1)^2/2$ and $A=1$,
weak duality holds at every pair of points. The primal value at $x=1/2$ and the dual value at
$z=-1/2$ equal the infimum and supremum, respectively, and both are $1/4$. -/
public theorem quadratic_duality_regression :
    let P := fun x : ℝ ↦ (((x ^ 2 + (x - 1) ^ 2) / 2 : ℝ) : EReal)
    let D := fun z : ℝ ↦ ((-z - z ^ 2 : ℝ) : EReal)
    (∀ x z, D z ≤ P x) ∧ P (1 / 2) = ⨅ x, P x ∧ D (-1 / 2) = ⨆ z, D z ∧
      P (1 / 2) = D (-1 / 2) ∧ D (-1 / 2) = ((1 / 4 : ℝ) : EReal) := by
  intro P D
  let e := fun t : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : Line)
  have hp (x : Line) : primal x = P (x 0) := by
    rw [primal, quad, quad, ← EReal.coe_add]
    congr 1
    dsimp [P]
    ring
  have hmin : (⨅ x, P x) = ⨅ w, primal w := by
    exact le_antisymm (le_iInf fun w ↦ (iInf_le P (w 0)).trans_eq (hp w).symm)
      (le_iInf fun x ↦ (iInf_le primal (e x)).trans_eq (hp (e x)))
  obtain ⟨hmax, z, hcoord, hz⟩ := strong_quad
  have hsup : (⨆ t, D t) = ⨆ w, dual w := le_antisymm
    (iSup_le fun t ↦ (dual_formula (e t)).symm.trans_le (le_iSup dual (e t)))
    (iSup_le fun w ↦ (dual_formula w).trans_le (le_iSup D (w 0)))
  have hopt : D (-1 / 2) = ⨆ t, D t := by
    rw [hsup, ← hz, dual_formula, hcoord]
  refine ⟨fun x t ↦ (weak_quad (e x) (e t)).trans_eq (hp (e x)), ?_, hopt, ?_, ?_⟩
  · rw [hmin, primal_opt]
    norm_num [P]
  · rw [hopt, hsup, hmax]
    norm_num [P]
  · exact hopt.trans (hsup.trans hmax)

end MathlibExt.Analysis.Convex.FenchelDuality
