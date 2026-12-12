/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Choosing between two readings by their difference preserves every even error loss.**
A finite joint noise law is unchanged by swapping the two errors and negating both. A rule
chooses which reading to report using only the observed difference (a fixed signal gap may
be folded into that rule). For any even loss, the selected error has the same expected loss
as the unselected error or either original error, even after weighting by any function of
the observed difference. Signed bias need not vanish. If both errors have mean zero, picking
the larger of two equal-signal readings incurs bias equal to half their mean absolute gap,
yet its mean squared error is unchanged. This does not require independent errors.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.3, p. 561 (evaluation of estimates by risk).
Proved here: invariance for comparison-dependent selection and the signed winner bias.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem comparison_selected_even_loss {I : Type*} [Fintype I] (p x y : I → ℝ)
    (π : I ≃ I) (mass : ∀ i, p (π i) = p i) (sx : ∀ i, x (π i) = -y i)
    (sy : ∀ i, y (π i) = -x i) :
    let E := fun (f : I → ℝ) => ∑ i,p i*f i
    (∀ (w q L : ℝ → ℝ),(∀ t,L (-t)=L t) →
      let d := fun i => x i-y i
      E (fun i => w (d i)*(q (d i)*L (x i)+(1-q (d i))*L (y i)))=
        E (fun i => w (d i)*L (y i)) ∧
      E (fun i => w (d i)*L (y i))=E (fun i => w (d i)*L (x i))) ∧
    (E x=0 → E y=0 → E (fun i => max (x i) (y i))=E (fun i => |x i-y i|)/2 ∧
      E (fun i => (max (x i) (y i))^2)=E (fun i => (y i)^2)) := by
  intro E
  have reflect (f : I → ℝ) : E (fun i => f (π i))=E f := by
    dsimp only [E]; simpa only [mass] using π.sum_comp (fun i => p i*f i)
  have same (g L : ℝ → ℝ) (even : ∀ t,L (-t)=L t) :
      E (fun i => g (x i-y i)*L (x i))=E (fun i => g (x i-y i)*L (y i)) := by
    rw [←reflect (fun i => g (x i-y i)*L (x i))]; dsimp only [E]
    apply sum_congr rfl; intro i _; rw [sx,sy,neg_sub_neg,even]
  have law (w q L : ℝ → ℝ) (even : ∀ t,L (-t)=L t) :
      E (fun i => w (x i-y i)*(q (x i-y i)*L (x i)+(1-q (x i-y i))*L (y i)))=
      E (fun i => w (x i-y i)*L (y i)) := by
    have h := same (fun t => w t*q t) L even; dsimp only [E] at h ⊢
    have row i : p i*(w (x i-y i)*(q (x i-y i)*L (x i)+(1-q (x i-y i))*L (y i)))=
        p i*(w (x i-y i)*L (y i))+(p i*((w (x i-y i)*q (x i-y i))*L (x i))-
        p i*((w (x i-y i)*q (x i-y i))*L (y i))) := by ring
    simp_rw [row,sum_add_distrib,sum_sub_distrib,h,sub_self,add_zero]
  refine ⟨fun w q L e => ⟨law w q L e,(same w L e).symm⟩,?_⟩
  intro ex ey; constructor
  · have row i : p i*max (x i) (y i)=(p i*x i+p i*y i+p i*|x i-y i|)/2 := by
      rcases le_total (x i) (y i) with h|h
      · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
    dsimp only [E] at ex ey ⊢; simp_rw [row,←sum_div,sum_add_distrib,ex,ey,zero_add]
  · let pick := fun t : ℝ => if 0≤t then (1:ℝ) else 0
    have eq i : (max (x i) (y i))^2=pick (x i-y i)*(x i)^2+(1-pick (x i-y i))*(y i)^2 := by
      by_cases e : y i≤x i
      · simp [pick,sub_nonneg.mpr e,max_eq_left e]
      · simp [pick,sub_nonneg,e,max_eq_right (le_of_not_ge e)]
    have h := law (fun _ => 1) pick (fun t => t^2) (by intro; ring)
    simpa only [one_mul,←eq] using h

end InformationTheory
