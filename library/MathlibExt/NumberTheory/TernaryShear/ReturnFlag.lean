/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.FormLines
public import MathlibExt.NumberTheory.TernaryShear.UpperActions
import Mathlib.Tactic.Linarith

/-!
# The flag preserved by a close return

Suppose that near an invertible frame in a stable set all forms lie on
its pencil, yet these forms are not locally constant there. A sufficiently
close return preserves the direction of the pencil. This forces the
corresponding change of lattice basis in ambient coordinates to be upper
triangular, with its middle diagonal entry one.
-/

@[expose] public noncomputable section

open Matrix Set Filter Topology
open scoped Matrix.Norms.Elementwise

namespace MathlibExt.NumberTheory.TernaryShear

variable {x y w : Mat} {t : ℝ} {γ : Change}

private theorem upper_of_pencil {a b c : ℝ} (ha : a ≠ 0) (hp : 0 < w 1 1)
    (hf : form w = J + E b) (he : pull (E a) w = E c) : Upper w := by
  have h0 : w 2 0 = 0 := by
    simpa [pull, E, sym, Matrix.mul_apply, Fin.sum_univ_three, ha] using
      congrArg (fun m : Mat => m 0 0) he
  have h1 : w 2 1 = 0 := by
    simpa [pull, E, sym, Matrix.mul_apply, Fin.sum_univ_three, ha] using
      congrArg (fun m : Mat => m 1 1) he
  have h00 : w 1 0 = 0 := by
    simpa [form, pull, J, E, sym, Matrix.mul_apply, Fin.sum_univ_three, h0] using
      congrArg (fun m : Mat => m 0 0) hf
  have h11 := congrArg (fun m : Mat => m 1 1) hf
  simp [form, pull, J, E, sym, Matrix.mul_apply, Fin.sum_univ_three, h1] at h11
  refine ⟨h0, h1, h00, by nlinarith, ?_⟩
  simpa [form, pull, J, E, sym, Matrix.mul_apply, Fin.sum_univ_three, h0, h00] using
    congrArg (fun m : Mat => m 0 2) hf

private theorem upper_return (hu : IsUnit y.det)
    (hx : OnLine y x) (hne : form x ≠ form y)
    (hy : OnLine y (move t γ y)) (hr : OnLine y (move t γ x))
    (hp : 0 < (move t γ y * y⁻¹) 1 1) :
    Upper (move t γ y * y⁻¹) := by
  obtain ⟨a, ha⟩ := hx
  have hn : a ≠ 0 := by
    rintro rfl
    exact hne (by simpa [form] using ha)
  obtain ⟨b, hb⟩ := (onLine_iff hu).mp hy
  obtain ⟨c, hc⟩ := (onLine_iff hu).mp hr
  have h : pull (J + E a) (move t γ y * y⁻¹) = J + E c := by
    rw [← hc, form_mul, form_move, ha, pull_mul, move, pull_mul, pull_mul (J + E a) (U t),
      pull_add (g := U t), pull_E_U, show pull J (U t) = J from form_U _]
  apply upper_of_pencil hn hp hb (c := c - b)
  rw [pull_add, show pull J (move t γ y * y⁻¹) = _ from hb] at h
  rw [add_assoc] at h
  rw [← E_sub, eq_sub_iff_add_eq']
  exact add_left_cancel h

private theorem undo (hw : Upper w) (t : ℝ) :
    Upper (U (-t) * w) ∧ (U (-t) * w) 0 0 = w 0 0 ∧ (U (-t) * w) 0 1 = w 0 1 - t := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, U, hw.lowerLeft, hw.lowerMiddle,
      hw.middleLeft, hw.middle, hw.outer, sub_eq_add_neg, add_comm]

/-- If arbitrarily close frames in a stable set have different forms
from an invertible member `y`, yet all sufficiently close frames in the
set lie on its pencil, then each sufficiently close return gives an
upper lattice map. Its first two entries in the top row are within
one of `1` and `-t`, respectively, for return time `t`. -/
theorem return_flag {X : Set Mat} (hs : Stable X) (hy : y ∈ X) (hu : IsUnit y.det)
    (hl : ∀ᶠ x in 𝓝 y, x ∈ X → OnLine y x)
    (hf : ∃ᶠ x in 𝓝 y, x ∈ X ∧ form x ≠ form y) :
    ∃ N : Set Mat, IsOpen N ∧ y ∈ N ∧ ∀ t γ, move t γ y ∈ N →
      ∃ A, Upper A ∧ Preserves y A ∧ |A 0 0 - 1| < 1 ∧ |A 0 1 + t| < 1 := by
  have hc (i j : Fin 3) : Continuous fun z : Mat => (z * y⁻¹) i j :=
    (continuous_id.mul continuous_const).matrix_elem i j
  let V : Set Mat := {z | 0 < (z * y⁻¹) 1 1 ∧ |(z * y⁻¹) 0 0 - 1| < 1 ∧ |(z * y⁻¹) 0 1| < 1}
  have hv : IsOpen V :=
    (isOpen_lt continuous_const (hc 1 1)).inter
      ((isOpen_lt ((hc 0 0).sub continuous_const).abs continuous_const).inter
        (isOpen_lt (hc 0 1).abs continuous_const))
  have hyv : y ∈ V := by simp [V, mul_nonsing_inv y hu]
  obtain ⟨W, hw, ho, hyw⟩ := mem_nhds_iff.mp hl
  refine ⟨W ∩ V, ho.inter hv, ⟨hyw, hyv⟩, ?_⟩
  rintro t γ ⟨hr, hp, ha, hb⟩
  have hnear := (continuous_move t γ).continuousAt (x := y) |>.eventually (ho.mem_nhds hr)
  obtain ⟨x, ⟨hx, hn⟩, h1, h2⟩ := (hf.and_eventually (hl.and hnear)).exists
  have hupper := upper_return hu (h1 hx) hn (hw hr (hs hy t γ)) (hw h2 (hs hx t γ)) hp
  obtain ⟨hupp, h00, h01⟩ := undo hupper t
  refine ⟨_, hupp, ⟨γ.val, ?_⟩, by rwa [h00], by rwa [h01, sub_add_cancel]⟩
  rw [← mul_assoc, mul_assoc _ y⁻¹, nonsing_inv_mul y hu, mul_one, move,
    ← mul_assoc, ← mul_assoc, U_mul, neg_add_cancel, U_zero, one_mul]
  rfl

end MathlibExt.NumberTheory.TernaryShear
