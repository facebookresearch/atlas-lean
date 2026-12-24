/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.PositiveAffineLine.Inner
import Mathlib.Tactic

/-!
# Tests of affine coordinates, the three branches and inner conjugation
-/

noncomputable section
open Function Topology Real Topology.PositiveAffineLine
open scoped Topology.PositiveAffineLine commutatorElement
namespace PositiveAffineLineTest

example : ConnectedSpace Aff := connected_example.1
example : IsEmpty (Aff ≃* Multiplicative (ℝ × ℝ)) := connected_example.2.2.2
example (b t c u : ℝ) : pair b t * pair c u = pair (b+exp t*c) (t+u) := mul_pair ..
example : realize (pair 3 (log 2)) 5 = 13 := by rw [realize_read,exp_log (by norm_num)]; norm_num
example : StrictMono (realize (pair (-4) (log 3))) := (positive_image.2 _).mp ⟨_,rfl⟩
example : ⁅dl (log 2),tr 7⁆ = tr 7 := translation_kernel.2 _
example (f : Endo) (b : ℝ) : time (f (tr b)) = 0 := time_translation_image f.toMonoidHom _
example (f : Endo) (b : ℝ) : f (tr b) = tr (weight f*b) := translation_read ..
example (f : Endo) (n : weight f ≠ 0) : rate f = 1 := weight_forces f n
example (f : Endo) (b t : ℝ) :
    f (pair b t) = pair (weight f*b+drift f t) (rate f*t) := image_read ..
example (f : Endo) : ∃! p : Parameters, model p = f := forms_exhaust f
example (r d b t : ℝ) : pivotMap r d (pair b t) = pair (d*(1-exp (r*t))) (r*t) := pivot_read ..
example (b t : ℝ) : slide 0 (pair b t) = 1 := by rw [slide_read,zero_mul]; rfl
example (f : Endo) (h : weight f ≠ 0) : ∃ e : Aff ≃ₜ* Aff, ∀ g, e g = f g :=
  (automorphism_iff f).mpr h
example (k : ℝˣ) (d : ℝ) (g : Aff) :
    realize (frame k d g) * lineMap k d = lineMap k d * realize g :=
  intertwines ..
example (e : Aff ≃ₜ* Aff) : ∃! p : ℝˣ × ℝ, frame p.1 p.2 = e := unique_frame e
example (g : Aff) : frame (-1) 0 (frame (-1) 0 g) = g := reversing_square g
example : (frame (-1) 7).toMulEquiv ∉ (MulAut.conj (G := Aff)).range := by rw [inner_iff]; norm_num
example : (frame 1 (-5)).toMulEquiv ∈ (MulAut.conj (G := Aff)).range := by rw [inner_iff]; norm_num

end PositiveAffineLineTest
