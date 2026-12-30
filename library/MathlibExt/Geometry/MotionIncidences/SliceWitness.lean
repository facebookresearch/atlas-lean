/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.ComplexSlice
import MathlibExt.Geometry.MotionIncidences.ThreeLines
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite

/-!
# A nonzero value on the complex slice

Suppose a real quadric contains a motion line. On all affine lines
parallel to it the quadratic coefficient vanishes. If the entire
imaginary slice vanishes too, each remaining real affine polynomial
has a nonreal root and must vanish. This would force the quadric
to be zero. Multiplication by the last coordinate handles lower degrees.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "V" => (Fin 4 → ℝ)
local notation "Poly" => MvPolynomial (Fin 4) ℝ
local notation "P" => EuclideanSpace ℝ (Fin 2)

variable {F : Poly} {u v : V}

private theorem restriction_zero (h : F.IsHomogeneous 2) (hv : MvPolynomial.eval v F = 0)
    (hi : MvPolynomial.aeval (fun i => (u i : ℂ) + Complex.I * v i) F = 0) (t : ℝ) :
    MvPolynomial.eval (u + t • v) F = 0 := by
  let a := MvPolynomial.eval u F
  let b := MvPolynomial.eval (v + u) F - a
  let H := Polynomial.X * Polynomial.C b + Polynomial.C a
  have he (t : ℝ) : H.eval t = MvPolynomial.eval (u + t • v) F := by
    rw [add_comm u, quadratic_eval h, hv]
    simp [H, a, b, -Polynomial.X_mul_C]
  rw [← eval_imaginary F u v H he] at hi
  unfold H at hi
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C] at hi
  have ha : a = 0 := by simpa using congrArg Complex.re hi
  have hb : b = 0 := by simpa using congrArg Complex.im hi
  rw [← he]
  simp [H, ha, hb]

private theorem quadric (h : F.IsHomogeneous 2) (hv : MvPolynomial.eval v F = 0)
    (hv₂ : v 2 = 1) (hv₃ : v 3 = 0) (hs : ∀ z w, MvPolynomial.aeval (slice z w) F = 0) :
    F = 0 := by
  have hw : ∀ x ∈ (⊤ : Submodule ℝ V), MvPolynomial.eval x F = 0 := by
    refine contains_of_chart h (u := fun _ => 1) (Submodule.mem_top) rfl ?_
    intro x _ hx
    let u := x - x 2 • v
    have hu₂ : u 2 = 0 := by simp [u, hv₂]
    have hu₃ : u 3 = 1 := by simp [u, hv₃, hx]
    have hi : MvPolynomial.aeval (fun i => (u i : ℂ) + Complex.I * v i) F = 0 := by
      obtain ⟨z, w, he⟩ := slice_surj (fun i => (u i : ℂ) + Complex.I * v i)
        (by simp [hu₂, hv₂]) (by simp [hu₃, hv₃])
      rw [← he]
      exact hs z w
    have hz := restriction_zero h hv hi (x 2)
    rwa [show u + x 2 • v = x from sub_add_cancel _ _] at hz
  exact MvPolynomial.funext fun x => (hw x Submodule.mem_top).trans (map_zero _).symm

/-- If a nonzero homogeneous real form of degree at most two contains a
motion line, the form has a nonzero value on the complex slice at height `i`. -/
public theorem slice_witness {d : ℕ} (h : F.IsHomogeneous d) (hf : F ≠ 0) (hd : d ≤ 2)
    {p q : P} (hl : Contains F (motion p q)) :
    ∃ z w : ℂ, MvPolynomial.aeval (slice z w) F ≠ 0 := by
  let G : Poly := MvPolynomial.X 3 ^ (2 - d)
  have hg : G ≠ 0 := pow_ne_zero _ (MvPolynomial.X_ne_zero _)
  have hh : (F * G).IsHomogeneous 2 := by
    have ht := h.mul (MvPolynomial.isHomogeneous_X_pow 3 (2 - d))
    rwa [Nat.add_sub_of_le hd] at ht
  by_contra! hs
  apply mul_ne_zero hf hg
  apply quadric hh (v := slope p q) _ rfl rfl
  · intro z w
    rw [map_mul, hs, zero_mul]
  · rw [map_mul, hl _ (generators p q).2, zero_mul]

end MathlibExt.Geometry.MotionIncidences
