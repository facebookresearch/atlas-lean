/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Uniqueness for mixed saddle-point equations

The constraints given by a bounded bilinear form `b` restrict differences of two trial
vectors to the kernel of `v ↦ b v`. A lower bound for `a` on this kernel determines
the trial vector, and a lower bound for the flipped form `b` then determines the multiplier.

## References

* J.-L. Guermond, *Math 661: Well-posedness and saddle point problems*, Chapter 30,
  §30.2, Theorems 30.1–30.2.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The form `a` restricted in both arguments to the kernel of `v ↦ b v`. Here `b v` is
zero exactly when `b v q = 0` for every multiplier test vector `q`. -/
noncomputable def kernelForm (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    LinearMap.ker b.toLinearMap →L[ℝ] LinearMap.ker b.toLinearMap →L[ℝ] ℝ :=
  ((a.domRestrict (LinearMap.ker b.toLinearMap)).flip.domRestrict
    (LinearMap.ker b.toLinearMap)).flip

/-- Evaluating the kernel restriction evaluates `a` on the underlying trial vectors. -/
@[simp] theorem kernelForm_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (v w : LinearMap.ker b.toLinearMap) : kernelForm a b v w = a (v : V) (w : V) := rfl

/-- The pair `(u, p)` satisfies `a u w + b w p = f w` for all trial test vectors `w`,
    and `b u q = g q` for all multiplier test vectors `q`. -/
def IsSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ) (u : V) (p : Q) : Prop :=
  (∀ w : V, a u w + b w p = f w) ∧ ∀ q : Q, b u q = g q

private theorem eq_zero_of_mul_norm_le_zero {E : Type*} [NormedAddCommGroup E]
    {c : ℝ} (hc : 0 < c) {x : E} (h : c * ‖x‖ ≤ 0) : x = 0 := by
  by_contra hx
  exact (not_lt_of_ge h) (mul_pos hc (norm_pos_iff.mpr hx))

/-- Positive lower bounds for `a` restricted to the constraint kernel and for the flipped
form `b` imply uniqueness of both coordinates of a mixed saddle-point solution. Neither
completeness nor right nondegeneracy of the kernel restriction is needed for uniqueness. -/
theorem eq_of_isSolution {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ v : LinearMap.ker b.toLinearMap, α * ‖v‖ ≤ ‖kernelForm a b v‖)
    (hb : ∀ p : Q, β * ‖p‖ ≤ ‖b.flip p‖)
    {f : V →L[ℝ] ℝ} {g : Q →L[ℝ] ℝ} {u v : V} {p q : Q}
    (hu : IsSolution a b f g u p) (hv : IsSolution a b f g v q) : (u, p) = (v, q) := by
  let x : LinearMap.ker b.toLinearMap := ⟨u - v, by
    change b (u - v) = 0
    ext z
    simp only [map_sub, sub_apply, zero_apply, hu.2 z, hv.2 z, sub_self]⟩
  have hx : kernelForm a b x = 0 := by
    ext z
    have hz : b (z : V) = 0 := z.property
    have hu' := hu.1 (z : V)
    have hv' := hv.1 (z : V)
    rw [hz, zero_apply, add_zero] at hu' hv'
    simp only [kernelForm_apply, zero_apply]
    change a (u - v) (z : V) = 0
    simp only [map_sub, sub_apply, hu', hv', sub_self]
  have hx' : α * ‖x‖ ≤ 0 := by
    simpa only [hx, ContinuousLinearMap.opNorm_zero] using ha x
  have huv : u = v := sub_eq_zero.mp (congrArg Subtype.val (eq_zero_of_mul_norm_le_zero hα hx'))
  have hpq : b.flip (p - q) = 0 := by
    ext w
    have hu' := hu.1 w
    rw [huv] at hu'
    simp only [map_sub, sub_apply, ContinuousLinearMap.flip_apply, zero_apply]
    exact sub_eq_zero.mpr (add_left_cancel (hu'.trans (hv.1 w).symm))
  have hpq' : β * ‖p - q‖ ≤ 0 := by
    simpa only [hpq, ContinuousLinearMap.opNorm_zero] using hb (p - q)
  exact Prod.ext huv (sub_eq_zero.mp (eq_zero_of_mul_norm_le_zero hβ hpq'))

end MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi
