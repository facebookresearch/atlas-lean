/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The Hermitian form on the complexification of a real inner product space

The real tensor product already carries a real inner product. Its value on $(x,y)$ supplies the
real part of the complex form, and its value on $(ix,y)$ supplies the imaginary part.

## Main results

* `TensorProduct.existsUnique_complexification_hermitian`: the real inner product extends to a
  positive-definite Hermitian form on the complexification, with the real tensor-product norm.
-/

public section

open scoped TensorProduct ComplexConjugate

namespace TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "EC" => ℂ ⊗[ℝ] E

private theorem pair_induction {P : EC → EC → Prop}
    (pure : ∀ (a b : ℂ) (u v : E), P (a ⊗ₜ[ℝ] u) (b ⊗ₜ[ℝ] v))
    (left : ∀ x y z, P x z → P y z → P (x + y) z)
    (right : ∀ x y z, P x y → P x z → P x (y + z)) (x y : EC) : P x y :=
  x.inductionOn (fun a u ↦ y.inductionOn (fun b v ↦ pure a b u v) (right _))
    (fun x₁ x₂ ↦ left x₁ x₂ y)

/-- **Hermitian extension of a real inner product to the complexification.** For a real inner
product space $V$, there is a unique Hermitian sesquilinear form $H$ on the complexification
$\mathbb C\otimes_{\mathbb R}V$ that restricts to the real inner product on $1\otimes V$ and
satisfies $H(z,z)=\|z\|^2$ for the real tensor-product norm. In particular, the form is positive
definite. The first argument is conjugate-linear and the second is linear.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§6A, Exercise 30(a–b), p. 194](https://linear.axler.net/LADR4e.pdf#page=208), for the
complexified inner product and its squared norm. Axler uses $V\times V$ with a form linear in
the first argument; here that argument is conjugate-linear on $\mathbb C\otimes_{\mathbb R}V$.
Uniqueness in this tensor-product formulation is derived here. -/
theorem existsUnique_complexification_hermitian :
    ∃! H : (ℂ ⊗[ℝ] E) →ₗ⋆[ℂ] (ℂ ⊗[ℝ] E) →ₗ[ℂ] ℂ,
      (∀ u v : E, H (1 ⊗ₜ[ℝ] u) (1 ⊗ₜ[ℝ] v) = (inner ℝ u v : ℂ)) ∧ H.IsSymm ∧
        ∀ x, H x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  let h (x y : EC) : ℂ := ⟨inner ℝ x y, inner ℝ (Complex.I • x) y⟩
  have hl (x y z : EC) : h (x + y) z = h x z + h y z := by
    apply Complex.ext <;> simp [h, smul_add, inner_add_left]
  have hr (x y z : EC) : h x (y + z) = h x y + h x z := by
    apply Complex.ext <;> simp [h, inner_add_right]
  have ht (a b : ℂ) (u v : E) : h (a ⊗ₜ[ℝ] u) (b ⊗ₜ[ℝ] v) = conj a * b * (inner ℝ u v : ℂ) := by
    apply Complex.ext <;>
      simp only [h, smul_tmul', smul_eq_mul, inner_tmul, Complex.inner, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hsym (x y : EC) : conj (h x y) = h y x := by
    refine pair_induction (P := fun x y ↦ conj (h x y) = h y x) ?_ ?_ ?_ x y
    · intro a b u v
      simp [ht, real_inner_comm u v, mul_comm]
    · intro x y z hx hy; rw [hl, map_add, hx, hy, hr]
    · intro x y z hy hz; rw [hr, map_add, hy, hz, hl]
  have hs (c : ℂ) (x y : EC) : h (c • x) y = conj c * h x y := by
    refine pair_induction (P := fun x y ↦ h (c • x) y = conj c * h x y) ?_ ?_ ?_ x y
    · intro a b u v; simp [smul_tmul', smul_eq_mul, ht, mul_assoc]
    · intro x y z hx hy; rw [smul_add, hl, hl, hx, hy, mul_add]
    · intro x y z hy hz; rw [hr, hr, hy, hz, mul_add]
  let H : EC →ₗ⋆[ℂ] EC →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) h hl hs hr
    (fun c x y ↦ by rw [← hsym, hs, map_mul, ← hsym y x]; simp)
  refine ⟨H, ⟨fun u v ↦ ?_, ⟨hsym⟩, fun x ↦ ?_⟩, ?_⟩
  · change h _ _ = _; simp [ht]
  · change h x x = _
    apply Complex.ext
    · exact real_inner_self_eq_norm_sq x
    · have he := congrArg Complex.im (hsym x x)
      simp only [Complex.conj_im] at he
      change (h x x).im = 0; linarith
  · rintro B ⟨hB, -, -⟩
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change B x y = h x y
    refine pair_induction (P := fun x y ↦ B x y = h x y) ?_ ?_ ?_ x y
    · intro a b u v
      rw [ht, show a ⊗ₜ[ℝ] u = a • ((1 : ℂ) ⊗ₜ[ℝ] u) by simp [smul_tmul'],
        show b ⊗ₜ[ℝ] v = b • ((1 : ℂ) ⊗ₜ[ℝ] v) by simp [smul_tmul']]
      simp [hB, mul_left_comm, mul_assoc]
    · intro x y z hx hy; simp only [map_add, LinearMap.add_apply, hl, hx, hy]
    · intro x y z hy hz; simp only [map_add, hr, hy, hz]

end TensorProduct
