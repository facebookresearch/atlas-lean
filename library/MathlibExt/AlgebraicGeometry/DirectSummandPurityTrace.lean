/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DirectSummandPurityBounds

/-!
# Scaled splittings over an integral perfectoid ring

Let `A` be a perfectoid ring with chosen `p`-power roots `a` of `p`, and let `E` be an algebra over
`D = A[1/p]` with a `D`-algebra retraction `E → D`. Then, for every `k`, some `A`-linear map from
the integral closure of `A` in `E` to `A` sends `1` to `a k` (`scaled_of_generic_retraction`).
-/

namespace DirectSummandAux.Internal.AlmostPurity

variable {A D E : Type*} [CommRing A] [CommRing D] [CommRing E]
    [Algebra A D] [Algebra D E] [Algebra A E] [IsScalarTower A D E]

private theorem scaled_of_integral_functional (p : ℕ) (hp : p.Prime) (a : ℕ → A)
    (h : Perfectoid p a) [IsLocalization.Away (p : A) D] (l : E →ₗ[D] D)
    (hi : ∀ x : E, IsIntegral A x → IsIntegral A (l x)) (r : A) (hr : l 1 = algebraMap A D r)
    (k : ℕ) : ∃ f : integralClosure A E →ₗ[A] A, f 1 = a k * r := by
  let j := Algebra.linearMap A D
  have hj : Function.Injective j := IsLocalization.injective D
    (Submonoid.powers_le.mpr h.regular.mem_nonZeroDivisors)
  let e := LinearEquiv.ofInjective j hj
  let u := a k • (l.restrictScalars A ∘ₗ (integralClosure A E).val.toLinearMap)
  have hu (x : integralClosure A E) : u x ∈ LinearMap.range j := by
    change a k • l x.val ∈ LinearMap.range j
    rw [Algebra.smul_def]
    exact almost_normal p hp a h _ (hi _ x.property) k
  let v := u.codRestrict (LinearMap.range j) hu
  refine ⟨e.symm.toLinearMap ∘ₗ v, ?_⟩
  apply e.injective
  change e (e.symm (v 1)) = _
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change a k • l 1 = algebraMap A D (a k * r)
  rw [hr, Algebra.smul_def, map_mul]

/-- A retraction over `A[1/p]` gives maps on the integral closure of `A` with `1 ↦ a k`. -/
public theorem scaled_of_generic_retraction (p : ℕ) (hp : p.Prime) (a : ℕ → A)
    (h : Perfectoid p a) [IsLocalization.Away (p : A) D] (f : E →ₐ[D] D) (k : ℕ) :
    ∃ l : integralClosure A E →ₗ[A] A, l 1 = a k := by
  obtain ⟨l, hl⟩ := scaled_of_integral_functional p hp a h f.toLinearMap
    (fun _ hx => hx.map (f.restrictScalars A)) 1 (by simp) k
  exact ⟨l, hl.trans (mul_one _)⟩

end DirectSummandAux.Internal.AlmostPurity
