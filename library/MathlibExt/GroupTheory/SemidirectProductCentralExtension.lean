/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import MathlibExt.GroupTheory.CentralExtension

/-!
# Central semidirect-product extensions

The extension `1 → N → N ⋊[θ] Q → Q → 1` of a semidirect product is central exactly when the
action `θ` is trivial and `N` is commutative. If the extension is central, the kernel is
commutative, and conjugating `inl n` by `inr q` gives back `inl n`, so `θ q n = n`. Conversely,
for the trivial action and a commutative `N`, multiplication in `N ⋊[1] Q` is componentwise, so
every `inl n` commutes with everything.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01,
  Chapter 3, "Extensions of groups", pp. 50–51.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SemidirectProductCentralExtensionWanted

open MathlibExt.GroupTheory.CentralExtensionWanted

/-- **A semidirect-product extension is central exactly when the action is trivial and the
kernel is abelian.** Let $N$ and $Q$ be groups and $\theta : Q \to \operatorname{Aut}(N)$ a
homomorphism. The extension $1 \to N \to N \rtimes_\theta Q \to Q \to 1$, whose inclusion sends
$n$ to $(n, 1)$ and whose projection sends $(n, q)$ to $q$, is central if and only if $\theta$
is the trivial homomorphism and $N$ is abelian.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 3, "Extensions of groups",
pp. 50–51. -/
public theorem semidirect_product_extension_central_iff
    {N Q : Type*} [Group N] [Group Q] (θ : Q →* MulAut N) :
    IsCentral (SemidirectProduct.toGroupExtension θ) ↔ θ = 1 ∧ IsMulCommutative N := by
  constructor
  · intro h
    refine ⟨?_, central_extension_abelian_kernel _ h⟩
    ext q n
    have hc : (SemidirectProduct.inl n : N ⋊[θ] Q) ∈ Subgroup.center (N ⋊[θ] Q) :=
      h ⟨n, rfl⟩
    have hcomm := Subgroup.mem_center_iff.mp hc (SemidirectProduct.inr q)
    rw [MonoidHom.one_apply, MulAut.one_apply]
    apply SemidirectProduct.inl_injective (φ := θ)
    rw [SemidirectProduct.inl_aut, hcomm, map_inv, mul_inv_cancel_right]
  · rintro ⟨rfl, hN⟩
    rintro _ ⟨n, rfl⟩
    refine Subgroup.mem_center_iff.mpr fun x => ?_
    ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.toGroupExtension_inl,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl, MonoidHom.one_apply,
        MulAut.one_apply]
      exact mul_comm' _ _
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.toGroupExtension_inl,
        SemidirectProduct.right_inl, mul_one, one_mul]

end MathlibExt.GroupTheory.SemidirectProductCentralExtensionWanted
