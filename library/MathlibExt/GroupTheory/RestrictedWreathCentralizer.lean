/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import MathlibExt.GroupTheory.KourovkaNotebookShared

/-!
# Centralizers of base elements in restricted wreath products

In the restricted wreath product `B ≀ A` of groups with abelian `B`, the centralizer of every
nontrivial element of the copy of `B` sitting at the identity of `A` is the base group, the
finitely supported functions `A → B`.

## Main definitions and results

* `MathlibExt.GroupTheory.restrictedWreathBase`: the base group of the restricted wreath product.
* `MathlibExt.GroupTheory.restrictedWreathSingle`: the copy of `B` at the identity of `A`.
* `MathlibExt.GroupTheory.centralizer_restrictedWreathSingle`: for abelian `B`, the centralizer of
  each nonidentity element of that copy is the base group.

## References

* O. Kharlampovich and A. Miasnikov, *The Diophantine problem in iterated wreath products of free
  abelian groups is undecidable*, International Journal of Algebra and Computation (2026)
  (not read; unverified); read in arXiv:2502.09442v1, whose numbering and pages are cited.
-/

public section

namespace MathlibExt.GroupTheory

open MathlibExt.GroupTheory.KourovkaNotebookShared

variable (B A : Type*) [Group B] [Group A]

/-- **Base group of a restricted wreath product.** The subgroup of the restricted wreath product
`B ≀ A` of the elements whose component in `A` is trivial, that is, the finitely supported
functions `A → B`.

Source: O. Kharlampovich and A. Miasnikov, *The Diophantine problem in iterated wreath products
of free abelian groups is undecidable*, International Journal of Algebra and Computation (2026)
(not read; unverified); read in arXiv:2502.09442v1, §2.1, p. 3. -/
def restrictedWreathBase : Subgroup (restrictedWreath B A) where
  carrier := {x | (x : B ≀ᵣ A).right = 1}
  mul_mem' {x y} hx hy := by
    change ((x : B ≀ᵣ A) * (y : B ≀ᵣ A)).right = 1
    rw [RegularWreathProduct.mul_right, show (x : B ≀ᵣ A).right = 1 from hx,
      show (y : B ≀ᵣ A).right = 1 from hy, one_mul]
  one_mem' := rfl
  inv_mem' {x} hx := by
    change ((x : B ≀ᵣ A))⁻¹.right = 1
    rw [RegularWreathProduct.inv_right, show (x : B ≀ᵣ A).right = 1 from hx, inv_one]

/-- **Membership in the base group.** An element of the restricted wreath product `B ≀ A` lies in
the base group exactly when its component in `A` is trivial.

Source: derived here. -/
theorem mem_restrictedWreathBase (x : restrictedWreath B A) :
    x ∈ restrictedWreathBase B A ↔ (x : B ≀ᵣ A).right = 1 :=
  Iff.rfl

open Classical in
/-- **The copy of `B` at the identity.** For `b : B`, the element of the restricted wreath product
`B ≀ A` whose component in `A` is trivial and whose function `A → B` takes the value `b` at the
identity of `A` and `1` elsewhere.

Source: O. Kharlampovich and A. Miasnikov, *The Diophantine problem in iterated wreath products
of free abelian groups is undecidable*, International Journal of Algebra and Computation (2026)
(not read; unverified); read in arXiv:2502.09442v1, §2.1, p. 3. -/
noncomputable def restrictedWreathSingle (b : B) : restrictedWreath B A :=
  ⟨⟨Pi.mulSingle 1 b, 1⟩, Subgroup.subset_closure <|
    (Set.finite_singleton (1 : A)).subset fun z hz => by
      rw [Set.mem_singleton_iff]
      by_contra h
      exact hz (by simp [h])⟩

open Classical in
/-- **The underlying element of the copy of `B` at the identity.** The element
`restrictedWreathSingle B A b` of the restricted wreath product `B ≀ A` has function part
`Pi.mulSingle 1 b` and trivial component in `A`.

Source: derived here. -/
theorem coe_restrictedWreathSingle (b : B) :
    (restrictedWreathSingle B A b : B ≀ᵣ A) = ⟨Pi.mulSingle 1 b, 1⟩ := by
  rw [restrictedWreathSingle]

/-- **Centralizer of a nontrivial base element (Kharlampovich and Miasnikov).** Let `B` be an
abelian group and `A` a group. In the restricted wreath product `B ≀ A`, for every `b : B` with
`b ≠ 1`, the centralizer of the element `restrictedWreathSingle B A b`, the copy of `b` at the
identity of `A`, is the base group `restrictedWreathBase B A`.

Source: O. Kharlampovich and A. Miasnikov, *The Diophantine problem in iterated wreath products
of free abelian groups is undecidable*, International Journal of Algebra and Computation (2026)
(not read; unverified); read in arXiv:2502.09442v1, §2.1, property 3) and its proof, p. 3. -/
theorem centralizer_restrictedWreathSingle {B : Type*} [CommGroup B] {b : B} (hb : b ≠ 1) :
    Subgroup.centralizer {restrictedWreathSingle B A b} = restrictedWreathBase B A := by
  ext x
  rw [Subgroup.mem_centralizer_iff, mem_restrictedWreathBase]
  simp only [Set.mem_singleton_iff, forall_eq]
  classical
  constructor
  · intro h
    have h' := congrArg (fun y : restrictedWreath B A => (y : B ≀ᵣ A).left (x : B ≀ᵣ A).right) h
    simp only [Subgroup.coe_mul, RegularWreathProduct.mul_left, coe_restrictedWreathSingle,
      inv_one, one_mul, Pi.mul_apply, inv_mul_cancel] at h'
    by_contra hx
    simp only [Pi.mulSingle_apply, hx, ite_false, ite_true, one_mul] at h'
    exact hb (by simpa using h'.symm)
  · intro hx
    apply Subtype.ext
    apply RegularWreathProduct.ext
    · funext z
      simp only [Subgroup.coe_mul, RegularWreathProduct.mul_left, coe_restrictedWreathSingle,
        inv_one, one_mul, Pi.mul_apply, hx]
      exact mul_comm _ _
    · simp only [Subgroup.coe_mul, RegularWreathProduct.mul_right, coe_restrictedWreathSingle,
        hx, one_mul]

end MathlibExt.GroupTheory
