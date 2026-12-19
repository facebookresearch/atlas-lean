/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Normality of the inner automorphism group

For any group, conjugating an inner automorphism by an arbitrary automorphism sends it to
conjugation by the image of its defining element. This makes the range of `MulAut.conj` a
normal subgroup of the automorphism group.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
  version 4.01 (2025), Chapter 3, “Automorphisms of groups”, p. 43.
-/

public section

namespace MathlibExt.GroupTheory

/-- **Inner automorphisms form a normal subgroup.** For any group `G`, automorphism `a`
of `G`, and element `g : G`, one has `a * MulAut.conj g * a⁻¹ = MulAut.conj (a g)`.
Here automorphisms multiply by composition (right factor first), and `MulAut.conj g` sends
`h` to `g * h * g⁻¹`. Consequently, the range of `MulAut.conj` is normal in `MulAut G`.

See J. S. Milne, *Group Theory*, version 4.01, Chapter 3, “Automorphisms of groups”, p. 43. -/
theorem conj_mul_inv_eq_and_range_conj_normal (G : Type*) [Group G] :
    (∀ (a : MulAut G) (g : G), a * MulAut.conj g * a⁻¹ = MulAut.conj (a g)) ∧
      (MulAut.conj (G := G)).range.Normal := by
  have hconj (a : MulAut G) (g : G) : a * MulAut.conj g * a⁻¹ = MulAut.conj (a g) := by
    ext h
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self]
  refine ⟨hconj, ⟨?_⟩⟩
  rintro _ ⟨g, rfl⟩ a
  exact ⟨a g, (hconj a g).symm⟩

end MathlibExt.GroupTheory
