/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import MathlibExt.GroupTheory.InnerAutomorphisms

/-! # The outer automorphism group -/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GroupTheory

local instance (G : Type*) [Group G] : (MulAut.conj (G := G)).range.Normal :=
  (conj_mul_inv_eq_and_range_conj_normal G).2

/-- **Outer automorphism group.** For a group `G`, the quotient of its automorphism group
`MulAut G` by the range of the conjugation homomorphism `MulAut.conj`. That range is the
normal subgroup of inner automorphisms. The group structure is the usual quotient group.

Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
version 4.01 (2025), Chapter 3, p. 43 for the inner automorphisms and p. 52 for the quotient. -/
def OuterAut (G : Type*) [Group G] : Type _ :=
  MulAut G ⧸ (MulAut.conj (G := G)).range

namespace OuterAut

instance instGroup (G : Type*) [Group G] : Group (OuterAut G) :=
  QuotientGroup.Quotient.group _

/-- The canonical quotient homomorphism sends each automorphism to its outer class. -/
def mk (G : Type*) [Group G] : MulAut G →* OuterAut G :=
  QuotientGroup.mk' (MulAut.conj (G := G)).range

/-- **Outer automorphisms have nonidentity class.** An automorphism has nonidentity image in
`OuterAut G` exactly when it is not conjugation by any element of `G`. Milne, *Group Theory*,
version 4.01, p. 43 calls the automorphisms not given by conjugation outer. The criterion is
derived here from the identity-class criterion for a quotient group. -/
theorem mk_ne_one_iff {G : Type*} [Group G] (φ : MulAut G) :
    mk G φ ≠ 1 ↔ ¬ ∃ g : G, MulAut.conj g = φ := by
  exact not_congr (QuotientGroup.eq_one_iff (N := (MulAut.conj (G := G)).range) φ)

end OuterAut
end MathlibExt.GroupTheory
