/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

universe u v w

namespace MathlibExt.GroupTheory.PermutationalWreathProductWanted

/-- **Permutational wreath product.** Let `A` and `H` be groups with a specified action of `H`
on a nonempty finite type `I` (`MulAction H I`, `Fintype I`, `Nonempty I`). The assumptions
`Fintype I` and `Nonempty I` describe the setting; the construction needs neither. Write `A ^ I` for
the group of functions `I → A` under pointwise multiplication. The *permutational wreath
product* `A ≀_I H` is the semidirect product `(I → A) ⋊[φ] H` in which `H` permutes the factors
according to its action on `I`: for `φ : H →* MulAut (I → A)`, `(φ h) f i = f (h⁻¹ • i)` for all
`h : H`, `f : I → A` and `i : I`.

Sources: P. J. Cameron, *Notes on finite group theory*, October 2013, §3.1.3, p. 70,
construction before Theorem 3.1.4,
https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf;
C. D. H. Cooper, *Group Theory*, vol. 2, 15th ed. (July 2022), Chapter 12, §12.1, pp. 219–221,
https://www.coopersnotes.net/docs/groups%20vol%202/CHAP12%20Sylow%20Subgroups%20of%20Symmetric%20Groups.pdf. -/
public def_wanted PermutationalWreathProduct (A : Type u) (H : Type v) (I : Type w)
    [Group A] [Group H] [MulAction H I] [Fintype I] [Nonempty I] :
    { G : Type (max u (max v w)) //
      ∃ φ : H →* MulAut (I → A),
        (∀ h : H, ∀ f : I → A, ∀ i : I, φ h f i = f (h⁻¹ • i)) ∧
          G = SemidirectProduct (I → A) H φ }

end MathlibExt.GroupTheory.PermutationalWreathProductWanted
