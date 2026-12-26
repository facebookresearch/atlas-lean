/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.GroupExtension.Defs

@[expose] public section

namespace MathlibExt.GroupTheory.QuotientActionOnAbelianKernelWanted

/-- **The quotient action on an abelian kernel.** For a group extension
`1 → A → E → Q → 1` with `A` abelian, there is a homomorphism `ρ : Q →* MulAut A`
such that `i (ρ q a) = e * i a * e⁻¹` for every lift `e` of `q`. Thus the action
`q • a = ρ q a` is independent of the lift. Every equivalent extension, with the
same kernel and quotient, induces this same `ρ`: its conjugation homomorphism is
`ρ` composed with its quotient projection.

Sources: C. Löh, *Group Cohomology* (summer semester 2019), §1.5.2,
Remark 1.5.7, pp. 32–33,
https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf;
J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, §1,
Example 1.18(b), p. 65, https://www.jmilne.org/math/CourseNotes/CFT.pdf. -/
public theorem_wanted exists_quotientAction
    (A E Q : Type*) [CommGroup A] [Group E] [Group Q]
    (S : GroupExtension A E Q) :
    ∃ ρ : Q →* MulAut A,
      (∀ (q : Q) (a : A) (e : E), S.rightHom e = q →
        S.inl (ρ q a) = e * S.inl a * e⁻¹) ∧
      ∀ (E' : Type*) [Group E'] (S' : GroupExtension A E' Q) (_ : S.Equiv S'),
        S'.conjAct = ρ.comp S'.rightHom

end MathlibExt.GroupTheory.QuotientActionOnAbelianKernelWanted
