/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupExtension.ChangeSection
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Data.ZMod.Basic

/-!
# Changing lifts modulo four

Reduction modulo two gives the nonsplit extension with middle group $\mathbb Z/4$.
Compare the lifts $0,1$ with $2,3$: translation by the nonzero kernel element changes the
factor set at every pair, without changing its cohomology class.
-/

namespace ChangeSectionTest

open groupCohomology

private abbrev Q := Multiplicative (ZMod 2)
private abbrev E := Multiplicative (ZMod 4)
private abbrev coeff := Rep.trivial ℤ Q (ZMod 2)

private def incl : Multiplicative (ZMod 2) →* E :=
  MonoidHom.mk' (fun a ↦ Multiplicative.ofAdd (2 * (a.toAdd.val : ZMod 4))) (by decide)

private def proj : E →* Q :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative

private def extn : GroupExtension (Multiplicative (ZMod 2)) E Q where
  inl := incl
  rightHom := proj
  inl_injective := by decide
  range_inl_eq_ker_rightHom := by
    ext x
    change (∃ a, incl a = x) ↔ proj x = 1
    revert x
    decide
  rightHom_surjective := by decide

private def low : extn.Section where
  toFun q := Multiplicative.ofAdd (q.toAdd.val : ZMod 4)
  rightInverse_rightHom := by decide

private def high : extn.Section where
  toFun q := Multiplicative.ofAdd ((q.toAdd.val : ZMod 4) + 2)
  rightInverse_rightHom := by decide

private theorem induced (e : E) (a : Multiplicative coeff) :
    (extn.conjAct e a).toAdd = coeff.ρ (extn.rightHom e) a.toAdd := by
  change extn.conjAct e a = a
  apply extn.inl_injective
  rw [extn.inl_conjAct_comm, mul_comm e, mul_inv_cancel_right]

private theorem shifted (q : Q) : high q = extn.inl (.ofAdd 1) * low q := by
  revert q
  decide

/-- **Changing the section changes the factor set by a coboundary.** For reduction modulo two
on $\mathbb Z/4$, the lifts $0,1$ give the carry cocycle: it is one precisely on the pair
$(1,1)$. The lifts $2,3$ add one to every value, but give the same class in second cohomology. -/
public theorem carry_and_translate :
    let A := Rep.trivial ℤ (Multiplicative (ZMod 2)) (ZMod 2)
    ∃ c c' : cocycles₂ A,
      (∀ q r, c (q, r) = if q.toAdd = 1 ∧ r.toAdd = 1 then 1 else 0) ∧
      (∀ q r, c' (q, r) - c (q, r) = 1) ∧ H2π A c' = H2π A c := by
  obtain ⟨hdiff, hclass⟩ := low.cocycle_sub_eq_coboundary induced high (fun _ ↦ 1) shifted
  refine ⟨_, _, ?_, ?_, hclass⟩
  · intro q r
    change (low.cocycle q r).toAdd = _
    apply Multiplicative.ofAdd.injective
    apply extn.inl_injective
    rw [ofAdd_toAdd, low.inl_cocycle]
    revert q r
    decide
  · intro q r
    change (high.cocycle q r).toAdd - (low.cocycle q r).toAdd = 1
    simpa using hdiff q r

end ChangeSectionTest
