/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.PieceBound
import Mathlib.Data.Fintype.BigOperators

/-!
# Restricting dart cycles to invariant fibers

A vertex cycle lies in exactly one component. Restricting the permutation to the fiber over
that component neither splits it nor identifies two such cycles. Counting the fiber cycles
therefore sums to the original vertex count, including singleton cycles.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv.Perm MetaMathlibExt

variable {D C : Type*} (name : D → C)

/-- The invariant name of a cycle. -/
public def cycleName (p : Equiv.Perm D) (h : ∀ d, name (p d) = name d) :
    Quotient (SameCycle.setoid p) → C :=
  Quotient.lift name (fun _ _ he ↦ (sameCycle_setoid_le_iff.mpr (fun d ↦ (h d).symm) :
    SameCycle.setoid p ≤ Setoid.ker name) he)

private def cycleFiberMap (p : Equiv.Perm D) (h : ∀ d, name (p d) = name d) (c : C) :
    Quotient (SameCycle.setoid (p.subtypePerm (p := (name · = c)) (fun d ↦ (h d).congr_left))) →
      {v // cycleName name p h v = c} :=
  Quotient.lift (fun d : {z // name z = c} ↦ ⟨Quotient.mk _ d.val, d.property⟩)
    (fun _ _ he ↦ Subtype.ext (Quotient.sound (sameCycle_subtypePerm.mp he)))

private theorem cycleFiber_bijective (p : Equiv.Perm D) (h : ∀ d, name (p d) = name d)
    (c : C) : Function.Bijective (cycleFiberMap name p h c) := by
  constructor
  · intro a b; induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    intro eq
    have eq' : Quotient.mk (SameCycle.setoid p) a.val = Quotient.mk _ b.val :=
      congrArg Subtype.val eq
    exact Quotient.sound (sameCycle_subtypePerm.mpr (Quotient.exact eq'))
  · rintro ⟨z, hz⟩
    induction z using Quotient.inductionOn with | _ d
    exact ⟨Quotient.mk _ (⟨d, hz⟩ : {z // name z = c}), rfl⟩

/-- Sum the restricted cycle counts without assigning a cycle to more than one component. -/
public theorem sum_fiber_cycles [Fintype D] [Fintype C] [DecidableEq C]
    (p : Equiv.Perm D) (h : ∀ d, name (p d) = name d) :
    ∑ c : C, cycleQuotientCount (p.subtypePerm (p := (name · = c)) (fun d ↦ (h d).congr_left)) =
      cycleQuotientCount p := by
  classical
  let V := Quotient (SameCycle.setoid p)
  let v : V → C := cycleName name p h
  have eq (c : C) :
      cycleQuotientCount (p.subtypePerm (p := (name · = c)) (fun d ↦ (h d).congr_left)) =
        Nat.card {z // v z = c} :=
    Nat.card_congr (Equiv.ofBijective (cycleFiberMap name p h c) (cycleFiber_bijective name p h c))
  simp only [eq, Nat.card_eq_fintype_card]
  change _ = Nat.card V
  rw [← Fintype.card_sigma, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv v)

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
