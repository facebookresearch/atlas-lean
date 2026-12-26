/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.BasepointTransport
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! # Tests for basepoint transport and forgetting basepoints -/

open ContinuousMap BasepointTransport Set Topology
open scoped unitInterval

namespace MathlibExtTest.BasepointTransport

private abbrev S := AddCircle (1 : ℝ)
private abbrev Z := Unit ⊕ S
private abbrev z : Z := Sum.inl ()

-- An isolated marked point next to a whole circle; extending its track leaves the
-- circle summand unchanged.
private theorem marked_hep : ({z} : Set Z).HasHomotopyExtensionProperty.{0, 0} := by
  intro Y _ f h h₀
  let l : C(I × Unit, Y) := h.comp ⟨fun t ↦ (t.1, ⟨z, rfl⟩),
    continuous_fst.prodMk continuous_const⟩
  let r : C(I × S, Y) := f.comp ⟨fun t ↦ Sum.inr t.2, continuous_inr.comp continuous_snd⟩
  let k : C((I × Unit) ⊕ (I × S), Y) := ⟨Sum.elim l r, continuous_sum_dom.mpr
    ⟨l.continuous, r.continuous⟩⟩
  refine ⟨k.comp ⟨Homeomorph.prodSumDistrib, Homeomorph.prodSumDistrib.continuous⟩, ?_, ?_⟩
  · rintro (⟨⟩ | w); exact h₀ ⟨z, rfl⟩; rfl
  · rintro t ⟨w, hw⟩; obtain rfl : w = z := hw; rfl

private noncomputable def f : C(Z, S) := ⟨Sum.elim (fun _ ↦ 0) id,
  continuous_sum_dom.mpr ⟨continuous_const, continuous_id⟩⟩
private abbrev rep := {g : C(Z, S) // g z = (0 : S)}
private noncomputable abbrev a : rep := ⟨f, rfl⟩
private abbrev cl := Quotient (Setoid.comap (fun g : rep ↦ g.val)
  ⟨_, HomotopicRel.equivalence (S := ({z} : Set Z))⟩)

-- The loop of winding number one is not the identity. Yet it fixes the based class of a
-- map restricting to the identity on the circle, by an actual self-homotopy with that track.
example : ∃ q : FundamentalGroup S 0, q ≠ 1 ∧ AddCircle.windingNumber q = 1 ∧
    along marked_hep q (Quotient.mk _ a : cl) = Quotient.mk _ a ∧
    ∃ H : f.Homotopy f, AddCircle.windingNumber
      (FundamentalGroup.fromPath (.mk (basepointLoop (f := a) (g := a) H))) = 1 := by
  let e := AddCircle.windingNumberIso (0 : S)
  let q := e.symm (Multiplicative.ofAdd (1 : ℤ))
  have wq : AddCircle.windingNumber q = 1 := congrArg Multiplicative.toAdd (e.apply_symm_apply _)
  have ne : q ≠ 1 := by
    intro h; have he := e.apply_symm_apply (Multiplicative.ofAdd (1 : ℤ))
    change e q = _ at he; rw [h, map_one] at he
    exact (by decide : (0 : ℤ) ≠ 1) (congrArg Multiplicative.toAdd he)
  have h : along marked_hep q (Quotient.mk _ a : cl) = Quotient.mk _ a :=
    along_hSpace marked_hep q _
  obtain ⟨H, hH⟩ := (along_eq_iff marked_hep q a a).mp h
  exact ⟨q, ne, wq, h, H, hH ▸ wq⟩

-- Even after forgetting basepoints this is not the constant map's class. Restricting any
-- such homotopy to the circle summand would contract the circle's identity.
example : forget (Quotient.mk _ a : cl) ≠
    Quotient.mk _ (ContinuousMap.const Z (0 : S)) := by
  intro he
  obtain ⟨K⟩ := (show f.Homotopic (.const Z (0 : S)) from Quotient.exact he)
  let j : C(S, Z) := ⟨Sum.inr, continuous_inr⟩
  have : ContractibleSpace S := (contractible_iff_id_nullhomotopic S).2
    ⟨0, ⟨K.compContinuousMap j⟩⟩
  let e := AddCircle.windingNumberIso (0 : S)
  have sub : Subsingleton (Multiplicative ℤ) := e.toEquiv.subsingleton_congr.mp inferInstance
  exact (by decide : (0 : ℤ) ≠ 1) (congrArg Multiplicative.toAdd
    (sub.elim 1 (Multiplicative.ofAdd (1 : ℤ))))

-- Without path connectedness the free class constantly true cannot be attained by a
-- map from a point based at false: evaluating a homotopy would connect false to true.
example : ¬ Function.Surjective (forget (Z := Unit) (z := ()) (X := Bool) (x := false)) := by
  intro onto
  obtain ⟨a, ha⟩ := onto (Quotient.mk _ (ContinuousMap.const Unit true))
  induction a using Quotient.inductionOn with | h g => ?_
  obtain ⟨H⟩ := (show g.val.Homotopic (.const Unit true) from Quotient.exact ha)
  let k : C(I, Bool) := (H.evalAt ()).toContinuousMap
  exact Bool.false_ne_true (((H.apply_zero ()).trans g.2).symm.trans
    ((TotallyDisconnectedSpace.eq_of_continuous k k.continuous 0 1).trans (H.apply_one ())))

end MathlibExtTest.BasepointTransport
