/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellProfile

/-!
# Bounded simulations of profile changes

A simulation works from every labelling of the source profile reached from the deal up to order.
It bounds the number of macro steps and, for certified transfers, the encoding length of the
record with twin names forgotten.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List Relation MetaMathlibExt BitstringEncoding

variable {i : FreeCellInstance} {P Q U : Profile} {s t : State} {B B' d d' : ℕ}

def Sim (i : FreeCellInstance) (B d : ℕ) (P Q : Profile) : Prop :=
  ∀ s, ReachEq i s → profile s = P →
    ∃ t, ReachEq i t ∧ profile t = Q ∧ RWithin (MacroRel i B) d s t

def PolySim (R : FreeCellInstance → Profile → Profile → Prop) : Prop :=
  ∃ D B : Polynomial ℕ, ∀ i : FreeCellInstance, WellFormed i → ∀ P Q, R i P Q →
    Sim i (B.eval (bitEncode i).length) (D.eval i.1) P Q

theorem Sim.refl : Sim i B d P P := fun s hs es =>
  ⟨s, hs, es, .here ⟨.refl _, .refl _⟩⟩

theorem Sim.trans (h : Sim i B d P Q) (k : Sim i B d' Q U) : Sim i B (d + d') P U := by
  intro s hs es
  obtain ⟨t, ht, et, p⟩ := h s hs es
  obtain ⟨u, hu, eu, q⟩ := k t ht et
  exact ⟨u, hu, eu, p.trans macroRel_equiv q⟩

theorem Sim.mono (h : Sim i B d P Q) (hb : B ≤ B') (hd : d ≤ d') : Sim i B' d' P Q := by
  intro s hs es
  obtain ⟨t, ht, et, l, v, h₁, h₂, h₃, hc, hn⟩ := h s hs es
  refine ⟨t, ht, et, l, v, h₁, h₂, h₃, hc.imp ?_, hn.trans (Nat.succ_le_succ hd)⟩
  rintro x y (hxy | ⟨e, hk, hv, he⟩)
  · exact .inl hxy
  · exact .inr ⟨e, hk, hv, he.trans hb⟩

theorem Sim.iterate {R : Profile → Profile → Prop} (view : Profile → Profile) (f : Profile → ℕ)
    (h : ∀ P Q, R P Q → Sim i B d (view P) (view Q)) (hdec : ∀ P Q, R P Q → f Q < f P)
    (p : ReflTransGen R P Q) : Sim i B (f P * d) (view P) (view Q) := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab _ ih =>
    refine ((h a b hab).trans ih).mono le_rfl ?_
    rw [Nat.add_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (hdec a b hab)

theorem reachEq_rev_step (hs : ReachEq i s) (h : Rev i s t) : ReachEq i t := by
  obtain ⟨v, hv, e⟩ := hs
  obtain ⟨u, eu, hm⟩ := move_equiv e.symm h.1
  exact ⟨u, hv.tail hm, eu.symm⟩

theorem reachEq_profile_bounds (hw : WellFormed i) (hs : ReachEq i s) :
    (∀ p ∈ s.1, p ≠ []) ∧ ∀ x ∈ cardsOf s, x.1 < 4 := by
  obtain ⟨u, hu, e⟩ := hs
  obtain ⟨hc, hn⟩ := reach_keeps hw hu
  refine ⟨fun p hp => hn p (e.1.mem_iff.2 hp), ?_⟩
  have hsub : cardsOf s <+~ i.2.2.2.flatten := (e.1.flatten.append e.2).symm.subperm.trans hc
  exact fun x hx => ((perm_deck_iff.1 hw.2.2).2.2 x (hsub.subset hx)).1

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
