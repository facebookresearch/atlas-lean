/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellDiamond
import CSLibExt.Complexity.NPComplete.FreeCellAdmission
import CSLibExt.Complexity.NPComplete.FreeCellCertifiedExchange
import CSLibExt.Complexity.NPComplete.FreeCellProfileBridge

/-!
# Normal forms of FreeCell profiles

Settle cell cards, then erase admissible reservations up to linked reassignment. Erasure decreases
the slot count; its local diamond yields uniqueness up to reassignment. Settlements across a
physical edge agree up to reassignment or differ by one erasure in either direction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open Relation MetaMathlibExt BitstringEncoding

variable {i : FreeCellInstance} {P Q U V : Profile}

def Compact (i : FreeCellInstance) (P Q : Profile) : Prop :=
  ReflTransGen (Reduce i) P Q ∧ ∀ T, ¬Reduce i Q T

def Normal (i : FreeCellInstance) (P Q : Profile) : Prop :=
  ∃ T, Settles i P T ∧ Compact i T Q

private theorem compact_exists (i : FreeCellInstance) (P : Profile) : ∃ Q, Compact i P Q := by
  by_cases ht : ∃ T, Reduce i P T
  · obtain ⟨T, hT⟩ := ht
    obtain ⟨Q, hQ, hn⟩ := compact_exists i T
    exact ⟨Q, .head hT hQ, hn⟩
  · exact ⟨P, .refl, not_exists.1 ht⟩
termination_by P.cols.card
decreasing_by exact hT.dec

theorem Compact.good (h : Compact i P Q) (hp : P.Good i) : Q.Good i := by
  rcases h.1 with _ | ⟨_, hQ⟩
  · exact hp
  · exact hQ.target

theorem compact_unique {P Q U V : Profile} (hp : P.Good i) (hq : Q.Good i) (e : Same i P Q)
    (h : Compact i P U) (g : Compact i Q V) : Same i U V := by
  rcases h.1.cases_head with rfl | ⟨X, hx, px⟩ <;>
    rcases g.1.cases_head with rfl | ⟨Y, hy, py⟩
  · exact e
  · exact absurd (hy.transport hp e) (h.2 Y)
  · exact absurd (hx.transport hq e.symm) (g.2 X)
  have cx : Compact i X U := ⟨px, h.2⟩
  have cy : Compact i Y V := ⟨py, g.2⟩
  have hy' := hy.transport hp e
  rcases reduce_diamond hx hy' with exy | ⟨A, B, xa, yb, eab⟩
  · exact compact_unique hx.target hy.target exy cx cy
  obtain ⟨W, cw⟩ := compact_exists i A
  obtain ⟨Z, cz⟩ := compact_exists i B
  have uw := compact_unique hx.target hx.target .refl cx ⟨.head xa cw.1, cw.2⟩
  have wz := compact_unique xa.target yb.target eab cw cz
  have zv := compact_unique hy.target hy.target .refl ⟨.head yb cz.1, cz.2⟩ cy
  exact uw.trans (wz.trans zv)
termination_by P.cols.card
decreasing_by all_goals first | exact hx.dec | exact hy'.dec | exact lt_trans xa.dec hx.dec

theorem normal_exists (h : P.Physical i) : ∃ Q, Normal i P Q := by
  obtain ⟨T, hT⟩ := settle_exists h
  obtain ⟨Q, hQ⟩ := compact_exists i T
  exact ⟨Q, T, hT, hQ⟩

theorem Normal.good (h : Normal i P Q) : Q.Good i := by
  obtain ⟨T, hT, hQ⟩ := h
  exact hQ.good (hT.2.2.1.good hT.2.2.2)

private theorem normal_step (h : PhysStep i P Q) (hP : Normal i P U) (hQ : Normal i Q V) :
    Same i U V := by
  obtain ⟨X, hx, hu⟩ := hP
  obtain ⟨Y, hy, hv⟩ := hQ
  have x := hx.2.2.1.good hx.2.2.2
  have y := hy.2.2.1.good hy.2.2.2
  rcases settle_step h hx hy with eq | r | r
  · exact compact_unique x y eq hu hv
  · exact compact_unique x x .refl hu ⟨.head r hv.1, hv.2⟩
  · exact compact_unique y y .refl ⟨.head r hu.1, hu.2⟩ hv

theorem normal_reach (h : ReflTransGen (PhysStep i) P Q) (hP : Normal i P U)
    (hQ : Normal i Q V) : Same i U V := by
  induction h generalizing V with
  | refl =>
    obtain ⟨X, hx, hu⟩ := hP
    obtain ⟨Y, hy, hv⟩ := hQ
    exact compact_unique (hx.2.2.1.good hx.2.2.2) (hy.2.2.1.good hy.2.2.2)
      (settle_same hx hy) hu hv
  | tail _ he ih =>
    obtain ⟨Z, hz⟩ := normal_exists he.1
    exact (ih hz).trans (normal_step he hz hQ)

private theorem feed_sim : PolySim (fun i P Q => ∃ U V, Feed i U V ∧ P = U.live ∧ Q = V.live) := by
  refine ⟨1, 0, ?_⟩
  rintro i hw _ _ ⟨P, Q, hf, rfl, rfl⟩ s hs he
  have hp : PhysStep i P Q := by
    cases hf with
    | step T K a x h h₁ h₂ => exact ⟨h₁, h₂, .inl (.cell T K a x h)⟩
  obtain ⟨t, ht, et, hm⟩ := phys_lift hw hs hp he
  refine ⟨t, ht, et, ?_⟩
  rw [Polynomial.eval_one]
  rcases hm with rfl | hm
  · exact .here ⟨.refl _, .refl _⟩
  · exact .single (.inl hm)

private theorem reduce_sim : PolySim (OnReal Reduce) := by
  obtain ⟨D, B, hd⟩ := same_sim exchange_sim
  obtain ⟨E, C, he⟩ := admit_sim bank_sim exchange_sim
  refine ⟨D + E, B + C, ?_⟩
  rintro i hw _ _ ⟨P, Q, ⟨hp, T, hT, ht⟩, rfl, rfl⟩
  have h₁ := hd i hw _ _ ⟨P, T, ⟨hp, ht.2.1, hT⟩, rfl, rfl⟩
  have h₂ := he i hw _ _ ⟨T, Q, .inr ht, rfl, rfl⟩
  rw [Polynomial.eval_add, Polynomial.eval_add]
  exact (h₁.mono (Nat.le_add_right _ _) le_rfl).trans (h₂.mono (Nat.le_add_left _ _) le_rfl)

theorem normal_sim : PolySim (fun i P Q => ∃ U V, Normal i U V ∧ P = U.live ∧ Q = V.real i) := by
  obtain ⟨D, B, hd⟩ := feed_sim
  obtain ⟨E, C, he⟩ := bank_sim
  obtain ⟨F, G, hf⟩ := reduce_sim
  refine ⟨4 * Polynomial.X * D + E + 4 * Polynomial.X * F, B + C + G, ?_⟩
  rintro i hw _ _ ⟨P, Q, ⟨T, hT, hQ⟩, rfl, rfl⟩
  have h₁ := Sim.iterate (i := i) (B := B.eval (bitEncode i).length) (d := D.eval i.1)
    (R := Feed i) Profile.live (fun P => P.stock.card)
    (fun U V h => hd i hw _ _ ⟨U, V, h, rfl, rfl⟩) (fun _ _ h => h.dec) hT.2.1
  have hgood := hT.2.2.1.good hT.2.2.2
  have h₂ := he i hw _ _ ⟨T, hgood, hT.2.2.1.bank, good_bank hgood⟩
  have h₃ := Sim.iterate (i := i) (B := G.eval (bitEncode i).length) (d := F.eval i.1)
    (R := Reduce i) (fun P => P.real i) (fun P => P.cols.card)
    (fun U V h => hf i hw _ _ ⟨U, V, h, rfl, rfl⟩) (fun _ _ h => h.dec) hQ.1
  have hp : P.stock.card ≤ 4 * i.1 := hT.1.2.trans (min_le_right _ _)
  have ht : T.cols.card ≤ 4 * i.1 := hgood.1.1.trans (min_le_right _ _)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  refine Sim.trans (Sim.trans (h₁.mono ?_ (Nat.mul_le_mul_right _ hp)) (h₂.mono ?_ le_rfl))
    (h₃.mono ?_ (Nat.mul_le_mul_right _ ht)) <;> omega

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
