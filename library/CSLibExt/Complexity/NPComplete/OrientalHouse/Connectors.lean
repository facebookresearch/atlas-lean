/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Canvas

/-!
# Tile addresses along a connection

Number the seams from signal to gate, reversing the offsets on a link whose
first node is a gate. The open interval between its two nodes consists of
exactly the straight spacers of the link.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse
open Net Block

namespace Connectors
variable (P : Plan)

/-- Offset of one of the two nodes of the link named by the gate arm. -/
noncomputable def off (a : P.drawing.circuit.expand.Arm) (b : Bool) : ℕ :=
  let e := a.val.1.1
  (P.drawing.circuit.wire e).pos e.val.pitch (a.val.1.2.val + b.toNat)

/-- Number of tile seams along the link. -/
noncomputable def len (a : P.drawing.circuit.expand.Arm) := off P a true - off P a false

/-- Tile number k from the signal, before any rotation of its contents. -/
noncomputable def tile (a : P.drawing.circuit.expand.Arm) (k : ℕ) : Point :=
  a.val.1.1.val.locate (if a.val.2 then off P a false + k else off P a true - k)

/-- Direction of travel towards the gate. -/
noncomputable def dir (a : P.drawing.circuit.expand.Arm) :=
  P.drawing.facing (P.drawing.endOf false a)

/-- Every link has the specified endpoints, orientation, unit steps and bounds. -/
theorem geometry (a : P.drawing.circuit.expand.Arm) :
    0 < len P a ∧ tile P a 0 = P.drawing.site (P.drawing.endOf false a) ∧
    tile P a (len P a) = P.drawing.site (P.drawing.endOf true a) ∧
    P.drawing.facing (P.drawing.endOf true a) = dir P a + 2 ∧
    (∀ k, k < len P a → tile P a (k + 1) = tile P a k + delta (dir P a)) ∧
    ∀ k, k ≤ len P a → P.OnBoard (tile P a k) := by
  let e := a.val.1.1
  have bounds : off P a false < off P a true ∧ off P a true ≤ e.val.pitch :=
    P.drawing.bounds e _ a.val.1.2.isLt
  have forward (r : Tile.Run) (hr : r.axial) (d : Fin 4) (hd : d.val = Tile.heading r.a r.b)
      (n : ℕ) : r.locate (n + 1) = r.locate n + delta d := by
    have step : ∀ t : Fin 4, delta t = if t.val = 0 then (0, -1) else
        if t.val = 1 then (1, 0) else if t.val = 2 then (0, 1) else (-1, 0) := by decide
    simp [Tile.Run.axial] at hr
    rw [step, hd]
    simp only [Tile.heading, Tile.Run.locate]
    split_ifs <;> first | contradiction | omega |
      apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> omega
  have step := forward e.val (Plan.axial e) (P.drawing.side (e, false)) rfl
  unfold tile len
  rw [show dir P a = P.drawing.side (e, !a.val.2) from rfl]
  refine ⟨Nat.sub_pos_of_lt bounds.1, ?_, ?_, ?_, ?_, ?_⟩
  · change e.val.locate _ = e.val.locate (off P a (!a.val.2))
    cases a.val.2 <;> rfl
  · change e.val.locate _ = e.val.locate (off P a a.val.2)
    cases a.val.2 <;> apply congrArg e.val.locate <;> simp <;> omega
  · change P.drawing.side (e, a.val.2) = _
    cases a.val.2
    · change P.drawing.side (e, false) = P.drawing.side (e, true) + 2
      rw [P.drawing.opposite, show ∀ d : Fin 4, d + 2 + 2 = d by decide]
    exact P.drawing.opposite e
  · intro k hk
    cases a.val.2
    · change e.val.locate (off P a true - (k + 1)) =
        e.val.locate (off P a true - k) + delta (P.drawing.side (e, true))
      have back := step (off P a true - (k + 1))
      rw [show off P a true - (k + 1) + 1 = off P a true - k by omega] at back
      rw [back, P.drawing.opposite, show ∀ d : Fin 4, delta (d + 2) = -delta d by decide,
        add_neg_cancel_right]
    exact step (off P a false + k)
  intro k hk
  apply P.on_run e
  apply Tile.Run.inside (Plan.axial e)
  split <;> omega

private theorem gap (a : P.drawing.circuit.expand.Arm) (k : ℕ) (lo : 0 < k) (hi : k < len P a) :
    P.GapAt (tile P a k) a.val.1.1 a.val.1.2.val
      (if a.val.2 then off P a false + k else off P a true - k) := by
  unfold len at hi
  refine ⟨⟨a.val.1.2.isLt, ?_⟩, rfl⟩
  change off P a false < _ ∧ _ < off P a true
  split <;> omega

/-- Interior tiles have a unique address and are disjoint from the node tiles. -/
theorem unique (a : P.drawing.circuit.expand.Arm) (k : ℕ) (lo : 0 < k) (hi : k < len P a) :
    (∀ x, P.drawing.site x ≠ tile P a k) ∧
    ∀ b j, 0 < j → j < len P b → tile P a k = tile P b j → a = b ∧ k = j := by
  have ha := gap P a k lo hi
  refine ⟨P.gap_free ha, ?_⟩
  intro b j low high eq
  have hb := gap P b j low high
  rw [← eq] at hb
  obtain ⟨he, hn, ht⟩ := P.gap_unique ha hb
  have same : a.val.1 = b.val.1 :=
    Sigma.ext he ((Fin.heq_ext_iff (congrArg (fun e => (P.drawing.circuit.wire e).count) he)).2 hn)
  have recover (x : P.drawing.circuit.expand.Arm) :
      P.drawing.circuit.expand.arm (x.val.1, false) = x := by
    refine Eq.trans ?_ (P.drawing.circuit.expand.arm_val x)
    rcases x with ⟨⟨u, _ | _⟩, _⟩
    · rfl
    exact P.drawing.circuit.expand.arm_mate (u, true)
  have ab : a = b := by rw [← recover a, same, recover]
  subst b
  refine ⟨rfl, ?_⟩
  unfold len at hi high
  split at ht <;> omega

/-- The interior addresses are precisely the straight spacer positions with the indicated axis. -/
theorem spacers (p : Point) (v : Bool) :
    (∃ e : P.Edge, ∃ j k, P.GapAt p e j k ∧ (e.val.a.1 == e.val.b.1) = v) ↔
    ∃ a k, 0 < k ∧ k < len P a ∧ tile P a k = p ∧
      decide (dir P a = 0 ∨ dir P a = 2) = v := by
  have axis (a : P.drawing.circuit.expand.Arm) :
      decide (dir P a = 0 ∨ dir P a = 2) = (a.val.1.1.val.a.1 == a.val.1.1.val.b.1) := by
    have h := Plan.axial a.val.1.1
    have hd : (dir P a).val = a.val.1.1.val.direction (!a.val.2) := by
      change (P.drawing.side (a.val.1.1, !a.val.2)).val = _
      cases a.val.2 <;> rfl
    simp [Tile.Run.axial] at h
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    simp only [Fin.ext_iff, hd, Tile.Run.direction, Tile.heading]
    split_ifs <;> omega
  constructor
  · rintro ⟨e, j, t, ⟨⟨hj, lt, gt⟩, rfl⟩, hv⟩
    let a := P.drawing.circuit.expand.arm (⟨e, ⟨j, hj⟩⟩, false)
    have idx : a.val.1 = ⟨e, ⟨j, hj⟩⟩ := by unfold a Network.arm; split <;> rfl
    have l : off P a false < t := by unfold off; rw [idx]; exact lt
    have u : t < off P a true := by unfold off; rw [idx]; exact gt
    let k := if a.val.2 then t - off P a false else off P a true - t
    refine ⟨a, k, ?_, ?_, ?_, ?_⟩
    · unfold k; split <;> omega
    · unfold k len; split <;> omega
    · unfold tile k
      rw [idx]
      apply congrArg e.val.locate
      split <;> omega
    rw [axis, idx]
    exact hv
  rintro ⟨a, k, lo, hi, rfl, hv⟩
  exact ⟨_, _, _, gap P a k lo hi, (axis a).symm.trans hv⟩

end Connectors
end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
