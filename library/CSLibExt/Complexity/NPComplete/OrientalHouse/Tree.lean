/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Seams

/-!
# Forests in a switch rectangle

At widths one through six, orient the bonds towards the northern outlets.
The two blocks of a seed enter the trunk at row −20. The cut, when
present, is a single leaf. A guide gives the remaining white blocks
off the tracks a parent of strictly smaller rank.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Block

/-- The seam system is a forest if each block has at most one outgoing bond
and the cost decreases along every bond. -/
theorem Block.Sewing.forest (S : Sewing) (cost : Point → ℕ)
    (single : ∀ p q r, S.bond p q → S.bond p r → q = r)
    (down : ∀ p q, S.bond p q → cost q < cost p) : S.seams.Forest := by
  classical
  let parent (b : S.White) := Classical.epsilon (fun d => S.bond b.val (b.val + delta d))
  refine ⟨fun b => cost b.val, parent, fun b d ne used => ?_⟩
  by_cases h : S.Used b d
  · change cost b.val < cost (S.exchange (b, d)).1.val
    rw [S.cross h]
    rcases h.2 with step | back
    · have a : S.bond b.val (b.val + delta (parent b)) :=
        Classical.epsilon_spec (p := fun j => S.bond b.val (b.val + delta j)) ⟨d, step⟩
      have eq := add_left_cancel (single _ _ _ step a)
      exact (ne ((by decide : ∀ x y : Fin 4, delta x = delta y → x = y) _ _ eq)).elim
    exact down _ _ back
  exact (used (S.fixed h)).elim

namespace Core

variable {w : ℕ} {cut : Bool} {p q r : Point}

/-- The rectangle apart from the switch itself. -/
def White (w : ℕ) (p : Point) :=
  Inside w p ∧ ¬ (p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 < w)

/-- The second seed block returns to the first; the first and the optional
cut leaf point east, to the trunk. -/
def spurParent (p : Point) : Point :=
  if p.2 = -21 then (p.1, -20) else (p.1 + 1, p.2)

/-- Bonds inside one core. No bond starts at the topmost track block. -/
inductive Parent (w : ℕ) (cut : Bool) : Point → Point → Prop
  | path (s : Fin (2 * w)) (k : ℤ) : 1 ≤ k → k < length s →
      Parent w cut (track s k) (track s (k + 1))
  | spur (s : Fin (2 * w)) (p : Point) : Spur s cut p → Parent w cut p (spurParent p)
  | blank (p : Point) : Inside w p → ¬Reserved w cut p → ¬OnTrack w p →
      Parent w cut p (guide w p)

/-- The matching for the white blocks in the switch rectangle. -/
def sewing (w : ℕ) (cut : Bool) : Sewing := ⟨White w, Parent w cut⟩

/-- Track blocks count steps to the rim. Spurs come after all track blocks,
then the remaining filler is ordered by the guide rank. -/
noncomputable def cost (w : ℕ) (cut : Bool) (p : Point) : ℕ := by
  classical
  exact if h : OnTrack w p then (length h.choose - h.choose_spec.choose).toNat
    else if Reserved w cut p then (if p.2 = -21 then 201 else 200) else 202 + rank w p

variable (hw : 1 ≤ w) (upper : w ≤ 6)

include upper in
theorem cost_track (s : Fin (2 * w)) (k : ℤ) (hk : 1 ≤ k) (hl : k ≤ length s) :
    cost w cut (track s k) = (length s - k).toNat ∧ cost w cut (track s k) < 200 := by
  have on : OnTrack w (track s k) := ⟨s, k, hk, hl, rfl⟩
  obtain ⟨lt, -, pos⟩ := on.choose_spec.choose_spec
  obtain ⟨hs, he⟩ := separated upper lt hk pos
  rw [cost, dite_eq_left on, he, hs]
  refine ⟨rfl, ?_⟩
  simp only [length, bend, elbow, height, outlet, column]
  split_ifs <;> omega

include upper in
theorem cost_spur {s : Fin (2 * w)} (h : Spur s cut p) :
    White w p ∧ cost w cut p = (if p.2 = -21 then 201 else 200) := by
  have hr : Reserved w cut p := .inr ⟨s, h⟩
  have off : ¬ OnTrack w p := fun a => (clear upper a cut).2 hr
  refine ⟨⟨(spur upper h).1, fun e => ?_⟩, by rw [cost, dite_eq_right off, ite_eq_left hr]⟩
  have := h.2
  omega

include upper in
theorem parent_single (a : Parent w cut p q) (b : Parent w cut p r) : q = r := by
  generalize he : p = t at b
  cases a with
  | path s k hk hl =>
    have on : OnTrack w (track s k) := ⟨s, k, hk, hl.le, rfl⟩
    cases b with
    | path u i hi _ =>
      obtain ⟨rfl, rfl⟩ := separated upper hk hi he
      rfl
    | spur u p hp => exact ((clear upper on cut).2 (.inr ⟨u, he.symm ▸ hp⟩)).elim
    | blank p _ _ off => exact (off (he ▸ on)).elim
  | spur s p h =>
    have hr : Reserved w cut t := he ▸ (show Reserved w cut p from .inr ⟨s, h⟩)
    cases b with
    | path u k hk hl => exact ((clear upper ⟨u, k, hk, hl.le, rfl⟩ cut).2 hr).elim
    | spur => exact congrArg spurParent he
    | blank _ _ h' _ => exact (h' hr).elim
  | blank p _ free off =>
    cases b with
    | path u k hk hl => exact (off (he.symm ▸ (show OnTrack w _ from ⟨u, k, hk, hl.le, rfl⟩))).elim
    | spur u _ hp => exact (free (.inr ⟨u, he.symm ▸ hp⟩)).elim
    | blank => exact congrArg (guide w) he

include hw upper in
theorem parent_step (h : Parent w cut p q) : White w p ∧ White w q ∧ Neighbor p q ∧
    cost w cut q < cost w cut p := by
  have white (x : Point) (h : OnTrack w x) : White w x :=
    ⟨(clear upper h cut).1, fun e => (clear upper h cut).2 (.inl e)⟩
  cases h with
  | path s k hk hl =>
    refine ⟨white _ ⟨s, k, hk, hl.le, rfl⟩, white _ ⟨s, k + 1, by omega, hl, rfl⟩,
      unit_step upper s k, ?_⟩
    rw [(cost_track upper s k hk hl.le).1, (cost_track upper s (k + 1) (by omega) hl).1]
    omega
  | spur s p hp =>
    obtain ⟨a, b⟩ := cost_spur upper hp
    refine ⟨a, ?_⟩
    rw [b, spurParent]
    split
    · next e =>
      have sp : Spur s cut (p.1, -20) := ⟨hp.1, .inl rfl⟩
      exact ⟨(cost_spur upper sp).1, by simp [Neighbor, e], by simp [(cost_spur upper sp).2]⟩
    obtain ⟨k, hk, hl, eq⟩ := (spur upper hp).2.2
    refine ⟨white _ ⟨s, k, hk, hl, eq⟩, by simp [Neighbor], ?_⟩
    rw [← eq]
    exact (cost_track upper s k hk hl).2
  | blank p hp free off =>
    obtain ⟨near, inside, hn, lt⟩ := filler hw upper hp off cut
    refine ⟨⟨hp, fun e => free (.inl e)⟩, ⟨inside, fun e => hn (.inl e)⟩, near, ?_⟩
    conv => rhs; rw [cost, dite_eq_right off, ite_eq_right free]
    by_cases h : OnTrack w (guide w p)
    · obtain ⟨s, k, hk, hl, eq⟩ := h
      rw [← eq]
      exact ((cost_track upper s k hk hl).2).trans (by omega)
    rw [cost, dite_eq_right h, ite_eq_right hn]
    omega

include hw upper in
theorem core_forest (cut : Bool) : (sewing w cut).seams.Forest := by
  apply Sewing.forest _ (cost w cut)
  · exact fun _ _ _ => parent_single upper
  · exact fun _ _ h => (parent_step hw upper h).2.2.2

include upper in
theorem outlet_or_parent (h : White w p) (cut : Bool) :
    (∃ s : Fin (2 * w), p = (outlet s, -29)) ∨ ∃ q, Parent w cut p q := by
  by_cases on : OnTrack w p
  · obtain ⟨s, k, hk, hl, rfl⟩ := on
    rcases hl.eq_or_lt with rfl | lt
    · exact .inl ⟨s, (ends upper s).2.2⟩
    exact .inr ⟨_, .path s k hk lt⟩
  right
  by_cases reserved : Reserved w cut p
  · obtain ⟨s, hs⟩ := reserved.resolve_left h.2
    exact ⟨_, .spur s _ hs⟩
  exact ⟨_, .blank p h.1 reserved on⟩

end Core

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
