/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.Splicing

/-!
# Imposing two relations by varying the last turn

For each desired letter use ordinary changes of translate until the last
one in a cycle. There use the desired letter preceded by an ordinary element.
The normal closure theorem then applies to the two resulting lines.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ.Model

variable {V G : Type*} [Group G] [MulAction G V] {T : Tree V} {L : ℤ}
    {D : Model T G L} {t u : G} {H : Subgroup G}

private theorem one_relation (hm : D.move ∈ H) (ht : t ∈ H) (hb : D.Break t)
    (hu : u ∈ H) (z : G) (hz : D.Break (u * z)) (e : Bool) :
    ∃ A : CodedLine T G L e, ∃ h ∈ H, A.gen = h * z := by
  obtain ⟨s⟩ := Spacing.exists_of_pos D.rigid.pos e
  let P : D.Pattern e := {
    gap := s
    turn := fun i => if i % 64 = 63 then u * z else t
    valid := fun i => by split <;> assumption
    repeat_turn := fun i => by rw [show (i + 64) % 64 = i % 64 by omega] }
  obtain ⟨F⟩ := P.frame_exists
  have hf (n : ℕ) (hn : n ≤ 63) : F.g n ∈ H := by
    induction n with
    | zero => simp [F.zero]
    | succ n ih =>
      have ht' : P.turn n = t := ite_eq_right (by omega)
      rw [Int.natCast_succ, F.step, Pattern.inc, ht']
      exact H.mul_mem (ih (by omega)) (H.mul_mem (H.zpow_mem hm _) ht)
  have h63 : F.g 63 ∈ H := hf 63 le_rfl
  refine ⟨F.coded, F.g 63 * (D.move ^ copies e 63 * u),
    H.mul_mem h63 (H.mul_mem (H.zpow_mem hm _) hu), ?_⟩
  change F.g (63 + 1) = _
  have hlast : P.turn 63 = u * z := by simp [P]
  rw [F.step, Pattern.inc, hlast, mul_assoc, mul_assoc]

/-- Suppose the ordinary subgroup contains the period translation and a change
making a break. Each of two letters also makes a break after multiplication on the
left by a fixed ordinary element. Then a normal subgroup without nonidentity
bounded elements contains each letter preceded by some ordinary element. -/
theorem relations (hm : D.move ∈ H) (ht : t ∈ H) (hb : D.Break t) (hu : u ∈ H)
    (z : Bool → G) (hz : ∀ e, D.Break (u * z e)) :
    ∃ N : Subgroup G, N.Normal ∧ (∀ g ∈ N, T.Bounded g → g = 1) ∧
      ∀ e, ∃ h ∈ H, h * z e ∈ N := by
  choose A h hh he using fun e => one_relation hm ht hb hu (z e) (hz e) e
  let B := CodedLine.axes D.iso A
  refine ⟨B.rotations.subgroup, inferInstance,
    fun _ h => B.rotations.eq_one_of_bounded h, fun e => ⟨h e, hh e, ?_⟩⟩
  rw [← he e]
  exact B.gen_mem e

end MathlibExt.GroupTheory.AmalgamSQ.Model
