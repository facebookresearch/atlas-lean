/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Keys
import Mathlib.Tactic.FinCases

/-!
# The physical sides of the named stops

Read the contact on each closed piece and place it in the drawing. The
resulting map is injective, and the first contact reached after each stop
is the one specified by the closed step on its key.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Tile Block PortTags Connectors ExteriorTransfer Orbit

variable (P : Plan) (bond : Point → Point → Prop)

/-- Direction toward the gate in the unrotated spacer. -/
noncomputable def axis (z : P.Space) := dir P z.1 - (P.form (.inr z)).turn

noncomputable def contact : ∀ u, P.Label (.inr u) → Point
  | .inl ⟨false, _⟩, t => signalPoint _ t
  | .inl ⟨true, _⟩, t => gatePoint _ t
  | .inr z, t => straightPoint (P.axis z) t

theorem tab (u) : Table (pairs (P.form u).shape (P.mode u)) (P.contact u)
    (P.successor (.inr u)) := by
  rcases u with ⟨(_ | _), v⟩ | ⟨a, i⟩
  · exact signalTable _
  · exact gateTable _
  apply straightTable
  simp only [axis, form]
  generalize dir P a = d
  fin_cases d <;> decide

abbrev At (u : P.Face) := {p : Point // p ∈ (pairs (P.form u).shape (P.mode u)).map Prod.fst}

noncomputable def pick (u) (j : P.Label (.inr u)) : P.At u :=
  ⟨P.contact u j, List.mem_map.mpr ⟨_, (P.tab u).2.2 j, rfl⟩⟩

noncomputable def tipAt (u) := (ExteriorTransfer.closed (P.form u).shape (P.mode u)).2.choose

/-- Contact of a local label before placing the fragment. -/
noncomputable def localStop : ∀ i, P.Label i → (P.fragment i).White × Fin 4
  | .inl h, t => Core.stop (P.span_bounds h).2 (P.slit h) t
  | .inr u, t => P.tipAt u (P.pick u t)

theorem location (u t) :
    (P.localStop (.inr u) t).1.val = P.contact u t ∧
    (P.localStop (.inr u) t).2 = portSide (P.contact u t) ∧
    (P.exterior u).exchange (P.localStop (.inr u) t) = P.localStop (.inr u) t :=
  (ExteriorTransfer.closed (P.form u).shape (P.mode u)).2.choose_spec.1 (P.pick u t)

theorem local_inj (i) : Function.Injective (P.localStop i) := by
  rcases i with h | u
  · exact Core.stop_injective _ _ (P.span_bounds h).1
  intro a b e
  apply (P.tab u).1
  rw [← (P.location u a).1, ← (P.location u b).1, e]

theorem free (i t) : (P.fragment i).exchange (P.localStop i t) = P.localStop i t := by
  rcases i with h | u
  · rcases t with ⟨j, _ | _⟩
    · apply Sewing.fixed
      intro used
      have bad : Core.White (P.span h) (Core.track j 1 + delta (face j + 2)) := used.1
      apply bad.2
      rw [(Core.ends (P.span_bounds h).2 j).2.1]
      unfold Core.column face
      split_ifs <;> simp [delta] <;> omega
    · apply Sewing.fixed
      intro used
      have bad : Core.Inside (P.span h) (Core.track j (Core.length j) + delta 0) := used.1.1
      rw [(Core.ends (P.span_bounds h).2 j).2.2] at bad
      simp [Core.Inside, delta] at bad
  exact (P.location u t).2.2

private theorem relabel {X J K : Type} {f : X → X} {p : K → X} {a : J → K}
    {t x} (e : ToMark f p (a t) x) : ToMark f (p ∘ a) t x := by
  generalize he : a t = k at e
  induction e with
  | here => rw [← he]; exact .here
  | step away _ ih => exact .step (fun j => away (a j)) ih

theorem routes (i) :
    (∀ x, ∃ t, ToMark (P.fragment i).seams.contour (P.localStop i) t x) ∧
    ∀ t, ToMark (P.fragment i).seams.contour (P.localStop i) (P.successor i t)
      ((P.fragment i).seams.contour (P.localStop i t)) := by
  rcases i with h | u
  · obtain ⟨lo, hi⟩ := P.span_bounds h
    exact ⟨Core.cover hi _ lo, fun t => Core.first_return hi _ lo t.1 t.2⟩
  obtain ⟨-, cover, next⟩ := (ExteriorTransfer.closed (P.form u).shape (P.mode u)).2.choose_spec
  constructor
  · intro x
    obtain ⟨a, path⟩ := cover x
    obtain ⟨t, e⟩ := (P.tab u).2.1 a.val a.property
    have eq : P.pick u t = a := Subtype.ext e
    rw [← eq] at path
    exact ⟨t, relabel (a := P.pick u) path⟩
  intro t
  exact relabel (a := P.pick u) (next (P.pick u t) (P.pick u _) ((P.tab u).2.2 t))

noncomputable def socket (s : P.Stop) := (P.parts bond).corner s.1 (P.localStop s.1 s.2)
noncomputable def lookup := Equiv.ofBijective P.key P.key_bijective

/-- The side in global block coordinates belonging to a named port. -/
noncomputable def stub (k : P.Jack) := P.socket bond (P.lookup.symm k)

theorem stub_key (i t) : P.stub bond (P.key ⟨i, t⟩) =
    (P.parts bond).corner i (P.localStop i t) :=
  congrArg (P.socket bond) (P.lookup.symm_apply_apply ⟨i, t⟩)

theorem stub_injective : Function.Injective (P.stub bond) := by
  intro x y e
  obtain ⟨⟨i, a⟩, rfl⟩ := P.key_bijective.2 x
  obtain ⟨⟨j, b⟩, rfl⟩ := P.key_bijective.2 y
  rw [P.stub_key, P.stub_key] at e
  have same := (P.parts bond).apart (P.localStop i a).1 (P.localStop j b).1 (congrArg Prod.fst e)
  subst j
  rw [P.local_inj i ((P.parts bond).corner_inj i e)]

/-- First-return data in the global coordinates. -/
noncomputable def packet (i) : (P.parts bond).Packet (P.stub bond) P.turn i where
  Tag := P.Label i
  port := P.localStop i
  key t := P.key ⟨i, t⟩
  free := P.free i
  place t := (P.stub_key bond i t).symm
  exactAt x k e := by
    obtain ⟨⟨j, b⟩, rfl⟩ := P.key_bijective.2 k
    rw [P.stub_key] at e
    have same := (P.parts bond).apart x.1 (P.localStop j b).1 (congrArg Prod.fst e)
    subst j
    exact ⟨b, (P.parts bond).corner_inj i e, rfl⟩
  cover := (P.routes i).1
  next t := ⟨_, P.successor_key i t, (P.routes i).2 t⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan
