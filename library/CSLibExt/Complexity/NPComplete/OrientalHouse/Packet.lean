/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Fragments
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Ranks

/-!
# Transporting closed walks to the disjoint union

Name the contacts of each fragment by their global keys. No other
marked sides lie on the fragment. Consequently first returns on the
closed fragments are also first returns on the unjoined board.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Fragments

open Orbit

variable {B F K : Type} (D : Fragments B F)

/-- The correspondence between the contacts of one piece and the global stops. -/
structure Packet (D : Fragments B F) (stub : K → B × Fin 4) (turn : K → K) (i : F) where
  Tag : Type
  port : Tag → (D.piece i).White × Fin 4
  key : Tag → K
  free (a) : (D.piece i).exchange (port a) = port a
  place (a) : D.corner i (port a) = stub (key a)
  exactAt (x k) : D.corner i x = stub k → ∃ a, x = port a ∧ k = key a
  cover (x) : ∃ a, ToMark (D.piece i).seams.contour port a x
  next (a) : ∃ b, turn (key a) = key b ∧
    ToMark (D.piece i).seams.contour port b ((D.piece i).seams.contour (port a))

variable {D} {stub : K → B × Fin 4} {turn : K → K}

theorem Packet.lift {i} (P : D.Packet stub turn i) {a x}
    (h : ToMark (D.piece i).seams.contour P.port a x) :
    ToMark D.closed.contour stub (P.key a) (D.corner i x) := by
  induction h with
  | here => rw [P.place]; exact .here
  | @step x away _ ih =>
    refine .step (fun k eq => ?_) ?_
    · obtain ⟨j, e, -⟩ := P.exactAt x k eq
      exact away j e
    rw [D.contour]
    exact ih

theorem wiring (data : ∀ i, D.Packet stub turn i) (forest : ∀ i, (D.piece i).seams.Forest)
    (total : ∀ k, ∃ i a, (data i).key a = k) (inj : Function.Injective stub)
    (s : Seams B) (mate : K → K) (join : ∀ k, s.across (stub k) = stub (mate k))
    (keep : ∀ x, D.across x ≠ x → s.across x = D.across x)
    (rest : ∀ x : B × Fin 4, D.active x.1 → D.active (s.across x).1 → x ∉ Set.range stub →
      s.across x = D.across x) : ContourTransfer.Wiring s D.closed D.active stub mate turn := by
  refine ⟨D.forest forest, inj, ?_, ?_, keep, rest, ?_, ?_⟩
  · intro x hx
    change D.across x = _
    rw [across, dite_eq_right hx]
  · intro k
    refine ⟨?_, ?_, join k⟩ <;> obtain ⟨i, a, rfl⟩ := total k <;> rw [← (data i).place]
    · exact ⟨i, ((data i).port a).1, rfl⟩
    · change D.across _ = _
      rw [D.lift_eq, (data i).free]
  · apply D.cases
    · intro i x _
      obtain ⟨a, path⟩ := (data i).cover x
      exact ⟨_, (data i).lift path⟩
    exact fun _ off hit => (off hit).elim
  intro k
  obtain ⟨i, a, rfl⟩ := total k
  obtain ⟨b, e, path⟩ := (data i).next a
  rw [e, ← (data i).place, D.contour]
  exact (data i).lift path

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Fragments
