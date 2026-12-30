/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Clues
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Incidence

/-!
# Composing the local checks on a switch drawing

Each side of a seed has a different rule for the direction of travel. Check
one step at each ordinary cell and continuity of its wire type. A type may
change at a seed or the cut only with a turn. The stripe lemma then gives
the hypotheses for propagation along the entire wire.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

namespace Net.Ports

variable {A B : Type} [DecidableEq A] {N : Net A} {i : OrientalHouseInstance}

/-- The tag extracted from the painted label of a cell. -/
def role (x : Cell i) := (entry i x).1 % 8

/-- Local continuity and boundary conditions on the reference drawing. -/
structure Routing (P : N.Ports i B) : Prop where
  cut : MovesInDirection P.start (P.base P.start) (entry i P.start).2
  blank : (entry i P.finish).2 = 0
  sender (j) : role (P.base (P.edges.send j)) = 0
  before (x) : role x = 0 → MovesInDirection (P.base.symm x) x (entry i x).2 ∧
    (role (P.base x) = 0 ∨ (∃ q : Site P, P.base x = q.t.f) ∧
      ¬ MovesInDirection x (P.base x) (entry i x).2)
  after (x) : role x = 1 → MovesInDirection x (P.base x) (entry i x).2 ∧
    (role (P.base.symm x) = 1 ∨
      (P.base.symm x = P.start ∨ ∃ q : Site P, P.base.symm x = q.t.g) ∧
      ¬ MovesInDirection (P.base.symm x) x (entry i x).2)
  cover (x) : P.Fixed x → (∀ j, x ≠ P.edges.send j) → x ≠ P.start → x ≠ P.finish →
    role x = 0 ∨ role x = 1 ∨ ∃ q : Site P, q.Contains x
  digits (j) : role (P.edges.send j) = 6 ∧ role (P.edges.recv j) = 6

/-- Convert the local direction and continuation tests to the two propagation
relations and all the edge obligations of the wire proof. -/
def Routing.wires {P : N.Ports i B} (h : P.Routing) (wf : WellFormed i) (ink : Striped i) :
    Wires P where
  wf := wf
  cut := h.cut
  blank := h.blank
  pre l := l % 8 = 0
  post l := l % 8 = 1
  stopIn j := by change role (P.edges.send j) ≠ 0; rw [(h.digits j).1]; decide
  stopOut j := by change role (P.edges.recv j) ≠ 1; rw [(h.digits j).2]; decide
  cells := h.cover
  before := by
    intro x hx
    obtain ⟨m, e | ⟨e, turn⟩⟩ := h.before x hx
    · have next := (h.before _ e).1
      rw [Equiv.symm_apply_apply] at next
      exact ⟨ink.before hx m (.inl ⟨e, next⟩), .inl e⟩
    · exact ⟨ink.before hx m (.inr turn), .inr e⟩
  after := by
    intro x hx
    obtain ⟨m, e | ⟨e, turn⟩⟩ := h.after x hx
    · have prev := (h.after _ e).1
      rw [Equiv.apply_symm_apply] at prev
      exact ⟨ink.after hx m (.inl ⟨e, prev⟩), .inl e⟩
    · exact ⟨ink.after hx m (.inr turn), .inr e⟩
  edges := by
    intro x hx hn
    by_cases e : x = P.start
    · exact .inl e
    by_cases send : ∃ j, x = P.edges.send j
    · obtain ⟨j, rfl⟩ := send
      exact .inr (.inl (h.sender j))
    rcases h.cover x hx (fun j eq => send ⟨j, eq⟩) e hn with pre | post | ⟨q, site⟩
    · rcases (h.before _ pre).2 with a | ⟨⟨q, eq⟩, -⟩
      · exact .inr (.inl a)
      · exact .inr (.inr (.inr ⟨q, .inl eq⟩))
    · exact .inr (.inr (.inl post))
    · exact .inr (.inr (.inr ⟨q, .inr site⟩))

end Net.Ports

namespace Crossing

/-- A physical coloring of each layer, identifying the values at the
seam between each two consecutive layers. -/
def Stack : List (ℕ × Option Logic.Op) → List Bool → List Bool → Prop
  | [], u, v => u = v
  | z :: zs, u, v => ∃ t, Physical z.1 z.2 u t ∧ Stack zs t v

/-- Colorings on the actual 32 drawn layers implement the ordered crossing
relation, including its inactive literal case. -/
theorem stack_run (mask : Option Bool) (w a e b : Bool) :
    Stack (layers mask) [w, a] [b, e] ↔ Logic.run mask w a = some [b, e] := by
  rw [← layers_iff]
  have eq (zs : List (ℕ × Option Logic.Op)) (h : ∀ z ∈ zs, legal z.1 z.2 = true)
      (x y : List Bool) : Stack zs x y ↔ Across zs x y := by
    induction zs generalizing x with
    | nil => rfl
    | cons z zs ih =>
      rw [List.forall_mem_cons] at h
      simp only [Stack, Across, physical_iff h.1, ih h.2]
  exact eq _ (layers_ok mask).2.2.2.1 _ _

end Crossing

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
