/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Binary

/-!
# Expanding a signed drawing to the switch network

Each intermediate node has two ports. Traversing the chain shows that the
expanded graph stays connected, and that the only possible signal values are
those obtained by complementing at its binary constraints. The two endpoint
neighborhoods are disjoint, so a signal faces at most one nonbinary constraint.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Signed

open Equiv Perm

variable {E : Type} (G : Signed E)

theorem turns (x : G.Port) : G.kind (G.turn x) = G.kind x ∧
    (G.turn x = x ∨ G.turn (G.turn x) = x ∨ G.turn (G.turn (G.turn x)) = x) := by
  revert x
  apply G.cases
  · intro d
    simp only [(G.at_terminal _).1, (G.at_terminal _).2, G.stay]
    exact ⟨trivial, (G.small d).imp (congrArg G.terminal)
      (Or.imp (congrArg G.terminal) (congrArg G.terminal))⟩
  intro e j h
  obtain ⟨h₁, h₂, h₃, -⟩ := G.internal e j h
  exact ⟨⟨by rw [h₁, h₃], .inr (.inl (by rw [h₁, h₂]))⟩,
    ⟨by rw [h₂, h₃], .inr (.inl (by rw [h₂, h₁]))⟩⟩

/-- Clockwise order on all ports after subdivision. -/
def rotation : Perm G.Port where
  toFun := G.turn
  invFun x := G.turn (G.turn (G.turn (G.turn (G.turn x))))
  left_inv := by intro x; have := (G.turns x).2; dsimp only; grind
  right_inv := by intro x; have := (G.turns x).2; dsimp only; grind

/-- A two-port node swaps the two ends at that node. -/
def Binary (d : G.Port) := G.turn d ≠ d ∧ G.turn (G.turn d) = d

theorem neighbors (d : G.Port) : G.Binary (G.mate d) ∨
    G.Binary d ∧ G.Binary (G.mate (G.turn d)) := by
  have inner (e j) (h : j + 1 < (G.wire e).count) :
      G.Binary (⟨e, ⟨j, by omega⟩⟩, true) ∧ G.Binary (⟨e, ⟨j + 1, h⟩⟩, false) := by
    obtain ⟨h₁, h₂, -, ne⟩ := G.internal e j h
    unfold Binary
    exact ⟨⟨h₁ ▸ ne.symm, by rw [h₁, h₂]⟩, ⟨h₂ ▸ ne, by rw [h₂, h₁]⟩⟩
  have left (e j) (hj : j < (G.wire e).count) (h : 0 < j) :
      G.Binary (⟨e, ⟨j, hj⟩⟩, false) := by
    cases j with
    | zero => contradiction
    | succ j => exact (inner e j hj).2
  revert d
  apply G.cases
  · rintro ⟨e, _ | _⟩ <;> have := (G.wire e).range
    · exact .inl (inner e 0 (by omega)).1
    · exact .inl (left e ((G.wire e).count - 1) (by omega) (by omega))
  intro e j h
  obtain ⟨h₁, h₂, -, -⟩ := G.internal e j h
  by_cases hj : 0 < j
  · have l := left e j (by omega) hj
    exact ⟨.inl l, .inr ⟨(inner e j h).2, by rw [h₂]; exact l⟩⟩
  have := (G.wire e).range
  have r := (inner e (j + 1) (by omega)).1
  exact ⟨.inr ⟨(inner e j h).1, by rw [h₁]; exact r⟩, .inl r⟩

theorem chain (p : G.Port → Prop) (step : ∀ d, p d → p (G.turn d))
    (across : ∀ d, p d → p (G.mate d)) (e : E) (j : Fin (G.wire e).count) (b : Bool) :
    p (⟨e, j⟩, b) ↔ p (G.terminal (e, false)) := by
  have both (k : Fin (G.wire e).count) : p (⟨e, k⟩, true) ↔ p (⟨e, k⟩, false) :=
    ⟨across (⟨e, k⟩, true), across (⟨e, k⟩, false)⟩
  suffices ∀ k : Fin (G.wire e).count, p (⟨e, k⟩, false) ↔ p (G.terminal (e, false)) by
    cases b
    · exact this j
    · exact (both j).trans (this j)
  rintro ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a, b, -, -⟩ := G.internal e k hk
    apply Iff.trans _ ((both ⟨k, by omega⟩).trans (ih (by omega)))
    exact ⟨fun hp => b ▸ step _ hp, fun hp => a ▸ step _ hp⟩

/-- Alternately inserting signals and binary gates gives a connected incidence
network, with at most one nonbinary constraint adjacent to any signal. -/
def expand [Finite E] : Network G.Port where
  rot := G.rotation
  gate := G.kind
  mate := G.mate
  pair := by rintro ⟨j, b⟩; simp [mate]
  flip := by
    rintro ⟨⟨e, j⟩, _ | _⟩
    · exact (G.wire e).alternate j.val
    · exact (Bool.not_not _).symm.trans (congrArg Bool.not ((G.wire e).alternate j.val).symm)
  stay d := (G.turns d).1
  small d := (G.turns d).2
  isolated := by
    intro x y _ h hx hy
    obtain ⟨⟨-, back⟩, other⟩ := (G.neighbors x).resolve_left hx
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    have dich : (G.rotation ^ n) x = x ∨ (G.rotation ^ n) x = G.turn x := by
      clear hy h
      induction n with
      | zero => exact .inl rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with e | e
        · rw [e]; exact .inr rfl
        · rw [e]; exact .inl back
    exact (dich.resolve_right (fun e => hy (e.symm ▸ other))).symm
  connected := by
    intro p step across
    have move (d : E × Bool) (h : p (G.terminal d)) : p (G.terminal (G.rot d)) := by
      rw [← (G.at_terminal d).2]
      exact step _ h
    have flip (e b) (h : p (G.terminal (e, b))) : p (G.terminal (e, !b)) := by
      have eq (a) : p (G.terminal (e, a)) ↔ p (G.terminal (e, false)) :=
        G.chain p step across e (G.terminal (e, a)).1.2 a
      exact (eq _).mpr ((eq _).mp h)
    rintro ⟨⟨e, j⟩, b⟩ hx ⟨⟨e', j'⟩, b'⟩
    exact (G.chain p step across e' j' b').mpr (G.connected (fun d => p (G.terminal d)) move
      flip (e, false) ((G.chain p step across e j b).mp hx) (e', false))

variable [DecidableEq E]

/-- Local rule at an original node, before the signed connections are expanded. -/
def Rule (v : E × Bool → Bool) (d : E × Bool) : Prop :=
  if G.gate d then
    if G.rot d = d then v d = true
    else if G.rot (G.rot d) = d then v d ≠ v (G.rot d)
    else Logic.One (v d) (v (G.rot d)) (v (G.rot (G.rot d)))
  else v (G.rot d) = v d

/-- On each segment the two logical endpoints agree or disagree as specified. -/
def Feasible : Prop := ∃ v, (∀ e, v (e, true) = (v (e, false) ^^ G.inv e)) ∧ ∀ d, G.Rule v d

variable [Finite E]

private theorem terminal_rule (v : G.Port → Bool) (d : E × Bool) :
    G.expand.Local v (G.terminal d) ↔ G.Rule (v ∘ G.terminal) d := by
  have step (d) : G.expand.rot (G.terminal d) = G.terminal (G.rot d) := (G.at_terminal d).2
  have gate : G.expand.gate (G.terminal d) = G.gate d := (G.at_terminal d).1
  simp only [Network.Local, Rule, gate, step, G.terminal_injective.eq_iff, Function.comp_apply]

private theorem two_port (v : G.Port → Bool) (x y : G.Port) (hx : G.turn x = y)
    (hy : G.turn y = x) (hn : x ≠ y) :
    G.expand.Local v x ↔ v y = (v x ^^ G.kind x) := by
  have a : G.expand.rot x = y := hx
  have b : G.expand.rot y = x := hy
  have k : G.expand.gate x = G.kind x := rfl
  simp only [Network.Local, a, b, hn.symm, ite_false, ite_true, k]
  cases G.kind x <;> cases v x <;> cases v y <;> decide

/-- Subdivision preserves and reflects satisfiability, for both polarities and
all four endpoint types. -/
theorem feasible_iff : G.expand.Feasible ↔ G.Feasible := by
  constructor
  · rintro ⟨v, pair, rule⟩
    refine ⟨v ∘ G.terminal, ?_, fun d => (G.terminal_rule v d).mp (rule _)⟩
    intro e
    let w := G.wire e
    let a (j : ℕ) := if h : j < w.count then v (⟨e, ⟨j, h⟩⟩, false) else false
    have val (j : ℕ) (hj : j < w.count) : a j = v (⟨e, ⟨j, hj⟩⟩, false) := dite_eq_left hj
    have same (j : ℕ) (hj : j < w.count) : v (⟨e, ⟨j, hj⟩⟩, true) = a j :=
      (pair (⟨e, ⟨j, hj⟩⟩, false)).trans (val j hj).symm
    have step (j : ℕ) (hj : j + 1 < w.count) : a (j + 1) = (a j ^^ w.gate (j + 1)) := by
      obtain ⟨hx, hy, -, hn⟩ := G.internal e j hj
      rw [val (j + 1) hj, ← same j (by omega)]
      exact (G.two_port v _ _ hx hy hn).mp (rule _)
    have hw := w.range
    exact (same (w.count - 1) (by omega)).trans ((w.forces a step (w.count - 1) (by omega)).trans
      ((w.final _).trans (congrArg (fun b => b ^^ w.invert) (val 0 (by omega)))))
  rintro ⟨v, hval, rule⟩
  let a (d : G.Port) := (G.wire d.1.1).value (v (d.1.1, false)) d.1.2.val
  have endval : a ∘ G.terminal = v := by
    funext d
    rcases d with ⟨e, _ | _⟩
    · exact (G.wire e).initial _
    · exact ((G.wire e).final _).trans (hval e).symm
  refine ⟨a, fun _ => rfl, G.cases _ ?_ ?_⟩
  · intro d
    rw [G.terminal_rule, endval]
    exact rule d
  intro e j hj
  obtain ⟨hx, hy, same, hn⟩ := G.internal e j hj
  rw [G.two_port a _ _ hx hy hn, G.two_port a _ _ hy hx hn.symm, ← same]
  have eq := (G.wire e).next (v (e, false)) j hj
  refine ⟨eq, ?_⟩
  change (G.wire e).value _ j = ((G.wire e).value _ (j + 1) ^^ (G.wire e).gate (j + 1))
  rw [eq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Signed
