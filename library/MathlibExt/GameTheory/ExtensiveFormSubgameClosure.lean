/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormSubgame

/-!
# A subgame of a subgame is a subgame

Histories of the subtree at `r` correspond to the histories of the whole tree that extend `r`.
Under this correspondence, extending a history is injective, information cells are preserved,
and occurrences below an extended history are the extensions of occurrences below it in the
subtree. Hence a subgame root of the subgame rooted at a subgame root is a subgame root of
the whole game.
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExtensiveFormGame

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w}

/-- Extending a fixed history is injective. -/
theorem graft_injective : (t : ExtensiveFormGame ι I A) → (r : t.Occurrence) →
    Function.Injective (t.graft r)
  | .terminal _, _ => fun _ _ h => h
  | .chance _ _, none => fun _ _ h => h
  | .chance _ next, some r => fun u u' h => by
    obtain ⟨-, h'⟩ := Sigma.mk.inj (Option.some.inj h)
    exact graft_injective (next r.1) r.2 (eq_of_heq h')
  | .decision _ _ _, none => fun _ _ h => h
  | .decision _ _ next, some r => fun u u' h => by
    obtain ⟨-, h'⟩ := Sigma.mk.inj (Option.some.inj h)
    exact graft_injective (next r.1) r.2 (eq_of_heq h')

/-- Two extensions of `r` share a cell exactly when their tails share a cell of the subtree. -/
theorem sameCell_graft_iff (t : ExtensiveFormGame ι I A) (r : t.Occurrence)
    (u u' : (t.subtreeAt r).Occurrence) :
    t.SameCell (t.graft r u) (t.graft r u') ↔ (t.subtreeAt r).SameCell u u' := by
  simp only [SameCell, subtreeAt_graft]

private theorem isBelow_some_chance {n : ℕ} (law : PMF (Fin n))
    (next : Fin n → ExtensiveFormGame ι I A) (a : Fin n) (g : (next a).Occurrence)
    (o : (chance law next).Occurrence) :
    (chance law next).IsBelow (some ⟨a, g⟩) o ↔ ∃ o', some ⟨a, o'⟩ = o ∧ (next a).IsBelow g o' :=
  ⟨fun ⟨w, hw⟩ => ⟨_, hw, w, rfl⟩, fun ⟨_, ho, w, hw⟩ => ⟨w, by rw [← ho, ← hw]; rfl⟩⟩

private theorem isBelow_some_decision (i : ι) (h : I i) (next : A i h → ExtensiveFormGame ι I A)
    (a : A i h) (g : (next a).Occurrence) (o : (decision i h next).Occurrence) :
    (decision i h next).IsBelow (some ⟨a, g⟩) o ↔
      ∃ o', some ⟨a, o'⟩ = o ∧ (next a).IsBelow g o' :=
  ⟨fun ⟨w, hw⟩ => ⟨_, hw, w, rfl⟩, fun ⟨_, ho, w, hw⟩ => ⟨w, by rw [← ho, ← hw]; rfl⟩⟩

/-- The occurrences below an extension of `r` are the extensions of occurrences below its tail
in the subtree at `r`. -/
theorem isBelow_graft_iff : (t : ExtensiveFormGame ι I A) → (r : t.Occurrence) →
    (s : (t.subtreeAt r).Occurrence) → (o : t.Occurrence) →
    (t.IsBelow (t.graft r s) o ↔ ∃ u, t.graft r u = o ∧ (t.subtreeAt r).IsBelow s u)
  | .terminal _, _, _, _ => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | .chance _ _, none, _, _ => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | .chance law next, some r, s, o => by
    change (chance law next).IsBelow (some ⟨r.1, (next r.1).graft r.2 s⟩) o ↔ _
    rw [isBelow_some_chance]
    constructor
    · rintro ⟨o', rfl, ho'⟩
      obtain ⟨u, rfl, hu⟩ := (isBelow_graft_iff (next r.1) r.2 s o').1 ho'
      exact ⟨u, rfl, hu⟩
    · rintro ⟨u, rfl, hu⟩
      exact ⟨_, rfl, (isBelow_graft_iff (next r.1) r.2 s _).2 ⟨u, rfl, hu⟩⟩
  | .decision _ _ _, none, _, _ => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | .decision i h next, some r, s, o => by
    change (decision i h next).IsBelow (some ⟨r.1, (next r.1).graft r.2 s⟩) o ↔ _
    rw [isBelow_some_decision]
    constructor
    · rintro ⟨o', rfl, ho'⟩
      obtain ⟨u, rfl, hu⟩ := (isBelow_graft_iff (next r.1) r.2 s o').1 ho'
      exact ⟨u, rfl, hu⟩
    · rintro ⟨u, rfl, hu⟩
      exact ⟨_, rfl, (isBelow_graft_iff (next r.1) r.2 s _).2 ⟨u, rfl, hu⟩⟩

/-- **A subgame of a subgame is a subgame.** If `r` is a subgame root of `t` and `s` is a
subgame root of the subtree at `r`, then the extension of `r` by `s` is a subgame root of `t`. -/
theorem IsSubgameRoot.graft {t : ExtensiveFormGame ι I A} {r : t.Occurrence}
    {s : (t.subtreeAt r).Occurrence} (hr : t.IsSubgameRoot r)
    (hs : (t.subtreeAt r).IsSubgameRoot s) : t.IsSubgameRoot (t.graft r s) := by
  rcases hr with rfl | ⟨hr1, hr2⟩
  · cases t <;> exact hs
  · rcases hs with rfl | ⟨hs1, hs2⟩
    · rw [graft_root]
      exact Or.inr ⟨hr1, hr2⟩
    · refine Or.inr ⟨fun o ho => ?_, fun o o' ho hc => ?_⟩
      · obtain ⟨u, rfl⟩ := hr2 _ o ⟨s, rfl⟩ ho
        rw [hs1 u ((sameCell_graft_iff t r s u).1 ho)]
      · obtain ⟨u, rfl, hu⟩ := (isBelow_graft_iff t r s o).1 ho
        obtain ⟨u', rfl⟩ := hr2 _ o' ⟨u, rfl⟩ hc
        exact (isBelow_graft_iff t r s _).2
          ⟨u', rfl, hs2 u u' hu ((sameCell_graft_iff t r u u').1 hc)⟩

end ExtensiveFormGame

end MathlibExt.GameTheory
