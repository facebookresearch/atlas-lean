/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.VASS.Basic

/-!
# Reachability in branching vector addition systems

A split distributes the counters between two subtrees. A full zero test requires all
counters to vanish. With only unary rules, witnesses correspond to ordinary VASS runs
ending in a final state with zero counters.
-/

@[expose] public section

namespace Cslib.Automata

/-- A branching vector addition system with states (BVASS) has a finite nonempty state
set and $d$ counters, where $d$ may be zero. Its three rule sets are finite. Taking the
test set empty gives a system without full zero tests.

Source: R. Lazić and S. Schmitz, "Nonelementary Complexities for Branching VASS, MELL,
and Extensions", ACM Transactions on Computational Logic 16(3), article 20 (2015),
arXiv:1401.6785v3, §§3.1.1–3.1.2, 3.2.1, and 3.3.2 (not read; unverified). -/
structure BVASS (State : Type*) [Finite State] [Nonempty State] (d : ℕ) where
  /-- Unary rules give a source, an integer effect vector and a target. -/
  unary : Finset (State × (Fin d → ℤ) × State)
  /-- Split rules give a source and two target states, which may coincide. -/
  splits : Finset (State × State × State)
  /-- Full zero tests give a source and a target. -/
  tests : Finset (State × State) := ∅

variable {State : Type*} [Finite State] [Nonempty State] {d : ℕ}

namespace BVASS

/-- A witness from a configuration is a finite tree rooted there. Configurations pair
a state with a vector of $d$ natural numbers. Leaves have state in $F$ and vector zero.
Each internal node uses one rule. A unary rule adds its integer effect, provided the
result stays nonnegative in every coordinate. A split gives two children whose vectors
add up to the parent vector, even allowing identical labels. A full zero test requires
both the parent and its sole child to have vector zero.

Source: R. Lazić and S. Schmitz, "Nonelementary Complexities for Branching VASS, MELL,
and Extensions", ACM Transactions on Computational Logic 16(3), article 20 (2015),
arXiv:1401.6785v3, §§3.1.1–3.1.2, 3.2.1, and 3.3.2 (not read; unverified). -/
inductive Witness (B : BVASS State d) (F : Set State) : VASS.Config State d → Type _ where
  /-- A state in $F$ with zero counters can be a leaf. -/
  | leaf {q : State} (accept : q ∈ F) : Witness B F (q, 0)
  /-- The sole child's natural vector must equal the sum with the effect in each
  integer coordinate, so an update making any counter negative is disabled. -/
  | unary {q r : State} {u : Fin d → ℤ} {v w : Fin d → ℕ} (rule : (q, u, r) ∈ B.unary)
      (update : ∀ i, (w i : ℤ) = v i + u i) (child : Witness B F (r, w)) :
      Witness B F (q, v)
  /-- The children's vectors add coordinatewise to the parent vector. -/
  | split {q r s : State} {v w : Fin d → ℕ} (rule : (q, r, s) ∈ B.splits)
      (left : Witness B F (r, v)) (right : Witness B F (s, w)) : Witness B F (q, v + w)
  /-- A full zero test requires every counter to be zero before and after it. -/
  | test {q r : State} (rule : (q, r) ∈ B.tests) (child : Witness B F (r, 0)) :
      Witness B F (q, 0)

/-- Reachability asks for a finite witness from state $q$ with zero counters to
leaves with states in $F$ and zero counters.

Source: R. Lazić and S. Schmitz, "Nonelementary Complexities for Branching VASS, MELL,
and Extensions", ACM Transactions on Computational Logic 16(3), article 20 (2015),
arXiv:1401.6785v3, §§3.1.1–3.1.2, 3.2.1, and 3.3.2 (not read; unverified). -/
def Reachable (B : BVASS State d) (q : State) (F : Set State) : Prop :=
  Nonempty (B.Witness F (q, 0))

end BVASS

namespace VASS

variable {Symbol : Type*} [Finite Symbol] (A : VASS Symbol State d)

/-- Forget the labels of an ordinary VASS, keeping just its unary rules.
The resulting BVASS has no splits or zero tests. -/
noncomputable def toBVASS : BVASS State d := by
  classical
  exact { unary := A.transitions.image fun t ↦ (t.source, t.effect, t.target), splits := ∅ }

/-- The unary rules after forgetting labels are exactly the transitions with some
label, possibly the empty label. -/
theorem mem_toBVASS_unary_iff (q r : State) (u : Fin d → ℤ) :
    (q, u, r) ∈ A.toBVASS.unary ↔
      ∃ a, (⟨q, a, u, r⟩ : Transition Symbol State d) ∈ A.transitions := by
  classical
  simp only [toBVASS, Finset.mem_image]
  constructor
  · rintro ⟨⟨q', a, u', r'⟩, ht, he⟩
    cases he
    exact ⟨a, ht⟩
  · rintro ⟨a, ht⟩
    exact ⟨⟨q, a, u, r⟩, ht, rfl⟩

/-- From any configuration, a witness after forgetting labels exists exactly when
the VASS has a run to a final state with all counters zero. -/
theorem nonempty_witness_toBVASS_iff (c : Config State d) :
    Nonempty (A.toBVASS.Witness A.final c) ↔
      ∃ ts c', A.toLTS.MTr c ts c' ∧ A.IsFinal .reachability c' := by
  constructor
  · rintro ⟨tree⟩
    induction tree with
    | leaf h => exact ⟨[], _, .refl, h, rfl⟩
    | @unary q r u v w rule update _ ih =>
      obtain ⟨a, ht⟩ := (A.mem_toBVASS_unary_iff q r u).mp rule
      obtain ⟨ts, c', run, final⟩ := ih
      exact ⟨⟨q, a, u, r⟩ :: ts, c', .stepL ⟨ht, rfl, rfl, update⟩ run, final⟩
    | split rule => exact (Finset.notMem_empty _ rule).elim
    | test rule => exact (Finset.notMem_empty _ rule).elim
  · rintro ⟨ts, c', run, final⟩
    induction run with
    | @refl c =>
      rcases c with ⟨q, v⟩
      change q ∈ A.final ∧ v = 0 at final
      obtain ⟨h, rfl⟩ := final
      exact ⟨.leaf h⟩
    | @stepL c t b _ _ step _ ih =>
      obtain ⟨ht, hq, hr, update⟩ := step
      have rule : (c.1, t.effect, b.1) ∈ A.toBVASS.unary := by
        rw [hq, hr, mem_toBVASS_unary_iff]
        exact ⟨t.label, ht⟩
      obtain ⟨child⟩ := ih final
      exact ⟨.unary rule update child⟩

/-- Reachability after forgetting labels is equivalent to acceptance of some word
under the reachability semantics of the original VASS. -/
theorem toBVASS_reachable_iff :
    A.toBVASS.Reachable A.init A.final ↔ ∃ w, w ∈ A.language .reachability := by
  rw [BVASS.Reachable, nonempty_witness_toBVASS_iff]
  constructor
  · rintro ⟨ts, c, run, final⟩
    exact ⟨_, mem_language_iff.mpr ⟨ts, c, run, final, rfl⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨ts, c, run, final, _⟩ := mem_language_iff.mp hw
    exact ⟨ts, c, run, final⟩

end VASS

end Cslib.Automata
