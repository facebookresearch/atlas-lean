/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TwinWidth
import Mathlib.Tactic

/-! # Tests for twin-width via red graphs -/

open SimpleGraph

/-- A part is never red adjacent to itself. -/
example {V : Type} (G : SimpleGraph V) (A : Finset V) : ¬ G.RedAdj A A := fun h => h.1 rfl

/-- Red adjacency needs an edge and a nonedge, so it fails between two singletons. -/
example {V : Type} (G : SimpleGraph V) (u v : V) : ¬ G.RedAdj {u} {v} := not_redAdj_singleton

/-- In the complete graph every pair of vertices in two disjoint parts is an edge, so two
disjoint parts are never red adjacent. Disjointness is needed: a vertex of both parts gives the
nonedge from it to itself. -/
example {V : Type} (A B : Finset V) (hAB : Disjoint A B) : ¬ (completeGraph V).RedAdj A B := by
  rintro ⟨-, -, ⟨a, ha, b, hb, hab⟩⟩
  exact hab fun hne => (Finset.disjoint_left.mp hAB ha) (hne ▸ hb)

/-- Two parts of two vertices each, with exactly one edge between them, are red adjacent. -/
example : (SimpleGraph.fromRel (fun a b : Fin 4 => a = 0 ∧ b = 2)).RedAdj {0, 1} {2, 3} := by
  refine ⟨by decide, ⟨0, by decide, 2, by decide, by decide⟩, ⟨1, by decide, 3, by decide, ?_⟩⟩
  decide

/-- The red degree of a part is the number of parts red adjacent to it, so it is at most the
number of parts. -/
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) (A : Finset V) :
    G.redDegree P A ≤ P.parts.card := by
  classical
  simpa [redDegree] using Finset.card_filter_le P.parts (G.RedAdj A)

/-- An uncontraction sequence of length zero is the one-part partition already in singletons,
which happens exactly on a one-vertex graph; the twin-width is then zero. -/
example (G : SimpleGraph (Fin 1)) : G.twinWidth = 0 := by
  classical
  have hmem : (0 : ℕ) ∈ {d : ℕ | ∃ (n : ℕ) (P : ℕ → Finpartition (Finset.univ : Finset (Fin 1))),
      IsUncontractionSequence P n ∧ ∀ i ≤ n, ∀ A ∈ (P i).parts, G.redDegree (P i) A ≤ d} := by
    refine ⟨0, fun _ => Finpartition.indiscrete (by decide), ⟨?_, ?_, ?_⟩, ?_⟩
    · rfl
    · intro A hA
      refine ⟨0, ?_⟩
      have : A = Finset.univ := by simpa [Finpartition.indiscrete] using hA
      subst this
      decide
    · omega
    · intro i _ A hA
      have hA' : A = Finset.univ := by simpa [Finpartition.indiscrete] using hA
      have hparts : (Finpartition.indiscrete (a := (Finset.univ : Finset (Fin 1)))
          (by decide)).parts = {Finset.univ} := rfl
      subst hA'
      simp only [redDegree, hparts, Finset.filter_singleton]
      rw [ite_eq_right (fun h => h.1 rfl)]
      simp
  exact Nat.le_antisymm (Nat.sInf_le hmem) (Nat.zero_le _)

/-- Splitting the one-part partition of `Fin 2` into the two singletons `{0}` and `{1}` is a
valid uncontraction step. -/
example :
    IsUncontractionStep
      (Finpartition.indiscrete (a := (Finset.univ : Finset (Fin 2))) (by decide))
      (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) := by
  refine ⟨Finset.univ, Finset.mem_singleton_self _, {0}, {1},
    by decide, by decide, by decide, by decide, ?_⟩
  ext s
  simp [Finpartition.indiscrete_parts, Fin.exists_fin_two, eq_comm]

/-- Every two-vertex graph has twin-width zero via the one-step uncontraction sequence from the
one-part partition to the singleton partition `⊥`, exercising `IsUncontractionStep`
non-vacuously. -/
example (G : SimpleGraph (Fin 2)) : G.twinWidth = 0 := by
  classical
  let P0 : Finpartition (Finset.univ : Finset (Fin 2)) := Finpartition.indiscrete (by decide)
  let P : ℕ → Finpartition (Finset.univ : Finset (Fin 2)) := fun i => if i = 0 then P0 else ⊥
  have hmem : (0 : ℕ) ∈ {d : ℕ | ∃ (n : ℕ) (P : ℕ → Finpartition (Finset.univ : Finset (Fin 2))),
      IsUncontractionSequence P n ∧ ∀ i ≤ n, ∀ A ∈ (P i).parts, G.redDegree (P i) A ≤ d} := by
    refine ⟨1, P, ⟨rfl, ?_, ?_⟩, ?_⟩
    · intro A hA
      have hA' : A ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts := by
        simpa [P] using hA
      rcases Finpartition.mem_bot_iff.mp hA' with ⟨v, -, rfl⟩
      exact ⟨v, rfl⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨Finset.univ, Finset.mem_singleton_self _, {0}, {1},
        by decide, by decide, by decide, by decide, ?_⟩
      ext s
      simp [P, P0, Finpartition.indiscrete_parts, Fin.exists_fin_two, eq_comm]
    · intro i hi A hA
      have hcases : i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl
      · have hA' : A = Finset.univ := by simpa [P, P0, Finpartition.indiscrete] using hA
        have hparts : (P 0).parts = {Finset.univ} := rfl
        subst hA'
        simp only [redDegree, hparts, Finset.filter_singleton]
        rw [ite_eq_right (fun h => h.1 rfl)]
        simp
      · have hA' : A ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts := by
          simpa [P] using hA
        rcases Finpartition.mem_bot_iff.mp hA' with ⟨u, -, rfl⟩
        simp only [redDegree, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B hB
        have hB' : B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts := by
          simpa [P] using hB
        rcases Finpartition.mem_bot_iff.mp hB' with ⟨v, -, rfl⟩
        exact not_redAdj_singleton
  exact Nat.le_antisymm (Nat.sInf_le hmem) (Nat.zero_le _)
