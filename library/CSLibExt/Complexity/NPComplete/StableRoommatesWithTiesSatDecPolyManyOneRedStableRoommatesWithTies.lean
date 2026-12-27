/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fin.Basic

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to STABLE ROOMMATES WITH TIES

`satDec_polyManyOneRed_stableRoommatesWithTies` composes the SAT-to-3-COLOR reduction
with a six-agent preference gadget for each vertex. Its three stable matchings expose
one color port each; edges between equally colored ports block a matching. Every stable
matching stays within its vertex gadgets, so it determines a proper coloring.

The reduction writes the complete rank table with polynomial-time scans and bounded
concatenations, using the canonical instance encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StableRoommatesWithTies

/-- An instance: the number `n` of agents and the rank table; row `v`, entry `w` is the rank of
`w` in agent `v`'s preference list (smaller is better, equal ranks are ties). -/
abbrev StableRoommatesWithTiesInstance := ℕ × List (List ℕ)

/-- The rank of agent `w` in agent `v`'s preference list. -/
def rank (i : StableRoommatesWithTiesInstance) (v w : Fin i.1) : ℕ :=
  (i.2.getD v []).getD w 0

/-- The edge `vw` blocks the matching with partner function `μ`: `v ≠ w`, they are not matched
to each other, `v` is unmatched or strictly prefers `w` to its partner, and `w` is unmatched
or strictly prefers `v` to its partner. -/
def Blocks (i : StableRoommatesWithTiesInstance) (μ : Fin i.1 → Fin i.1) (v w : Fin i.1) :
    Prop :=
  v ≠ w ∧ μ v ≠ w ∧ (μ v = v ∨ rank i v w < rank i v (μ v)) ∧
    (μ w = w ∨ rank i w v < rank i w (μ w))

/-- Well-formedness of an instance: one rank row per agent, each with an entry for every
agent. -/
def WellFormed (i : StableRoommatesWithTiesInstance) : Prop :=
  i.2.length = i.1 ∧ ∀ row ∈ i.2, row.length = i.1

/-- The instance is solvable: some matching (an involutive partner function) is blocked by no
edge. -/
def StableRoommatesWithTiesFeasible (i : StableRoommatesWithTiesInstance) : Prop :=
  ∃ μ : Fin i.1 → Fin i.1, Function.Involutive μ ∧ ∀ v w, ¬ Blocks i μ v w

open Classical in
/-- STABLE ROOMMATES WITH TIES as a decision problem over bitstrings. -/
noncomputable def stableRoommatesWithTiesDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := StableRoommatesWithTiesInstance) x with
  | some i => decide (WellFormed i ∧ StableRoommatesWithTiesFeasible i)
  | none => false

private def localRank (i : Fin 6) (j : Fin 7) : ℕ :=
  (![![0, 1, 1, 0, 3, 0, 2],
     ![1, 0, 1, 0, 3, 0, 2],
     ![1, 1, 0, 0, 0, 3, 2],
     ![2, 2, 2, 0, 0, 1, 10],
     ![0, 0, 2, 1, 0, 0, 10],
     ![2, 2, 0, 0, 1, 0, 10]] : Fin 6 → Fin 7 → ℕ) i j

private def LocalMatching (f : Fin 6 → Fin 7) : Prop :=
  (∀ i, f i ≠ i.castSucc) ∧
  (∀ i j, f i = j.castSucc → f j = i.castSucc) ∧
  ∀ i j, i ≠ j → f i ≠ j.castSucc →
    ¬ (localRank i j.castSucc < localRank i (f i) ∧
       localRank j i.castSucc < localRank j (f j))

private theorem local_complete : ∀ f : Fin 6 → Fin 7, LocalMatching f →
    (∀ i, (f i).val < 6) ∧
      ∃ c : Fin 3, 2 < localRank (c.castLE (by decide)) (f (c.castLE (by decide))) := by
  intro f hf
  generalize h0 : f (0 : Fin 6) = v0
  fin_cases v0
  · exact False.elim (hf.1 0 h0)
  · have h1 : f 1 = 0 := hf.2.1 0 1 h0
    generalize h2 : f (2 : Fin 6) = v2
    fin_cases v2
    · have h := hf.2.1 2 0 h2
      simp [h0] at h
    · have h := hf.2.1 2 1 h2
      simp [h1] at h
    · exact False.elim (hf.1 2 h2)
    · have h3 : f 3 = 2 := hf.2.1 2 3 h2
      generalize h4 : f (4 : Fin 6) = v4
      fin_cases v4
      · have h := hf.2.1 4 0 h4
        simp [h0] at h
      · have h := hf.2.1 4 1 h4
        simp [h1] at h
      · have h := hf.2.1 4 2 h4
        simp [h2] at h
      · have h := hf.2.1 4 3 h4
        simp [h3] at h
      · exact False.elim (hf.1 4 h4)
      · have h5 : f 5 = 4 := hf.2.1 4 5 h4
        exact False.elim (hf.2.2 3 5 (by decide) (by simp [h3])
          ⟨by simp [localRank, h3], by simp [localRank, h5]⟩)
      · exact False.elim (hf.2.2 3 4 (by decide) (by simp [h3])
          ⟨by simp [localRank, h3], by simp [localRank, h4]⟩)
    · have h4 : f 4 = 2 := hf.2.1 2 4 h2
      generalize h3 : f (3 : Fin 6) = v3
      fin_cases v3
      · have h := hf.2.1 3 0 h3
        simp [h0] at h
      · have h := hf.2.1 3 1 h3
        simp [h1] at h
      · have h := hf.2.1 3 2 h3
        simp [h2] at h
      · exact False.elim (hf.1 3 h3)
      · have h := hf.2.1 3 4 h3
        simp [h4] at h
      · have h5 : f 5 = 3 := hf.2.1 3 5 h3
        exact False.elim (hf.2.2 4 3 (by decide) (by simp [h4])
          ⟨by simp [localRank, h4], by simp [localRank, h3]⟩)
      · exact False.elim (hf.2.2 0 3 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h3]⟩)
    · have h5 : f 5 = 2 := hf.2.1 2 5 h2
      generalize h3 : f (3 : Fin 6) = v3
      fin_cases v3
      · have h := hf.2.1 3 0 h3
        simp [h0] at h
      · have h := hf.2.1 3 1 h3
        simp [h1] at h
      · have h := hf.2.1 3 2 h3
        simp [h2] at h
      · exact False.elim (hf.1 3 h3)
      · have h4 : f 4 = 3 := hf.2.1 3 4 h3
        constructor
        · intro i
          fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
        · exact ⟨2, by simp [localRank, h2]⟩
      · have h := hf.2.1 3 5 h3
        simp [h5] at h
      · exact False.elim (hf.2.2 0 3 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h3]⟩)
    · generalize h3 : f (3 : Fin 6) = v3
      fin_cases v3
      · have h := hf.2.1 3 0 h3
        simp [h0] at h
      · have h := hf.2.1 3 1 h3
        simp [h1] at h
      · have h := hf.2.1 3 2 h3
        simp [h2] at h
      · exact False.elim (hf.1 3 h3)
      · have h4 : f 4 = 3 := hf.2.1 3 4 h3
        generalize h5 : f (5 : Fin 6) = v5
        fin_cases v5
        · have h := hf.2.1 5 0 h5
          simp [h0] at h
        · have h := hf.2.1 5 1 h5
          simp [h1] at h
        · have h := hf.2.1 5 2 h5
          simp [h2] at h
        · have h := hf.2.1 5 3 h5
          simp [h3] at h
        · have h := hf.2.1 5 4 h5
          simp [h4] at h
        · exact False.elim (hf.1 5 h5)
        · exact False.elim (hf.2.2 0 5 (by decide) (by simp [h0])
            ⟨by simp [localRank, h0], by simp [localRank, h5]⟩)
      · have h5 : f 5 = 3 := hf.2.1 3 5 h3
        generalize h4 : f (4 : Fin 6) = v4
        fin_cases v4
        · have h := hf.2.1 4 0 h4
          simp [h0] at h
        · have h := hf.2.1 4 1 h4
          simp [h1] at h
        · have h := hf.2.1 4 2 h4
          simp [h2] at h
        · have h := hf.2.1 4 3 h4
          simp [h3] at h
        · exact False.elim (hf.1 4 h4)
        · have h := hf.2.1 4 5 h4
          simp [h5] at h
        · exact False.elim (hf.2.2 2 4 (by decide) (by simp [h2])
            ⟨by simp [localRank, h2], by simp [localRank, h4]⟩)
      · exact False.elim (hf.2.2 0 3 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h3]⟩)
  · have h2 : f 2 = 0 := hf.2.1 0 2 h0
    generalize h1 : f (1 : Fin 6) = v1
    fin_cases v1
    · have h := hf.2.1 1 0 h1
      simp [h0] at h
    · exact False.elim (hf.1 1 h1)
    · have h := hf.2.1 1 2 h1
      simp [h2] at h
    · have h3 : f 3 = 1 := hf.2.1 1 3 h1
      generalize h4 : f (4 : Fin 6) = v4
      fin_cases v4
      · have h := hf.2.1 4 0 h4
        simp [h0] at h
      · have h := hf.2.1 4 1 h4
        simp [h1] at h
      · have h := hf.2.1 4 2 h4
        simp [h2] at h
      · have h := hf.2.1 4 3 h4
        simp [h3] at h
      · exact False.elim (hf.1 4 h4)
      · have h5 : f 5 = 4 := hf.2.1 4 5 h4
        exact False.elim (hf.2.2 3 5 (by decide) (by simp [h3])
          ⟨by simp [localRank, h3], by simp [localRank, h5]⟩)
      · exact False.elim (hf.2.2 2 4 (by decide) (by simp [h2])
          ⟨by simp [localRank, h2], by simp [localRank, h4]⟩)
    · have h4 : f 4 = 1 := hf.2.1 1 4 h1
      generalize h3 : f (3 : Fin 6) = v3
      fin_cases v3
      · have h := hf.2.1 3 0 h3
        simp [h0] at h
      · have h := hf.2.1 3 1 h3
        simp [h1] at h
      · have h := hf.2.1 3 2 h3
        simp [h2] at h
      · exact False.elim (hf.1 3 h3)
      · have h := hf.2.1 3 4 h3
        simp [h4] at h
      · have h5 : f 5 = 3 := hf.2.1 3 5 h3
        constructor
        · intro i
          fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
        · exact ⟨1, by simp [localRank, h1]⟩
      · exact False.elim (hf.2.2 0 3 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h3]⟩)
    · have h5 : f 5 = 1 := hf.2.1 1 5 h1
      generalize h3 : f (3 : Fin 6) = v3
      fin_cases v3
      · have h := hf.2.1 3 0 h3
        simp [h0] at h
      · have h := hf.2.1 3 1 h3
        simp [h1] at h
      · have h := hf.2.1 3 2 h3
        simp [h2] at h
      · exact False.elim (hf.1 3 h3)
      · have h4 : f 4 = 3 := hf.2.1 3 4 h3
        exact False.elim (hf.2.2 5 4 (by decide) (by simp [h5])
          ⟨by simp [localRank, h5], by simp [localRank, h4]⟩)
      · have h := hf.2.1 3 5 h3
        simp [h5] at h
      · exact False.elim (hf.2.2 0 3 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h3]⟩)
    · generalize h3 : f (3 : Fin 6) = v3
      fin_cases v3
      · have h := hf.2.1 3 0 h3
        simp [h0] at h
      · have h := hf.2.1 3 1 h3
        simp [h1] at h
      · have h := hf.2.1 3 2 h3
        simp [h2] at h
      · exact False.elim (hf.1 3 h3)
      · have h4 : f 4 = 3 := hf.2.1 3 4 h3
        generalize h5 : f (5 : Fin 6) = v5
        fin_cases v5
        · have h := hf.2.1 5 0 h5
          simp [h0] at h
        · have h := hf.2.1 5 1 h5
          simp [h1] at h
        · have h := hf.2.1 5 2 h5
          simp [h2] at h
        · have h := hf.2.1 5 3 h5
          simp [h3] at h
        · have h := hf.2.1 5 4 h5
          simp [h4] at h
        · exact False.elim (hf.1 5 h5)
        · exact False.elim (hf.2.2 0 5 (by decide) (by simp [h0])
            ⟨by simp [localRank, h0], by simp [localRank, h5]⟩)
      · have h5 : f 5 = 3 := hf.2.1 3 5 h3
        generalize h4 : f (4 : Fin 6) = v4
        fin_cases v4
        · have h := hf.2.1 4 0 h4
          simp [h0] at h
        · have h := hf.2.1 4 1 h4
          simp [h1] at h
        · have h := hf.2.1 4 2 h4
          simp [h2] at h
        · have h := hf.2.1 4 3 h4
          simp [h3] at h
        · exact False.elim (hf.1 4 h4)
        · have h := hf.2.1 4 5 h4
          simp [h5] at h
        · exact False.elim (hf.2.2 2 4 (by decide) (by simp [h2])
            ⟨by simp [localRank, h2], by simp [localRank, h4]⟩)
      · exact False.elim (hf.2.2 0 3 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h3]⟩)
  · have h3 : f 3 = 0 := hf.2.1 0 3 h0
    generalize h1 : f (1 : Fin 6) = v1
    fin_cases v1
    · have h := hf.2.1 1 0 h1
      simp [h0] at h
    · exact False.elim (hf.1 1 h1)
    · have h2 : f 2 = 1 := hf.2.1 1 2 h1
      generalize h4 : f (4 : Fin 6) = v4
      fin_cases v4
      · have h := hf.2.1 4 0 h4
        simp [h0] at h
      · have h := hf.2.1 4 1 h4
        simp [h1] at h
      · have h := hf.2.1 4 2 h4
        simp [h2] at h
      · have h := hf.2.1 4 3 h4
        simp [h3] at h
      · exact False.elim (hf.1 4 h4)
      · have h5 : f 5 = 4 := hf.2.1 4 5 h4
        exact False.elim (hf.2.2 3 5 (by decide) (by simp [h3])
          ⟨by simp [localRank, h3], by simp [localRank, h5]⟩)
      · exact False.elim (hf.2.2 3 4 (by decide) (by simp [h3])
          ⟨by simp [localRank, h3], by simp [localRank, h4]⟩)
    · have h := hf.2.1 1 3 h1
      simp [h3] at h
    · have h4 : f 4 = 1 := hf.2.1 1 4 h1
      generalize h2 : f (2 : Fin 6) = v2
      fin_cases v2
      · have h := hf.2.1 2 0 h2
        simp [h0] at h
      · have h := hf.2.1 2 1 h2
        simp [h1] at h
      · exact False.elim (hf.1 2 h2)
      · have h := hf.2.1 2 3 h2
        simp [h3] at h
      · have h := hf.2.1 2 4 h2
        simp [h4] at h
      · have h5 : f 5 = 2 := hf.2.1 2 5 h2
        exact False.elim (hf.2.2 1 2 (by decide) (by simp [h1])
          ⟨by simp [localRank, h1], by simp [localRank, h2]⟩)
      · exact False.elim (hf.2.2 1 2 (by decide) (by simp [h1])
          ⟨by simp [localRank, h1], by simp [localRank, h2]⟩)
    · have h5 : f 5 = 1 := hf.2.1 1 5 h1
      exact False.elim (hf.2.2 3 5 (by decide) (by simp [h3])
        ⟨by simp [localRank, h3], by simp [localRank, h5]⟩)
    · generalize h2 : f (2 : Fin 6) = v2
      fin_cases v2
      · have h := hf.2.1 2 0 h2
        simp [h0] at h
      · have h := hf.2.1 2 1 h2
        simp [h1] at h
      · exact False.elim (hf.1 2 h2)
      · have h := hf.2.1 2 3 h2
        simp [h3] at h
      · have h4 : f 4 = 2 := hf.2.1 2 4 h2
        exact False.elim (hf.2.2 3 4 (by decide) (by simp [h3])
          ⟨by simp [localRank, h3], by simp [localRank, h4]⟩)
      · have h5 : f 5 = 2 := hf.2.1 2 5 h2
        exact False.elim (hf.2.2 1 2 (by decide) (by simp [h1])
          ⟨by simp [localRank, h1], by simp [localRank, h2]⟩)
      · exact False.elim (hf.2.2 1 2 (by decide) (by simp [h1])
          ⟨by simp [localRank, h1], by simp [localRank, h2]⟩)
  · have h4 : f 4 = 0 := hf.2.1 0 4 h0
    generalize h1 : f (1 : Fin 6) = v1
    fin_cases v1
    · have h := hf.2.1 1 0 h1
      simp [h0] at h
    · exact False.elim (hf.1 1 h1)
    · have h2 : f 2 = 1 := hf.2.1 1 2 h1
      generalize h3 : f (3 : Fin 6) = v3
      fin_cases v3
      · have h := hf.2.1 3 0 h3
        simp [h0] at h
      · have h := hf.2.1 3 1 h3
        simp [h1] at h
      · have h := hf.2.1 3 2 h3
        simp [h2] at h
      · exact False.elim (hf.1 3 h3)
      · have h := hf.2.1 3 4 h3
        simp [h4] at h
      · have h5 : f 5 = 3 := hf.2.1 3 5 h3
        constructor
        · intro i
          fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
        · exact ⟨0, by simp [localRank, h0]⟩
      · exact False.elim (hf.2.2 0 3 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h3]⟩)
    · have h3 : f 3 = 1 := hf.2.1 1 3 h1
      generalize h2 : f (2 : Fin 6) = v2
      fin_cases v2
      · have h := hf.2.1 2 0 h2
        simp [h0] at h
      · have h := hf.2.1 2 1 h2
        simp [h1] at h
      · exact False.elim (hf.1 2 h2)
      · have h := hf.2.1 2 3 h2
        simp [h3] at h
      · have h := hf.2.1 2 4 h2
        simp [h4] at h
      · have h5 : f 5 = 2 := hf.2.1 2 5 h2
        exact False.elim (hf.2.2 0 2 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h2]⟩)
      · exact False.elim (hf.2.2 0 2 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h2]⟩)
    · have h := hf.2.1 1 4 h1
      simp [h4] at h
    · have h5 : f 5 = 1 := hf.2.1 1 5 h1
      generalize h2 : f (2 : Fin 6) = v2
      fin_cases v2
      · have h := hf.2.1 2 0 h2
        simp [h0] at h
      · have h := hf.2.1 2 1 h2
        simp [h1] at h
      · exact False.elim (hf.1 2 h2)
      · have h3 : f 3 = 2 := hf.2.1 2 3 h2
        exact False.elim (hf.2.2 5 3 (by decide) (by simp [h5])
          ⟨by simp [localRank, h5], by simp [localRank, h3]⟩)
      · have h := hf.2.1 2 4 h2
        simp [h4] at h
      · have h := hf.2.1 2 5 h2
        simp [h5] at h
      · exact False.elim (hf.2.2 0 2 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h2]⟩)
    · exact False.elim (hf.2.2 0 1 (by decide) (by simp [h0])
        ⟨by simp [localRank, h0], by simp [localRank, h1]⟩)
  · have h5 : f 5 = 0 := hf.2.1 0 5 h0
    generalize h1 : f (1 : Fin 6) = v1
    fin_cases v1
    · have h := hf.2.1 1 0 h1
      simp [h0] at h
    · exact False.elim (hf.1 1 h1)
    · have h2 : f 2 = 1 := hf.2.1 1 2 h1
      generalize h3 : f (3 : Fin 6) = v3
      fin_cases v3
      · have h := hf.2.1 3 0 h3
        simp [h0] at h
      · have h := hf.2.1 3 1 h3
        simp [h1] at h
      · have h := hf.2.1 3 2 h3
        simp [h2] at h
      · exact False.elim (hf.1 3 h3)
      · have h4 : f 4 = 3 := hf.2.1 3 4 h3
        exact False.elim (hf.2.2 5 4 (by decide) (by simp [h5])
          ⟨by simp [localRank, h5], by simp [localRank, h4]⟩)
      · have h := hf.2.1 3 5 h3
        simp [h5] at h
      · exact False.elim (hf.2.2 5 3 (by decide) (by simp [h5])
          ⟨by simp [localRank, h5], by simp [localRank, h3]⟩)
    · have h3 : f 3 = 1 := hf.2.1 1 3 h1
      exact False.elim (hf.2.2 5 3 (by decide) (by simp [h5])
        ⟨by simp [localRank, h5], by simp [localRank, h3]⟩)
    · have h4 : f 4 = 1 := hf.2.1 1 4 h1
      generalize h2 : f (2 : Fin 6) = v2
      fin_cases v2
      · have h := hf.2.1 2 0 h2
        simp [h0] at h
      · have h := hf.2.1 2 1 h2
        simp [h1] at h
      · exact False.elim (hf.1 2 h2)
      · have h3 : f 3 = 2 := hf.2.1 2 3 h2
        exact False.elim (hf.2.2 5 3 (by decide) (by simp [h5])
          ⟨by simp [localRank, h5], by simp [localRank, h3]⟩)
      · have h := hf.2.1 2 4 h2
        simp [h4] at h
      · have h := hf.2.1 2 5 h2
        simp [h5] at h
      · exact False.elim (hf.2.2 1 2 (by decide) (by simp [h1])
          ⟨by simp [localRank, h1], by simp [localRank, h2]⟩)
    · have h := hf.2.1 1 5 h1
      simp [h5] at h
    · generalize h2 : f (2 : Fin 6) = v2
      fin_cases v2
      · have h := hf.2.1 2 0 h2
        simp [h0] at h
      · have h := hf.2.1 2 1 h2
        simp [h1] at h
      · exact False.elim (hf.1 2 h2)
      · have h3 : f 3 = 2 := hf.2.1 2 3 h2
        exact False.elim (hf.2.2 5 3 (by decide) (by simp [h5])
          ⟨by simp [localRank, h5], by simp [localRank, h3]⟩)
      · have h4 : f 4 = 2 := hf.2.1 2 4 h2
        exact False.elim (hf.2.2 5 4 (by decide) (by simp [h5])
          ⟨by simp [localRank, h5], by simp [localRank, h4]⟩)
      · have h := hf.2.1 2 5 h2
        simp [h5] at h
      · exact False.elim (hf.2.2 1 2 (by decide) (by simp [h1])
          ⟨by simp [localRank, h1], by simp [localRank, h2]⟩)
  · generalize h1 : f (1 : Fin 6) = v1
    fin_cases v1
    · have h := hf.2.1 1 0 h1
      simp [h0] at h
    · exact False.elim (hf.1 1 h1)
    · have h2 : f 2 = 1 := hf.2.1 1 2 h1
      generalize h3 : f (3 : Fin 6) = v3
      fin_cases v3
      · have h := hf.2.1 3 0 h3
        simp [h0] at h
      · have h := hf.2.1 3 1 h3
        simp [h1] at h
      · have h := hf.2.1 3 2 h3
        simp [h2] at h
      · exact False.elim (hf.1 3 h3)
      · have h4 : f 4 = 3 := hf.2.1 3 4 h3
        generalize h5 : f (5 : Fin 6) = v5
        fin_cases v5
        · have h := hf.2.1 5 0 h5
          simp [h0] at h
        · have h := hf.2.1 5 1 h5
          simp [h1] at h
        · have h := hf.2.1 5 2 h5
          simp [h2] at h
        · have h := hf.2.1 5 3 h5
          simp [h3] at h
        · have h := hf.2.1 5 4 h5
          simp [h4] at h
        · exact False.elim (hf.1 5 h5)
        · exact False.elim (hf.2.2 0 5 (by decide) (by simp [h0])
            ⟨by simp [localRank, h0], by simp [localRank, h5]⟩)
      · have h5 : f 5 = 3 := hf.2.1 3 5 h3
        generalize h4 : f (4 : Fin 6) = v4
        fin_cases v4
        · have h := hf.2.1 4 0 h4
          simp [h0] at h
        · have h := hf.2.1 4 1 h4
          simp [h1] at h
        · have h := hf.2.1 4 2 h4
          simp [h2] at h
        · have h := hf.2.1 4 3 h4
          simp [h3] at h
        · exact False.elim (hf.1 4 h4)
        · have h := hf.2.1 4 5 h4
          simp [h5] at h
        · exact False.elim (hf.2.2 2 4 (by decide) (by simp [h2])
            ⟨by simp [localRank, h2], by simp [localRank, h4]⟩)
      · exact False.elim (hf.2.2 0 3 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h3]⟩)
    · have h3 : f 3 = 1 := hf.2.1 1 3 h1
      generalize h2 : f (2 : Fin 6) = v2
      fin_cases v2
      · have h := hf.2.1 2 0 h2
        simp [h0] at h
      · have h := hf.2.1 2 1 h2
        simp [h1] at h
      · exact False.elim (hf.1 2 h2)
      · have h := hf.2.1 2 3 h2
        simp [h3] at h
      · have h4 : f 4 = 2 := hf.2.1 2 4 h2
        exact False.elim (hf.2.2 3 4 (by decide) (by simp [h3])
          ⟨by simp [localRank, h3], by simp [localRank, h4]⟩)
      · have h5 : f 5 = 2 := hf.2.1 2 5 h2
        exact False.elim (hf.2.2 0 2 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h2]⟩)
      · exact False.elim (hf.2.2 0 2 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h2]⟩)
    · have h4 : f 4 = 1 := hf.2.1 1 4 h1
      exact False.elim (hf.2.2 0 1 (by decide) (by simp [h0])
        ⟨by simp [localRank, h0], by simp [localRank, h1]⟩)
    · have h5 : f 5 = 1 := hf.2.1 1 5 h1
      generalize h2 : f (2 : Fin 6) = v2
      fin_cases v2
      · have h := hf.2.1 2 0 h2
        simp [h0] at h
      · have h := hf.2.1 2 1 h2
        simp [h1] at h
      · exact False.elim (hf.1 2 h2)
      · have h3 : f 3 = 2 := hf.2.1 2 3 h2
        exact False.elim (hf.2.2 5 3 (by decide) (by simp [h5])
          ⟨by simp [localRank, h5], by simp [localRank, h3]⟩)
      · have h4 : f 4 = 2 := hf.2.1 2 4 h2
        exact False.elim (hf.2.2 5 4 (by decide) (by simp [h5])
          ⟨by simp [localRank, h5], by simp [localRank, h4]⟩)
      · have h := hf.2.1 2 5 h2
        simp [h5] at h
      · exact False.elim (hf.2.2 0 2 (by decide) (by simp [h0])
          ⟨by simp [localRank, h0], by simp [localRank, h2]⟩)
    · exact False.elim (hf.2.2 0 1 (by decide) (by simp [h0])
        ⟨by simp [localRank, h0], by simp [localRank, h1]⟩)


private def chosenMatching (c : Fin 3) : Fin 6 → Fin 6 :=
  (![![4, 2, 1, 5, 0, 3], ![2, 4, 0, 5, 1, 3], ![1, 0, 5, 4, 3, 2]] :
    Fin 3 → Fin 6 → Fin 6) c

private theorem chosenMatching_spec : ∀ c : Fin 3,
    Function.Involutive (chosenMatching c) ∧
    (∀ i, chosenMatching c i ≠ i) ∧
    (∀ i j, i ≠ j → chosenMatching c i ≠ j →
      ¬ (localRank i j.castSucc < localRank i (chosenMatching c i).castSucc ∧
         localRank j i.castSucc < localRank j (chosenMatching c j).castSucc)) ∧
    (∀ i, localRank i (chosenMatching c i).castSucc < 10) ∧
    (∀ i : Fin 3, 2 < localRank (i.castLE (by decide))
      (chosenMatching c (i.castLE (by decide))).castSucc ↔ i = c) := by
  unfold Function.Involutive
  decide

private def gadgetRank {α : Type*} [DecidableEq α] (G : α → α → Bool)
    (a b : α × Fin 6) : ℕ :=
  if a.1 = b.1 then localRank a.2 b.2.castSucc
  else if a.2 = b.2 ∧ a.2.val < 3 ∧ G a.1 b.1 then 2 else 10

private def Stable {α : Type*} (R : α → α → ℕ) (μ : α → α) : Prop :=
  Function.Involutive μ ∧ ∀ a b, a ≠ b → μ a ≠ b →
    ¬ ((μ a = a ∨ R a b < R a (μ a)) ∧ (μ b = b ∨ R b a < R b (μ b)))

private theorem stable_of_coloring {α : Type*} [DecidableEq α] (G : α → α → Bool)
    (c : α → Fin 3) (hc : ∀ u v, G u v → c u ≠ c v) :
    Stable (gadgetRank G) (fun a => (a.1, chosenMatching (c a.1) a.2)) := by
  constructor
  · intro a
    exact Prod.ext rfl ((chosenMatching_spec (c a.1)).1 a.2)
  · rintro ⟨u, i⟩ ⟨v, j⟩ hne hmate ⟨hi, hj⟩
    have ni := (chosenMatching_spec (c u)).2.1 i
    have nj := (chosenMatching_spec (c v)).2.1 j
    have hi' : gadgetRank G (u, i) (v, j) <
        localRank i (chosenMatching (c u) i).castSucc := by
      simpa [gadgetRank, ni] using hi
    have hj' : gadgetRank G (v, j) (u, i) <
        localRank j (chosenMatching (c v) j).castSucc := by
      simpa [gadgetRank, nj] using hj
    by_cases huv : u = v
    · subst v
      exact (chosenMatching_spec (c u)).2.2.1 i j
        (fun h => hne (Prod.ext rfl h)) (fun h => hmate (Prod.ext rfl h))
        ⟨by simpa [gadgetRank] using hi', by simpa [gadgetRank] using hj'⟩
    · have hbound := (chosenMatching_spec (c u)).2.2.2.1 i
      have hcross : i = j ∧ i.val < 3 ∧ G u v := by
        by_contra h
        simp [gadgetRank, huv, h] at hi'
        omega
      obtain ⟨rfl, hi3, hG⟩ := hcross
      let k : Fin 3 := ⟨i.val, hi3⟩
      have hik : k.castLE (by decide : 3 ≤ 6) = i := rfl
      have ei : k = c u := ((chosenMatching_spec (c u)).2.2.2.2 k).mp (by
        rw [hik]
        simpa [gadgetRank, huv, hG, hi3] using hi')
      have ej : k = c v := ((chosenMatching_spec (c v)).2.2.2.2 k).mp (by
        rw [hik]
        simp only [gadgetRank, Ne.symm huv, ite_false] at hj'
        split at hj' <;> omega)
      exact hc u v hG (ei.symm.trans ej)


private def restrictMatching {α : Type*} [DecidableEq α]
    (μ : α × Fin 6 → α × Fin 6) (u : α) (i : Fin 6) : Fin 7 :=
  if (μ (u, i)).1 = u ∧ μ (u, i) ≠ (u, i) then (μ (u, i)).2.castSucc else 6

private theorem restrictMatching_eq {α : Type*} [DecidableEq α]
    (μ : α × Fin 6 → α × Fin 6) (u : α) (i j : Fin 6) :
    restrictMatching μ u i = j.castSucc ↔ μ (u, i) = (u, j) ∧ i ≠ j := by
  unfold restrictMatching
  split
  · rename_i h
    simp only [Fin.castSucc_inj]
    constructor
    · intro he
      have hm : μ (u, i) = (u, j) := Prod.ext h.1 he
      exact ⟨hm, fun hij => h.2 (hij ▸ hm)⟩
    · rintro ⟨hm, _⟩
      exact congrArg Prod.snd hm
  · rename_i h
    constructor
    · intro he
      have := congrArg Fin.val he
      have := j.isLt
      simp only [Fin.val_castSucc] at *
      omega
    · rintro ⟨hm, hij⟩
      exfalso
      apply h
      rw [hm]
      simp [Ne.symm hij]

private theorem restrictMatching_bound {α : Type*} [DecidableEq α]
    (G : α → α → Bool) (μ : α × Fin 6 → α × Fin 6) (u : α) (i : Fin 6) :
    μ (u, i) = (u, i) ∨ localRank i (restrictMatching μ u i) ≤
      gadgetRank G (u, i) (μ (u, i)) := by
  by_cases hself : μ (u, i) = (u, i)
  · exact Or.inl hself
  right
  by_cases hu : (μ (u, i)).1 = u
  · simp [restrictMatching, hu, hself, gadgetRank]
  · have hfloor : localRank i 6 = if i.val < 3 then 2 else 10 := by
      fin_cases i <;> decide
    simp only [restrictMatching, hu, false_and, ite_false, hfloor, gadgetRank,
      Ne.symm hu, ite_false]
    split <;> split <;> omega

private theorem restrictMatching_stable {α : Type*} [DecidableEq α]
    (G : α → α → Bool) (μ : α × Fin 6 → α × Fin 6)
    (hs : Stable (gadgetRank G) μ) (u : α) : LocalMatching (restrictMatching μ u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h
    exact (restrictMatching_eq μ u i i).mp h |>.2 rfl
  · intro i j h
    obtain ⟨he, hne⟩ := (restrictMatching_eq μ u i j).mp h
    apply (restrictMatching_eq μ u j i).mpr
    exact ⟨by rw [← he, hs.1], Ne.symm hne⟩
  · rintro i j hij hm ⟨hi, hj⟩
    have hni : μ (u, i) ≠ (u, j) := fun h =>
      hm ((restrictMatching_eq μ u i j).mpr ⟨h, hij⟩)
    apply hs.2 (u, i) (u, j) (fun h => hij (congrArg Prod.snd h)) hni
    constructor
    · rcases restrictMatching_bound G μ u i with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [gadgetRank] using hi.trans_le h)
    · rcases restrictMatching_bound G μ u j with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [gadgetRank] using hj.trans_le h)

private theorem coloring_of_stable {α : Type*} [DecidableEq α]
    (G : α → α → Bool) (hG : ∀ u v, G u v = G v u)
    (μ : α × Fin 6 → α × Fin 6) (hs : Stable (gadgetRank G) μ) :
    ∃ c : α → Fin 3, ∀ u v, u ≠ v → G u v → c u ≠ c v := by
  classical
  have hall (u : α) := local_complete _ (restrictMatching_stable G μ hs u)
  have closed (u : α) (i : Fin 6) : (μ (u, i)).1 = u ∧ μ (u, i) ≠ (u, i) := by
    have hb := (hall u).1 i
    unfold restrictMatching at hb
    split at hb
    · assumption
    · simp at hb
  choose c hc using fun u => (hall u).2
  refine ⟨c, ?_⟩
  intro u v huv hGuv hcol
  let i : Fin 6 := (c u).castLE (by decide)
  have hu := closed u i
  have hv := closed v i
  have hiu : 2 < gadgetRank G (u, i) (μ (u, i)) := by
    simpa [restrictMatching, hu, gadgetRank, i] using hc u
  have hiv : 2 < gadgetRank G (v, i) (μ (v, i)) := by
    have := hc v
    rw [← hcol] at this
    simpa [restrictMatching, hv, gadgetRank, i] using this
  have hsmall : i.val < 3 := (c u).isLt
  have hGvu : G v u := by simpa [hG] using hGuv
  apply hs.2 (u, i) (v, i) (fun h => huv (congrArg Prod.fst h))
    (fun h => huv (hu.1.symm.trans (congrArg Prod.fst h)))
  exact ⟨Or.inr (by simpa [gadgetRank, huv, hsmall, hGuv] using hiu),
    Or.inr (by simpa [gadgetRank, Ne.symm huv, hsmall, hGvu] using hiv)⟩


private def instanceOf (n : ℕ) (G : Fin n → Fin n → Bool) :
    StableRoommatesWithTiesInstance :=
  (n * 6, List.ofFn fun a : Fin (n * 6) => List.ofFn fun b : Fin (n * 6) =>
    gadgetRank G (finProdFinEquiv.symm a) (finProdFinEquiv.symm b))

private theorem instanceOf_wellFormed (n : ℕ) (G : Fin n → Fin n → Bool) :
    WellFormed (instanceOf n G) := by
  simp [WellFormed, instanceOf, List.mem_ofFn]

private theorem instanceOf_rank (n : ℕ) (G : Fin n → Fin n → Bool)
    (a b : Fin n × Fin 6) :
    rank (instanceOf n G) (finProdFinEquiv a) (finProdFinEquiv b) = gadgetRank G a b := by
  simp only [rank, instanceOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    Fin.isLt, dite_true, Option.getD_some]
  change gadgetRank G (finProdFinEquiv.symm (finProdFinEquiv a))
    (finProdFinEquiv.symm (finProdFinEquiv b)) = gadgetRank G a b
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem instanceOf_feasible (n : ℕ) (G : Fin n → Fin n → Bool)
    (hG : ∀ u v, G u v = G v u) :
    StableRoommatesWithTiesFeasible (instanceOf n G) ↔
      ∃ c : Fin n → Fin 3, ∀ u v, u ≠ v → G u v → c u ≠ c v := by
  change (∃ μ : Fin (n * 6) → Fin (n * 6), Function.Involutive μ ∧
    ∀ v w, ¬ (v ≠ w ∧ μ v ≠ w ∧
      (μ v = v ∨ rank (instanceOf n G) v w < rank (instanceOf n G) v (μ v)) ∧
      (μ w = w ∨ rank (instanceOf n G) w v < rank (instanceOf n G) w (μ w)))) ↔ _
  let e : Fin n × Fin 6 ≃ Fin (n * 6) := finProdFinEquiv
  constructor
  · rintro ⟨μ, hμ, hstable⟩
    apply coloring_of_stable G hG (fun a => e.symm (μ (e a)))
    constructor
    · intro a
      change e.symm (μ (e (e.symm (μ (e a))))) = a
      rw [Equiv.apply_symm_apply, hμ (e a), Equiv.symm_apply_apply]
    · intro a b hne hm hblock
      apply hstable (e a) (e b)
      refine ⟨fun h => hne (e.injective h), ?_, ?_, ?_⟩
      · intro h
        apply hm
        simp only [h, Equiv.symm_apply_apply]
      · rcases hblock.1 with h | h
        · exact Or.inl (by simpa using congrArg e h)
        · exact Or.inr (by
            rw [← instanceOf_rank n G a b, ← instanceOf_rank n G a (e.symm (μ (e a)))] at h
            simpa only [e, Equiv.apply_symm_apply] using h)
      · rcases hblock.2 with h | h
        · exact Or.inl (by simpa using congrArg e h)
        · exact Or.inr (by
            rw [← instanceOf_rank n G b a, ← instanceOf_rank n G b (e.symm (μ (e b)))] at h
            simpa only [e, Equiv.apply_symm_apply] using h)
  · rintro ⟨c, hc⟩
    let G' (u v : Fin n) := if u = v then false else G u v
    have hs := stable_of_coloring G' c (by
      intro u v h
      by_cases huv : u = v
      · simp [G', huv] at h
      · exact hc u v huv (by simpa [G', huv] using h))
    have hRank : gadgetRank G' = gadgetRank G := by
      funext a b
      simp only [gadgetRank, G']
      split <;> simp_all
    rw [hRank] at hs
    let μ : Fin n × Fin 6 → Fin n × Fin 6 := fun a => (a.1, chosenMatching (c a.1) a.2)
    refine ⟨fun a => e (μ (e.symm a)), ?_, ?_⟩
    · intro a
      change e (μ (e.symm (e (μ (e.symm a)))) ) = a
      rw [Equiv.symm_apply_apply]
      exact (congrArg e (hs.1 (e.symm a))).trans (e.apply_symm_apply a)
    · intro a b h
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      simp only [Equiv.symm_apply_apply] at h
      apply hs.2 a b (fun he => h.1 (congrArg e he))
        (fun he => h.2.1 (congrArg e he))
      constructor
      · rcases h.2.2.1 with he | he
        · exact Or.inl (e.injective he)
        · exact Or.inr (by simpa only [e, instanceOf_rank] using he)
      · rcases h.2.2.2 with he | he
        · exact Or.inl (e.injective he)
        · exact Or.inr (by simpa only [e, instanceOf_rank] using he)


open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Word := List Bool

private def edgeTest (c e : Word) : Bool :=
  (decide ((firstFrame c).length = (firstFrame e).length) &&
    decide ((afterFrame c).length = (afterFrame e).length)) ||
  (decide ((firstFrame c).length = (afterFrame e).length) &&
    decide ((afterFrame c).length = (firstFrame e).length))

private def adjacent (w u v : Word) : Bool :=
  anyF edgeTest (delimit u ++ v) (afterFrame w)

private theorem adjacent_symm (w u v : Word) : adjacent w u v = adjacent w v u := by
  unfold adjacent anyF
  cases undelimitBlocks (afterFrame w) with
  | none => rfl
  | some es =>
    change es.any _ = es.any _
    congr 1
    funext e
    simp [edgeTest, Bool.and_comm, Bool.or_comm]

private theorem polyEdgeTest : IsPolyTime fun s => edgeTest (firstFrame s) (afterFrame s) := by
  apply MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.or
  · apply MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and
    · exact (PolyCount.length (polyFirstFrame.comp polyFirstFrame)).eq
        (PolyCount.length (polyAfterFrame.comp polyFirstFrame))
    · exact (PolyCount.length (polyFirstFrame.comp polyAfterFrame)).eq
        (PolyCount.length (polyAfterFrame.comp polyAfterFrame))
  · apply MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and
    · exact (PolyCount.length (polyFirstFrame.comp polyFirstFrame)).eq
        (PolyCount.length (polyAfterFrame.comp polyAfterFrame))
    · exact (PolyCount.length (polyFirstFrame.comp polyAfterFrame)).eq
        (PolyCount.length (polyAfterFrame.comp polyFirstFrame))

private def entry (w u : Word) (i : Fin 6) (v : Word) (j : Fin 6) : ℕ :=
  if u.length = v.length then localRank i j.castSucc
  else if i = j ∧ i.val < 3 ∧ adjacent w u v then 2 else 10

private theorem polyEntry (i j : Fin 6) : IsPolyTime fun s =>
    bitEncode (entry (afterFrame (afterFrame s)) (firstFrame s) i
      (firstFrame (afterFrame s)) j) := by
  have he := (PolyCount.length polyFirstFrame).eq
    (PolyCount.length (polyAfterFrame.comp polyFirstFrame))
  have ha : IsPolyTime fun s => adjacent (afterFrame (afterFrame s))
      (firstFrame s) (firstFrame (afterFrame s)) :=
    polyAnyF polyEdgeTest (polyPack polyFirstFrame (polyAfterFrame.comp polyFirstFrame))
      ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
  by_cases hij : i = j ∧ i.val < 3
  · obtain ⟨rfl, hi⟩ := hij
    convert polyIte he (polyConst (bitEncode (localRank i i.castSucc)))
      (polyIte ha (polyConst (bitEncode (2 : ℕ))) (polyConst (bitEncode (10 : ℕ)))) using 1
    funext s
    by_cases heq : (firstFrame s).length = (firstFrame (afterFrame s)).length <;>
      by_cases hadj : adjacent (afterFrame (afterFrame s)) (firstFrame s)
        (firstFrame (afterFrame s)) = true <;> simp [entry, hi, heq, hadj]
  · convert polyIte he (polyConst (bitEncode (localRank i j.castSucc)))
      (polyConst (bitEncode (10 : ℕ))) using 1
    funext s
    by_cases heq : (firstFrame s).length = (firstFrame (afterFrame s)).length <;>
      simp [entry, heq, show ¬ (i = j ∧ i.val < 3 ∧ adjacent (afterFrame (afterFrame s))
      (firstFrame s) (firstFrame (afterFrame s))) from fun h => hij ⟨h.1, h.2.1⟩]

private theorem polyConcat {α : Type*} (as : List α) (f : α → Word → Word)
    (hf : ∀ a ∈ as, IsPolyTime (f a)) : IsPolyTime fun w => as.flatMap fun a => f a w := by
  induction as with
  | nil => exact polyConst []
  | cons a as ih =>
    exact polyAppend (hf a (by simp)) (ih fun b hb => hf b (by simp [hb]))

private def rowBits (i : Fin 6) (u w : Word) : Word :=
  (List.range (firstFrame w).length).flatMap fun v => (List.finRange 6).flatMap fun j =>
    delimit (bitEncode (entry w u i (List.replicate v false) j))

private theorem polyRowBits (i : Fin 6) :
    IsPolyTime fun s => rowBits i (firstFrame s) (afterFrame s) := by
  have hf : IsPolyTime fun s => (List.finRange 6).flatMap fun j =>
      delimit (bitEncode (entry (afterFrame (afterFrame s))
        (firstFrame (afterFrame s)) i (firstFrame s) j)) := by
    apply polyConcat
    intro j _
    have hp := polyPack (polyAfterFrame.comp polyFirstFrame)
      (polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame))
    simpa [Function.comp_def] using (hp.comp (polyEntry i j)).comp polyDelimit
  have ht := polyTabulate
    (f := fun v c => (List.finRange 6).flatMap fun j =>
      delimit (bitEncode (entry (afterFrame c) (firstFrame c) i v j)))
    (polyAfterFrame.comp polyFirstFrame)
    (show IsPolyTime (fun s : Word => s) from ⟨Turing.idComputableInPolyTime _⟩) hf
  simpa only [rowBits, Function.comp_apply] using ht

private def matrixBits (w : Word) : Word :=
  (List.range (firstFrame w).length).flatMap fun u => (List.finRange 6).flatMap fun i =>
    delimit (rowBits i (List.replicate u false) w)

private theorem polyMatrixBits : IsPolyTime matrixBits := by
  unfold matrixBits
  apply polyTabulate (f := fun u w => (List.finRange 6).flatMap fun i =>
    delimit (rowBits i u w)) polyFirstFrame
    (show IsPolyTime (fun s : Word => s) from ⟨Turing.idComputableInPolyTime _⟩)
  apply polyConcat
  intro i _
  exact (polyRowBits i).comp polyDelimit

private def output (w : Word) : Word :=
  delimit (bitEncode ((firstFrame w).length * 6)) ++ matrixBits w

private theorem polyOutput : IsPolyTime output := by
  apply polyAppend
  · exact ((PolyCount.length polyFirstFrame).mul (.const 6)).binary.comp polyDelimit
  · exact polyMatrixBits


private def frameStep (q : Fin 3) (b : Bool) : Fin 3 × Word :=
  if b then (q, if q = 1 then [true, true, true, false] else [true, false])
  else if q = 0 then (1, [false])
  else if q = 1 then (2, [true, false]) else (1, [false])

private def reframe : Word → Word := scan frameStep (fun _ => []) 0

private def framedGraph (n : ℕ) (es : List (ℕ × ℕ)) : Word :=
  delimit (List.replicate n false) ++
    (es.map fun e => delimit (delimit (List.replicate e.1 false) ++
      List.replicate e.2 false)).flatten

private theorem reframe_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    reframe (encodeE n es) = framedGraph n es := by
  have header (n : ℕ) (r : Word) :
      scan frameStep (fun _ => []) 0 (List.replicate n true ++ false :: r) =
        delimit (List.replicate n false) ++ scan frameStep (fun _ => []) 1 r := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, scan, frameStep, delimit, ih]
  have second (v : ℕ) (r : Word) :
      scan frameStep (fun _ => []) 2 (List.replicate v true ++ false :: r) =
        delimit (List.replicate v false) ++ scan frameStep (fun _ => []) 1 r := by
    induction v with
    | zero => rfl
    | succ v ih => simp [List.replicate_succ, scan, frameStep, delimit, ih]
  have edge (u v : ℕ) (r : Word) :
      scan frameStep (fun _ => []) 1
        (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
      delimit (delimit (List.replicate u false) ++ List.replicate v false) ++
        scan frameStep (fun _ => []) 1 r := by
    induction u with
    | zero => simp [scan, frameStep, delimit, second]
    | succ u ih => simp [List.replicate_succ, scan, frameStep, delimit, ih]
  have edges (es : List (ℕ × ℕ)) :
      scan frameStep (fun _ => []) 1 (es.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
      (es.map fun e => delimit (delimit (List.replicate e.1 false) ++
        List.replicate e.2 false)).flatten := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
        edge, List.map_cons, List.flatten_cons, ih]
  unfold reframe encodeE framedGraph
  rw [header, edges]

private theorem adjacent_framedGraph (n u v : ℕ) (es : List (ℕ × ℕ)) :
    adjacent (framedGraph n es) (List.replicate u false) (List.replicate v false) =
      decide ((u, v) ∈ es ∨ (v, u) ∈ es) := by
  have hframes := undelimitBlocks_flatten_delimit (es.map fun e =>
    delimit (List.replicate e.1 false) ++ List.replicate e.2 false)
  simp only [List.map_map, Function.comp_def] at hframes
  simp only [adjacent, framedGraph, afterFrame_delimit, anyF, hframes, List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Function.comp_apply, edgeTest, firstFrame_delimit,
    afterFrame_delimit, List.length_replicate, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, he, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩


private theorem encode_grid {α : Type} [BitstringEncoding α] (n : ℕ) (f : ℕ → Fin 6 → α) :
    bitEncode (List.ofFn fun a : Fin (n * 6) =>
      f (finProdFinEquiv.symm a).1.val (finProdFinEquiv.symm a).2) =
      (List.range n).flatMap fun u => (List.finRange 6).flatMap fun i =>
        delimit (bitEncode (f u i)) := by
  rw [List.ofFn_mul]
  have he (u : Fin n) (i : Fin 6) (h) :
      (⟨u.val * 6 + i.val, h⟩ : Fin (n * 6)) = finProdFinEquiv (u, i) := by
    apply Fin.ext
    simp [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]
  simp only [he, Equiv.symm_apply_apply]
  change (((List.ofFn fun u : Fin n => List.ofFn (f u.val)).flatten.map bitEncode).map
    delimit).flatten = _
  simp only [List.map_flatten, List.flatten_flatten, List.map_map, Function.comp_def]
  rw [List.map_ofFn]
  simp only [Function.comp_def]
  have hnat (g : ℕ → Word) : List.ofFn (fun u : Fin n => g u.val) = (List.range n).map g := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp
  rw [hnat (fun u => ((List.ofFn (f u)).map fun x => delimit (bitEncode x)).flatten),
    List.flatMap_def]
  congr 1

private theorem output_eq (w : Word) :
    output w = bitEncode (instanceOf (firstFrame w).length
      (fun u v => adjacent w (List.replicate u.val false) (List.replicate v.val false))) := by
  let n := (firstFrame w).length
  let G (u v : Fin n) := adjacent w (List.replicate u.val false) (List.replicate v.val false)
  let row (u : ℕ) (i : Fin 6) := List.ofFn fun b : Fin (n * 6) =>
    entry w (List.replicate u false) i
      (List.replicate (finProdFinEquiv.symm b).1.val false) (finProdFinEquiv.symm b).2
  have hrow (u : ℕ) (i : Fin 6) : rowBits i (List.replicate u false) w = bitEncode (row u i) := by
    exact (encode_grid n (fun v j => entry w (List.replicate u false) i
      (List.replicate v false) j)).symm
  have hentry (a b : Fin n × Fin 6) :
      entry w (List.replicate a.1.val false) a.2 (List.replicate b.1.val false) b.2 =
      gadgetRank G a b := by
    simp [entry, gadgetRank, G, Fin.ext_iff]
  change delimit (bitEncode (n * 6)) ++ matrixBits w =
    delimit (bitEncode (n * 6)) ++ bitEncode (instanceOf n G).2
  congr 1
  simp only [matrixBits, hrow]
  rw [← encode_grid n row]
  congr 1
  apply congrArg List.ofFn
  funext a
  apply congrArg List.ofFn
  funext b
  exact hentry (finProdFinEquiv.symm a) (finProdFinEquiv.symm b)

private theorem output_correct (n : ℕ) (es : List (ℕ × ℕ)) :
    stableRoommatesWithTiesDec (output (framedGraph n es)) = true ↔
      (edgeGraph n es).Colorable 3 := by
  have hn : (firstFrame (framedGraph n es)).length = n := by simp [framedGraph]
  rw [output_eq, hn]
  simp only [stableRoommatesWithTiesDec, bitDecode_bitEncode, decide_eq_true_eq,
    instanceOf_wellFormed, true_and]
  rw [instanceOf_feasible _ _ (fun u v => adjacent_symm _ _ _)]
  simp only [adjacent_framedGraph, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨SimpleGraph.Coloring.mk c fun {u v} huv =>
      hc u v huv.1 huv.2⟩
  · rintro ⟨c⟩
    exact ⟨c, fun u v huv he => c.valid ⟨huv, he⟩⟩

/-- **SAT reduces to STABLE ROOMMATES WITH TIES (weak stability, complete lists).** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Ronn (1990); Cseh, Irving and Manlove (2019), Section 1. -/
public theorem satDec_polyManyOneRed_stableRoommatesWithTies :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec stableRoommatesWithTiesDec
    := by
  have correct (n : ℕ) (es : List (ℕ × ℕ))
      (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
      col3Dec (encodeE n es) = stableRoommatesWithTiesDec (output (reframe (encodeE n es))) := by
    rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, reframe_encodeE, output_correct]
    exact and_iff_right hb
  refine ⟨fun x => output (reframe (reduceCol x)),
    isPolyTime_reduceCol.comp ((polyScan frameStep (fun _ => []) 0).comp polyOutput), ?_⟩
  intro x
  rw [satDec_eq_col3Dec_reduceCol]
  cases hx : Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [reduceCol, hx, noCol]
    exact correct _ _ (by decide)
  | some φ =>
    simp only [reduceCol, hx, toCol]
    exact correct _ _ (fun e he => colSt_em_lt φ e (List.mem_reverse.mp he))

end MetaMathlibExt.Complexity.NPComplete.StableRoommatesWithTies
