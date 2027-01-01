/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.GridTau

namespace GridTauTest

open Cslib.Modal Cslib.Modal.GridTauTwo Cslib.Modal.GridTau

/-- The formula τ uses 45 letters. -/
example : tauLabels.length = 45 := by decide

/-- The 45 letters of τ are distinct. -/
example : tauLabels.Nodup := by decide

set_option maxRecDepth 20000 in
/-- There are `45 * 44` ordered pairs of distinct letters. -/
example : tauLabelPairs.length = 45 * 44 := by decide

/-- τ is the conjunction of its four clauses, in order, the first being the exactly-one clause. -/
example : modalGridTau = conjoin [exactlyOneTau, clauseP, clauseATau, clauseE] :=
  rfl

/-- The third clause: `A i j` is followed by `P (i + 1) (j + 1)` and the three letters `E i j k`. -/
example : clauseATau = conjoin (allFin3.flatMap fun i => allFin3.map fun j =>
    followedBy (GridLabel.A i j) [GridLabel.P (succ3 i) (succ3 j), GridLabel.E i j 0,
      GridLabel.E i j 1, GridLabel.E i j 2]) :=
  rfl

/-- A one-world model in which no world is accessible and no letter is true. -/
def emptyModel : KripkeModel Unit GridLabel where
  nonempty_world := ⟨()⟩
  rel _ _ := False
  valuation _ _ := False

/-- At a world where no letter holds, τ fails: its first clause asks for one of the 45 letters. -/
example : ¬ emptyModel.Satisfies () modalGridTau := by
  rw [modalGridTau, satisfies_conjoin]
  intro h
  have h1 := h exactlyOneTau (by simp)
  rw [exactlyOneTau, KripkeModel.satisfies_and, satisfies_disjoin] at h1
  obtain ⟨⟨φ, hφ, hsat⟩, -⟩ := h1
  obtain ⟨Q, -, rfl⟩ := List.mem_map.mp hφ
  exact hsat

/-- With no successors, "`E 0 0 0` is followed by `A 0 0`" holds exactly where `E 0 0 0` fails. -/
example (M : KripkeModel Unit GridLabel) (hM : ∀ w v, ¬ M.rel w v) :
    M.Satisfies () (followedBy (GridLabel.E 0 0 0) [GridLabel.A 0 0]) ↔
      ¬ M.valuation () (GridLabel.E 0 0 0) := by
  rw [satisfies_followedBy]
  constructor
  · intro h hE
    obtain ⟨v, hv, -⟩ := (h hE).1 (GridLabel.A 0 0) (List.mem_singleton_self _)
    exact hM () v hv
  · intro h hE
    exact absurd hE h

/-- A two-world model: the world `false` carries `E 0 0 0`, the world `true` carries `A 0 0`, and
`false` sees `true`. There "`E 0 0 0` is followed by `A 0 0`" holds at every world. -/
example : (⟨⟨false⟩, fun w v => w = false ∧ v = true,
    fun w Q => (w = false ∧ Q = GridLabel.E 0 0 0) ∨ (w = true ∧ Q = GridLabel.A 0 0)⟩ :
      KripkeModel Bool GridLabel).Valid (followedBy (GridLabel.E 0 0 0) [GridLabel.A 0 0]) := by
  rw [valid_followedBy_iff]
  decide

end GridTauTest
