/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainmentDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainment

open Cslib.Databases.ConjunctiveQueries
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : UnionOfConjunctiveQueriesContainmentInstance) :
    unionOfConjunctiveQueriesContainmentDec (bitEncode i) = true ↔
      WellFormed i ∧ UnionOfConjunctiveQueriesContainmentFeasible i := by
  simp [unionOfConjunctiveQueriesContainmentDec, bitDecode_bitEncode]

/-- The query `Q(x) ← R(x, x)`. -/
private abbrev loopQ : List ℕ × List (ℕ × List ℕ) := ([0], [(0, [0, 0])])

/-- The query `Q(x) ← R(x, y)`. -/
private abbrev edgeQ : List ℕ × List (ℕ × List ℕ) := ([0], [(0, [0, 1])])

/-- A satisfying assignment of `R(x, x)` gives one of `R(x, y)` with `y := x`. -/
private theorem loop_in_edge (D : DB) (σ : Assign) (h : Satisfies D (toCQ loopQ) σ) :
    ∃ τ : Assign, Satisfies D (toCQ edgeQ) τ ∧ (toCQ edgeQ).head.map τ = (toCQ loopQ).head.map σ :=
  ⟨fun _ => σ 0, fun a ha => by
    simp only [toCQ, List.mem_singleton] at ha
    subst ha
    simpa [toCQ] using h (0, [0, 0]) (by simp [toCQ]), rfl⟩

/-- The left union is listed first: `union₁` is the containee. -/
example : union₁ (([loopQ], [edgeQ]) : UnionOfConjunctiveQueriesContainmentInstance) =
    [⟨[0], [(0, [0, 0])]⟩] := rfl

/-- `{R(x, x)}` is contained in `{R(x, y)}`. -/
example : unionOfConjunctiveQueriesContainmentDec (bitEncode (([loopQ], [edgeQ]) :
    UnionOfConjunctiveQueriesContainmentInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed union₁ union₂ toCQ; decide, ?_⟩
  intro D σ Q hQ hs
  simp only [union₁, List.map_cons, List.map_nil, List.mem_singleton] at hQ
  subst hQ
  obtain ⟨τ, hτ, hh⟩ := loop_in_edge D σ hs
  exact ⟨toCQ edgeQ, by simp [union₂], τ, hτ, hh⟩

/-- On the database `R = {(0, 1)}`, `R(x, y)` has the answer `0` and `R(x, x)` has none. -/
private theorem edge_loop_infeasible :
    ¬ UnionOfConjunctiveQueriesContainmentFeasible (([edgeQ], [loopQ]) :
      UnionOfConjunctiveQueriesContainmentInstance) := by
  intro h
  obtain ⟨Q', hQ', τ, hτ, -⟩ := h (fun _ => {[0, 1]}) id (toCQ edgeQ) (by simp [union₁])
    (fun a ha => by simp [toCQ] at ha; subst ha; simp)
  simp only [union₂, List.map_cons, List.map_nil, List.mem_singleton] at hQ'
  subst hQ'
  have := hτ (0, [0, 0]) (by simp [toCQ])
  simp at this
  omega

/-- The decision problem rejects the well-formed pair with the containment reversed. -/
example : WellFormed (([edgeQ], [loopQ]) : UnionOfConjunctiveQueriesContainmentInstance) ∧
    unionOfConjunctiveQueriesContainmentDec (bitEncode (([edgeQ], [loopQ]) :
      UnionOfConjunctiveQueriesContainmentInstance)) = false :=
  ⟨by unfold WellFormed union₁ union₂ toCQ; decide,
    by simp [unionOfConjunctiveQueriesContainmentDec, bitDecode_bitEncode, edge_loop_infeasible]⟩

/-- Each query of the left union may match a different query of the right union:
`{R(x, y)}` is contained in `{R(x, x), R(x, y)}`. -/
example : UnionOfConjunctiveQueriesContainmentFeasible (([edgeQ], [loopQ, edgeQ]) :
    UnionOfConjunctiveQueriesContainmentInstance) := by
  intro D σ Q hQ hs
  simp only [union₁, List.map_cons, List.map_nil, List.mem_singleton] at hQ
  subst hQ
  exact ⟨toCQ edgeQ, by simp [union₂], σ, hs, rfl⟩

/-- An empty left union is contained in anything, but well-formedness requires both unions to
be nonempty. -/
example : UnionOfConjunctiveQueriesContainmentFeasible (([], [loopQ]) :
      UnionOfConjunctiveQueriesContainmentInstance) ∧
    ¬ WellFormed (([], [loopQ]) : UnionOfConjunctiveQueriesContainmentInstance) :=
  ⟨fun _ _ Q hQ => by simp [union₁] at hQ, fun h => h.1 rfl⟩

/-- Malformed: heads of different lengths, and a head variable missing from the body. -/
example : ¬ WellFormed (([loopQ], [([0, 1], [(0, [0, 1])])]) :
      UnionOfConjunctiveQueriesContainmentInstance) ∧
    ¬ WellFormed (([loopQ], [([5], [(0, [0, 1])])]) :
      UnionOfConjunctiveQueriesContainmentInstance) := by
  constructor <;> (unfold WellFormed union₁ union₂ toCQ; decide)

/-- The containment `{R(x, x)} ⊆ {R(x, y)}` also holds for the unions embedded as queries with
constants, and the reversed containment fails there too. -/
example :
    Cslib.Databases.ConjunctiveQueries.WithConstants.UContained
        ([toCQ loopQ].map Cslib.Databases.ConjunctiveQueries.WithConstants.ofCQ)
        ([toCQ edgeQ].map Cslib.Databases.ConjunctiveQueries.WithConstants.ofCQ) ∧
      ¬ Cslib.Databases.ConjunctiveQueries.WithConstants.UContained
        ([toCQ edgeQ].map Cslib.Databases.ConjunctiveQueries.WithConstants.ofCQ)
        ([toCQ loopQ].map Cslib.Databases.ConjunctiveQueries.WithConstants.ofCQ) := by
  refine ⟨(unionContained_iff_uContained _ _).1 fun D σ Q hQ hs => ?_, fun h =>
    edge_loop_infeasible ((unionContained_iff_uContained _ _).2 h)⟩
  simp only [List.mem_singleton] at hQ
  subst hQ
  obtain ⟨τ, hτ, hh⟩ := loop_in_edge D σ hs
  exact ⟨toCQ edgeQ, by simp, τ, hτ, hh⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unionOfConjunctiveQueriesContainmentDec [true] = false := by
  have h : bitDecode (α := UnionOfConjunctiveQueriesContainmentInstance) [true] = none := rfl
  simp [unionOfConjunctiveQueriesContainmentDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainment
