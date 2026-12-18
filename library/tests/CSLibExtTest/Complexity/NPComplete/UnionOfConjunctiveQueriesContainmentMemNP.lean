/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainmentMemNP

/-!
# UNION OF CONJUNCTIVE QUERIES CONTAINMENT NP membership tests

The tests decide a union whose two queries are both contained in the second query of the other
union, a failed containment, a malformed instance and an undecodable bit string, and they extract
the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnionOfConjunctiveQueriesContainmentMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainment
open Cslib.Databases.ConjunctiveQueries

-- `Q(x) ← R(x, x)`.
private abbrev loopQ : List ℕ × List (ℕ × List ℕ) := ([0], [(0, [0, 0])])

-- `Q(x) ← R(x, y)`.
private abbrev edgeQ : List ℕ × List (ℕ × List ℕ) := ([0], [(0, [0, 1])])

-- `Q(x) ← R(x, y), S(y)`.
private abbrev markedQ : List ℕ × List (ℕ × List ℕ) := ([0], [(0, [0, 1]), (1, [1])])

-- `Q(x) ← S(x)`.
private abbrev selfQ : List ℕ × List (ℕ × List ℕ) := ([0], [(1, [0])])

-- `{R(x, x), R(x, y) ∧ S(y)} ⊆ {S(x), R(x, y)}`: `R(x, x)` and `R(x, y) ∧ S(y)` are both contained
-- in `R(x, y)`, the second query of the right union.
private def yes : UnionOfConjunctiveQueriesContainmentInstance := ([loopQ, markedQ], [selfQ, edgeQ])

-- `{R(x, y)} ⊆ {R(x, x)}` fails.
private def no : UnionOfConjunctiveQueriesContainmentInstance := ([edgeQ], [loopQ])

/-- A homomorphism from `Q'` to `Q` gives the containment of `Q` in the union `U₂` that lists
`Q'`. -/
private theorem matched_of_hom {Q Q' : CQ} {U₂ : List CQ} (hQ' : Q' ∈ U₂) (h : ℕ → ℕ)
    (hh : Hom Q' Q h) (D : DB) (σ : Assign) (hs : Satisfies D Q σ) :
    ∃ Q'' ∈ U₂, ∃ τ : Assign, Satisfies D Q'' τ ∧ Q''.head.map τ = Q.head.map σ := by
  obtain ⟨τ, hτ, he⟩ := (contained_iff_hom Q Q').2 ⟨h, hh⟩ D σ hs
  exact ⟨Q', hQ', τ, hτ, he⟩

private theorem yes_accepted : unionOfConjunctiveQueriesContainmentDec (bitEncode yes) = true := by
  classical
  simp only [unionOfConjunctiveQueriesContainmentDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed union₁ union₂ toCQ yes; decide, ?_⟩
  intro D σ Q hQ hs
  have he : toCQ edgeQ ∈ union₂ yes := by simp [yes, union₂]
  simp only [yes, union₁, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hQ
  rcases hQ with rfl | rfl
  · exact matched_of_hom he (fun _ => 0) (by unfold Hom toCQ; decide) D σ hs
  · exact matched_of_hom he id (by unfold Hom toCQ; decide) D σ hs

-- Adapted from the private `edge_loop_infeasible` of the tests
-- `UnionOfConjunctiveQueriesContainmentDefs.lean`, as are the fixtures `loopQ` and `edgeQ` (copied
-- from the private fixtures of the same names there) and the malformed-instance example below
-- (from the malformed example there).
/-- On the database `R = {(0, 1)}`, `R(x, y)` has the answer `0` and `R(x, x)` has none. -/
private theorem no_rejected : unionOfConjunctiveQueriesContainmentDec (bitEncode no) = false := by
  classical
  simp only [unionOfConjunctiveQueriesContainmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, h⟩
  obtain ⟨Q', hQ', τ, hτ, -⟩ := h (fun _ => {[0, 1]}) id (toCQ edgeQ) (by simp [no, union₁])
    (fun a ha => by simp [toCQ] at ha; subst ha; simp)
  simp only [no, union₂, List.map_cons, List.map_nil, List.mem_singleton] at hQ'
  subst hQ'
  have := hτ (0, [0, 0]) (by simp [toCQ])
  simp at this
  omega

-- A head variable that occurs in no atom of its query makes the instance malformed.
example : unionOfConjunctiveQueriesContainmentDec
    (bitEncode (([loopQ], [([2], [(0, [0, 1])])]) :
      UnionOfConjunctiveQueriesContainmentInstance)) = false := by
  classical
  simp only [unionOfConjunctiveQueriesContainmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd hw (by unfold WellFormed union₁ union₂ toCQ; decide)

-- The last two examples are adapted from the tests `ConjunctiveBooleanQueryMemNP.lean`.
example : unionOfConjunctiveQueriesContainmentDec [true] = false := by
  have hd : bitDecode (α := UnionOfConjunctiveQueriesContainmentInstance) [true] = none := rfl
  simp [unionOfConjunctiveQueriesContainmentDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yes).length ∧ R (bitEncode yes, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode no).length →
      R (bitEncode no, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := unionOfConjunctiveQueriesContainment_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode no, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [no_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.UnionOfConjunctiveQueriesContainmentMemNP
