/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConjunctiveQueryContainmentDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryContainment

open Cslib.Databases.ConjunctiveQueries
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ConjunctiveQueryContainmentInstance) :
    conjunctiveQueryContainmentDec (bitEncode i) = true ↔
      WellFormed i ∧ ConjunctiveQueryContainmentFeasible i := by
  simp [conjunctiveQueryContainmentDec, bitDecode_bitEncode]

/-- The query `Q(x) ← R(x, x)`. -/
private abbrev loopQ : List ℕ × List (ℕ × List ℕ) := ([0], [(0, [0, 0])])

/-- The query `Q(x) ← R(x, y)`. -/
private abbrev edgeQ : List ℕ × List (ℕ × List ℕ) := ([0], [(0, [0, 1])])

/-- The first query of an instance is the containee and the second the container. -/
example : query₁ ((loopQ, edgeQ) : ConjunctiveQueryContainmentInstance) = ⟨[0], [(0, [0, 0])]⟩ ∧
    query₂ ((loopQ, edgeQ) : ConjunctiveQueryContainmentInstance) = ⟨[0], [(0, [0, 1])]⟩ :=
  ⟨rfl, rfl⟩

/-- Every answer of `R(x, x)` is an answer of `R(x, y)`: the homomorphism sends `y` to `x`. -/
example : conjunctiveQueryContainmentDec (bitEncode ((loopQ, edgeQ) :
    ConjunctiveQueryContainmentInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed query₁ query₂; decide, ?_⟩
  refine (contained_iff_hom _ _).2 ⟨fun _ => 0, rfl, ?_⟩
  intro a ha
  simp only [query₂, List.mem_singleton] at ha
  subst ha
  simp [query₁]

/-- An answer of `R(x, y)` need not be an answer of `R(x, x)`: a homomorphism fixing the head
would have to send `R(x, x)` to `R(x, y)`. -/
private theorem edge_loop_infeasible :
    ¬ ConjunctiveQueryContainmentFeasible
      ((edgeQ, loopQ) : ConjunctiveQueryContainmentInstance) := by
  rintro hc
  obtain ⟨h, hh, hb⟩ := (contained_iff_hom _ _).1 hc
  have h0 : h 0 = 0 := by simpa [query₁, query₂] using hh
  have := hb (0, [0, 0]) (by simp [query₂])
  simp [query₁, h0] at this

/-- The decision problem rejects the well-formed pair with the containment reversed. -/
example : WellFormed ((edgeQ, loopQ) : ConjunctiveQueryContainmentInstance) ∧
    conjunctiveQueryContainmentDec (bitEncode ((edgeQ, loopQ) :
      ConjunctiveQueryContainmentInstance)) = false :=
  ⟨by unfold WellFormed query₁ query₂; decide,
    by simp [conjunctiveQueryContainmentDec, bitDecode_bitEncode, edge_loop_infeasible]⟩

/-- A head variable missing from the body makes the container unsafe; containment still holds,
since nothing constrains that variable, but the instance is malformed. -/
example : ConjunctiveQueryContainmentFeasible (((loopQ, ([7], [])) :
      ConjunctiveQueryContainmentInstance)) ∧
    ¬ WellFormed ((loopQ, ([7], [])) : ConjunctiveQueryContainmentInstance) :=
  ⟨(contained_iff_hom _ _).2 ⟨fun _ => 0, rfl, fun a ha => by simp [query₂] at ha⟩,
    by unfold WellFormed query₁ query₂; decide⟩

/-- Malformed: the relation `0` used with arities `2` and `1`, and heads of different lengths. -/
example : ¬ WellFormed ((loopQ, ([0], [(0, [0])])) : ConjunctiveQueryContainmentInstance) ∧
    ¬ WellFormed ((loopQ, ([0, 1], [(0, [0, 1])])) : ConjunctiveQueryContainmentInstance) := by
  constructor <;> (unfold WellFormed query₁ query₂; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : conjunctiveQueryContainmentDec [true] = false := by
  have h : bitDecode (α := ConjunctiveQueryContainmentInstance) [true] = none := rfl
  simp [conjunctiveQueryContainmentDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryContainment
