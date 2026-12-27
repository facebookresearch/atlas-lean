/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConjunctiveQueryContainmentMemNP

/-!
# CONJUNCTIVE QUERY CONTAINMENT NP membership tests

The tests check positive and negative well-formed instances (including multi-atom queries, Boolean
queries, empty bodies, zero-ary relations, and a noncanonical binary payload), malformed instances
(arity mismatch, head-length mismatch, and unsafe head variables), an undecodable bit string, and
extraction of the polynomial-time verifier provided by `conjunctiveQueryContainment_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.ConjunctiveQueryContainmentMemNP

open Cslib.Databases.ConjunctiveQueries
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryContainment

-- `Q₁(x) ← R(x, x)` and `Q₂(x) ← R(x, y)`.
private abbrev loopQ : List ℕ × List (ℕ × List ℕ) := ([0], [(0, [0, 0])])
private abbrev edgeQ : List ℕ × List (ℕ × List ℕ) := ([0], [(0, [0, 1])])

private def loopInEdge : ConjunctiveQueryContainmentInstance := (loopQ, edgeQ)
private def edgeInLoop : ConjunctiveQueryContainmentInstance := (edgeQ, loopQ)

private theorem loopInEdge_accepted :
    conjunctiveQueryContainmentDec (bitEncode loopInEdge) = true := by
  classical
  simp only [conjunctiveQueryContainmentDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed query₁ query₂ loopInEdge; decide,
    (contained_iff_hom _ _).2 ⟨fun _ => 0, rfl, ?_⟩⟩
  intro a ha
  simp only [query₂, loopInEdge, List.mem_singleton] at ha
  subst ha
  simp [query₁, loopInEdge]

private theorem edgeInLoop_rejected :
    conjunctiveQueryContainmentDec (bitEncode edgeInLoop) = false := by
  classical
  simp only [conjunctiveQueryContainmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, hc⟩
  obtain ⟨h, hh, hb⟩ := (contained_iff_hom _ _).1 hc
  have h0 : h 0 = 0 := by simpa [query₁, query₂, edgeInLoop] using hh
  have := hb (0, [0, 0]) (by simp [query₂, edgeInLoop])
  simp [query₁, edgeInLoop, h0] at this

-- Multi-atom containment: `Q₁(x) ← R(x, x)` is contained in `Q₂(x) ← R(x, y), R(y, z)` by
-- sending every variable to `x`.
example : conjunctiveQueryContainmentDec (bitEncode
    ((loopQ, ([0], [(0, [0, 1]), (0, [1, 2])])) :
      ConjunctiveQueryContainmentInstance)) = true := by
  classical
  simp only [conjunctiveQueryContainmentDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed query₁ query₂; decide,
    (contained_iff_hom _ _).2 ⟨fun _ => 0, rfl, ?_⟩⟩
  intro a ha
  simp only [query₂, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> simp [query₁]

-- Degenerate cases: both queries empty, empty `Q₂` body with nonempty `Q₁` body, empty `Q₁` body
-- with nonempty `Q₂` body, and zero-ary relation atoms.
example : conjunctiveQueryContainmentDec
    (bitEncode ((([], []), ([], [])) : ConjunctiveQueryContainmentInstance)) = true := by
  classical
  simp only [conjunctiveQueryContainmentDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed query₁ query₂; decide,
    (contained_iff_hom _ _).2 ⟨id, rfl, by simp [query₂]⟩⟩

example : conjunctiveQueryContainmentDec
    (bitEncode ((([], [(0, [0])]), ([], [])) : ConjunctiveQueryContainmentInstance)) = true := by
  classical
  simp only [conjunctiveQueryContainmentDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed query₁ query₂; decide,
    (contained_iff_hom _ _).2 ⟨id, rfl, by simp [query₂]⟩⟩

example : conjunctiveQueryContainmentDec
    (bitEncode ((([], []), ([], [(0, [0])])) : ConjunctiveQueryContainmentInstance)) = false := by
  classical
  simp only [conjunctiveQueryContainmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, hc⟩
  obtain ⟨h, -, hb⟩ := (contained_iff_hom _ _).1 hc
  have := hb (0, [0]) (by simp [query₂])
  simp [query₁] at this

example : conjunctiveQueryContainmentDec
    (bitEncode ((([], [(0, [])]), ([], [(0, [])])) :
      ConjunctiveQueryContainmentInstance)) = true := by
  classical
  simp only [conjunctiveQueryContainmentDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed query₁ query₂; decide,
    (contained_iff_hom _ _).2 ⟨id, rfl, ?_⟩⟩
  intro a ha
  simp only [query₂, List.mem_singleton] at ha
  subst ha
  simp [query₁]

-- Malformed instances: arity mismatch across queries, arity mismatch within one query,
-- head-length mismatch, and unsafe head variables.
example : conjunctiveQueryContainmentDec
    (bitEncode ((loopQ, ([0], [(0, [0])])) : ConjunctiveQueryContainmentInstance)) = false := by
  classical
  simp only [conjunctiveQueryContainmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd hw (by unfold WellFormed query₁ query₂; decide)

example : conjunctiveQueryContainmentDec
    (bitEncode ((([], [(0, [0]), (0, [0, 1])]), ([], [])) :
      ConjunctiveQueryContainmentInstance)) = false := by
  classical
  simp only [conjunctiveQueryContainmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd hw (by unfold WellFormed query₁ query₂; decide)

example : conjunctiveQueryContainmentDec
    (bitEncode ((loopQ, ([0, 0], [(0, [0, 0])])) :
      ConjunctiveQueryContainmentInstance)) = false := by
  classical
  simp only [conjunctiveQueryContainmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd hw (by unfold WellFormed query₁ query₂; decide)

example : conjunctiveQueryContainmentDec
    (bitEncode ((loopQ, ([7], [])) : ConjunctiveQueryContainmentInstance)) = false := by
  classical
  simp only [conjunctiveQueryContainmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd hw (by unfold WellFormed query₁ query₂; decide)

example : conjunctiveQueryContainmentDec
    (bitEncode ((([7], [(0, [0])]), ([0], [(0, [0])])) :
      ConjunctiveQueryContainmentInstance)) = false := by
  classical
  simp only [conjunctiveQueryContainmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd hw (by unfold WellFormed query₁ query₂; decide)

-- Repeated head variable in `Q₂` cannot map to two distinct head variables in `Q₁`.
example : conjunctiveQueryContainmentDec
    (bitEncode ((([0, 1], [(0, [0, 1])]), ([0, 0], [(0, [0, 0])])) :
      ConjunctiveQueryContainmentInstance)) = false := by
  classical
  simp only [conjunctiveQueryContainmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, hc⟩
  obtain ⟨h, hh, -⟩ := (contained_iff_hom _ _).1 hc
  simp only [query₁, query₂, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hh
  omega

-- Noncanonical natural-number payload: `[false]` decodes as `2`, while
-- `bitEncode 2 = [false, true]`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∃ x : List Bool,
      bitDecode (α := ConjunctiveQueryContainmentInstance) x =
        some (([], [(2, [])]), ([], [(2, [])])) ∧
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true := by
  obtain ⟨p, R, hR, h⟩ := conjunctiveQueryContainment_mem_NP
  let rawAtom : List Bool := delimit [false] ++ []
  let rawQ : List Bool := delimit [] ++ delimit rawAtom
  let rawX : List Bool := delimit rawQ ++ rawQ
  have hdec : bitDecode (α := ConjunctiveQueryContainmentInstance) rawX =
      some (([], [(2, [])]), ([], [(2, [])])) := by
    decide
  have hacc : conjunctiveQueryContainmentDec rawX = true := by
    classical
    simp only [conjunctiveQueryContainmentDec, hdec, decide_eq_true_eq]
    refine ⟨by unfold WellFormed query₁ query₂; decide,
      (contained_iff_hom _ _).2 ⟨id, rfl, ?_⟩⟩
    intro a ha
    simp only [query₂, List.mem_singleton] at ha
    subst ha
    simp [query₁]
  exact ⟨p, R, hR, rawX, hdec, (h rawX).mp hacc⟩

-- Undecodable bit string is rejected.
example : conjunctiveQueryContainmentDec [true] = false := by
  have hd : bitDecode (α := ConjunctiveQueryContainmentInstance) [true] = none := rfl
  simp [conjunctiveQueryContainmentDec, hd]

-- Extract the polynomial-time verifier from `conjunctiveQueryContainment_mem_NP`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode loopInEdge).length ∧
      R (bitEncode loopInEdge, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode edgeInLoop).length →
      R (bitEncode edgeInLoop, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := conjunctiveQueryContainment_mem_NP
  refine ⟨p, R, hR, (h _).mp loopInEdge_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode edgeInLoop, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [edgeInLoop_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ConjunctiveQueryContainmentMemNP
