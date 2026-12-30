/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemesMemNP

/-!
# Tests for membership of strong inequivalence for monadic recursion schemes in NP

One polynomial-time verifier with one length bound must accept some short certificate for pairs
of schemes whose values differ or of which only one stops, and no certificate for equivalent,
malformed or undecodable inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemesMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemes

private abbrev Instance := StrongInequivalenceForMonadicRecursionSchemesInstance

/-- `g₀ x = if p₀ x then x else a g₀ b x`, for function symbols `a` and `b`. -/
private abbrev nest (a b : ℕ) : RecursionScheme :=
  [(0, [], [(false, a), (true, 0), (false, b)])]

/-- `g₀ x = g₀ x`, which defines no value. -/
private abbrev stuck : RecursionScheme := [(0, [(true, 0)], [(true, 0)])]

/-- The function symbols put their index in front of a word. -/
private abbrev prepend (a : ℕ) (x : List ℕ) : List ℕ := a :: x

/-- The predicates hold on the nonempty words. -/
private abbrev nonempty (_ : ℕ) (x : List ℕ) : Bool := !x.isEmpty

private theorem dec_bitEncode (i : Instance) :
    strongInequivalenceForMonadicRecursionSchemesDec (bitEncode i) = true ↔
      WellFormed i ∧ StrongInequivalenceForMonadicRecursionSchemesFeasible i := by
  simp [strongInequivalenceForMonadicRecursionSchemesDec, bitDecode_bitEncode]

/-- On the empty word, `nest a b` calls itself once and gives the word `a b`. -/
private theorem nest_defines (a b : ℕ) : DefinesValue (nest a b) prepend nonempty 0 [] [a, b] :=
  .defined 0 0 _ _ [] [] [] _ rfl (.nil _) <| .base a _ _ _ <|
    .defined 0 0 _ _ _ _ [b] _ rfl (.base b [] _ _ (.nil _)) (.nil _)

private theorem stuck_undefined {D : Type} {F : ℕ → D → D} {P : ℕ → D → Bool} {x v : D} :
    ¬ DefinesValue stuck F P 0 x v := by
  suffices H : ∀ w, Computes stuck F P w x v → w ≠ [(true, 0)] from fun h => H _ h rfl
  intro w h
  induction h with
  | nil => simp
  | base => simp
  | defined k j α β w x y z hs _ _ _ ih =>
    rintro he
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ w = [] := by simpa using he
    obtain ⟨-, rfl, rfl⟩ : 0 = j ∧ [(true, 0)] = α ∧ [(true, 0)] = β := by simpa using hs
    exact ih (ite_self _)

private theorem nest_nest : StrongInequivalenceForMonadicRecursionSchemesFeasible
    (2, 1, 1, 0, nest 0 1, nest 1 0) :=
  ⟨List ℕ, prepend, nonempty, [], .inl ⟨_, _, nest_defines 0 1, nest_defines 1 0, by decide⟩⟩

private theorem nest_stuck : StrongInequivalenceForMonadicRecursionSchemesFeasible
    (2, 1, 1, 0, nest 0 1, stuck) :=
  ⟨List ℕ, prepend, nonempty, [], .inr (.inl ⟨⟨_, nest_defines 0 1⟩, fun ⟨_, h⟩ =>
    stuck_undefined h⟩)⟩

private theorem stuck_nest : StrongInequivalenceForMonadicRecursionSchemesFeasible
    (2, 1, 1, 0, stuck, nest 0 1) :=
  ⟨List ℕ, prepend, nonempty, [], .inr (.inr ⟨fun ⟨_, h⟩ => stuck_undefined h,
    _, nest_defines 0 1⟩)⟩

private theorem stuck_stuck : ¬ StrongInequivalenceForMonadicRecursionSchemesFeasible
    (2, 1, 1, 0, stuck, stuck) := by
  rintro ⟨D, F, P, x, ⟨v, w, hv, -⟩ | ⟨⟨v, hv⟩, -⟩ | ⟨-, v, hv⟩⟩ <;> exact stuck_undefined hv

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ i ∈ ([(2, 1, 1, 0, nest 0 1, nest 1 0), (2, 1, 1, 0, nest 0 1, stuck),
        (2, 1, 1, 0, stuck, nest 0 1)] : List Instance),
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w) = true) ∧
    ∀ x ∈ [bitEncode ((2, 1, 1, 0, stuck, stuck) : Instance),
        bitEncode ((1, 1, 1, 0, nest 0 1, nest 1 0) : Instance), [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := strongInequivalenceForMonadicRecursionSchemes_mem_NP
  refine ⟨p, R, hR, fun i hi => (h (bitEncode i)).mp ((dec_bitEncode i).mpr ?_), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨by unfold WellFormed IsScheme IsLinearWord; decide, nest_nest⟩
    · exact ⟨by unfold WellFormed IsScheme IsLinearWord; decide, nest_stuck⟩
    · exact ⟨by unfold WellFormed IsScheme IsLinearWord; decide, stuck_nest⟩
  · intro x hx w hw
    by_contra hv
    have hx' := (h x).mpr ⟨w, hw, by simpa using hv⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact stuck_stuck ((dec_bitEncode _).mp hx').2
    · refine absurd ((dec_bitEncode _).mp hx').1 ?_
      unfold WellFormed IsScheme IsLinearWord
      decide
    · have hd : bitDecode (α := Instance) [true] = none := rfl
      simp [strongInequivalenceForMonadicRecursionSchemesDec, hd] at hx'

end CSLibExtTest.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemesMemNP
