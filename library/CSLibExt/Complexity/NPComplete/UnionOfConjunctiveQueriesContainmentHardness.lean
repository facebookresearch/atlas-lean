/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainmentDefs
import CSLibExt.Complexity.NPComplete.ConjunctiveQueryContainmentSatDecPolyManyOneRedConjunctiveQueryContainment
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to containment of unions of conjunctive queries

Compose the reduction to conjunctive query containment with the map `(Q, Q') ↦ ([Q], [Q'])`.
Each singleton list needs just one frame around its query. We wrap the raw fields rather than
re-encoding decoded queries, so the same argument covers noncanonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainment

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open ConjunctiveQueryContainment (ConjunctiveQueryContainmentInstance query₁ query₂
  ConjunctiveQueryContainmentFeasible conjunctiveQueryContainmentDec
  satDec_polyManyOneRed_conjunctiveQueryContainment)

-- Without a complete first frame there is no pair. The empty output also fails pair decoding.
private def singletonBits (x : List Bool) : List Bool :=
  if (undelimit x).isSome then delimit (delimit (firstFrame x)) ++ delimit (afterFrame x)
  else []

private theorem decode_singletonBits {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x : List Bool) :
    bitDecode (α := List α × List β) (singletonBits x) =
      (bitDecode (α := α × β) x).map fun i => ([i.1], [i.2]) := by
  have single (γ : Type) [BitstringEncoding γ] (p : List Bool) :
      bitDecode (α := List γ) (delimit p) = (bitDecode (α := γ) p).map fun a => [a] := by
    have h := decode_list_delimit (α := γ) p []
    rw [List.append_nil] at h
    rw [h]
    cases bitDecode (α := γ) p <;> rfl
  rw [singletonBits, bitDecode_prod_eq (α := α) (β := β)]
  rcases h : undelimit x with _ | ⟨p, r⟩
  · rfl
  · rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h, firstFrame_delimit,
      afterFrame_delimit]
    simp only [Option.isSome_some, ↓reduceIte, bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, single]
    cases bitDecode (α := α) p <;> cases bitDecode (α := β) r <;> rfl

private theorem wellFormed_singletons (i : ConjunctiveQueryContainmentInstance) :
    WellFormed ([i.1], [i.2]) ↔ ConjunctiveQueryContainment.WellFormed i := by
  have h₁ : union₁ ([i.1], [i.2]) = [query₁ i] := rfl
  have h₂ : union₂ ([i.1], [i.2]) = [query₂ i] := rfl
  rw [WellFormed, h₁, h₂, ConjunctiveQueryContainment.WellFormed]
  simp [List.mem_append]
  grind

private theorem feasible_singletons (i : ConjunctiveQueryContainmentInstance) :
    UnionOfConjunctiveQueriesContainmentFeasible ([i.1], [i.2]) ↔
      ConjunctiveQueryContainmentFeasible i := by
  change UnionContained [query₁ i] [query₂ i] ↔ _
  simp [UnionContained, ConjunctiveQueryContainmentFeasible,
    Cslib.Databases.ConjunctiveQueries.Contained]

/-- **SAT reduces to UNION OF CONJUNCTIVE QUERIES CONTAINMENT.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Sagiv and Yannakakis (1980); Abo Khamis, Kolaitis, Ngo and
Suciu (2020), Section 1. -/
public theorem satDec_polyManyOneRed_unionOfConjunctiveQueriesContainment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unionOfConjunctiveQueriesContainmentDec
    := by
  apply Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_conjunctiveQueryContainment
  refine ⟨singletonBits, ?_, ?_⟩
  · exact polyIte polyUndelimitIsSome
      (polyPack (polyFirstFrame.comp polyDelimit) (polyAfterFrame.comp polyDelimit)) (polyConst [])
  · intro x
    rw [Bool.eq_iff_iff, conjunctiveQueryContainmentDec, unionOfConjunctiveQueriesContainmentDec,
      decode_singletonBits]
    cases bitDecode (α := ConjunctiveQueryContainmentInstance) x with
    | none => rfl
    | some i => simp [wellFormed_singletons, feasible_singletons]

end MetaMathlibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainment
