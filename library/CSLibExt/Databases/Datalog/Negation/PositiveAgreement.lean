/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.Negation.Syntax
public import CSLibExt.Databases.Datalog.Negation.Grounding
public import CSLibExt.Databases.Datalog.Negation.Gamma
public import CSLibExt.Databases.Datalog.Fixpoint
public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import Mathlib.Data.Finset.Basic

@[expose] public section

/-!
# Agreement with the positive library on equality-free embeddings

For a safe positive program `P` (`P.Safe`) with every tuple entry of every fact of `J`
in `domain (ofProgram P) I`, the exact domain fixed while `K` varies arbitrarily, the
head part (`headPart`) equals the head-only `Program.conseq P ↑J`, while the full
one-step operator (`gamma`, non-head facts of `J` carried plus heads) equals
`Program.T P ↑J`, as raw fact-set identities with the actual `Program.conseq` and
`Program.T`.
The textbook EDB reading of the carry part applies only to inputs over a declared schema.
-/

namespace Cslib.Databases.Datalog.Negation

open Cslib.Databases.ConjunctiveQueries
open Cslib.Databases.ConjunctiveQueries.WithConstants
open Cslib.Databases.Datalog

/-- A variable occurring in a term list occurs as a variable term. -/
private theorem var_mem_of_varsOfTerms_mem {ts : List Term} {v : ℕ}
    (h : v ∈ varsOfTerms ts) : Term.var v ∈ ts := by
  have h2 : ∃ t ∈ ts, v ∈ (fun t => match t with | .var w => [w] | .const _ => []) t := by
    exact List.mem_flatMap.mp h
  obtain ⟨t, ht, hmem⟩ := h2
  cases t with
  | var w =>
    have hw : v = w := by simpa using hmem
    subst hw
    exact ht
  | const c => exact absurd hmem (by simp)

/-- The evaluated head fact of an embedded rule is the positive head fact. -/
private theorem headFact_ofRule (R : Rule) (σ : Assign) :
    (ofRule R).headFact σ = (R.rel, R.query.head.map (Term.eval σ)) := by
  rfl

/-- The evaluated positive facts of an embedded rule are the evaluated body atoms. -/
private theorem mem_posFacts_ofRule (R : Rule) (σ : Assign) (f : Fact) :
    f ∈ (ofRule R).posFacts σ ↔
      ∃ a ∈ R.query.body, (a.1, a.2.map (Term.eval σ)) = f := by
  constructor
  · intro hf
    simp only [SRule.posFacts, List.mem_toFinset, List.mem_filterMap] at hf
    obtain ⟨l, hl, hmatch⟩ := hf
    simp only [ofRule, List.mem_map] at hl
    obtain ⟨a, ha, rfl⟩ := hl
    simp only at hmatch
    exact ⟨a, ha, Option.some_inj.mp hmatch⟩
  · rintro ⟨a, ha, rfl⟩
    simp only [SRule.posFacts, List.mem_toFinset, List.mem_filterMap]
    exact ⟨Lit.pos a.1 a.2, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩

/-- An embedded rule has no negative facts. -/
private theorem negFacts_ofRule (R : Rule) (σ : Assign) :
    (ofRule R).negFacts σ = ∅ := by
  have hfree : (ofRule R).NegFree :=
    (ofProgram_negFree [R]) _ (List.mem_map.mpr ⟨R, by simp, rfl⟩)
  exact negFacts_eq_empty_of_negFree _ hfree σ

/-- Every equality vacuously holds for an embedded rule. -/
private theorem eqHolds_ofRule (R : Rule) (σ : Assign) : (ofRule R).eqHolds σ := by
  intro l hl
  simp only [ofRule, List.mem_map] at hl
  obtain ⟨a, _, rfl⟩ := hl
  rfl

/-- Assume every tuple entry of `J` lies in the exact domain. A global assignment
whose positive body holds in `J` sends every occurring
variable of the embedded rule into the exact domain, using safety for head variables. -/
private theorem sigma_mem_domain_of_bodyHolds (P : Program) (I J : Finset Fact)
    (R : Rule) (hR : R ∈ P) (hP : P.Safe) (σ : Assign)
    (hb : BodyHolds (↑J : Set Fact) R.query σ)
    (hJ : ∀ f ∈ J, ∀ c ∈ f.2, c ∈ domain (ofProgram P) I)
    (v : ℕ) (hv : v ∈ (ofRule R).vars) : σ v ∈ domain (ofProgram P) I := by
  have hvars : (ofRule R).vars =
      varsOfTerms R.query.head ++ R.query.body.flatMap (fun a => varsOfTerms a.2) := by
    simp [ofRule, SRule.vars, Lit.vars, varsOfTerms, List.flatMap_map]
  rw [hvars, List.mem_append] at hv
  have hsafe : R.Safe := hP R hR
  have aux : ∀ a : ℕ × List Term, a ∈ R.query.body → Term.var v ∈ a.2 →
      σ v ∈ domain (ofProgram P) I := by
    intro a ha hmem
    have hfact : (a.1, a.2.map (Term.eval σ)) ∈ (↑J : Set Fact) := hb a ha
    have hfact' : (a.1, a.2.map (Term.eval σ)) ∈ J := Finset.mem_coe.mp hfact
    have hmem2 : σ v ∈ (a.1, a.2.map (Term.eval σ)).2 := by
      simp only
      exact List.mem_map.mpr ⟨Term.var v, hmem, rfl⟩
    exact hJ _ hfact' _ hmem2
  cases hv with
  | inl hhead =>
    have hmem : Term.var v ∈ R.query.head := var_mem_of_varsOfTerms_mem hhead
    obtain ⟨a, ha, hvar⟩ := hsafe v hmem
    exact aux a ha hvar
  | inr hbody =>
    rw [List.mem_flatMap] at hbody
    obtain ⟨a, ha, hvmem⟩ := hbody
    exact aux a ha (var_mem_of_varsOfTerms_mem hvmem)

/-- Head part of the embedding equals head-only `Program.conseq P ↑J`, as raw fact sets,
assuming `P` is safe (`P.Safe`) and every tuple entry of every fact of `J` lies in
`domain (ofProgram P) I`, the exact domain fixed while `K` varies arbitrarily. -/
theorem headPart_ofProgram (P : Program) (hP : P.Safe) (I J K : Finset Fact)
    (hJ : ∀ f ∈ J, ∀ c ∈ f.2, c ∈ domain (ofProgram P) I) :
    (↑(headPart (ofProgram P) I J K) : Set Fact) = Program.conseq P ↑J := by
  ext f
  constructor
  · intro hf
    rw [Finset.mem_coe] at hf
    rw [mem_headPart] at hf
    obtain ⟨R', hR', σ, _, _, hpos, _, rfl⟩ := hf
    simp only [ofProgram, List.mem_map] at hR'
    obtain ⟨R, hR, rfl⟩ := hR'
    refine ⟨R, hR, σ, ?_, rfl⟩
    intro a ha
    have hmem : (a.1, a.2.map (Term.eval σ)) ∈ (ofRule R).posFacts σ := by
      rw [mem_posFacts_ofRule]
      exact ⟨a, ha, rfl⟩
    exact hpos _ hmem
  · rintro ⟨R, hR, σ, hb, rfl⟩
    have hD : ∀ v ∈ (ofRule R).vars, σ v ∈ domain (ofProgram P) I := by
      exact sigma_mem_domain_of_bodyHolds P I J R hR hP σ hb hJ
    have heq : (ofRule R).eqHolds σ := eqHolds_ofRule R σ
    have hneg : ∀ g ∈ (ofRule R).negFacts σ, g ∉ K := by
      rw [negFacts_ofRule]
      intro g hg
      exact absurd hg (Finset.notMem_empty g)
    have hpos : ∀ g ∈ (ofRule R).posFacts σ, g ∈ J := by
      intro g hg
      rw [mem_posFacts_ofRule] at hg
      obtain ⟨a, ha, rfl⟩ := hg
      exact Finset.mem_coe.mp (hb a ha)
    have hmem : (ofRule R).headFact σ ∈ headPart (ofProgram P) I J K := by
      rw [mem_headPart]
      refine ⟨ofRule R, List.mem_map.mpr ⟨R, hR, rfl⟩, σ, hD, heq, hpos, hneg, rfl⟩
    rw [headFact_ofRule] at hmem
    rw [Finset.mem_coe]
    exact hmem

/-- Full one-step operator (`gamma`) equals `Program.T P ↑J`, as raw fact sets,
assuming `P` is safe (`P.Safe`) and every tuple entry of every fact of `J` lies in
`domain (ofProgram P) I`, the exact domain fixed while `K` varies arbitrarily. -/
theorem gamma_ofProgram (P : Program) (hP : P.Safe) (I J K : Finset Fact)
    (hJ : ∀ f ∈ J, ∀ c ∈ f.2, c ∈ domain (ofProgram P) I) :
    (↑(gamma (ofProgram P) I J K) : Set Fact) = Program.T P ↑J := by
  have hh := headPart_ofProgram P hP I J K hJ
  ext f
  constructor
  · intro hf
    rw [Finset.mem_coe] at hf
    rw [mem_gamma] at hf
    cases hf with
    | inl hl =>
      obtain ⟨hJmem, hnh⟩ := hl
      have hnh' : ¬ P.IsIDB f.1 := by
        intro hcon
        exact hnh ((isHead_ofProgram_iff P f.1).mpr hcon)
      have hmem : f ∈ (↑J : Set Fact) ∧ ¬ P.IsIDB f.1 := by
        exact ⟨Finset.mem_coe.mpr hJmem, hnh'⟩
      exact Set.mem_union_left _ hmem
    | inr hr =>
      have hmem : f ∈ (↑(headPart (ofProgram P) I J K) : Set Fact) :=
        Finset.mem_coe.mpr hr
      rw [hh] at hmem
      exact Set.mem_union_right _ hmem
  · intro hf
    have hdisj : (f ∈ (↑J : Set Fact) ∧ ¬ P.IsIDB f.1) ∨ f ∈ Program.conseq P ↑J := by
      exact hf
    cases hdisj with
    | inl hl =>
      have hJmem : f ∈ J := Finset.mem_coe.mp hl.1
      have hnh : ¬ (ofProgram P).IsHead f.1 := by
        intro hcon
        exact hl.2 ((isHead_ofProgram_iff P f.1).mp hcon)
      have hmem : f ∈ gamma (ofProgram P) I J K := by
        rw [mem_gamma]
        exact Or.inl ⟨hJmem, hnh⟩
      exact Finset.mem_coe.mpr hmem
    | inr hr =>
      have hmem : f ∈ (↑(headPart (ofProgram P) I J K) : Set Fact) := by
        rw [hh]
        exact hr
      have hfin : f ∈ headPart (ofProgram P) I J K := Finset.mem_coe.mp hmem
      have hγ : f ∈ gamma (ofProgram P) I J K := by
        rw [mem_gamma]
        exact Or.inr hfin
      exact Finset.mem_coe.mpr hγ

end Cslib.Databases.Datalog.Negation
