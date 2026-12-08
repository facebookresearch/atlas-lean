/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.Fixpoint
public import CSLibExt.Databases.Datalog.Negation.Syntax
public import CSLibExt.Databases.Datalog.Negation.Grounding
public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.Basic

@[expose] public section

/-!
Domain-specialized positive program with ground instances and variable guards over tagged names

This is a domain-specialized positive program with ground instances and variable
guards, over tagged names plus one target-only auxiliary predicate that is never
populated by encoded inputs. It adds no domain element, and for a source program over `S`
every generated rule respects the declared schema `target S`.
The domain `D` is the exact domain of the original program and input
(`Cslib.Databases.Datalog.Negation.domain`), not recomputed from the translation.
Only the generated instance rules (one per kept
grounding) are variable-free; each guard rule has one variable.

## Main definitions

- `tag`, `aux`: injective tag of source names and the target-only auxiliary name.
- `encodeFact`, `encode`, `decode`: explicit fact-set translation and its left inverse.
- `groundRule`, `guardRule`, `translate`: the positive translation.
- `target`, `targetArity`: the target declared schema.
- `PosRuleOver`: well-formedness of a positive rule for a declared schema.

## Main results

- `tag_injective`, `tag_ne_aux`, `decode_encode`, `mem_decode`.
- `translate_safe`, `isIDB_translate_iff`, `not_isIDB_translate_aux`.
- `groundRule_conseq`, `guardRule_conseq_encode`.
- `translate_overSchema`, `factsOver_target_of_factsOver`.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Sections 12.2-12.3 for the positive target syntax and Section 15.1 for the signed
  source operator.
-/

namespace Cslib.Databases.Datalog.Negation

open Cslib.Databases.ConjunctiveQueries
open Cslib.Databases.ConjunctiveQueries.WithConstants
open Cslib.Databases.Datalog

/-- Injective tag of source relation names into target names. -/
def tag (r : ℕ) : ℕ := r + 1

/-- The target-only auxiliary relation name, never a tag. -/
def aux : ℕ := 0

/-- `tag` is injective. -/
theorem tag_injective : Function.Injective tag := by
  intro a b h
  simpa [tag] using h

/-- No tag equals `aux`. -/
theorem tag_ne_aux (r : ℕ) : tag r ≠ aux := by
  simp [tag, aux]

/-- `aux` is not a tag. -/
theorem aux_ne_tag (r : ℕ) : aux ≠ tag r :=
  Ne.symm (tag_ne_aux r)

/-- Tag the relation of a fact, keeping its tuple. -/
def encodeFact (f : Fact) : Fact := (tag f.1, f.2)

/-- Encode a finite fact set by tagging every relation. -/
def encode (J : Finset Fact) : Finset Fact := J.image encodeFact

/-- Decode a target fact set: keep facts over tagged names and untag them. -/
def decode (S : Set Fact) : Set Fact :=
  {f | encodeFact f ∈ S}

/-- Decoding inverts encoding on finite sets. -/
theorem decode_encode (J : Finset Fact) : decode ↑(encode J) = ↑J := by
  ext f
  simp only [decode, Set.mem_ofPred_eq, encode, Finset.coe_image, Set.mem_image]
  constructor
  · rintro ⟨g, hg, henc⟩
    simp only [encodeFact, Prod.mk.injEq] at henc
    obtain ⟨h1, h2⟩ := henc
    have hfst : g.1 = f.1 := tag_injective h1
    have hpair : g = f := Prod.ext hfst h2
    subst hpair
    exact hg
  · intro hf
    exact ⟨f, hf, rfl⟩

/-- Every encoded fact sits over a tagged relation. -/
theorem mem_encode_tagged (J : Finset Fact) (f : Fact) (hf : f ∈ encode J) :
    ∃ s, f.1 = tag s := by
  simp only [encode, Finset.mem_image] at hf
  obtain ⟨g, _, rfl⟩ := hf
  exact ⟨g.1, rfl⟩

/-- No encoded fact is over `aux`. -/
theorem not_mem_encode_aux (J : Finset Fact) (f : Fact) (hf : f ∈ encode J) :
    f.1 ≠ aux := by
  obtain ⟨s, hs⟩ := mem_encode_tagged J f hf
  rw [hs]
  exact tag_ne_aux s

/-- Membership in `decode` unfolds to the tagged fact. -/
theorem mem_decode (S : Set Fact) (f : Fact) : f ∈ decode S ↔ encodeFact f ∈ S :=
  Iff.rfl

/-- The evaluated positive body of a signed rule, tagged and frozen as constants. -/
def posBodyTarget (R : SRule) (σ : Assign) : List (ℕ × List Term) :=
  R.body.filterMap fun l => match l with
    | .pos r ts => some (tag r, ts.map fun t => Term.const (Term.eval σ t))
    | _ => none

/-- One ground positive rule per kept grounding, with no variables. -/
def groundRule (R : SRule) (σ : Assign) : Rule where
  rel := tag R.rel
  query :=
    { head := R.head.map fun t => Term.const (Term.eval σ t)
      body := posBodyTarget R σ }

/-- The head tuple of `groundRule` is the evaluated head frozen as constants. -/
theorem groundRule_head (R : SRule) (σ : Assign) :
    (groundRule R σ).query.head = R.head.map fun t => Term.const (Term.eval σ t) := by
  rfl

/-- The body of `groundRule` is the tagged positive body frozen as constants. -/
theorem groundRule_body (R : SRule) (σ : Assign) :
    (groundRule R σ).query.body = posBodyTarget R σ := by
  rfl

/-- Guard rule keeping the head relation present when all groundings are filtered out. -/
def guardRule (R : SRule) : Rule where
  rel := tag R.rel
  query :=
    { head := List.replicate R.head.length (Term.var 0)
      body := [(aux, [Term.var 0])] }

/-- The translation: guard rule plus one ground rule per kept local assignment. -/
def translate (P : SProgram) (D : Finset ℕ) : Program :=
  P.flatMap fun R => guardRule R ::
    (R.localAssigns D).filterMap fun a =>
      if R.eqHolds a then some (groundRule R a) else none

/-- Membership in the translation. -/
theorem mem_translate (P : SProgram) (D : Finset ℕ) (S : Rule) :
    S ∈ translate P D ↔ ∃ R ∈ P,
      (S = guardRule R ∨ ∃ a ∈ R.localAssigns D, R.eqHolds a ∧ S = groundRule R a) := by
  simp only [translate, List.mem_flatMap]
  constructor
  · rintro ⟨R, hR, hmem⟩
    refine ⟨R, hR, ?_⟩
    simp only [List.mem_cons, List.mem_filterMap] at hmem
    cases hmem with
    | inl h => exact Or.inl h
    | inr h =>
      obtain ⟨a, ha, heq⟩ := h
      by_cases hH : R.eqHolds a
      · rw [ite_eq_left hH] at heq
        simp only [Option.some.injEq] at heq
        exact Or.inr ⟨a, ha, hH, heq.symm⟩
      · rw [ite_eq_right hH] at heq
        simp at heq
  · rintro ⟨R, hR, h⟩
    refine ⟨R, hR, ?_⟩
    cases h with
    | inl h => simp only [h, List.mem_cons, true_or]
    | inr h =>
      obtain ⟨a, ha, hH, rfl⟩ := h
      simp only [List.mem_cons, List.mem_filterMap]
      refine Or.inr ⟨a, ha, ?_⟩
      rw [ite_eq_left hH]

/-- Ground rules have constant-only heads. -/
private theorem groundRule_head_noVar (R : SRule) (σ : Assign) (v : ℕ) :
    Term.var v ∉ (groundRule R σ).query.head := by
  simp only [groundRule_head, List.mem_map]
  rintro ⟨t, _, h⟩
  cases t with
  | var _ => exact Term.noConfusion h
  | const _ => exact Term.noConfusion h

/-- Ground rules are safe since their heads mention no variable. -/
theorem groundRule_safe (R : SRule) (σ : Assign) : (groundRule R σ).Safe := by
  intro v hv
  exact absurd hv (groundRule_head_noVar R σ v)

/-- Guard rules are safe via the auxiliary atom. -/
theorem guardRule_safe (R : SRule) : (guardRule R).Safe := by
  intro v hv
  simp only [guardRule] at hv
  have hv0 : v = 0 := by
    have := List.eq_of_mem_replicate hv
    exact Term.var.inj this
  subst hv0
  exact ⟨(aux, [Term.var 0]), List.mem_singleton.mpr rfl, by simp⟩

/-- The translation is safe. -/
theorem translate_safe (P : SProgram) (D : Finset ℕ) : (translate P D).Safe := by
  intro S hS
  obtain ⟨R, _, h⟩ := (mem_translate P D S).mp hS
  cases h with
  | inl h => rw [h]; exact guardRule_safe R
  | inr h => obtain ⟨a, _, _, rfl⟩ := h; exact groundRule_safe R a

/-- Head relations of the translation are exactly tagged head relations of `P`. -/
theorem isIDB_translate_iff (P : SProgram) (D : Finset ℕ) (r : ℕ) :
    (translate P D).IsIDB r ↔ ∃ s, r = tag s ∧ P.IsHead s := by
  constructor
  · rintro ⟨S, hS, hr⟩
    obtain ⟨R, hRP, h⟩ := (mem_translate P D S).mp hS
    cases h with
    | inl h => subst h; simp only [guardRule] at hr; exact ⟨R.rel, hr.symm, R, hRP, rfl⟩
    | inr h =>
      obtain ⟨a, _, _, rfl⟩ := h
      simp only [groundRule] at hr
      exact ⟨R.rel, hr.symm, R, hRP, rfl⟩
  · rintro ⟨s, rfl, R, hRP, hs⟩
    subst hs
    exact ⟨guardRule R, (mem_translate P D _).mpr ⟨R, hRP, Or.inl rfl⟩, rfl⟩

/-- `aux` is never a head relation of the translation. -/
theorem not_isIDB_translate_aux (P : SProgram) (D : Finset ℕ) :
    ¬ (translate P D).IsIDB aux := by
  rintro h
  obtain ⟨s, hs, _⟩ := (isIDB_translate_iff P D aux).mp h
  exact tag_ne_aux s hs.symm

/-- Body of `groundRule` holds exactly when every tagged evaluated positive fact is in `K`. -/
theorem groundRule_bodyHolds_iff (R : SRule) (σ : Assign) (K : Set Fact) (τ : Assign) :
    BodyHolds K (groundRule R σ).query τ ↔
      ∀ f ∈ R.posFacts σ, (tag f.1, f.2) ∈ K := by
  have hmap : ∀ ts : List Term,
      List.map (Term.eval τ) (List.map (fun t => Term.const (Term.eval σ t)) ts) =
        List.map (Term.eval σ) ts := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t rest ih =>
      simp only [List.map_cons, ih]
      cases t <;> rfl
  simp only [BodyHolds, groundRule_body, posBodyTarget, SRule.posFacts]
  constructor
  · intro h f hf
    rw [List.mem_toFinset, List.mem_filterMap] at hf
    obtain ⟨l, hl, hlEq⟩ := hf
    cases l with
    | pos r ts =>
      simp only [Option.some.injEq] at hlEq
      subst hlEq
      have hatom : (tag r, ts.map fun t => Term.const (Term.eval σ t)) ∈
          (R.body.filterMap fun l => match l with
            | .pos r ts => some (tag r, ts.map fun t => Term.const (Term.eval σ t))
            | _ => none) := List.mem_filterMap.mpr ⟨_, hl, rfl⟩
      have hK := h _ hatom
      dsimp only at hK ⊢
      rw [hmap] at hK
      exact hK
    | neg _ _ => simp at hlEq
    | eq _ _ => simp at hlEq
  · intro h a ha
    rw [List.mem_filterMap] at ha
    obtain ⟨l, hl, hlEq⟩ := ha
    cases l with
    | pos r ts =>
      simp only [Option.some.injEq] at hlEq
      subst hlEq
      have hf : (r, ts.map (Term.eval σ)) ∈
          ((R.body.filterMap fun l => match l with
            | .pos r ts => some (r, ts.map (Term.eval σ)) | _ => none).toFinset) := by
        simp only [List.mem_toFinset, List.mem_filterMap]
        exact ⟨_, hl, rfl⟩
      have hK := h _ hf
      dsimp only at hK ⊢
      rw [← hmap] at hK
      exact hK
    | neg _ _ => simp at hlEq
    | eq _ _ => simp at hlEq

open Classical in
/-- Consequences of a ground rule: the single tagged head fact, or nothing. -/
theorem groundRule_conseq (R : SRule) (σ : Assign) (K : Set Fact) :
    (groundRule R σ).conseq K =
      if ∀ f ∈ R.posFacts σ, (tag f.1, f.2) ∈ K then
        {(tag R.rel, R.head.map (Term.eval σ))} else ∅ := by
  by_cases h : ∀ f ∈ R.posFacts σ, (tag f.1, f.2) ∈ K
  · rw [ite_eq_left h]
    ext f
    simp only [Rule.conseq, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨τ, hb, heq⟩
      have hb' := (groundRule_bodyHolds_iff R σ K τ).mp hb
      have hhead : (tag R.rel, (groundRule R σ).query.head.map (Term.eval τ)) =
          (tag R.rel, R.head.map (Term.eval σ)) := by
        congr 1
        simp [groundRule_head, Term.eval]
      have heq' : (tag R.rel, (groundRule R σ).query.head.map (Term.eval τ)) = f := by
        simpa [groundRule] using heq
      rw [← heq', hhead]
    · intro hf
      subst hf
      refine ⟨fun _ => 0, ?_, ?_⟩
      · rw [groundRule_bodyHolds_iff]
        exact h
      · congr 1
        simp [groundRule_head, Term.eval]
  · rw [ite_eq_right h]
    ext f
    simp only [Rule.conseq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨τ, hb, _⟩
    exact h ((groundRule_bodyHolds_iff R σ K τ).mp hb)

/-- Guard rules never fire on encoded inputs. -/
theorem guardRule_conseq_encode (R : SRule) (J : Finset Fact) :
    (guardRule R).conseq ↑(encode J) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro f hf
  obtain ⟨σ, hb, _⟩ := hf
  have hmem := hb (aux, [Term.var 0]) (List.mem_singleton.mpr rfl)
  simp only [Finset.mem_coe] at hmem
  exact not_mem_encode_aux _ _ hmem rfl

/-- Target arity: `aux` has arity 1, tags inherit the source arity. -/
def targetArity (S : Schema) : ℕ → ℕ := fun r => if r = aux then 1 else S.arity (r - 1)

/-- The target declared schema over tagged names plus `aux`. -/
def target (S : Schema) : Schema where
  rels := S.rels.image tag ∪ {aux}
  arity := targetArity S

/-- A positive rule is over a declared schema when its head and body respect it. -/
def PosRuleOver (S : Schema) (R : Rule) : Prop :=
  R.rel ∈ S.rels ∧ R.query.head.length = S.arity R.rel ∧
    ∀ a ∈ R.query.body, a.1 ∈ S.rels ∧ a.2.length = S.arity a.1

/-- Target arity on tags agrees with the source arity. -/
theorem targetArity_tag (S : Schema) (r : ℕ) : targetArity S (tag r) = S.arity r := by
  simp [targetArity, tag, aux]

/-- Target arity on `aux` is 1. -/
theorem targetArity_aux (S : Schema) : targetArity S aux = 1 := by
  simp [targetArity]

/-- Ground rules respect the target schema of a declared source rule. -/
theorem groundRule_over (S : Schema) (R : SRule) (hR : SRule.OverSchema S R)
    (σ : Assign) : PosRuleOver (target S) (groundRule R σ) := by
  obtain ⟨hrel, hhead, hbody⟩ := hR
  refine ⟨?_, ?_, ?_⟩
  · simp only [groundRule, target, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    exact Or.inl ⟨R.rel, hrel, rfl⟩
  · simp only [groundRule, target, targetArity_tag, List.length_map]
    exact hhead
  · intro a ha
    simp only [groundRule_body, posBodyTarget, List.mem_filterMap] at ha
    obtain ⟨l, hl, hlEq⟩ := ha
    cases l with
    | pos r ts =>
      simp only [Option.some.injEq] at hlEq
      subst hlEq
      have hlit := hbody _ hl
      simp only [Lit.OverSchema] at hlit
      obtain ⟨hr, hlen⟩ := hlit
      simp only [target, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
      refine ⟨Or.inl ⟨r, hr, rfl⟩, ?_⟩
      simp [targetArity_tag, List.length_map, hlen]
    | neg r ts =>
      have hlit := hbody _ hl
      simp only [Lit.OverSchema] at hlit
      simp at hlEq
    | eq s t => simp at hlEq

/-- Guard rules respect the target schema of a declared source rule. -/
theorem guardRule_over (S : Schema) (R : SRule) (hR : SRule.OverSchema S R) :
    PosRuleOver (target S) (guardRule R) := by
  obtain ⟨hrel, hhead, -⟩ := hR
  refine ⟨?_, ?_, ?_⟩
  · simp only [guardRule, target, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    exact Or.inl ⟨R.rel, hrel, rfl⟩
  · simp only [guardRule, target, List.length_replicate, targetArity_tag]
    exact hhead
  · intro a ha
    simp only [guardRule, List.mem_singleton] at ha
    subst ha
    refine ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self aux)), ?_⟩
    simp [target, targetArity_aux]

/-- The translation preserves declared schemas. -/
theorem translate_overSchema (S : Schema) (P : SProgram) (D : Finset ℕ)
    (hP : SProgram.OverSchema S P) (R : Rule) (hR : R ∈ translate P D) :
    PosRuleOver (target S) R := by
  obtain ⟨Q, hQP, h⟩ := (mem_translate P D R).mp hR
  cases h with
  | inl h => rw [h]; exact guardRule_over S Q (hP Q hQP)
  | inr h => obtain ⟨a, _, _, rfl⟩ := h; exact groundRule_over S Q (hP Q hQP) a

/-- Encoding preserves well-formedness of fact sets. -/
theorem factsOver_target_of_factsOver (S : Schema) (J : Finset Fact)
    (hJ : FactsOverSchema S ↑J) : FactsOverSchema (target S) ↑(encode J) := by
  intro f hf
  simp only [encode, Finset.coe_image, Set.mem_image] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  have hmem := hJ g (Finset.mem_coe.mpr hg)
  obtain ⟨hrel, hlen⟩ := hmem
  simp only [encodeFact, target, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
  exact ⟨Or.inl ⟨g.1, hrel, rfl⟩, by simpa [targetArity_tag] using hlen⟩

end Cslib.Databases.Datalog.Negation
