/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.Negation.Syntax
public import CSLibExt.Databases.Datalog.Negation.Grounding
public import CSLibExt.Databases.Datalog.Fixpoint
public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import CSLibExt.Languages.LogicProgramming.NormalProgram.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# The two-argument one-step operator for signed Datalog

At fixed signed program `P` and finite input instance `I`, with exact domain
`D = domain P I`, the head part `headPart` is `finSplitConsequence` of the grounded
program, the carry part `carry` keeps the facts of `J` over non-head relations, and
`gamma` is their union.

## Main definitions

- `headPart`: heads of grounded rules whose positive body is in `J` and negative body avoids `K`.
- `carry`: facts of `J` whose relation is not a head relation of `P`.
- `gamma`: the union of `carry` and `headPart`.

## Main results

- `mem_headPart`, `mem_carry`, `mem_gamma`: membership characterizations.
- `headPart_mono_left`, `headPart_anti_right`, `carry_mono`, `gamma_mono_left`,
  `gamma_anti_right`: variance at fixed `P` and `I`.
- `union_gamma_self`: `J ∪ gamma P I J J = J ∪ headPart P I J J`.
- `headPart_eq_of_negFree`: for negation-free `P`, the head part does not depend on `K`.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 15.1 (the immediate consequence operator with negation).
-/

namespace Cslib.Databases.Datalog.Negation

open Cslib.Databases.ConjunctiveQueries.WithConstants
open Cslib.Databases.ConjunctiveQueries
open Cslib.Databases.Datalog

/-- Head part: `finSplitConsequence` of the program grounded over the exact domain. -/
def headPart (P : SProgram) (I J K : Finset Fact) : Finset Fact :=
  (P.ground (domain P I)).finSplitConsequence J K

/-- Characterization of the head part via rules and global assignments sending occurring
variables into the domain. -/
theorem mem_headPart (P : SProgram) (I J K : Finset Fact) (f : Fact) :
    f ∈ headPart P I J K ↔ ∃ R ∈ P, ∃ σ : Assign,
      (∀ v ∈ R.vars, σ v ∈ domain P I) ∧ R.eqHolds σ ∧
        (∀ g ∈ R.posFacts σ, g ∈ J) ∧ (∀ g ∈ R.negFacts σ, g ∉ K) ∧
        R.headFact σ = f := by
  have hchar : ∀ a : Fact, a ∈ headPart P I J K ↔
      ∃ r ∈ P.ground (domain P I),
        ((∀ b ∈ r.pos, b ∈ J) ∧ ∀ b ∈ r.neg, b ∉ K) ∧ r.head = a := by
    intro a
    simp only [headPart, Cslib.LogicProgramming.NormalProgram.mem_finSplitConsequence]
  constructor
  · intro hf
    obtain ⟨r, hr, ⟨hpos, hneg⟩, rfl⟩ := (hchar _).mp hf
    have hex : ∃ R ∈ P, ∃ σ : Assign,
        (∀ v ∈ R.vars, σ v ∈ domain P I) ∧ R.eqHolds σ ∧ R.groundAt σ = r := by
      exact (mem_ground P (domain P I) r).mp hr
    obtain ⟨R, hR, σ, hD, heq, rfl⟩ := hex
    exact ⟨R, hR, σ, hD, heq, hpos, hneg, rfl⟩
  · rintro ⟨R, hR, σ, hD, heq, hpos, hneg, rfl⟩
    have hr : R.groundAt σ ∈ P.ground (domain P I) := by
      exact (mem_ground P (domain P I) (R.groundAt σ)).mpr ⟨R, hR, σ, hD, heq, rfl⟩
    exact (hchar _).mpr ⟨R.groundAt σ, hr, ⟨hpos, hneg⟩, rfl⟩

/-- Carry part: facts of `J` whose relation is not a head relation of `P`. -/
def carry (P : SProgram) (J : Finset Fact) : Finset Fact :=
  J.filter (fun f => ¬ P.IsHead f.1)

/-- Membership in the carry part. -/
theorem mem_carry (P : SProgram) (J : Finset Fact) (f : Fact) :
    f ∈ carry P J ↔ f ∈ J ∧ ¬ P.IsHead f.1 := by
  simp [carry]

/-- The carry part is contained in `J`. -/
theorem carry_subset (P : SProgram) (J : Finset Fact) : carry P J ⊆ J := by
  intro f hf
  have hmem : f ∈ J ∧ ¬ P.IsHead f.1 := (mem_carry P J f).mp hf
  exact hmem.1

/-- The operator: carry plus head part. -/
def gamma (P : SProgram) (I J K : Finset Fact) : Finset Fact :=
  carry P J ∪ headPart P I J K

/-- Membership in the operator. -/
theorem mem_gamma (P : SProgram) (I J K : Finset Fact) (f : Fact) :
    f ∈ gamma P I J K ↔ (f ∈ J ∧ ¬ P.IsHead f.1) ∨ f ∈ headPart P I J K := by
  simp only [gamma, Finset.mem_union, mem_carry]

/-- The head part is monotone in `J`. -/
theorem headPart_mono_left (P : SProgram) (I K : Finset Fact)
    {J J' : Finset Fact} (h : J ⊆ J') : headPart P I J K ⊆ headPart P I J' K := by
  unfold headPart
  exact Cslib.LogicProgramming.NormalProgram.finSplitConsequence_mono_left _ K h

/-- The head part is antitone in `K`. -/
theorem headPart_anti_right (P : SProgram) (I J : Finset Fact)
    {K K' : Finset Fact} (h : K ⊆ K') : headPart P I J K' ⊆ headPart P I J K := by
  unfold headPart
  exact Cslib.LogicProgramming.NormalProgram.finSplitConsequence_anti_right _ J h

/-- The carry part is monotone in `J`. -/
theorem carry_mono (P : SProgram) {J J' : Finset Fact} (h : J ⊆ J') :
    carry P J ⊆ carry P J' := by
  intro f hf
  have hmem : f ∈ J ∧ ¬ P.IsHead f.1 := (mem_carry P J f).mp hf
  exact (mem_carry P J' f).mpr ⟨h hmem.1, hmem.2⟩

/-- The operator is monotone in `J`. -/
theorem gamma_mono_left (P : SProgram) (I K : Finset Fact)
    {J J' : Finset Fact} (h : J ⊆ J') : gamma P I J K ⊆ gamma P I J' K := by
  intro f hf
  have hdisj : (f ∈ J ∧ ¬ P.IsHead f.1) ∨ f ∈ headPart P I J K :=
    (mem_gamma P I J K f).mp hf
  have hdisj' : (f ∈ J' ∧ ¬ P.IsHead f.1) ∨ f ∈ headPart P I J' K := by
    cases hdisj with
    | inl hl => exact Or.inl ⟨h hl.1, hl.2⟩
    | inr hr => exact Or.inr (headPart_mono_left P I K h hr)
  exact (mem_gamma P I J' K f).mpr hdisj'

/-- With program `P`, input `I` and positive environment `J` fixed, enlarging
negative environment from `K` to `K'` can only shrink `gamma`. -/
theorem gamma_anti_right (P : SProgram) (I J : Finset Fact)
    {K K' : Finset Fact} (h : K ⊆ K') : gamma P I J K' ⊆ gamma P I J K := by
  intro f hf
  have hdisj : (f ∈ J ∧ ¬ P.IsHead f.1) ∨ f ∈ headPart P I J K' :=
    (mem_gamma P I J K' f).mp hf
  have hdisj' : (f ∈ J ∧ ¬ P.IsHead f.1) ∨ f ∈ headPart P I J K := by
    cases hdisj with
    | inl hl => exact Or.inl hl
    | inr hr => exact Or.inr (headPart_anti_right P I J h hr)
  exact (mem_gamma P I J K f).mpr hdisj'

/-- Only the head part matters on top of `J`, since the carry part lies in `J`. -/
theorem union_gamma_self (P : SProgram) (I J : Finset Fact) :
    J ∪ gamma P I J J = J ∪ headPart P I J J := by
  ext f
  have hsub : ∀ g : Fact, g ∈ carry P J → g ∈ J := fun g hg => carry_subset P J hg
  simp only [Finset.mem_union, mem_gamma]
  constructor
  · rintro (hj | (⟨hj, _⟩ | hh))
    · exact Or.inl hj
    · exact Or.inl (hsub f ((mem_carry P J f).mpr ⟨hj, by assumption⟩))
    · exact Or.inr hh
  · rintro (hj | hh)
    · exact Or.inl hj
    · exact Or.inr (Or.inr hh)

/-- For negation-free `P`, the head part does not depend on `K`. -/
theorem headPart_eq_of_negFree (P : SProgram) (I J K K' : Finset Fact)
    (h : P.NegFree) : headPart P I J K = headPart P I J K' := by
  unfold headPart
  exact Cslib.LogicProgramming.NormalProgram.finSplitConsequence_eq_of_isDefinite
    (ground_isDefinite_of_negFree P h (domain P I)) J K K'

end Cslib.Databases.Datalog.Negation
