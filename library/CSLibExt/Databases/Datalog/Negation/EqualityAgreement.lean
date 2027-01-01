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
public import CSLibExt.Databases.Datalog.Negation.EqualityEncoding
public import CSLibExt.Databases.Datalog.Fixpoint

@[expose] public section

/-!
# Agreement of the signed operator with the positive operators

For a negation-free signed program with arbitrary equality literals, the signed
head part `headPart` agrees with the existing positive operator `Program.conseq`
on the tagged translation, and `gamma` agrees with the existing positive operator
`Program.T`. The domain is the exact domain of the original program and input.
The identities are on raw fact sets. The textbook EDB reading of the carry part
applies to inputs over a declared schema.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Sections 12.2-12.3 (positive operator) and 15.1 (signed operator).
-/

namespace Cslib.Databases.Datalog.Negation

open Cslib.Databases.ConjunctiveQueries
open Cslib.Databases.ConjunctiveQueries.WithConstants
open Cslib.Databases.Datalog

/-- `encodeFact` is injective. -/
private theorem encodeFact_injective : Function.Injective encodeFact := by
  intro a b h
  obtain ⟨r1, t1⟩ := a
  obtain ⟨r2, t2⟩ := b
  have h1 : (encodeFact (r1, t1)).1 = (encodeFact (r2, t2)).1 := congrArg Prod.fst h
  have h2 : (encodeFact (r1, t1)).2 = (encodeFact (r2, t2)).2 := congrArg Prod.snd h
  simp only [encodeFact] at h1 h2
  exact Prod.ext (tag_injective h1) h2

/-- Tagged membership in the encoded input reflects membership. -/
private theorem encodeFact_mem_coe (J : Finset Fact) (g : Fact) :
    encodeFact g ∈ (↑(encode J) : Set Fact) ↔ g ∈ (↑J : Set Fact) := by
  have h : g ∈ decode (↑(encode J) : Set Fact) ↔ g ∈ (↑J : Set Fact) := by
    rw [decode_encode]
  exact (mem_decode _ g).symm.trans h

/-- The tagged head is injective in the fact. -/
private theorem tagged_head_inj (R : SRule) (σ : Assign) (f : Fact)
    (h : encodeFact f ∈ ({(tag R.rel, R.head.map (Term.eval σ))} : Set Fact)) :
    (R.rel, R.head.map (Term.eval σ)) = f := by
  simp only [Set.mem_singleton_iff] at h
  have h2 : encodeFact (R.rel, R.head.map (Term.eval σ)) = encodeFact f := by
    simpa [encodeFact] using h.symm
  exact encodeFact_injective h2

/-- Agreement of the head part with the actual `Program.conseq` on the translation.
P is negation-free (equality literals allowed); the translation is taken on
`domain P I`, the exact domain of the original program and input; the input J
is encoded; the result is decoded. -/
theorem headPart_eq_decode_conseq (P : SProgram) (hP : P.NegFree)
    (I J K : Finset Fact) :
    (↑(headPart P I J K) : Set Fact) =
      decode (Program.conseq (translate P (domain P I)) ↑(encode J)) := by
  ext f
  rw [mem_decode]
  rw [Finset.mem_coe, mem_headPart]
  simp only [Program.conseq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R, hR, σ, hD, heq, hpos, -, rfl⟩
    obtain ⟨a, ha, hagree⟩ := exists_localAssigns_agree R (domain P I) σ hD
    have heqA : R.eqHolds a := (SRule.eqHolds_congr R a σ hagree).mpr heq
    have hp : R.posFacts a = R.posFacts σ := SRule.posFacts_congr R a σ hagree
    have hposA : ∀ g ∈ R.posFacts a, g ∈ J := by
      rw [hp]
      exact hpos
    have hhead : R.headFact a = R.headFact σ :=
      SRule.headFact_congr R a σ hagree
    have hmem : groundRule R a ∈ translate P (domain P I) :=
      (mem_translate P (domain P I) _).mpr ⟨R, hR, Or.inr ⟨a, ha, heqA, rfl⟩⟩
    have hcond : ∀ u ∈ R.posFacts a, (tag u.1, u.2) ∈ (↑(encode J) : Set Fact) := by
      intro u hu
      have hj := hposA u hu
      have hmem2 : encodeFact u ∈ (↑(encode J) : Set Fact) :=
        (encodeFact_mem_coe J u).mpr (Finset.mem_coe.mpr hj)
      simpa [encodeFact] using hmem2
    have hG := groundRule_conseq R a (↑(encode J) : Set Fact)
    by_cases hC : ∀ u ∈ R.posFacts a, (tag u.1, u.2) ∈ (↑(encode J) : Set Fact)
    · rw [ite_eq_left hC] at hG
      have hconseq : encodeFact (R.headFact a) ∈
          (groundRule R a).conseq ↑(encode J) := by
        rw [hG]
        simp [encodeFact, SRule.headFact]
      rw [hhead] at hconseq
      exact ⟨_, hmem, hconseq⟩
    · exact absurd hcond hC
  · rintro ⟨S, hS, hfS⟩
    obtain ⟨R, hR, hor⟩ := (mem_translate P (domain P I) S).mp hS
    cases hor with
    | inl h =>
      subst h
      rw [guardRule_conseq_encode] at hfS
      exact absurd hfS (Set.notMem_empty _)
    | inr h =>
      obtain ⟨a, ha, heqA, rfl⟩ := h
      have hG := groundRule_conseq R a (↑(encode J) : Set Fact)
      by_cases hcond : ∀ u ∈ R.posFacts a, (tag u.1, u.2) ∈ (↑(encode J) : Set Fact)
      · rw [ite_eq_left hcond] at hG
        rw [hG, Set.mem_singleton_iff] at hfS
        have hEq := tagged_head_inj R a f hfS
        have hD : ∀ v ∈ R.vars, a v ∈ domain P I :=
          mem_localAssigns_vars_mem R (domain P I) a ha
        have hpos : ∀ g ∈ R.posFacts a, g ∈ J := by
          intro g hg
          have htag := hcond g hg
          have hmem2 : encodeFact g ∈ (↑(encode J) : Set Fact) := by
            simpa [encodeFact] using htag
          have hmem3 : g ∈ (↑J : Set Fact) := (encodeFact_mem_coe J g).mp hmem2
          exact Finset.mem_coe.mp hmem3
        have hneg : ∀ g ∈ R.negFacts a, g ∉ K := by
          have hE : R.negFacts a = ∅ := negFacts_eq_empty_of_negFree R (hP R hR) a
          intro g hg
          rw [hE] at hg
          exact absurd hg (Finset.notMem_empty g)
        subst hEq
        exact ⟨R, hR, a, hD, heqA, hpos, hneg, rfl⟩
      · rw [ite_eq_right hcond] at hG
        rw [hG] at hfS
        exact absurd hfS (Set.notMem_empty _)

/-- Agreement of `gamma` with the actual `Program.T` on the translation.
P is negation-free (equality literals allowed); the translation is taken on
`domain P I`, the exact domain of the original program and input; the input J
is encoded; the result is decoded. -/
theorem gamma_eq_decode_T (P : SProgram) (hP : P.NegFree)
    (I J K : Finset Fact) :
    (↑(gamma P I J K) : Set Fact) =
      decode ((Program.T (translate P (domain P I))) ↑(encode J)) := by
  have hhead := headPart_eq_decode_conseq P hP I J K
  ext f
  rw [Finset.mem_coe, mem_gamma, mem_decode]
  have hT : ∀ g : Fact, g ∈ (Program.T (translate P (domain P I))) ↑(encode J) ↔
      (g ∈ (↑(encode J) : Set Fact) ∧
        ¬ (translate P (domain P I)).IsIDB g.1) ∨
        g ∈ Program.conseq (translate P (domain P I)) ↑(encode J) :=
    fun g => Iff.rfl
  rw [hT]
  constructor
  · rintro (⟨hj, hnhead⟩ | hh)
    · refine Or.inl ⟨?_, ?_⟩
      · exact (encodeFact_mem_coe J f).mpr (Finset.mem_coe.mpr hj)
      · intro hIDB
        have h1 : (encodeFact f).1 = tag f.1 := rfl
        rw [h1] at hIDB
        obtain ⟨s, hs, hsHead⟩ :=
          (isIDB_translate_iff P (domain P I) (tag f.1)).mp hIDB
        have hfs : f.1 = s := tag_injective hs
        subst hfs
        exact hnhead hsHead
    · have h1 : f ∈ (↑(headPart P I J K) : Set Fact) := Finset.mem_coe.mpr hh
      rw [hhead] at h1
      exact Or.inr ((mem_decode _ _).mp h1)
  · rintro (⟨hj, hnIDB⟩ | hh)
    · have hjJ : f ∈ J := Finset.mem_coe.mp ((encodeFact_mem_coe J f).mp hj)
      have hnhead : ¬ P.IsHead f.1 := by
        intro hheadP
        obtain ⟨R, hR, hr⟩ := hheadP
        apply hnIDB
        exact (isIDB_translate_iff P (domain P I) (tag f.1)).mpr
          ⟨f.1, rfl, R, hR, hr⟩
      exact Or.inl ⟨hjJ, hnhead⟩
    · have h1 : f ∈ decode (Program.conseq (translate P (domain P I)) ↑(encode J)) :=
        (mem_decode _ _).mpr hh
      rw [← hhead] at h1
      exact Or.inr (Finset.mem_coe.mp h1)

/-- For a negation-free P, with P, I and J fixed, `gamma` does not depend on K. -/
theorem gamma_eq_of_K (P : SProgram) (hP : P.NegFree)
    (I J K K' : Finset Fact) : gamma P I J K = gamma P I J K' := by
  have h1 := gamma_eq_decode_T P hP I J K
  have h2 := gamma_eq_decode_T P hP I J K'
  have : (↑(gamma P I J K) : Set Fact) = ↑(gamma P I J K') := by
    rw [h1, h2]
  exact Finset.coe_injective this

/-- If `P` and `J` are over `S`, the translation and the encoded input are both
over the target schema. -/
theorem translate_encode_overSchema (S : Schema) (P : SProgram) (D : Finset ℕ)
    (J : Finset Fact) (hP : SProgram.OverSchema S P)
    (hJ : FactsOverSchema S ↑J) :
    (∀ R ∈ translate P D, PosRuleOver (target S) R) ∧
      FactsOverSchema (target S) ↑(encode J) :=
  ⟨fun R hR => translate_overSchema S P D hP R hR,
    factsOver_target_of_factsOver S J hJ⟩

end Cslib.Databases.Datalog.Negation
