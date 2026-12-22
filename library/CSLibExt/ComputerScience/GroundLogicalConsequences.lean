/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import CSLibExt.Languages.LogicProgramming.NormalAnswerSets
public import Mathlib.ModelTheory.Satisfiability

/-!
# Ground logical consequences of a definite program

Let `P` be a definite logic program over a signature with a constant symbol.
This module proves `groundConsequences_characterization`: atoms in every
Herbrand model are logical consequences, atoms in the least Herbrand model
are logical consequences, and the least Herbrand model is exactly the set
of ground logical consequences.

## References

- *Definite programs*, lecture handout for CSE 505, 29 October 2008,
  copy hosted at Radboud University Nijmegen,
  `http://www.cs.ru.nl/~herman/onderwijs/soflp2013/defpgms-handout.pdf`.
- H. Strass (based on slides by M. Thielscher), *Least Herbrand Models*,
  Lecture 5 of Foundations of Logic Programming, TU Dresden, 2026,
  `https://iccl.inf.tu-dresden.de/w/images/8/8b/FLP2026-05.pdf`.
- M. H. van Emden and R. A. Kowalski, The semantics of predicate logic as a
  programming language, *J. ACM* 23(4) (1976), 733–742.
- J. W. Lloyd, *Foundations of Logic Programming*, 2nd ed., Springer, 1987.
-/

@[expose] public section

namespace Cslib.LogicProgramming

open FirstOrder FirstOrder.Language

/-- For an atom with relation symbol `p` and arguments `t₁, …, tₙ`, the atomic formula
`p(t₁, …, tₙ)`. -/
def RuleAtom.toFormula {L : Language} {α : Type*} (A : RuleAtom L α) :
    L.Formula α :=
  A.rel.formula A.args

/-- Simultaneous substitution of terms for the variables of an atom. -/
def RuleAtom.subst {L : Language} {α β : Type*} (A : RuleAtom L α)
    (σ : α → L.Term β) : RuleAtom L β :=
  ⟨A.arity, A.rel, fun i ↦ (A.args i).subst σ⟩

/-- A definite clause as nested implications from its body atoms to its head.
An empty body gives the head formula itself. -/
def DefiniteClause.toFormula {L : Language} {α : Type*}
    (c : DefiniteClause (RuleAtom L α)) : L.Formula α :=
  (c.body.map RuleAtom.toFormula).foldr BoundedFormula.imp c.head.toFormula

/-- A ground instance of a definite clause, using the same substitution in head and body. -/
def DefiniteClause.groundInstance {L : Language} {n : ℕ}
    (c : DefiniteClause (RuleAtom L (Fin n))) (σ : Fin n → L.Term Empty) :
    DefiniteClause (RuleAtom L Empty) :=
  ⟨c.head.subst σ, c.body.map (fun A ↦ A.subst σ)⟩

/-- All ground instances of a program whose clauses have finite variable contexts. -/
def groundInstances {L : Language}
    (P : Set (Σ n : ℕ, DefiniteClause (RuleAtom L (Fin n)))) :
    Set (DefiniteClause (RuleAtom L Empty)) :=
  {c | ∃ d ∈ P, ∃ σ : Fin d.1 → L.Term Empty, d.2.groundInstance σ = c}

/-- The theory of the universal closures of the clauses of a definite program. -/
def programTheory {L : Language}
    (P : Set (Σ n : ℕ, DefiniteClause (RuleAtom L (Fin n)))) : L.Theory :=
  (fun d : Σ n : ℕ, DefiniteClause (RuleAtom L (Fin n)) ↦
    (BoundedFormula.relabel Sum.inr d.2.toFormula).alls) '' P

private theorem subst_atom_realize {L : Language} {n : ℕ} {M : Type*}
    [L.Structure M] (A : RuleAtom L (Fin n)) (σ : Fin n → L.Term Empty) :
    ((A.subst σ).toFormula).Realize (default : Empty → M) ↔
      (A.toFormula).Realize (fun i ↦ (σ i).realize (default : Empty → M)) := by
  simp only [RuleAtom.toFormula, RuleAtom.subst, Formula.realize_rel]
  have hfun : (fun i ↦ ((A.args i).subst σ).realize (default : Empty → M)) =
      (fun i ↦ (A.args i).realize (fun j ↦ (σ j).realize (default : Empty → M))) := by
    funext i
    exact Term.realize_subst
  rw [hfun]

private theorem subst_clause_realize {L : Language} {n : ℕ} {M : Type*}
    [L.Structure M] (c : DefiniteClause (RuleAtom L (Fin n)))
    (σ : Fin n → L.Term Empty) :
    ((c.groundInstance σ).toFormula).Realize (default : Empty → M) ↔
      (c.toFormula).Realize (fun i ↦ (σ i).realize (default : Empty → M)) := by
  have hbody : (∀ i ∈ (c.groundInstance σ).body.map RuleAtom.toFormula,
      i.Realize (default : Empty → M)) ↔
      (∀ i ∈ c.body.map RuleAtom.toFormula,
        i.Realize (fun j ↦ (σ j).realize (default : Empty → M))) := by
    simp only [DefiniteClause.groundInstance]
    rw [List.forall_mem_map, List.forall_mem_map, List.forall_mem_map]
    apply forall_congr'; intro b
    apply imp_congr_right; intro _
    exact subst_atom_realize b σ
  have hhead : ((c.groundInstance σ).head.toFormula).Realize (default : Empty → M) ↔
      (c.head.toFormula).Realize (fun i ↦ (σ i).realize (default : Empty → M)) := by
    exact subst_atom_realize c.head σ
  have hfoldL := BoundedFormula.realize_foldr_imp
    ((c.groundInstance σ).body.map RuleAtom.toFormula)
    ((c.groundInstance σ).head.toFormula)
    (default : Empty → M) default
  have hfoldR := BoundedFormula.realize_foldr_imp
    (c.body.map RuleAtom.toFormula) (c.head.toFormula)
    (fun i ↦ (σ i).realize (default : Empty → M)) default
  simp only [DefiniteClause.toFormula, Formula.Realize] at hfoldL hfoldR ⊢
  simp only [Formula.Realize] at hbody hhead
  rw [hfoldL, hfoldR, hbody, hhead]

private theorem model_ground_clause {L : Language} {M : Type*} [L.Structure M]
    {P : Set (Σ n : ℕ, DefiniteClause (RuleAtom L (Fin n)))} (hM : M ⊨ programTheory P)
    {c : DefiniteClause (RuleAtom L Empty)} (hc : c ∈ groundInstances P) :
    M ⊨ c.toFormula := by
  obtain ⟨d, hdP, σ, rfl⟩ := hc
  have hmem : (BoundedFormula.relabel Sum.inr d.2.toFormula).alls ∈ programTheory P :=
    ⟨d, hdP, rfl⟩
  have hmod := hM.realize_of_mem _ hmem
  have hall : ∀ x : Fin d.1 → M, (d.2.toFormula).Realize x := by
    have hiff := BoundedFormula.realize_alls (v := (default : Empty → M))
      (φ := BoundedFormula.relabel Sum.inr d.2.toFormula)
    have hall' := hiff.mp hmod
    intro x
    have hrelabel := Formula.realize_relabel_sumInr (d.2.toFormula)
      (v := (default : Empty → M)) (x := x)
    exact hrelabel.mp (hall' x)
  have hv := hall (fun i ↦ (σ i).realize (default : Empty → M))
  have hiff2 := subst_clause_realize (M := M) d.2 σ
  exact hiff2.mpr hv

private theorem clause_mp {L : Language} {M : Type*} [L.Structure M]
    (c : DefiniteClause (RuleAtom L Empty))
    (hclause : M ⊨ c.toFormula) (hbody : ∀ b ∈ c.body, M ⊨ b.toFormula) :
    M ⊨ c.head.toFormula := by
  have hfold := BoundedFormula.realize_foldr_imp
    (c.body.map RuleAtom.toFormula) (c.head.toFormula)
    (default : Empty → M) default
  simp only [DefiniteClause.toFormula, Formula.Realize, Sentence.Realize] at hclause ⊢
  rw [hfold] at hclause
  apply hclause
  rw [List.forall_mem_map]
  intro b hb
  have hb' := hbody b hb
  simpa [Sentence.Realize, Formula.Realize] using hb'

private theorem model_to_herbrand {L : Language} {M : Type*} [L.Structure M]
    {P : Set (Σ n : ℕ, DefiniteClause (RuleAtom L (Fin n)))} (hM : M ⊨ programTheory P) :
    IsModel (groundInstances P) {A : RuleAtom L Empty | M ⊨ A.toFormula} := by
  intro c hc hbody
  simp only [Set.mem_ofPred_eq] at hbody ⊢
  have hclause := model_ground_clause hM hc
  exact clause_mp c hclause hbody

private theorem term_nonempty {L : Language} [Nonempty L.Constants] :
    Nonempty (L.Term Empty) :=
  ⟨Constants.term (Classical.choice inferInstance)⟩

@[instance_reducible]
private def herbrandStructure {L : Language}
    (P : Set (Σ n : ℕ, DefiniteClause (RuleAtom L (Fin n)))) :
    L.Structure (L.Term Empty) where
  funMap := fun f ts ↦ Term.func f ts
  RelMap := fun R ts ↦ (⟨_, R, ts⟩ : RuleAtom L Empty) ∈ leastModel (groundInstances P)

/-- **Ground logical consequences of a definite program.** Let `P` be a possibly infinite
set of definite clauses over a first-order signature with at least one constant symbol.
Atoms are predicate applications without built-in equality, bodies are finite and may be empty,
and clauses are interpreted through their universal closures. If a ground atom belongs to
every Herbrand model of the ground instances of `P`, it is a logical consequence of `P`.
In particular, every atom in the least Herbrand model is a logical consequence. The least
Herbrand model is exactly the set of ground logical consequences. Here `⊨ᵇ` is ordinary
first-order semantic consequence in all nonempty models, without a term-generation restriction.

Sources: *Definite programs*, CSE 505 handout, 29 October 2008, slides 9, 10 and 13,
<http://www.cs.ru.nl/~herman/onderwijs/soflp2013/defpgms-handout.pdf>;
H. Strass, *Least Herbrand Models*, TU Dresden, 2026, Theorems 4.29 and 4.30;
M. H. van Emden and R. A. Kowalski, *The semantics of predicate logic as a programming language*,
J. ACM 23(4) (1976), Sections 4 and 5. -/
public theorem groundConsequences_characterization {L : Language} [Nonempty L.Constants]
    (P : Set (Σ n : ℕ, DefiniteClause (RuleAtom L (Fin n)))) :
    (∀ A : RuleAtom L Empty,
      (∀ I : Set (RuleAtom L Empty), IsModel (groundInstances P) I → A ∈ I) →
        programTheory P ⊨ᵇ A.toFormula) ∧
    (∀ A : RuleAtom L Empty, A ∈ leastModel (groundInstances P) →
      programTheory P ⊨ᵇ A.toFormula) ∧
    leastModel (groundInstances P) =
      {A : RuleAtom L Empty | programTheory P ⊨ᵇ A.toFormula} := by
  have part1 : ∀ A : RuleAtom L Empty,
      (∀ I : Set (RuleAtom L Empty), IsModel (groundInstances P) I → A ∈ I) →
        programTheory P ⊨ᵇ A.toFormula := by
    intro A hA
    rw [Theory.models_sentence_iff]
    intro M
    have hHerb := model_to_herbrand (M := M) (P := P) M.is_model
    have hmem := hA _ hHerb
    simpa [Set.mem_ofPred_eq] using hmem
  have part2 : ∀ A : RuleAtom L Empty, A ∈ leastModel (groundInstances P) →
      programTheory P ⊨ᵇ A.toFormula := by
    intro A hA
    apply part1
    intro I hI
    have hLeast := (leastModel_characterization (groundInstances P)).2.1
    have hmemI : I ∈ {I : Set (RuleAtom L Empty) | IsModel (groundInstances P) I} := hI
    have hSub : leastModel (groundInstances P) ⊆ I := hLeast.2 hmemI
    exact hSub hA
  refine ⟨part1, part2, ?_⟩
  apply Set.ext
  intro A
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hA
    exact part2 A hA
  · intro hA
    have hNe : Nonempty (L.Term Empty) := term_nonempty
    let str : L.Structure (L.Term Empty) := herbrandStructure P
    have hrealize : ∀ (t : L.Term Empty) (v : Empty → L.Term Empty),
        @Term.realize L (L.Term Empty) str Empty v t = t := by
      intro t v
      induction t with
      | var e => exact Empty.elim e
      | func f ts ih =>
        simp only [Term.realize_func]
        change Term.func f (fun i ↦ @Term.realize L (L.Term Empty) str Empty v (ts i)) =
          Term.func f ts
        congr 1
        funext i
        exact ih i
    have hatom : ∀ B : RuleAtom L Empty,
        (L.Term Empty) ⊨ B.toFormula ↔ B ∈ leastModel (groundInstances P) := by
      intro B
      simp only [Sentence.Realize, RuleAtom.toFormula, Formula.realize_rel]
      have hfun : (fun i ↦ (B.args i).realize (default : Empty → L.Term Empty)) =
          B.args := by
        funext i
        exact hrealize _ _
      rw [hfun]
      change (⟨_, B.rel, B.args⟩ : RuleAtom L Empty) ∈ leastModel (groundInstances P) ↔
        B ∈ leastModel (groundInstances P)
      rfl
    have hLeastModel : IsModel (groundInstances P) (leastModel (groundInstances P)) := by
      have hLeast := (leastModel_characterization (groundInstances P)).2.1
      exact hLeast.1
    have hmodel : (L.Term Empty) ⊨ programTheory P := by
      rw [Theory.model_iff]
      intro φ hφ
      obtain ⟨d, hdP, rfl⟩ := hφ
      have hall : ∀ v : Fin d.1 → L.Term Empty, (d.2.toFormula).Realize v := by
        intro v
        have hc : d.2.groundInstance v ∈ groundInstances P := ⟨d, hdP, v, rfl⟩
        have hground : (L.Term Empty) ⊨ (d.2.groundInstance v).toFormula := by
          have hfold := BoundedFormula.realize_foldr_imp
            ((d.2.groundInstance v).body.map RuleAtom.toFormula)
            ((d.2.groundInstance v).head.toFormula)
            (default : Empty → L.Term Empty) default
          simp only [DefiniteClause.toFormula, Formula.Realize, Sentence.Realize] at hfold ⊢
          rw [hfold]
          intro hbody'
          have hbodyMem : ∀ b ∈ (d.2.groundInstance v).body,
              b ∈ leastModel (groundInstances P) := by
            intro b hb
            have hbRealize := (List.forall_mem_map.mp hbody') b hb
            have hmod : (L.Term Empty) ⊨ b.toFormula := by
              simpa [Sentence.Realize, Formula.Realize] using hbRealize
            exact (hatom b).mp hmod
          have hheadMem := hLeastModel _ hc hbodyMem
          have hheadMod : (L.Term Empty) ⊨ (d.2.groundInstance v).head.toFormula :=
            (hatom _).mpr hheadMem
          simpa [Sentence.Realize, Formula.Realize] using hheadMod
        have hiff := subst_clause_realize (M := L.Term Empty) d.2 v
        have hfun : (fun i ↦ (v i).realize (default : Empty → L.Term Empty)) = v := by
          funext i
          exact hrealize _ _
        rw [hfun] at hiff
        have hground' : ((d.2.groundInstance v).toFormula).Realize
            (default : Empty → L.Term Empty) := by
          simpa [Sentence.Realize] using hground
        exact hiff.mp hground'
      have hiffAll := BoundedFormula.realize_alls (v := (default : Empty → L.Term Empty))
        (φ := BoundedFormula.relabel Sum.inr d.2.toFormula)
      have hmod' : ((BoundedFormula.relabel Sum.inr d.2.toFormula).alls).Realize
          (default : Empty → L.Term Empty) := by
        apply hiffAll.mpr
        intro x
        have hrelabel := Formula.realize_relabel_sumInr (d.2.toFormula)
          (v := (default : Empty → L.Term Empty)) (x := x)
        exact hrelabel.mpr (hall x)
      simpa [Sentence.Realize] using hmod'
    have hconseq : (L.Term Empty) ⊨ A.toFormula :=
      Theory.ModelsBoundedFormula.realize_sentence hA _
    exact (hatom A).mp hconseq

end Cslib.LogicProgramming
