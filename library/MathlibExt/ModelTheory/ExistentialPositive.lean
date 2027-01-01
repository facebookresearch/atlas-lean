/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Complexity

/-!
# Existential-positive sentences and unions of conjunctive queries

* `BoundedFormula.IsExistentialPositive`: the formulas built from `⊥`, `⊤` and atomic formulas by
  `∧`, `∨` and `∃`.
* `BooleanUCQ`, `BooleanUCQ.Realize`: Boolean unions of conjunctive queries without constants and
  their truth in a structure. A union has at least one disjunct, and each disjunct has at least one
  relational atom.
* `BoundedFormula.IsExistentialPositive.valid_or_unsatisfiable_or_exists_booleanUCQ`: over a
  relational language and nonempty structures, an existential-positive sentence is always true,
  never true, or equivalent to a Boolean union of conjunctive queries.
* `ex_not_self_eq_preserved_and_ne_booleanUCQ`: the unsatisfiable sentence `∃ x, ¬ x = x` is
  preserved under homomorphisms and is not equivalent to a Boolean union of conjunctive queries on
  finite nonempty structures.
-/

@[expose] public section

namespace FirstOrder.Language

open Structure

universe u v w u'

/-- **Existential-positive formulas.** For a first-order language $L$, the existential-positive
formulas are those built from $\bot$ (false), $\top$ (true) and the atomic formulas, which are
equalities of terms and relation symbols applied to terms, by conjunction, disjunction and
existential quantification. Negation, implication and universal quantification do not occur. -/
inductive BoundedFormula.IsExistentialPositive {L : Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Falsity. -/
  | bot {n : ℕ} : IsExistentialPositive (⊥ : L.BoundedFormula α n)
  /-- Truth. -/
  | top {n : ℕ} : IsExistentialPositive (⊤ : L.BoundedFormula α n)
  /-- An atomic formula. -/
  | of_isAtomic {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : IsExistentialPositive φ
  /-- A conjunction. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n} (hφ : IsExistentialPositive φ)
      (hψ : IsExistentialPositive ψ) : IsExistentialPositive (φ ⊓ ψ)
  /-- A disjunction. -/
  | sup {n : ℕ} {φ ψ : L.BoundedFormula α n} (hφ : IsExistentialPositive φ)
      (hψ : IsExistentialPositive ψ) : IsExistentialPositive (φ ⊔ ψ)
  /-- An existential quantification. -/
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsExistentialPositive φ) :
      IsExistentialPositive φ.ex

/-- **Boolean union of conjunctive queries without constants.** For a first-order language $L$, a
nonempty finite list of disjuncts, each of which is a nonempty finite list of atoms
$R(x_1, \dots, x_n)$, where $R$ is an $n$-ary relation symbol of $L$ and $x_1, \dots, x_n$ are
variables, indexed by the natural numbers. Function symbols, constants and equality do not
occur. -/
structure BooleanUCQ (L : Language.{u, v}) where
  /-- The disjuncts, each given by its atoms. -/
  disjuncts : List (List (Σ n, L.Relations n × (Fin n → ℕ)))
  /-- There is at least one disjunct. -/
  disjuncts_ne_nil : disjuncts ≠ []
  /-- Every disjunct has at least one atom. -/
  atoms_ne_nil : ∀ q ∈ disjuncts, q ≠ []

/-- **Truth of a Boolean union of conjunctive queries.** Let $U$ be a Boolean union of conjunctive
queries without constants over a first-order language $L$: a nonempty finite list of disjuncts, each
a nonempty finite list of atoms $R(x_1, \dots, x_n)$ in variables. It is true in an $L$-structure
$M$ when for some disjunct there is an assignment of elements of $M$ to the variables that makes
every atom of that disjunct true in $M$. -/
def BooleanUCQ.Realize {L : Language.{u, v}} (U : L.BooleanUCQ) (M : Type w) [L.Structure M] :
    Prop :=
  ∃ q ∈ U.disjuncts, ∃ σ : ℕ → M, ∀ a ∈ q, RelMap a.2.1 (σ ∘ a.2.2)

variable {L : Language.{u, v}}

/-- Atoms and equalities between variables: a conjunctive query that may contain equalities. -/
private abbrev Conj (L : Language.{u, v}) :=
  List (Σ n, L.Relations n × (Fin n → ℕ)) × List (ℕ × ℕ)

private def Conj.Holds (q : Conj L) {M : Type w} [L.Structure M] (σ : ℕ → M) : Prop :=
  (∀ a ∈ q.1, RelMap a.2.1 (σ ∘ a.2.2)) ∧ ∀ e ∈ q.2, σ e.1 = σ e.2

private def Conj.rename (f : ℕ → ℕ) (q : Conj L) : Conj L :=
  (q.1.map fun a => ⟨a.1, a.2.1, f ∘ a.2.2⟩, q.2.map (Prod.map f f))

private theorem Conj.holds_rename (f : ℕ → ℕ) (q : Conj L) {M : Type w} [L.Structure M]
    (σ : ℕ → M) : (q.rename f).Holds σ ↔ q.Holds (σ ∘ f) := by
  simp only [Conj.Holds, Conj.rename, List.forall_mem_map, Function.comp_assoc, Prod.map_fst,
    Prod.map_snd, Function.comp_apply]

/-- The formula `φ` in the free variables `0, …, n - 1` is a finite disjunction of existentially
quantified conjunctions of atoms and equalities, on all nonempty structures in the universe `w`. -/
private def HasNormalForm {n : ℕ} (φ : L.BoundedFormula Empty n) : Prop :=
  ∃ U : List (Conj L), ∀ (M : Type w) [L.Structure M] [Nonempty M] (v : Empty → M) (xs : Fin n → M),
    φ.Realize v xs ↔ ∃ q ∈ U, ∃ σ : ℕ → M, (∀ i : Fin n, σ i = xs i) ∧ q.Holds σ

/-- Every tuple is the start of an assignment. -/
private theorem exists_extend {M : Type w} [Nonempty M] {n : ℕ} (xs : Fin n → M) :
    ∃ σ : ℕ → M, ∀ i : Fin n, σ i = xs i := by
  classical
  exact ⟨fun k => if h : k < n then xs ⟨k, h⟩ else Classical.arbitrary M, fun i => by simp⟩

/-- Two assignments that agree on the first `n` variables combine into one, after renaming the
other variables apart. -/
private theorem exists_combine {M : Type w} {n : ℕ} (σ₁ σ₂ : ℕ → M)
    (h : ∀ i < n, σ₁ i = σ₂ i) : ∃ σ : ℕ → M,
      σ ∘ (fun k => if k < n then k else n + 2 * (k - n)) = σ₁ ∧
      σ ∘ (fun k => if k < n then k else n + 2 * (k - n) + 1) = σ₂ := by
  refine ⟨fun k => if k < n then σ₁ k else if (k - n) % 2 = 0 then σ₁ (n + (k - n) / 2)
    else σ₂ (n + (k - n) / 2), funext fun k => ?_, funext fun k => ?_⟩
  · by_cases hk : k < n
    · simp [hk]
    · have h1 : ¬ n + 2 * (k - n) < n := by omega
      have h2 : (n + 2 * (k - n) - n) % 2 = 0 := by omega
      have h3 : n + (n + 2 * (k - n) - n) / 2 = k := by omega
      simp only [Function.comp_apply, hk, ite_false, h1, h2, ite_true, h3]
  · by_cases hk : k < n
    · simp [hk, h k hk]
    · have h1 : ¬ n + 2 * (k - n) + 1 < n := by omega
      have h2 : ¬ (n + 2 * (k - n) + 1 - n) % 2 = 0 := by omega
      have h3 : n + (n + 2 * (k - n) + 1 - n) / 2 = k := by omega
      simp only [Function.comp_apply, hk, ite_false, h1, h2, h3]

/-- Over a relational language, a term in the variables of a formula is a variable. -/
private theorem exists_eq_var [L.IsRelational] {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) :
    ∃ i : Fin n, t = Term.var (Sum.inr i) := by
  cases t with
  | var x =>
    cases x with
    | inl x => exact x.elim
    | inr i => exact ⟨i, rfl⟩
  | func f _ => exact isEmptyElim f

private theorem hasNormalForm [L.IsRelational] {n : ℕ} {φ : L.BoundedFormula Empty n}
    (hφ : φ.IsExistentialPositive) : HasNormalForm.{u, v, w} φ := by
  induction hφ with
  | bot => exact ⟨[], by simp⟩
  | top =>
    refine ⟨[([], [])], fun M _ _ v xs => ?_⟩
    obtain ⟨σ, hσ⟩ := exists_extend xs
    simp only [BoundedFormula.realize_top, true_iff]
    exact ⟨_, List.mem_singleton_self _, σ, hσ, by simp [Conj.Holds]⟩
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨i, rfl⟩ := exists_eq_var t₁
      obtain ⟨j, rfl⟩ := exists_eq_var t₂
      refine ⟨[([], [(i, j)])], fun M _ _ v xs => ?_⟩
      simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
        List.mem_singleton, exists_eq_left, Conj.Holds, List.not_mem_nil, false_imp_iff,
        implies_true, true_and, forall_eq]
      constructor
      · intro hij
        obtain ⟨σ, hσ⟩ := exists_extend xs
        exact ⟨σ, hσ, by rw [hσ, hσ, hij]⟩
      · rintro ⟨σ, hσ, hij⟩
        rwa [hσ, hσ] at hij
    | rel R ts =>
      choose idx hidx using fun k => exists_eq_var (ts k)
      refine ⟨[([⟨_, R, fun k => idx k⟩], [])], fun M _ _ v xs => ?_⟩
      have hts : (fun k => (ts k).realize (Sum.elim v xs)) = fun k => xs (idx k) :=
        funext fun k => by rw [hidx k, Term.realize_var, Sum.elim_inr]
      simp only [BoundedFormula.realize_rel, hts, List.mem_singleton, exists_eq_left, Conj.Holds,
        List.not_mem_nil, false_imp_iff, implies_true, and_true, forall_eq]
      constructor
      · intro hR
        obtain ⟨σ, hσ⟩ := exists_extend xs
        refine ⟨σ, hσ, ?_⟩
        have hcomp : (σ ∘ fun k => (idx k : ℕ)) = fun k => xs (idx k) := funext fun k => hσ _
        rwa [hcomp]
      · rintro ⟨σ, hσ, hR⟩
        have hcomp : (σ ∘ fun k => (idx k : ℕ)) = fun k => xs (idx k) := funext fun k => hσ _
        rwa [hcomp] at hR
  | @inf n φ ψ _ _ ihφ ihψ =>
    obtain ⟨U, hU⟩ := ihφ
    obtain ⟨V, hV⟩ := ihψ
    let f₁ : ℕ → ℕ := fun k => if k < n then k else n + 2 * (k - n)
    let f₂ : ℕ → ℕ := fun k => if k < n then k else n + 2 * (k - n) + 1
    refine ⟨U.flatMap fun q => V.map fun q' =>
      ((q.rename f₁).1 ++ (q'.rename f₂).1, (q.rename f₁).2 ++ (q'.rename f₂).2),
      fun M _ _ v xs => ?_⟩
    have happ (q q' : Conj L) (σ : ℕ → M) :
        Conj.Holds ((q.rename f₁).1 ++ (q'.rename f₂).1, (q.rename f₁).2 ++ (q'.rename f₂).2) σ ↔
          q.Holds (σ ∘ f₁) ∧ q'.Holds (σ ∘ f₂) := by
      rw [← Conj.holds_rename, ← Conj.holds_rename]
      simp only [Conj.Holds, List.forall_mem_append]
      tauto
    have hf (σ : ℕ → M) (i : Fin n) : (σ ∘ f₁) i = σ i ∧ (σ ∘ f₂) i = σ i := by
      simp [f₁, f₂]
    rw [BoundedFormula.realize_inf, hU M v xs, hV M v xs]
    constructor
    · rintro ⟨⟨q, hq, σ₁, hσ₁, h₁⟩, q', hq', σ₂, hσ₂, h₂⟩
      obtain ⟨σ, rfl, rfl⟩ := exists_combine (n := n) σ₁ σ₂
        fun i hi => (hσ₁ ⟨i, hi⟩).trans (hσ₂ ⟨i, hi⟩).symm
      exact ⟨_, List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨q', hq', rfl⟩⟩, σ,
        fun i => ((hf σ i).1.symm.trans (hσ₁ i)), (happ q q' σ).mpr ⟨h₁, h₂⟩⟩
    · rintro ⟨_, hmem, σ, hσ, h⟩
      obtain ⟨q, hq, hmem⟩ := List.mem_flatMap.mp hmem
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hmem
      obtain ⟨h₁, h₂⟩ := (happ q q' σ).mp h
      exact ⟨⟨q, hq, _, fun i => (hf σ i).1.trans (hσ i), h₁⟩,
        q', hq', _, fun i => (hf σ i).2.trans (hσ i), h₂⟩
  | sup _ _ ihφ ihψ =>
    obtain ⟨U, hU⟩ := ihφ
    obtain ⟨V, hV⟩ := ihψ
    refine ⟨U ++ V, fun M _ _ v xs => ?_⟩
    simp only [BoundedFormula.realize_sup, hU M v xs, hV M v xs, List.mem_append, or_and_right,
      exists_or]
  | @ex n φ _ ih =>
    obtain ⟨U, hU⟩ := ih
    refine ⟨U, fun M _ _ v xs => ?_⟩
    simp only [BoundedFormula.realize_ex, hU M v]
    constructor
    · rintro ⟨x, q, hq, σ, hσ, h⟩
      refine ⟨q, hq, σ, fun i => ?_, h⟩
      simpa using hσ i.castSucc
    · rintro ⟨q, hq, σ, hσ, h⟩
      refine ⟨σ n, q, hq, σ, fun i => ?_, h⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simpa using hσ j

/-- Replacing each variable by a representative of its class removes the equalities. -/
private theorem exists_atoms (q : Conj L) : ∃ p : List (Σ n, L.Relations n × (Fin n → ℕ)),
    ∀ (M : Type w) [L.Structure M],
      (∃ σ : ℕ → M, q.Holds σ) ↔ ∃ σ : ℕ → M, ∀ a ∈ p, RelMap a.2.1 (σ ∘ a.2.2) := by
  let s : Setoid ℕ := Relation.EqvGen.setoid fun i j => (i, j) ∈ q.2
  let rep : ℕ → ℕ := fun i => (Quotient.mk s i).out
  refine ⟨q.1.map fun a => ⟨a.1, a.2.1, rep ∘ a.2.2⟩, fun M _ => ?_⟩
  simp only [List.forall_mem_map, ← Function.comp_assoc]
  constructor
  · rintro ⟨σ, hatoms, heq⟩
    refine ⟨σ, ?_⟩
    have hgen {i j : ℕ} (h : Relation.EqvGen (fun i j => (i, j) ∈ q.2) i j) : σ i = σ j := by
      induction h with
      | rel i j h => exact heq _ h
      | refl i => rfl
      | symm i j _ ih => exact ih.symm
      | trans i j k _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hrep : σ ∘ rep = σ := funext fun i => hgen (Quotient.mk_out (s := s) i)
    rwa [hrep]
  · rintro ⟨σ, hσ⟩
    refine ⟨σ ∘ rep, hσ, fun e he => ?_⟩
    have hclass : Quotient.mk s e.1 = Quotient.mk s e.2 :=
      Quotient.sound (Relation.EqvGen.rel _ _ he)
    simp only [Function.comp_apply, rep, hclass]

/-- **Existential-positive sentences are unions of conjunctive queries or trivial.** Let $L$ be a
first-order language without function symbols, hence without constants, and let $\varphi$ be an
existential-positive sentence over $L$: it is built from $\bot$, $\top$, equalities and relational
atoms by conjunction, disjunction and existential quantification. Then $\varphi$ is true in every
nonempty $L$-structure, or false in every nonempty $L$-structure, or equivalent on all nonempty
$L$-structures to a union $\bigvee_i \exists \bar x\, \bigwedge_j R_{ij}(\bar x_{ij})$ with at least
one disjunct and at least one relational atom in each disjunct, where the entries of the
$\bar x_{ij}$ are variables. The structures may be finite or infinite. -/
theorem BoundedFormula.IsExistentialPositive.valid_or_unsatisfiable_or_exists_booleanUCQ
    [L.IsRelational] {φ : L.Sentence} (hφ : BoundedFormula.IsExistentialPositive φ) :
    (∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ φ) ∨
    (∀ (M : Type w) [L.Structure M] [Nonempty M], ¬ M ⊨ φ) ∨
    ∃ U : L.BooleanUCQ, ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ φ ↔ U.Realize M := by
  classical
  obtain ⟨U, hU⟩ := hasNormalForm.{u, v, w} hφ
  choose p hp using exists_atoms.{u, v, w} (L := L)
  have hreal (M : Type w) [L.Structure M] [Nonempty M] : M ⊨ φ ↔
      ∃ q ∈ U.map p, ∃ σ : ℕ → M, ∀ a ∈ q, RelMap a.2.1 (σ ∘ a.2.2) := by
    refine (hU M default default).trans ?_
    simp only [IsEmpty.forall_iff, true_and, List.mem_map, exists_exists_and_eq_and, hp]
  by_cases hnil : U.map p = []
  · refine Or.inr (Or.inl fun M _ _ hM => ?_)
    simpa [hnil] using (hreal M).mp hM
  by_cases htriv : [] ∈ U.map p
  · exact Or.inl fun M _ _ =>
      (hreal M).mpr ⟨[], htriv, fun _ => Classical.arbitrary M, by simp⟩
  · exact Or.inr (Or.inr ⟨⟨U.map p, hnil, fun q hq h => htriv (h ▸ hq)⟩, hreal⟩)

/-- **An unsatisfiable sentence preserved under homomorphisms.** Let $L$ be a first-order language
and let $\varphi$ be the sentence $\exists x\, \neg(x = x)$.

1. $\varphi$ is false in every $L$-structure.
2. If there is a homomorphism from an $L$-structure $M$ to an $L$-structure $N$ and $\varphi$ is
   true in $M$, then $\varphi$ is true in $N$.
3. No union $\bigvee_i \exists \bar x\, \bigwedge_j R_{ij}(\bar x_{ij})$ with at least one disjunct
   and at least one relational atom in each disjunct, where the entries of the $\bar x_{ij}$ are
   variables, has the same truth value as $\varphi$ on every finite nonempty $L$-structure. -/
theorem ex_not_self_eq_preserved_and_ne_booleanUCQ (L : Language.{u, v}) :
    (∀ (M : Type w) [L.Structure M], ¬ M ⊨ (∃' ∼(&0 =' &0) : L.Sentence)) ∧
    (∀ (M N : Type w) [L.Structure M] [L.Structure N], (M →[L] N) →
      M ⊨ (∃' ∼(&0 =' &0) : L.Sentence) → N ⊨ (∃' ∼(&0 =' &0) : L.Sentence)) ∧
    ∀ U : L.BooleanUCQ, ¬ ∀ (M : Type w) [L.Structure M] [Finite M] [Nonempty M],
      M ⊨ (∃' ∼(&0 =' &0) : L.Sentence) ↔ U.Realize M := by
  have hfalse (M : Type w) [L.Structure M] : ¬ M ⊨ (∃' ∼(&0 =' &0) : L.Sentence) := by
    simp [Sentence.Realize, Formula.Realize]
  refine ⟨hfalse, fun M N _ _ _ h => (hfalse M h).elim, fun U hU => ?_⟩
  -- Every atom is true in the one-point structure whose relations all hold.
  let : L.Structure PUnit.{w + 1} := ⟨fun _ _ => PUnit.unit, fun _ _ => True⟩
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ U.disjuncts_ne_nil
  exact hfalse PUnit ((hU PUnit).mpr ⟨q, hq, fun _ => PUnit.unit, fun _ _ => trivial⟩)

end FirstOrder.Language
