/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Satisfiability

/-!
# Term bounds for bounded arithmetic

A bound on the number of variables in scope is not a bound on the values a quantifier ranges over.
Here a quantifier is bounded if its range is cut off at a term not containing the new variable.

To bound witnesses uniformly, name the inputs by constants. If every term bound fails, a
countermodel for a common majorant refutes every bound in a given finite family. Compactness
gives a model refuting all the bounds at once. Its elements below term values form an initial
substructure. Bounded formulas are absolute there, but any witness in the substructure is below
a term value, a contradiction.
-/

@[expose] public section

namespace FirstOrder.Language.BoundedFormula

open FirstOrder Language

variable {L : Language} [L.IsOrdered] {α : Type*}

/-- **Term-bounded formulas.** The class $\Delta_0$ is generated from quantifier-free formulas by
implication and quantifiers $\forall y\le t$ and $\exists y\le t$, where $y$ is absent from $t$.
Negation and the other Boolean connectives are expressible with implication and falsity. -/
inductive IsTermBounded : {n : ℕ} → L.BoundedFormula α n → Prop
  /-- **Quantifier-free base.** Every quantifier-free formula belongs to $\Delta_0$. -/
  | of_isQF {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF) : IsTermBounded φ
  /-- **Implication.** If $\varphi,\psi\in\Delta_0$, then $\varphi\to\psi\in\Delta_0$. -/
  | imp {n : ℕ} {φ ψ : L.BoundedFormula α n} (hφ : IsTermBounded φ) (hψ : IsTermBounded ψ) :
      IsTermBounded (φ ⟹ ψ)
  /-- **Bounded universal quantification.** Bind the new variable by $\forall y\le t$. -/
  | allLE {n : ℕ} (t : L.Term (α ⊕ Fin n)) {φ : L.BoundedFormula α (n + 1)}
      (hφ : IsTermBounded φ) :
      IsTermBounded (((&(Fin.last n)).le (t.relabel (Sum.map id Fin.castSucc)) ⟹ φ).all)
  /-- **Bounded existential quantification.** Bind the new variable by $\exists y\le t$. -/
  | exLE {n : ℕ} (t : L.Term (α ⊕ Fin n)) {φ : L.BoundedFormula α (n + 1)}
      (hφ : IsTermBounded φ) :
      IsTermBounded (((&(Fin.last n)).le (t.relabel (Sum.map id Fin.castSucc)) ⊓ φ).ex)

variable {n : ℕ}

private theorem realize_guard {M : Type*} [L.Structure M] [LE M] [L.OrderedStructure M]
    {t : L.Term (α ⊕ Fin n)} {v : α → M} {xs : Fin n → M} {a : M} :
    ((&(Fin.last n)).le (t.relabel (Sum.map id Fin.castSucc))).Realize v (Fin.snoc xs a) ↔
      a ≤ t.realize (Sum.elim v xs) := by
  rw [Term.realize_le, Term.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  simp [Function.comp_def]

/-- **Absoluteness on initial segments.** If $I$ is a downward-closed substructure of $M$, a
term-bounded formula with parameters and assigned variables in $I$ has the same truth value in
$I$ and in $M$. -/
theorem IsTermBounded.realize_initialSegment {M : Type*} [L.Structure M] [LE M]
    [L.OrderedStructure M] {φ : L.BoundedFormula α n} (hφ : IsTermBounded φ)
    {S : L.Substructure M} (hS : IsLowerSet (S : Set M)) {v : α → S} {xs : Fin n → S} :
    φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs := by
  induction hφ with
  | of_isQF h => exact h.realize_embedding S.subtype
  | imp _ _ ihφ ihψ => simp only [realize_imp, ihφ, ihψ]
  | allLE t _ ih =>
    simp only [realize_all, realize_imp, realize_guard, ← Sum.comp_elim,
      realize_term_substructure]
    constructor
    · intro h a ha
      apply (ih (xs := Fin.snoc xs a)).mp
      rw [Fin.comp_snoc]
      exact h a ha
    · intro h a ha
      let b : S := ⟨a, hS ha (t.realize (Sum.elim v xs)).property⟩
      have hb := (ih (xs := Fin.snoc xs b)).mpr (h b ha)
      rwa [Fin.comp_snoc] at hb
  | exLE t _ ih =>
    simp only [realize_ex, realize_inf, realize_guard, ← Sum.comp_elim,
      realize_term_substructure]
    constructor
    · rintro ⟨a, ha, hφa⟩
      let b : S := ⟨a, hS ha (t.realize (Sum.elim v xs)).property⟩
      refine ⟨b, ha, (ih (xs := Fin.snoc xs b)).mp ?_⟩
      rwa [Fin.comp_snoc]
    · rintro ⟨a, ha, hφa⟩
      have hb := (ih (xs := Fin.snoc xs a)).mpr hφa
      rw [Fin.comp_snoc] at hb
      exact ⟨a, ha, hb⟩

/-- **Universal closures of term-bounded formulas.** These are the formulas of the form
$\forall z_1\cdots\forall z_r\,\theta$, where $r\ge 0$ and $\theta$ is term-bounded. -/
inductive IsUniversallyTermBounded : {m : ℕ} → L.BoundedFormula α m → Prop
  /-- **Bounded matrix.** No universal prefix is needed for a term-bounded formula. -/
  | matrix {m : ℕ} {φ : L.BoundedFormula α m} (hφ : IsTermBounded φ) : IsUniversallyTermBounded φ
  /-- **Universal prefix.** Prefixing another universal quantifier preserves the class. -/
  | all {m : ℕ} {φ : L.BoundedFormula α (m + 1)} (hφ : IsUniversallyTermBounded φ) :
      IsUniversallyTermBounded φ.all

/-- **Preservation of bounded axioms on cuts.** A universal closure of a term-bounded formula
true in $M$ remains true in every downward-closed substructure, at assignments from that
substructure. -/
theorem IsUniversallyTermBounded.realize_initialSegment {M : Type*} [L.Structure M] [LE M]
    [L.OrderedStructure M] {φ : L.BoundedFormula α n} (hφ : IsUniversallyTermBounded φ)
    (S : L.Substructure M) (hS : IsLowerSet (S : Set M)) (v : α → S) (xs : Fin n → S) :
    φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) → φ.Realize v xs := by
  induction hφ with
  | matrix h => exact (h.realize_initialSegment hS (v := v) (xs := xs)).mp
  | all _ ih =>
    intro h a
    apply ih (Fin.snoc xs a)
    rw [Fin.comp_snoc]
    exact h a

end FirstOrder.Language.BoundedFormula

namespace FirstOrder.Language.Theory

open FirstOrder Language

universe u v

variable {L : Language.{u, v}} [L.IsOrdered] {T : L.Theory} {k : ℕ}

/-- **Arithmetic term bounds.** In each model of $T$, the order is a preorder. There is a
constant, a binary term $j$ with $x,y\le j(x,y)$, and for each function symbol $f$ a term $g$
such that $\bar a\le\bar b$ coordinatewise implies $f(\bar a)\le g(\bar b)$. These need only
be bounds: the symbols themselves need not be monotone. -/
structure HasArithmeticBounds (T : L.Theory) : Prop where
  /-- **Closed term.** A nullary symbol supplies a term in the empty context. -/
  constant : Nonempty L.Constants
  /-- **Preorder.** In each model, $x\le x$ and $x\le y\le z$ implies $x\le z$. -/
  preorder : ∀ M : T.ModelType.{u, v, max u v}, M ⊨ L.preorderTheory
  /-- **Common bound.** There is a binary term $j$ such that $x,y\le j(x,y)$. -/
  pair : ∃ j : L.Term (Fin 2), ∀ (M : T.ModelType.{u, v, max u v}) (b : Fin 2 → M) (i : Fin 2),
    (L.leOfStructure M).le (b i) (j.realize b)
  /-- **Function bound.** For each $f$ a term $g$ satisfies
  $\bar a\le\bar b\Rightarrow f(\bar a)\le g(\bar b)$. -/
  majorant : ∀ {r : ℕ} (f : L.Functions r), ∃ g : L.Term (Fin r),
    ∀ (M : T.ModelType.{u, v, max u v}) (a b : Fin r → M),
      (∀ i, (L.leOfStructure M).le (a i) (b i)) →
        (L.leOfStructure M).le (Structure.funMap f a) (g.realize b)

private theorem finite_term_bound (H : T.HasArithmeticBounds) (s : Finset (L.Term (Fin k))) :
    ∃ b : L.Term (Fin k), ∀ (M : T.ModelType.{u, v, max u v}) (v : Fin k → M), ∀ t ∈ s,
      (L.leOfStructure M).le (t.realize v) (b.realize v) := by
  classical
  obtain ⟨j, hj⟩ := H.pair
  induction s using Finset.induction_on with
  | empty => exact ⟨H.constant.some.term, by simp⟩
  | insert t s _ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨j.subst ![t, b], fun M v a ha ↦ ?_⟩
    have instPreorderModel := H.preorder M
    let instPreorder := L.preorderOfModels M
    rw [Term.realize_subst]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact hj M (fun i ↦ (![a, b] i).realize v) 0
    · exact le_trans (hb M v a has) (hj M (fun i ↦ (![t, b] i).realize v) 1)

omit [L.IsOrdered] in
private theorem simultaneous_model (c : L.Constants) (P : L.Term (Fin k) → L.Formula (Fin k))
    (hfin : ∀ s : Finset (L.Term (Fin k)), ∃ (M : T.ModelType.{u, v, max u v}) (a : Fin k → M),
      ∀ t ∈ s, (P t).Realize a) :
    ∃ (M : T.ModelType.{u, v, max u v}) (a : Fin k → M), ∀ t, (P t).Realize a := by
  classical
  let U := (L.lhomWithConstants (Fin k)).onTheory T
  let A (t : L.Term (Fin k)) : L[[Fin k]].Theory := U ∪ {Formula.equivSentence (P t)}
  have hs : IsSatisfiable (⋃ t, A t) := by
    apply (isSatisfiable_iUnion_iff_isSatisfiable_iUnion_finset A).mpr
    intro s
    obtain ⟨M, a, ha⟩ := hfin s
    let instConstants : (constantsOn (Fin k)).Structure M := constantsOn.structure a
    have hU : M ⊨ U := (LHom.onTheory_model _ _).mpr M.is_model
    have hsmall : M ⊨ ⋃ t ∈ s, A t := by
      constructor
      intro σ hσ
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hσ
      obtain ⟨hts, htσ⟩ := Set.mem_iUnion.mp ht
      rcases htσ with hbase | hsingle
      · exact U.realize_sentence_of_mem hbase
      · rw [Set.mem_singleton_iff.mp hsingle, Formula.realize_equivSentence]
        exact ha t hts
    exact Model.isSatisfiable M
  obtain ⟨N⟩ := hs
  let instReduct : L.Structure N := (L.lhomWithConstants (Fin k)).reduct N
  have hU : N ⊨ U := N.is_model.mono fun σ hσ ↦ Set.mem_iUnion.mpr ⟨c.term, Or.inl hσ⟩
  have hN : N ⊨ T := (LHom.onTheory_model _ _).mp hU
  refine ⟨ModelType.of T N, fun i ↦ (L.con i : N), fun t ↦ ?_⟩
  exact (Formula.realize_equivSentence N (P t)).mp
    (realize_sentence_of_mem (⋃ t, A t)
      (Set.mem_iUnion.mpr ⟨t, Or.inr rfl⟩))

/-- **Bounding the outer witness.** For $\varphi(\bar x,y)$ and a term $t(\bar x)$,
this is the formula $\exists y\,(y\le t(\bar x)\land\varphi(\bar x,y))$. -/
def _root_.FirstOrder.Language.BoundedFormula.existsLETerm (φ : L.BoundedFormula (Fin k) 1)
    (t : L.Term (Fin k)) : L.Formula (Fin k) :=
  ((&0).le (t.relabel Sum.inl) ⊓ φ).ex

private theorem realize_existsLETerm {M : Type*} [L.Structure M] [LE M] [L.OrderedStructure M]
    {φ : L.BoundedFormula (Fin k) 1} {t : L.Term (Fin k)} {a : Fin k → M} :
    (φ.existsLETerm t).Realize a ↔ ∃ y ≤ t.realize a, φ.Realize a (Fin.snoc default y) := by
  delta BoundedFormula.existsLETerm
  simp [Formula.Realize, Term.realize_relabel, Fin.snoc]

private def termCut (H : T.HasArithmeticBounds) (M : T.ModelType.{u, v, max u v})
    (a : Fin k → M) : L.Substructure M where
  carrier := {y | ∃ t : L.Term (Fin k), (L.leOfStructure M).le y (t.realize a)}
  fun_mem f y hy := by
    choose ts hts using hy
    obtain ⟨g, hg⟩ := H.majorant f
    exact ⟨g.subst ts, by rw [Term.realize_subst]; exact hg M y _ hts⟩

/-- **Parikh bounding for theories preserved on cuts.** Suppose the arithmetic operations have
term bounds and initial substructures of models of $T$ are models of $T$. If the term-bounded
matrix $\varphi(\bar x,y)$ has a witness for every assignment in every model of $T$, there is a
single term $t(\bar x)$ such that $T\models\forall\bar x\,\exists y\le t(\bar x)\,\varphi$. -/
theorem exists_term_bound_of_initialSegments (H : T.HasArithmeticBounds)
    (hcuts : ∀ (M : T.ModelType.{u, v, max u v}) (S : L.Substructure M),
      @IsLowerSet M (L.leOfStructure M) (S : Set M) → S ⊨ T)
    {φ : L.BoundedFormula (Fin k) 1} (hφ : φ.IsTermBounded) (h : T ⊨ᵇ φ.ex) :
    ∃ t : L.Term (Fin k), T ⊨ᵇ φ.existsLETerm t := by
  classical
  by_contra! hn
  have hfin (s : Finset (L.Term (Fin k))) :
      ∃ (M : T.ModelType.{u, v, max u v}) (a : Fin k → M),
        ∀ t ∈ s, (φ.existsLETerm t).not.Realize a := by
    obtain ⟨b, hb⟩ := finite_term_bound H s
    have hbad := hn b
    rw [models_formula_iff] at hbad
    push Not at hbad
    obtain ⟨M, a, ha⟩ := hbad
    have instPreorderModel := H.preorder M
    let instPreorder := L.preorderOfModels M
    refine ⟨M, a, fun t ht hp ↦ ha ?_⟩
    obtain ⟨y, hy, hψ⟩ := realize_existsLETerm.mp hp
    exact realize_existsLETerm.mpr ⟨y, le_trans hy (hb M a t ht), hψ⟩
  obtain ⟨M, a, ha⟩ := simultaneous_model H.constant.some (fun t ↦ (φ.existsLETerm t).not) hfin
  have instPreorderModel := H.preorder M
  let instPreorder := L.preorderOfModels M
  let S := termCut H M a
  have hS : IsLowerSet (S : Set M) := by
    rintro x y hyx ⟨t, ht⟩
    exact ⟨t, le_trans hyx ht⟩
  have instModel := hcuts M S hS
  let c : Fin k → S := fun i ↦ ⟨a i, Term.var i, le_rfl⟩
  have instNonempty : Nonempty S :=
    ⟨⟨(H.constant.some.term : L.Term (Fin k)).realize a, H.constant.some.term, le_rfl⟩⟩
  obtain ⟨y, hy⟩ := BoundedFormula.realize_ex.mp (h.realize_formula S (v := c))
  obtain ⟨t, ht⟩ := y.property
  apply ha t
  apply realize_existsLETerm.mpr
  refine ⟨y, ht, ?_⟩
  have habs := (hφ.realize_initialSegment hS (v := c)).mpr hy
  rw [Fin.comp_snoc] at habs
  exact habs

/-- **Parikh's theorem for universally bounded axioms.** Let the order and functions of $T$ have
arithmetic term bounds. If the axioms of $T$ are universal closures of term-bounded formulas,
then for every term-bounded $\varphi(\bar x,y)$, from $T\models\forall\bar x\,\exists y\,\varphi$
it follows that $T\models\forall\bar x\,\exists y\le t(\bar x)\,\varphi$ for some term $t$.

Source: [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*
(§5.1, Theorem 5.1.1)][Krajicek1995BoundedArithmetic] (not read; unverified). -/
theorem exists_term_bound_of_universallyTermBounded (H : T.HasArithmeticBounds)
    (hT : ∀ σ ∈ T, BoundedFormula.IsUniversallyTermBounded σ)
    {φ : L.BoundedFormula (Fin k) 1} (hφ : φ.IsTermBounded) (h : T ⊨ᵇ φ.ex) :
    ∃ t : L.Term (Fin k), T ⊨ᵇ φ.existsLETerm t := by
  apply exists_term_bound_of_initialSegments H _ hφ h
  intro M S hS
  let instLE := L.leOfStructure M
  constructor
  intro σ hσ
  apply (hT σ hσ).realize_initialSegment S hS default default
  have hσM : BoundedFormula.Realize σ (default : Empty → M) default := T.realize_sentence_of_mem hσ
  convert hσM using 1

end FirstOrder.Language.Theory
