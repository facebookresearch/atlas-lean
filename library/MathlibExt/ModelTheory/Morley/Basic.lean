/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Topology.Types
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Bundled
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Order
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.ModelTheory.Skolem

/-!
# Basic notions for Morley's categoricity theorem

This file sets up the vocabulary used in the proof of Morley's categoricity theorem along the
Baldwin–Lachlan route, following N. Ramsey, *Morley's Categoricity Theorem* (UChicago VIGRE REU
2010), §§2–6, and D. Marker, *Model Theory: An Introduction* (2002), Ch. 4–6.

## Main definitions

* `FirstOrder.Language.defSet φ b`: the subset of `M` defined by a formula $\varphi(x, \bar y)$
  with the parameters `b` substituted for $\bar y$.
* `FirstOrder.Language.ParamFormula`, `FirstOrder.Language.paramFormula`,
  `FirstOrder.Language.paramSentence`: a formula $\varphi(\bar x, \bar y)$ of `L` with parameters
  `a` from `A`, as data, as a formula of `L[[A]]`, and as a sentence of `L[[A]][[α]]`, the form in
  which it lies in a complete type.
* `FirstOrder.Language.TypesOver L A α`: the Stone space of complete `α`-types over
  $A \subseteq M$ (Marker, §4.1), and `FirstOrder.Language.tpOver L A v`, the type of `v` over
  `A`.
* `FirstOrder.Language.Theory.CompleteType.IsIsolated`: isolated types (Ramsey, Def. 2.4).
* `FirstOrder.Language.IsPartialElementary L A f`: partial elementary maps (Marker, §4.1), and
  `FirstOrder.Language.IsElementaryRel L G`, their graphs as relations.
* `FirstOrder.Language.Theory.OmegaStable` (Ramsey, Def. 3.2),
  `FirstOrder.Language.Theory.HasVaughtianPair` (Def. 4.2),
  `FirstOrder.Language.Theory.HasTwoCardinalModel` (after Def. 4.1),
  `FirstOrder.Language.IsAleph1Saturated`, `FirstOrder.Language.IsMinimalFormula` (Def. 6.1),
  `FirstOrder.Language.IsStronglyMinimalFormula`, `FirstOrder.Language.acl` (Def. 6.2),
  `FirstOrder.Language.IsPrimeOver` (Def. 3.1).

## Main results

* `FirstOrder.Language.tpOver_eq_tpOver_iff` and
  `FirstOrder.Language.isTopologicalBasis_typesWith_paramSentence`: types over `A` are determined
  by formulas with parameters from `A`, which give a basis of the Stone space.
* `FirstOrder.Language.Theory.CompleteType.IsIsolated.exists_tpOver_eq`: isolated types over
  $A \subseteq M$ in finitely many variables are realized in `M`.
* `FirstOrder.Language.IsPartialElementary.exists_insert_of_isIsolated` and
  `FirstOrder.Language.IsElementaryRel.exists_insert_of_isIsolated`: partial elementary maps
  extend at points of isolated type (Ramsey, proof of Theorem 3.5, stated there for
  $\omega$-stable `T`).
* `FirstOrder.Language.isStronglyMinimalFormula_comp_iff`: strong minimality transfers along
  elementary embeddings.
* `FirstOrder.Language.acl_acl`, `FirstOrder.Language.image_acl`, `FirstOrder.Language.mk_acl_le`:
  basic properties of the algebraic closure.

## Conventions

Theory-level notions (`OmegaStable`, `HasVaughtianPair`, `HasTwoCardinalModel`) quantify over
models; they are stated for `L : Language.{0, 0}` and models in `Type`, the setting of the final
theorem. One-variable formulas `φ : L.Formula (Unit ⊕ Fin n)` with parameters `a : Fin n → M`
are the working currency for definable sets.

## References

* N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU 2010.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002.
-/

@[expose] public section

universe u v w w' w''

open Cardinal Set

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]

/-! ### Definable sets with parameters -/

section DefSet

/-- The subset of `M` defined by the formula $\varphi(x, \bar y)$ with the parameters `b` for
$\bar y$; the parameters may be indexed by any type `β`. -/
def defSet {β : Type*} (φ : L.Formula (Unit ⊕ β)) (b : β → M) : Set M :=
  {x | φ.Realize (Sum.elim (fun _ => x) b)}

/-- Membership in `defSet φ b` unfolds to the realization of `φ`. -/
@[simp]
theorem mem_defSet {β : Type*} {φ : L.Formula (Unit ⊕ β)} {b : β → M} {x : M} :
    x ∈ defSet φ b ↔ φ.Realize (Sum.elim (fun _ => x) b) :=
  Iff.rfl

/-- The set defined by a negation is the complement. -/
@[simp]
theorem defSet_not {β : Type*} (φ : L.Formula (Unit ⊕ β)) (a : β → M) :
    defSet φ.not a = (defSet φ a)ᶜ :=
  Set.ext fun _ => Formula.realize_not

/-- The set defined by a conjunction is the intersection. -/
@[simp]
theorem defSet_inf {β : Type*} (φ ψ : L.Formula (Unit ⊕ β)) (a : β → M) :
    defSet (φ ⊓ ψ) a = defSet φ a ∩ defSet ψ a :=
  Set.ext fun _ => Formula.realize_inf

/-- The set defined by a disjunction is the union. -/
@[simp]
theorem defSet_sup {β : Type*} (φ ψ : L.Formula (Unit ⊕ β)) (a : β → M) :
    defSet (φ ⊔ ψ) a = defSet φ a ∪ defSet ψ a :=
  Set.ext fun _ => Formula.realize_sup

end DefSet

/-! ### Formulas with parameters -/

section Params

variable {A : Set M} {α : Type*} {n : ℕ}

variable (L) in
/-- The data of a formula $\varphi(\bar x, \bar y)$ of `L` in the variables `α ⊕ Fin n` together
with a tuple of parameters from `A` for $\bar y$: the working currency for formulas with
parameters. -/
abbrev ParamFormula (A : Set M) (α : Type*) : Type _ :=
  (n : ℕ) × L.Formula (α ⊕ Fin n) × (Fin n → A)

/-- The `L`-formula $\varphi(\bar x, \bar y)$ with constant symbols `a` substituted for $\bar y$, as
an `L[[γ]]`-formula in the variables $\bar x$. Usually `γ` is a set of parameters
$A \subseteq M$. -/
def paramFormula {γ : Type*} (φ : L.Formula (α ⊕ Fin n)) (a : Fin n → γ) : L[[γ]].Formula α :=
  BoundedFormula.constantsVarsEquiv.symm (φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ a)))

/-- The `L`-formula $\varphi(\bar x, \bar y)$ with constant symbols `a` substituted for $\bar y$, as
an `L[[γ]][[α]]`-sentence; for a set of parameters $A \subseteq M$ in place of `γ`, the form in
which it belongs to a complete type over `A`. -/
def paramSentence {γ : Type*} (φ : L.Formula (α ⊕ Fin n)) (a : Fin n → γ) :
    L[[γ]][[α]].Sentence :=
  Formula.equivSentence (paramFormula φ a)

omit [L.Structure M] in
/-- In any `L[[γ]]`-structure expanding an `L`-structure, `paramFormula φ a` holds at `v` iff `φ`
holds at `v` with the interpretations of the constants `a` for the parameters. -/
theorem realize_paramFormula' {γ : Type*} {N : Type*} [L.Structure N] [L[[γ]].Structure N]
    [(L.lhomWithConstants γ).IsExpansionOn N] (φ : L.Formula (α ⊕ Fin n)) (a : Fin n → γ)
    (v : α → N) :
    (paramFormula φ a).Realize v ↔ φ.Realize (Sum.elim v (fun i => (L.con (a i) : N))) := by
  rw [paramFormula, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
    _root_.Equiv.apply_symm_apply, ← Formula.Realize, Formula.realize_relabel]
  congr! 1
  ext (i | i) <;> rfl

/-- In `M`, `paramFormula φ a` holds at `v` iff `φ` holds at `v` with the parameters `a`. -/
@[simp]
theorem realize_paramFormula (φ : L.Formula (α ⊕ Fin n)) (a : Fin n → A) (v : α → M) :
    (paramFormula φ a).Realize v ↔ φ.Realize (Sum.elim v (Subtype.val ∘ a)) := by
  rw [realize_paramFormula']
  simp [Function.comp_def]

open Classical in
/-- Every `L[[A]]`-formula is a formula of `L` with finitely many parameters from `A`: the
parameters are the constants of `A` occurring in it. -/
noncomputable def paramData (χ : L[[A]].Formula α) : L.ParamFormula A α :=
  let χ' := BoundedFormula.constantsVarsEquiv χ
  let S := χ'.freeVarFinset.toLeft
  ⟨S.card, χ'.restrictFreeVar (fun x =>
      Sum.casesOn (motive := fun y => y ∈ χ'.freeVarFinset → α ⊕ Fin S.card) x.1
        (fun a ha => Sum.inr (S.equivFin ⟨a, Finset.mem_toLeft.2 ha⟩))
        (fun b _ => Sum.inl b) x.2),
    fun i => (S.equivFin.symm i).1⟩

omit [L.Structure M] in
/-- In any `L[[A]]`-structure expanding an `L`-structure, the parameter formula extracted by
`paramData` from `χ` holds exactly where `χ` does. -/
theorem realize_paramFormula_paramData {N : Type*} [L.Structure N] [L[[A]].Structure N]
    [(L.lhomWithConstants A).IsExpansionOn N] (χ : L[[A]].Formula α) (v : α → N) :
    (paramFormula (paramData χ).2.1 (paramData χ).2.2).Realize v ↔ χ.Realize v := by
  classical
  rw [realize_paramFormula']
  conv_rhs => rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
  unfold paramData
  dsimp only
  rw [Formula.Realize]
  refine BoundedFormula.realize_restrictFreeVar
    (Sum.elim (fun a : A => ((L.con a : L[[A]].Constants) : N)) v) ?_
  rintro ⟨x | x, hx⟩ <;> simp

omit [L.Structure M] in
/-- `paramSentence` commutes with negation. -/
@[simp]
theorem paramSentence_not {γ : Type*} {α : Type*} {n : ℕ} (φ : L.Formula (α ⊕ Fin n))
    (a : Fin n → γ) : paramSentence φ.not a = (paramSentence φ a).not :=
  rfl

end Params

/-! ### Types over parameter sets -/

section Types

variable (L)

/-- The space of complete `α`-types over a set of parameters $A \subseteq M$: complete types of the
complete `L[[A]]`-theory of `M`. -/
abbrev TypesOver (A : Set M) (α : Type*) :=
  (L[[A]].completeTheory M).CompleteType α

/-- The complete type of the tuple `v` over the set of parameters `A`, in a nonempty structure
`M`. -/
def tpOver [Nonempty M] (A : Set M) {α : Type*} (v : α → M) : L.TypesOver A α :=
  (L[[A]].completeTheory M).typeOf v

variable {L} {A : Set M} {α : Type*} {n : ℕ}

/-- A formula with parameters lies in the type of `v` over `A` iff `v` satisfies it. -/
@[simp]
theorem paramSentence_mem_tpOver [Nonempty M] (φ : L.Formula (α ⊕ Fin n)) (a : Fin n → A)
    (v : α → M) :
    paramSentence φ a ∈ L.tpOver A v ↔ φ.Realize (Sum.elim v (Subtype.val ∘ a)) := by
  rw [paramSentence, tpOver, Theory.CompleteType.formula_mem_typeOf, realize_paramFormula]

/-- The type of a tuple over `A` is realized in `M`. -/
theorem tpOver_mem_realizedTypes [Nonempty M] (v : α → M) :
    L.tpOver A v ∈ (L[[A]].completeTheory M).realizedTypes M α :=
  ⟨v, rfl⟩

omit [L.Structure M] in
/-- Every sentence lies in exactly the same complete types (over any `L[[A]]`-theory) as the
parameter formula `paramData` extracts from it. -/
theorem mem_iff_paramSentence_paramData {T : L[[A]].Theory} (p : T.CompleteType α)
    (ψ : L[[A]][[α]].Sentence) :
    paramSentence (paramData (Formula.equivSentence.symm ψ)).2.1
      (paramData (Formula.equivSentence.symm ψ)).2.2 ∈ p ↔ ψ ∈ p := by
  obtain ⟨N, v, rfl⟩ := Theory.exists_modelType_is_realized_in T p
  let _ : L.Structure N := (L.lhomWithConstants A).reduct N
  rw [paramSentence, Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf,
    _root_.Equiv.symm_apply_apply, realize_paramFormula_paramData]

omit [L.Structure M] in
/-- Every sentence of `L[[A]][[α]]` is equivalent, on all complete types, to a formula of `L` with
finitely many parameters from `A`. -/
theorem exists_paramSentence_iff (ψ : L[[A]][[α]].Sentence) :
    ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (a : Fin n → A),
      ∀ {T : L[[A]].Theory} (p : T.CompleteType α), paramSentence φ a ∈ p ↔ ψ ∈ p :=
  ⟨_, _, _, fun p => mem_iff_paramSentence_paramData p ψ⟩

omit [L.Structure M] in
/-- The clopen set of types containing a sentence is the clopen set of types containing the
parameter formula `paramData` extracts from it. -/
theorem typesWith_paramSentence_paramData (T : L[[A]].Theory) (ψ : L[[A]][[α]].Sentence) :
    T.typesWith (paramSentence (paramData (Formula.equivSentence.symm ψ)).2.1
      (paramData (Formula.equivSentence.symm ψ)).2.2) = T.typesWith ψ :=
  Set.ext fun p => mem_iff_paramSentence_paramData p ψ

omit [L.Structure M] in
/-- Two complete types over `A` agree if they contain the same formulas with parameters. -/
theorem Theory.CompleteType.ext_paramSentence {T : L[[A]].Theory} {p q : T.CompleteType α}
    (h : ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (a : Fin n → A),
      paramSentence φ a ∈ p ↔ paramSentence φ a ∈ q) : p = q :=
  SetLike.ext fun ψ => by
    rw [← mem_iff_paramSentence_paramData p, ← mem_iff_paramSentence_paramData q]
    exact h _ _ _

/-- In a nonempty structure, two tuples have the same type over `A` iff they satisfy the same
formulas with parameters from `A`. -/
theorem tpOver_eq_tpOver_iff [Nonempty M] {v w : α → M} :
    L.tpOver A v = L.tpOver A w ↔ ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (a : Fin n → A),
      φ.Realize (Sum.elim v (Subtype.val ∘ a)) ↔ φ.Realize (Sum.elim w (Subtype.val ∘ a)) := by
  refine ⟨fun h n φ a => by rw [← paramSentence_mem_tpOver, h, paramSentence_mem_tpOver],
    fun h => Theory.CompleteType.ext_paramSentence fun n φ a => ?_⟩
  rw [paramSentence_mem_tpOver, paramSentence_mem_tpOver]
  exact h n φ a

omit [L.Structure M] in
/-- The sets of complete types containing a given formula with parameters form a basis of the
topology of the type space. -/
theorem isTopologicalBasis_typesWith_paramSentence (T : L[[A]].Theory) :
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun x : L.ParamFormula A α => T.typesWith (paramSentence x.2.1 x.2.2)) := by
  convert CompleteType.isTopologicalBasis_range_typesWith (T := T) (α := α) using 1
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x => ⟨_, rfl⟩) ?_
  rintro _ ⟨ψ, rfl⟩
  exact ⟨_, typesWith_paramSentence_paramData T ψ⟩

/-- A complete type is isolated if it is an isolated point of the Stone space (Ramsey, Def. 2.4, for
$n$-types over a parameter set in a model; see
`Theory.CompleteType.isIsolated_iff_exists_paramSentence` for the form with an isolating
formula). -/
def Theory.CompleteType.IsIsolated {T : L.Theory} {α : Type*} (p : T.CompleteType α) : Prop :=
  IsOpen ({p} : Set (T.CompleteType α))

end Types

/-! ### Formulas with parameters along maps -/

section ParamFormulaAPI

omit [L.Structure M]

namespace ParamFormula

variable {A : Set M} {α : Type*}

/-- A formula $\varphi(\bar x, \bar y)$ with parameters `a` from `A` holds at `v` in a structure
`N`, where the parameters are sent to `N` by `f : A → N`. -/
def RealizeAlong (γ : L.ParamFormula A α) (f : A → N) (v : α → N) :
    Prop :=
  γ.2.1.Realize (Sum.elim v (f ∘ γ.2.2))

/-- The conjunction of two formulas with parameters. -/
noncomputable def conj (γ δ : L.ParamFormula A α) : L.ParamFormula A α :=
  ⟨γ.1 + δ.1, γ.2.1.relabel (Sum.map id (Fin.castAdd δ.1)) ⊓
    δ.2.1.relabel (Sum.map id (Fin.natAdd γ.1)), Fin.append γ.2.2 δ.2.2⟩

/-- A formula with parameters, with its free variables renamed along `σ`. -/
def relabelVars {β : Type*} (σ : α → β) (γ : L.ParamFormula A α) : L.ParamFormula A β :=
  ⟨γ.1, γ.2.1.relabel (Sum.map σ id), γ.2.2⟩

/-- The true formula, without parameters. -/
def verum : L.ParamFormula A α := ⟨0, ⊤, Fin.elim0⟩


/-- A conjunction of formulas with parameters holds iff both do. -/
@[simp]
theorem realizeAlong_conj (γ δ : L.ParamFormula A α) (f : A → N) (v : α → N) :
    (γ.conj δ).RealizeAlong f v ↔ γ.RealizeAlong f v ∧ δ.RealizeAlong f v := by
  simp only [RealizeAlong, conj, Formula.realize_inf, Formula.realize_relabel]
  refine and_congr ?_ ?_ <;> congr! 1 <;> ext (_ | _) <;> simp

/-- The true formula holds everywhere. -/
@[simp]
theorem realizeAlong_verum (f : A → N) (v : α → N) :
    (verum : L.ParamFormula A α).RealizeAlong f v := by
  simp [RealizeAlong, verum]

/-- Renaming the free variables along `σ` corresponds to precomposing the assignment with `σ`. -/
@[simp]
theorem realizeAlong_relabelVars {β : Type*} (σ : α → β) (γ : L.ParamFormula A α) (f : A → N)
    (v : β → N) : (γ.relabelVars σ).RealizeAlong f v ↔ γ.RealizeAlong f (v ∘ σ) := by
  simp only [RealizeAlong, relabelVars, Formula.realize_relabel, Sum.elim_comp_map,
    Function.comp_id]

/-- A formula with parameters, with its parameters moved along `g : A → B`. -/
def mapParams {M' : Type*} {B : Set M'} (g : A → B) (γ : L.ParamFormula A α) :
    L.ParamFormula B α :=
  ⟨γ.1, γ.2.1, g ∘ γ.2.2⟩

/-- Moving the parameters along `g` corresponds to precomposing the parameter map with `g`. -/
@[simp]
theorem realizeAlong_mapParams {M' : Type*} {B : Set M'} (g : A → B) (γ : L.ParamFormula A α)
    (f : B → N) (v : α → N) : (γ.mapParams g).RealizeAlong f v ↔ γ.RealizeAlong (f ∘ g) v :=
  Iff.rfl

/-- Elementary embeddings preserve the realization of formulas with parameters. -/
theorem realizeAlong_comp_elementaryEmbedding {P : Type*} [L.Structure P] (e : N ↪ₑ[L] P)
    (γ : L.ParamFormula A α) (f : A → N) (v : α → N) :
    γ.RealizeAlong (e ∘ f) (e ∘ v) ↔ γ.RealizeAlong f v := by
  rw [RealizeAlong, RealizeAlong, ← e.map_formula, Sum.comp_elim, Function.comp_assoc]

/-- A formula with parameters in finitely many variables is satisfiable iff its existential closure
holds at the parameters. -/
theorem exists_realizeAlong_iff_realize_iExs [Finite α] (γ : L.ParamFormula A α) (g : A → N) :
    (∃ v : α → N, γ.RealizeAlong g v) ↔
      (Formula.iExs α (γ.2.1.relabel Sum.swap)).Realize (g ∘ γ.2.2) := by
  rw [Formula.realize_iExs]
  refine exists_congr fun v => ?_
  rw [Formula.realize_relabel, RealizeAlong]
  congr! 1
  ext (_ | _) <;> rfl

/-- A formula with parameters, in finitely many variables, is satisfiable in `N` iff it is
satisfiable in an elementary extension of `N`. -/
theorem exists_realizeAlong_comp_elementaryEmbedding_iff [Finite α] {P : Type*} [L.Structure P]
    (e : N ↪ₑ[L] P) (γ : L.ParamFormula A α) (f : A → N) :
    (∃ v : α → P, γ.RealizeAlong (e ∘ f) v) ↔ ∃ v : α → N, γ.RealizeAlong f v := by
  rw [exists_realizeAlong_iff_realize_iExs, exists_realizeAlong_iff_realize_iExs,
    Function.comp_assoc, e.map_formula]

/-- The conjunction of a finite set of formulas with parameters. -/
noncomputable def finsetConj (s : Finset (L.ParamFormula A α)) : L.ParamFormula A α :=
  s.toList.foldr conj verum

/-- The conjunction of a finite set of formulas with parameters holds iff each of them does. -/
@[simp]
theorem realizeAlong_finsetConj (s : Finset (L.ParamFormula A α)) (f : A → N) (v : α → N) :
    (finsetConj s).RealizeAlong f v ↔ ∀ γ ∈ s, γ.RealizeAlong f v := by
  rw [finsetConj]
  simp_rw [← Finset.mem_toList]
  induction s.toList with
  | nil => simp
  | cons γ l ih => simp [ih]

end ParamFormula

end ParamFormulaAPI


/-! ### Partial elementary maps -/

section PartialElementary

variable (L)

/-- A map `f : A → N` from a subset $A \subseteq M$ is partial elementary if it preserves the truth
of every formula at every finite tuple from `A`. -/
def IsPartialElementary (A : Set M) (f : A → N) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)) (a : Fin n → A),
    φ.Realize (Subtype.val ∘ a) ↔ φ.Realize (f ∘ a)

variable {L}

namespace IsPartialElementary

variable {A B : Set M} {f : A → N} {P : Type*} [L.Structure P]


/-- Partial elementary maps preserve formulas in any finite set of variables. -/
theorem realize_formula (hf : L.IsPartialElementary A f) {β : Type*} [Finite β]
    (φ : L.Formula β) (a : β → A) : φ.Realize (Subtype.val ∘ a) ↔ φ.Realize (f ∘ a) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  have h := hf n (φ.relabel e) (a ∘ e.symm)
  simp only [Formula.realize_relabel] at h
  convert h using 2 <;> ext x <;> simp

/-- Partial elementary maps are injective. -/
theorem injective (hf : L.IsPartialElementary A f) : Function.Injective f := by
  intro x y h
  have := (hf 2 ((Term.var 0).equal (Term.var 1)) ![x, y]).2
  simp only [Formula.realize_equal, Term.realize_var, Function.comp_apply] at this
  exact Subtype.ext (this (by simpa using h))

/-- The restriction of an elementary embedding to a subset is partial elementary. -/
theorem _root_.FirstOrder.Language.ElementaryEmbedding.isPartialElementary (g : M ↪ₑ[L] N)
    (A : Set M) : L.IsPartialElementary A (fun a => g a) :=
  fun _ φ a => (g.map_formula φ (Subtype.val ∘ a)).symm

/-- The restriction of a partial elementary map to a subset is partial elementary. -/
theorem restrict (hf : L.IsPartialElementary A f) (hBA : B ⊆ A) :
    L.IsPartialElementary B (f ∘ Set.inclusion hBA) :=
  fun _ φ a => hf _ φ (Set.inclusion hBA ∘ a)

/-- Composing a partial elementary map with an elementary embedding gives a partial elementary
map. -/
theorem comp_elementaryEmbedding (hf : L.IsPartialElementary A f) (g : N ↪ₑ[L] P) :
    L.IsPartialElementary A (g ∘ f) :=
  fun n φ a => (hf n φ a).trans (g.map_formula φ (f ∘ a)).symm

/-- Precomposing a partial elementary map on `A` with an elementary embedding `g`, on a set `B` that
`g` maps into `A`, gives a partial elementary map. -/
theorem elementaryEmbedding_comp (hf : L.IsPartialElementary A f) (g : P ↪ₑ[L] M) {B : Set P}
    (hB : ∀ b ∈ B, g b ∈ A) :
    L.IsPartialElementary B (fun b => f ⟨g b, hB b b.2⟩) := by
  intro n φ a
  rw [← g.map_formula]
  exact hf n φ (fun i => ⟨g (a i), hB _ (a i).2⟩)

/-- The composition of partial elementary maps `f` and `g` is partial elementary, when the range of
`f` lies in the domain of `g`. -/
theorem comp {C : Set N} {g : C → P} (hf : L.IsPartialElementary A f)
    (hg : L.IsPartialElementary C g) (hfC : ∀ a, f a ∈ C) :
    L.IsPartialElementary A (fun a => g ⟨f a, hfC a⟩) :=
  fun n φ a => (hf n φ a).trans (hg n φ (fun i => ⟨f (a i), hfC (a i)⟩))

/-- The inverse of a partial elementary map, sending each point of the range to a chosen preimage,
is partial elementary. -/
theorem symm (hf : L.IsPartialElementary A f) :
    L.IsPartialElementary (Set.range f) (fun y => (Classical.choose y.2 : A).1) := by
  intro n φ b
  have hb : f ∘ (fun i => Classical.choose (b i).2) = Subtype.val ∘ b :=
    funext fun i => Classical.choose_spec (b i).2
  rw [← hb]
  exact (hf n φ _).symm

/-- A map is partial elementary if each finite tuple lies in a subset on which it is. -/
theorem of_forall_exists
    (h : ∀ (n : ℕ) (a : Fin n → A), ∃ (B : Set M) (hBA : B ⊆ A),
      (∀ i, (a i).1 ∈ B) ∧ L.IsPartialElementary B (f ∘ Set.inclusion hBA)) :
    L.IsPartialElementary A f := by
  intro n φ a
  obtain ⟨B, hBA, haB, hB⟩ := h n a
  exact hB n φ (fun i => ⟨a i, haB i⟩)

/-- The union of a nonempty directed family of partial elementary maps is partial elementary. -/
theorem iUnion {ι : Type*} [Nonempty ι] {B : ι → Set M} (hB : Directed (· ⊆ ·) B)
    {f : (⋃ i, B i) → N} (hf : ∀ i, L.IsPartialElementary (B i) (f ∘ Set.inclusion
      (Set.subset_iUnion B i))) :
    L.IsPartialElementary (⋃ i, B i) f := by
  refine of_forall_exists fun n a => ?_
  have hi : ∀ j, ∃ i, (a j).1 ∈ B i := fun j => Set.mem_iUnion.1 (a j).2
  choose g hg using hi
  obtain ⟨k, hk⟩ := hB.finite_le g
  exact ⟨B k, Set.subset_iUnion B k, fun j => hk j (hg j), hf k⟩

end IsPartialElementary

/-- The empty map is partial elementary iff the structures are elementarily equivalent. -/
theorem isPartialElementary_empty_iff (f : (∅ : Set M) → N) :
    L.IsPartialElementary (∅ : Set M) f ↔ L.ElementarilyEquivalent M N := by
  rw [elementarilyEquivalent_iff]
  refine ⟨fun h φ => ?_, fun h n φ a => ?_⟩
  · have := h 0 (φ.relabel (Empty.elim : Empty → Fin 0)) Fin.elim0
    simp only [Formula.realize_relabel] at this
    rwa [Subsingleton.elim ((Subtype.val ∘ Fin.elim0) ∘ Empty.elim) default,
      Subsingleton.elim ((f ∘ Fin.elim0) ∘ Empty.elim) default] at this
  · cases n with
    | zero =>
      have := h (φ.relabel (Fin.elim0 : Fin 0 → Empty))
      simp only [Sentence.Realize, Formula.realize_relabel] at this
      rwa [Subsingleton.elim (default ∘ Fin.elim0) (Subtype.val ∘ a),
        Subsingleton.elim (default ∘ Fin.elim0) (f ∘ a)] at this
    | succ n => exact ((a 0).2).elim

section ExtendPoint
variable {A : Set M}

/-- The map `f` extended by `b ↦ c` to `insert b A` (if `b ∈ A`, this is just `f`). -/
private noncomputable def extendPoint (f : A → N) (b : M) (c : N) :
    ↥(insert b A : Set M) → N :=
  haveI := Classical.dec
  fun x => if h : x.1 ∈ A then f ⟨x.1, h⟩ else c

private theorem extendPoint_of_mem (f : A → N) (b : M) (c : N) {x : M} (hx : x ∈ A) :
    extendPoint f b c ⟨x, Set.mem_insert_of_mem b hx⟩ = f ⟨x, hx⟩ := by
  simp [extendPoint, hx]

private theorem extendPoint_self (f : A → N) {b : M} (c : N) (hb : b ∉ A) :
    extendPoint f b c ⟨b, Set.mem_insert b A⟩ = c := by
  simp [extendPoint, hb]

private theorem isPartialElementary_extendPoint {f : A → N} {b : M} {c : N}
    (h : ∀ (n : ℕ) (φ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → A),
      φ.Realize (Sum.elim (fun _ => b) (Subtype.val ∘ a)) →
        φ.Realize (Sum.elim (fun _ => c) (f ∘ a))) :
    L.IsPartialElementary (insert b A) (extendPoint f b c) := by
  classical
  have h' : ∀ (n : ℕ) (φ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → A),
      φ.Realize (Sum.elim (fun _ => b) (Subtype.val ∘ a)) ↔
        φ.Realize (Sum.elim (fun _ => c) (f ∘ a)) := fun n φ a =>
    ⟨h n φ a, fun hc => by_contra fun hb => (h n φ.not a hb) hc⟩
  have hβ : ∀ {β : Type} [Finite β] (φ : L.Formula (Unit ⊕ β)) (a : β → A),
      φ.Realize (Sum.elim (fun _ => b) (Subtype.val ∘ a)) ↔
        φ.Realize (Sum.elim (fun _ => c) (f ∘ a)) := by
    intro β _ φ a
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin β
    have := h' m (φ.relabel (Sum.map id e)) (a ∘ e.symm)
    simp only [Formula.realize_relabel] at this
    convert this using 2 <;> ext (x | x) <;> simp
  intro n φ a
  let I := {i : Fin n // (a i).1 ∈ A}
  let σ : Fin n → Unit ⊕ I := fun i => if hi : (a i).1 ∈ A then Sum.inr ⟨i, hi⟩ else Sum.inl ()
  let a' : I → A := fun i => ⟨(a i.1).1, i.2⟩
  have h1 : Subtype.val ∘ a = Sum.elim (fun _ => b) (Subtype.val ∘ a') ∘ σ := by
    ext i
    by_cases hi : (a i).1 ∈ A
    · simp [σ, a', hi]
    · simp only [Function.comp_apply, σ, hi, dite_false, Sum.elim_inl]
      exact ((a i).2).resolve_right hi
  have h2 : extendPoint f b c ∘ a = Sum.elim (fun _ => c) (f ∘ a') ∘ σ := by
    ext i
    by_cases hi : (a i).1 ∈ A
    · simp [σ, a', hi, extendPoint]
    · simp [σ, hi, extendPoint]
  rw [h1, h2, ← Formula.realize_relabel, ← Formula.realize_relabel]
  exact hβ _ a'

/-- **Extension by one point.** If `c` satisfies the `f`-image of every formula over `A` satisfied
by `b`, then `f` extends to a partial elementary map on `insert b A` sending `b` to `c`. -/
theorem exists_isPartialElementary_insert {f : A → N} {b : M} {c : N}
    (h : ∀ (n : ℕ) (φ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → A),
      φ.Realize (Sum.elim (fun _ => b) (Subtype.val ∘ a)) →
        φ.Realize (Sum.elim (fun _ => c) (f ∘ a))) :
    ∃ g : ↥(insert b A : Set M) → N, L.IsPartialElementary (insert b A) g ∧
      (∀ a : A, g (Set.inclusion (Set.subset_insert b A) a) = f a) ∧
        g ⟨b, Set.mem_insert b A⟩ = c := by
  have hg := isPartialElementary_extendPoint h
  refine ⟨extendPoint f b c, hg, fun a => extendPoint_of_mem f b c a.2, ?_⟩
  by_cases hb : b ∈ A
  · -- `b ∈ A`: the formula `x = y₀` at `b` forces `c = f b`
    have := h 1 ((Term.var (Sum.inl ())).equal (Term.var (Sum.inr 0))) (fun _ => ⟨b, hb⟩)
      (by simp)
    simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply] at this
    rw [extendPoint_of_mem f b c hb]
    exact this.symm
  · exact extendPoint_self f c hb

end ExtendPoint


namespace Theory.CompleteType

/-- A complete type is isolated iff some sentence in it lies in no other complete type. -/
theorem isIsolated_iff_exists {T : L.Theory} {α : Type*} {p : T.CompleteType α} :
    p.IsIsolated ↔ ∃ ψ ∈ p, ∀ q : T.CompleteType α, ψ ∈ q → q = p := by
  rw [IsIsolated, CompleteType.isTopologicalBasis_range_typesWith.isOpen_iff]
  constructor
  · intro h
    obtain ⟨_, ⟨ψ, rfl⟩, hp, hsub⟩ := h p rfl
    exact ⟨ψ, hp, fun q hq => hsub hq⟩
  · rintro ⟨ψ, hp, h⟩ _ rfl
    exact ⟨_, ⟨ψ, rfl⟩, hp, fun q hq => h q hq⟩

omit [L.Structure M] in
/-- A complete type over `A` is isolated iff some formula with parameters from `A` isolates it. -/
theorem isIsolated_iff_exists_paramSentence {A : Set M} {T : L[[A]].Theory} {α : Type*}
    {p : T.CompleteType α} :
    p.IsIsolated ↔ ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (a : Fin n → A),
      paramSentence φ a ∈ p ∧ ∀ q : T.CompleteType α, paramSentence φ a ∈ q → q = p := by
  rw [isIsolated_iff_exists]
  constructor
  · rintro ⟨ψ, hp, h⟩
    refine ⟨_, _, _, (mem_iff_paramSentence_paramData p ψ).2 hp, fun q hq => h q ?_⟩
    exact (mem_iff_paramSentence_paramData q ψ).1 hq
  · rintro ⟨n, φ, a, hp, h⟩
    exact ⟨_, hp, h⟩

/-- An isolated type over $A \subseteq M$ in finitely many variables is realized in the nonempty
structure `M`. -/
theorem IsIsolated.exists_tpOver_eq [Nonempty M] {A : Set M} {α : Type*} [Finite α]
    {p : L.TypesOver A α} (hp : p.IsIsolated) : ∃ v : α → M, L.tpOver A v = p := by
  obtain ⟨n, φ, a, hφ, huniq⟩ := isIsolated_iff_exists_paramSentence.1 hp
  let σ : L[[A]].Sentence := Formula.iExs α ((paramFormula φ a).relabel Sum.inr)
  have hσ : M ⊨ σ := by
    by_contra hM
    have hnot : σ.not ∈ L[[A]].completeTheory M := by
      rw [mem_completeTheory, Sentence.realize_not]
      exact hM
    obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in _ p
    have hN : N ⊨ σ.not := N.is_model.realize_of_mem _ hnot
    rw [Sentence.realize_not] at hN
    apply hN
    rw [← hv, paramSentence, Theory.CompleteType.mem_typeOf, _root_.Equiv.symm_apply_apply] at hφ
    simp only [σ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iExs]
    exact ⟨v, Formula.realize_relabel.2 (by rwa [Sum.elim_comp_inr])⟩
  simp only [σ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iExs] at hσ
  obtain ⟨v, hv⟩ := hσ
  refine ⟨v, huniq _ ?_⟩
  rw [paramSentence_mem_tpOver, ← realize_paramFormula]
  have hv' := Formula.realize_relabel.1 hv
  rwa [Sum.elim_comp_inr] at hv'

end Theory.CompleteType

private theorem IsPartialElementary.exists_extendPoint_of_isIsolated [Nonempty M] {A : Set M}
    {f : A → N} (hf : L.IsPartialElementary A f) {b : M}
    (hb : (L.tpOver A (fun _ : Unit => b)).IsIsolated) :
    ∃ c : N, L.IsPartialElementary (insert b A) (extendPoint f b c) := by
  obtain ⟨n, φ, a, hφ, huniq⟩ := Theory.CompleteType.isIsolated_iff_exists_paramSentence.1 hb
  rw [paramSentence_mem_tpOver] at hφ
  -- `∃ x, φ(x, a)` holds in `M`, hence `∃ x, φ(x, f a)` holds in `N`.
  have hex := (hf n (Formula.iExs Unit (φ.relabel Sum.swap)) a).1 (by
    rw [Formula.realize_iExs]
    exact ⟨fun _ => b, by rw [Formula.realize_relabel]; convert hφ using 2; ext (_ | _) <;> rfl⟩)
  rw [Formula.realize_iExs] at hex
  obtain ⟨c, hc⟩ := hex
  rw [Formula.realize_relabel] at hc
  refine ⟨c (), isPartialElementary_extendPoint fun m ψ a' hψ => ?_⟩
  -- `φ(x, a)` isolates the type of `b`, so `M ⊨ ∀ x, φ(x, a) → ψ(x, a')`; transfer it to `N`.
  let g₁ : Unit ⊕ Fin n → (Fin n ⊕ Fin m) ⊕ Unit :=
    Sum.elim (fun _ => Sum.inr ()) (Sum.inl ∘ Sum.inl)
  let g₂ : Unit ⊕ Fin m → (Fin n ⊕ Fin m) ⊕ Unit :=
    Sum.elim (fun _ => Sum.inr ()) (Sum.inl ∘ Sum.inr)
  let χ : L.Formula (Fin n ⊕ Fin m) :=
    Formula.iAlls Unit ((φ.relabel g₁).imp (ψ.relabel g₂))
  have hM : χ.Realize (Subtype.val ∘ Sum.elim a a') := by
    rw [Formula.realize_iAlls]
    intro x
    rw [Formula.realize_imp, Formula.realize_relabel, Formula.realize_relabel]
    intro hx
    have hx' : φ.Realize (Sum.elim (fun _ => x ()) (Subtype.val ∘ a)) := by
      convert hx using 2; ext (_ | _) <;> rfl
    have htp := huniq (L.tpOver A (fun _ : Unit => x ())) (by rwa [paramSentence_mem_tpOver])
    have hmem : paramSentence ψ a' ∈ L.tpOver A (fun _ : Unit => x ()) := by
      rw [htp, paramSentence_mem_tpOver]; exact hψ
    rw [paramSentence_mem_tpOver] at hmem
    convert hmem using 2; ext (_ | _) <;> rfl
  have hN := (hf.realize_formula χ (Sum.elim a a')).1 hM
  rw [Formula.realize_iAlls] at hN
  have := hN c
  rw [Formula.realize_imp, Formula.realize_relabel, Formula.realize_relabel] at this
  convert this (by convert hc using 2; ext (_ | _) <;> rfl) using 2
  ext (_ | _) <;> rfl


/-- **Extension at an isolated type** (Ramsey, proof of Theorem 3.5, stated there for
$\omega$-stable `T`). If `f : A → N` is partial elementary and the type of `b` over `A` is isolated,
then `f` extends to a partial elementary map on `insert b A`. -/
theorem IsPartialElementary.exists_insert_of_isIsolated [Nonempty M] {A : Set M}
    {f : A → N} (hf : L.IsPartialElementary A f) {b : M}
    (hb : (L.tpOver A (fun _ : Unit => b)).IsIsolated) :
    ∃ g : ↥(insert b A : Set M) → N, L.IsPartialElementary (insert b A) g ∧
      ∀ a : A, g (Set.inclusion (Set.subset_insert b A) a) = f a := by
  obtain ⟨c, hc⟩ := hf.exists_extendPoint_of_isIsolated hb
  exact ⟨_, hc, fun a => extendPoint_of_mem f b c a.2⟩

/-- In finitely many variables $\bar x$: if $\varphi(\bar x, a)$ implies $\psi(\bar x, b)$ in `M`,
then every complete type over `A` containing $\varphi(\bar x, a)$ contains $\psi(\bar x, b)$. -/
theorem paramSentence_mem_of_forall_imp {A : Set M} {α : Type*} [Finite α]
    {n m : ℕ} (φ : L.Formula (α ⊕ Fin n)) (a : Fin n → A) (ψ : L.Formula (α ⊕ Fin m))
    (b : Fin m → A)
    (h : ∀ x : α → M, φ.Realize (Sum.elim x (Subtype.val ∘ a)) →
      ψ.Realize (Sum.elim x (Subtype.val ∘ b)))
    (p : L.TypesOver A α) (hφ : paramSentence φ a ∈ p) : paramSentence ψ b ∈ p := by
  let Θ : L.Formula (α ⊕ Fin (n + m)) :=
    (φ.relabel (Sum.map id (Fin.castAdd m))).imp (ψ.relabel (Sum.map id (Fin.natAdd n)))
  let c : Fin (n + m) → A := Fin.append a b
  let σ : L[[A]].Sentence := Formula.iAlls α ((paramFormula Θ c).relabel Sum.inr)
  have hσ : σ ∈ L[[A]].completeTheory M := by
    rw [mem_completeTheory]
    simp only [σ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iAlls]
    intro x
    refine Formula.realize_relabel.2 ?_
    rw [Sum.elim_comp_inr, realize_paramFormula]
    simp only [Θ, Formula.realize_imp, Formula.realize_relabel]
    intro hx
    have := h x (by convert hx using 2; ext (_ | _) <;> simp [c])
    convert this using 2; ext (_ | _) <;> simp [c]
  obtain ⟨N, w, rfl⟩ := Theory.exists_modelType_is_realized_in _ p
  let _ : L.Structure N := (L.lhomWithConstants A).reduct N
  have hN : N ⊨ σ := N.is_model.realize_of_mem _ hσ
  simp only [σ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iAlls] at hN
  have hw := Formula.realize_relabel.1 (hN w)
  rw [Sum.elim_comp_inr, realize_paramFormula'] at hw
  simp only [Θ, Formula.realize_imp, Formula.realize_relabel] at hw
  rw [paramSentence, Theory.CompleteType.mem_typeOf, _root_.Equiv.symm_apply_apply,
    realize_paramFormula'] at hφ ⊢
  have := hw (by convert hφ using 2; ext (_ | _) <;> simp [c])
  convert this using 2; ext (_ | _) <;> simp [c]

/-- For a tuple `v` in finitely many variables (in a nonempty structure): the type of `v` over `A`
is isolated iff some formula with parameters from `A` satisfied by `v` is satisfied only by tuples
of the same type over `A`. -/
theorem isIsolated_tpOver_iff [Nonempty M] {A : Set M} {α : Type*} [Finite α] (v : α → M) :
    (L.tpOver A v).IsIsolated ↔ ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (a : Fin n → A),
      φ.Realize (Sum.elim v (Subtype.val ∘ a)) ∧
        ∀ x : α → M, φ.Realize (Sum.elim x (Subtype.val ∘ a)) → L.tpOver A x = L.tpOver A v := by
  rw [Theory.CompleteType.isIsolated_iff_exists_paramSentence]
  constructor
  · rintro ⟨n, φ, a, hφ, h⟩
    rw [paramSentence_mem_tpOver] at hφ
    exact ⟨n, φ, a, hφ, fun x hx => h _ ((paramSentence_mem_tpOver φ a x).2 hx)⟩
  · rintro ⟨n, φ, a, hφ, h⟩
    refine ⟨n, φ, a, (paramSentence_mem_tpOver φ a v).2 hφ, fun q hq => ?_⟩
    have hsub : ∀ (m : ℕ) (ψ : L.Formula (α ⊕ Fin m)) (b : Fin m → A),
        paramSentence ψ b ∈ L.tpOver A v → paramSentence ψ b ∈ q := by
      intro m ψ b hψ
      refine paramSentence_mem_of_forall_imp φ a ψ b (fun x hx => ?_) q hq
      rw [← paramSentence_mem_tpOver, h x hx]
      exact hψ
    refine Theory.CompleteType.ext_paramSentence fun m ψ b => ⟨fun hq' => ?_, hsub m ψ b⟩
    by_contra hv
    have hnot : paramSentence ψ.not b ∈ L.tpOver A v := by
      rw [paramSentence_mem_tpOver, Formula.realize_not, ← paramSentence_mem_tpOver]
      exact hv
    have h1 := hsub m ψ.not b hnot
    rw [paramSentence_not, Theory.CompleteType.not_mem_iff] at h1
    exact h1 hq'

/-- Partial elementary maps between nonempty structures preserve and reflect equality of types over
subsets of their domain, for tuples from the domain in finitely many variables. -/
theorem IsPartialElementary.tpOver_eq_iff [Nonempty M] [Nonempty N] {B : Set M} {f : B → N}
    (hf : L.IsPartialElementary B f) {A : Set M} (hA : A ⊆ B) {α : Type*} [Finite α]
    (v w : α → B) :
    L.tpOver A (Subtype.val ∘ v) = L.tpOver A (Subtype.val ∘ w) ↔
      L.tpOver (Set.range (f ∘ Set.inclusion hA)) (f ∘ v) =
        L.tpOver (Set.range (f ∘ Set.inclusion hA)) (f ∘ w) := by
  -- transfer of a single formula with parameters along `f`
  have key : ∀ (u : α → B) (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (a : Fin n → A),
      φ.Realize (Sum.elim (Subtype.val ∘ u) (Subtype.val ∘ a)) ↔
        φ.Realize (Sum.elim (f ∘ u) (f ∘ Set.inclusion hA ∘ a)) := by
    intro u n φ a
    have := hf.realize_formula φ (Sum.elim u (Set.inclusion hA ∘ a))
    convert this using 2 <;> ext (_ | _) <;> rfl
  rw [tpOver_eq_tpOver_iff, tpOver_eq_tpOver_iff]
  constructor
  · intro h n φ a'
    choose a ha using fun i => (a' i).2
    have e : Subtype.val ∘ a' = f ∘ Set.inclusion hA ∘ a := funext fun i => (ha i).symm
    rw [e, ← key, ← key]
    exact h n φ a
  · intro h n φ a
    rw [key, key]
    exact h n φ (fun i => ⟨f (Set.inclusion hA (a i)), Set.mem_range_self _⟩)

/-- Partial elementary maps between nonempty structures preserve and reflect isolation of types over
subsets of their domain, for tuples from the domain in finitely many variables. -/
theorem IsPartialElementary.isIsolated_tpOver_iff [Nonempty M] [Nonempty N] {B : Set M}
    {f : B → N} (hf : L.IsPartialElementary B f) {A : Set M} (hA : A ⊆ B) {α : Type*}
    [Finite α] (v : α → B) :
    (L.tpOver A (Subtype.val ∘ v)).IsIsolated ↔
      (L.tpOver (Set.range (f ∘ Set.inclusion hA)) (f ∘ v)).IsIsolated := by
  set C := Set.range (f ∘ Set.inclusion hA)
  -- the statement `∀ x, φ(x, a) → (ψ(x, b) ↔ ψ(v, b))` transfers along `f`
  have hS : ∀ (n m : ℕ) (φ : L.Formula (α ⊕ Fin n)) (ψ : L.Formula (α ⊕ Fin m))
      (a : Fin n → A) (b : Fin m → A),
      (∀ x : α → M, φ.Realize (Sum.elim x (Subtype.val ∘ a)) →
        (ψ.Realize (Sum.elim x (Subtype.val ∘ b)) ↔
          ψ.Realize (Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ b)))) ↔
      (∀ x : α → N, φ.Realize (Sum.elim x (f ∘ Set.inclusion hA ∘ a)) →
        (ψ.Realize (Sum.elim x (f ∘ Set.inclusion hA ∘ b)) ↔
          ψ.Realize (Sum.elim (f ∘ v) (f ∘ Set.inclusion hA ∘ b)))) := by
    intro n m φ ψ a b
    let Ξ : L.Formula ((Fin n ⊕ Fin m) ⊕ α) := Formula.iAlls α
      ((φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl ∘ Sum.inl))).imp
        ((ψ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl ∘ Sum.inr))).iff
          (ψ.relabel (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inl ∘ Sum.inr)))))
    have := hf.realize_formula Ξ
      (Sum.elim (Sum.elim (Set.inclusion hA ∘ a) (Set.inclusion hA ∘ b)) v)
    simp only [Ξ, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iff,
      Formula.realize_relabel, Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inl,
      Sum.elim_comp_inr] at this
    simp only [Function.comp_assoc, Set.val_comp_inclusion] at this
    exact this
  have hφ : ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (a : Fin n → A),
      φ.Realize (Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ a)) ↔
        φ.Realize (Sum.elim (f ∘ v) (f ∘ Set.inclusion hA ∘ a)) := by
    intro n φ a
    have := hf.realize_formula φ (Sum.elim v (Set.inclusion hA ∘ a))
    simp only [Sum.comp_elim, ← Function.comp_assoc, Set.val_comp_inclusion] at this
    exact this
  -- parameters from `C` are images of parameters from `A`
  have hpre : ∀ {k : ℕ} (c : Fin k → C),
      ∃ a : Fin k → A, Subtype.val ∘ c = f ∘ Set.inclusion hA ∘ a :=
    fun c => ⟨fun i => Classical.choose (c i).2,
      funext fun i => (Classical.choose_spec (c i).2).symm⟩
  let img : ∀ {k : ℕ}, (Fin k → A) → Fin k → C :=
    fun a i => ⟨f (Set.inclusion hA (a i)), Set.mem_range_self _⟩
  have himg : ∀ {k : ℕ} (a : Fin k → A), Subtype.val ∘ img a = f ∘ Set.inclusion hA ∘ a :=
    fun _ => rfl
  rw [FirstOrder.Language.isIsolated_tpOver_iff, FirstOrder.Language.isIsolated_tpOver_iff]
  constructor
  · rintro ⟨n, φ, a, hv, h⟩
    refine ⟨n, φ, img a, by rw [himg, ← hφ]; exact hv, fun x hx => ?_⟩
    rw [tpOver_eq_tpOver_iff]
    intro m ψ c
    obtain ⟨b, hb⟩ := hpre c
    rw [hb]
    refine (hS n m φ ψ a b).1 (fun y hy => ?_) x (by rwa [himg] at hx)
    have := h y hy
    rw [tpOver_eq_tpOver_iff] at this
    exact this m ψ b
  · rintro ⟨n, φ, c, hv, h⟩
    obtain ⟨a, ha⟩ := hpre c
    rw [ha] at hv h
    refine ⟨n, φ, a, (hφ n φ a).2 hv, fun x hx => ?_⟩
    rw [tpOver_eq_tpOver_iff]
    intro m ψ b
    refine (hS n m φ ψ a b).2 (fun y hy => ?_) x hx
    have := h y hy
    rw [tpOver_eq_tpOver_iff] at this
    have := this m ψ (img b)
    rwa [himg] at this

end PartialElementary

/-! ### Isomorphisms from surjective embeddings -/

section EquivOfSurjective

/-- A surjective embedding, as an isomorphism of structures. -/
noncomputable def Embedding.equivOfSurjective (f : M ↪[L] N) (hf : Function.Surjective f) :
    M ≃[L] N where
  toEquiv := _root_.Equiv.ofBijective f ⟨f.injective, hf⟩
  map_fun' g x := f.map_fun g x
  map_rel' r x := f.map_rel r x

/-- `Embedding.equivOfSurjective` agrees with the embedding. -/
@[simp]
theorem Embedding.equivOfSurjective_apply (f : M ↪[L] N) (hf : Function.Surjective f) (x : M) :
    f.equivOfSurjective hf x = f x :=
  rfl

/-- A surjective elementary embedding, as an isomorphism of structures. -/
noncomputable def ElementaryEmbedding.equivOfSurjective (f : M ↪ₑ[L] N)
    (hf : Function.Surjective f) : M ≃[L] N :=
  f.toEmbedding.equivOfSurjective hf

/-- `ElementaryEmbedding.equivOfSurjective` agrees with the elementary embedding. -/
@[simp]
theorem ElementaryEmbedding.equivOfSurjective_apply (f : M ↪ₑ[L] N)
    (hf : Function.Surjective f) (x : M) : f.equivOfSurjective hf x = f x :=
  rfl

end EquivOfSurjective

/-! ### Elementary relations -/

section ElementaryRel

variable (L) in
/-- A relation $G \subseteq M \times N$ is elementary if related finite tuples satisfy the same
formulas. Such a relation is the graph of a partial elementary map (see
`IsElementaryRel.exists_isPartialElementary` and `isElementaryRel_range_iff`); the symmetric form is
convenient for extending maps point by point, for unions of chains and for inverting maps. -/
def IsElementaryRel (G : Set (M × N)) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)) (t : Fin n → M × N), (∀ k, t k ∈ G) →
    (φ.Realize (Prod.fst ∘ t) ↔ φ.Realize (Prod.snd ∘ t))

namespace IsElementaryRel

variable {G G' : Set (M × N)}

/-- Tuples related by an elementary relation, indexed by any finite type, satisfy the same
formulas. -/
theorem realize_iff (hG : L.IsElementaryRel G) {β : Type*} [Finite β] (φ : L.Formula β)
    (t : β → M × N) (ht : ∀ j, t j ∈ G) :
    φ.Realize (Prod.fst ∘ t) ↔ φ.Realize (Prod.snd ∘ t) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  have := hG n (φ.relabel e) (t ∘ e.symm) fun k => ht _
  simp only [Formula.realize_relabel] at this
  convert this using 2 <;> ext j <;> simp

/-- A subrelation of an elementary relation is elementary. -/
theorem mono (hG : L.IsElementaryRel G) (h : G' ⊆ G) : L.IsElementaryRel G' :=
  fun n φ t ht => hG n φ t fun k => h (ht k)

/-- An elementary relation read backwards is elementary. -/
theorem swap (hG : L.IsElementaryRel G) : L.IsElementaryRel (Prod.swap ⁻¹' G) :=
  fun n φ t ht => (hG n φ (Prod.swap ∘ t) ht).symm

/-- The union of a nonempty directed family of elementary relations is elementary. -/
theorem iUnion {ι : Type*} [Nonempty ι] {G : ι → Set (M × N)} (hd : Directed (· ⊆ ·) G)
    (hG : ∀ i, L.IsElementaryRel (G i)) : L.IsElementaryRel (⋃ i, G i) := by
  intro n φ t ht
  choose j hj using fun k => Set.mem_iUnion.1 (ht k)
  obtain ⟨i, hi⟩ := hd.finite_le j
  exact hG i n φ t fun k => hi k (hj k)

/-- The union of a nonempty chain of elementary relations is elementary. -/
theorem sUnion {C : Set (Set (M × N))} (hC : IsChain (· ⊆ ·) C) (hne : C.Nonempty)
    (h : ∀ G ∈ C, L.IsElementaryRel G) : L.IsElementaryRel (⋃₀ C) := by
  rw [Set.sUnion_eq_iUnion]
  have := hne.to_subtype
  exact iUnion hC.directedOn.directed_val fun G => h G G.2

/-- An elementary relation is the graph of an injective partial function. -/
theorem fst_eq_iff (hG : L.IsElementaryRel G) {p q : M × N} (hp : p ∈ G) (hq : q ∈ G) :
    p.1 = q.1 ↔ p.2 = q.2 := by
  have := hG 2 ((Term.var 0).equal (Term.var 1)) ![p, q] (fun k => by fin_cases k <;> assumption)
  simpa [Formula.realize_equal] using this

/-- An elementary relation is functional. -/
theorem eq_of_mem (hG : L.IsElementaryRel G) {x : M} {y y' : N} (h : (x, y) ∈ G)
    (h' : (x, y') ∈ G) : y = y' :=
  (hG.fst_eq_iff h h').1 rfl

/-- An elementary relation restricts to a partial elementary map on any subset of its domain. -/
theorem exists_isPartialElementary (hG : L.IsElementaryRel G) {A : Set M}
    (hA : A ⊆ Prod.fst '' G) :
    ∃ f : A → N, L.IsPartialElementary A f ∧ ∀ z : A, ((z : M), f z) ∈ G := by
  choose p hpG hp using fun z : A => hA z.2
  refine ⟨fun z => (p z).2, fun m φ c => ?_, fun z => ?_⟩
  · rw [show Subtype.val ∘ c = Prod.fst ∘ p ∘ c from funext fun i => (hp (c i)).symm]
    exact hG m φ (p ∘ c) fun i => hpG _
  · have : ((p z).1, (p z).2) ∈ G := hpG z
    rwa [hp z] at this

/-- **One-point extension.** If `y` satisfies, over the second coordinates of `G`, every formula
that `x` satisfies over the first coordinates, then `insert (x, y) G` is elementary. -/
theorem insert_of_forall {x : M} {y : N}
    (h : ∀ (n : ℕ) (ψ : L.Formula (Unit ⊕ Fin n)) (t : Fin n → M × N),
      (∀ i, t i ∈ G) → ψ.Realize (Sum.elim (fun _ => x) (Prod.fst ∘ t)) →
        ψ.Realize (Sum.elim (fun _ => y) (Prod.snd ∘ t))) :
    L.IsElementaryRel (insert (x, y) G) := by
  classical
  -- the hypothesis, as an equivalence, for any finite type of parameters
  have hβ : ∀ {β : Type} [Finite β] (ψ : L.Formula (Unit ⊕ β)) (t : β → M × N),
      (∀ i, t i ∈ G) → (ψ.Realize (Sum.elim (fun _ => x) (Prod.fst ∘ t)) ↔
        ψ.Realize (Sum.elim (fun _ => y) (Prod.snd ∘ t))) := by
    intro β _ ψ t ht
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin β
    have h' : ∀ ψ : L.Formula (Unit ⊕ β), ψ.Realize (Sum.elim (fun _ => x) (Prod.fst ∘ t)) →
        ψ.Realize (Sum.elim (fun _ => y) (Prod.snd ∘ t)) := by
      intro ψ hψ
      have := h m (ψ.relabel (Sum.map id e)) (t ∘ e.symm) (fun i => ht _) (by
        rw [Formula.realize_relabel]; convert hψ using 2; ext (_ | _) <;> simp)
      rw [Formula.realize_relabel] at this
      convert this using 2; ext (_ | _) <;> simp
    exact ⟨h' ψ, fun hy => by_contra fun hx => (Formula.realize_not.1 (h' ψ.not hx)) hy⟩
  intro n φ t ht
  let γ := {i : Fin n // t i ∈ G}
  let g : Fin n → Unit ⊕ γ := fun i => if hi : t i ∈ G then Sum.inr ⟨i, hi⟩ else Sum.inl ()
  let t' : γ → M × N := fun i => t i.1
  have hg : ∀ i, t i = Sum.elim (fun _ => (x, y)) t' (g i) := by
    intro i
    simp only [g]
    split_ifs with hi
    · rfl
    · exact (ht i).resolve_right hi
  have h1 : Prod.fst ∘ t = Sum.elim (fun _ => x) (Prod.fst ∘ t') ∘ g := by
    funext i
    change (t i).1 = Sum.elim _ _ (g i)
    rw [hg i]; cases g i <;> rfl
  have h2 : Prod.snd ∘ t = Sum.elim (fun _ => y) (Prod.snd ∘ t') ∘ g := by
    funext i
    change (t i).2 = Sum.elim _ _ (g i)
    rw [hg i]; cases g i <;> rfl
  rw [h1, h2, ← Formula.realize_relabel, ← Formula.realize_relabel]
  exact hβ _ t' fun i => i.2

/-- **One-point extension at an isolated type** (Ramsey, proof of Theorem 3.5, stated there for
$\omega$-stable `T`): an elementary relation extends to an element of `M` whose type over the domain
of the relation is isolated. -/
theorem exists_insert_of_isIsolated [Nonempty M] (hG : L.IsElementaryRel G) {m : M}
    (hm : (L.tpOver (Prod.fst '' G) (fun _ : Unit => m)).IsIsolated) :
    ∃ y : N, L.IsElementaryRel (insert (m, y) G) := by
  obtain ⟨f, hf, hfG⟩ := hG.exists_isPartialElementary subset_rfl
  by_cases hmG : m ∈ Prod.fst '' G
  · exact ⟨f ⟨m, hmG⟩, by rwa [Set.insert_eq_of_mem (hfG ⟨m, hmG⟩)]⟩
  obtain ⟨c, hc⟩ := hf.exists_extendPoint_of_isIsolated hm
  refine ⟨c, insert_of_forall fun k ψ t ht hψ => ?_⟩
  -- the parameters lie in the domain of `f`, where `G` is the graph of `f`
  have hx : ∀ i, (t i).1 ∈ Prod.fst '' G := fun i => ⟨t i, ht i, rfl⟩
  have hy : ∀ i, (t i).2 = f ⟨(t i).1, hx i⟩ := fun i =>
    hG.eq_of_mem (by simpa using ht i) (hfG ⟨_, hx i⟩)
  let s : Unit ⊕ Fin k → ↥(insert m (Prod.fst '' G) : Set M) :=
    Sum.elim (fun _ => ⟨m, Set.mem_insert _ _⟩)
      (fun i => ⟨(t i).1, Set.mem_insert_of_mem _ (hx i)⟩)
  have key := (hc.realize_formula ψ s).1 (by convert hψ using 2; ext (_ | _) <;> rfl)
  convert key using 2
  ext (_ | i)
  · exact (extendPoint_self f c hmG).symm
  · simp only [Sum.elim_inr, Function.comp_apply, s]
    rw [extendPoint_of_mem f m c (hx i), hy i]

/-- A total and surjective elementary relation is the graph of an isomorphism. -/
theorem exists_equiv (hG : L.IsElementaryRel G) (htot : ∀ x : M, ∃ y : N, (x, y) ∈ G)
    (hsurj : ∀ y : N, ∃ x : M, (x, y) ∈ G) : ∃ e : M ≃[L] N, ∀ x, (x, e x) ∈ G := by
  choose f hf using htot
  let F : M ↪ₑ[L] N := ⟨f, fun _ φ x => (hG.realize_iff φ (fun i => (x i, f (x i)))
    fun i => hf (x i)).symm⟩
  have hF : Function.Surjective F := fun y => by
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, hG.eq_of_mem (hf x) hx⟩
  exact ⟨F.equivOfSurjective hF, hf⟩

end IsElementaryRel

/-- The graph of a partial elementary map is an elementary relation. -/
theorem IsPartialElementary.isElementaryRel {A : Set M} {f : A → N}
    (hf : L.IsPartialElementary A f) :
    L.IsElementaryRel (Set.range fun a : A => ((a : M), f a)) := by
  intro n φ t ht
  choose z hz using ht
  have h1 : Prod.fst ∘ t = Subtype.val ∘ z := funext fun i => by simp [← hz i]
  have h2 : Prod.snd ∘ t = f ∘ z := funext fun i => by simp [← hz i]
  rw [h1, h2]
  exact hf n φ z

/-- A map is partial elementary iff its graph is an elementary relation. -/
theorem isElementaryRel_range_iff {A : Set M} {f : A → N} :
    L.IsElementaryRel (Set.range fun a : A => ((a : M), f a)) ↔ L.IsPartialElementary A f :=
  ⟨fun hG n φ a => hG n φ (fun i => ((a i : M), f (a i))) fun i => ⟨a i, rfl⟩,
    IsPartialElementary.isElementaryRel⟩

end ElementaryRel

/-! ### Partial elementary maps from models of the diagram -/

section Diagram

/-- In a model `N` of the complete `L[[A]]`-theory of `M`, the interpretation of the constants is a
partial elementary map from `A`. -/
theorem isPartialElementary_con_of_model {A : Set M} {N : Type*} [L.Structure N]
    [L[[A]].Structure N] [(L.lhomWithConstants A).IsExpansionOn N]
    [N ⊨ L[[A]].completeTheory M] : L.IsPartialElementary A (fun a => (L.con a : N)) := by
  intro n φ a
  let σ : L[[A]].Sentence := paramFormula (φ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)) a
  have hM : M ⊨ σ ↔ φ.Realize (Subtype.val ∘ a) := by
    rw [Sentence.Realize, realize_paramFormula, Formula.realize_relabel, Sum.elim_comp_inr]
  have hN : N ⊨ σ ↔ φ.Realize ((fun a => (L.con a : N)) ∘ a) := by
    rw [Sentence.Realize, realize_paramFormula', Formula.realize_relabel, Sum.elim_comp_inr]
    rfl
  rw [← hM, ← hN]
  by_cases h : M ⊨ σ
  · exact iff_of_true h (Theory.realize_sentence_of_mem _ ((mem_completeTheory).2 h))
  · refine iff_of_false h fun hσ => ?_
    have := Theory.realize_sentence_of_mem (M := N) (L[[A]].completeTheory M)
      ((mem_completeTheory (φ := σ.not)).2 ((Sentence.realize_not M).2 h))
    exact (Sentence.realize_not N).1 this hσ

/-- A partial elementary map defined on all of `M` is an elementary embedding. -/
def IsPartialElementary.toElementaryEmbedding {f : ↥(univ : Set M) → N}
    (hf : L.IsPartialElementary univ f) : M ↪ₑ[L] N where
  toFun x := f ⟨x, mem_univ x⟩
  map_formula' {_} φ x := (hf _ φ (fun i => ⟨x i, mem_univ _⟩)).symm

/-- `IsPartialElementary.toElementaryEmbedding` agrees with the map. -/
@[simp]
theorem IsPartialElementary.toElementaryEmbedding_apply {f : ↥(univ : Set M) → N}
    (hf : L.IsPartialElementary univ f) (x : M) : hf.toElementaryEmbedding x = f ⟨x, mem_univ x⟩ :=
  rfl

end Diagram

/-! ### Theory-level notions

These definitions quantify over models of a theory. To make them faithful, they are stated for
languages `L : Language.{0, 0}` and models in `Type`; by the Löwenheim–Skolem theorems this
convention loses nothing for countable languages. -/

namespace Theory

/-- A theory is $\omega$-stable if in each of its models in `Type` there are only countably many
complete $n$-types over each countable set of parameters (Ramsey, Def. 3.2, for complete theories in
a countable language). The language is in `Language.{0, 0}`, so models in `Type` are as general as
any. -/
def OmegaStable {L : Language.{0, 0}} (T : L.Theory) : Prop :=
  ∀ (M : Type) [L.Structure M] [M ⊨ T] (A : Set M), A.Countable →
    ∀ n : ℕ, #(L.TypesOver A (Fin n)) ≤ ℵ₀

/-- A Vaughtian pair for `T` (Ramsey, Def. 4.2, for complete theories in a countable language):
models `M` and `N` of `T` in `Type`, a proper elementary extension `j : M ↪ₑ[L] N`, and an infinite
set $\varphi(M, a)$ defined with parameters in `M` that does not grow in `N`. The formula has one
free variable $x$; by projection this is equivalent to the source's form with a tuple of free
variables. -/
def HasVaughtianPair {L : Language.{0, 0}} (T : L.Theory) : Prop :=
  ∃ (M N : Type) (_ : L.Structure M) (_ : L.Structure N) (_ : M ⊨ T) (_ : N ⊨ T)
    (j : M ↪ₑ[L] N) (n : ℕ) (φ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → M),
    ¬ Function.Surjective j ∧ (defSet φ a).Infinite ∧ defSet φ (j ∘ a) ⊆ Set.range j

/-- A $(\kappa, \mu)$-model of `T` (after Ramsey, Def. 4.1): a model of `T` in `Type` of cardinality
$\kappa$ with a set of cardinality $\mu$ defined by a formula in one free variable with parameters.
Unlike the source, the definable set may use parameters, the formula has one free variable, and no
inequality $\kappa > \mu \ge \aleph_0$ is imposed. -/
def HasTwoCardinalModel {L : Language.{0, 0}} (T : L.Theory) (κ μ : Cardinal.{0}) : Prop :=
  ∃ (M : Type) (_ : L.Structure M) (_ : M ⊨ T) (n : ℕ) (φ : L.Formula (Unit ⊕ Fin n))
    (a : Fin n → M), #M = κ ∧ #(defSet φ a) = μ

end Theory

/-! ### Saturation, minimality, algebraic closure, primality -/

variable (L) in
/-- `M` is $\aleph_1$-saturated: every complete $1$-type over a countable set of parameters is
realized in `M`. -/
def IsAleph1Saturated (M : Type w) [L.Structure M] [Nonempty M] : Prop :=
  ∀ A : Set M, A.Countable → ∀ p : L.TypesOver A Unit, ∃ b : M, L.tpOver A (fun _ => b) = p

/-- The formula $\varphi(x, a)$ is minimal in `M` (Ramsey, Def. 6.1): it defines an infinite set all
of whose definable subsets are finite or cofinite in it. The formula has one free variable $x$; the
source states the definition for definable subsets of $M^n$. -/
def IsMinimalFormula {n : ℕ} (φ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → M) : Prop :=
  (defSet φ a).Infinite ∧ ∀ (m : ℕ) (ψ : L.Formula (Unit ⊕ Fin m)) (b : Fin m → M),
    (defSet φ a ∩ defSet ψ b).Finite ∨ (defSet φ a \ defSet ψ b).Finite

/-- The formula $\varphi(x, a)$ is strongly minimal in `M`, in the uniform form: it defines an
infinite set, and for every formula $\psi(x, \bar z)$ there is a bound $k$ such that for every
parameter tuple $b$, either $\varphi(M, a) \cap \psi(M, b)$ or $\varphi(M, a) \setminus \psi(M, b)$
is finite with at most $k$ elements.

Ramsey (just before Def. 6.2) calls $\varphi(x, a)$ strongly minimal if it is minimal in every
elementary extension of `M`. The uniform form implies this
(`IsStronglyMinimalFormula.isMinimalFormula_comp`); the converse, by an ultrapower argument, is
proved in `MathlibExt.ModelTheory.Morley.UniformFiniteness`. -/
def IsStronglyMinimalFormula {n : ℕ} (φ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → M) : Prop :=
  (defSet φ a).Infinite ∧ ∀ (m : ℕ) (ψ : L.Formula (Unit ⊕ Fin m)), ∃ k : ℕ, ∀ b : Fin m → M,
    ((defSet φ a ∩ defSet ψ b).Finite ∧ (defSet φ a ∩ defSet ψ b).ncard ≤ k) ∨
      ((defSet φ a \ defSet ψ b).Finite ∧ (defSet φ a \ defSet ψ b).ncard ≤ k)

variable (L) in
/-- The algebraic closure of $A \subseteq M$ (Ramsey, Def. 6.2): the points of `M` lying in some
finite set defined with parameters from `A`. -/
def acl (A : Set M) : Set M :=
  {x | ∃ (n : ℕ) (ψ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → A),
    x ∈ defSet ψ (Subtype.val ∘ a) ∧ (defSet ψ (Subtype.val ∘ a)).Finite}

variable (L) in
/-- `M` is prime over $A \subseteq M$ (Ramsey, Def. 3.1): every partial elementary map from `A` into
a structure `N` extends to an elementary embedding of `M` into `N`. The targets `N` range over the
universe of `M`. -/
def IsPrimeOver (A : Set M) : Prop :=
  ∀ (N : Type w) [L.Structure N] (f : A → N), L.IsPartialElementary A f →
    ∃ g : M ↪ₑ[L] N, ∀ a : A, g a = f a


/-! ### Counting quantifiers -/

section Counting

/-- The formula $\exists^{\ge k} x\, \theta(x, \bar y)$: there are at least $k$ distinct elements
$x$ with $\theta(x, \bar y)$. It says that there are $x_0, \dots, x_{k-1}$ with
$\bigwedge_{i \neq j} x_i \neq x_j$ and $\bigwedge_i \theta(x_i, \bar y)$; it is the version of
Mathlib's `FirstOrder.Language.Sentence.cardGe` relativized to `θ`. -/
noncomputable def Formula.cardGe {β : Type*} (k : ℕ) (θ : L.Formula (Unit ⊕ β)) :
    L.Formula β :=
  Formula.iExs (Fin k)
    ((Formula.iInf fun p : {p : Fin k × Fin k // p.1 ≠ p.2} =>
        ∼((Term.var (Sum.inr p.1.1)).equal (Term.var (Sum.inr p.1.2)))) ⊓
      Formula.iInf fun i : Fin k => θ.relabel (Sum.elim (fun _ => Sum.inr i) Sum.inl))

/-- $\exists^{\ge k} x\, \theta(x, v)$ holds iff the set defined by $\theta(x, v)$ has at least $k$
elements. -/
@[simp]
theorem Formula.realize_cardGe {β : Type*} {k : ℕ} {θ : L.Formula (Unit ⊕ β)}
    {v : β → M} :
    (θ.cardGe k).Realize v ↔
      (k : ℕ∞) ≤ {x : M | θ.Realize (Sum.elim (fun _ => x) v)}.encard := by
  rw [Set.le_encard_iff_exists_fin_injective, cardGe, Formula.realize_iExs]
  refine exists_congr fun f => ?_
  rw [and_comm]
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_not, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Formula.realize_relabel, mem_ofPred_eq,
    Function.comp_def]
  refine and_congr ⟨fun h i j hij => by_contra fun hne => h ⟨(i, j), hne⟩ hij,
    fun h p hp => p.2 (h hp)⟩
    (forall_congr' fun i => by congr! 1; ext (_ | _) <;> rfl)

end Counting

/-! ### Definable sets along elementary embeddings -/

section Embedding

variable {β : Type*} {φ : L.Formula (Unit ⊕ β)} {a : β → M}

/-- An elementary embedding preserves and reflects membership in a definable set. -/
theorem mem_defSet_comp_iff (j : M ↪ₑ[L] N) {x : M} :
    j x ∈ defSet φ (j ∘ a) ↔ x ∈ defSet φ a := by
  rw [mem_defSet, mem_defSet, ← j.map_formula, Sum.comp_elim]
  rfl

/-- An elementary embedding maps a definable set into the set defined with the image parameters. -/
theorem image_defSet_subset (j : M ↪ₑ[L] N) : j '' defSet φ a ⊆ defSet φ (j ∘ a) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_defSet_comp_iff j).2 hx

/-- An elementary embedding preserves the size of a definable set, as an extended natural. -/
theorem encard_defSet_comp (j : M ↪ₑ[L] N) : (defSet φ (j ∘ a)).encard = (defSet φ a).encard := by
  have key : ∀ k : ℕ, (k : ℕ∞) ≤ (defSet φ (j ∘ a)).encard ↔ (k : ℕ∞) ≤ (defSet φ a).encard :=
    fun k => by
      rw [defSet, defSet, ← Formula.realize_cardGe, ← Formula.realize_cardGe,
        ← j.map_formula]
  exact le_antisymm (ENat.forall_natCast_le_iff_le.1 fun k => (key k).1)
    (ENat.forall_natCast_le_iff_le.1 fun k => (key k).2)

/-- A definable set is finite iff its counterpart along an elementary embedding is. -/
theorem finite_defSet_comp_iff (j : M ↪ₑ[L] N) :
    (defSet φ (j ∘ a)).Finite ↔ (defSet φ a).Finite := by
  rw [← Set.encard_lt_top_iff, ← Set.encard_lt_top_iff, encard_defSet_comp]

/-- A definable set is infinite iff its counterpart along an elementary embedding is. -/
theorem infinite_defSet_comp_iff (j : M ↪ₑ[L] N) :
    (defSet φ (j ∘ a)).Infinite ↔ (defSet φ a).Infinite :=
  not_congr (finite_defSet_comp_iff j)

/-- An elementary embedding preserves the size of a definable set, as a natural number. -/
theorem ncard_defSet_comp (j : M ↪ₑ[L] N) : (defSet φ (j ∘ a)).ncard = (defSet φ a).ncard := by
  rw [Set.ncard_def, Set.ncard_def, encard_defSet_comp]

/-- A finite definable set does not grow along an elementary embedding. -/
theorem image_defSet_eq_of_finite (j : M ↪ₑ[L] N) (h : (defSet φ a).Finite) :
    j '' defSet φ a = defSet φ (j ∘ a) :=
  (h.image j).eq_of_subset_of_encard_le (image_defSet_subset j)
    (by rw [encard_defSet_comp, j.injective.encard_image])

/-- An isomorphism maps a definable set onto the set defined with the image parameters. -/
theorem image_defSet_equiv (e : M ≃[L] N) : e '' defSet φ a = defSet φ (e ∘ a) := by
  refine (image_defSet_subset e.toElementaryEmbedding).antisymm fun y hy => ⟨e.symm y, ?_, by simp⟩
  rw [← mem_defSet_comp_iff e.toElementaryEmbedding]
  simpa using hy

/-- An isomorphism preserves the cardinality of a definable set. -/
theorem lift_mk_defSet_equiv (e : M ≃[L] N) :
    Cardinal.lift.{w} #(defSet φ (e ∘ a)) = Cardinal.lift.{w'} #(defSet φ a) :=
  Cardinal.lift_mk_eq'.2 ⟨((_root_.Equiv.Set.image e _ e.injective).trans
    (Set.equivOfEq (image_defSet_equiv e))).symm⟩

end Embedding

/-! ### Strongly minimal formulas -/

section StronglyMinimal

variable {n : ℕ} {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M}

/-- A strongly minimal formula is minimal. -/
theorem IsStronglyMinimalFormula.isMinimalFormula (h : IsStronglyMinimalFormula φ a) :
    IsMinimalFormula φ a :=
  ⟨h.1, fun m ψ b => (h.2 m ψ).elim fun _ hk => (hk b).imp And.left And.left⟩

/-- `IsStronglyMinimalFormula` with each uniform bound stated through `Set.encard`. -/
theorem isStronglyMinimalFormula_iff_encard :
    IsStronglyMinimalFormula φ a ↔ (defSet φ a).Infinite ∧
      ∀ (m : ℕ) (ψ : L.Formula (Unit ⊕ Fin m)), ∃ k : ℕ, ∀ b : Fin m → M,
        (defSet φ a ∩ defSet ψ b).encard ≤ k ∨ (defSet φ a \ defSet ψ b).encard ≤ k := by
  simp only [IsStronglyMinimalFormula, Set.encard_le_coe_iff_finite_ncard_le]

omit [L.Structure M] in
private theorem not_natCast_add_one_le_iff {s : Set M} {k : ℕ} :
    ¬ ((k + 1 : ℕ) : ℕ∞) ≤ s.encard ↔ s.encard ≤ k := by
  rw [not_le, Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top k)]

/-- The formula in the parameters $\bar y$ of $\varphi(x, \bar y)$ saying that for every $\bar z$,
at most $k$ elements satisfy $\varphi(x, \bar y) \land \psi(x, \bar z)$ or at most $k$ elements
satisfy $\varphi(x, \bar y) \land \neg\psi(x, \bar z)$. -/
noncomputable def uniformBoundFormula (φ : L.Formula (Unit ⊕ Fin n)) {m : ℕ}
    (ψ : L.Formula (Unit ⊕ Fin m)) (k : ℕ) : L.Formula (Fin n) :=
  let φ' : L.Formula (Unit ⊕ (Fin n ⊕ Fin m)) := φ.relabel (Sum.map id Sum.inl)
  let ψ' : L.Formula (Unit ⊕ (Fin n ⊕ Fin m)) := ψ.relabel (Sum.map id Sum.inr)
  Formula.iAlls (Fin m)
    (∼((φ' ⊓ ψ').cardGe (k + 1)) ⊔ ∼((φ' ⊓ ∼ψ').cardGe (k + 1)))

/-- `uniformBoundFormula φ ψ k` holds at $\bar a$ iff for every $\bar b$,
$\varphi(M, \bar a) \cap \psi(M, \bar b)$ or $\varphi(M, \bar a) \setminus \psi(M, \bar b)$ has at
most $k$ elements. -/
theorem realize_uniformBoundFormula {m : ℕ} {ψ : L.Formula (Unit ⊕ Fin m)} {k : ℕ} :
    (uniformBoundFormula φ ψ k).Realize a ↔ ∀ b : Fin m → M,
      (defSet φ a ∩ defSet ψ b).encard ≤ k ∨ (defSet φ a \ defSet ψ b).encard ≤ k := by
  simp only [uniformBoundFormula, Formula.realize_iAlls, Formula.realize_sup,
    Formula.realize_not, Formula.realize_cardGe, not_natCast_add_one_le_iff]
  refine forall_congr' fun b => ?_
  congr! 3 <;> ext x <;> simp only [defSet, mem_inter_iff, mem_sdiff, mem_ofPred_eq,
    Formula.realize_inf, Formula.realize_not, Formula.realize_relabel] <;>
    congr! 3 <;> ext (_ | _) <;> rfl

/-- Strong minimality of $\varphi(x, \bar a)$ transfers along elementary embeddings in both
directions: the infinitude of $\varphi(M, \bar a)$ and each uniform bound are determined by the type
of $\bar a$. -/
theorem isStronglyMinimalFormula_comp_iff (j : M ↪ₑ[L] N) :
    IsStronglyMinimalFormula φ (j ∘ a) ↔ IsStronglyMinimalFormula φ a := by
  simp only [isStronglyMinimalFormula_iff_encard, infinite_defSet_comp_iff,
    ← realize_uniformBoundFormula, j.map_formula]

/-- A strongly minimal formula (in the uniform sense) stays minimal in every elementary extension:
this is one direction of the equivalence with Ramsey's definition (just before Def. 6.2). -/
theorem IsStronglyMinimalFormula.isMinimalFormula_comp (h : IsStronglyMinimalFormula φ a)
    (j : M ↪ₑ[L] N) : IsMinimalFormula φ (j ∘ a) :=
  ((isStronglyMinimalFormula_comp_iff j).2 h).isMinimalFormula

end StronglyMinimal

/-! ### Algebraic closure -/

section Acl

variable {A B : Set M}

/-- A point lies in the algebraic closure of `A` iff it lies in a finite set defined with parameters
from `A` indexed by some finite type. -/
theorem mem_acl_iff_exists_finite_index {x : M} :
    x ∈ L.acl A ↔ ∃ (ι : Type) (_ : Finite ι) (ψ : L.Formula (Unit ⊕ ι)) (a : ι → A),
      ψ.Realize (Sum.elim (fun _ => x) (Subtype.val ∘ a)) ∧
        {y | ψ.Realize (Sum.elim (fun _ => y) (Subtype.val ∘ a))}.Finite := by
  constructor
  · rintro ⟨n, ψ, a, hx, hfin⟩
    exact ⟨Fin n, inferInstance, ψ, a, hx, hfin⟩
  · rintro ⟨ι, _, ψ, a, hx, hfin⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    have key : ∀ y : M, (ψ.relabel (Sum.map id e)).Realize
        (Sum.elim (fun _ => y) (Subtype.val ∘ a ∘ e.symm)) ↔
          ψ.Realize (Sum.elim (fun _ => y) (Subtype.val ∘ a)) := fun y => by
      rw [Formula.realize_relabel]
      congr! 1
      ext (_ | i) <;> simp
    exact ⟨n, ψ.relabel (Sum.map id e), a ∘ e.symm, (key x).2 hx, by simpa only [defSet, key]⟩

/-- Every set is contained in its algebraic closure. -/
theorem subset_acl : A ⊆ L.acl A := fun x hx => by
  refine ⟨1, (Term.var (Sum.inl ())).equal (Term.var (Sum.inr 0)), fun _ => ⟨x, hx⟩, ?_, ?_⟩
  · simp [defSet]
  · refine (Set.finite_singleton x).subset fun y hy => ?_
    simpa [defSet] using hy

/-- The algebraic closure is monotone. -/
theorem acl_mono (h : A ⊆ B) : L.acl A ⊆ L.acl B := by
  rintro x ⟨n, ψ, a, hx, hfin⟩
  exact ⟨n, ψ, Set.inclusion h ∘ a, hx, hfin⟩

/-- The algebraic closure is idempotent. -/
theorem acl_acl : L.acl (L.acl A) = L.acl A := by
  refine Set.Subset.antisymm ?_ subset_acl
  rintro x ⟨m, ψ, b, hx, hfin⟩
  choose n θ a hb hθ using fun i => (b i).2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (defSet ψ (Subtype.val ∘ b)).encard = k :=
    ⟨_, hfin.cast_ncard_eq.symm⟩
  let c : (Σ i : Fin m, Fin (n i)) → A := fun p => a p.1 p.2
  let χ : L.Formula ((Unit ⊕ Σ i : Fin m, Fin (n i)) ⊕ Fin m) :=
    (Formula.iInf fun i : Fin m => (θ i).relabel
      (Sum.elim (fun _ => Sum.inr i) fun j => Sum.inl (Sum.inr ⟨i, j⟩))) ⊓
    (ψ.relabel (Sum.elim (fun _ => Sum.inl (Sum.inl ())) Sum.inr) ⊓
      ∼((ψ.cardGe (k + 1)).relabel Sum.inr))
  have key : ∀ y : M, (χ.iExs (Fin m)).Realize (Sum.elim (fun _ => y) (Subtype.val ∘ c)) ↔
      ∃ z : Fin m → M, (∀ i, z i ∈ defSet (θ i) (Subtype.val ∘ a i)) ∧ y ∈ defSet ψ z ∧
        (defSet ψ z).encard ≤ k := by
    intro y
    simp only [χ, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
      Formula.realize_relabel, Formula.realize_not, Formula.realize_cardGe,
      not_natCast_add_one_le_iff]
    refine exists_congr fun z => and_congr (forall_congr' fun i => ?_) (and_congr ?_ ?_)
    · rw [mem_defSet]; congr! 1; ext (_ | _) <;> rfl
    · rw [mem_defSet]; congr! 1; ext (_ | _) <;> rfl
    · exact Iff.rfl
  rw [mem_acl_iff_exists_finite_index]
  refine ⟨_, inferInstance, χ.iExs (Fin m), c, (key x).2 ⟨_, hb, hx, hk.le⟩, ?_⟩
  refine ((Set.Finite.pi hθ).biUnion fun z _ =>
    (show {y | y ∈ defSet ψ z ∧ (defSet ψ z).encard ≤ k}.Finite from ?_)).subset fun y hy => ?_
  · by_cases h : (defSet ψ z).encard ≤ k
    · exact (Set.finite_of_encard_le_coe h).subset fun y hy => hy.1
    · simp [h]
  · obtain ⟨z, hz, hyz, hzk⟩ := (key y).1 hy
    exact Set.mem_biUnion (x := z) (fun i _ => hz i) ⟨hyz, hzk⟩

/-- The algebraic closure has finite character: each point of `acl A` is algebraic over a finite
subset of `A`. -/
theorem exists_finset_subset_mem_acl {x : M} (hx : x ∈ L.acl A) :
    ∃ A0 : Finset M, ↑A0 ⊆ A ∧ x ∈ L.acl ↑A0 := by
  classical
  obtain ⟨n, ψ, a, hxa, hfin⟩ := hx
  refine ⟨Finset.univ.image (Subtype.val ∘ a), by simp [Set.range_subset_iff], n, ψ,
    fun i => ⟨a i, by simp⟩, hxa, hfin⟩

/-- The algebraic closure commutes with elementary embeddings. -/
theorem image_acl (j : M ↪ₑ[L] N) : j '' L.acl A = L.acl (j '' A) := by
  refine Set.Subset.antisymm ?_ fun y ⟨n, ψ, a', hy, hfin⟩ => ?_
  · rintro _ ⟨x, ⟨n, ψ, a, hx, hfin⟩, rfl⟩
    exact ⟨n, ψ, fun i => ⟨j (a i), Set.mem_image_of_mem j (a i).2⟩,
      (mem_defSet_comp_iff j (a := Subtype.val ∘ a)).2 hx,
      (finite_defSet_comp_iff j (a := Subtype.val ∘ a)).2 hfin⟩
  · choose a ha haj using fun i => (a' i).2
    have hc : Subtype.val ∘ a' = j ∘ a := funext fun i => (haj i).symm
    rw [hc] at hy hfin
    have hfin' := (finite_defSet_comp_iff j).1 hfin
    rw [← image_defSet_eq_of_finite j hfin'] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, ⟨n, ψ, fun i => ⟨a i, ha i⟩, hx, hfin'⟩, rfl⟩

end Acl

/-! ### Counting formulas with parameters and types -/

section Card

universe u'

variable {A : Set M} {α : Type u'}

omit [L.Structure M] in
/-- For a countable language and countably many free variables, there are at most $\aleph_0 + |A|$
formulas with parameters from `A`. -/
theorem mk_paramFormula_le (hL : L.card ≤ ℵ₀) [Countable α] :
    #(L.ParamFormula A α) ≤ Cardinal.lift.{max u v u'} (ℵ₀ + #A) := by
  have : Countable L.Symbols := Cardinal.mk_le_aleph0_iff.1 hL
  let f : L.ParamFormula A α → (Σ n, L.Formula (α ⊕ Fin n)) × List A :=
    fun p => (⟨p.1, p.2.1⟩, List.ofFn p.2.2)
  have hf : Function.Injective f := by
    rintro ⟨n, φ, a⟩ ⟨n', φ', a'⟩ h
    simp only [f, Prod.mk.injEq, Sigma.mk.injEq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    simp_all [List.ofFn_inj]
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_prod]
  calc _ ≤ ℵ₀ * Cardinal.lift.{max u v u'} (ℵ₀ + #A) := by
        gcongr
        · exact Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0
        · rw [Cardinal.add_eq_max le_rfl]
          exact Cardinal.mk_list_le_max _
    _ = _ := Cardinal.aleph0_mul_eq (by simp)

/-- For a countable language and countably many free variables, there are at most
$2^{\aleph_0 + |A|}$ complete types over `A`. -/
theorem mk_typesOver_le (hL : L.card ≤ ℵ₀) [Countable α] :
    #(L.TypesOver A α) ≤ 2 ^ Cardinal.lift.{max u v u'} (ℵ₀ + #A) := by
  let f : L.TypesOver A α → Set (L.ParamFormula A α) :=
    fun p => {x | paramSentence x.2.1 x.2.2 ∈ p}
  have hf : Function.Injective f := fun p q h =>
    Theory.CompleteType.ext_paramSentence fun n φ a => Set.ext_iff.1 h ⟨n, φ, a⟩
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_set]
  exact Cardinal.power_le_power_left two_ne_zero (mk_paramFormula_le hL)

/-- For a countable language, the algebraic closure of `A` has at most $\aleph_0 + |A|$ elements. -/
theorem mk_acl_le (hL : L.card ≤ ℵ₀) : #(L.acl A) ≤ ℵ₀ + #A := by
  let S : L.ParamFormula A Unit → Set M := fun p =>
    {x | x ∈ defSet p.2.1 (Subtype.val ∘ p.2.2) ∧ (defSet p.2.1 (Subtype.val ∘ p.2.2)).Finite}
  have hS : L.acl A ⊆ ⋃ p, S p := fun x ⟨n, ψ, a, hx, hfin⟩ =>
    Set.mem_iUnion.2 ⟨⟨n, ψ, a⟩, hx, hfin⟩
  have hfin : ∀ p, (S p).Finite := fun p => by
    by_cases h : (defSet p.2.1 (Subtype.val ∘ p.2.2)).Finite
    · exact h.subset fun x hx => hx.1
    · simp [S, h]
  have hA : ℵ₀ ≤ Cardinal.lift.{max u v w} (ℵ₀ + #A) := by simp
  refine Cardinal.lift_le.{max u v w}.1 ((Cardinal.lift_le.2 (Cardinal.mk_le_mk_of_subset hS)).trans
    ((Cardinal.mk_iUnion_le_lift S).trans ?_))
  calc _ ≤ Cardinal.lift.{max u v w} (ℵ₀ + #A) * ℵ₀ := by
        gcongr
        · exact (Cardinal.lift_le.{w}.2 (mk_paramFormula_le (A := A) (α := Unit) hL)).trans_eq
            (Cardinal.lift_lift _)
        · exact ciSup_le' fun p => Cardinal.lift_le_aleph0.2 (hfin p).countable.le_aleph0
    _ = _ := Cardinal.mul_eq_left hA hA (by simp)

end Card

/-! ### Type spaces in different variables -/

/-- An injection of variables gives an injection of type spaces. -/
theorem Theory.CompleteType.exists_injective_of_injective {T : L.Theory} {α : Type*}
    {β : Type*} {g : α → β} (hg : Function.Injective g) :
    ∃ F : T.CompleteType α → T.CompleteType β, Function.Injective F := by
  classical
  have hreal := fun p : T.CompleteType α => Theory.exists_modelType_is_realized_in T p
  choose N hN using hreal
  simp only [Theory.realizedTypes, Set.mem_range] at hN
  choose v hv using hN
  let w : ∀ p : T.CompleteType α, β → N p :=
    fun p => Function.extend g (v p) (fun _ => Classical.arbitrary (N p))
  have hw : ∀ p, w p ∘ g = v p := fun p => funext fun a =>
    hg.extend_apply (v p) (fun _ => Classical.arbitrary (N p)) a
  refine ⟨fun p => T.typeOf (w p), fun p q hpq => ?_⟩
  refine SetLike.ext fun ψ => ?_
  have key : ∀ r : T.CompleteType α, ψ ∈ r ↔
      Formula.equivSentence ((Formula.equivSentence.symm ψ).relabel g) ∈ T.typeOf (w r) := by
    intro r
    conv_lhs => rw [← hv r]
    rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.formula_mem_typeOf,
      Formula.realize_relabel, hw]
  rw [key p, key q]
  simp only at hpq
  rw [hpq]

/-- For variables in one universe, an injection of variables bounds the number of complete types. -/
theorem Theory.CompleteType.mk_le_of_injective {T : L.Theory} {α β : Type w''} {g : α → β}
    (hg : Function.Injective g) : #(T.CompleteType α) ≤ #(T.CompleteType β) :=
  let ⟨_, hF⟩ := exists_injective_of_injective (T := T) hg
  Cardinal.mk_le_of_injective hF

/-- In an $\omega$-stable theory there are only countably many types over a countable set in any
finite set of variables (for a model `M` and variables in `Type`). -/
theorem Theory.OmegaStable.mk_typesOver_le {L : Language.{0, 0}} {T : L.Theory}
    (h : T.OmegaStable) (M : Type)
    [L.Structure M] [M ⊨ T] (A : Set M) (hA : A.Countable) (α : Type) [Finite α] :
    #(L.TypesOver A α) ≤ ℵ₀ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  exact (Theory.CompleteType.mk_le_of_injective e.injective).trans (h M A hA n)

/-! ### Downward Löwenheim–Skolem -/

/-- **Downward Löwenheim–Skolem** with an upper bound only: for an infinite cardinal $\kappa$ at
least the cardinality of the language, a set of size at most $\kappa$ lies in an elementary
substructure of size at most $\kappa$ (for a language in `Language.{0, 0}` and a structure in
`Type`). -/
theorem exists_elementarySubstructure_card_le_of_subset {L : Language.{0, 0}} {N : Type}
    [L.Structure N] (s : Set N)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hs : #s ≤ κ) (hL : L.card ≤ κ) :
    ∃ S : L.ElementarySubstructure N, s ⊆ S ∧ #S ≤ κ := by
  by_cases h : κ ≤ #N
  · obtain ⟨S, hsS, hS⟩ := exists_elementarySubstructure_card_eq L s κ hκ (by simpa using hs)
      (by simpa using hL) (by simpa using h)
    exact ⟨S, hsS, by simpa using hS.le⟩
  · refine ⟨⊤, by simp, ?_⟩
    rw [← SetLike.coe_sort_coe, ElementarySubstructure.coe_top, Cardinal.mk_univ]
    exact (not_le.1 h).le

/-! ### Prime models over the empty set -/

/-- A nonempty model of a complete theory that is prime over $\emptyset$ embeds elementarily into
every nonempty model in its universe. -/
theorem IsPrimeOver.nonempty_elementaryEmbedding {T : L.Theory} (hT : T.IsComplete) [M ⊨ T]
    [Nonempty M] (h : L.IsPrimeOver (∅ : Set M)) (N : Type w) [L.Structure N] [N ⊨ T]
    [Nonempty N] : Nonempty (M ↪ₑ[L] N) := by
  have hMN := hT.models_elementarily_equivalent M N
  obtain ⟨g, -⟩ := h N (fun x => x.2.elim) ((isPartialElementary_empty_iff _).2 hMN)
  exact ⟨g⟩

/-! ### Glue -/

/-- A language has at most countably many symbols iff it has countably many function and relation
symbols. -/
theorem card_le_aleph0_iff :
    L.card ≤ ℵ₀ ↔ Countable (Σ l, L.Functions l) ∧ Countable (Σ l, L.Relations l) := by
  rw [Language.card, Cardinal.mk_le_aleph0_iff, Language.Symbols]
  constructor
  · intro h
    exact ⟨(Sum.inl_injective (β := Σ l, L.Relations l)).countable,
      (Sum.inr_injective (α := Σ l, L.Functions l)).countable⟩
  · rintro ⟨_, _⟩
    infer_instance

/-- Infinitude of all bundled models of `T` applies to every nonempty model in the same universe. -/
theorem Theory.infinite_of_forall_modelType {T : L.Theory}
    (hInf : ∀ M : T.ModelType.{u, v, w}, Infinite M) (M : Type w) [L.Structure M] [M ⊨ T]
    [Nonempty M] : Infinite M :=
  hInf (Theory.ModelType.of T M)

/-- Categoricity in $\kappa$ gives an isomorphism between any two nonempty models of cardinality
$\kappa$. -/
theorem _root_.Cardinal.Categorical.nonempty_equiv_of_mk_eq {T : L.Theory} {κ : Cardinal.{w}}
    (h : κ.Categorical T) (M N : Type w) [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T]
    [Nonempty M] [Nonempty N] (hM : #M = κ) (hN : #N = κ) : Nonempty (M ≃[L] N) :=
  h (Theory.ModelType.of T M) (Theory.ModelType.of T N) hM hN

end Language

end FirstOrder
