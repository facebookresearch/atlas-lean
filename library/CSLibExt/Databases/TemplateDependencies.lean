/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.InclusionDependencies
public import CSLibExt.Databases.TgdEgdChase
public import Mathlib.Data.Set.Restrict

/-!
# Template and equality-generating dependencies

`Satisfies` uses partial valuations on the actual values of a finite pattern.
`Implies` and `FiniteImplies` differ in which target relations they quantify over.
The comparisons with the active domain and chase variables concern value occurrence
and totality, respectively.
-/

@[expose] public section

namespace Cslib.Databases.TemplateDependencies

/-- A finite attribute universe `A` with infinite domains in a common ambient type `V`.
Untyped domains are all equal. Typed domains are pairwise disjoint. The alternatives
may coincide when there is at most one attribute.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
structure Schema (A V : Type*) [Finite A] where
  /-- Possible values at each attribute. -/
  domain : A → Set V
  /-- Every attribute has infinitely many possible values. -/
  infinite : ∀ a, (domain a).Infinite
  /-- All domains coincide or any two distinct attributes have disjoint domains. -/
  commonOrDisjoint : (∀ a b, domain a = domain b) ∨
    (∀ a b, a ≠ b → Disjoint (domain a) (domain b))

variable {A V : Type*} [Finite A] {S : Schema A V}

/-- A tuple chooses one value in each attribute's domain. Its projection onto an
arbitrary subset `X : Set A` is Mathlib's dependent restriction `X.domRestrict w`.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
abbrev Tuple (S : Schema A V) := ∀ a, S.domain a

/-- A relation is a nonempty set of tuples. It may be infinite.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
abbrev Relation (S : Schema A V) := {J : Set (Tuple S) // J.Nonempty}

/-- The hypothesis pattern of a dependency is a finite nonempty relation.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
abbrev Pattern (S : Schema A V) := {I : Finset (Tuple S) // I.Nonempty}

/-- The values occurring in any attribute of any tuple in `I`.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
def values (I : Set (Tuple S)) : Set V :=
  {x | ∃ w ∈ I, ∃ a, (w a).val = x}

/-- Forgetting the domain witnesses and treating `I` as the only relation in a
`RelationalSchema` identifies its occurring values with `RelationalSchema.Instance.activeDomain`. -/
theorem values_eq_activeDomain (I : Set (Tuple S)) :
    values I = RelationalSchema.Instance.activeDomain
      (S := { Name := Unit, Attr := fun _ => A }) (V := V)
      (fun _ => (fun w : Tuple S => fun a => (w a).val) '' I) := by
  ext x
  simp [values, RelationalSchema.Instance.activeDomain, Set.mem_range]

/-- The partial map `f` is defined exactly on the values occurring in `I` and keeps
each assigned value in every attribute domain to which it belongs.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
def IsValuation (I : Set (Tuple S)) (f : V → Option V) : Prop :=
  (∀ x, f x ≠ none ↔ x ∈ values I) ∧
    ∀ a x y, x ∈ S.domain a → f x = some y → y ∈ S.domain a

/-- Applying the partial map `f` to every entry of `w` yields a tuple of `J`.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
def Sends (f : V → Option V) (w : Tuple S) (J : Relation S) : Prop :=
  ∃ t ∈ J.val, ∀ a, f (w a).val = some (t a).val

/-- A valuation on the pattern `I` maps every hypothesis tuple into the relation `J`.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
def Matches (I : Pattern S) (J : Relation S) (f : V → Option V) : Prop :=
  IsValuation (I.val : Set (Tuple S)) f ∧ ∀ w ∈ I.val, Sends f w J

/-- A dependency inherits the typed or untyped setting of its schema. A template
requires a tuple `w` given a pattern `I`. An equality requires two values occurring
in `I` to have equal images. They must share an attribute domain, which is automatic
in the untyped setting since every occurring value belongs to the common domain.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
inductive Dependency (S : Schema A V) where
  | td (I : Pattern S) (w : Tuple S)
  | egd (I : Pattern S) (x y : V) (hx : x ∈ values (I.val : Set (Tuple S)))
      (hy : y ∈ values (I.val : Set (Tuple S))) (same : ∃ a, x ∈ S.domain a ∧ y ∈ S.domain a)

/-- On an untyped schema any two occurring values meet the common-domain condition
of `Dependency.egd`, even if they were read from different attributes. -/
theorem exists_common_domain_of_untyped (h : ∀ a b, S.domain a = S.domain b)
    {I : Set (Tuple S)} {x y : V} (hx : x ∈ values I) (hy : y ∈ values I) :
    ∃ a, x ∈ S.domain a ∧ y ∈ S.domain a := by
  obtain ⟨w, _, a, rfl⟩ := hx
  obtain ⟨t, _, b, rfl⟩ := hy
  exact ⟨a, (w a).property, (h b a) ▸ (t b).property⟩

/-- A template is total when every value of the required tuple occurs in its pattern.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
def IsTotal (I : Pattern S) (w : Tuple S) : Prop :=
  ∀ a, (w a).val ∈ values (I.val : Set (Tuple S))

/-- A template requires each matching valuation to extend to all values of the required
tuple, preserving all old assignments and sending that tuple into `J`. An equality
requires each match to give its two operands the same image.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
def Satisfies (J : Relation S) : Dependency S → Prop
  | .td I w => ∀ f, Matches I J f → ∃ g,
      IsValuation (insert w (I.val : Set (Tuple S))) g ∧
      Set.EqOn g f (values (I.val : Set (Tuple S))) ∧ Sends g w J
  | .egd I x y _ _ _ => ∀ f, Matches I J f → f x = f y

/-- For a total template, satisfaction is equivalent to every match sending the required
tuple into the target relation under the original valuation. -/
theorem satisfies_td_iff_of_isTotal (J : Relation S) (I : Pattern S) (w : Tuple S)
    (h : IsTotal I w) :
    Satisfies J (.td I w) ↔ ∀ f, Matches I J f → Sends f w J := by
  constructor
  · intro hs f hf
    obtain ⟨g, _, he, t, ht, hgt⟩ := hs f hf
    exact ⟨t, ht, fun a => (he (h a)).symm.trans (hgt a)⟩
  · intro hs f hf
    refine ⟨f, ?_, Set.eqOn_refl _ _, hs f hf⟩
    have he : values (insert w (I.val : Set (Tuple S))) = values (I.val : Set (Tuple S)) := by
      ext x
      constructor
      · rintro ⟨t, ht, a, rfl⟩
        rcases Set.mem_insert_iff.mp ht with rfl | ht
        · exact h a
        · exact ⟨t, ht, a, rfl⟩
      · rintro ⟨t, ht, a, rfl⟩
        exact ⟨t, Set.mem_insert_of_mem _ ht, a, rfl⟩
    unfold IsValuation
    rw [he]
    exact hf.1

/-- A finite family implies a dependency if it holds in every nonempty relation
satisfying the family, including infinite relations.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
def Implies (rules : Finset (Dependency S)) (σ : Dependency S) : Prop :=
  ∀ J : Relation S, (∀ τ ∈ rules, Satisfies J τ) → Satisfies J σ

/-- Finite implication restricts the target relation to be finite and nonempty.
The attribute domains remain infinite.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
def FiniteImplies (rules : Finset (Dependency S)) (σ : Dependency S) : Prop :=
  ∀ J : Relation S, J.val.Finite → (∀ τ ∈ rules, Satisfies J τ) → Satisfies J σ

/-- The implication problem for a class `C` asks whether the given finite family
of members implies the given member, over all relations.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
def ImplicationProblem (C : Set (Dependency S)) (rules : Finset C) (σ : C) : Prop :=
  Implies (rules.map (Function.Embedding.subtype _)) σ.val

/-- The finite implication problem restricts the inputs to the class `C` and tests
implication over finite relations.

Source: [M. Y. Vardi, *The implication and finite implication problems for typed
template dependencies* (author's copy, §§2.1–2.4,
pp. 5–7)][vardi1984typedtemplate] (not read; unverified). -/
def FiniteImplicationProblem (C : Set (Dependency S)) (rules : Finset C) (σ : C) : Prop :=
  FiniteImplies (rules.map (Function.Embedding.subtype _)) σ.val

open TgdEgdChase
open ConjunctiveQueries.WithConstants (Term)

/-- Encode a template with natural-number values as a chase TGD on relation zero.
Each value names a variable. All atoms use one fixed enumeration of the attributes. -/
noncomputable def toTGD {D : Schema A ℕ} (I : Pattern D) (w : Tuple D) : TGD :=
  let cols := (@Finset.univ A (Fintype.ofFinite A)).toList
  let atom := fun t : Tuple D => (0, cols.map fun a => Term.var (t a).val)
  ⟨I.val.toList.map atom, [atom w]⟩

/-- A template with natural-number values is total exactly when its encoding
has no existential variables in the sense of `TgdEgdChase.TGD.exVars`. -/
theorem isTotal_iff_exVars_eq_nil {D : Schema A ℕ} (I : Pattern D) (w : Tuple D) :
    IsTotal I w ↔ (toTGD I w).exVars = [] := by
  simp only [TGD.exVars, List.filter_eq_nil_iff, decide_eq_true_eq, not_not]
  simp [IsTotal, values, toTGD, atomVars, Term.vars, List.mem_flatMap, eq_comm]

end Cslib.Databases.TemplateDependencies
