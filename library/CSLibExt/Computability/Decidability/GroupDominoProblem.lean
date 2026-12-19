/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Computability.Primrec.List
public import MathlibExt.Dynamics.SymbolicDynamics.SFTPresentation

/-!
# The domino problem of a finitely generated group

The input is a finite alphabet and a list of finite word-pattern codings in a fixed finite
symmetric generating alphabet. The domino problem consists of inputs with no avoiding
configuration. Neither the input format nor its interpretation requires a decision procedure
for equality in the group.

## References

* N. Aubrun, S. Barbieri and M. Sablik, *A notion of effectiveness for subshifts on finitely
  generated groups*, Theoretical Computer Science 661 (2017), 35–55,
  [arXiv:1412.2582v3](https://arxiv.org/abs/1412.2582v3), Sections 2.1 and 3.1 (pattern
  codings and the emptiness convention for the domino problem).
-/

public section

namespace Cslib.Decidability.GroupDominoProblem

open SymbolicDynamics.GroupSubshift

/-- A finite list of prescribed colors, indexed by words in the generating alphabet `Fin s`.
The same word or group element is allowed to occur with different prescribed colors. -/
abbrev Coding (s : ℕ) := List (List (Fin s) × ℕ)

/-- A finite color alphabet and a finite list of forbidden codings, using the standard
primitive-recursive encodings of products, lists, natural numbers, and finite indices. -/
abbrev Input (s : ℕ) := List ℕ × List (Coding s)

variable {s : ℕ} {G : Type*} [Group G]

/-- The colors prescribed by an input belong to its declared alphabet. This checks the syntax,
not whether a coding is consistent after its words are evaluated in the group. -/
@[expose] def WellFormed (I : Input s) : Prop := ∀ c ∈ I.2, ∀ z ∈ c, z.2 ∈ I.1

/-- A coding occurs at `g` if every prescribed color agrees with the configuration at the
corresponding coordinate `g * Γ.evalWord w`. -/
@[expose] def OccursAt (Γ : GeneratingAlphabet G (Fin s))
    (c : Coding s) (x : G → ℕ) (g : G) : Prop :=
  ∀ z ∈ c, x (g * Γ.evalWord z.1) = z.2

/-- Conflicting colors at two words evaluating to the same group element make a coding
impossible at every translate. -/
theorem not_occursAt_of_conflict (Γ : GeneratingAlphabet G (Fin s)) {c : Coding s}
    (x : G → ℕ) (g : G) {a b : List (Fin s) × ℕ} (ha : a ∈ c) (hb : b ∈ c)
    (he : Γ.evalWord a.1 = Γ.evalWord b.1) (hc : a.2 ≠ b.2) : ¬ OccursAt Γ c x g := by
  intro h
  exact hc ((h a ha).symm.trans ((congrArg (fun t => x (g * t)) he).trans (h b hb)))

/-- There is a configuration over the declared finite alphabet in which no forbidden coding
occurs at any translate. -/
@[expose] def HasAvoidingConfiguration (Γ : GeneratingAlphabet G (Fin s)) (I : Input s) : Prop :=
  ∃ x : G → (↑I.1.toFinset : Set ℕ), ∀ c ∈ I.2, ∀ g, ¬ OccursAt Γ c (fun t => x t) g

/-- The domino problem is the predicate on coded inputs which use only their declared colors
and whose forbidden codings admit no avoiding configuration. Inputs mentioning an undeclared
color are rejected, not counted as empty subshifts. -/
@[expose] def dominoProblem (Γ : GeneratingAlphabet G (Fin s)) (I : Input s) : Prop :=
  WellFormed I ∧ ¬ HasAvoidingConfiguration Γ I

/-- The group with the given finite symmetric generating alphabet has decidable domino problem
if a multi-stack machine decides membership in its domino problem. The input uses the standard
`Primcodable` instances on the concrete type `Input s`. -/
@[expose] def HasDecidableDominoProblem (Γ : GeneratingAlphabet G (Fin s)) : Prop :=
  TM2Decidable (dominoProblem Γ)

private def SyntacticallyConsistent (c : Coding s) : Prop :=
  ∀ a ∈ c, ∀ b ∈ c, a.1 = b.1 → a.2 = b.2

private theorem consistent_of_occursAt {Γ : GeneratingAlphabet G (Fin s)} {c : Coding s}
    {x : G → ℕ} {g : G} (h : OccursAt Γ c x g) : SyntacticallyConsistent c := by
  intro a ha b hb he
  rw [← h a ha, ← h b hb, he]

private theorem exists_entry (c : Coding s) {w : List (Fin s)}
    (hw : w ∈ (c.map Prod.fst).toFinset) : ∃ z ∈ c, z.1 = w :=
  List.mem_map.mp (List.mem_toFinset.mp hw)

private noncomputable def toWordPattern (I : Input s) (c : Coding s)
    (hc : ∀ z ∈ c, z.2 ∈ I.1) : WordPattern (Fin s) (↑I.1.toFinset : Set ℕ) where
  support := (c.map Prod.fst).toFinset
  colour w :=
    let e := exists_entry c w.property
    ⟨(Classical.choose e).2, List.mem_toFinset.mpr (hc _ (Classical.choose_spec e).1)⟩

private theorem occursAt_iff_toWordPattern (Γ : GeneratingAlphabet G (Fin s)) (I : Input s)
    (c : Coding s) (hc : ∀ z ∈ c, z.2 ∈ I.1) (hcon : SyntacticallyConsistent c)
    (x : G → (↑I.1.toFinset : Set ℕ)) (g : G) :
    OccursAt Γ c (fun t => x t) g ↔ (toWordPattern I c hc).AppearsAt Γ x g := by
  constructor
  · intro h w
    let e := exists_entry c w.property
    have hz := Classical.choose_spec e
    apply Subtype.ext
    change (x (g * Γ.evalWord w.val)).val = (Classical.choose e).2
    exact (congrArg (fun u => (x (g * Γ.evalWord u)).val) hz.2.symm).trans (h _ hz.1)
  · intro h z hz
    have hw : z.1 ∈ (c.map Prod.fst).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)
    let e := exists_entry c hw
    have hp : (x (g * Γ.evalWord z.1)).val = (Classical.choose e).2 :=
      congrArg Subtype.val (h ⟨z.1, hw⟩)
    exact hp.trans (hcon _ (Classical.choose_spec e).1 _ hz (Classical.choose_spec e).2)

/-- Interpret an input as a finite-type subshift presentation `SFTPresentation`. Discard codings
with conflicting assignments to the same input word; those codings cannot occur. Aliases
between *different* words are left to the word action, with no word-problem oracle. -/
noncomputable def toPresentation (I : Input s) (hI : WellFormed I) : SFTPresentation (Fin s) := by
  classical
  exact ⟨I.1.toFinset, I.2.attach.filterMap fun c =>
    if SyntacticallyConsistent c.val then some (toWordPattern I c.val (hI _ c.property)) else none⟩

/-- A well-formed input has an avoiding configuration exactly when its finite-type subshift is
inhabited. -/
theorem hasAvoidingConfiguration_iff (Γ : GeneratingAlphabet G (Fin s)) (I : Input s)
    (hI : WellFormed I) :
    HasAvoidingConfiguration Γ I ↔ Nonempty ((toPresentation I hI).toSubshift Γ).carrier := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨⟨x, ?_⟩⟩
    intro p hp g hpat
    obtain ⟨c, _, he⟩ := List.mem_filterMap.mp hp
    by_cases hc : SyntacticallyConsistent c.val
    · rw [ite_eq_left hc] at he
      have e : toWordPattern I c.val (hI _ c.property) = p := Option.some.inj he
      apply hx c.val c.property g
      apply (occursAt_iff_toWordPattern Γ I _ _ hc x g).2
      rwa [e]
    · rw [ite_eq_right hc] at he
      cases he
  · rintro ⟨⟨x, hx⟩⟩
    refine ⟨x, ?_⟩
    intro c hc g ho
    have hcon := consistent_of_occursAt ho
    have hm : toWordPattern I c (hI _ hc) ∈ (toPresentation I hI).forbidden := by
      apply List.mem_filterMap.mpr
      exact ⟨⟨c, hc⟩, List.mem_attach _ _, ite_eq_left hcon⟩
    exact hx _ hm g ((occursAt_iff_toWordPattern Γ I _ _ hcon x g).1 ho)

/-- A well-formed input belongs to the domino problem if and only if its associated subshift
has empty carrier. -/
theorem dominoProblem_iff_carrier_eq_empty (Γ : GeneratingAlphabet G (Fin s)) (I : Input s)
    (hI : WellFormed I) :
    dominoProblem Γ I ↔ ((toPresentation I hI).toSubshift Γ).carrier = ∅ := by
  rw [dominoProblem, and_iff_right hI, hasAvoidingConfiguration_iff Γ I hI]
  simp [Set.eq_empty_iff_forall_notMem]

end Cslib.Decidability.GroupDominoProblem
