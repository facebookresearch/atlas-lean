/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.ModelTheory.Syntax

/-!
# Paraconsistency and formal inconsistency

Paraconsistency is a property of a consequence relation with negation. For gentle explosion
we also need syntax: the consistency premises for `a` must be instances of fixed schemata in
one variable, not arbitrary sets of formulas chosen separately for each `a`. Propositional
formulas use Mathlib's terms over a signature of connectives; relation symbols play no role.

## References

* W. A. Carnielli and J. Marcos, *A taxonomy of C-systems*, §§2.1–2.4, 2.6 (2002).
-/

@[expose] public section

namespace MathlibExt.Logic.FormalInconsistency

open FirstOrder

variable {F : Type*} (entails : Set F → F → Prop) (neg : F → F)

/-- A theory `Γ` is trivial if it derives every formula. -/
def TrivialTheory (Γ : Set F) : Prop := ∀ b, entails Γ b

/-- A contradictory theory derives a formula and its negation. -/
def ContradictoryTheory (Γ : Set F) : Prop := ∃ a, entails Γ a ∧ entails Γ (neg a)

/-- Every explicit contradiction added to `Γ` makes it trivial. -/
def ExplosiveTheory (Γ : Set F) : Prop := ∀ a, TrivialTheory entails (insert a (insert (neg a) Γ))

/-- Some finite premise set entails every formula. -/
def FinitelyTrivializable : Prop := ∃ Γ : Set F, Γ.Finite ∧ TrivialTheory entails Γ

/-- Adding the bottom particle `c` makes any theory trivial. -/
def IsBottomParticle (c : F) : Prop := ∀ Γ : Set F, TrivialTheory entails (insert c Γ)

/-- Paraconsistency (PL1): some contradictory theory is not trivial. -/
def Paraconsistent : Prop :=
  ∃ Γ : Set F, ContradictoryTheory entails neg Γ ∧ ¬ TrivialTheory entails Γ

/-- Suppose every premise is derivable, and from `Δ ⊢ a` and `Γ ∪ {a} ⊢ b` one may infer
`Δ ∪ Γ ⊢ b`. Then some contradictory theory is nontrivial iff some explicit contradiction
fails to entail all formulas (Carnielli–Marcos, Fact 2.7). -/
theorem paraconsistent_iff_not_explosive
    (premise : ∀ (Γ : Set F) (a : F), a ∈ Γ → entails Γ a)
    (contextualCut : ∀ (Γ Δ : Set F) (a b : F),
      entails Δ a → entails (insert a Γ) b → entails (Δ ∪ Γ) b) :
    Paraconsistent entails neg ↔ ¬ ∀ Γ : Set F, ExplosiveTheory entails neg Γ := by
  constructor
  · rintro ⟨Γ, ⟨a, ha, hna⟩, hn⟩ hex
    apply hn
    intro b
    have h := contextualCut (insert (neg a) Γ) Γ a b ha (hex Γ a b)
    have h' : entails (insert (neg a) Γ) b := by simpa [Set.union_insert] using h
    simpa using contextualCut Γ Γ (neg a) b hna h'
  · intro hn
    by_contra hp
    apply hn
    intro Γ a
    by_contra ht
    apply hp
    refine ⟨insert a (insert (neg a) Γ), ⟨a, premise _ _ (by simp), premise _ _ (by simp)⟩, ht⟩

section Syntax

variable {L B : Language} (η : L.Functions 1) (ent : Set (L.Term ℕ) → L.Term ℕ → Prop)

/-- The premises `Δ(a)` are all instances `s[a/x]` of the fixed one-variable schemata `s ∈ Δ`.
Constants are permitted, but no premise can introduce a propositional letter not in `a`. -/
def schemaInstances {V : Type*} (Δ : Set (L.Term Unit)) (a : L.Term V) : Set (L.Term V) :=
  (fun s : L.Term Unit => s.subst (fun _ => a)) '' Δ

/-- For a fixed set `Δ` of one-variable schemata, a theory `Γ` is gently explosive if some
`a` makes both `Δ(a) ∪ {a}` and `Δ(a) ∪ {¬a}` nontrivial, and, for every `a` and `b`,
`Γ ∪ Δ(a) ∪ {a, ¬a}` derives `b`. Negation is the primitive unary symbol `η` (D15). -/
def GentlyExplosiveTheory (Δ : Set (L.Term Unit)) (Γ : Set (L.Term ℕ)) : Prop :=
  (∃ a, ¬ TrivialTheory ent (insert a (schemaInstances Δ a)) ∧
    ¬ TrivialTheory ent (insert (η.apply₁ a) (schemaInstances Δ a))) ∧
  ∀ a, TrivialTheory ent (insert a (insert (η.apply₁ a) (Γ ∪ schemaInstances Δ a)))

/-- Relative to `Δ`, an LFI fails unrestricted explosion, but every theory is gently explosive
for the same one-variable schemata. No finiteness restriction is imposed on `Δ` (D20). -/
def IsLFI (Δ : Set (L.Term Unit)) : Prop :=
  (¬ ∀ Γ : Set (L.Term ℕ), ExplosiveTheory ent η.apply₁ Γ) ∧
    ∀ Γ : Set (L.Term ℕ), GentlyExplosiveTheory η ent Δ Γ

/-- Finite gentle explosion requires both that `Δ(a)` be finite for every `a` and that every
theory be gently explosive with respect to that same family of schemata (D16–D18). -/
def FinitelyGentlyExplosive (Δ : Set (L.Term Unit)) : Prop :=
  (∀ a : L.Term ℕ, (schemaInstances Δ a).Finite) ∧
    ∀ Γ : Set (L.Term ℕ), GentlyExplosiveTheory η ent Δ Γ

/-- If every theory is gently explosive using one unary schema `s`, it is finitely gently
explosive: the only consistency premise at `a` is `s[a/x]`. -/
theorem finitelyGentlyExplosive_of_singleton (s : L.Term Unit)
    (h : ∀ Γ, GentlyExplosiveTheory η ent {s} Γ) : FinitelyGentlyExplosive η ent {s} :=
  ⟨fun _ => (Set.finite_singleton s).image _, h⟩

/-- The positive propositional signature retains all connectives of `L` except the distinguished
unary negation `η` and, if supplied, a primitive consistency symbol `circ`. Without a separate
primitive this is the negation-free signature of Carnielli–Marcos §2.6. For bC over CPL, §3.3
excludes both `¬` and `∘` from the positive classical basis. Variables remain in both cases. -/
def positiveLanguage (L : Language) (η : L.Functions 1) (circ : Option (L.Functions 1) := none) :
    Language where
  Functions n := {f : L.Functions n // (⟨n, f⟩ : Σ k, L.Functions k) ≠ ⟨1, η⟩ ∧
    ∀ c ∈ circ, (⟨n, f⟩ : Σ k, L.Functions k) ≠ ⟨1, c⟩}
  Relations _ := Empty

/-- Include the entire positive basis in `L` by retaining the original symbol and arity.
The omitted symbols are negation and the optional primitive consistency connective. -/
def positiveInclusion (circ : Option (L.Functions 1) := none) : positiveLanguage L η circ →ᴸ L where
  onFunction := fun {_} f => f.val
  onRelation := fun {_} r => nomatch r

/-- The consequence relations agree on every positive sequent under an arity-preserving
identification `e` of their entire positive signatures. Both omit negation; the extension also
omits its designated primitive consistency symbol when there is one. No other connective or
variable is discarded, and the base need not have a counterpart to that extra symbol. -/
def PositivelyPreserving (θ : B.Functions 1) (base : Set (B.Term ℕ) → B.Term ℕ → Prop)
    (circ : Option (L.Functions 1))
    (e : positiveLanguage L η circ ≃ᴸ positiveLanguage B θ) : Prop :=
  ∀ (Γ : Set ((positiveLanguage L η circ).Term ℕ)) (a : (positiveLanguage L η circ).Term ℕ),
    ent ((positiveInclusion η circ).onTerm '' Γ) ((positiveInclusion η circ).onTerm a) ↔
      base (((positiveInclusion θ).onTerm ∘ e.onTerm) '' Γ)
        ((positiveInclusion θ).onTerm (e.onTerm a))

/-- The unary consistency presentation of a C-system (Carnielli–Marcos, D28 and §§3.2–3.3).
If consistency is a designated primitive `c`, then `c(x)` itself must present an LFI, and
positive comparison omits `c` as well as negation. Without a separate primitive, some unary
object-language formula must present an LFI, and only negation is excluded. In both cases
the base is not paraconsistent for its own negation and every positive sequent agrees under `e`. -/
def IsCSystemWithConsistencyOver (θ : B.Functions 1) (base : Set (B.Term ℕ) → B.Term ℕ → Prop)
    (circ : Option (L.Functions 1))
    (e : positiveLanguage L η circ ≃ᴸ positiveLanguage B θ) : Prop :=
  (match circ with
    | some c => IsLFI η ent {c.apply₁ (.var ())}
    | none => ∃ s : L.Term Unit, IsLFI η ent {s}) ∧
    ¬ Paraconsistent base θ.apply₁ ∧ PositivelyPreserving η ent θ base circ e

end Syntax

/-- Assume every premise is derivable, `bot` is a bottom particle, and the consequence
relation admits same-context cut, modus ponens and disjunction elimination by cases. Then
`Γ ∪ {a, ¬a, (a → bot) ∨ (¬a → bot)}` derives every formula. This is the explosion step
in the proof of Carnielli–Marcos, Fact 2.19. -/
theorem trivial_of_disjunctive_consistency {imp disj : F → F → F} {bot : F}
    (hbot : IsBottomParticle entails bot)
    (premise : ∀ (Γ : Set F) (a : F), a ∈ Γ → entails Γ a)
    (sameContextCut : ∀ (Γ : Set F) (a b : F), entails Γ a → entails (insert a Γ) b → entails Γ b)
    (mp : ∀ (Γ : Set F) (a b : F), entails Γ a → entails Γ (imp a b) → entails Γ b)
    (casesOr : ∀ (Γ : Set F) (a b c : F), entails Γ (disj a b) →
      entails (insert a Γ) c → entails (insert b Γ) c → entails Γ c)
    (Γ : Set F) (a : F) :
    TrivialTheory entails
      (insert a (insert (neg a) (Γ ∪ {disj (imp a bot) (imp (neg a) bot)}))) := by
  let Θ := insert a (insert (neg a) (Γ ∪ {disj (imp a bot) (imp (neg a) bot)}))
  intro b
  refine sameContextCut Θ bot b ?_ (hbot Θ b)
  refine casesOr Θ (imp a bot) (imp (neg a) bot) bot (premise Θ _ (by simp [Θ])) ?_ ?_
  · apply mp _ a bot <;> apply premise <;> simp [Θ]
  · apply mp _ (neg a) bot <;> apply premise <;> simp [Θ]

end MathlibExt.Logic.FormalInconsistency
