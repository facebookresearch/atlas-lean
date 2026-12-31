/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Order.FixedPoints

/-!
# Sound, optimal and complete abstractions

For Galois connections `α ⊣ γ` between complete lattices `L₁` and `L₂` and `α' ⊣ γ'` between
`L₁'` and `L₂'`, this module defines the five predicates of abstract interpretation that compare a
monotone semantic function `c` with a monotone function `a` of an analysis: `a` is a sound, the
optimal, or a complete abstraction of `c`, and, for endomorphisms, the analysis is sound or
complete for a program whose semantics is the least fixed point of `c`.

## Main definitions

* `AbstractionPredicates`: a record of the five predicates.
* `soundOptimalCompleteAbstractions`: the five predicates, each defined by the condition it names,
  together with the characterization of a Galois connection by its unit and counit inequalities.

## Implementation notes

* Each predicate is defined as the condition its law states, so the five laws hold by `Iff.rfl`.
  The two Galois-connection equivalences are `GaloisConnection.le_u_l`,
  `GaloisConnection.l_u_le` and `GaloisConnection.monotone_intro`, with the monotonicity bundled
  in `OrderHom`.
* The definition keeps the name, statement, binder names and docstring of the placeholder it
  realizes, so that its page keeps its link. `AbstractionPredicates` moves here unchanged, so
  its page keeps its link too; its five fields carry no docstrings, as before.
-/

@[expose] public section

namespace Cslib.AbstractInterpretation

/-- For four preorders `L₁`, `L₂`, `L₁'`, and `L₂'`, this record has five predicate fields. `sound`,
`optimal`, and `complete` each take a pair of monotone maps `c : L₁ →o L₁'` and `a : L₂ →o L₂'` and
return a proposition. `programSound` and `programComplete` each take monotone endomorphisms
`c : L₁ →o L₁` and `a : L₂ →o L₂` and return a proposition. The record itself imposes no laws on
these fields. -/
structure AbstractionPredicates (L₁ L₂ L₁' L₂' : Type*)
    [Preorder L₁] [Preorder L₂] [Preorder L₁'] [Preorder L₂'] where
  sound : (L₁ →o L₁') → (L₂ →o L₂') → Prop
  optimal : (L₁ →o L₁') → (L₂ →o L₂') → Prop
  complete : (L₁ →o L₁') → (L₂ →o L₂') → Prop
  programSound : (L₁ →o L₁) → (L₂ →o L₂) → Prop
  programComplete : (L₁ →o L₁) → (L₂ →o L₂) → Prop

attribute [nolint docBlame] AbstractionPredicates.sound AbstractionPredicates.optimal
  AbstractionPredicates.complete AbstractionPredicates.programSound
  AbstractionPredicates.programComplete

/-- **Sound, optimal and complete abstractions.** Construct the five abstraction predicates
for arbitrary complete lattices and monotone abstraction and concretization maps. A Galois
connection is equivalent to the unit and counit inequalities; `GaloisConnection` expresses
the adjunction condition `α x ≤ y ↔ x ≤ γ y`.

For two Galois connections and monotone semantic and analysis transformers `c` and `a`,
soundness means `α' ∘ c ≤ a ∘ α` pointwise, optimality (also called best abstraction) means
`a = α' ∘ c ∘ γ`, and completeness means `a ∘ α ≤ α' ∘ c` pointwise. For endomorphisms,
program soundness means `α (lfp c) ≤ lfp a`, and program completeness means the reverse
inequality. Monotonicity is bundled in `OrderHom`; least fixed points use `OrderHom.lfp`.

Source: A. Møller and M. I. Schwartzbach, *Static Program Analysis*, Aarhus University,
October 15, 2026, §§12.2–12.5 and Exercise 12.17, https://cs.au.dk/~amoeller/spa/. -/
def soundOptimalCompleteAbstractions (L₁ L₂ L₁' L₂' : Type*)
    [CompleteLattice L₁] [CompleteLattice L₂] [CompleteLattice L₁'] [CompleteLattice L₂']
    (α : L₁ →o L₂) (γ : L₂ →o L₁) (α' : L₁' →o L₂') (γ' : L₂' →o L₁') :
    { p : AbstractionPredicates L₁ L₂ L₁' L₂' //
      (GaloisConnection α γ ↔
        (∀ x : L₁, x ≤ γ (α x)) ∧ (∀ y : L₂, α (γ y) ≤ y)) ∧
      (GaloisConnection α' γ' ↔
        (∀ x : L₁', x ≤ γ' (α' x)) ∧ (∀ y : L₂', α' (γ' y) ≤ y)) ∧
      (GaloisConnection α γ → GaloisConnection α' γ' →
        ∀ (c : L₁ →o L₁') (a : L₂ →o L₂'),
          (p.sound c a ↔ ∀ x : L₁, α' (c x) ≤ a (α x)) ∧
          (p.optimal c a ↔ a = α'.comp (c.comp γ)) ∧
          (p.complete c a ↔ ∀ x : L₁, a (α x) ≤ α' (c x))) ∧
      (GaloisConnection α γ → ∀ (c : L₁ →o L₁) (a : L₂ →o L₂),
        (p.programSound c a ↔ α (OrderHom.lfp c) ≤ OrderHom.lfp a) ∧
        (p.programComplete c a ↔ OrderHom.lfp a ≤ α (OrderHom.lfp c))) } :=
  ⟨{ sound := fun c a => ∀ x : L₁, α' (c x) ≤ a (α x)
     optimal := fun c a => a = α'.comp (c.comp γ)
     complete := fun c a => ∀ x : L₁, a (α x) ≤ α' (c x)
     programSound := fun c a => α (OrderHom.lfp c) ≤ OrderHom.lfp a
     programComplete := fun c a => OrderHom.lfp a ≤ α (OrderHom.lfp c) },
    ⟨⟨fun h => ⟨h.le_u_l, h.l_u_le⟩,
        fun h => GaloisConnection.monotone_intro γ.monotone α.monotone h.1 h.2⟩,
      ⟨fun h => ⟨h.le_u_l, h.l_u_le⟩,
        fun h => GaloisConnection.monotone_intro γ'.monotone α'.monotone h.1 h.2⟩,
      fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩,
      fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩⟩

/-- **When soundness and completeness imply optimality.** Consider two Galois connections
`α ⊣ γ` and `α' ⊣ γ'` between complete lattices and a monotone concrete transformer `c`
from the first concrete lattice to the second. For a monotone abstract transformer `a`,
soundness and completeness together mean `a ∘ α = α' ∘ c`.

* If `α ⊣ γ` is a Galois insertion, every such `a` equals `α' ∘ c ∘ γ`.
* Without assuming an insertion, such an `a` exists if and only if `α' ∘ c ∘ γ` itself
  is sound and complete.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis* (§12.2, p. 181;
§12.4, p. 193; §12.5, Exercises 12.46–12.47, p. 197)][moller2026spa]. The first exercise
is qualified here by the insertion condition; both claims are derived here. -/
theorem sound_complete_optimal {L₁ L₂ L₁' L₂' : Type*}
    [CompleteLattice L₁] [CompleteLattice L₂] [CompleteLattice L₁'] [CompleteLattice L₂']
    {α : L₁ →o L₂} {γ : L₂ →o L₁} {α' : L₁' →o L₂'} {γ' : L₂' →o L₁'}
    (gc : GaloisConnection α γ) (gc' : GaloisConnection α' γ') (c : L₁ →o L₁') :
    let p := (soundOptimalCompleteAbstractions L₁ L₂ L₁' L₂' α γ α' γ').val
    let best := α'.comp (c.comp γ)
    (GaloisInsertion α γ → ∀ a : L₂ →o L₂', p.sound c a → p.complete c a → p.optimal c a) ∧
      ((∃ a : L₂ →o L₂', p.sound c a ∧ p.complete c a) ↔
        p.sound c best ∧ p.complete c best) := by
  intro p best
  have laws := (soundOptimalCompleteAbstractions L₁ L₂ L₁' L₂' α γ α' γ').property.2.2.1 gc gc' c
  have agree (a : L₂ →o L₂') (hs : p.sound c a) (hc : p.complete c a) (x : L₁) :
      a (α x) = α' (c x) :=
    le_antisymm ((laws a).2.2.mp hc x) ((laws a).1.mp hs x)
  constructor
  · intro gi a hs hc
    apply (laws a).2.1.mpr
    ext y
    change a y = α' (c (γ y))
    simpa only [gi.l_u_eq] using agree a hs hc (γ y)
  · constructor
    · rintro ⟨a, hs, hc⟩
      have h (x : L₁) : best (α x) = α' (c x) := by
        change α' (c (γ (α x))) = _
        rw [← agree a hs hc (γ (α x)), gc.l_u_l_eq_l, agree a hs hc]
      exact ⟨(laws best).1.mpr fun x => (h x).ge, (laws best).2.2.mpr fun x => (h x).le⟩
    · exact fun h => ⟨best, h⟩

/-- Let `α : L₁ → L₂` and `γ : L₂ → L₁` form a Galois connection between complete
lattices. Suppose `c` and `a` are monotone endomaps of `L₁` and `L₂`, respectively. If `a` is
a sound and complete abstraction of `c`, so that `α (c x) ≤ a (α x)` and `a (α x) ≤ α (c x)`
for every `x : L₁`, then `α` maps the least fixed point of `c` to the least fixed point of
`a`.

The source poses this equality as an exercise for a program's constraint functions. Here `c`
and `a` are arbitrary monotone endomaps satisfying the same conditions.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*, Aarhus University,
October 15, 2026 (§12.2, pp. 181–182, Exercise 12.17; §12.3, pp. 189–191; §12.5, p. 196
and Exercise 12.48, p. 197)][moller2026spa]. -/
theorem abs_lfp_eq_of_sound_complete {L₁ L₂ : Type*}
    [CompleteLattice L₁] [CompleteLattice L₂] (α : L₁ →o L₂) (γ : L₂ →o L₁)
    (c : L₁ →o L₁) (a : L₂ →o L₂) :
    let p := (soundOptimalCompleteAbstractions L₁ L₂ L₁ L₂ α γ α γ).1
    GaloisConnection α γ → p.sound c a → p.complete c a →
      α (OrderHom.lfp c) = OrderHom.lfp a := by
  intro p gc hs hc
  apply le_antisymm
  · refine (gc _ _).mpr (OrderHom.lfp_le c ((gc _ _).mp ?_))
    calc
      α (c (γ (OrderHom.lfp a))) ≤ a (α (γ (OrderHom.lfp a))) := hs _
      _ ≤ a (OrderHom.lfp a) := a.monotone (gc.l_u_le _)
      _ = OrderHom.lfp a := a.map_lfp
  · refine OrderHom.lfp_le a ?_
    calc
      a (α (OrderHom.lfp c)) ≤ α (c (OrderHom.lfp c)) := hc _
      _ = α (OrderHom.lfp c) := congrArg α c.map_lfp

end Cslib.AbstractInterpretation
