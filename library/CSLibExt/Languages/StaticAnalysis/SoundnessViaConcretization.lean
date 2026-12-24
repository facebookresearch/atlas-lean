/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.SoundOptimalCompleteAbstractions

/-!
# Soundness via abstraction or concretization

`Cslib.AbstractInterpretation.soundness_via_concretization` gives the concretization tests for
transformer soundness and program soundness, and shows why reversing the tests does not
characterize completeness.
-/

public section

namespace Cslib.AbstractInterpretation

universe u v w z

/-- **Soundness via abstraction or concretization.** Let `α ⊣ γ` and `α' ⊣ γ'` be Galois
connections between complete lattices `C, A` and `C', A'`, respectively. For monotone maps
`c : C → C'` and `a : A → A'`, soundness `α' ∘ c ≤ a ∘ α` is equivalent to `c ∘ γ ≤ γ' ∘ a`,
with both inequalities pointwise. For monotone endomaps `c` of `C` and `a` of `A`, program
soundness `α (lfp c) ≤ lfp a` is equivalent to `lfp c ≤ γ (lfp a)`.

Neither equivalence extends to completeness by reversing the inequalities. There are complete
lattices, a Galois connection and monotone endomaps with both `a ∘ α ≤ α ∘ c` and
`lfp a ≤ α (lfp c)`, but neither `γ ∘ a ≤ c ∘ γ` nor `γ (lfp a) ≤ lfp c`.

Source: [P. Cousot and R. Cousot, *Comparing the Galois Connection and Widening/Narrowing
Approaches to Abstract Interpretation* (PLILP 1992, Proposition 26, p. 295)][cousot1992comparing]
states the transformer equivalence for endomaps and one connection. [A. Møller and
M. I. Schwartzbach, *Static Program Analysis* (15 October 2026, §12.3, Exercises 12.30 and
12.34, pp. 187 and 189; §12.5, Exercises 12.40 and 12.41, p. 195)][moller2026spa] poses the
program and two-connection soundness equivalences and counterexamples for the reversed
adjunction and program completeness. The proofs and the joint counterexample are derived here. -/
theorem soundness_via_concretization :
    (∀ {C : Type u} {A : Type v} {C' : Type w} {A' : Type z}
      [CompleteLattice C] [CompleteLattice A] [CompleteLattice C'] [CompleteLattice A']
      {α : C →o A} {γ : A →o C} {α' : C' →o A'} {γ' : A' →o C'},
      GaloisConnection α γ → GaloisConnection α' γ' → ∀ (c : C →o C') (a : A →o A'),
        (soundOptimalCompleteAbstractions C A C' A' α γ α' γ').1.sound c a ↔
          ∀ y, c (γ y) ≤ γ' (a y)) ∧
    (∀ {C : Type u} {A : Type v} [CompleteLattice C] [CompleteLattice A]
      {α : C →o A} {γ : A →o C}, GaloisConnection α γ → ∀ (c : C →o C) (a : A →o A),
        (soundOptimalCompleteAbstractions C A C A α γ α γ).1.programSound c a ↔
          c.lfp ≤ γ a.lfp) ∧
    (∃ (C A : Type) (_ : CompleteLattice C) (_ : CompleteLattice A)
      (α : C →o A) (γ : A →o C) (c : C →o C) (a : A →o A),
      GaloisConnection α γ ∧
      (soundOptimalCompleteAbstractions C A C A α γ α γ).1.complete c a ∧
      ¬ (∀ y, γ (a y) ≤ c (γ y)) ∧
      (soundOptimalCompleteAbstractions C A C A α γ α γ).1.programComplete c a ∧
      ¬ γ a.lfp ≤ c.lfp) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C A C' A' _ _ _ _ α γ α' γ' h h' c a
    constructor
    · intro hs y
      exact (h' _ _).mp ((hs (γ y)).trans (a.monotone (h.l_u_le y)))
    · intro hs x
      exact (h' _ _).mpr ((c.monotone (h.le_u_l x)).trans (hs (α x)))
  · intro C A _ _ α γ h c a
    exact h c.lfp a.lfp
  · let f : Prop →o Prop := OrderHom.const Prop False
    let g : Prop →o Prop := OrderHom.const Prop True
    have hf : f.lfp ≤ False := f.lfp_le le_rfl
    refine ⟨Prop, Prop, inferInstance, inferInstance, f, g, f, f, ?_, ?_, ?_, hf, ?_⟩
    · exact fun _ _ => iff_of_true bot_le le_top
    · exact fun _ => le_rfl
    · exact fun h => h True trivial
    · exact fun h => hf (h trivial)

end Cslib.AbstractInterpretation
