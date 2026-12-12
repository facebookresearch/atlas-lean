/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Reduced
public import Mathlib.Order.Antisymmetrization

/-!
# Contracting the unit graph of a grammar

**Unit cycles, not all unit rules.** Vertices are identified by two-way `UnitSteps`,
not by unrestricted derivability. With erasing rules a derivation between singleton
nonterminals can pass through a longer form. The construction below works even then:
it preserves the language, including the empty word, and contracts only the unit graph.
It does not implement an SCC algorithm or bound its running time.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, Chomsky normal
form construction, step 4, printed p. 17 (PDF p. 98),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for the component
construction on grammars without erasing rules. The extension to erasing rules and language
preservation are proved here.
-/

@[expose] public section

namespace Cslib.Language

variable {T : Type*} {g : ContextFreeGrammar T}

/-- **Unit components.** For a context-free grammar, take the quotient of its nonterminals
by reachability in both directions along chains of unit rules (possibly of length zero).

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, Chomsky normal
form construction, step 4, printed p. 17 (PDF p. 98),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
def UnitComponent (g : ContextFreeGrammar T) :=
  @Antisymmetrization g.NT (UnitSteps g) (by unfold UnitSteps; infer_instance)

/-- **Component containing a symbol.** Send a nonterminal to its class under mutual unit
reachability in its grammar.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, Chomsky normal
form construction, step 4, printed p. 17 (PDF p. 98),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
def unitComponent (g : ContextFreeGrammar T) : g.NT → UnitComponent g := Quotient.mk _

/-- **When two component names agree.** The images of two nonterminals coincide precisely
when each can reach the other by unit rules in the original grammar.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, Chomsky normal
form construction, step 4, printed p. 17 (PDF p. 98),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
theorem unitComponent_eq_iff {A B : g.NT} :
    unitComponent g A = unitComponent g B ↔ UnitSteps g A B ∧ UnitSteps g B A :=
  Quotient.eq

/-- **Grammar on unit components.** Replace the start symbol and both sides of every rule
by their component images, leaving terminal letters untouched. Discard a translated rule
exactly when its output is the singleton containing its own input as a nonterminal.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, Chomsky normal
form construction, step 4, printed p. 17 (PDF p. 98),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
noncomputable def unitComponentGrammar (g : ContextFreeGrammar T) : ContextFreeGrammar T := by
  classical
  exact {
    NT := UnitComponent g
    initial := unitComponent g g.initial
    rules := (g.rules.image (mapRule (unitComponent g))).filter fun r =>
      r.output ≠ [Symbol.nonterminal r.input] }

private theorem mem_component_rules {s : ContextFreeRule T (UnitComponent g)} :
    s ∈ (unitComponentGrammar g).rules ↔
      (∃ r ∈ g.rules, mapRule (unitComponent g) r = s) ∧
        s.output ≠ [Symbol.nonterminal s.input] := by
  classical
  change s ∈ (g.rules.image (mapRule (unitComponent g))).filter
    (fun r => r.output ≠ [Symbol.nonterminal r.input]) ↔ _
  simp only [Finset.mem_filter, Finset.mem_image]

/-- **Unit edges between components.** A unit rule connects two quotient symbols exactly
when they are distinct and some original unit rule connects representatives in that order.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, Chomsky normal
form construction, step 4, printed p. 17 (PDF p. 98),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
theorem mem_unitComponentGrammar_unit_iff {X Y : UnitComponent g} :
    (⟨X, [Symbol.nonterminal Y]⟩ : ContextFreeRule T _) ∈ (unitComponentGrammar g).rules ↔
      X ≠ Y ∧ ∃ A B : g.NT, unitComponent g A = X ∧ unitComponent g B = Y ∧
        (⟨A, [Symbol.nonterminal B]⟩ : ContextFreeRule T _) ∈ g.rules := by
  classical
  rw [mem_component_rules]
  constructor
  · rintro ⟨⟨⟨A, u⟩, hr, he⟩, hne⟩
    obtain ⟨hin, hout⟩ := ContextFreeRule.mk.inj he
    obtain ⟨s, rfl, hs⟩ := List.map_eq_singleton_iff.mp hout
    cases s with
    | terminal => cases hs
    | nonterminal B =>
      exact ⟨fun h => hne (h ▸ rfl), A, B, hin, Symbol.nonterminal.inj hs, hr⟩
  · rintro ⟨hne, A, B, rfl, rfl, hr⟩
    exact ⟨⟨_, hr, rfl⟩, fun h =>
      hne (Symbol.nonterminal.inj (List.cons.inj h).1).symm⟩

private theorem lift_component_path {X Y : UnitComponent g}
    (h : UnitSteps (unitComponentGrammar g) X Y) :
    ∀ {A B : g.NT}, unitComponent g A = X → unitComponent g B = Y → UnitSteps g A B := by
  induction h with
  | refl =>
    intro A B hA hB
    exact (unitComponent_eq_iff.mp (hA.trans hB.symm)).1
  | tail _ edge ih =>
    intro A B hA hB
    obtain ⟨_, C, D, hC, hD, hr⟩ := mem_unitComponentGrammar_unit_iff.mp edge
    exact ((ih hA hC).tail hr).trans (unitComponent_eq_iff.mp (hD.trans hB.symm)).1

/-- **Unit paths survive contraction and lift back.** One class can reach another by unit
rules in the quotient precisely when a unit path in the original grammar connects the
specified representatives. A path need not retain its length.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, Chomsky normal
form construction, step 4, printed p. 17 (PDF p. 98),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for the
component construction. The path equivalence for the specified representatives is proved here. -/
theorem unitSteps_unitComponentGrammar_iff {A B : g.NT} :
    UnitSteps (unitComponentGrammar g) (unitComponent g A) (unitComponent g B) ↔
      UnitSteps g A B := by
  refine ⟨fun h => lift_component_path h rfl rfl, fun h => ?_⟩
  induction h with
  | refl => exact .refl
  | @tail C D _ hr ih =>
    by_cases he : unitComponent g C = unitComponent g D
    · rwa [← he]
    · exact ih.tail (mem_unitComponentGrammar_unit_iff.mpr ⟨he, C, D, rfl, rfl, hr⟩)

/-- **No closed nonempty unit path.** In the component grammar there is no sequence of
one or more unit rules starting and ending at the same class.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, Chomsky normal
form construction, steps 4–5, printed p. 17 (PDF p. 98),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for grammars without
erasing rules. The general case is proved here. -/
theorem unitComponentGrammar_acyclic (X : UnitComponent g) :
    ¬ Relation.TransGen (fun A B =>
      (⟨A, [Symbol.nonterminal B]⟩ : ContextFreeRule T _) ∈ (unitComponentGrammar g).rules)
      X X := by
  intro cycle
  obtain ⟨Y, path, edge⟩ := Relation.TransGen.tail'_iff.mp cycle
  obtain ⟨hne, A, B, hA, hB, hr⟩ := mem_unitComponentGrammar_unit_iff.mp edge
  have back : UnitSteps g B A := lift_component_path path hB hA
  have same := unitComponent_eq_iff.mpr ⟨Relation.ReflTransGen.single hr, back⟩
  exact hne (hA.symm.trans (same.trans hB))

/-- **Contracting unit components preserves terminal words.** A context-free grammar and
its component grammar generate equal languages, whether or not the grammar has erasing rules.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, Chomsky normal
form construction, step 4, printed p. 17 (PDF p. 98),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for the
component construction. Language preservation without first eliminating erasing rules is proved
here. -/
theorem unitComponentGrammar_language : (unitComponentGrammar g).language = g.language := by
  classical
  apply le_antisymm
  · -- The language from a representative is independent of the representative.
    let V : UnitComponent g → Language T := Quotient.lift (languageFrom g) fun _ _ h =>
      le_antisymm (languageFrom_le_of_unitSteps h.2) (languageFrom_le_of_unitSteps h.1)
    have hV : IsValuation (unitComponentGrammar g) V := by
      intro s hs
      obtain ⟨⟨r, hr, rfl⟩, _⟩ := mem_component_rules.mp hs
      change evalForm V (r.output.map (mapSymbol (unitComponent g))) ≤ V (unitComponent g r.input)
      rw [evalForm_map]
      exact isValuation_languageFrom r hr
    exact language_le_of_valuation hV
  · -- Pull the quotient languages back. A discarded rule imposes only a reflexive inclusion.
    let V : UnitComponent g → Language T := languageFrom (unitComponentGrammar g)
    have hV : IsValuation g (V ∘ unitComponent g) := by
      intro r hr
      rw [← evalForm_map]
      let s := mapRule (unitComponent g) r
      change evalForm V s.output ≤ V s.input
      by_cases h : s.output = [Symbol.nonterminal s.input]
      · simp [h]
      · exact isValuation_languageFrom (g := unitComponentGrammar g) s
          (mem_component_rules.mpr ⟨⟨r, hr, rfl⟩, h⟩)
    exact language_le_of_valuation hV

end Cslib.Language
