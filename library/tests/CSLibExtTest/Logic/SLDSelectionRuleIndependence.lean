/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logic.SLDSelectionRuleIndependence

/-!
# Independence of the selection rule in SLD resolution

The program `{p(a) ←}` and the query `p(x₀), p(x₁)`: an explicit successful SLD derivation via
the rightmost selection rule, which is not via the leftmost one, and the derivation via the
leftmost rule that independence of the selection rule then provides.
-/

namespace CSLibExtTest.Logic.SLDSelectionRuleIndependence

open Cslib.LogicProgramming.SLD

/-- The function symbols of the test language: one constant symbol. -/
def Fn : ℕ → Type
  | 0 => Unit
  | _ + 1 => Empty

/-- The relation symbols of the test language: one unary relation symbol. -/
def Rel : ℕ → Type
  | 1 => Unit
  | _ => Empty

/-- A language with one constant symbol `a` and one unary relation symbol `p`. -/
def L₁ : FirstOrder.Language := ⟨Fn, Rel⟩

/-- The constant symbol `a`. -/
def symA : L₁.Functions 0 := show Fn 0 from ()

/-- The relation symbol `p`. -/
def symP : L₁.Relations 1 := show Rel 1 from ()

/-- The constant `a`. -/
def constA : L₁.Term ℕ := .func symA Fin.elim0

/-- The atom `p(t)`. -/
def atomP (t : L₁.Term ℕ) : Atom L₁ := ⟨1, symP, fun _ ↦ t⟩

/-- The program `{p(a) ←}`. -/
def prog : Set (Clause L₁) := {(atomP constA, [])}

/-- The query `p(x₀), p(x₁)`. -/
def query : Query L₁ := [atomP (.var 0), atomP (.var 1)]

/-- The substitution `{x ↦ a}`. -/
def bindA (x : ℕ) : Substitution L₁ := fun y ↦ if y = x then constA else .var y

/-- The first step resolves the rightmost atom `p(x₁)` with the fact `p(a)`. -/
def step₁ : Step L₁ := ⟨query, ⟨1, by decide⟩, (atomP constA, []), bindA 1, [atomP (.var 0)]⟩

/-- The second step resolves the remaining atom `p(x₀)` with the fact `p(a)`. -/
def step₂ : Step L₁ := ⟨[atomP (.var 0)], ⟨0, by decide⟩, (atomP constA, []), bindA 0, []⟩

/-- The rightmost selection rule. -/
def rightmost : SelectionRule prog query := fun d _ hne ↦
  ⟨(terminal query d).length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩

/-- The leftmost selection rule. -/
def leftmost : SelectionRule prog query := fun _ _ hne ↦ ⟨0, List.length_pos_of_ne_nil hne⟩

theorem constA_relabel (ρ : ℕ → ℕ) : constA.relabel ρ = constA := by
  simp only [constA, FirstOrder.Language.Term.relabel]
  congr 1
  funext i
  exact i.elim0

theorem constA_subst (σ : Substitution L₁) : constA.subst σ = constA := by
  simp only [constA, FirstOrder.Language.Term.subst]
  congr 1
  funext i
  exact i.elim0

theorem clauseVars_fact : clauseVars ((atomP constA, []) : Clause L₁) = ∅ := by
  ext x
  simp [clauseVars, Atom.vars, queryVars, atomP, constA]

theorem isVariant_fact : IsVariant prog (atomP constA, []) :=
  ⟨_, rfl, 1, by simp [Atom.relabel, atomP, constA_relabel]⟩

theorem encodeTerm_constA : encodeTerm constA = .const (.inl ⟨0, symA⟩) := by
  simp [constA, encodeTerm]

theorem encodeAtom_atomP (t : L₁.Term ℕ) :
    encodeAtom (atomP t) = .node (.const (.inr ⟨1, symP⟩)) (encodeTerm t) := by
  simp [encodeAtom, atomP]

theorem finite_bindA (x : ℕ) : ({y | bindA x y ≠ .var y} : Set ℕ).Finite :=
  (Set.finite_singleton x).subset fun y hy ↦ by
    by_contra h
    exact hy (by simp_all [bindA])

/-- `{x ↦ a}` is a most general unifier of `p(x)` and `p(a)`. -/
theorem isMGU_bindA (x : ℕ) :
    Cslib.Unification.IsMGU (fun y ↦ encodeTerm (bindA x y))
      [(encodeAtom (atomP (.var x)), encodeAtom (atomP constA))] := by
  refine ⟨fun e he ↦ ?_, fun s hs ↦ ⟨s, funext fun y ↦ ?_⟩⟩
  · rw [List.mem_singleton] at he
    subst he
    simp [encodeAtom_atomP, encodeTerm_constA, bindA, encodeTerm]
  · have h := hs _ (List.mem_singleton_self _)
    simp only [encodeAtom_atomP, encodeTerm_constA, encodeTerm,
      Cslib.Unification.Term.subst_node, Cslib.Unification.Term.subst_const,
      Cslib.Unification.Term.subst_var, Cslib.Unification.Term.node.injEq, true_and] at h
    by_cases hy : y = x
    · subst hy
      simp [Cslib.Unification.Subst.comp, bindA, encodeTerm_constA, h]
    · simp [Cslib.Unification.Subst.comp, bindA, hy, encodeTerm]

/-- The derivation that resolves `p(x₁)` and then `p(x₀)` is successful. -/
theorem successful : Successful prog query [step₁, step₂] := by
  refine ⟨.append step₂ (.append step₁ .nil rfl ?_ ?_ (by simp)) rfl ?_ ?_ ?_, rfl⟩
  · exact ⟨isVariant_fact, by simp [step₁, clauseVars_fact], finite_bindA 1, isMGU_bindA 1, rfl⟩
  · simp [step₁, clauseVars_fact]
  · exact ⟨isVariant_fact, by simp [step₂, clauseVars_fact], finite_bindA 0, isMGU_bindA 0, rfl⟩
  · simp [step₂, clauseVars_fact]
  · simp [step₂, clauseVars_fact]

/-- The derivation selects the rightmost atom at each step. -/
example : Via prog query rightmost [step₁, step₂] := by
  rintro ⟨_ | _ | i, hi⟩ hp hne
  · rfl
  · rfl
  · simp only [List.length_cons, List.length_nil] at hi
    omega

/-- The derivation is not via the leftmost selection rule: its first step selects `p(x₁)`. -/
example : ¬ Via prog query leftmost [step₁, step₂] := by
  intro h
  have := h ⟨0, by decide⟩ .nil (by simp [terminal, query])
  simp [leftmost, step₁] at this

/-- Its computed answer binds both query variables to `a`. -/
example (x : ↑(queryVars query)) : computedAnswer query [step₁, step₂] x = constA := by
  obtain ⟨x, hx⟩ := x
  have hx' : x = 0 ∨ x = 1 := by simpa [queryVars, query, Atom.vars, atomP] using hx
  rcases hx' with rfl | rfl
  · rfl
  · exact constA_subst _

/-- Independence of the selection rule gives a successful derivation via the leftmost rule, with
two steps and the same computed answer. -/
example : ∃ d : List (Step L₁), Successful prog query d ∧ Via prog query leftmost d ∧
    d.length = 2 ∧ computedAnswer query d = computedAnswer query [step₁, step₂] :=
  exists_successful_via_selectionRule L₁ prog query [step₁, step₂] successful leftmost

end CSLibExtTest.Logic.SLDSelectionRuleIndependence
