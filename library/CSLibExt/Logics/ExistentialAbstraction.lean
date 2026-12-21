/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.Abstraction
public import CSLibExt.Logics.CTLStarSimulation
public import CSLibExt.Logics.KripkeStructure

/-!
# Existential abstraction of Kripke structures

We use the subtype `AP` of observed atoms as the alphabet of the specification. Thus a
formula can only inspect the concrete valuation at atoms in `AP`. The transition relation
comes from `LTS.existsAbs`; the label of an abstract state comes from one representative.
Fibrewise agreement makes the choice of representative immaterial. Without agreement,
even a literal can distinguish two initial states that the abstraction identifies.
-/

@[expose] public section

namespace Cslib.KripkeStructure

open CTLStar

variable {S T Atom : Type*} (M : KripkeStructure S Atom) (AP : Set Atom)
  (h : S → T) (onto : Function.Surjective h)

/-- **Existential abstraction.** Along a surjection `h`, initial states are the images of
initial states and a step exists exactly when some representatives make that step. An atom
in `AP` is evaluated at a chosen representative of the abstract state. -/
def existsAbs : KripkeStructure T AP where
  lts := M.lts.existsAbs h
  initial := h '' M.initial
  label a p := M.label (Function.surjInv onto a) p.val

/-- **Simulation by existential abstraction.** If states with equal images agree on the
observed atoms, the graph of the surjection matches every initial state and every transition
and preserves the truth of each observed atom in both directions. -/
theorem existsAbs_simulation
    (respect : ∀ s t, h s = h t → ∀ p : AP, M.label s p.val ↔ M.label t p.val) :
    let N := M.existsAbs AP h onto
    (∀ s ∈ M.initial, h s ∈ N.initial) ∧
    M.lts.IsSimulation N.lts (fun s a => h s = a) ∧
    (∀ ⦃s a⦄, h s = a → ∀ p : AP, M.label s p.val ↔ N.label a p) := by
  refine ⟨fun s hs => ⟨s, hs, rfl⟩, M.lts.isSimulation_existsAbs h, ?_⟩
  intro s a hsa p
  exact respect s _ (hsa.trans (Function.surjInv_eq onto a).symm) p

/-- **Existential abstraction preserves ACTL*.** Suppose a surjection identifies only states
that agree on `AP`. If a universal CTL* formula over `AP` holds at all initial states of the
existential abstraction, it holds at all concrete initial states, with each atom interpreted
by its original label. Paths are infinite runs; neither seriality nor finiteness is required.

Source: [E. Clarke, O. Grumberg, S. Jha, Y. Lu and H. Veith, *Counterexample-guided
abstraction refinement* (§2, Theorem 1)][clarke2000cegar] (not read; unverified). -/
theorem existsAbs_preserves_actlStar
    (respect : ∀ s t, h s = h t → ∀ p : AP, M.label s p.val ↔ M.label t p.val)
    (φ : StateFormula AP) (hφ : φ.IsUniversal) :
    let N := M.existsAbs AP h onto
    (∀ a ∈ N.initial, StateSat N.lts N.label φ a) →
      ∀ s ∈ M.initial, StateSat M.lts (fun t p => M.label t p.val) φ s := by
  obtain ⟨init, sim, labels⟩ := M.existsAbs_simulation AP h onto respect
  intro N valid s hs
  exact (stateSat_bisimulation_and_actlStar_simulation (R := fun t a => h t = a)
    (v := fun t (p : AP) => M.label t p.val) (w := N.label) labels (s := s) rfl).2
    sim φ hφ (valid (h s) (init s hs))

/-- **Predicate abstraction.** For `n` predicates, abstract states are precisely the realised
truth vectors. If equal vectors imply agreement on `AP`, universal CTL* validity over `AP`
at all abstract initial states implies validity at all concrete initial states. -/
theorem predicateAbstraction_preserves_actlStar {n : ℕ} (P : S → Fin n → Prop)
    (respect : ∀ s t, P s = P t → ∀ p : AP, M.label s p.val ↔ M.label t p.val)
    (φ : StateFormula AP) (hφ : φ.IsUniversal) :
    let N := M.existsAbs AP (Set.rangeFactorization P) Set.rangeFactorization_surjective
    (∀ a ∈ N.initial, StateSat N.lts N.label φ a) →
      ∀ s ∈ M.initial, StateSat M.lts (fun t p => M.label t p.val) φ s :=
  M.existsAbs_preserves_actlStar AP _ Set.rangeFactorization_surjective
    (fun s t e => respect s t (congrArg Subtype.val e)) φ hφ

/-- **Failure without agreement.** Collapsing two initial states that disagree on an observed
atom to a single state makes some ACTL* literal true at every abstract initial state but not
at every concrete initial state, whichever representative supplies the abstract label. -/
theorem existsAbs_literal_counterexample {s t : S} (hs : s ∈ M.initial) (ht : t ∈ M.initial)
    (p : AP) (hpos : M.label s p.val) (hneg : ¬ M.label t p.val) :
    let N := M.existsAbs AP (fun _ => ()) (fun _ => ⟨s, rfl⟩)
    ∃ φ : StateFormula AP, (φ = .atom p ∨ φ = .not (.atom p)) ∧ φ.IsUniversal ∧
      (∀ a ∈ N.initial, StateSat N.lts N.label φ a) ∧
      ¬ ∀ u ∈ M.initial, StateSat M.lts (fun v q => M.label v q.val) φ u := by
  intro N
  by_cases hp : N.label () p
  · exact ⟨.atom p, .inl rfl, .atom p, fun _ _ => hp, fun valid => hneg (valid t ht)⟩
  · exact ⟨.not (.atom p), .inr rfl, .notAtom p, fun _ _ => hp, fun valid => valid s hs hpos⟩

end Cslib.KripkeStructure
