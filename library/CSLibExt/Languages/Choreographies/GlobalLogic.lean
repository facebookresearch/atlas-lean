/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.Choreographies.GlobalCalculus

/-!
# The global logic for choreographies

Formulas describe a choreography of the global calculus in a given store. They have action
modalities, an eventually operator, a spatial conjunction and first-order quantifiers over
participants, channels, branch labels and expressions.

As in the calculus, a binder extends its own name space by `Option`, so α-equivalent formulas
have the same representation. Satisfaction is defined by recursion on formulas under an
assignment of values to all names, and `Satisfies` takes the assignment in which every name
denotes itself.

Satisfaction is defined for every choreography: no typing assumption is made.

## References

* [M. Carbone, D. Grohmann, T. T. Hildebrandt and H. A. López, *A Logic for Choreographies*
  (§§3.1–3.2, Tables 2 and 3)][carbone2011logic] (not read; unverified).
-/

@[expose] public section

namespace Cslib.GlobalCalculus

open Mech

universe u v

/-- The actions `ℓ` that a modality can mention, with participants named in `P`, services in
`S`, session channels in `K` and branch labels in `L`. The three forms are those of `Label`:
`A` opens a session `h` on the service `a` of `B`, `A` communicates to `B` on the session `k`,
and `A` selects the branch `l` at `B` on the session `k`.

Source: [M. Carbone et al., *A Logic for Choreographies*
(§2.2, Table 1; §3.1, Table 2)][carbone2011logic] (not read; unverified). -/
inductive Action (P S K L : Type) where
  | init (A B : P) (a : S) (h : K)
  | com (A B : P) (k : K)
  | sel (A B : P) (k : K) (l : L)

/-- Formulas of the global logic, with participants named in `P`, services in `S`, session
channels in `K`, branch labels in `L` and expressions in `X`. For a calculus with expression
syntax `E`, the first four name spaces are `ℕ` and the last is `E` at top level.

There is one existential quantifier for each kind of name: participants, the two kinds of
channel (services and sessions), branch labels, and expressions. In its body `none` is the
bound name and `some` refers outside it. A bound expression name is a placeholder for a whole
expression. Quantifying over a whole action is not a separate form: it is the disjunction, over
the three forms of action, of quantifying over their parts.

The remaining forms are conjunction `φ ∧ χ`, negation `¬φ`, the action modality `⟨ℓ⟩φ`, the
constant `end` (here `inactive`), the comparison `e₁@A = e₂@B`, the spatial conjunction `φ | χ`
and the eventually operator `◇φ`.

Source: [M. Carbone et al., *A Logic for Choreographies* (§3.1, Table 2)][carbone2011logic]
(not read; unverified). -/
inductive Formula : (P S K L : Type) → (X : Type u) → Type (u + 1) where
  | exParticipant {P S K L X} (φ : Formula (Option P) S K L X) : Formula P S K L X
  | exService {P S K L X} (φ : Formula P (Option S) K L X) : Formula P S K L X
  | exSession {P S K L X} (φ : Formula P S (Option K) L X) : Formula P S K L X
  | exBranch {P S K L X} (φ : Formula P S K (Option L) X) : Formula P S K L X
  | exExpr {P S K L X} (φ : Formula P S K L (Option X)) : Formula P S K L X
  | and {P S K L X} (φ χ : Formula P S K L X) : Formula P S K L X
  | not {P S K L X} (φ : Formula P S K L X) : Formula P S K L X
  | dia {P S K L X} (ℓ : Action P S K L) (φ : Formula P S K L X) : Formula P S K L X
  | inactive {P S K L X} : Formula P S K L X
  | eq {P S K L X} (e₁ : X) (A : P) (e₂ : X) (B : P) : Formula P S K L X
  | par {P S K L X} (φ χ : Formula P S K L X) : Formula P S K L X
  | eventually {P S K L X} (φ : Formula P S K L X) : Formula P S K L X

variable {E : Type u} {V : Type v} {P S K L : Type} {X : Type u}

/-- An assignment gives each name of a formula its value: a participant, service, session
channel or branch label of the calculus, all natural numbers, or an expression in `E`. -/
structure Assignment (E : Type u) (P S K L : Type) (X : Type u) where
  /-- The participant that a name denotes. -/
  participant : P → ℕ
  /-- The service that a name denotes. -/
  service : S → ℕ
  /-- The session channel that a name denotes. -/
  session : K → ℕ
  /-- The branch label that a name denotes. -/
  branch : L → ℕ
  /-- The expression that a name denotes. -/
  expr : X → E

/-- The assignment at top level, where every name denotes itself. -/
protected def Assignment.id (E : Type u) : Assignment E ℕ ℕ ℕ ℕ E :=
  ⟨id, id, id, id, id⟩

/-- The transition label denoted by an action under an assignment. -/
def Action.label (v : Assignment E P S K L X) : Action P S K L → Label
  | .init A B a h => .init (v.participant A) (v.participant B) (v.service a) (v.session h)
  | .com A B k => .com (v.participant A) (v.participant B) (v.session k)
  | .sel A B k l => .sel (v.participant A) (v.participant B) (v.session k) (v.branch l)

/-- Satisfaction of a formula by a configuration `(σ, C)` under an assignment. Expressions are
evaluated by the partial evaluation function `ρ` of the calculus.

* An existential formula holds if its body holds for some value of the bound name, of the kind
  that the quantifier ranges over. The other names keep their values.
* Conjunction and negation are classical.
* `⟨ℓ⟩φ` holds if some transition labelled `ℓ` leads to a configuration, with its own store,
  that satisfies `φ`.
* `end` holds if `C` is structurally congruent to inaction.
* `e₁@A = e₂@B` holds if evaluating `e₁` in the store of `A` and `e₂` in the store of `B`
  gives the same value. It fails if either evaluation has no result.
* `φ | χ` holds if `C` is structurally congruent to a parallel composition whose left component
  satisfies `φ` and whose right component satisfies `χ`, both in the store `σ`.
* `◇φ` holds if one or more transitions, with any labels, lead to a configuration that
  satisfies `φ`. The configuration `(σ, C)` itself does not count unless it is reached again.

Source: [M. Carbone et al., *A Logic for Choreographies* (§3.2, Table 3)][carbone2011logic]
(not read; unverified). -/
def Formula.Sat (ρ : Evaluation E V) {P S K L : Type} {X : Type u}
    (v : Assignment E P S K L X) (c : Config E V) : Formula P S K L X → Prop
  | .exParticipant φ => ∃ A, φ.Sat ρ { v with participant := fun n => n.elim A v.participant } c
  | .exService φ => ∃ a, φ.Sat ρ { v with service := fun n => n.elim a v.service } c
  | .exSession φ => ∃ k, φ.Sat ρ { v with session := fun n => n.elim k v.session } c
  | .exBranch φ => ∃ l, φ.Sat ρ { v with branch := fun n => n.elim l v.branch } c
  | .exExpr φ => ∃ e, φ.Sat ρ { v with expr := fun n => n.elim e v.expr } c
  | .and φ χ => φ.Sat ρ v c ∧ χ.Sat ρ v c
  | .not φ => ¬φ.Sat ρ v c
  | .dia ℓ φ => ∃ c', (lts ρ).Tr c (ℓ.label v) c' ∧ φ.Sat ρ v c'
  | .inactive => Cong c.2 .nil
  | .eq e₁ A e₂ B => ∃ w, ρ.eval (c.1 (v.participant A)) (v.expr e₁) = some w ∧
      ρ.eval (c.1 (v.participant B)) (v.expr e₂) = some w
  | .par φ χ => ∃ C₁ C₂, Cong c.2 (.par C₁ C₂) ∧ φ.Sat ρ v (c.1, C₁) ∧ χ.Sat ρ v (c.1, C₂)
  | .eventually φ => ∃ c', Relation.TransGen (lts ρ).UnlabelledTr c c' ∧ φ.Sat ρ v c'

/-- The satisfaction relation `C ⊨_σ φ` of the global logic: the choreography `C` satisfies the
formula `φ` in the store `σ`, where the participants, services, session channels, branch labels
and expressions occurring free in `φ` are those of the calculus. The clauses are those of
`Formula.Sat`. No typing assumption is made on `C`.

Source: [M. Carbone et al., *A Logic for Choreographies*
(§§3.1–3.2, Tables 2 and 3)][carbone2011logic] (not read; unverified). -/
def Satisfies (ρ : Evaluation E V) (σ : GlobalStore ℕ ℕ V) (C : Term E ℕ ℕ)
    (φ : Formula ℕ ℕ ℕ ℕ E) : Prop :=
  φ.Sat ρ (.id E) (σ, C)

end Cslib.GlobalCalculus
