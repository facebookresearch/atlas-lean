/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Intuitionistic.Formula
public import Cslib.Logics.Propositional.NaturalDeduction.Basic

/-!
# Hilbert derivability in CK and its axiom extensions

For a set $E$ of intuitionistic modal formulas, this file defines derivability
$\Gamma \vdash_E \varphi$ in $\mathrm{CK} \oplus E$ from a set $\Gamma$ of formulas, together with
uniform substitution, which gives the axiom instances.

## Main definitions

* `Cslib.Modal.Intuitionistic.Derivable`: the relation $\Gamma \vdash_E \varphi$.
* `Cslib.Modal.Intuitionistic.Formula.subst`: uniform substitution of formulas for letters.
* `Cslib.Modal.Intuitionistic.Formula.ofProposition`: the substitution instance of a formula of
  intuitionistic propositional logic.

## Conventions

* Formulas of intuitionistic propositional logic are CSLib's `Cslib.Logic.PL.Proposition` over
  the letters `P`, and its theorems are the formulas derivable in CSLib's natural deduction with
  no axioms and an empty context, `DerivableIn (ND₁ ∅)`.
* The context $\Gamma$ is a `Set`, possibly infinite. $\vdash_{\mathrm{CK}}$ is `Derivable ∅`, and
  the theorems of $\mathrm{CK} \oplus E$ are the formulas `φ` with `Derivable E ∅ φ`.

Related declarations: `Cslib.Modal.Derivable`, `Cslib.Modal.Deduces`,
`Cslib.Logic.PL.NaturalDeduction.Derivation`.

## References

* [J. de Groot, I. Shillito and R. Clouston, *Semantical Analysis of Intuitionistic Modal Logics
  between CK and IK*][deGroot2025semanticalv3] (not read; unverified)
-/

public section

namespace Cslib.Modal.Intuitionistic

open Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

variable {P : Type*} [Countable P] [Infinite P]

namespace Formula

/-- **Uniform substitution.** Let $\sigma$ send each letter $p \in P$ to a formula $\sigma(p)$.
The substitution instance $\varphi[\sigma]$ of a formula $\varphi$ replaces every occurrence of
every letter $p$ in $\varphi$ by $\sigma(p)$, and keeps $\bot$ and the connectives $\wedge$,
$\vee$, $\to$, $\Box$ and $\Diamond$.

Source: as defined on the repository page [Hilbert derivability in CK and its axiom
extensions](https://github.com/facebookresearch/atlas-lean/blob/442a2bb648658b79ba7127ef204998f0ed80745d/graph/roadmap/Logic/modal-logic/intuitionistic-modal-logic/ck-derivability.md),
which credits [J. de Groot, I. Shillito and R. Clouston, *Semantical Analysis of Intuitionistic
Modal Logics between CK and IK* (§I ($K_\Box$, $K_\Diamond$), Definition III.1 (the contextual
rules, including theorem-only necessitation), and §III (finitarity and the deduction theorem);
arXiv:2408.00262v3, PDF pp. 1, 3–4)][deGroot2025semanticalv3] (not read; unverified). -/
def subst (σ : P → Formula P) : Formula P → Formula P
  | .atom p => σ p
  | .bot => .bot
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | .box φ => .box (φ.subst σ)
  | .dia φ => .dia (φ.subst σ)

/-- **Substitution instance of a propositional formula.** Let $\sigma$ send each letter
$p \in P$ to a formula $\sigma(p)$ of the intuitionistic modal language, and let $A$ be a formula
of intuitionistic propositional logic over the letters $P$, built from letters and $\bot$ with
$\wedge$, $\vee$ and $\to$. The instance $A[\sigma]$ is the modal formula obtained from $A$ by
replacing every occurrence of every letter $p$ by $\sigma(p)$; $\bot$, $\wedge$, $\vee$ and $\to$
are kept.

Source: as defined on the repository page [Hilbert derivability in CK and its axiom
extensions](https://github.com/facebookresearch/atlas-lean/blob/442a2bb648658b79ba7127ef204998f0ed80745d/graph/roadmap/Logic/modal-logic/intuitionistic-modal-logic/ck-derivability.md),
which credits [J. de Groot, I. Shillito and R. Clouston, *Semantical Analysis of Intuitionistic
Modal Logics between CK and IK* (§I ($K_\Box$, $K_\Diamond$), Definition III.1 (the contextual
rules, including theorem-only necessitation), and §III (finitarity and the deduction theorem);
arXiv:2408.00262v3, PDF pp. 1, 3–4)][deGroot2025semanticalv3] (not read; unverified). -/
def ofProposition (σ : P → Formula P) : Proposition P → Formula P
  | .atom p => σ p
  | .falsum => .bot
  | .and A B => .and (ofProposition σ A) (ofProposition σ B)
  | .or A B => .or (ofProposition σ A) (ofProposition σ B)
  | .imp A B => .imp (ofProposition σ A) (ofProposition σ B)

variable (σ : P → Formula P)

/-- **Substitution in a letter.** For a map $\sigma$ from the letters $P$ to formulas and a
letter $p \in P$, the substitution instance of $p$ is $\sigma(p)$.

Source: derived here. -/
@[simp] theorem subst_atom (p : P) : (atom p).subst σ = σ p := by
  rw [subst]

/-- **Substitution in falsity.** For a map $\sigma$ from the letters $P$ to formulas, the
substitution instance of $\bot$ is $\bot$.

Source: derived here. -/
@[simp] theorem subst_bot : (bot : Formula P).subst σ = bot := by
  rw [subst]

/-- **Substitution in a conjunction.** For a map $\sigma$ from the letters $P$ to formulas and
formulas $\varphi$ and $\psi$,
$(\varphi \wedge \psi)[\sigma] = \varphi[\sigma] \wedge \psi[\sigma]$, where $\chi[\sigma]$
is the substitution instance of a formula $\chi$.

Source: derived here. -/
@[simp] theorem subst_and (φ ψ : Formula P) :
    (and φ ψ).subst σ = and (φ.subst σ) (ψ.subst σ) := by
  rw [subst]

/-- **Substitution in a disjunction.** For a map $\sigma$ from the letters $P$ to formulas and
formulas $\varphi$ and $\psi$, $(\varphi \vee \psi)[\sigma] = \varphi[\sigma] \vee \psi[\sigma]$,
where $\chi[\sigma]$ is the substitution instance of a formula $\chi$.

Source: derived here. -/
@[simp] theorem subst_or (φ ψ : Formula P) :
    (or φ ψ).subst σ = or (φ.subst σ) (ψ.subst σ) := by
  rw [subst]

/-- **Substitution in an implication.** For a map $\sigma$ from the letters $P$ to formulas and
formulas $\varphi$ and $\psi$, $(\varphi \to \psi)[\sigma] = \varphi[\sigma] \to \psi[\sigma]$,
where $\chi[\sigma]$ is the substitution instance of a formula $\chi$.

Source: derived here. -/
@[simp] theorem subst_imp (φ ψ : Formula P) :
    (imp φ ψ).subst σ = imp (φ.subst σ) (ψ.subst σ) := by
  rw [subst]

/-- **Substitution in a box.** For a map $\sigma$ from the letters $P$ to formulas and a formula
$\varphi$, $(\Box\varphi)[\sigma] = \Box(\varphi[\sigma])$, where $\chi[\sigma]$ is the
substitution instance of a formula $\chi$.

Source: derived here. -/
@[simp] theorem subst_box (φ : Formula P) : (box φ).subst σ = box (φ.subst σ) := by
  rw [subst]

/-- **Substitution in a diamond.** For a map $\sigma$ from the letters $P$ to formulas and a
formula $\varphi$, $(\Diamond\varphi)[\sigma] = \Diamond(\varphi[\sigma])$, where $\chi[\sigma]$
is the substitution instance of a formula $\chi$.

Source: derived here. -/
@[simp] theorem subst_dia (φ : Formula P) : (dia φ).subst σ = dia (φ.subst σ) := by
  rw [subst]

/-- **Instance of a propositional letter.** For a map $\sigma$ from the letters $P$ to modal
formulas and a letter $p \in P$, the substitution instance of the propositional formula $p$ is
$\sigma(p)$.

Source: derived here. -/
@[simp] theorem ofProposition_atom (p : P) : ofProposition σ (.atom p) = σ p := by
  rw [ofProposition]

/-- **Instance of propositional falsity.** For a map $\sigma$ from the letters $P$ to modal
formulas, the substitution instance of the propositional formula $\bot$ is the modal formula
$\bot$.

Source: derived here. -/
@[simp] theorem ofProposition_falsum : ofProposition σ .falsum = bot := by
  rw [ofProposition]

/-- **Instance of a propositional conjunction.** For a map $\sigma$ from the letters $P$ to
modal formulas and propositional formulas $A$ and $B$, $(A \wedge B)[\sigma] = A[\sigma] \wedge
B[\sigma]$, where $C[\sigma]$ is the substitution instance of a propositional formula $C$.

Source: derived here. -/
@[simp] theorem ofProposition_and (A B : Proposition P) :
    ofProposition σ (.and A B) = and (ofProposition σ A) (ofProposition σ B) := by
  rw [ofProposition]

/-- **Instance of a propositional disjunction.** For a map $\sigma$ from the letters $P$ to
modal formulas and propositional formulas $A$ and $B$, $(A \vee B)[\sigma] = A[\sigma] \vee
B[\sigma]$, where $C[\sigma]$ is the substitution instance of a propositional formula $C$.

Source: derived here. -/
@[simp] theorem ofProposition_or (A B : Proposition P) :
    ofProposition σ (.or A B) = or (ofProposition σ A) (ofProposition σ B) := by
  rw [ofProposition]

/-- **Instance of a propositional implication.** For a map $\sigma$ from the letters $P$ to
modal formulas and propositional formulas $A$ and $B$, $(A \to B)[\sigma] = A[\sigma] \to
B[\sigma]$, where $C[\sigma]$ is the substitution instance of a propositional formula $C$.

Source: derived here. -/
@[simp] theorem ofProposition_imp (A B : Proposition P) :
    ofProposition σ (.imp A B) = imp (ofProposition σ A) (ofProposition σ B) := by
  rw [ofProposition]

end Formula

open Formula

/-- **Hilbert derivability in CK and its axiom extensions.** Let $E$ be a set of formulas of the
intuitionistic modal language over a countably infinite set $P$ of letters. For a set $\Gamma$ of
formulas, not necessarily finite, and a formula $\varphi$, derivability $\Gamma \vdash_E \varphi$
in $\mathrm{CK} \oplus E$ is given by finite proof trees with the following leaves and rules.

* Axiom: $\Gamma \vdash_E \varphi$ if $\varphi$ is a uniform substitution instance of a theorem
  of intuitionistic propositional logic, of a member of $E$, or of one of the schemata
  $K_\Box\colon \Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$ and
  $K_\Diamond\colon \Box(\varphi \to \psi) \to (\Diamond\varphi \to \Diamond\psi)$.
* Assumption: if $\varphi \in \Gamma$, then $\Gamma \vdash_E \varphi$.
* Modus ponens: from $\Gamma \vdash_E \varphi$ and $\Gamma \vdash_E \varphi \to \psi$, infer
  $\Gamma \vdash_E \psi$.
* Necessitation: from $\varnothing \vdash_E \varphi$, infer $\Gamma \vdash_E \Box\varphi$ for any
  $\Gamma$. The premise must be a theorem, not a derivation from the context $\Gamma$.

A substitution replaces the letters by arbitrary formulas, and a theorem of intuitionistic
propositional logic is a formula built from the letters $P$ and $\bot$ with $\wedge$, $\vee$ and
$\to$ that natural deduction derives from no hypotheses. The relation $\vdash_{\mathrm{CK}}$ is
$\vdash_\varnothing$, and the theorems of $\mathrm{CK} \oplus E$ are the formulas derivable from
the empty set.

Source: as defined on the repository page [Hilbert derivability in CK and its axiom
extensions](https://github.com/facebookresearch/atlas-lean/blob/442a2bb648658b79ba7127ef204998f0ed80745d/graph/roadmap/Logic/modal-logic/intuitionistic-modal-logic/ck-derivability.md),
which credits [J. de Groot, I. Shillito and R. Clouston, *Semantical Analysis of Intuitionistic
Modal Logics between CK and IK* (§I ($K_\Box$, $K_\Diamond$), Definition III.1 (the contextual
rules, including theorem-only necessitation), and §III (finitarity and the deduction theorem);
arXiv:2408.00262v3, PDF pp. 1, 3–4)][deGroot2025semanticalv3] (not read; unverified). -/
inductive Derivable [DecidableEq P] (E : Set (Formula P)) : Set (Formula P) → Formula P → Prop
  /-- A substitution instance of a theorem of intuitionistic propositional logic. -/
  | ipl {Γ : Set (Formula P)} (σ : P → Formula P) {A : Proposition P}
      (hA : DerivableIn (ND₁ (∅ : Set (Proposition P))) A) :
      Derivable E Γ (ofProposition σ A)
  /-- A substitution instance of a member of $E$. -/
  | extra {Γ : Set (Formula P)} (σ : P → Formula P) {φ : Formula P} (hφ : φ ∈ E) :
      Derivable E Γ (φ.subst σ)
  /-- The schema $K_\Box$. -/
  | kBox {Γ : Set (Formula P)} (φ ψ : Formula P) :
      Derivable E Γ (imp (box (imp φ ψ)) (imp (box φ) (box ψ)))
  /-- The schema $K_\Diamond$. -/
  | kDia {Γ : Set (Formula P)} (φ ψ : Formula P) :
      Derivable E Γ (imp (box (imp φ ψ)) (imp (dia φ) (dia ψ)))
  /-- Assumption: every member of the context is derivable. -/
  | hyp {Γ : Set (Formula P)} {φ : Formula P} (hφ : φ ∈ Γ) : Derivable E Γ φ
  /-- Modus ponens. -/
  | mp {Γ : Set (Formula P)} {φ ψ : Formula P} :
      Derivable E Γ φ → Derivable E Γ (imp φ ψ) → Derivable E Γ ψ
  /-- Necessitation, applied to theorems only. -/
  | nec {Γ : Set (Formula P)} {φ : Formula P} : Derivable E ∅ φ → Derivable E Γ (box φ)

end Cslib.Modal.Intuitionistic
