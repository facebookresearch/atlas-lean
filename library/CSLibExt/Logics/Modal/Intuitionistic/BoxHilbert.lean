/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Intuitionistic.Hilbert

/-!
# The box-only Hilbert system

This file defines the theorems of the box-only Hilbert system $\mathrm{CK}_\Box$: the least set of
diamond-free intuitionistic modal formulas containing the substitution instances, by
diamond-free formulas, of the theorems of intuitionistic propositional logic and of the schema
$K_\Box$, and closed under modus ponens and necessitation.

## Main definitions

* `Cslib.Modal.Intuitionistic.BoxTheorem`: the theorems of $\mathrm{CK}_\Box$.

## Main results

* `Cslib.Modal.Intuitionistic.BoxTheorem.isDiamondFree`: every theorem of $\mathrm{CK}_\Box$ lies
  in the diamond-free language.

## Conventions

* The diamond-free language $\mathcal L_\Box$ is the set of formulas `φ` with `φ.IsDiamondFree`
  inside `Formula P`, and a substitution into it is a map `σ : P → Formula P` whose values are
  diamond-free.
* Theorems of intuitionistic propositional logic are read as in `Derivable`: formulas of CSLib's
  `Cslib.Logic.PL.Proposition` over the letters `P` with `DerivableIn (ND₁ ∅)`.

Related declarations: `Cslib.Modal.Intuitionistic.Derivable`,
`Cslib.Modal.Intuitionistic.Formula.IsDiamondFree`,
`Cslib.Modal.Intuitionistic.Formula.ofProposition`.

## References

* [J. de Groot, I. Shillito and R. Clouston, *Semantical Analysis of Intuitionistic Modal Logics
  between CK and IK*][deGroot2025semanticalv3] (not read; unverified)
* [A. Das and S. Marin, *On Intuitionistic Diamonds (and Lack Thereof)* (Figure 1 (p. 284) and
  Definition 4 (p. 286), for the axiom and the rules and the notation
  $\mathrm{iK}$)][dasMarin2023diamonds] (not read; unverified)
-/

public section

namespace Cslib.Modal.Intuitionistic

open Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Formula

variable {P : Type*} [Countable P] [Infinite P] [DecidableEq P]

/-- **The box-only Hilbert system.** Let $P$ be a countably infinite set of letters and let
$\mathcal L_\Box$ be the diamond-free intuitionistic modal formulas over $P$: those built from the
letters and $\bot$ with $\wedge$, $\vee$, $\to$ and $\Box$ only. The theorems of
$\mathrm{CK}_\Box$ are the least set of formulas in $\mathcal L_\Box$ that contains

* every substitution instance of a theorem of intuitionistic propositional logic, where a
  substitution replaces each letter by a formula of $\mathcal L_\Box$ and a theorem of
  intuitionistic propositional logic is a formula built from the letters $P$ and $\bot$ with
  $\wedge$, $\vee$ and $\to$ that natural deduction derives from no hypotheses, and
* every instance $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$ of the schema $K_\Box$
  with $\varphi$ and $\psi$ in $\mathcal L_\Box$,

and that is closed under modus ponens (from $\varphi$ and $\varphi \to \psi$ infer $\psi$) and
necessitation (from a theorem $\varphi$ infer the theorem $\Box\varphi$). Every substitution and
every step of a proof stays in the diamond-free language. This is the box-only system that Das
and Marin denote $\mathrm{iK}$, not the bimodal system $\mathrm{IK}$.

Source: as defined on the repository page [The box-only Hilbert
system](https://github.com/facebookresearch/atlas-lean/blob/0f836bb3034bcbd40d2488e3fb0f88385c6dc31e/graph/roadmap/Logic/modal-logic/intuitionistic-modal-logic/ck-box-derivability.md),
which credits [J. de Groot, I. Shillito and R. Clouston, *Semantical Analysis of Intuitionistic
Modal Logics between CK and IK* (§I, first paragraph and footnote 1; arXiv:2408.00262v3, PDF
p. 1)][deGroot2025semanticalv3] (not read; unverified) and [A. Das and S. Marin, *On
Intuitionistic Diamonds (and Lack Thereof)* (Figure 1 (p. 284) and Definition 4 (p. 286), for
the axiom and the rules and the notation $\mathrm{iK}$)][dasMarin2023diamonds]
(not read; unverified). -/
inductive BoxTheorem : Formula P → Prop
  /-- A substitution instance, by diamond-free formulas, of a theorem of intuitionistic
  propositional logic. -/
  | ipl (σ : P → Formula P) (hσ : ∀ p, (σ p).IsDiamondFree) {A : Proposition P}
      (hA : DerivableIn (ND₁ (∅ : Set (Proposition P))) A) : BoxTheorem (ofProposition σ A)
  /-- The schema $K_\Box$ for diamond-free formulas. -/
  | kBox (φ ψ : Formula P) (hφ : φ.IsDiamondFree) (hψ : ψ.IsDiamondFree) :
      BoxTheorem (imp (box (imp φ ψ)) (imp (box φ) (box ψ)))
  /-- Modus ponens. -/
  | mp {φ ψ : Formula P} : BoxTheorem φ → BoxTheorem (imp φ ψ) → BoxTheorem ψ
  /-- Necessitation. -/
  | nec {φ : Formula P} : BoxTheorem φ → BoxTheorem (box φ)

omit [DecidableEq P] in
/-- A substitution instance of a propositional formula by diamond-free formulas is
diamond-free. -/
private theorem isDiamondFree_ofProposition {σ : P → Formula P}
    (hσ : ∀ p, (σ p).IsDiamondFree) (A : Proposition P) : (ofProposition σ A).IsDiamondFree := by
  induction A with
  | atom p => simpa using hσ p
  | falsum => simp only [ofProposition_falsum, IsDiamondFree]
  | and A B ihA ihB => simpa only [ofProposition_and, IsDiamondFree] using And.intro ihA ihB
  | or A B ihA ihB => simpa only [ofProposition_or, IsDiamondFree] using And.intro ihA ihB
  | imp A B ihA ihB => simpa only [ofProposition_imp, IsDiamondFree] using And.intro ihA ihB

/-- **Theorems of the box-only Hilbert system are diamond-free.** Let $P$ be a countably infinite
set of letters. Every theorem of the box-only Hilbert system $\mathrm{CK}_\Box$ over $P$ is
diamond-free: it is built from the letters and $\bot$ with $\wedge$, $\vee$, $\to$ and $\Box$
only, with no $\Diamond$ at any depth.

Source: derived here. -/
theorem BoxTheorem.isDiamondFree {φ : Formula P} (h : BoxTheorem φ) : φ.IsDiamondFree := by
  induction h with
  | ipl σ hσ _ => exact isDiamondFree_ofProposition hσ _
  | kBox φ ψ hφ hψ => exact ⟨⟨hφ, hψ⟩, hφ, hψ⟩
  | mp _ _ _ ih => exact ih.2
  | nec _ ih => exact ih

end Cslib.Modal.Intuitionistic
