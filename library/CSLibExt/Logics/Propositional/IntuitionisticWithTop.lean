/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic

/-!
# Natural deduction for intuitionistic propositional logic with a truth constant

Formulas over propositional letters with a primitive truth constant $\top$, falsity $\bot$,
conjunction, disjunction and implication; sequents with finite multisets of formulas on the left;
and derivability in the sequent-style natural deduction system $\mathrm{NJ}_0$, from a sequent's
own hypotheses and from a set of formulas.

## Main definitions

* `Cslib.Logic.IntuitionisticWithTop.Formula`: the formulas $\mathcal F_0(L)$.
* `Cslib.Logic.IntuitionisticWithTop.Formula.neg`: negation $\neg\varphi$ as $\varphi \to \bot$.
* `Cslib.Logic.IntuitionisticWithTop.Sequent`: sequents $\Gamma \vdash \varphi$.
* `Cslib.Logic.IntuitionisticWithTop.Derivable`: derivability in $\mathrm{NJ}_0$.
* `Cslib.Logic.IntuitionisticWithTop.DerivableFrom`: derivability from a set of formulas.
-/

public section

namespace Cslib.Logic.IntuitionisticWithTop

/-- **Formulas of intuitionistic propositional logic with truth constant.** For a set $L$ of
propositional letters, the set $\mathcal F_0(L)$ of formulas is given inductively by
$\varphi ::= p \mid \top \mid \bot \mid \varphi \wedge \varphi \mid \varphi \vee \varphi \mid
\varphi \to \varphi$ with $p \in L$.

Source: as defined on the repository page `graph/roadmap/Logic/proof-theory/`
`bunched-implications-foundations/conservativity-over-intuitionistic-logic/`
`natural-deduction-for-intuitionistic-propositional-logic-with-top.md`, which credits
[D. Baelde, *Intuitionistic Propositional Logic* (Section 1, Definition 1.1 and Figure 1 (rules
of $\mathrm{NJ}_0$, with negation derived via $\varphi \to \bot$, pp. 1–2), and Section 4,
Definition 4.1 (derivability from a set of formulas, p. 4))][baelde2018intuitionistic]
(not read; unverified) and [P. W. O'Hearn and D. J. Pym, *The logic of bunched implications*
(Section 2, paragraph Connectives (additive signature $1, \wedge, \to, \bot, \vee$ of IL,
p. 4))][ohearn1999bi] (not read; unverified). -/
inductive Formula (L : Type*) where
  | atom (p : L) : Formula L
  | top : Formula L
  | bot : Formula L
  | and (φ ψ : Formula L) : Formula L
  | or (φ ψ : Formula L) : Formula L
  | imp (φ ψ : Formula L) : Formula L

variable {L : Type*}

/-- **Negation in intuitionistic propositional logic with truth constant.** For a formula
$\varphi \in \mathcal F_0(L)$, the negation $\neg\varphi$ abbreviates $\varphi \to \bot$.

Source: as defined on the repository page `graph/roadmap/Logic/proof-theory/`
`bunched-implications-foundations/conservativity-over-intuitionistic-logic/`
`natural-deduction-for-intuitionistic-propositional-logic-with-top.md`, which credits
[D. Baelde, *Intuitionistic Propositional Logic* (Section 1, Definition 1.1 and Figure 1 (rules
of $\mathrm{NJ}_0$, with negation derived via $\varphi \to \bot$, pp. 1–2), and Section 4,
Definition 4.1 (derivability from a set of formulas, p. 4))][baelde2018intuitionistic]
(not read; unverified) and [P. W. O'Hearn and D. J. Pym, *The logic of bunched implications*
(Section 2, paragraph Connectives (additive signature $1, \wedge, \to, \bot, \vee$ of IL,
p. 4))][ohearn1999bi] (not read; unverified). -/
@[expose] def Formula.neg (φ : Formula L) : Formula L := .imp φ .bot

/-- **Sequent.** A sequent $\Gamma \vdash \varphi$ consists of a finite multiset $\Gamma$ of
formulas in $\mathcal F_0(L)$ and a formula $\varphi \in \mathcal F_0(L)$. Multiset union is
written with a comma, as in $\Gamma, \Delta$ and $\Gamma, \varphi$.

Source: as defined on the repository page `graph/roadmap/Logic/proof-theory/`
`bunched-implications-foundations/conservativity-over-intuitionistic-logic/`
`natural-deduction-for-intuitionistic-propositional-logic-with-top.md`, which credits
[D. Baelde, *Intuitionistic Propositional Logic* (Section 1, Definition 1.1 and Figure 1 (rules
of $\mathrm{NJ}_0$, with negation derived via $\varphi \to \bot$, pp. 1–2), and Section 4,
Definition 4.1 (derivability from a set of formulas, p. 4))][baelde2018intuitionistic]
(not read; unverified) and [P. W. O'Hearn and D. J. Pym, *The logic of bunched implications*
(Section 2, paragraph Connectives (additive signature $1, \wedge, \to, \bot, \vee$ of IL,
p. 4))][ohearn1999bi] (not read; unverified). -/
structure Sequent (L : Type*) where
  /-- The hypotheses $\Gamma$, a finite multiset of formulas. -/
  ctx : Multiset (Formula L)
  /-- The conclusion $\varphi$. -/
  concl : Formula L

/-- **Derivability in $\mathrm{NJ}_0$.** The derivability relation $\Gamma \vdash_{\mathrm{NJ}_0}
\varphi$ is the least relation on sequents closed under the following rules, where
$\Gamma, \varphi$ is the multiset union of $\Gamma$ and $\{\varphi\}$:

* (ax) $\Gamma, \varphi \vdash \varphi$;
* ($\top_I$) $\Gamma \vdash \top$;
* ($\bot_E$) from $\Gamma \vdash \bot$ infer $\Gamma \vdash \varphi$;
* ($\wedge_I$) from $\Gamma \vdash \varphi_1$ and $\Gamma \vdash \varphi_2$ infer
  $\Gamma \vdash \varphi_1 \wedge \varphi_2$; ($\wedge_E$) from
  $\Gamma \vdash \varphi_1 \wedge \varphi_2$ infer $\Gamma \vdash \varphi_i$ for $i \in \{1, 2\}$;
* ($\vee_I$) from $\Gamma \vdash \varphi_i$ infer $\Gamma \vdash \varphi_1 \vee \varphi_2$ for
  $i \in \{1, 2\}$; ($\vee_E$) from $\Gamma \vdash \varphi_1 \vee \varphi_2$,
  $\Gamma, \varphi_1 \vdash \psi$ and $\Gamma, \varphi_2 \vdash \psi$ infer $\Gamma \vdash \psi$;
* ($\to_I$) from $\Gamma, \varphi \vdash \psi$ infer $\Gamma \vdash \varphi \to \psi$; ($\to_E$)
  from $\Gamma \vdash \varphi \to \psi$ and $\Gamma \vdash \varphi$ infer $\Gamma \vdash \psi$.

Source: as defined on the repository page `graph/roadmap/Logic/proof-theory/`
`bunched-implications-foundations/conservativity-over-intuitionistic-logic/`
`natural-deduction-for-intuitionistic-propositional-logic-with-top.md`, which credits
[D. Baelde, *Intuitionistic Propositional Logic* (Section 1, Definition 1.1 and Figure 1 (rules
of $\mathrm{NJ}_0$, with negation derived via $\varphi \to \bot$, pp. 1–2), and Section 4,
Definition 4.1 (derivability from a set of formulas, p. 4))][baelde2018intuitionistic]
(not read; unverified) and [P. W. O'Hearn and D. J. Pym, *The logic of bunched implications*
(Section 2, paragraph Connectives (additive signature $1, \wedge, \to, \bot, \vee$ of IL,
p. 4))][ohearn1999bi] (not read; unverified). -/
inductive Derivable : Sequent L → Prop where
  | ax (Γ : Multiset (Formula L)) (φ : Formula L) : Derivable ⟨φ ::ₘ Γ, φ⟩
  | topI (Γ : Multiset (Formula L)) : Derivable ⟨Γ, .top⟩
  | botE {Γ : Multiset (Formula L)} (φ : Formula L) : Derivable ⟨Γ, .bot⟩ → Derivable ⟨Γ, φ⟩
  | andI {Γ : Multiset (Formula L)} {φ₁ φ₂ : Formula L} :
      Derivable ⟨Γ, φ₁⟩ → Derivable ⟨Γ, φ₂⟩ → Derivable ⟨Γ, .and φ₁ φ₂⟩
  | andE₁ {Γ : Multiset (Formula L)} {φ₁ φ₂ : Formula L} :
      Derivable ⟨Γ, .and φ₁ φ₂⟩ → Derivable ⟨Γ, φ₁⟩
  | andE₂ {Γ : Multiset (Formula L)} {φ₁ φ₂ : Formula L} :
      Derivable ⟨Γ, .and φ₁ φ₂⟩ → Derivable ⟨Γ, φ₂⟩
  | orI₁ {Γ : Multiset (Formula L)} {φ₁ : Formula L} (φ₂ : Formula L) :
      Derivable ⟨Γ, φ₁⟩ → Derivable ⟨Γ, .or φ₁ φ₂⟩
  | orI₂ {Γ : Multiset (Formula L)} (φ₁ : Formula L) {φ₂ : Formula L} :
      Derivable ⟨Γ, φ₂⟩ → Derivable ⟨Γ, .or φ₁ φ₂⟩
  | orE {Γ : Multiset (Formula L)} {φ₁ φ₂ ψ : Formula L} :
      Derivable ⟨Γ, .or φ₁ φ₂⟩ → Derivable ⟨φ₁ ::ₘ Γ, ψ⟩ → Derivable ⟨φ₂ ::ₘ Γ, ψ⟩ →
        Derivable ⟨Γ, ψ⟩
  | impI {Γ : Multiset (Formula L)} {φ ψ : Formula L} :
      Derivable ⟨φ ::ₘ Γ, ψ⟩ → Derivable ⟨Γ, .imp φ ψ⟩
  | impE {Γ : Multiset (Formula L)} {φ ψ : Formula L} :
      Derivable ⟨Γ, .imp φ ψ⟩ → Derivable ⟨Γ, φ⟩ → Derivable ⟨Γ, ψ⟩

/-- **Derivability from a set of formulas.** For a possibly infinite set
$E \subseteq \mathcal F_0(L)$ and a formula $\varphi$, $E \vdash_{\mathrm{NJ}_0} \varphi$ holds
when there is a finite subset $\Gamma \subseteq E$, regarded as a multiset in which each element
of $\Gamma$ has multiplicity $1$, such that $\Gamma \vdash_{\mathrm{NJ}_0} \varphi$.

Source: as defined on the repository page `graph/roadmap/Logic/proof-theory/`
`bunched-implications-foundations/conservativity-over-intuitionistic-logic/`
`natural-deduction-for-intuitionistic-propositional-logic-with-top.md`, which credits
[D. Baelde, *Intuitionistic Propositional Logic* (Section 1, Definition 1.1 and Figure 1 (rules
of $\mathrm{NJ}_0$, with negation derived via $\varphi \to \bot$, pp. 1–2), and Section 4,
Definition 4.1 (derivability from a set of formulas, p. 4))][baelde2018intuitionistic]
(not read; unverified) and [P. W. O'Hearn and D. J. Pym, *The logic of bunched implications*
(Section 2, paragraph Connectives (additive signature $1, \wedge, \to, \bot, \vee$ of IL,
p. 4))][ohearn1999bi] (not read; unverified). -/
@[expose] def DerivableFrom (E : Set (Formula L)) (φ : Formula L) : Prop :=
  ∃ Γ : Finset (Formula L), (↑Γ : Set (Formula L)) ⊆ E ∧ Derivable ⟨Γ.val, φ⟩

end Cslib.Logic.IntuitionisticWithTop
