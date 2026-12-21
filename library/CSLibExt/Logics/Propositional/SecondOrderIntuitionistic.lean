/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.QuantifiedFormula
public import Mathlib.Data.Finset.Image

/-!
# Second-order intuitionistic propositional logic

The ordinary intuitionistic rules act on finite sets of hypotheses. The rules for
propositional quantifiers enforce freshness by extending the de Bruijn scope,
and allow arbitrary formulas, including quantified ones, as instances and witnesses.

## References

- Morten Heine B. Sørensen and Paweł Urzyczyn, *Lectures on the Curry-Howard Isomorphism*,
  May 1998 lecture notes, §2.2, Definition 2.2.4 and Figure 2.1, pp. 26–27 (finite contexts and
  propositional rules), and §12.1, pp. 191–193, especially Definition 12.1.2 (quantifier rules).
-/

public section

namespace Cslib.Logic.QuantifiedPL

/-- **Second-order intuitionistic propositional logic.** `Derives Γ A` is the inductively generated
natural-deduction judgment for a conclusion `A : Formula n` and a finite set `Γ` of formulas in the
same scope. The empty context requires no assumptions, and adding an assumption uses set insertion
(order and multiplicity do not matter).

The rules are assumption, falsum elimination, and introduction and elimination for implication,
conjunction and disjunction. The two elimination branches for a disjunction add its respective
disjuncts to `Γ`. The remaining rules are:

- Universal introduction derives `∀p. P` from `P` in the extended scope with every member of `Γ`
  shifted by `Fin.succ`, so `p` is fresh for the assumptions.
- Universal elimination derives `P[p := B]` from `∀p. P`; existential introduction derives
  `∃p. P` from `P[p := B]`. The substitution is capture-avoiding and `B` is any formula in the
  original scope, including a quantified formula or the quantified formula itself (impredicativity).
- Existential elimination derives `C` from `∃p. P` and a derivation of the shifted `C` in the
  shifted context extended by `P`. The shift makes `p` fresh for both the other assumptions and `C`.

Source: Sørensen and Urzyczyn, *Lectures on the Curry-Howard Isomorphism* (May 1998 lecture notes),
§2.2, Definition 2.2.4 and Figure 2.1 (pp. 26–27) for finite contexts and propositional rules;
§12.1, Definition 12.1.2 and the preceding discussion (p. 193) for quantifier rules. -/
inductive Derives : {n : Nat} → Finset (Formula n) → Formula n → Prop where
  /-- **Assumption.** Derive a formula already in the context. -/
  | ax {n : Nat} {Γ : Finset (Formula n)} {A : Formula n} : A ∈ Γ → Derives Γ A
  /-- **Falsum elimination.** Derive any formula from falsum in the same context. -/
  | falsumE {n : Nat} {Γ : Finset (Formula n)} {A : Formula n} : Derives Γ ⊥ → Derives Γ A
  /-- **Implication introduction.** Derive an implication by discharging its antecedent. -/
  | impI {n : Nat} {Γ : Finset (Formula n)} {A B : Formula n} :
      Derives (insert A Γ) B → Derives Γ (A → B)
  /-- **Implication elimination.** Apply an implication to its antecedent in the same context. -/
  | impE {n : Nat} {Γ : Finset (Formula n)} {A B : Formula n} :
      Derives Γ (A → B) → Derives Γ A → Derives Γ B
  /-- **Conjunction introduction.** Combine derivations of both conjuncts in the same context. -/
  | andI {n : Nat} {Γ : Finset (Formula n)} {A B : Formula n} :
      Derives Γ A → Derives Γ B → Derives Γ (A ∧ B)
  /-- **Left conjunction elimination.** Derive the left conjunct in the same context. -/
  | andEL {n : Nat} {Γ : Finset (Formula n)} {A B : Formula n} :
      Derives Γ (A ∧ B) → Derives Γ A
  /-- **Right conjunction elimination.** Derive the right conjunct in the same context. -/
  | andER {n : Nat} {Γ : Finset (Formula n)} {A B : Formula n} :
      Derives Γ (A ∧ B) → Derives Γ B
  /-- **Left disjunction introduction.** Derive a disjunction from its left disjunct. -/
  | orIL {n : Nat} {Γ : Finset (Formula n)} {A B : Formula n} :
      Derives Γ A → Derives Γ (A ∨ B)
  /-- **Right disjunction introduction.** Derive a disjunction from its right disjunct. -/
  | orIR {n : Nat} {Γ : Finset (Formula n)} {A B : Formula n} :
      Derives Γ B → Derives Γ (A ∨ B)
  /-- **Disjunction elimination.** Derive the common conclusion of the two cases, each of which
  inserts only its respective disjunct into `Γ`. -/
  | orE {n : Nat} {Γ : Finset (Formula n)} {A B C : Formula n} :
      Derives Γ (A ∨ B) → Derives (insert A Γ) C → Derives (insert B Γ) C → Derives Γ C
  /-- **Universal introduction.** Generalize over the newest variable, which is absent from the
  shifted context. -/
  | allI {n : Nat} {Γ : Finset (Formula n)} {P : Formula (n + 1)} :
      Derives (Γ.image (Formula.rename Fin.succ)) P → Derives Γ (.all P)
  /-- **Universal elimination.** Instantiate with any formula `B` in the original scope. -/
  | allE {n : Nat} {Γ : Finset (Formula n)} {P : Formula (n + 1)} (B : Formula n) :
      Derives Γ (.all P) → Derives Γ (P.instantiate B)
  /-- **Existential introduction.** Introduce an existential using an instance of its body at
  any witness formula `B` in the original scope. -/
  | exI {n : Nat} {Γ : Finset (Formula n)} {P : Formula (n + 1)} (B : Formula n) :
      Derives Γ (P.instantiate B) → Derives Γ (.ex P)
  /-- **Existential elimination.** Add the existential's body to the shifted context. The shift
  keeps the newest variable from occurring free in the other hypotheses or the conclusion. -/
  | exE {n : Nat} {Γ : Finset (Formula n)} {P : Formula (n + 1)} {C : Formula n} :
      Derives Γ (.ex P) →
      Derives (insert P (Γ.image (Formula.rename Fin.succ))) (C.rename Fin.succ) → Derives Γ C

end Cslib.Logic.QuantifiedPL
