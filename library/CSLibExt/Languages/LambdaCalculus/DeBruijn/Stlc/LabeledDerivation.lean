/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Syntax
public import Mathlib.Data.List.AList

/-!
# Labeled implicational derivations

The finite set `ctxHyps` forgets which of two assumptions of the same formula was used.
Instead, `LabeledDerivation` records an integer at each assumption and each discharge.
`LabeledDerivation.toTm` projects the context to its newest-first list of types. The resulting
`Tm` uses de Bruijn positions for both free and bound variables and stores no integer labels.
A free variable's position identifies its label only in the original ordered context.

Renaming a binder and its uses must preserve freshness in each affected context. The test
renaming `-4` to `7` in the empty context is one example, not a general invariance theorem.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.Stlc

open scoped CslibStlc

universe u

variable {Base : Type u}

/-- **Labeled contexts.** A finite, possibly empty list of declarations with distinct integer
labels and simple types that may repeat. The convention here is to store the newest entry first. -/
abbrev LabeledCtx (Base : Type u) := AList fun _ : ℤ => Ty Base

/-- **Extending a labeled context.** Append a declaration with fresh label $x$ and type $A$.
In newest-first storage this places the declaration at the head. -/
def LabeledCtx.snoc (Γ : LabeledCtx Base) (x : ℤ) (A : Ty Base) (fresh : x ∉ Γ) :
    LabeledCtx Base :=
  ⟨⟨x, A⟩ :: Γ.entries, List.nodupKeys_cons.mpr ⟨fresh, Γ.nodupKeys⟩⟩

/-- **Labeled implicational derivations.** A finite deduction of the formula denoted by $A$
under a labeled context $\Gamma$ is built from assumptions declared in $\Gamma$, introduction
under a fresh label and elimination with both premises in the same context. Each declaration
is available any number of times. An introduction discharges every use of its new label,
possibly none. Simple types index formulas via `Ty.toProp`.

Sources: [J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types* (Cambridge University Press,
1989, 2003 web reprint, §§2.1, 3.5, pp. 9–10, 19)][girard2003proofs] for the rules and integer
labels; [P. Wadler, *Propositions as Types* (online appendix V10, 29 November 2014, §6,
Figure 1)][wadler2014propositions] for named discharge. The ambient list and freshness condition
are conventions here. -/
inductive LabeledDerivation : LabeledCtx Base → Ty Base → Type u where
  | ass {Γ : LabeledCtx Base} {A : Ty Base} (x : ℤ) (h : Γ.lookup x = some A) :
      LabeledDerivation Γ A
  | impI {Γ : LabeledCtx Base} (x : ℤ) (A : Ty Base) {B : Ty Base} (fresh : x ∉ Γ) :
      LabeledDerivation (Γ.snoc x A fresh) B → LabeledDerivation Γ (A ⇒ B)
  | impE {Γ : LabeledCtx Base} {A B : Ty Base} :
      LabeledDerivation Γ (A ⇒ B) → LabeledDerivation Γ A → LabeledDerivation Γ B

/-- **From labeled implicational derivations to typed terms.** Use the same atoms and read
implication as the function arrow. For a finite derivation in a possibly empty list of
declarations with distinct integer labels, $F$ sends an assumption $x:A$ to the variable at
the position of $x$, even if other labels have type $A$. Introduction over a derivation $P$ of $B$
with a fresh $x:A$ appended gives $\lambda x^A.\,F(P)$ of type $A\to B$, binding all and only
uses of $x$, including the case of no uses. Elimination from $P$ of $A\to B$ and $Q$ of $A$
in the same context gives $F(P)\,F(Q)$ of type $B$. The term uses de Bruijn positions in the
newest-first list of types, not integer labels. A free position refers to a declaration of
$\Gamma$ by its place in that ordered context.

Sources: [J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types* (Cambridge University Press,
1989, 2003 web reprint, §§2.1, 3.1.1–3.1.2 and 3.5, items 1, 4, 5, pp. 9, 15, 19)][girard2003proofs]
for discharge, types, bound names and the three clauses; [P. Wadler, *Propositions as Types*
(online appendix V10, 29 November 2014, §§6–7, Figures 1 and 5)][wadler2014propositions] for the
matching proof and typing rules. The ambient list, freshness condition and de Bruijn positions
are conventions here. Journal edition: *Communications of the ACM* 58(12), 2015, pp. 75–84
(not read; unverified). -/
def LabeledDerivation.toTm : {Γ : LabeledCtx Base} → {A : Ty Base} →
    LabeledDerivation Γ A → Tm (Γ.entries.map (@Sigma.snd ℤ (fun _ => Ty Base))) A
  | Γ, _, .ass x h => .var (varOfLabel x Γ.entries h)
  | _, _, .impI _ _ _ body => .lam body.toTm
  | _, _, .impE major minor => .app major.toTm minor.toTm
where
  varOfLabel {A : Ty Base} (x : ℤ) (xs : List (Σ _ : ℤ, Ty Base))
      (h : xs.dlookup x = some A) : Var (xs.map (@Sigma.snd ℤ (fun _ => Ty Base))) A :=
    match xs with
    | [] => by cases h
    | ⟨y, B⟩ :: ys =>
      if e : x = y then by
        subst y
        rw [List.dlookup_cons_eq] at h
        cases h
        exact .zero
      else
        .succ (varOfLabel (A := A) x ys (by rwa [List.dlookup_cons_ne ys _ e] at h))

end Cslib.Languages.LambdaCalculus.Stlc
