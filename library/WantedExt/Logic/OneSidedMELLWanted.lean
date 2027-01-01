/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

public section

namespace WantedExt.Logic.OneSidedMELLWanted

universe u

/-- **Propositional MELL formulas.** Over an atom set $X$, formulas are freely generated
by the literals $a$ and $a^\perp$ for $a\in X$, the constants $1$ and $\bot$, the binary
connectives $\otimes$ and $\mathbin{⅋}$, and the unary connectives $!$ and $?$. -/
inductive Formula (Atom : Type u) where
  /-- **Positive literal.** An atom $a$ gives the literal $a$. -/
  | pos (a : Atom)
  /-- **Negative literal.** An atom $a$ gives the literal $a^\perp$. -/
  | neg (a : Atom)
  /-- **Tensor unit.** The constant $1$ is a formula. -/
  | one
  /-- **Par unit.** The constant $\bot$ is a formula. -/
  | bottom
  /-- **Tensor.** From $A$ and $B$ form $A\otimes B$. -/
  | tensor (A B : Formula Atom)
  /-- **Par.** From $A$ and $B$ form $A\mathbin{⅋}B$. -/
  | parr (A B : Formula Atom)
  /-- **Of course.** From $A$ form $!A$. -/
  | ofCourse (A : Formula Atom)
  /-- **Why not.** From $A$ form $?A$. -/
  | whyNot (A : Formula Atom)

/-- **Finite one-sided proof trees.** Given an operation $n$ on formulas, a tree with
end sequent $\vdash\Gamma$ is built from the leaves $\vdash A,n(A)$ and $\vdash 1$
by the multiplicative and exponential rules below. In the mode permitting cut, a cut
may also join premises on $A$ and $n(A)$. Each context is a finite multiset. -/
inductive Derivation {Atom : Type u} (n : Formula Atom → Formula Atom) :
    Bool → Multiset (Formula Atom) → Type u where
  /-- **Identity.** For every formula $A$, $\vdash A,n(A)$ is a leaf. -/
  | identity {c : Bool} (A : Formula Atom) :
      Derivation n c (Multiset.cons A {n A})
  /-- **Unit.** The sequent $\vdash 1$ is a leaf. -/
  | unit {c : Bool} : Derivation n c {Formula.one}
  /-- **Par introduction.** From $\vdash\Gamma,A,B$ infer $\vdash\Gamma,A\mathbin{⅋}B$. -/
  | parRule {c : Bool} {Γ : Multiset (Formula Atom)} {A B : Formula Atom} :
      Derivation n c (Γ + {A} + {B}) →
      Derivation n c (Γ + {Formula.parr A B})
  /-- **Tensor introduction.** From $\vdash\Gamma,A$ and $\vdash\Delta,B$
  infer $\vdash\Gamma,\Delta,A\otimes B$. -/
  | tensorRule {c : Bool} {Γ Δ : Multiset (Formula Atom)} {A B : Formula Atom} :
      Derivation n c (Γ + {A}) → Derivation n c (Δ + {B}) →
      Derivation n c (Γ + Δ + {Formula.tensor A B})
  /-- **Bottom introduction.** From $\vdash\Gamma$ infer $\vdash\Gamma,\bot$. -/
  | bottomRule {c : Bool} {Γ : Multiset (Formula Atom)} :
      Derivation n c Γ → Derivation n c (Γ + {Formula.bottom})
  /-- **Cut.** When cut is permitted, from $\vdash\Gamma,A$ and $\vdash\Delta,n(A)$
  infer $\vdash\Gamma,\Delta$. -/
  | cut {Γ Δ : Multiset (Formula Atom)} {A : Formula Atom} :
      Derivation n true (Γ + {A}) → Derivation n true (Δ + {n A}) →
      Derivation n true (Γ + Δ)
  /-- **Dereliction.** From $\vdash\Gamma,A$ infer $\vdash\Gamma,?A$. -/
  | dereliction {c : Bool} {Γ : Multiset (Formula Atom)} {A : Formula Atom} :
      Derivation n c (Γ + {A}) → Derivation n c (Γ + {Formula.whyNot A})
  /-- **Weakening.** From $\vdash\Gamma$ infer $\vdash\Gamma,?A$ for any $A$. -/
  | weakening {c : Bool} {Γ : Multiset (Formula Atom)} {A : Formula Atom} :
      Derivation n c Γ → Derivation n c (Γ + {Formula.whyNot A})
  /-- **Contraction.** From $\vdash\Gamma,?A,?A$ infer $\vdash\Gamma,?A$. -/
  | contraction {c : Bool} {Γ : Multiset (Formula Atom)} {A : Formula Atom} :
      Derivation n c (Γ + {Formula.whyNot A} + {Formula.whyNot A}) →
      Derivation n c (Γ + {Formula.whyNot A})
  /-- **Promotion.** From $\vdash ?\Gamma,A$ infer $\vdash ?\Gamma,!A$, where
  $?\Gamma$ prefixes every occurrence in $\Gamma$ with $?$. -/
  | promotion {c : Bool} {Γ : Multiset (Formula Atom)} {A : Formula Atom} :
      Derivation n c (Multiset.map Formula.whyNot Γ + {A}) →
      Derivation n c (Multiset.map Formula.whyNot Γ + {Formula.ofCourse A})

/-- **One-sided sequent calculus for propositional MELL.** For any atom set, linear
negation $n$ exchanges $a$ with $a^\perp$ and $1$ with $\bot$. It exchanges tensor
with par and of course with why not, applying $n$ to each immediate subformula.
A sequent $\vdash\Gamma$ is derivable exactly when it has a finite proof tree using
this negation; it is cut-free derivable exactly when it has such a tree without cut.

Source: R. Lazić and S. Schmitz, “Nonelementary Complexities for Branching VASS,
MELL, and Extensions”, ACM Transactions on Computational Logic 16(3), article 20
(2015), §§2.1.1, 2.1.2, and 2.2. -/
def_wanted oneSidedSequentCalculus (Atom : Type u) :
    { C : (Formula Atom → Formula Atom) × (Bool → Multiset (Formula Atom) → Prop) //
      let n := C.1
      let D := C.2
      (∀ a : Atom, n (.pos a) = .neg a ∧ n (.neg a) = .pos a) ∧
      n .one = .bottom ∧ n .bottom = .one ∧
      (∀ A B : Formula Atom,
        n (.tensor A B) = .parr (n A) (n B) ∧
        n (.parr A B) = .tensor (n A) (n B)) ∧
      (∀ A : Formula Atom,
        n (.ofCourse A) = .whyNot (n A) ∧
        n (.whyNot A) = .ofCourse (n A)) ∧
      (∀ (c : Bool) (Γ : Multiset (Formula Atom)),
        D c Γ ↔ Nonempty (Derivation n c Γ)) }

end WantedExt.Logic.OneSidedMELLWanted
