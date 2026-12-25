/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# The infinitary commutative action logic CommACTω

`Derivable Γ A` says that the sequent `Γ ⊢ A` is derivable in the sequent calculus CommACTω.
Its formulas are built from variables, the constants `0` and `1`, the residual `⊸`, product,
join, meet and Kleene star; its antecedents are finite multisets of formulas; and its left star
rule has one premise for each natural number.

## Conventions

A comma in an antecedent is the multiset sum `+`, in which multiplicities add; `A ::ₘ Γ` is the
antecedent `Γ, A`; `Aⁿ` is `Multiset.replicate n A`; the `n` premises of the right star rule are
indexed by `Fin n`, and its conclusion's antecedent is the sum of theirs.

## References

* [S. L. Kuznetsov, *Commutative action logic* (Section 2.1, pp. 3–4)
  (not read; unverified)][kuznetsov2023commutative]
-/

namespace MathlibExt.CommutativeActionLogic

universe u

-- The formulas of CommACTω over the variables `V`: the constants `0` and `1`, the binary
-- connectives `⊸` (`imp`), product (`mul`), join and meet, and the unary Kleene star.
inductive Formula (V : Type u) : Type u where
  | var (x : V)
  | zero
  | one
  | imp (a b : Formula V)
  | mul (a b : Formula V)
  | join (a b : Formula V)
  | meet (a b : Formula V)
  | star (a : Formula V)

attribute [nolint docBlame] Formula

/-- **The infinitary calculus CommACTω.** Its formulas (`Formula V`) are built from a countable
set `V` of variables and the constants $\mathbf 0$ and $\mathbf 1$ with the binary connectives
$\multimap$ (`imp`), $\cdot$ (`mul`), $\vee$ (`join`) and $\wedge$ (`meet`) and the unary
connective ${}^*$ (`star`). A sequent $\Gamma \vdash A$ has as antecedent a finite multiset
$\Gamma$ of formulas, possibly empty, in which the number of occurrences counts and their order
does not, and as succedent a formula $A$. In the rules a comma is the union of multisets, which
adds up the numbers of occurrences, and $A^n$ is the multiset of $n$ copies of $A$.

`Derivable Γ A` holds when $\Gamma \vdash A$ is derivable in CommACTω: the derivable sequents
form the smallest set of sequents that contains every instance of the axioms $A \vdash A$,
$\Gamma, \mathbf 0 \vdash C$ and $\vdash \mathbf 1$ and is closed under the rules

* $\mathbf 1$L: from $\Gamma \vdash C$ infer $\Gamma, \mathbf 1 \vdash C$;
* $\multimap$L: from $\Pi \vdash A$ and $\Gamma, B \vdash C$ infer
  $\Gamma, \Pi, A \multimap B \vdash C$;
* $\multimap$R: from $A, \Pi \vdash B$ infer $\Pi \vdash A \multimap B$;
* $\cdot$L: from $\Gamma, A, B \vdash C$ infer $\Gamma, A \cdot B \vdash C$;
* $\cdot$R: from $\Pi \vdash A$ and $\Delta \vdash B$ infer $\Pi, \Delta \vdash A \cdot B$;
* $\vee$L: from $\Gamma, A \vdash C$ and $\Gamma, B \vdash C$ infer $\Gamma, A \vee B \vdash C$;
* $\vee$R: from $\Pi \vdash A$, and also from $\Pi \vdash B$, infer $\Pi \vdash A \vee B$;
* $\wedge$L: from $\Gamma, A \vdash C$, and also from $\Gamma, B \vdash C$, infer
  $\Gamma, A \wedge B \vdash C$;
* $\wedge$R: from $\Pi \vdash A$ and $\Pi \vdash B$ infer $\Pi \vdash A \wedge B$;
* ${}^*$L$_\omega$: from $\Gamma, A^n \vdash C$ for every $n \ge 0$ infer
  $\Gamma, A^* \vdash C$;
* ${}^*$R$_n$, for every $n \ge 0$: from $\Pi_1 \vdash A, \ldots, \Pi_n \vdash A$ infer
  $\Pi_1, \ldots, \Pi_n \vdash A^*$;
* Cut: from $\Pi \vdash A$ and $\Gamma, A \vdash C$ infer $\Gamma, \Pi \vdash C$.

A derivation may branch infinitely at ${}^*$L$_\omega$, but it has no infinite path.

Source: [S. L. Kuznetsov, *Commutative action logic* (Section 2.1, pp. 3–4)
(not read; unverified)][kuznetsov2023commutative]. -/
inductive Derivable {V : Type u} [Countable V] : Multiset (Formula V) → Formula V → Prop where
  | ax (a : Formula V) : Derivable {a} a
  | zeroL {Γ : Multiset (Formula V)} {c : Formula V} : Derivable (.zero ::ₘ Γ) c
  | oneR : Derivable 0 .one
  | oneL {Γ : Multiset (Formula V)} {c : Formula V} : Derivable Γ c → Derivable (.one ::ₘ Γ) c
  | impL {Γ P : Multiset (Formula V)} {a b c : Formula V} :
      Derivable P a → Derivable (b ::ₘ Γ) c → Derivable (.imp a b ::ₘ (Γ + P)) c
  | impR {P : Multiset (Formula V)} {a b : Formula V} :
      Derivable (a ::ₘ P) b → Derivable P (.imp a b)
  | mulL {Γ : Multiset (Formula V)} {a b c : Formula V} :
      Derivable (a ::ₘ b ::ₘ Γ) c → Derivable (.mul a b ::ₘ Γ) c
  | mulR {P Δ : Multiset (Formula V)} {a b : Formula V} :
      Derivable P a → Derivable Δ b → Derivable (P + Δ) (.mul a b)
  | joinL {Γ : Multiset (Formula V)} {a b c : Formula V} :
      Derivable (a ::ₘ Γ) c → Derivable (b ::ₘ Γ) c → Derivable (.join a b ::ₘ Γ) c
  | joinR₁ {P : Multiset (Formula V)} {a b : Formula V} :
      Derivable P a → Derivable P (.join a b)
  | joinR₂ {P : Multiset (Formula V)} {a b : Formula V} :
      Derivable P b → Derivable P (.join a b)
  | meetL₁ {Γ : Multiset (Formula V)} {a b c : Formula V} :
      Derivable (a ::ₘ Γ) c → Derivable (.meet a b ::ₘ Γ) c
  | meetL₂ {Γ : Multiset (Formula V)} {a b c : Formula V} :
      Derivable (b ::ₘ Γ) c → Derivable (.meet a b ::ₘ Γ) c
  | meetR {P : Multiset (Formula V)} {a b : Formula V} :
      Derivable P a → Derivable P b → Derivable P (.meet a b)
  | starL {Γ : Multiset (Formula V)} {a c : Formula V} :
      (∀ n : ℕ, Derivable (Γ + Multiset.replicate n a) c) → Derivable (.star a ::ₘ Γ) c
  | starR (n : ℕ) (P : Fin n → Multiset (Formula V)) {a : Formula V} :
      (∀ i, Derivable (P i) a) → Derivable (∑ i, P i) (.star a)
  | cut {Γ P : Multiset (Formula V)} {a c : Formula V} :
      Derivable P a → Derivable (a ::ₘ Γ) c → Derivable (Γ + P) c

end MathlibExt.CommutativeActionLogic
