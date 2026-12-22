/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.UnaryNegationFragment

/-!
# Extensions of the unary-negation fragment

`MathlibExt.ModelTheory.UnaryNegationFragment` gives the unary-negation fragment UNFO and its
monadic fixed-point extension UNFP, as the raw syntax `UnaryNegation.Formula` cut down by
`Formula.WellFormed`. This module gives the three extensions of those logics that the source
shows to be undecidable.

* `UnaryNegation.Formula.WellFormedNeq` is UNFO with inequalities, written there
  `UNFO`<sup>`≠`</sup>: negation is allowed on an equality between two free variables, whatever
  they are, and otherwise the unary-negation restriction stands.
* `UnaryNegation.Formula.WellFormedNegAtom` is UNFO with negated relational atoms, written there
  `UNFO`<sup>`¬`</sup>.
* `UnaryNegation.NonMonadic` is the syntax of UNFP with fixed-point operators of arbitrary arity,
  with `NonMonadic.freeVars`, `NonMonadic.HasPolarity`, `NonMonadic.WellFormed` and
  `NonMonadic.Realize`. Arity one corresponds to the monadic case.

The source states the undecidability of the first two through conservative reduction classes,
which `CSLibExt.Logics.FirstOrder.ConservativeReduction` defines, since the computability of the
reduction needs that library's fixed coding of sentences. The undecidability theorems themselves
(the source's Theorems 7.1 and 7.2) are not stated here.

## References

* [B. ten Cate and L. Segoufin, *Unary negation* (§7.3)][tencate2013unary]
-/

@[expose] public section

open FirstOrder

namespace UnaryNegation

variable {L : Language}

namespace Formula

/-- **UNFO with inequalities**, the source's `UNFO`<sup>`≠`</sup>. Like `WellFormed false`, except
that a negation whose body is an equality is allowed however many free variables it has, so that
`x ≠ y` is a formula. Negation elsewhere still sees at most one free variable, and the unary
predicates and the fixed point of `WellFormed` are excluded, as they are from UNFO.

Source: [B. ten Cate and L. Segoufin, *Unary negation* (Logical Methods in Computer Science
9(3), paper 25, 2013, §7.3, p. 43)][tencate2013unary], with the grammar of UNFO in §2.1,
p. 3. -/
def WellFormedNeq : {p n : ℕ} → Formula L p n → Prop
  | _, _, .rel .. => True
  | _, _, .equal .. => True
  | _, _, .pred .. => False
  | _, _, .conj φ ψ => φ.WellFormedNeq ∧ ψ.WellFormedNeq
  | _, _, .disj φ ψ => φ.WellFormedNeq ∧ ψ.WellFormedNeq
  | _, _, .ex φ => φ.WellFormedNeq
  | _, _, .neg (.equal _ _) => True
  | _, _, .neg φ => φ.freeVars.Subsingleton ∧ φ.WellFormedNeq
  | _, _, .lfp .. => False

/-- **UNFO with negated relational atoms**, the source's `UNFO`<sup>`¬`</sup>. Like
`WellFormed false`, except that a negation whose body is a relational atom is allowed however
many free variables it has, so that `¬R(x̄)` is a formula.

Source: [B. ten Cate and L. Segoufin, *Unary negation* (Logical Methods in Computer Science
9(3), paper 25, 2013, §7.3, p. 43)][tencate2013unary], with the grammar of UNFO in §2.1,
p. 3. -/
def WellFormedNegAtom : {p n : ℕ} → Formula L p n → Prop
  | _, _, .rel .. => True
  | _, _, .equal .. => True
  | _, _, .pred .. => False
  | _, _, .conj φ ψ => φ.WellFormedNegAtom ∧ ψ.WellFormedNegAtom
  | _, _, .disj φ ψ => φ.WellFormedNegAtom ∧ ψ.WellFormedNegAtom
  | _, _, .ex φ => φ.WellFormedNegAtom
  | _, _, .neg (.rel _ _) => True
  | _, _, .neg φ => φ.freeVars.Subsingleton ∧ φ.WellFormedNegAtom
  | _, _, .lfp .. => False

end Formula

/-- Raw syntax for the **non-monadic fixed-point extension** of UNFP. The predicate variables now
carry arities, given by `ar : Fin p → ℕ`, and the fixed-point operator
`[LFP_{X,x̄} φ](ȳ)` binds a predicate of any arity `k` together with the `k` element variables of
its body. Everything else is the syntax of `UnaryNegation.Formula`.

Source: [B. ten Cate and L. Segoufin, *Unary negation* (Logical Methods in Computer Science
9(3), paper 25, 2013, §7.3, p. 44, the paragraph before Theorem 7.2)][tencate2013unary], with
the monadic syntax in §2.1, pp. 3-4. -/
inductive NonMonadic (L : Language) : {p : ℕ} → (Fin p → ℕ) → ℕ → Type _
  | rel {p : ℕ} {ar : Fin p → ℕ} {n k : ℕ} (r : L.Relations k) (xs : Fin k → Fin n) :
      NonMonadic L ar n
  | equal {p : ℕ} {ar : Fin p → ℕ} {n : ℕ} (x y : Fin n) : NonMonadic L ar n
  | pred {p : ℕ} {ar : Fin p → ℕ} {n : ℕ} (j : Fin p) (xs : Fin (ar j) → Fin n) :
      NonMonadic L ar n
  | conj {p : ℕ} {ar : Fin p → ℕ} {n : ℕ} (φ ψ : NonMonadic L ar n) : NonMonadic L ar n
  | disj {p : ℕ} {ar : Fin p → ℕ} {n : ℕ} (φ ψ : NonMonadic L ar n) : NonMonadic L ar n
  | ex {p : ℕ} {ar : Fin p → ℕ} {n : ℕ} (φ : NonMonadic L ar (n + 1)) : NonMonadic L ar n
  | neg {p : ℕ} {ar : Fin p → ℕ} {n : ℕ} (φ : NonMonadic L ar n) : NonMonadic L ar n
  | lfp {p : ℕ} {ar : Fin p → ℕ} {n k : ℕ}
      (φ : NonMonadic L (Fin.snoc ar k : Fin (p + 1) → ℕ) k) (ys : Fin k → Fin n) :
      NonMonadic L ar n

namespace NonMonadic

/-- The free element variables, omitting variables introduced by either binder. Introduced here,
for the non-monadic syntax. -/
def freeVars : {p : ℕ} → {ar : Fin p → ℕ} → {n : ℕ} → NonMonadic L ar n → Set (Fin n)
  | _, _, _, .rel _ xs => Set.range xs
  | _, _, _, .equal x y => {x, y}
  | _, _, _, .pred _ xs => Set.range xs
  | _, _, _, .conj φ ψ => φ.freeVars ∪ ψ.freeVars
  | _, _, _, .disj φ ψ => φ.freeVars ∪ ψ.freeVars
  | _, _, _, .ex φ => Fin.castSucc ⁻¹' φ.freeVars
  | _, _, _, .neg φ => φ.freeVars
  | _, _, _, .lfp _ ys => Set.range ys

/-- Every occurrence of predicate `j` has the given polarity (`true` for positive). Introduced
here, for the non-monadic syntax. -/
def HasPolarity : {p : ℕ} → {ar : Fin p → ℕ} → {n : ℕ} →
    NonMonadic L ar n → Fin p → Bool → Prop
  | _, _, _, .rel .., _, _ => True
  | _, _, _, .equal .., _, _ => True
  | _, _, _, .pred k _, j, s => k = j → s = true
  | _, _, _, .conj φ ψ, j, s => φ.HasPolarity j s ∧ ψ.HasPolarity j s
  | _, _, _, .disj φ ψ, j, s => φ.HasPolarity j s ∧ ψ.HasPolarity j s
  | _, _, _, .ex φ, j, s => φ.HasPolarity j s
  | _, _, _, .neg φ, j, s => φ.HasPolarity j (!s)
  | _, _, _, .lfp φ _, j, s => φ.HasPolarity j.castSucc s

/-- The formulas of the non-monadic fixed-point extension of UNFP: every negation sees at most
one free element variable, and every bound predicate occurs positively in its fixed-point body.
Unlike `Formula.WellFormed`, the bound predicate may have any arity.

Source: [B. ten Cate and L. Segoufin, *Unary negation* (Logical Methods in Computer Science
9(3), paper 25, 2013, §7.3, p. 44, the paragraph before Theorem 7.2)][tencate2013unary], with
the monadic conditions in §2.1, pp. 3-4. -/
def WellFormed : {p : ℕ} → {ar : Fin p → ℕ} → {n : ℕ} → NonMonadic L ar n → Prop
  | _, _, _, .rel .. => True
  | _, _, _, .equal .. => True
  | _, _, _, .pred .. => True
  | _, _, _, .conj φ ψ => φ.WellFormed ∧ ψ.WellFormed
  | _, _, _, .disj φ ψ => φ.WellFormed ∧ ψ.WellFormed
  | _, _, _, .ex φ => φ.WellFormed
  | _, _, _, .neg φ => φ.freeVars.Subsingleton ∧ φ.WellFormed
  | p, _, _, .lfp φ _ => φ.WellFormed ∧ φ.HasPolarity (Fin.last p) true

variable {M : Type*} [L.Structure M]

/-- Realization under assignments of a set of tuples to each predicate variable and of elements
to the element variables. The fixed-point clause is the intersection of all pre-fixed sets of
tuples, as in the monadic case.

Source: [B. ten Cate and L. Segoufin, *Unary negation* (Logical Methods in Computer Science
9(3), paper 25, 2013, §2.1, p. 4)][tencate2013unary], for the least fixed point as the
intersection of the pre-fixed sets; the arity is generalized here. -/
def Realize : {p : ℕ} → {ar : Fin p → ℕ} → {n : ℕ} → NonMonadic L ar n →
    ((j : Fin p) → Set (Fin (ar j) → M)) → (Fin n → M) → Prop
  | _, _, _, .rel r xs, _, v => Language.Structure.RelMap r (v ∘ xs)
  | _, _, _, .equal x y, _, v => v x = v y
  | _, _, _, .pred j xs, ρ, v => (v ∘ xs) ∈ ρ j
  | _, _, _, .conj φ ψ, ρ, v => φ.Realize ρ v ∧ ψ.Realize ρ v
  | _, _, _, .disj φ ψ, ρ, v => φ.Realize ρ v ∨ ψ.Realize ρ v
  | _, _, _, .ex φ, ρ, v => ∃ a : M, φ.Realize ρ (Fin.snoc v a)
  | _, _, _, .neg φ, ρ, v => ¬ φ.Realize ρ v
  | p, ar, _, .lfp (k := k) φ ys, ρ, v =>
    ∀ S : Set (Fin k → M),
      (∀ u : Fin k → M,
        φ.Realize (fun j : Fin (p + 1) =>
          Fin.lastCases (motive := fun j => Set (Fin ((Fin.snoc ar k : Fin (p + 1) → ℕ) j) → M))
            (by simpa using S) (fun i => by simpa using ρ i) j) u → u ∈ S) →
        (v ∘ ys) ∈ S

end NonMonadic

end UnaryNegation
