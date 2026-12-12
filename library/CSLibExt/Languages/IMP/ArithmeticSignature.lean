/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.IMP.Syntax
public import Mathlib.ModelTheory.Complexity

/-!
# First-order integer arithmetic

Cook's arithmetic has the constants `0` and `1`, the binary functions `+` and `*`, the binary
relation `<`, and logical equality. Its standard model is `Int`. Its numerical expressions are
first-order terms and its Boolean expressions are quantifier-free formulas. Mathlib's `Term.subst`
and `BoundedFormula.subst` give simultaneous, capture-avoiding substitution: use the identity
term at each variable not being replaced. Bound variables are represented separately by de Bruijn
levels, so no explicit fresh names are needed.

Cook's terms and quantifier-free guards have equivalent IMP expressions on stores of natural-number
values, viewed as integers. This is not a claim that the entire IMP expression language (in
particular truncated subtraction) is term syntax for Cook's integer language.

## References

- Stephen A. Cook, *Soundness and Completeness of an Axiom System for Program Verification*,
  SIAM Journal on Computing 7(1), 1978, pp. 70–90, §2 (signature and expressions), pp. 71–72,
  and §3 (integer interpretation and substitution), pp. 72–73.
-/

public section

namespace Cslib.IMP

open FirstOrder FirstOrder.Language

/-- **First-order integer arithmetic signature.** The language $\mathcal{N}$ has the nullary
function symbols $0$ and $1$, the binary function symbols $+$ and $\cdot$, and just one relation
symbol, the binary $<$. Equality is logical equality. Source: Stephen A. Cook, *Soundness and
Completeness of an Axiom System for Program Verification*, §2, pp. 71–72. -/
@[expose] def ArithmeticLanguage : Language where
  -- False names 0 or +, and true names 1 or *, according to arity.
  Functions
    | 0 | 2 => Bool
    | _ => Empty
  Relations
    | 2 => Unit
    | _ => Empty

namespace ArithmeticLanguage

/-- **Standard integer interpretation.** Interpret $0$, $1$, $+$, $\cdot$ and $<$ by integer
zero, one, addition, multiplication, and strict comparison, respectively. -/
instance instInt : ArithmeticLanguage.Structure Int where
  funMap {n} f xs :=
    match n with
    | 0 => bif (f : Bool) then 1 else 0
    | 1 => f.elim
    | 2 => bif (f : Bool) then xs 0 * xs 1 else xs 0 + xs 1
    | _ + 3 => f.elim
  RelMap {n} r xs :=
    match n with
    | 0 => r.elim
    | 1 => r.elim
    | 2 => xs 0 < xs 1
    | _ + 3 => r.elim

variable {α : Type*}

/-- **Zero term.** The term `0` is the application of the nullary zero symbol. -/
instance : Zero (ArithmeticLanguage.Term α) where
  zero := Constants.term (L := ArithmeticLanguage) false

/-- **One term.** The term `1` is the application of the nullary one symbol. -/
instance : One (ArithmeticLanguage.Term α) where
  one := Constants.term (L := ArithmeticLanguage) true

/-- **Sum term.** The term `t + u` applies the addition symbol to `t` and `u` in that order. -/
instance : Add (ArithmeticLanguage.Term α) where
  add := Functions.apply₂ (L := ArithmeticLanguage) false

/-- **Product term.** The term `t * u` applies the multiplication symbol to `t` and `u` in
that order. -/
instance : Mul (ArithmeticLanguage.Term α) where
  mul := Functions.apply₂ (L := ArithmeticLanguage) true

/-- **Strict order symbol.** Strict less-than is the unique binary relation symbol of
`ArithmeticLanguage`, available as `default`. -/
instance : Unique (ArithmeticLanguage.Relations 2) where
  default := ()
  uniq r := by cases r; rfl

/-- **Realization of zero.** The zero term evaluates to integer zero under every valuation. -/
@[simp] theorem realize_zero (v : α → Int) : (0 : ArithmeticLanguage.Term α).realize v = 0 := rfl

/-- **Realization of one.** The one term evaluates to integer one under every valuation. -/
@[simp] theorem realize_one (v : α → Int) : (1 : ArithmeticLanguage.Term α).realize v = 1 := rfl

/-- **Realization of a sum.** Evaluating `t + u` gives the integer sum of the values of `t`
and `u` under the same valuation. -/
@[simp] theorem realize_add (v : α → Int) (t u : ArithmeticLanguage.Term α) :
    (t + u).realize v = t.realize v + u.realize v := rfl

/-- **Realization of a product.** Evaluating `t * u` gives the integer product of the values of
`t` and `u` under the same valuation. -/
@[simp] theorem realize_mul (v : α → Int) (t u : ArithmeticLanguage.Term α) :
    (t * u).realize v = t.realize v * u.realize v := rfl

/-- **Realization of strict order.** The unique binary relation on two terms holds exactly when
under the combined integer valuation of free and bound variables the first term's value is
strictly less than the second's. -/
@[simp] theorem realize_lt {n : Nat} (v : α → Int) (xs : Fin n → Int)
    (r : ArithmeticLanguage.Relations 2) (t u : ArithmeticLanguage.Term (α ⊕ Fin n)) :
    (r.boundedFormula₂ t u).Realize v xs ↔
      t.realize (Sum.elim v xs) < u.realize (Sum.elim v xs) := Iff.rfl

/-- **IMP expressions for arithmetic terms.** For every term over the arithmetic signature with
natural-number variable identifiers, there is an IMP arithmetic expression whose value, cast
to `Int`, agrees with the term's value on the pointwise cast of every IMP state. -/
theorem exists_aexp (t : ArithmeticLanguage.Term Nat) :
    ∃ a : AExp, ∀ s : State, (a.eval s : Int) = t.realize (fun x => (s x : Int)) := by
  induction t with
  | var x => exact ⟨.var x, fun s => by rw [AExp.eval_var, Term.realize_var]⟩
  | @func n f ts ih =>
    rcases n with _ | _ | _ | n
    · cases f
      · refine ⟨.const 0, fun s => ?_⟩
        rw [AExp.eval_const]
        rfl
      · refine ⟨.const 1, fun s => ?_⟩
        rw [AExp.eval_const]
        rfl
    · exact f.elim
    · obtain ⟨a, ha⟩ := ih 0
      obtain ⟨b, hb⟩ := ih 1
      cases f
      · refine ⟨.add a b, fun s => ?_⟩
        rw [AExp.eval_add, Int.natCast_add, ha, hb]
        rfl
      · refine ⟨.mul a b, fun s => ?_⟩
        rw [AExp.eval_mul, Int.natCast_mul, ha, hb]
        rfl
    · exact f.elim

private theorem realize_unbound_term (t : ArithmeticLanguage.Term (Nat ⊕ Fin 0)) (s : State)
    (xs : Fin 0 → Int) :
    (t.relabel (Sum.elim id Fin.elim0)).realize (fun x => (s x : Int)) =
      t.realize (Sum.elim (fun x => (s x : Int)) xs) := by
  rw [Term.realize_relabel]
  congr 1
  funext x
  rcases x with x | x
  · rfl
  · exact x.elim0

/-- **IMP guards for quantifier-free arithmetic.** For every quantifier-free formula over the
arithmetic signature with natural-number variable identifiers, there is an IMP Boolean
expression that evaluates to `true` at exactly the states whose pointwise integer cast realizes
the formula in the standard integer structure. -/
theorem exists_bexp_of_isQF {φ : ArithmeticLanguage.Formula Nat} (hφ : φ.IsQF) :
    ∃ b : BExp, ∀ s : State, b.eval s = true ↔ φ.Realize (fun x => (s x : Int)) := by
  induction hφ with
  | falsum =>
    refine ⟨.truth false, fun s => ?_⟩
    rw [BExp.eval_truth]
    change (false = true) ↔ (⊥ : ArithmeticLanguage.Formula Nat).Realize (fun x => (s x : Int))
    simp only [Bool.false_eq_true, Formula.realize_bot]
  | of_isAtomic h =>
    cases h with
    | equal t u =>
      obtain ⟨a, ha⟩ := exists_aexp (t.relabel (Sum.elim id Fin.elim0))
      obtain ⟨b, hb⟩ := exists_aexp (u.relabel (Sum.elim id Fin.elim0))
      refine ⟨.eq a b, fun s => ?_⟩
      rw [Formula.Realize, BoundedFormula.realize_bdEqual,
        ← realize_unbound_term t s, ← realize_unbound_term u s, ← ha, ← hb,
        BExp.eval_eq_eq_true, Int.natCast_inj]
    | @rel n R ts =>
      rcases n with _ | _ | _ | n
      · exact R.elim
      · exact R.elim
      · obtain ⟨a, ha⟩ := exists_aexp ((ts 0).relabel (Sum.elim id Fin.elim0))
        obtain ⟨b, hb⟩ := exists_aexp ((ts 1).relabel (Sum.elim id Fin.elim0))
        refine ⟨.not (.le b a), fun s => ?_⟩
        have hlt (xs : Fin 0 → Int) : Structure.RelMap (L := ArithmeticLanguage) R
            (fun i => (ts i).realize (Sum.elim (fun x => (s x : Int)) xs)) ↔
            (ts 0).realize (Sum.elim (fun x => (s x : Int)) xs) <
              (ts 1).realize (Sum.elim (fun x => (s x : Int)) xs) := Iff.rfl
        rw [Formula.Realize, BoundedFormula.realize_rel, hlt,
          ← realize_unbound_term (ts 0) s, ← realize_unbound_term (ts 1) s, ← ha, ← hb,
          BExp.eval_not_eq_true, Bool.eq_false_iff, ne_eq, BExp.eval_le_eq_true, not_le,
          Int.ofNat_lt]
      · exact R.elim
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨a, ha⟩ := ih₁
    obtain ⟨b, hb⟩ := ih₂
    refine ⟨.not (.and a (.not b)), fun s => ?_⟩
    rw [Formula.realize_imp, ← ha, ← hb]
    simp only [BExp.eval_not_eq_true, Bool.eq_false_iff, ne_eq, BExp.eval_and_eq_true]
    tauto

end ArithmeticLanguage

end Cslib.IMP
