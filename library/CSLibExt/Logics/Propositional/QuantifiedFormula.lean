/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.SystemF.Syntax
public import Cslib.Foundations.Logic.Operators

/-!
# Quantified propositional formulas

Both quantifiers bind a propositional variable at de Bruijn index zero.
Renaming uses the same lifting operation as scoped System F. Substitution
weakens its images under either quantifier so they do not capture the new variable.

## References

- Morten Heine B. Sørensen and Paweł Urzyczyn, *Lectures on the Curry-Howard Isomorphism*,
  May 1998 lecture notes, §12.1, pp. 191–192 (formula grammar and binding conventions).
- `CSLibExt/Languages/LambdaCalculus/SystemF/Syntax.lean`, `Ty.rename` and `Ty.subst`
  (the matching binding conventions for the arrow–universal fragment).
-/

@[expose] public section

namespace Cslib.Logic.QuantifiedPL

open Languages.LambdaCalculus.SystemF (liftRen)

/-- **Quantified propositional formulas.** `Formula n` has variables indexed by `Fin n`, falsum,
implication, conjunction, disjunction, and universal and existential quantification over
propositional variables. Each quantifier takes a body in `Formula (n + 1)` and binds index zero.
In particular `Formula 0` consists of closed formulas.

Source: Sørensen and Urzyczyn, *Lectures on the Curry-Howard Isomorphism*, §12.1, pp. 191–192
(May 1998 lecture notes). -/
inductive Formula : Nat → Type where
  /-- **Variable.** An in-scope propositional variable indexed by `Fin n`. -/
  | var {n : Nat} : Fin n → Formula n
  /-- **Falsum.** The false formula in scope `n`. -/
  | falsum {n : Nat} : Formula n
  /-- **Implication.** The first formula implies the second in the same scope. -/
  | imp {n : Nat} : Formula n → Formula n → Formula n
  /-- **Conjunction.** The conjunction of two formulas in the same scope. -/
  | and {n : Nat} : Formula n → Formula n → Formula n
  /-- **Disjunction.** The disjunction of two formulas in the same scope. -/
  | or {n : Nat} : Formula n → Formula n → Formula n
  /-- **Universal quantifier.** Bind index zero of the body, dropping one variable from scope. -/
  | all {n : Nat} : Formula (n + 1) → Formula n
  /-- **Existential quantifier.** Bind index zero of the body, dropping one variable from scope. -/
  | ex {n : Nat} : Formula (n + 1) → Formula n
  deriving DecidableEq

namespace Formula

/-- **Falsum notation.** `⊥` is the falsum formula. -/
instance instBot {n : Nat} : Bot (Formula n) := ⟨.falsum⟩

/-- **Implication notation.** The CSLib implication operator is the constructor `Formula.imp`. -/
instance instHasImp {n : Nat} : HasImp (Formula n) := ⟨.imp⟩

/-- **Conjunction notation.** The CSLib conjunction operator is the constructor `Formula.and`. -/
instance instHasAnd {n : Nat} : HasAnd (Formula n) := ⟨.and⟩

/-- **Disjunction notation.** The CSLib disjunction operator is the constructor `Formula.or`. -/
instance instHasOr {n : Nat} : HasOr (Formula n) := ⟨.or⟩

/-- **Capture-avoiding renaming.** Relabel the free variables by `ρ`, preserving all connectives
and the variables bound by either quantifier. In particular, `Fin.succ` adds an unused variable
at index zero. -/
def rename {n k : Nat} (ρ : Fin n → Fin k) : Formula n → Formula k
  | .var i => .var (ρ i)
  | .falsum => .falsum
  | .imp A B => .imp (rename ρ A) (rename ρ B)
  | .and A B => .and (rename ρ A) (rename ρ B)
  | .or A B => .or (rename ρ A) (rename ρ B)
  | .all A => .all (rename (liftRen ρ) A)
  | .ex A => .ex (rename (liftRen ρ) A)

/-- **Renaming a variable.** Relabelling the variable `i` by `ρ` gives the variable `ρ i`. -/
@[simp] theorem rename_var {n k : Nat} (ρ : Fin n → Fin k) (i : Fin n) :
    (var i).rename ρ = var (ρ i) := rfl

/-- **Renaming falsum.** Relabelling variables leaves falsum unchanged. -/
@[simp] theorem rename_falsum {n k : Nat} (ρ : Fin n → Fin k) :
    (⊥ : Formula n).rename ρ = ⊥ := rfl

/-- **Renaming an implication.** Relabel variables on both sides of the implication. -/
@[simp] theorem rename_imp {n k : Nat} (ρ : Fin n → Fin k) (A B : Formula n) :
    (A → B).rename ρ = (A.rename ρ → B.rename ρ) := rfl

/-- **Renaming a conjunction.** Relabel variables in both conjuncts. -/
@[simp] theorem rename_and {n k : Nat} (ρ : Fin n → Fin k) (A B : Formula n) :
    (A ∧ B).rename ρ = (A.rename ρ ∧ B.rename ρ) := rfl

/-- **Renaming a disjunction.** Relabel variables in both disjuncts. -/
@[simp] theorem rename_or {n k : Nat} (ρ : Fin n → Fin k) (A B : Formula n) :
    (A ∨ B).rename ρ = (A.rename ρ ∨ B.rename ρ) := rfl

/-- **Renaming under a universal quantifier.** Relabel the body using the lifted renaming, which
fixes index zero and maps each older variable `i.succ` to `(ρ i).succ`. -/
@[simp] theorem rename_all {n k : Nat} (ρ : Fin n → Fin k) (A : Formula (n + 1)) :
    (all A).rename ρ = all (A.rename (liftRen ρ)) := rfl

/-- **Renaming under an existential quantifier.** Relabel the body using the lifted renaming, which
fixes index zero and maps each older variable `i.succ` to `(ρ i).succ`. -/
@[simp] theorem rename_ex {n k : Nat} (ρ : Fin n → Fin k) (A : Formula (n + 1)) :
    (ex A).rename ρ = ex (A.rename (liftRen ρ)) := rfl

/-- **Lifting a substitution under a binder.** Send index zero to itself and apply the renaming
`Fin.succ` to `σ i` for each older variable `i.succ`. -/
def liftSub {n k : Nat} (σ : Fin n → Formula k) : Fin (n + 1) → Formula (k + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)

/-- **Lifted substitution at zero.** The newest variable stays at index zero. -/
@[simp] theorem liftSub_zero {n k : Nat} (σ : Fin n → Formula k) :
    liftSub σ 0 = .var 0 := rfl

/-- **Lifted substitution at a successor.** The image of an older variable is renamed by
`Fin.succ` to avoid capture by the binder. -/
@[simp] theorem liftSub_succ {n k : Nat} (σ : Fin n → Formula k) (i : Fin n) :
    liftSub σ i.succ = (σ i).rename Fin.succ := rfl

/-- **Capture-avoiding substitution.** Simultaneously replace each free propositional variable
`i` by the arbitrary formula `σ i`. Under a quantifier, index zero is preserved and the images of
the older variables are renamed by `Fin.succ`. -/
def subst {n k : Nat} (σ : Fin n → Formula k) : Formula n → Formula k
  | .var i => σ i
  | .falsum => .falsum
  | .imp A B => .imp (subst σ A) (subst σ B)
  | .and A B => .and (subst σ A) (subst σ B)
  | .or A B => .or (subst σ A) (subst σ B)
  | .all A => .all (subst (liftSub σ) A)
  | .ex A => .ex (subst (liftSub σ) A)

variable {n k : Nat} (σ : Fin n → Formula k)

/-- **Substituting a variable.** Substitution sends the variable `i` to `σ i`. -/
@[simp] theorem subst_var (i : Fin n) : (var i).subst σ = σ i := rfl

/-- **Substituting into falsum.** Substitution leaves falsum unchanged. -/
@[simp] theorem subst_falsum : (⊥ : Formula n).subst σ = ⊥ := rfl

/-- **Substituting into an implication.** Substitute into both sides of the implication. -/
@[simp] theorem subst_imp (A B : Formula n) :
    (A → B).subst σ = (A.subst σ → B.subst σ) := rfl

/-- **Substituting into a conjunction.** Substitute into both conjuncts. -/
@[simp] theorem subst_and (A B : Formula n) :
    (A ∧ B).subst σ = (A.subst σ ∧ B.subst σ) := rfl

/-- **Substituting into a disjunction.** Substitute into both disjuncts. -/
@[simp] theorem subst_or (A B : Formula n) :
    (A ∨ B).subst σ = (A.subst σ ∨ B.subst σ) := rfl

/-- **Substitution under a universal quantifier.** Keep the quantifier, fix its bound variable,
and rename each older variable's substitution image by `Fin.succ` in the body. -/
@[simp] theorem subst_all (A : Formula (n + 1)) :
    (all A).subst σ = all (A.subst (liftSub σ)) := rfl

/-- **Substitution under an existential quantifier.** Keep the quantifier, fix its bound variable,
and rename each older variable's substitution image by `Fin.succ` in the body. -/
@[simp] theorem subst_ex (A : Formula (n + 1)) :
    (ex A).subst σ = ex (A.subst (liftSub σ)) := rfl

/-- **Binder instantiation.** Discharge the newest variable of `A` by replacing index zero with
`B` by capture-avoiding substitution and decrementing the other free indices by one. `B` may itself
contain quantifiers. -/
def instantiate (A : Formula (n + 1)) (B : Formula n) : Formula n :=
  A.subst (Fin.cases B var)

/-- **Instantiation by simultaneous substitution.** The substitution sends index zero to `B`
and `i.succ` to the variable `i`. -/
theorem instantiate_eq_subst (A : Formula (n + 1)) (B : Formula n) :
    A.instantiate B = A.subst (Fin.cases B var) := rfl

end Formula

end Cslib.Logic.QuantifiedPL
