/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Context

/-!
# The calculus D-sub

A path `x.A` selects the sole type member of `x`. Its bounds come from a typing derivation
for `x`, not just a context lookup. In turn, subsumption uses subtyping. `Typing` and `Sub`
are the two mutually inductive judgments, before any elimination of rules.

Free names are natural numbers. In a body under `n` binders, index `0` denotes the nearest
binder and `Fin n` rules out dangling indices. Only the codomain of a function type and the
bodies of lambdas and lets introduce binders. Opening replaces the outermost index by a free
name, including in paths inside type annotations. The binder rules use cofinite quantification:
the premise holds for every name outside some finite set, which can exclude the context and
all free names of the expressions being opened.

## References

* [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments*
  (arXiv:1908.05294v1, §§2–3, Fig. 3 and the definition following it)][hu2019dsub].
-/

@[expose] public section

namespace Cslib.LambdaCalculus.LocallyNameless.Dsub

variable {n : ℕ}

/-- A variable in D-sub is a free name or a de Bruijn index into the `n` enclosing binders. -/
inductive Var (n : ℕ) where
  | fvar : ℕ → Var n
  | bvar : Fin n → Var n

/-- D-sub types under `n` binders: top, bottom, a declaration with lower and upper bounds,
a selection of the fixed label `A`, or a function whose result can refer to its argument.

Source: [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments*
(§3, Fig. 3)][hu2019dsub]. -/
inductive Ty : ℕ → Type where
  | top {n : ℕ} : Ty n
  | bot {n : ℕ} : Ty n
  | bnd {n : ℕ} : Ty n → Ty n → Ty n
  | path {n : ℕ} : Var n → Ty n
  | all {n : ℕ} : Ty n → Ty (n + 1) → Ty n

/-- D-sub terms under `n` binders. A type tag gives the member `A` a type. Applications take
just two variables, and `let' t u` binds the result of `t` only in `u`.

Source: [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments*
(§3, Fig. 3)][hu2019dsub]. -/
inductive Term : ℕ → Type where
  | var {n : ℕ} : Var n → Term n
  | tag {n : ℕ} : Ty n → Term n
  | abs {n : ℕ} : Ty n → Term (n + 1) → Term n
  | app {n : ℕ} : Var n → Var n → Term n
  | let' {n : ℕ} : Term n → Term (n + 1) → Term n

/-- Precisely the type tags and lambda abstractions are values of D-sub.

Source: [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments*
(§3, Fig. 3)][hu2019dsub]. -/
inductive Value : Term n → Prop where
  | tag (T : Ty n) : Value (.tag T)
  | abs (S : Ty n) (t : Term (n + 1)) : Value (.abs S t)

/-- Free names in the paths of a type, including those under function binders. -/
def Ty.fv : {n : ℕ} → Ty n → Finset ℕ
  | _, .top | _, .bot | _, .path (.bvar _) => ∅
  | _, .path (.fvar x) => {x}
  | _, .bnd S U | _, .all S U => S.fv ∪ U.fv

/-- Open the outermost of `n + 1` binders with `x`, keeping the `n` inner indices intact. -/
def Var.open' (x : ℕ) : Var (n + 1) → Var n
  | .fvar y => .fvar y
  | .bvar i => if h : i.val < n then .bvar ⟨i.val, h⟩ else .fvar x

/-- Open the outermost binder in a type with `x`. The index to open increases in a codomain.
With no enclosing binder there is nothing to open. -/
def Ty.open' (x : ℕ) : {n : ℕ} → Ty n → Ty n.pred
  | 0, T => T
  | _ + 1, .top => .top
  | _ + 1, .bot => .bot
  | _ + 1, .path y => .path (y.open' x)
  | _ + 1, .bnd S U => .bnd (S.open' x) (U.open' x)
  | _ + 1, .all S U => .all (S.open' x) (U.open' x)

/-- Open the outermost binder in a term with `x`, also opening its embedded types.
With no enclosing binder the term is unchanged. -/
def Term.open' (x : ℕ) : {n : ℕ} → Term n → Term n.pred
  | 0, t => t
  | _ + 1, .var y => .var (y.open' x)
  | _ + 1, .tag T => .tag (T.open' x)
  | _ + 1, .abs S t => .abs (S.open' x) (t.open' x)
  | _ + 1, .app y z => .app (y.open' x) (z.open' x)
  | _ + 1, .let' t u => .let' (t.open' x) (u.open' x)

/-- A D-sub context lists names with their types. We store extensions at the front, so
`Γ.dlookup x` looks up the most recent binding of `x`. The rules below are the raw rules:
we do not add well-formedness premises to them.

Source: [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments*
(§2, contexts; §3, Fig. 3)][hu2019dsub]. -/
abbrev Env := Context ℕ (Ty 0)

mutual

/-- `Typing Γ t T` is the yes-instance predicate of the D-sub typing problem. A variable gets
its context type, and subsumption allows any supertype. Abstraction opens the body and result
type at the same fresh name; application opens the result at the argument variable. A tag has
equal bounds. A let types its body with the new binding but keeps the result type independent
of that binding: the name used to open the body must be absent from the result's free names.

Source: [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments*
(§§2–3, Fig. 3, type assignment)][hu2019dsub]. -/
inductive Typing : Env → Term 0 → Ty 0 → Prop where
  | var {Γ : Env} {x : ℕ} {T : Ty 0} : T ∈ Γ.dlookup x → Typing Γ (.var (.fvar x)) T
  | sub {Γ : Env} {t : Term 0} {S U : Ty 0} : Typing Γ t S → Sub Γ S U → Typing Γ t U
  | allI {Γ : Env} {S : Ty 0} {t : Term 1} {U : Ty 1} (L : Finset ℕ) :
      (∀ x ∉ L, Typing (⟨x, S⟩ :: Γ) (t.open' x) (U.open' x)) →
      Typing Γ (.abs S t) (.all S U)
  | allE {Γ : Env} {x y : ℕ} {S : Ty 0} {U : Ty 1} :
      Typing Γ (.var (.fvar x)) (.all S U) → Typing Γ (.var (.fvar y)) S →
      Typing Γ (.app (.fvar x) (.fvar y)) (U.open' y)
  | typI {Γ : Env} {T : Ty 0} : Typing Γ (.tag T) (.bnd T T)
  | let' {Γ : Env} {t : Term 0} {u : Term 1} {S U : Ty 0} (L : Finset ℕ) :
      Typing Γ t S → (∀ x ∉ L ∪ U.fv, Typing (⟨x, S⟩ :: Γ) (u.open' x) U) →
      Typing Γ (.let' t u) U

/-- `Sub Γ S U` is the yes-instance predicate of the D-sub subtyping problem. It is reflexive
and transitive with top and bottom. Lower bounds and function domains are contravariant;
upper bounds and results are covariant, the latter compared under the right-hand domain.
Whenever `x` can be assigned a declaration type, its path lies between that declaration's
bounds. No comparison of the two bounds is required to form the declaration.

Source: [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments*
(§§2–3, Fig. 3, subtyping)][hu2019dsub]. -/
inductive Sub : Env → Ty 0 → Ty 0 → Prop where
  | top {Γ : Env} {T : Ty 0} : Sub Γ T .top
  | bot {Γ : Env} {T : Ty 0} : Sub Γ .bot T
  | refl {Γ : Env} {T : Ty 0} : Sub Γ T T
  | bnd {Γ : Env} {S₁ S₂ U₁ U₂ : Ty 0} :
      Sub Γ S₂ S₁ → Sub Γ U₁ U₂ → Sub Γ (.bnd S₁ U₁) (.bnd S₂ U₂)
  | all {Γ : Env} {S₁ S₂ : Ty 0} {U₁ U₂ : Ty 1} (L : Finset ℕ) :
      Sub Γ S₂ S₁ → (∀ x ∉ L, Sub (⟨x, S₂⟩ :: Γ) (U₁.open' x) (U₂.open' x)) →
      Sub Γ (.all S₁ U₁) (.all S₂ U₂)
  | sel1 {Γ : Env} {x : ℕ} {S U : Ty 0} :
      Typing Γ (.var (.fvar x)) (.bnd S U) → Sub Γ S (.path (.fvar x))
  | sel2 {Γ : Env} {x : ℕ} {S U : Ty 0} :
      Typing Γ (.var (.fvar x)) (.bnd S U) → Sub Γ (.path (.fvar x)) U
  | trans {Γ : Env} {S T U : Ty 0} : Sub Γ S T → Sub Γ T U → Sub Γ S U

end

end Cslib.LambdaCalculus.LocallyNameless.Dsub
