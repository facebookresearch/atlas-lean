/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.LambdaCalculus.FOmega.TermBinding
import CSLibExt.Languages.LambdaCalculus.FOmega.Syntax
import CSLibExt.Languages.LambdaCalculus.FOmega.Terms

/-!
# Tests for the binding laws of scoped Fω terms

Statement pins for every law of `FOmega.TermBinding`, each restating the law with its binders and
closed by the law itself, followed by closed computations that exercise renaming, substitution and
type substitution on concrete terms by evaluation alone.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.FOmega.TermBindingTests

/-! ### Statement pins -/

-- Lifting commutes with composition.
example : ∀ {Δ Ε Ζ : List Kind} {μ : Kind} (σ : Ty.Sub Δ Ε) (τ : Ty.Sub Ε Ζ) {ν}
    (x : KVar (μ :: Δ) ν),
    (Ty.liftSub σ x).subst (Ty.liftSub τ) = Ty.liftSub (fun {_} y => (σ y).subst τ) x :=
  @Ty.liftSub_comp

-- Type substitution is extensional.
example : ∀ {Δ Ε : List Kind} {m : Nat} {σ τ : Ty.Sub Δ Ε},
    (∀ {ν} (x : KVar Δ ν), σ x = τ x) → ∀ (t : Tm Δ m), t.tySubst σ = t.tySubst τ :=
  @Tm.tySubst_congr

-- Type substitutions compose.
example : ∀ {Δ Ε Ζ : List Kind} {m : Nat} (σ : Ty.Sub Δ Ε) (τ : Ty.Sub Ε Ζ) (t : Tm Δ m),
    (t.tySubst σ).tySubst τ = t.tySubst (fun {_} x => (σ x).subst τ) :=
  @Tm.tySubst_tySubst

-- The identity type substitution.
example : ∀ {Δ : List Kind} {m : Nat} (t : Tm Δ m), t.tySubst Ty.var = t :=
  @Tm.tySubst_id

-- Type instantiation cancels kind weakening.
example : ∀ {Δ : List Kind} {m : Nat} {κ : Kind} (t : Tm Δ m) (A : Ty Δ κ),
    (t.tyRename KVar.succ).tySubst (Ty.single A) = t :=
  @Tm.tyRename_succ_tySubst_single

-- Kind weakening commutes with type substitution.
example : ∀ {Δ Ε : List Kind} {m : Nat} {μ : Kind} (σ : Ty.Sub Δ Ε) (t : Tm Δ m),
    (t.tyRename (KVar.succ (μ := μ))).tySubst (Ty.liftSub σ) =
      (t.tySubst σ).tyRename KVar.succ :=
  @Tm.tyRename_succ_tySubst_liftSub

-- Type substitution commutes with term renaming.
example : ∀ {Δ Ε : List Kind} {m k : Nat} (σ : Ty.Sub Δ Ε) (ρ : Fin m → Fin k) (t : Tm Δ m),
    (t.rename ρ).tySubst σ = (t.tySubst σ).rename ρ :=
  @Tm.tySubst_rename

-- Term renamings compose.
example : ∀ {Δ : List Kind} {m k l : Nat} (ρ : Fin m → Fin k) (τ : Fin k → Fin l)
    (t : Tm Δ m), (t.rename ρ).rename τ = t.rename (fun i => τ (ρ i)) :=
  @Tm.rename_rename

-- Term substitution after renaming.
example : ∀ {Δ : List Kind} {m k l : Nat} (ρ : Fin m → Fin k) (σ : Fin k → Tm Δ l)
    (t : Tm Δ m), (t.rename ρ).subst σ = t.subst (fun i => σ (ρ i)) :=
  @Tm.subst_rename

-- Term renaming after substitution.
example : ∀ {Δ : List Kind} {m k l : Nat} (σ : Fin m → Tm Δ k) (ρ : Fin k → Fin l)
    (t : Tm Δ m), (t.subst σ).rename ρ = t.subst (fun i => (σ i).rename ρ) :=
  @Tm.rename_subst

-- Type substitution distributes over term substitution.
example : ∀ {Δ Ε : List Kind} {m k : Nat} (σ : Fin m → Tm Δ k) (θ : Ty.Sub Δ Ε)
    (t : Tm Δ m),
    (t.subst σ).tySubst θ = (t.tySubst θ).subst (fun i => (σ i).tySubst θ) :=
  @Tm.tySubst_subst

-- Term substitutions compose.
example : ∀ {Δ : List Kind} {m k l : Nat} (σ : Fin m → Tm Δ k) (τ : Fin k → Tm Δ l)
    (t : Tm Δ m), (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ) :=
  @Tm.subst_subst

-- The identity term substitution.
example : ∀ {Δ : List Kind} {m : Nat} (t : Tm Δ m), t.subst Tm.var = t :=
  @Tm.subst_id

-- Term instantiation cancels term weakening.
example : ∀ {Δ : List Kind} {m : Nat} (t a : Tm Δ m), (t.rename Fin.succ).instantiate a = t :=
  @Tm.instantiate_rename_succ

/-! ### Closed computations -/

-- Two successive renamings of a two-variable application, computed.
example :
    ((Tm.app (.var 0) (.var 1) : Tm [] 2).rename Fin.succ).rename Fin.succ =
      (Tm.app (.var 0) (.var 1) : Tm [] 2).rename (fun i => i.succ.succ) :=
  rfl

-- The identity type substitution on a type abstraction, computed.
example :
    (Tm.tabs (κ := .star) (.var 0) : Tm [] 1).tySubst Ty.var = .tabs (κ := .star) (.var 0) :=
  rfl

-- The identity term substitution on a lambda over two variables, computed.
example :
    (Tm.lam (.var .zero) (.app (.var 0) (.var 1)) : Tm [.star] 1).subst Tm.var =
      .lam (.var .zero) (.app (.var 0) (.var 1)) :=
  rfl

-- Instantiating a variable weakened by one term binder, computed.
example (a : Tm [] 1) : ((Tm.var 0 : Tm [] 1).rename Fin.succ).instantiate a = .var 0 :=
  rfl

end Cslib.Languages.LambdaCalculus.FOmega.TermBindingTests
