/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.CallByNeed.NaturalSemantics

/-!
# Launchbury's original natural semantics

The arithmetic-free fragment reuses `CallByNeed.Expr`, `Binds`, and `Heap`.
Finite rule trees retain the original variable-rule renaming. Fresh names are
checked across the whole tree, including both premises of an application.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.CallByNeed.Launchbury

universe u

mutual

/-- The unnormalized language, allowing arbitrary application arguments. -/
inductive Raw (V : Type u) where
  | var : V → Raw V
  | lam : V → Raw V → Raw V
  | app : Raw V → Raw V → Raw V
  | letrec : RawBinds V → Raw V → Raw V

/-- A finite group of mutually recursive bindings. -/
inductive RawBinds (V : Type u) where
  | nil : RawBinds V
  | cons : V → Raw V → RawBinds V → RawBinds V

end

/-- The names bound by one raw recursive binding group. -/
def RawBinds.vars {V : Type u} : RawBinds V → List V
  | .nil => []
  | .cons x _ bs => x :: bs.vars

mutual

/-- All names occurring in a raw term. -/
def Raw.names {V : Type u} [DecidableEq V] : Raw V → Finset V
  | .var x => {x}
  | .lam x e => insert x e.names
  | .app e a => e.names ∪ a.names
  | .letrec bs e => bs.names ∪ e.names

/-- All names occurring in raw bindings. -/
def RawBinds.names {V : Type u} [DecidableEq V] : RawBinds V → Finset V
  | .nil => ∅
  | .cons x e bs => insert x (e.names ∪ bs.names)

end

mutual

/-- Recursive binding groups have distinct keys; shadowing between scopes is allowed. -/
def Raw.WellFormed {V : Type u} : Raw V → Prop
  | .var _ => True
  | .lam _ e => e.WellFormed
  | .app e a => e.WellFormed ∧ a.WellFormed
  | .letrec bs e => bs.vars.Nodup ∧ bs.WellFormed ∧ e.WellFormed

/-- Every right-hand side is a well-formed raw term. -/
def RawBinds.WellFormed {V : Type u} : RawBinds V → Prop
  | .nil => True
  | .cons _ e bs => e.WellFormed ∧ bs.WellFormed

end

mutual

/-- Membership in the original language, excluding numerals and addition. -/
def Pure {V : Type u} : Expr V → Prop
  | .var _ => True
  | .lam _ e => Pure e
  | .app e _ => Pure e
  | .letrec bs e => PureBinds bs ∧ Pure e
  | .num _ => False
  | .add _ _ => False

/-- The original language's recursive bindings. -/
def PureBinds {V : Type u} : Binds V → Prop
  | .nil => True
  | .cons _ e bs => Pure e ∧ PureBinds bs

end

mutual

/-- Binder occurrences, retaining multiplicities to express global distinctness. -/
def binders {V : Type u} : Expr V → List V
  | .var _ => []
  | .lam x e => x :: binders e
  | .app e _ => binders e
  | .letrec bs e => bindingBinders bs ++ binders e
  | .num _ => []
  | .add e a => binders e ++ binders a

/-- All binding occurrences in a recursive group, including its right-hand sides. -/
def bindingBinders {V : Type u} : Binds V → List V
  | .nil => []
  | .cons x e bs => x :: (binders e ++ bindingBinders bs)

end

/-- Pure (no numerals or addition) variable-argument syntax whose binders are pairwise distinct and
distinct from its free names. -/
def Normalized {V : Type u} [DecidableEq V] (e : Expr V) : Prop :=
  Pure e ∧ (binders e).Nodup ∧ Disjoint (binders e).toFinset e.fv

/-- Extend a renaming simultaneously; the same environment scopes over every recursive RHS. -/
def extend {V : Type u} [DecidableEq V] (ρ : V → V) (σ : List (V × V)) (x : V) : V :=
  (σ.lookup x).getD (ρ x)

mutual

/-- The normalizing transformation, with an environment for the renamed binders. -/
inductive Normalizes {V : Type u} [DecidableEq V] : (V → V) → Raw V → Expr V → Prop
  | var (ρ : V → V) (x : V) : Normalizes ρ (.var x) (.var (ρ x))
  | lam {ρ : V → V} {x y : V} {a : Raw V} {e : Expr V} :
      Normalizes (extend ρ [(x, y)]) a e → Normalizes ρ (.lam x a) (.lam y e)
  | appVar {ρ : V → V} {a : Raw V} {e : Expr V} {x : V} :
      Normalizes ρ a e → Normalizes ρ (.app a (.var x)) (.app e (ρ x))
  | appLet {ρ : V → V} {a b : Raw V} {e d : Expr V} {y : V} :
      (∀ x, b ≠ .var x) → Normalizes ρ a e → Normalizes ρ b d →
      Normalizes ρ (.app a b) (.letrec (.cons y d .nil) (.app e y))
  | letrec {ρ : V → V} {bs : RawBinds V} {a : Raw V} {ps : List V}
      {ds : Binds V} {e : Expr V} :
      NormalizesBinds (extend ρ (bs.vars.zip ps)) bs ps ds →
      Normalizes (extend ρ (bs.vars.zip ps)) a e →
      Normalizes ρ (.letrec bs a) (.letrec ds e)

/-- Normalize all recursive right-hand sides using the already extended environment. -/
inductive NormalizesBinds {V : Type u} [DecidableEq V] :
    (V → V) → RawBinds V → List V → Binds V → Prop
  | nil (ρ : V → V) : NormalizesBinds ρ .nil [] .nil
  | cons {ρ : V → V} {x y : V} {a : Raw V} {bs : RawBinds V}
      {ps : List V} {e : Expr V} {ds : Binds V} :
      Normalizes ρ a e → NormalizesBinds ρ bs ps ds →
      NormalizesBinds ρ (.cons x a bs) (y :: ps) (.cons y e ds)

end

/-- A heap with no duplicate binding names (so it represents a finite partial function), all of
whose bound expressions are pure (no numerals or addition). -/
def ValidHeap {V : Type u} (Γ : Heap V) : Prop :=
  (List.map Prod.fst Γ).Nodup ∧ ∀ b ∈ Γ, Pure b.2

/-- All term binders in a heap. Heap keys are separate binding occurrences. -/
def heapBinders {V : Type u} (Γ : Heap V) : List V := Γ.flatMap fun b => binders b.2

/-- A pure heap and term (no numerals or addition) obeying the global naming convention: heap keys,
heap binders and term binders are pairwise distinct, and no binder is a free name of the heap or the
term (so no capture). -/
def Good {V : Type u} [DecidableEq V] (Γ : Heap V) (e : Expr V) : Prop :=
  ValidHeap Γ ∧ Pure e ∧
    (List.map Prod.fst Γ ++ heapBinders Γ ++ binders e).Nodup ∧
    Disjoint (heapBinders Γ ++ binders e).toFinset (Γ.fv ∪ e.fv)

/-- Weak head normal forms are exactly abstractions; their bodies are not evaluated. -/
def WHNF {V : Type u} (z : Expr V) : Prop := ∃ x e, z = .lam x e

/-- Finite derivation trees built from Launchbury's four rules (abstraction, application,
variable, let). In the variable rule, the value $z$ cached in the heap and the returned copy,
$z$ with its names permuted by a permutation $\pi$ fixing the free names of $z$, may differ. -/
inductive Derivation {V : Type u} [DecidableEq V] :
    Heap V → Expr V → Heap V → Expr V → Type u
  | lam {Γ : Heap V} {x : V} {e : Expr V} :
      Derivation Γ (.lam x e) Γ (.lam x e)
  | app {Γ Δ Θ : Heap V} {e e' z : Expr V} {x y : V} :
      Derivation Γ e Δ (.lam y e') →
      Derivation Δ (e'.subst [(y, x)]) Θ z → Derivation Γ (.app e x) Θ z
  | var {Γ Δ : Heap V} {x : V} {e z : Expr V} (π : Equiv.Perm V) :
      (∀ y ∈ z.fv, π y = y) → Γ.lookup x = some e → x ∉ Δ.dom →
      Derivation (Γ.erase x) e Δ z →
      Derivation Γ (.var x) ((x, z) :: Δ) (z.map π)
  | letrec {Γ Δ : Heap V} {bs : Binds V} {e z : Expr V} :
      Derivation (bs.vars.zip bs.exprs ++ Γ) e Δ z →
      Derivation Γ (.letrec bs e) Δ z

/-- The names newly allocated by variable-rule renamings, across the whole tree. -/
def Derivation.newNames {V : Type u} [DecidableEq V] {Γ Δ : Heap V} {e z : Expr V} :
    Derivation Γ e Δ z → List V
  | .lam => []
  | .app d₁ d₂ => d₁.newNames ++ d₂.newNames
  | .var (z := w) π _ _ _ d => d.newNames ++ (binders w).map π
  | .letrec d => d.newNames

/-- Every judgment in the tree respects the syntax, heap, and naming invariants. -/
def Derivation.valid {V : Type u} [DecidableEq V] {Γ Δ : Heap V} {e z : Expr V}
    (d : Derivation Γ e Δ z) : Prop :=
  Good Γ e ∧ Good Δ z ∧ match d with
    | .lam => True
    | .app d₁ d₂ => d₁.valid ∧ d₂.valid
    | .var _ _ _ _ d => d.valid
    | .letrec d => d.valid

/-- Freshness for the entire derivation, rather than just the variable rule's local heap. -/
def Derivation.fresh {V : Type u} [DecidableEq V] {Γ Δ : Heap V} {e z : Expr V}
    (d : Derivation Γ e Δ z) : Prop :=
  d.newNames.Nodup ∧ Disjoint d.newNames.toFinset (Γ.names ∪ e.names)

/-- Equality of the partial functions represented by two heaps, ignoring list order. -/
def SameHeap {V : Type u} [DecidableEq V] (Γ Δ : Heap V) : Prop :=
  ∀ x, Γ.lookup x = Δ.lookup x

/-- Missing normalization and original natural-semantics data, with their exact specifications. -/
structure NaturalSemantics (V : Type u) [DecidableEq V] where
  normalize : (A : Finset V) → (a : Raw V) → a.WellFormed →
    {e : Expr V // Normalizes id a e ∧ Normalized e ∧
      Disjoint (binders e).toFinset (A ∪ a.names)}
  evaluate : Heap V → Expr V → Heap V → Expr V → Prop
  evaluate_iff : ∀ Γ e Δ z, evaluate Γ e Δ z ↔
    Good Γ e ∧ Good Δ z ∧ ∃ Γ' Δ', SameHeap Γ Γ' ∧ SameHeap Δ Δ' ∧
      ∃ d : Derivation Γ' e Δ' z, d.valid ∧ d.fresh
  result_whnf : ∀ Γ e Δ z, evaluate Γ e Δ z → WHNF z
  black_hole : ∀ Γ x Δ z, Γ.lookup x = none → ¬ evaluate Γ (.var x) Δ z

/-- **Launchbury's natural semantics for lazy evaluation.** Supply the normalizing
transformation and the judgment `Γ : e ⇓ Δ : z` of Launchbury, "A natural semantics
for lazy evaluation", POPL 1993, pp. 144–154, §§3.1–3.2 and Figure 1.

`normalize` renames all binders freshly and introduces a fresh recursive `let` for
non-variable arguments. `evaluate_iff` specifies exactly finite derivations of
Lambda, Application, Variable and Let on globally normalized configurations, with
partial-function heaps. Variable removes its binding during RHS evaluation,
shares the cached value `z`, and returns a separately freshened copy. Freshness is
global to the whole derivation; substitution replaces a name by a name only.
Results are lambda-only weak head normal forms, and missing bindings have no rule.
The infinite name supply is the source's implicit freshness convention. -/
def_wanted naturalSemantics (V : Type u) [DecidableEq V] [Infinite V] : NaturalSemantics V

end Cslib.Languages.LambdaCalculus.CallByNeed.Launchbury
