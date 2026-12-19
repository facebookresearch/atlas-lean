/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Order.Defs.Unbundled

/-!
# The fluted fragment of first-order logic

A formula at context length `m` uses a fixed sequence of `m` available variables. An atom of
arity `k` takes the last `k` variables in order; arity zero gives a proposition letter.
Quantifiers bind only the last available variable. In the extension with equality, the only
additional atoms compare the last two variables. Designated binary relations can be required to
be transitive in the interpretation.

See Pratt-Hartmann and Tendera, [*The fluted fragment with transitive
relations*](https://arxiv.org/abs/2006.11169v1), Section 2.
-/

@[expose] public section

universe u v

/-- A fluted formula over the relational signature `R`, indexed by whether equality is permitted
and by the length of the available variable context. -/
inductive FlutedFormula (R : ℕ → Type u) : Bool → ℕ → Type u
  | atom {e : Bool} {k m : ℕ} : R k → k ≤ m → FlutedFormula R e m
  | equal {m : ℕ} : FlutedFormula R true (m + 2)
  | neg {e : Bool} {m : ℕ} : FlutedFormula R e m → FlutedFormula R e m
  | conj {e : Bool} {m : ℕ} : FlutedFormula R e m → FlutedFormula R e m → FlutedFormula R e m
  | ex {e : Bool} {m : ℕ} : FlutedFormula R e (m + 1) → FlutedFormula R e m
  | all {e : Bool} {m : ℕ} : FlutedFormula R e (m + 1) → FlutedFormula R e m

namespace FlutedFormula

variable {R : ℕ → Type u} {e : Bool}

/-- Fluted sentences are formulas in the empty variable context. -/
abbrev Sentence (R : ℕ → Type u) (e : Bool) := FlutedFormula R e 0

/-- The suffix of length `k` of a context of length `m`, listed from left to right. -/
def suffixIndex {k m : ℕ} (h : k ≤ m) (i : Fin k) : Fin m :=
  ⟨m - k + i.val, by omega⟩

/-- Interpret a fluted formula under the given assignment. Quantifiers extend the assignment
at its right end. -/
def realize {M : Type v} (I : ∀ {k : ℕ}, R k → (Fin k → M) → Prop) :
    ∀ {e : Bool} {m : ℕ}, (Fin m → M) → FlutedFormula R e m → Prop
  | _, _, ρ, .atom r h => I r (fun i ↦ ρ (suffixIndex h i))
  | _, _, ρ, .equal => ρ (Fin.castSucc (Fin.last _)) = ρ (Fin.last _)
  | _, _, ρ, .neg φ => ¬ realize I ρ φ
  | _, _, ρ, .conj φ ψ => realize I ρ φ ∧ realize I ρ ψ
  | _, _, ρ, .ex φ => ∃ a : M, realize I (Fin.snoc ρ a) φ
  | _, _, ρ, .all φ => ∀ a : M, realize I (Fin.snoc ρ a) φ

/-- The zero-based variable names appearing in a formula, including names used by binders. -/
def variableNames : ∀ {e : Bool} {m : ℕ}, FlutedFormula R e m → Finset ℕ
  | _, m, .atom (k := k) _ _ => Finset.range m \ Finset.range (m - k)
  | _, _, .equal (m := m) => {m, m + 1}
  | _, _, .neg φ => variableNames φ
  | _, _, .conj φ ψ => variableNames φ ∪ variableNames ψ
  | _, m, .ex φ => insert m (variableNames φ)
  | _, m, .all φ => insert m (variableNames φ)

/-- Membership in the `k`-variable fragment counts distinct free or bound variable names. -/
def UsesAtMost {m : ℕ} (k : ℕ) (φ : FlutedFormula R e m) : Prop := φ.variableNames.card ≤ k

/-- An interpretation for the transitive extension must interpret each designated binary symbol
as a transitive relation. No condition is imposed on other symbols. -/
def RespectsTransitive {M : Type v} (I : ∀ {k : ℕ}, R k → (Fin k → M) → Prop)
    (designated : Set (R 2)) : Prop :=
  ∀ r ∈ designated, IsTrans M (fun x y ↦ I r ![x, y])

end FlutedFormula
