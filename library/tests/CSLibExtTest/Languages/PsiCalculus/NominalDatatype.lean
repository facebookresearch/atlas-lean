/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.PsiCalculus.NominalDatatype
import Mathlib.Basic.Countable.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

open Cslib.Nominal Cslib.PsiCalculus

-- Names with one unary operation, the identity.
private def names : NominalDatatype ℕ ℕ where
  Symbol := Unit
  arity _ := Unit
  op _ := ⟨fun x => x (), fun _ _ => rfl⟩

-- The laws allow the first replacement to be returned for every nonempty tuple.
-- Distinct names in a singleton support can only occupy one position.
private def firstReplacement : names.Substitution names where
  subst {k} x _ y := match k with
    | 0 => x
    | _ + 1 => y 0
  equivariant := by
    intro k π x a y
    cases k <;> rfl
  supp_subset := by
    intro k x a y h i
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      simp only [supp_atom, Finset.mem_singleton] at h
      have hi : i = 0 := a.injective ((h i).trans (h 0).symm)
      subst i
      exact Finset.Subset.refl _
  rename := by
    intro k x a b y _ _
    cases k with
    | zero => simp
    | succ => rfl

example (x : ℕ) (a : Fin 0 ↪ ℕ) (y : Fin 0 → ℕ) : firstReplacement.subst x a y = x := rfl

example (x : ℕ) (a : Fin 2 ↪ ℕ) (y : Fin 2 → ℕ) : firstReplacement.subst x a y = y 0 := rfl

-- A fresh renaming does not require freshness for the replacement.
example {S U : Type*} [MulAction (FinPerm ℕ) S] [NominalSet ℕ S]
    [MulAction (FinPerm ℕ) U] [NominalSet ℕ U] {s : NominalDatatype ℕ S}
    {u : NominalDatatype ℕ U} (σ : s.Substitution u) (x : S) (a b : Fin 1 ↪ ℕ)
    (y : Fin 1 → U) (hf : Fresh (b 0) x) (hne : b 0 ≠ a 0) :
    σ.subst x a y = σ.subst (swap (a 0) (b 0) • x) b y := by
  have hf' : ∀ i, Fresh (b i) x := fun i => Subsingleton.elim (0 : Fin 1) i ▸ hf
  have hne' : ∀ i j, b i ≠ a j := by
    intro i j
    rwa [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simpa [List.ofFn_succ] using σ.rename x a b y hf' hne'

#print axioms NominalDatatype
#print axioms NominalDatatype.Substitution
#print axioms firstReplacement
