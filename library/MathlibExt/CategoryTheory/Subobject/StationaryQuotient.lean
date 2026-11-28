/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Quotients of finite-stationary subobject towers

An antitone cycle tower and monotone boundary tower which are actually constant
beyond a finite stage have the same infimum/supremum as that stage. Their infinity
quotient is therefore the finite-stage quotient. Finite spectral support can force
stationarity of both towers before this quotient comparison is applied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CategoryTheory.Subobject

open Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
  {X : C} (B Z : ℕ → Subobject X) (hB : Monotone B) (hZ : Antitone Z)

include hZ in
/-- An antitone tower constant beyond N has infimum equal to its Nth subobject. -/
lemma stationary_iInf (N : ℕ) (h : ∀ k, N ≤ k → Z k = Z N) :
    (⨅ k, Z k) = Z N := by
  apply le_antisymm (iInf_le Z N)
  apply le_iInf
  intro k
  rcases le_total k N with hk | hk
  · exact hZ hk
  · rw [h k hk]

include hB in
/-- A monotone tower constant beyond N has supremum equal to its Nth subobject. -/
lemma stationary_iSup (N : ℕ) (h : ∀ k, N ≤ k → B k = B N) :
    (⨆ k, B k) = B N := by
  apply le_antisymm _ (le_iSup B N)
  apply iSup_le
  intro k
  rcases le_total k N with hk | hk
  · exact hB hk
  · rw [h k hk]

include hB hZ in
/-- Increasing boundaries contained in decreasing cycles lie in their common limit. -/
lemma iSup_le_iInf_of_nested (hBZ : ∀ k, B k ≤ Z k) : (⨆ k, B k) ≤ ⨅ k, Z k := by
  apply iSup_le
  intro i
  apply le_iInf
  intro j
  rcases le_total i j with hij | hji
  · exact (hB hij).trans (hBZ j)
  · exact (hBZ i).trans (hZ hji)

/-- The quotient of the actual limit subobjects is the stationary finite quotient. -/
def stationaryQuotientIso (hBZ : ∀ k, B k ≤ Z k) (N : ℕ)
    (hB' : ∀ k, N ≤ k → B k = B N) (hZ' : ∀ k, N ≤ k → Z k = Z N) :
    cokernel (Subobject.ofLE (⨆ k, B k) (⨅ k, Z k)
      (iSup_le_iInf_of_nested B Z hB hZ hBZ)) ≅
        cokernel (Subobject.ofLE (B N) (Z N) (hBZ N)) :=
  eqToIso (by
    have cokernel_eq {S T S' T' : Subobject X} (hST : S ≤ T) (hST' : S' ≤ T')
        (hS : S = S') (hT : T = T') :
        cokernel (S.ofLE T hST) = cokernel (S'.ofLE T' hST') := by
      subst S'
      subst T'
      rfl
    exact cokernel_eq (iSup_le_iInf_of_nested B Z hB hZ hBZ) (hBZ N)
      (stationary_iSup B hB N hB') (stationary_iInf Z hZ N hZ'))

end CategoryTheory.Subobject
