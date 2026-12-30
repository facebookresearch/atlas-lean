/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Directed

/-!
# Stationary directed filtrations

A decreasing or increasing family in a complete lattice reaches its infimum
or supremum as soon as it is constant on an upper cone of a directed order.
The results apply in particular to cycle and boundary subobjects.
-/

@[expose] public section

universe u v

namespace Order.DirectedFiltration

variable {ι : Type u} [Preorder ι] [IsDirectedOrder ι]
  {α : Type v} [CompleteLattice α]

/-- A decreasing family stationary above a stage has that stage as its infimum. -/
theorem iInf_eq_of_stationary {f : ι → α} (hf : Antitone f) (i₀ : ι)
    (h : ∀ i, i₀ ≤ i → f i = f i₀) : (⨅ i, f i) = f i₀ := by
  refine le_antisymm (iInf_le f i₀) (le_iInf ?_)
  intro i
  obtain ⟨j, hi, hi₀⟩ := exists_ge_ge i i₀
  calc
    f i₀ = f j := (h j hi₀).symm
    _ ≤ f i := hf hi

/-- An increasing family stationary above a stage has that stage as its supremum. -/
theorem iSup_eq_of_stationary {f : ι → α} (hf : Monotone f) (i₀ : ι)
    (h : ∀ i, i₀ ≤ i → f i = f i₀) : (⨆ i, f i) = f i₀ := by
  refine le_antisymm (iSup_le ?_) (le_iSup f i₀)
  intro i
  obtain ⟨j, hi, hi₀⟩ := exists_ge_ge i i₀
  calc
    f i ≤ f j := hf hi
    _ = f i₀ := h j hi₀

/-- Pointwise boundary-to-cycle containment gives containment of the two limits. -/
theorem iSup_le_iInf_of_monotone_antitone {B Z : ι → α}
    (hB : Monotone B) (hZ : Antitone Z) (h : ∀ i, B i ≤ Z i) :
    (⨆ i, B i) ≤ ⨅ i, Z i := by
  refine iSup_le fun i => le_iInf fun j => ?_
  exact hB.forall_le_of_antitone hZ h i j

/-- Stationary boundary and cycle families recover both limits at the same stage. -/
theorem limits_eq_of_stationary {B Z : ι → α}
    (hB : Monotone B) (hZ : Antitone Z) (i₀ : ι)
    (hB₀ : ∀ i, i₀ ≤ i → B i = B i₀)
    (hZ₀ : ∀ i, i₀ ≤ i → Z i = Z i₀) :
    (⨆ i, B i) = B i₀ ∧ (⨅ i, Z i) = Z i₀ :=
  ⟨iSup_eq_of_stationary hB i₀ hB₀, iInf_eq_of_stationary hZ i₀ hZ₀⟩

end Order.DirectedFiltration
