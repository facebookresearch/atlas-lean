/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Pi.Interval
import Mathlib.Order.WellFoundedSet

/-!
# Antitone maps on ℕᵐ into a finite lattice are finite infima

Every antitone map `F : (Fin m → ℕ) → L` into a finite complete lattice is determined by its
values on a finite set `S`: `F x = ⨅ c ∈ S, c ≤ x, F c` for all `x`. This follows from Dickson's
lemma (`Fin m → ℕ` is well-quasi-ordered): each of the finitely many fibres of `F` has finitely
many minimal elements.

## Main results

* `Antitone.exists_finset_forall_eq_iInf`
-/

@[expose] public section

namespace Antitone

/-- An antitone map `F` from `Fin m → ℕ` to a finite complete lattice has a finite set `S` with
`F x = ⨅ c ∈ S, c ≤ x, F c` for every `x`. -/
theorem exists_finset_forall_eq_iInf (m : ℕ) (L : Type*) [Finite L] [CompleteLattice L]
    (F : (Fin m → ℕ) → L) (hF : Antitone F) :
    ∃ S : Finset (Fin m → ℕ), ∀ x : Fin m → ℕ,
      F x = ⨅ (c : Fin m → ℕ) (_ : c ∈ S) (_ : c ≤ x), F c := by
  have := Fintype.ofFinite L
  have hfin_min : ∀ α : L, Set.Finite {x : Fin m → ℕ | Minimal (· ∈ {y | F y = α}) x} := by
    intro α
    have hanti : IsAntichain (· ≤ ·) {x : Fin m → ℕ | Minimal (· ∈ {y | F y = α}) x} := by
      intro a ha b hb hab hle
      exact hab (le_antisymm hle (hb.2 ha.1 hle))
    exact hanti.finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE _)
  have hfin_S : Set.Finite (⋃ α : L, {x : Fin m → ℕ | Minimal (· ∈ {y | F y = α}) x}) :=
    Set.finite_iUnion fun α => hfin_min α
  refine ⟨hfin_S.toFinset, fun x => ?_⟩
  apply le_antisymm
  · apply le_iInf; intro c; apply le_iInf; intro _; apply le_iInf; intro hcx
    exact hF hcx
  · have hfin_iic : ({y | F y = F x} ∩ Set.Iic x).Finite :=
      (Set.finite_Iic x).subset Set.inter_subset_right
    have hx_mem : x ∈ {y | F y = F x} ∩ Set.Iic x := ⟨rfl, Set.mem_Iic.mpr le_rfl⟩
    obtain ⟨s, hsx, hmin⟩ := hfin_iic.exists_le_minimal hx_mem
    have hs_global : Minimal (· ∈ {y | F y = F x}) s := by
      constructor
      · exact hmin.1.1
      · intro z hz hzs
        exact hmin.2 ⟨hz, Set.mem_Iic.mpr (le_trans hzs hmin.1.2)⟩ hzs
    have hs_in_S : s ∈ hfin_S.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact Set.mem_iUnion.mpr ⟨F x, hs_global⟩
    calc ⨅ (c : Fin m → ℕ) (_ : c ∈ hfin_S.toFinset) (_ : c ≤ x), F c
        ≤ F s := by
          apply iInf_le_of_le s
          apply iInf_le_of_le hs_in_S
          apply iInf_le_of_le hsx
          exact le_rfl
      _ = F x := hmin.1.1

end Antitone
