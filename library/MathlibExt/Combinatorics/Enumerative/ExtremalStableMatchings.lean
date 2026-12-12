/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.StableMatchingSequences
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Counting stable matchings of complete strict profiles

The factorial bound and its sharpness for two agents on each side are elementary
partial results about the extremal stable matching count, not a sharp asymptotic bound.
Source: Ghorbani and Mnich, arXiv:2611.06494v1 (2026), §1.
-/

@[expose] public section

namespace MetaMathlibExt.StableMatchingSequences
/-- The number of stable bijections for the complete strict preference profile `P`. -/
noncomputable def stableMatchingCount {n : ℕ} (P : PreferenceProfile n) : ℕ :=
  Nat.card {μ : Equiv.Perm (Fin n) // IsStableMatching P μ}

/-- Maximum number of stable bijections over complete strict profiles with `n` agents per side. -/
noncomputable def maxStableMatchingCount (n : ℕ) : ℕ :=
  Finset.univ.sup (stableMatchingCount (n := n))

/-- A complete strict profile with `n` agents per side has at most `n!` stable matchings. -/
theorem stableMatchingCount_le_factorial {n : ℕ} (P : PreferenceProfile n) :
    stableMatchingCount P ≤ n.factorial := by
  have h := Nat.card_le_card_of_injective
    (Subtype.val : {μ : Equiv.Perm (Fin n) // IsStableMatching P μ} → Equiv.Perm (Fin n))
    Subtype.val_injective
  simpa only [stableMatchingCount, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin] using h

theorem maxStableMatchingCount_le_factorial (n : ℕ) : maxStableMatchingCount n ≤ n.factorial :=
  Finset.sup_le (fun P _ => stableMatchingCount_le_factorial P)

private theorem eq_factorial_of_all_stable {n : ℕ} {P : PreferenceProfile n}
    (h : ∀ μ, IsStableMatching P μ) : stableMatchingCount P = n.factorial := by
  let e : {μ : Equiv.Perm (Fin n) // IsStableMatching P μ} ≃ Equiv.Perm (Fin n) :=
    ⟨Subtype.val, fun m => ⟨m,h m⟩, fun _ => rfl, fun _ => rfl⟩
  simpa only [stableMatchingCount, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin] using Nat.card_congr e

private theorem maximum_eq_of_witness {n : ℕ} {P : PreferenceProfile n} (h
    : ∀ μ, IsStableMatching P μ) :
    maxStableMatchingCount n = n.factorial := by
  apply le_antisymm (maxStableMatchingCount_le_factorial n)
  rw [← eq_factorial_of_all_stable h]
  exact Finset.le_sup (Finset.mem_univ P)

theorem maxStableMatchingCount_one : maxStableMatchingCount 1 = 1 := by
  let P : PreferenceProfile 1 := ⟨fun _ => Equiv.refl _, fun _ => Equiv.refl _⟩
  apply maximum_eq_of_witness (P := P)
  intro μ i j hp
  have eq : j = μ i := Subsingleton.elim _ _
  exact (manPrefs P i).irrefl _ (eq ▸ hp.1)

private abbrev straight := Equiv.refl (Fin 2)
private abbrev crossed := Equiv.swap (0 : Fin 2) 1
private def crossingProfile : PreferenceProfile 2 :=
  ⟨fun i => if i = 0 then straight else crossed, fun i => if i = 0 then crossed else straight⟩

theorem maxStableMatchingCount_two : maxStableMatchingCount 2 = 2 := by
  apply maximum_eq_of_witness (P := crossingProfile)
  intro μ
  rw [isStableMatching_iff]
  intro i j h
  have cases2 (v : Fin 2) : v = 0 ∨ v = 1 := by omega
  by_cases paired : μ i = j
  · exact (Nat.lt_irrefl _) (paired ▸ h.1)
  have choices (i j a b : Fin 2) (hm : manRank crossingProfile i j < manRank crossingProfile i a)
      (hw : womanRank crossingProfile j i < womanRank crossingProfile j b) : False := by
    revert i j a b; decide +kernel
  exact choices i j (μ i) (μ.symm j) h.1 h.2

end MetaMathlibExt.StableMatchingSequences
