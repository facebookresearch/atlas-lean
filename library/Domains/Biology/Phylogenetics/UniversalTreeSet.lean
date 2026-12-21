/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Order.Lattice.Nat

/-!
# Normalized incompatibility of split systems

On at least two taxa, a universal tree set exists by applying splits equivalence to
one split at a time. A smallest universal tree set then bounds the number of trees
needed for any system of proper splits, without a formula for its size.
-/

@[expose] public section

namespace WantedExt.Biology.UniversalTreeSetWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

/-- A family of `k` unrooted binary phylogenetic trees on `n` taxa is a **universal tree
set** when every split of the taxon set — every `A` with both sides `A` and `Aᶜ`
nonempty — is displayed by some tree, that is, when either side `A` or `Aᶜ` lies in its
edge splits. -/
def IsUniversalTreeSet (n k : ℕ) (trees : Fin k → UnrootedBinaryTree (Fin n)) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → Aᶜ.Nonempty →
    ∃ i, A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i)

/-- The **universal incompatibility** `U(n)`: the minimum size of a universal tree set on
`n` taxa. -/
noncomputable def universalIncompatibility (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ trees : Fin k → UnrootedBinaryTree (Fin n), IsUniversalTreeSet n k trees}

/-- The least number of trees needed to display every split of a split system `S`,
counted up to complement as in `IsUniversalTreeSet`. Following the source, a tree set
has size `k ≥ 1`, so the minimum is over `1 ≤ k`. -/
noncomputable def minTreesForSplitSystem (n : ℕ) (S : Finset (Finset (Fin n))) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∃ trees : Fin k → UnrootedBinaryTree (Fin n),
    ∀ A ∈ S, ∃ i, A ∈ edgeSplits (trees i) ∨ Aᶜ ∈ edgeSplits (trees i)}

/-- The **normalized incompatibility** of a split system `S` on `n` taxa: the least number
of trees displaying `S` divided by `U(n)`.

Source: Hendriksen and Kapust, Bulletin of Mathematical Biology 83 (2021), 78, Section 5
(`Norm(N)`). -/
noncomputable def normalizedIncompatibility (n : ℕ) (S : Finset (Finset (Fin n))) : ℝ :=
  (minTreesForSplitSystem n S : ℝ) / (universalIncompatibility n : ℝ)

/-- **Normalized incompatibility lies in `(0, 1]`.** On `n ≥ 2` taxa, for a split system `S`
whose members have both sides nonempty, the empty system included, the normalized
incompatibility of `S` lies in `(0, 1]`. Here a tree set has size `k ≥ 1`, as in the source.

Source: Hendriksen and Kapust, Bulletin of Mathematical Biology 83 (2021), 78, Sections 2
and 5 define the incompatibility `κ(N)` and `Norm(N) = κ(N)/U(|N|)`; the bound follows from
them, since `κ ≥ 1` (Section 2) and `κ ≤ U(n)`. -/
theorem normalizedIncompatibility_pos_and_le_one :
    ∀ n : ℕ, ∀ S : Finset (Finset (Fin n)), 2 ≤ n →
      (∀ A ∈ S, A.Nonempty ∧ Aᶜ.Nonempty) →
      0 < normalizedIncompatibility n S ∧ normalizedIncompatibility n S ≤ 1 := by
  intro n S hn hS
  -- Choose a tree for each proper split and enumerate the resulting family.
  have hex : {k : ℕ | ∃ trees : Fin k → UnrootedBinaryTree (Fin n),
      IsUniversalTreeSet n k trees}.Nonempty := by
    let Split := {A : Finset (Fin n) // A.Nonempty ∧ Aᶜ.Nonempty}
    have hcard : 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
    have display (A : Split) : ∃ T : UnrootedBinaryTree (Fin n), A.val ∈ edgeSplits T := by
      have hproper : ∀ B ∈ ({A.val} : Finset _), B.Nonempty ∧ Bᶜ.Nonempty := by
        simpa using A.property
      obtain ⟨T, hT⟩ := (splits_equivalence hcard {A.val} hproper).mpr (by
        simp only [Finset.mem_singleton, forall_eq]
        exact Or.inr (Or.inl disjoint_compl_right))
      exact ⟨T, hT (Finset.mem_singleton_self _)⟩
    choose trees htrees using display
    let e := Fintype.equivFin Split
    refine ⟨_, trees ∘ e.symm, fun A hA hAc => ⟨e ⟨A, hA, hAc⟩, Or.inl ?_⟩⟩
    simpa using htrees ⟨A, hA, hAc⟩
  obtain ⟨trees, htrees⟩ := Nat.sInf_mem hex
  -- A universal family has an index even when the given system is empty.
  have hpos : 0 < universalIncompatibility n := by
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, hn⟩
    obtain ⟨i, _⟩ := htrees {a} (Finset.singleton_nonempty a)
      ⟨b, by simp [a, b]⟩
    exact Nat.zero_lt_of_lt i.isLt
  have hmem : universalIncompatibility n ∈ {k : ℕ | 1 ≤ k ∧
      ∃ ts : Fin k → UnrootedBinaryTree (Fin n),
        ∀ A ∈ S, ∃ i, A ∈ edgeSplits (ts i) ∨ Aᶜ ∈ edgeSplits (ts i)} :=
    ⟨hpos, trees, fun A hA => htrees A (hS A hA).1 (hS A hA).2⟩
  have hmin : 0 < minTreesForSplitSystem n S := (Nat.sInf_mem ⟨_, hmem⟩).1
  have hle : minTreesForSplitSystem n S ≤ universalIncompatibility n := Nat.sInf_le hmem
  have hden : 0 < (universalIncompatibility n : ℝ) := Nat.cast_pos.mpr hpos
  exact ⟨div_pos (Nat.cast_pos.mpr hmin) hden, (div_le_one hden).mpr (Nat.cast_le.mpr hle)⟩

end WantedExt.Biology.UniversalTreeSetWanted
