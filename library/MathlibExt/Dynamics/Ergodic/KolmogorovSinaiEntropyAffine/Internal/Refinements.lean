/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
public import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero

/-!
# Refinements of partitions: facts shared by the modules on entropy

The refinement of a partition `ξ` over `n` steps of a map has one piece for every word of length
`n`. A point lies in the piece named by its itinerary (`mem_iterateJoin_iff`), and the pieces for
words of length `m + n` are those for `m` letters intersected with preimages of those for `n`
letters (`iterateJoin_append`). When the sets of `ξ` are pairwise disjoint or cover the space, so do
those of its refinements (`pairwise_disjoint_iterateJoin`, `iUnion_iterateJoin`).

For finite measurable partitions of a probability space, the entropy of a join is at most the sum of
the entropies (`partitionEntropy_join_le`). When the quotients `H(ξⁿ) / n` converge, their limit is
the entropy relative to `ξ` (`entropyRel_eq_ofReal_of_tendsto`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine.Internal

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy

variable {α : Type*} [MeasurableSpace α]

omit [MeasurableSpace α] in
/-- The atom of a word of length `m + n` is the atom of its first `m` letters intersected with the
preimage under `T^[m]` of the atom of its last `n` letters. -/
theorem iterateJoin_append (T : α → α) {ι : Type*} (ξ : ι → Set α) {m n : ℕ} (u : Fin m → ι)
    (v : Fin n → ι) :
    iterateJoin T ξ (m + n) (Fin.append u v) =
      iterateJoin T ξ m u ∩ T^[m] ⁻¹' iterateJoin T ξ n v := by
  ext x
  simp only [iterateJoin, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have := h (Fin.castAdd n i)
      rwa [Fin.append_left, Fin.val_castAdd] at this
    · have := h (Fin.natAdd m j)
      rwa [Fin.append_right, Fin.val_natAdd, add_comm, Function.iterate_add_apply] at this
  · rintro ⟨h1, h2⟩ k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left, Fin.val_castAdd]
      exact h1 i
    · rw [Fin.append_right, Fin.val_natAdd, add_comm, Function.iterate_add_apply]
      exact h2 j

omit [MeasurableSpace α] in
/-- A point lies in a piece of a refinement exactly when its itinerary is the given word. -/
theorem mem_iterateJoin_iff {T : α → α} {ι : Type*} {P : ι → Set α} {n : ℕ} {w : Fin n → ι}
    {x : α} : x ∈ iterateJoin T P n w ↔ ∀ k : Fin n, T^[k] x ∈ P (w k) := by
  simp only [iterateJoin, Set.mem_iInter, Set.mem_preimage]

omit [MeasurableSpace α] in
/-- The pieces of the refinements of a family of pairwise disjoint sets are pairwise disjoint. -/
theorem pairwise_disjoint_iterateJoin {T : α → α} {ι : Type*} {P : ι → Set α}
    (hP : Pairwise (Function.onFun Disjoint P)) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (iterateJoin T P n)) := by
  intro w w' hww'
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hww'
  refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
  exact Set.disjoint_left.1 (hP hk) (Set.mem_iInter.1 hx k) (Set.mem_iInter.1 hx' k)

omit [MeasurableSpace α] in
/-- If the sets of a family cover the space, so do the pieces of its refinements. -/
theorem iUnion_iterateJoin {T : α → α} {ι : Type*} {P : ι → Set α} (hP : (⋃ i, P i) = Set.univ)
    (n : ℕ) : (⋃ w, iterateJoin T P n w) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  choose w hw using fun k : Fin n ↦ Set.mem_iUnion.1 (hP ▸ Set.mem_univ (T^[k] x))
  exact Set.mem_iUnion.2 ⟨w, mem_iterateJoin_iff.2 hw⟩

/-- Pairwise disjoint measurable sets that cover the space form a measurable partition, for every
measure. -/
theorem isMeasurablePartition_of_exact (μ : Measure α) {ι : Type*} {P : ι → Set α}
    (hm : ∀ i, MeasurableSet (P i)) (hd : Pairwise (Function.onFun Disjoint P))
    (hu : (⋃ i, P i) = Set.univ) : IsMeasurablePartition μ P :=
  ⟨hm, fun _ _ hij ↦ (hd hij).aedisjoint, by simp [hu]⟩

open MathlibExt.Dynamics.KolmogorovSinaiWanted (partitionEntropy_congr partitionEntropy_submod) in
/-- The entropy of the join of two finite measurable partitions of a probability space is at most
the sum of their entropies: the case of a trivial middle partition in
`MathlibExt.Dynamics.KolmogorovSinaiWanted.partitionEntropy_submod`. -/
theorem partitionEntropy_join_le {μ : Measure α} [IsProbabilityMeasure μ] {ι κ : Type*}
    [Fintype ι] [Fintype κ] {A : ι → Set α} {C : κ → Set α} (hA : IsMeasurablePartition μ A)
    (hC : IsMeasurablePartition μ C) :
    partitionEntropy μ (fun p : ι × κ ↦ A p.1 ∩ C p.2) ≤
      partitionEntropy μ A + partitionEntropy μ C := by
  have h := partitionEntropy_submod (B := fun _ : Unit ↦ Set.univ) hA
    (fun _ ↦ MeasurableSet.univ) hC
  have e1 : partitionEntropy μ (fun p : ι × Unit × κ ↦ A p.1 ∩ Set.univ ∩ C p.2.2) =
      partitionEntropy μ (fun p : ι × κ ↦ A p.1 ∩ C p.2) :=
    partitionEntropy_congr ((Equiv.prodCongr (Equiv.refl ι) (Equiv.uniqueProd κ Unit)))
      fun p ↦ by simp
  have e2 : partitionEntropy μ (fun _ : Unit ↦ (Set.univ : Set α)) = 0 := by
    simp [partitionEntropy]
  have e3 : partitionEntropy μ (fun p : ι × Unit ↦ A p.1 ∩ Set.univ) = partitionEntropy μ A :=
    partitionEntropy_congr (Equiv.prodUnique ι Unit) fun p ↦ by simp
  have e4 : partitionEntropy μ (fun p : Unit × κ ↦ Set.univ ∩ C p.2) = partitionEntropy μ C :=
    partitionEntropy_congr (Equiv.uniqueProd κ Unit) fun p ↦ by simp
  rw [e1, e2, e3, e4, add_zero] at h
  exact h

/-- If `H(ξⁿ) / n` converges to `L`, the entropy relative to `ξ` is `L`. -/
theorem entropyRel_eq_ofReal_of_tendsto {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α}
    {r : ℕ} {ξ : Fin r → Set α} {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ partitionEntropy μ (iterateJoin T ξ n) / n) atTop (𝓝 L)) :
    entropyRel μ T ξ = ENNReal.ofReal L :=
  (ENNReal.tendsto_ofReal h).limsup_eq

end MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine.Internal
