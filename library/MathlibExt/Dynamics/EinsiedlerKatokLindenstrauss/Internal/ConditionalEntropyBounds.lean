/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine

/-!
# Exceptions to Littlewood's conjecture: bounds for conditional entropies

For a map preserving a probability measure and finite partitions `P`, `Q` of the space into
measurable sets, the entropy relative to `Q` exceeds that relative to `P` by at most the conditional
entropy of `Q` at time `m` given `P` on the times `0, …, 2m` and `Q` on the times `m + 1, …, 2m`
(`entropyRel_le_entropyRel_add_window`).

For a fixed finite measurable partition `R` of a probability space and a finite measurable partition
`W`, `H(R ∨ W) - H(W)` is small when, outside a set of small measure, the pieces of `W` determine
those of `R` (`exists_forall_partitionEntropy_join_sub_lt`), and, for a Borel probability measure on
a metric space, when on a compact set of full measure the pieces of `W` have small diameter
(`exists_partitionEntropy_join_sub_lt`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine.Internal

variable {α : Type*} [MeasurableSpace α]

open MathlibExt.Dynamics.KolmogorovSinaiWanted (partitionEntropy_submod) in
/-- For finite measurable partitions of a probability space, conditioning on a refinement does not
increase the conditional entropy. -/
private theorem condEntropy_le_of_refines {μ : Measure α} [IsProbabilityMeasure μ]
    {ι β β' : Type*} [Fintype ι] [Fintype β] [Fintype β'] {A : ι → Set α} {B : β → Set α}
    {B' : β' → Set α} (hA : IsMeasurablePartition μ A) (hBm : ∀ k, MeasurableSet (B k))
    (hBd : Pairwise (Function.onFun Disjoint B)) (hB' : IsMeasurablePartition μ B')
    (π : β' → β) (hπ : ∀ j, B' j ⊆ B (π j)) :
    partitionEntropy μ (fun p : ι × β' ↦ A p.1 ∩ B' p.2) - partitionEntropy μ B' ≤
      partitionEntropy μ (fun p : ι × β ↦ A p.1 ∩ B p.2) - partitionEntropy μ B := by
  classical
  have hBB : ∀ k j, B k ∩ B' j = if k = π j then B' j else ∅ := by
    intro k j
    split_ifs with hk
    · rw [hk]
      exact Set.inter_eq_right.2 (hπ j)
    · refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
      exact Set.disjoint_left.1 (hBd hk) hx.1 (hπ j hx.2)
  have hsub := partitionEntropy_submod (μ := μ) (A := A) (B := B) (C := B') hA hBm hB'
  have e1 : partitionEntropy μ (fun p : ι × β × β' ↦ A p.1 ∩ B p.2.1 ∩ B' p.2.2) =
      partitionEntropy μ (fun p : ι × β' ↦ A p.1 ∩ B' p.2) := by
    unfold partitionEntropy
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (π j)]
    · dsimp only
      rw [Set.inter_assoc, hBB, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
    · intro k _ hk
      dsimp only
      rw [Set.inter_assoc, hBB, ite_eq_right_iff.2 fun h ↦ absurd h hk, Set.inter_empty,
        measure_empty, ENNReal.toReal_zero, Real.negMulLog_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have e2 : partitionEntropy μ (fun p : β × β' ↦ B p.1 ∩ B' p.2) = partitionEntropy μ B' := by
    unfold partitionEntropy
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (π j)]
    · dsimp only
      rw [hBB, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
    · intro k _ hk
      dsimp only
      rw [hBB, ite_eq_right_iff.2 fun h ↦ absurd h hk, measure_empty, ENNReal.toReal_zero,
        Real.negMulLog_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e1, e2] at hsub
  linarith

/-- The window partition: its pieces consist of the points with given pieces of `P` at the times
`0, …, 2m` and of `Q` at the times `m + 1, …, 2m`. -/
def windowPart (T : α → α) {r s : ℕ} (P : Fin r → Set α) (Q : Fin s → Set α) (m : ℕ) :
    (Fin (2 * m + 1) → Fin r) × (Fin m → Fin s) → Set α :=
  fun p ↦ iterateJoin T P (2 * m + 1) p.1 ∩ T^[m + 1] ⁻¹' iterateJoin T Q m p.2

/-- The conditional entropy of `Q` at time `m` given the window partition `windowPart T P Q m`. -/
noncomputable def windowCondEntropy (μ : Measure α) [IsProbabilityMeasure μ] (T : α → α)
    {r s : ℕ} (P : Fin r → Set α) (Q : Fin s → Set α) (m : ℕ) : ℝ :=
  partitionEntropy μ (fun p : Fin s × ((Fin (2 * m + 1) → Fin r) × (Fin m → Fin s)) ↦
      T^[m] ⁻¹' Q p.1 ∩ windowPart T P Q m p.2) - partitionEntropy μ (windowPart T P Q m)

/-- If the map and the pieces of `P` and `Q` are measurable, so are the pieces of the window
partition. -/
theorem measurableSet_windowPart {T : α → α} (hT : Measurable T) {r s : ℕ} {P : Fin r → Set α}
    {Q : Fin s → Set α} (hPm : ∀ i, MeasurableSet (P i)) (hQm : ∀ j, MeasurableSet (Q j)) (m : ℕ)
    (p : (Fin (2 * m + 1) → Fin r) × (Fin m → Fin s)) : MeasurableSet (windowPart T P Q m p) :=
  (measurableSet_iterateJoin hT hPm _ _).inter
    ((measurableSet_iterateJoin hT hQm _ _).preimage (hT.iterate _))

omit [MeasurableSpace α] in
/-- If the pieces of `P` are pairwise disjoint, and those of `Q` too, so are those of the window
partition. -/
theorem pairwise_disjoint_windowPart {T : α → α} {r s : ℕ} {P : Fin r → Set α} {Q : Fin s → Set α}
    (hPd : Pairwise (Function.onFun Disjoint P)) (hQd : Pairwise (Function.onFun Disjoint Q))
    (m : ℕ) : Pairwise (Function.onFun Disjoint (windowPart T P Q m)) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ huv
  by_cases hu : u = u'
  · have hv : v ≠ v' := fun h ↦ huv (by rw [hu, h])
    exact ((pairwise_disjoint_iterateJoin hQd m hv).preimage _).mono
      Set.inter_subset_right Set.inter_subset_right
  · exact (pairwise_disjoint_iterateJoin hPd _ hu).mono
      Set.inter_subset_left Set.inter_subset_left

omit [MeasurableSpace α] in
/-- If the pieces of `P` cover the space, and those of `Q` too, so do those of the window partition.
-/
theorem iUnion_windowPart {T : α → α} {r s : ℕ} {P : Fin r → Set α} {Q : Fin s → Set α}
    (hPu : (⋃ i, P i) = Set.univ) (hQu : (⋃ j, Q j) = Set.univ) (m : ℕ) :
    (⋃ p, windowPart T P Q m p) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (iUnion_iterateJoin (T := T) hPu (2 * m + 1) ▸ Set.mem_univ x)
  obtain ⟨v, hv⟩ := Set.mem_iUnion.1
    (iUnion_iterateJoin (T := T) hQu m ▸ Set.mem_univ (T^[m + 1] x))
  exact Set.mem_iUnion.2 ⟨(u, v), hu, hv⟩

/-- The join of `P` over `n` steps from time zero and `Q` over `j` steps from time `n - j` (natural
subtraction); for `j ≤ n` these are the last `j` times. -/
private def tailJoin (T : α → α) {r s : ℕ} (P : Fin r → Set α) (Q : Fin s → Set α) (n j : ℕ) :
    (Fin n → Fin r) × (Fin j → Fin s) → Set α :=
  fun p ↦ iterateJoin T P n p.1 ∩ T^[n - j] ⁻¹' iterateJoin T Q j p.2

section Window

variable {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α} {r s : ℕ} {P : Fin r → Set α}
  {Q : Fin s → Set α}

/-- For `j < n`, the entropy after adding a time to the tail equals that of the join with the
preimage of `Q` at that time. -/
private theorem partitionEntropy_tailJoin_succ {n j : ℕ} (hj : j < n) :
    partitionEntropy μ (tailJoin T P Q n (j + 1)) =
      partitionEntropy μ (fun p : Fin s × ((Fin n → Fin r) × (Fin j → Fin s)) ↦
        T^[n - j - 1] ⁻¹' Q p.1 ∩ tailJoin T P Q n j p.2) := by
  classical
  let e : (Fin n → Fin r) × (Fin s × (Fin j → Fin s)) ≃
      Fin s × ((Fin n → Fin r) × (Fin j → Fin s)) :=
    ⟨fun p ↦ (p.2.1, (p.1, p.2.2)), fun q ↦ (q.2.1, (q.1, q.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine MathlibExt.Dynamics.KolmogorovSinaiWanted.partitionEntropy_congr
    ((Equiv.prodCongr (Equiv.refl _) (Fin.consEquiv fun _ ↦ Fin s).symm).trans e) fun p ↦ ?_
  obtain ⟨w, v⟩ := p
  obtain ⟨c, v', rfl⟩ : ∃ c v', v = Fin.cons c v' := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  rw [show (Fin.consEquiv fun _ ↦ Fin s).symm (Fin.cons c v') = (c, v') from
    (Fin.consEquiv fun _ ↦ Fin s).symm_apply_apply (c, v')]
  simp only [e, Equiv.coe_fn_mk, tailJoin]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_iterateJoin_iff]
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨?_, hx1, fun t ↦ ?_⟩
    · have := hx2 0
      simpa [show n - (j + 1) = n - j - 1 by omega] using this
    · have := hx2 t.succ
      rw [Fin.cons_succ, Fin.val_succ, ← Function.iterate_add_apply] at this
      rw [← Function.iterate_add_apply]
      convert this using 2
      omega
  · rintro ⟨hx0, hx1, hx2⟩
    refine ⟨hx1, fun t ↦ ?_⟩
    refine Fin.cases ?_ (fun t ↦ ?_) t
    · simpa [show n - (j + 1) = n - j - 1 by omega] using hx0
    · have := hx2 t
      rw [Fin.cons_succ, Fin.val_succ, ← Function.iterate_add_apply]
      rw [← Function.iterate_add_apply] at this
      convert this using 2
      omega

/-- For a map preserving a probability measure, measurable pieces of `P` and a finite measurable
partition `Q`, the window conditional entropy is nonnegative. -/
private theorem windowCondEntropy_nonneg (hT : MeasurePreserving T μ μ)
    (hPm : ∀ i, MeasurableSet (P i)) (hQ : IsMeasurablePartition μ Q) (m : ℕ) :
    0 ≤ windowCondEntropy μ T P Q m := by
  rw [windowCondEntropy, sub_nonneg]
  have := MathlibExt.Dynamics.KolmogorovSinaiWanted.partitionEntropy_le_join (μ := μ)
    (measurableSet_windowPart hT.measurable hPm hQ.measurableSet m) (hQ.preimage (hT.iterate m))
  refine this.trans_eq
    (MathlibExt.Dynamics.KolmogorovSinaiWanted.partitionEntropy_congr (Equiv.prodComm _ _)
      fun p ↦ ?_)
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [Set.inter_comm]

open MathlibExt.Dynamics.KolmogorovSinaiWanted (partitionEntropy_preimage
  isMeasurablePartition_iterateJoin isMeasurablePartition_join) in
/-- Let `T` preserve the probability measure `μ`, let `P` and `Q` be finite partitions of the space
into measurable sets and let `j < n`. Adding a time to the tail adds at most the conditional entropy
of `Q` given the window partition, except for the `m` first and the `m` last times, where it adds at
most the entropy of `Q` on top of it. -/
private theorem partitionEntropy_tailJoin_succ_sub_le (hT : MeasurePreserving T μ μ)
    (hPm : ∀ i, MeasurableSet (P i)) (hPd : Pairwise (Function.onFun Disjoint P))
    (hPu : (⋃ i, P i) = Set.univ) (hQm : ∀ j, MeasurableSet (Q j))
    (hQd : Pairwise (Function.onFun Disjoint Q)) (hQu : (⋃ j, Q j) = Set.univ) (m : ℕ)
    {n j : ℕ} (hj : j < n) :
    partitionEntropy μ (tailJoin T P Q n (j + 1)) - partitionEntropy μ (tailJoin T P Q n j) ≤
      windowCondEntropy μ T P Q m +
        partitionEntropy μ Q * (if n - j - 1 < m ∨ n ≤ n - j - 1 + m then 1 else 0) := by
  classical
  have hPp : IsMeasurablePartition μ P := isMeasurablePartition_of_exact μ hPm hPd hPu
  have hQp : IsMeasurablePartition μ Q := isMeasurablePartition_of_exact μ hQm hQd hQu
  have hc0 := windowCondEntropy_nonneg hT hPm hQp m
  set W := windowPart T P Q m with hW
  have hWm : ∀ p, MeasurableSet (W p) := measurableSet_windowPart hT.measurable hPm hQm m
  have hWd : Pairwise (Function.onFun Disjoint W) := pairwise_disjoint_windowPart hPd hQd m
  have hB : IsMeasurablePartition μ (tailJoin T P Q n j) :=
    isMeasurablePartition_join (isMeasurablePartition_iterateJoin hT hPp n)
      ((isMeasurablePartition_iterateJoin hT hQp j).preimage (hT.iterate _))
  rw [partitionEntropy_tailJoin_succ hj]
  set k := n - j - 1 with hk
  have hA : IsMeasurablePartition μ (fun i ↦ T^[k] ⁻¹' Q i) := hQp.preimage (hT.iterate k)
  by_cases hmid : m ≤ k ∧ k + m < n
  · obtain ⟨hmk, hkn⟩ := hmid
    have hif : ¬ (k < m ∨ n ≤ k + m) := by omega
    simp only [hif, ↓reduceIte, mul_zero, add_zero]
    have hle := condEntropy_le_of_refines (μ := μ) hA
      (B := fun p ↦ T^[k - m] ⁻¹' W p) (fun p ↦ (hWm p).preimage (hT.measurable.iterate _))
      (fun p q hpq ↦ (hWd hpq).preimage _) hB
      (fun p ↦ (fun i ↦ p.1 ⟨k - m + i, by omega⟩, fun i ↦ p.2 ⟨i, by omega⟩)) (by
        rintro ⟨w, v⟩ x ⟨hx1, hx2⟩
        simp only [Set.mem_preimage, hW, windowPart, Set.mem_inter_iff, mem_iterateJoin_iff]
          at hx1 hx2 ⊢
        constructor
        · intro i
          have := hx1 ⟨k - m + i, by omega⟩
          rw [← Function.iterate_add_apply]
          convert this using 2
          simp only
          omega
        · intro i
          have := hx2 ⟨i, by omega⟩
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
          rw [← Function.iterate_add_apply] at this
          convert this using 2
          simp only
          omega)
    have hinvA : partitionEntropy μ (fun p : Fin s × ((Fin (2 * m + 1) → Fin r) ×
        (Fin m → Fin s)) ↦ T^[k] ⁻¹' Q p.1 ∩ T^[k - m] ⁻¹' W p.2) = partitionEntropy μ
        (fun p : Fin s × ((Fin (2 * m + 1) → Fin r) × (Fin m → Fin s)) ↦
          T^[m] ⁻¹' Q p.1 ∩ W p.2) := by
      have := partitionEntropy_preimage (hT.iterate (k - m))
        (ξ := fun p : Fin s × ((Fin (2 * m + 1) → Fin r) × (Fin m → Fin s)) ↦
          T^[m] ⁻¹' Q p.1 ∩ W p.2)
        (fun p ↦ ((hQm _).preimage (hT.measurable.iterate _)).inter (hWm _))
      rw [← this]
      congr 1
      funext p
      rw [Set.preimage_inter, ← Set.preimage_comp, ← Function.iterate_add,
        show m + (k - m) = k by omega]
    rw [hinvA, partitionEntropy_preimage (hT.iterate (k - m)) hWm] at hle
    exact hle
  · have hif : k < m ∨ n ≤ k + m := by omega
    simp only [hif, ↓reduceIte, mul_one]
    have h1 := partitionEntropy_join_le hA hB
    have h2 : partitionEntropy μ (fun i ↦ T^[k] ⁻¹' Q i) = partitionEntropy μ Q :=
      partitionEntropy_preimage (hT.iterate k) hQm
    linarith

open MathlibExt.Dynamics.KolmogorovSinaiWanted (partitionEntropy_congr partitionEntropy_le_join
  isMeasurablePartition_iterateJoin) in
/-- The finite form of `entropyRel_le_entropyRel_add_window`, by summation over the times. -/
private theorem partitionEntropy_iterateJoin_le_add_window (hT : MeasurePreserving T μ μ)
    (hPm : ∀ i, MeasurableSet (P i)) (hPd : Pairwise (Function.onFun Disjoint P))
    (hPu : (⋃ i, P i) = Set.univ) (hQm : ∀ j, MeasurableSet (Q j))
    (hQd : Pairwise (Function.onFun Disjoint Q)) (hQu : (⋃ j, Q j) = Set.univ) (m n : ℕ) :
    partitionEntropy μ (iterateJoin T Q n) ≤ partitionEntropy μ (iterateJoin T P n) +
      n * windowCondEntropy μ T P Q m + 2 * m * partitionEntropy μ Q := by
  set c := windowCondEntropy μ T P Q m with hc
  have hPn := isMeasurablePartition_iterateJoin hT
    (isMeasurablePartition_of_exact μ hPm hPd hPu) n
  set G : ℕ → ℝ := fun j ↦ partitionEntropy μ (tailJoin T P Q n j) with hG
  have hG0 : G 0 = partitionEntropy μ (iterateJoin T P n) := by
    refine partitionEntropy_congr (Equiv.prodUnique _ _) fun p ↦ ?_
    simp [iterateJoin, tailJoin]
  have hGn : partitionEntropy μ (iterateJoin T Q n) ≤ G n := by
    have := partitionEntropy_le_join (μ := μ) (isMeasurablePartition_iterateJoin hT
      (isMeasurablePartition_of_exact μ hQm hQd hQu) n).measurableSet hPn
    refine this.trans_eq (partitionEntropy_congr (Equiv.prodComm _ _) fun p ↦ ?_)
    simp [Set.inter_comm, tailJoin]
  have hsum : G n - G 0 ≤ ∑ j ∈ Finset.range n,
      (c + partitionEntropy μ Q * (if n - j - 1 < m ∨ n ≤ n - j - 1 + m then 1 else 0)) := by
    rw [← Finset.sum_range_sub G n]
    exact Finset.sum_le_sum fun j hj ↦ partitionEntropy_tailJoin_succ_sub_le hT hPm hPd hPu hQm hQd
      hQu m (Finset.mem_range.1 hj)
  have hcount : ∑ j ∈ Finset.range n,
      (if n - j - 1 < m ∨ n ≤ n - j - 1 + m then (1 : ℝ) else 0) ≤ 2 * m := by
    rw [Finset.sum_boole]
    have hsub : (Finset.range n).filter (fun j ↦ n - j - 1 < m ∨ n ≤ n - j - 1 + m) ⊆
        Finset.Ico (n - m) n ∪ Finset.range m := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range]
      omega
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Ico, Finset.card_range] at this
    have : ((Finset.range n).filter fun j ↦ n - j - 1 < m ∨ n ≤ n - j - 1 + m).card ≤ 2 * m := by
      omega
    exact_mod_cast this
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have := mul_le_mul_of_nonneg_left hcount (partitionEntropy_nonneg μ Q)
  linarith

/-- Let `T` preserve the probability measure `μ`, and let `P` and `Q` be finite partitions of the
space into measurable sets. For every `m`, the entropy relative to `Q` exceeds that relative to `P`
by at most the conditional entropy of `Q` at time `m` given `P` on the times `0, …, 2m` and `Q` on
the times `m + 1, …, 2m`. -/
theorem entropyRel_le_entropyRel_add_window (hT : MeasurePreserving T μ μ)
    (hPm : ∀ i, MeasurableSet (P i)) (hPd : Pairwise (Function.onFun Disjoint P))
    (hPu : (⋃ i, P i) = Set.univ) (hQm : ∀ j, MeasurableSet (Q j))
    (hQd : Pairwise (Function.onFun Disjoint Q)) (hQu : (⋃ j, Q j) = Set.univ) (m : ℕ) :
    entropyRel μ T Q ≤ entropyRel μ T P + ENNReal.ofReal (windowCondEntropy μ T P Q m) := by
  have hc0 := windowCondEntropy_nonneg hT hPm
    (isMeasurablePartition_of_exact μ hQm hQd hQu) m
  set c := windowCondEntropy μ T P Q m with hc
  obtain ⟨L, hL0, hL⟩ := exists_tendsto_partitionEntropy hT
    (isMeasurablePartition_of_exact μ hPm hPd hPu)
  have hlim : Tendsto (fun n : ℕ ↦ partitionEntropy μ (iterateJoin T P n) / n + c +
      2 * m * partitionEntropy μ Q / n) atTop (𝓝 (L + c)) := by
    simpa using (hL.add_const c).add
      (tendsto_const_div_atTop_nhds_zero_nat (2 * m * partitionEntropy μ Q))
  rw [entropyRel_eq_ofReal_of_tendsto hL, ← ENNReal.ofReal_add hL0 hc0,
    ← (ENNReal.tendsto_ofReal hlim).limsup_eq]
  unfold entropyRel
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hc0
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := partitionEntropy_iterateJoin_le_add_window hT hPm hPd hPu hQm hQd hQu m n
    have he : partitionEntropy μ (iterateJoin T P n) / n + c + 2 * m * partitionEntropy μ Q / n =
        (partitionEntropy μ (iterateJoin T P n) + n * c + 2 * m * partitionEntropy μ Q) / n := by
      field_simp
    rw [he]
    exact div_le_div_of_nonneg_right h hn'.le

end Window

open MathlibExt.Dynamics.KolmogorovSinaiWanted (partitionEntropy_join_sub_le) in
/-- Let `μ` be a probability measure, `r` a natural number and `γ > 0`. There is `σ > 0` with the
following property. Let `R` be a measurable partition into `r` sets, `W` a finite partition of the
space into measurable sets and `E` a set with `μ (R i \ E) < σ` for every `i`, and suppose that
within `E` each piece of `W` meets at most one piece of `R`. Then the conditional entropy `H(R ∨ W)
- H(W)` is less than `γ`. -/
theorem exists_forall_partitionEntropy_join_sub_lt (μ : Measure α) [IsProbabilityMeasure μ] (r : ℕ)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ σ : ℝ≥0∞, σ ≠ 0 ∧ ∀ R : Fin r → Set α, IsMeasurablePartition μ R →
      ∀ {κ : Type} [Fintype κ] (W : κ → Set α), (∀ w, MeasurableSet (W w)) →
      Pairwise (Function.onFun Disjoint W) → (⋃ w, W w) = Set.univ →
      ∀ E : Set α, (∀ i, μ (R i \ E) < σ) →
      (∀ w i k, (W w ∩ E ∩ R i).Nonempty → (W w ∩ E ∩ R k).Nonempty → i = k) →
      partitionEntropy μ (fun p : Fin r × κ ↦ R p.1 ∩ W p.2) - partitionEntropy μ W < γ := by
  classical
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    refine ⟨1, one_ne_zero, fun R hR ↦ ?_⟩
    have h1 := hR.measure_compl_iUnion
    simp at h1
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  set L : ℝ := Real.log (Fintype.card (Fin r × Fin r)) with hL
  set F : ℝ → ℝ := fun x ↦ x + Real.negMulLog x + x * L with hF
  have hFc : Continuous F :=
    (continuous_id.add Real.continuous_negMulLog).add (continuous_id.mul continuous_const)
  obtain ⟨σ, hσ, hσF⟩ := Metric.continuous_iff.1 hFc 0 γ hγ
  have hF0 : F 0 = 0 := by simp [hF]
  refine ⟨ENNReal.ofReal (σ / (2 * r)), ?_, fun R hR κ _ W hWm hWd hWu E hE huniq ↦ ?_⟩
  · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  -- `η` is the coarsening of `W` read off from the determined pieces
  set f : κ → Fin r := fun w ↦
    if h : ∃ i, (W w ∩ E ∩ R i).Nonempty then h.choose else ⟨0, hr⟩ with hf
  set η : Fin r → Set α := fun i ↦ ⋃ (w : κ) (_ : f w = i), W w with hη
  have hWη : ∀ w, W w ⊆ η (f w) := fun w x hx ↦ Set.mem_iUnion₂.2 ⟨w, rfl, hx⟩
  have hηW : ∀ k w, η k ∩ W w = if k = f w then W w else ∅ := by
    intro k w
    split_ifs with hk
    · rw [hk]
      exact Set.inter_eq_right.2 (hWη w)
    · refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
      obtain ⟨w', hw', hxw'⟩ := Set.mem_iUnion₂.1 hx.1
      have hww : w' = w := by
        by_contra hne
        exact Set.disjoint_left.1 (hWd hne) hxw' hx.2
      exact hk (hww ▸ hw').symm
  have hRη : ∀ i, R i ∩ E ⊆ η i := by
    intro i x hx
    obtain ⟨w, hxw⟩ := Set.mem_iUnion.1 (hWu ▸ Set.mem_univ x)
    have hex : ∃ i, (W w ∩ E ∩ R i).Nonempty := ⟨i, x, ⟨hxw, hx.2⟩, hx.1⟩
    have hfw : f w = i := by
      simp only [hf, hex, ↓reduceDIte]
      exact huniq w _ _ hex.choose_spec ⟨x, ⟨hxw, hx.2⟩, hx.1⟩
    exact hfw ▸ hWη w hxw
  have hηm : ∀ i, MeasurableSet (η i) := fun i ↦
    MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦ hWm w
  have hηp : IsMeasurablePartition μ η := by
    refine ⟨hηm, fun i k hik ↦ ?_, ?_⟩
    · refine (Set.disjoint_left.2 fun x hxi hxk ↦ ?_).aedisjoint
      obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.1 hxi
      obtain ⟨w', hw', hxw'⟩ := Set.mem_iUnion₂.1 hxk
      have hww : w = w' := by
        by_contra hne
        exact Set.disjoint_left.1 (hWd hne) hxw hxw'
      exact hik (hw ▸ hww ▸ hw')
    · have : (⋃ i, η i) = Set.univ := by
        refine Set.eq_univ_of_forall fun x ↦ ?_
        obtain ⟨w, hxw⟩ := Set.mem_iUnion.1 (hWu ▸ Set.mem_univ x)
        exact Set.mem_iUnion.2 ⟨f w, hWη w hxw⟩
      simp [this]
  have hWp : IsMeasurablePartition μ W :=
    isMeasurablePartition_of_exact μ hWm hWd hWu
  -- Fano's bound for `R` against `η`
  have hfano := partitionEntropy_join_sub_le (μ := μ) hR hηp (g := id) Function.injective_id
  set S : ℝ := ∑ i, (μ (R i \ η i)).toReal with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ ENNReal.toReal_nonneg
  have hSσ : S < σ := by
    have hle : ∀ i, (μ (R i \ η i)).toReal ≤ σ / (2 * r) := by
      intro i
      have h1 : R i \ η i ⊆ R i \ E := fun x hx ↦ ⟨hx.1, fun hxE ↦ hx.2 (hRη i ⟨hx.1, hxE⟩)⟩
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono h1).trans (hE i).le)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h3
    calc S ≤ ∑ _i : Fin r, σ / (2 * r) := Finset.sum_le_sum fun i _ ↦ hle i
      _ = σ / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ < σ := half_lt_self hσ
  have hFS : F S < γ := by
    have h := hσF S (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hS0]; exact hSσ)
    rw [hF0, Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hfano' : partitionEntropy μ (fun p : Fin r × Fin r ↦ R p.1 ∩ η p.2) -
      partitionEntropy μ η < γ := lt_of_le_of_lt hfano hFS
  -- conditioning on the finer `W` gives less
  have hηd : Pairwise (Function.onFun Disjoint η) := by
    intro i k hik
    refine Set.disjoint_left.2 fun x hxi hxk ↦ ?_
    obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.1 hxi
    have h := hηW k w
    have hx : x ∈ η k ∩ W w := ⟨hxk, hxw⟩
    rw [h, ite_eq_right_iff.2 fun h' ↦ absurd (hw ▸ h'.symm) hik] at hx
    exact hx
  exact lt_of_le_of_lt (condEntropy_le_of_refines hR hηm hηd hWp f hWη) hfano'

section SmallSets

open Metric

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Fine partitions approximate a given one. Let `μ` be a Borel probability measure on a metric
space, carried by a compact set `K₀`, let `R` be a finite measurable partition and `γ > 0`. There is
`ε₁ > 0` such that `H(R ∨ Q) - H(Q) < γ` for every finite partition `Q` of the space into measurable
sets in which any two points of `K₀` in the same piece are at distance less than `ε₁`. -/
theorem exists_partitionEntropy_join_sub_lt (μ : Measure Z) [IsProbabilityMeasure μ]
    {K₀ : Set Z} (hK₀ : IsCompact K₀) (hμK : μ K₀ = 1) {r : ℕ} {R : Fin r → Set Z}
    (hR : IsMeasurablePartition μ R) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε₁ > 0, ∀ (s : ℕ) (Q : Fin s → Set Z), (∀ j, MeasurableSet (Q j)) →
      Pairwise (Function.onFun Disjoint Q) → (⋃ j, Q j) = Set.univ →
      (∀ j, ∀ z ∈ Q j ∩ K₀, ∀ w ∈ Q j ∩ K₀, dist z w < ε₁) →
      partitionEntropy μ (fun p : Fin r × Fin s ↦ R p.1 ∩ Q p.2) - partitionEntropy μ Q < γ := by
  classical
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      have h1 := hR.measure_compl_iUnion
      simp at h1
    · exact h
  obtain ⟨σ, hσ, hcore⟩ := exists_forall_partitionEntropy_join_sub_lt μ r hγ
  have hKc : μ K₀ᶜ = 0 := (prob_compl_eq_zero_iff hK₀.isClosed.measurableSet).2 hμK
  set D : Fin r → Set Z := fun i ↦ (R i ∩ K₀) \ ⋃ k ∈ Finset.univ.erase i, R k with hD
  have hDm : ∀ i, MeasurableSet (D i) := fun i ↦
    ((hR.measurableSet i).inter hK₀.isClosed.measurableSet).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hR.measurableSet k)
  have hRD : ∀ i, μ (R i \ D i) = 0 := by
    intro i
    refine measure_mono_null (t := K₀ᶜ ∪ ⋃ k ∈ Finset.univ.erase i, R i ∩ R k) ?_ ?_
    · intro x hx
      by_cases hxK : x ∈ K₀
      · right
        have hx2 : x ∈ ⋃ k ∈ Finset.univ.erase i, R k := by
          by_contra hc
          exact hx.2 ⟨⟨hx.1, hxK⟩, hc⟩
        obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 hx2
        exact Set.mem_iUnion₂.2 ⟨k, hk, hx.1, hxk⟩
      · exact Or.inl hxK
    · refine measure_union_null hKc (measure_biUnion_null_iff (Set.to_countable _) |>.2
        fun k hk ↦ ?_)
      exact hR.aedisjoint (Ne.symm (Finset.ne_of_mem_erase hk))
  choose C hCD hCc hCμ using fun i ↦ (hDm i).exists_isClosed_sdiff_lt (μ := μ)
    (measure_ne_top μ _) hσ
  have hCK : ∀ i, C i ⊆ K₀ := fun i x hx ↦ ((hCD i hx).1).2
  have hCcomp : ∀ i, IsCompact (C i) := fun i ↦ hK₀.of_isClosed_subset (hCc i) (hCK i)
  -- a point of `C i` lies in no other piece of `R`
  have hCR : ∀ i k x, x ∈ C i → x ∈ R k → i = k := by
    intro i k x hxi hxk
    by_contra hik
    exact (hCD i hxi).2 (Set.mem_iUnion₂.2
      ⟨k, Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ _⟩, hxk⟩)
  have hρ : ∀ p : Fin r × Fin r, ∃ ρ : ℝ, 0 < ρ ∧
      (p.1 ≠ p.2 → ∀ x ∈ C p.1, ∀ y ∈ C p.2, ρ ≤ dist x y) := by
    rintro ⟨i, k⟩
    by_cases hik : i = k
    · exact ⟨1, one_pos, fun h ↦ absurd hik h⟩
    · obtain ⟨ρ, hρ0, hρ⟩ := Metric.exists_pos_forall_lt_edist (hCcomp i) (hCc k)
        (Set.disjoint_left.2 fun x hxi hxk ↦ hik (hCR i k x hxi (hCD k hxk).1.1))
      refine ⟨ρ, by exact_mod_cast hρ0, fun _ x hx y hy ↦ ?_⟩
      have := hρ x hx y hy
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at this
      exact this.1.le
  choose ρ hρ0 hρsep using hρ
  have : Nonempty (Fin r × Fin r) := ⟨(⟨0, hr⟩, ⟨0, hr⟩)⟩
  obtain ⟨p₀, hp₀⟩ := Finite.exists_min ρ
  refine ⟨ρ p₀, hρ0 p₀, fun s Q hQm hQd hQu hQdiam ↦
    hcore R hR Q hQm hQd hQu (⋃ i, C i) (fun i ↦ ?_) ?_⟩
  · have h1 : R i \ ⋃ i, C i ⊆ (R i \ D i) ∪ (D i \ C i) := by
      intro x hx
      by_cases hxD : x ∈ D i
      · exact Or.inr ⟨hxD, fun hxC ↦ hx.2 (Set.mem_iUnion.2 ⟨i, hxC⟩)⟩
      · exact Or.inl ⟨hx.1, hxD⟩
    calc μ (R i \ ⋃ i, C i) ≤ μ (R i \ D i) + μ (D i \ C i) :=
          (measure_mono h1).trans (measure_union_le _ _)
      _ = μ (D i \ C i) := by rw [hRD, zero_add]
      _ < σ := hCμ i
  · rintro j i k ⟨x, ⟨hxQ, hxC⟩, hxR⟩ ⟨y, ⟨hyQ, hyC⟩, hyR⟩
    obtain ⟨i', hxC⟩ := Set.mem_iUnion.1 hxC
    obtain ⟨k', hyC⟩ := Set.mem_iUnion.1 hyC
    obtain rfl := hCR i' i x hxC hxR
    obtain rfl := hCR k' k y hyC hyR
    by_contra hik
    have h1 := hQdiam j x ⟨hxQ, hCK _ hxC⟩ y ⟨hyQ, hCK _ hyC⟩
    have h2 := hρsep (i', k') hik x hxC y hyC
    linarith [hp₀ (i', k')]

end SmallSets

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
