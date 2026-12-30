/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to TWO-MACHINE MULTIPURPOSE-MACHINE SCHEDULING WITH CHAINS AND UNIT TIMES

This module proves, in the namespace
`MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespan`, the
theorem `satDec_polyManyOneRed_multipurposeParallelTwoMachinesUnitChainsMakespan`: SAT reduces to
`PMPM2|chains; pᵢ = 1|C_max` in polynomial time.

The map is the repository's reduction of SAT to 3-PARTITION with small numbers
(`satDec_polyManyOneRed_threePartition_bounded` in the namespace
`MetaMathlibExt.Complexity.NPComplete.ThreePartition`), followed by a reduction of 3-PARTITION
derived here, in which every job has one eligible machine. The numbers of the 3-PARTITION instances
are at most a polynomial in the length of the input, so the number of unit jobs may be polynomial in
these numbers.

Let `a₀, …, aₙ₋₁` and the target `B` be numbers that are at most `P`, and let `m = ⌊n / 3⌋`,
`S = n * P + P + 1`, `D = 3 * S + B` and `W = 2 * (S + P)`. Number `aⱼ` gives a chain of `W` jobs:
`S + aⱼ` jobs for the first machine, then `S + aⱼ` jobs for the second machine, then the remaining
jobs for the first machine. One more chain has `n * W` jobs, which is also the bound on the
makespan, so this chain has a job in every slot; its jobs alternate between `D` jobs for the second
machine and `D` jobs for the first machine, `m` times each, and the rest are for the second machine.
There are `2 * (n * W)` jobs, so both machines are always busy. This forces the chains that run
their first `S + aⱼ` jobs in a period of `2 * D` slots to have values `S + aⱼ` of sum `D`, which
means three numbers of sum `B`. In particular, a schedule exists only if `n` is a multiple of `3`.

Source:
J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor
tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994), 259-272,
doi:10.1016/0166-218X(94)90012-4, Theorem 2.7;
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (multi-purpose
machines), Section 10.1 (`PMPM2|pᵢ = 1; chains|C_max`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespan

open Finset

/-! ### The scheduling instance

There are `n + 1` chains with `2 * (n * W)` jobs together, and the bound on the makespan is `n * W`.
Chain `j < n` has the `W` jobs `j * W + p` with `p < W`: first `A j` jobs for machine `1`, then
`A j` jobs for machine `2`, then `W - 2 * A j` jobs for machine `1`. The filler chain has the
`n * W` jobs `n * W + x`. During each of the first `m` periods of `2 * D` slots, its job `x` is for
machine `2` in the first half of the period and for machine `1` in the second half; after these
periods it is for machine `2`. -/

-- The machine, `1` or `2`, of job `i`.
private def machine (n W m D : ℕ) (A : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < n * W then
    if i % W < A (i / W) then 1 else if i % W < 2 * A (i / W) then 2 else 1
  else if i - n * W < m * (2 * D) then if (i - n * W) % (2 * D) < D then 2 else 1 else 2

-- The start times `s` form a schedule with makespan at most `n * W`: jobs of one machine do not
-- share a slot, and consecutive jobs of a chain are processed in order.
private structure IsPacking (n W : ℕ) (M s : ℕ → ℕ) : Prop where
  lt : ∀ i < 2 * (n * W), s i < n * W
  inj : ∀ i < 2 * (n * W), ∀ j < 2 * (n * W), M i = M j → s i = s j → i = j
  arc : ∀ i, i + 1 < 2 * (n * W) → i / W = (i + 1) / W ∨ n * W ≤ i → s i < s (i + 1)

section Numbering

variable {n W m D : ℕ} {A : ℕ → ℕ}

private theorem job_div {j p : ℕ} (hp : p < W) : (j * W + p) / W = j := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp, Nat.zero_add]

private theorem job_mod {j p : ℕ} (hp : p < W) : (j * W + p) % W = p := by
  rw [Nat.mul_add_mod_of_lt hp]

private theorem job_lt {j p : ℕ} (hj : j < n) (hp : p < W) : j * W + p < n * W := by
  rwa [← Nat.div_lt_iff_lt_mul (by omega), job_div hp]

private theorem machine_chain {j p : ℕ} (hj : j < n) (hp : p < W) :
    machine n W m D A (j * W + p) = if p < A j then 1 else if p < 2 * A j then 2 else 1 := by
  rw [machine, ite_eq_left (job_lt hj hp), job_div hp, job_mod hp]

private theorem machine_filler (x : ℕ) : machine n W m D A (n * W + x) =
    if x < m * (2 * D) then if x % (2 * D) < D then 2 else 1 else 2 := by
  rw [machine, ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem machine_eq (i : ℕ) : machine n W m D A i = 1 ∨ machine n W m D A i = 2 := by
  unfold machine
  split_ifs <;> simp

-- The first halves of `t` periods of length `2 * D` have `t * D` slots.
private theorem card_firstHalves (D t : ℕ) :
    #{x ∈ range (t * (2 * D)) | x % (2 * D) < D} = t * D := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : ∑ x ∈ range (2 * D), (if (t * (2 * D) + x) % (2 * D) < D then 1 else 0) = D := by
      rw [sum_congr rfl fun x hx => by rw [job_mod (mem_range.mp hx)], ← card_filter]
      rw [show {x ∈ range (2 * D) | x < D} = range D by ext x; simp; omega, card_range]
    rw [card_filter] at ih ⊢
    rw [Nat.succ_mul, sum_range_add, ih, h, Nat.succ_mul]

-- So do the second halves.
private theorem card_secondHalves (D t : ℕ) :
    #{x ∈ range (t * (2 * D)) | ¬ x % (2 * D) < D} = t * D := by
  have h := card_filter_add_card_filter_not (s := range (t * (2 * D))) (fun x => x % (2 * D) < D)
  rw [card_firstHalves, card_range] at h
  have : t * (2 * D) = t * D + t * D := by ring
  omega

end Numbering

/-! ### From a schedule to a partition

The filler chain has as many jobs as there are slots, so its job `x` runs in slot `x`. There are
twice as many jobs as slots, so both machines are busy in every slot. In the first `t` periods the
filler chain leaves `t * D` slots free on each machine. The chains that complete their first `A j`
jobs in these periods have at most `t * D` such jobs, and only these chains can use the free slots
of machine `2`, all of which are used. So the values `A j` of these chains sum to `t * D`. -/

section Forward

variable {n W m D : ℕ} {A : ℕ → ℕ} {s : ℕ → ℕ}

-- There are `∑ j ∈ H, (hi j - lo j)` jobs `j * W + p` with `j ∈ H` and `lo j ≤ p < hi j`.
private theorem card_jobs (H : Finset ℕ) {lo hi : ℕ → ℕ} (hhi : ∀ j ∈ H, hi j ≤ W) :
    #((H.sigma fun j => Ico (lo j) (hi j)).image fun x => x.1 * W + x.2) =
      ∑ j ∈ H, (hi j - lo j) := by
  rw [card_image_of_injOn, card_sigma, sum_congr rfl fun j _ => Nat.card_Ico _ _]
  rintro ⟨j, p⟩ h ⟨j', p'⟩ h' e
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Ico] at h h' e
  have hp : p < W := h.2.2.trans_le (hhi j h.1)
  have hp' : p' < W := h'.2.2.trans_le (hhi j' h'.1)
  obtain rfl : j = j' := by rw [← job_div (j := j) hp, e, job_div hp']
  obtain rfl : p = p' := by omega
  rfl

-- A schedule splits the chains into `m` groups whose values `A j` sum to `D`.
private theorem exists_partition (hA : ∀ j < n, 0 < A j ∧ 2 * A j ≤ W) (hm : m * (2 * D) ≤ n * W)
    (h : IsPacking n W (machine n W m D A) s) :
    ∃ g : ℕ → ℕ, (∀ j < n, g j < m) ∧ ∀ t < m, ∑ j ∈ range n with g j = t, A j = D := by
  have mono {j p p' : ℕ} (hj : j < n) (hpp' : p < p') (hp' : p' < W) :
      s (j * W + p) < s (j * W + p') := by
    induction p', hpp' using Nat.le_induction with
    | base =>
      have := job_lt hj hp'
      exact h.arc _ (by omega) (.inl ((job_div (by omega)).trans (job_div (p := p + 1) hp').symm))
    | succ p' hp ih =>
      have := job_lt hj hp'
      exact (ih (by omega)).trans
        (h.arc _ (by omega) (.inl ((job_div (by omega)).trans (job_div (p := p' + 1) hp').symm)))
  -- The filler chain has a job in every slot.
  have filler {x : ℕ} (hx : x < n * W) : s (n * W + x) = x := by
    have up (d y : ℕ) (hy : y + d < n * W) : s (n * W + y) + d ≤ s (n * W + (y + d)) := by
      induction d with
      | zero => rfl
      | succ d ih =>
        have := h.arc (n * W + (y + d)) (by omega) (.inr (by omega))
        have := ih (by omega)
        rw [← Nat.add_assoc y d 1, ← Nat.add_assoc (n * W)]
        omega
    have h₁ := up x 0 (by omega)
    have h₂ := up (n * W - 1 - x) x (by omega)
    have h₃ := h.lt (n * W + (x + (n * W - 1 - x))) (by omega)
    rw [Nat.zero_add] at h₁
    omega
  -- Both machines are busy in every slot.
  have busy {k : ℕ} (hk : k = 1 ∨ k = 2) :
      ({i ∈ range (2 * (n * W)) | machine n W m D A i = k}).image s = range (n * W) := by
    have card (k : ℕ) : #(({i ∈ range (2 * (n * W)) | machine n W m D A i = k}).image s) =
        #{i ∈ range (2 * (n * W)) | machine n W m D A i = k} :=
      card_image_of_injOn fun i hi j hj e => by
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi hj
        exact h.inj i hi.1 j hj.1 (hi.2.trans hj.2.symm) e
    have sub (k : ℕ) : ({i ∈ range (2 * (n * W)) | machine n W m D A i = k}).image s ⊆
        range (n * W) := image_subset_iff.mpr fun i hi =>
      mem_range.mpr (h.lt i (mem_range.mp (mem_filter.mp hi).1))
    have tot := card_filter_add_card_filter_not (s := range (2 * (n * W)))
      (fun i => machine n W m D A i = 1)
    have two : ({i ∈ range (2 * (n * W)) | ¬ machine n W m D A i = 1} : Finset ℕ) =
        {i ∈ range (2 * (n * W)) | machine n W m D A i = 2} := filter_congr fun i _ => by
      rcases machine_eq (n := n) (W := W) (m := m) (D := D) (A := A) i with h | h <;> simp [h]
    rw [two, card_range] at tot
    have h₁ := card_le_card (sub 1)
    have h₂ := card_le_card (sub 2)
    refine eq_of_subset_of_card_le (sub k) ?_
    rw [card, card_range] at h₁ h₂
    rw [card, card_range]
    rcases hk with rfl | rfl <;> omega
  -- The slot of the last job that chain `j` has at the front of the first machine.
  let e (j : ℕ) : ℕ := s (j * W + (A j - 1))
  have total {t : ℕ} (ht : t ≤ m) : ∑ j ∈ range n with e j < t * (2 * D), A j = t * D := by
    have htm : t * (2 * D) ≤ n * W := (Nat.mul_le_mul_right _ ht).trans hm
    let H : Finset ℕ := {j ∈ range n | e j < t * (2 * D)}
    have hH {j : ℕ} (hj : j ∈ H) : j < n ∧ e j < t * (2 * D) := by simpa [H] using hj
    change ∑ j ∈ H, A j = t * D
    apply le_antisymm
    · -- The first machine.
      let X := (H.sigma fun j => Ico 0 (A j)).image fun x => x.1 * W + x.2
      let Y := ({x ∈ range (t * (2 * D)) | ¬ x % (2 * D) < D}).image (n * W + ·)
      have hX : ∀ i ∈ X, i < n * W ∧ machine n W m D A i = 1 ∧ s i < t * (2 * D) := by
        intro i hi
        obtain ⟨⟨j, p⟩, hx, rfl⟩ := mem_image.mp hi
        obtain ⟨hj, hp⟩ := mem_sigma.mp hx
        obtain ⟨hj, hjt⟩ := hH hj
        have hp := (mem_Ico.mp hp).2
        dsimp only at hj hp ⊢
        have := hA j hj
        refine ⟨job_lt hj (by omega), by rw [machine_chain hj (by omega), ite_eq_left hp], ?_⟩
        rcases (Nat.le_sub_one_of_lt hp).eq_or_lt with h | h
        · rwa [h]
        · exact (mono hj h (by omega)).trans hjt
      have hY : ∀ i ∈ Y, n * W ≤ i ∧ i < 2 * (n * W) ∧ machine n W m D A i = 1 ∧
          s i < t * (2 * D) := by
        intro i hi
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
        obtain ⟨hx, hx'⟩ := mem_filter.mp hx
        have hx := mem_range.mp hx
        rw [machine_filler, ite_eq_left (hx.trans_le (Nat.mul_le_mul_right _ ht)), ite_eq_right hx',
          filler (by omega)]
        exact ⟨by omega, by omega, rfl, hx⟩
      have hc : #(X ∪ Y) ≤ t * (2 * D) := by
        rw [← card_range (t * (2 * D))]
        refine card_le_card_of_injOn s (fun i hi => ?_) fun i hi i' hi' e => ?_
        · rcases mem_union.mp hi with hi | hi
          · exact mem_range.mpr (hX i hi).2.2
          · exact mem_range.mpr (hY i hi).2.2.2
        · have key : ∀ i ∈ X ∪ Y, i < 2 * (n * W) ∧ machine n W m D A i = 1 := by
            intro i hi
            rcases mem_union.mp hi with hi | hi
            · exact ⟨by have := (hX i hi).1; omega, (hX i hi).2.1⟩
            · exact ⟨(hY i hi).2.1, (hY i hi).2.2.1⟩
          exact h.inj i (key i hi).1 i' (key i' hi').1 ((key i hi).2.trans (key i' hi').2.symm) e
      rw [card_union_of_disjoint (disjoint_left.mpr fun i hi hi' => by
        have := (hX i hi).1; have := (hY i hi').1; omega), card_jobs _ fun j hj => by
          have := hA j (hH hj).1; omega,
        card_image_of_injective _ (add_right_injective _), card_secondHalves] at hc
      simp only [Nat.sub_zero] at hc
      have : t * (2 * D) = t * D + t * D := by ring
      omega
    · -- The second machine.
      have hc : range (t * (2 * D)) ⊆
          ((H.sigma fun j => Ico (A j) (2 * A j)).image (fun x => x.1 * W + x.2) ∪
            ({x ∈ range (t * (2 * D)) | x % (2 * D) < D}).image (n * W + ·)).image s := by
        intro x hx
        have hx := mem_range.mp hx
        have hx' : x ∈ range (n * W) := mem_range.mpr (by omega)
        rw [← busy (.inr rfl)] at hx'
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx'
        obtain ⟨hi, hM⟩ := mem_filter.mp hi
        have hi := mem_range.mp hi
        refine mem_image_of_mem _ (mem_union.mpr ?_)
        rcases lt_or_ge i (n * W) with hlt | hge
        · have hW : 0 < W := Nat.pos_of_ne_zero fun h => by simp [h] at hlt
          have hj : i / W < n := (Nat.div_lt_iff_lt_mul hW).mpr hlt
          have hp : i % W < W := Nat.mod_lt _ hW
          have hij : i / W * W + i % W = i := Nat.div_add_mod' i W
          refine .inl (mem_image.mpr ⟨⟨i / W, i % W⟩, ?_, hij⟩)
          rw [← hij, machine_chain hj hp] at hM
          have hA := hA _ hj
          have hp' : A (i / W) ≤ i % W ∧ i % W < 2 * A (i / W) := by
            split_ifs at hM <;> omega
          refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hj, ?_⟩, mem_Ico.mpr hp'⟩
          refine lt_trans ?_ hx
          have := mono hj (show A (i / W) - 1 < i % W by omega) hp
          rwa [hij] at this
        · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hge
          have hxW : x < n * W := by omega
          rw [filler hxW] at hx
          rw [machine_filler, ite_eq_left (hx.trans_le (Nat.mul_le_mul_right _ ht))] at hM
          refine .inr (mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hx, ?_⟩))
          by_contra hn
          simp [hn] at hM
      have hc := (card_le_card hc).trans (card_image_le.trans (card_union_le _ _))
      rw [card_range, card_jobs _ fun j hj => (hA j (hH hj).1).2,
        card_image_of_injective _ (add_right_injective _), card_firstHalves,
        sum_congr (g := fun j => A j) rfl fun j _ => by omega] at hc
      have : t * (2 * D) = t * D + t * D := by ring
      omega
  -- The second machine processes only filler jobs after the `m` periods.
  have early {j : ℕ} (hj : j < n) : e j < m * (2 * D) := by
    have hAj := hA j hj
    by_contra hn
    have h₁ := mono hj (show A j - 1 < 2 * A j - 1 by omega) (by omega)
    have hlt := job_lt hj (show 2 * A j - 1 < W by omega)
    have h₂ := h.lt (j * W + (2 * A j - 1)) (by omega)
    have h₃ := h.inj (j * W + (2 * A j - 1)) (by omega) (n * W + s (j * W + (2 * A j - 1)))
      (by omega) (by
        rw [machine_chain hj (by omega), machine_filler, ite_eq_right (by omega),
          ite_eq_left (by omega), ite_eq_right (by dsimp only [e] at hn; omega)]) (filler h₂).symm
    omega
  have hD {j : ℕ} (hj : j < n) : 0 < 2 * D := by
    refine Nat.pos_of_ne_zero fun h => ?_
    have := early hj
    simp [h] at this
  refine ⟨fun j => e j / (2 * D), fun j hj => (Nat.div_lt_iff_lt_mul (hD hj)).mpr (early hj),
    fun t ht => ?_⟩
  have h₁ := total (t := t + 1) (by omega)
  have h₂ := total ht.le
  have split : ∑ j ∈ range n with e j < (t + 1) * (2 * D), A j =
      ∑ j ∈ range n with e j < t * (2 * D), A j + ∑ j ∈ range n with e j / (2 * D) = t, A j := by
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have h2D := hD (mem_range.mp hj)
    simp only [← Nat.div_lt_iff_lt_mul h2D]
    split_ifs <;> omega
  have h₃ : (t + 1) * D = t * D + D := Nat.succ_mul t D
  dsimp only
  omega

end Forward

/-! ### From a partition to a schedule

The chains of group `t` run their jobs for machine `1` one after the other in the first half of
period `t`, and their next jobs for machine `2` in the same order in the second half. The remaining
jobs of all chains run one after the other after the `m` periods. -/

section Backward

variable {n W m D : ℕ} {A : ℕ → ℕ}

-- The total width of the intervals of `F` that come before the interval `j`.
private def before (F : Finset ℕ) (w : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ F with i < j, w i

private theorem before_add_le {F : Finset ℕ} {w : ℕ → ℕ} {j : ℕ} (hj : j ∈ F) :
    before F w j + w j ≤ ∑ i ∈ F, w i := by
  rw [before, Nat.add_comm, ← sum_insert (by simp)]
  exact sum_le_sum_of_subset (insert_subset hj (filter_subset _ _))

private theorem before_add_le_before {F : Finset ℕ} {w : ℕ → ℕ} {j j' : ℕ} (hj : j ∈ F)
    (h : j < j') : before F w j + w j ≤ before F w j' := by
  rw [before, Nat.add_comm, ← sum_insert (by simp)]
  refine sum_le_sum_of_subset (insert_subset (mem_filter.mpr ⟨hj, h⟩) fun i hi => ?_)
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans h⟩

-- Intervals laid one after the other do not overlap.
private theorem before_inj {F : Finset ℕ} {w : ℕ → ℕ} {j j' p p' : ℕ} (hj : j ∈ F) (hj' : j' ∈ F)
    (hp : p < w j) (hp' : p' < w j') (h : before F w j + p = before F w j' + p') :
    j = j' ∧ p = p' := by
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · have := before_add_le_before (w := w) hj hlt
    omega
  · exact ⟨rfl, by omega⟩
  · have := before_add_le_before (w := w) hj' hlt
    omega

-- The slot of the `p`-th job of chain `j`.
private def slot (n W m D : ℕ) (A g : ℕ → ℕ) (j p : ℕ) : ℕ :=
  if p < 2 * A j then
    g j * (2 * D) + (if p < A j then 0 else D) +
      (before {i ∈ range n | g i = g j} A j + if p < A j then p else p - A j)
  else m * (2 * D) + (before (range n) (fun i => W - 2 * A i) j + (p - 2 * A j))

-- A partition of the chains into `m` groups whose values `A j` sum to `D` gives a schedule.
private theorem exists_packing {g : ℕ → ℕ} (hA : ∀ j < n, 2 * A j ≤ W)
    (hg : ∀ j < n, g j < m) (hs : ∀ t < m, ∑ j ∈ range n with g j = t, A j = D) :
    ∃ s, IsPacking n W (machine n W m D A) s := by
  have total : ∑ j ∈ range n, A j = m * D := by
    rw [← sum_fiberwise_of_maps_to (t := range m) (g := g) fun j hj =>
      mem_range.mpr (hg j (mem_range.mp hj)), sum_congr rfl fun t ht => hs t (mem_range.mp ht)]
    simp
  have rest : m * (2 * D) + ∑ j ∈ range n, (W - 2 * A j) = n * W := by
    rw [show m * (2 * D) = ∑ j ∈ range n, 2 * A j by rw [← Finset.mul_sum, total]; ring,
      ← sum_add_distrib, sum_congr rfl fun j hj => Nat.add_sub_of_le (hA j (mem_range.mp hj))]
    simp
  have mem {j : ℕ} (hj : j < n) : j ∈ ({i ∈ range n | g i = g j} : Finset ℕ) := by simpa using hj
  have room {j : ℕ} (hj : j < n) : before {i ∈ range n | g i = g j} A j + A j ≤ D :=
    (before_add_le (mem hj)).trans_eq (hs _ (hg j hj))
  have period {t : ℕ} (ht : t < m) : t * (2 * D) + 2 * D ≤ m * (2 * D) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ ht
  -- The three parts of a chain.
  have one {j p : ℕ} (hp : p < A j) : slot n W m D A g j p =
      g j * (2 * D) + (before {i ∈ range n | g i = g j} A j + p) := by
    simp [slot, hp, show p < 2 * A j by omega]
  have two {j p : ℕ} (hp : A j ≤ p) (hp' : p < 2 * A j) : slot n W m D A g j p =
      g j * (2 * D) + (D + (before {i ∈ range n | g i = g j} A j + (p - A j))) := by
    simp [slot, hp', Nat.not_lt.mpr hp, Nat.add_assoc]
  have three {j p : ℕ} (hp : 2 * A j ≤ p) : slot n W m D A g j p =
      m * (2 * D) + (before (range n) (fun i => W - 2 * A i) j + (p - 2 * A j)) := by
    simp [slot, Nat.not_lt.mpr hp]
  have last {j : ℕ} (hj : j < n) : m * (2 * D) +
      (before (range n) (fun i => W - 2 * A i) j + (W - 2 * A j)) ≤ n * W := by
    rw [← rest]
    exact Nat.add_le_add_left
      (before_add_le (w := fun i => W - 2 * A i) (mem_range.mpr hj)) _
  -- A chain job of the first two parts has the period of its group.
  have early {j r : ℕ} (hj : j < n) (hr : r < 2 * D) : g j * (2 * D) + r < m * (2 * D) := by
    have := period (hg j hj)
    omega
  have group {j j' r r' : ℕ} (hr : r < 2 * D) (hr' : r' < 2 * D)
      (h : g j * (2 * D) + r = g j' * (2 * D) + r') : g j = g j' ∧ r = r' := by
    have : g j = g j' := by rw [← job_div (j := g j) hr, h, job_div hr']
    exact ⟨this, by rw [this] at h; omega⟩
  have chain_inj {j p j' p' : ℕ} (hj : j < n) (hj' : j' < n) (hp : p < W) (hp' : p' < W)
      (hM : machine n W m D A (j * W + p) = machine n W m D A (j' * W + p'))
      (h : slot n W m D A g j p = slot n W m D A g j' p') : j = j' ∧ p = p' := by
    rw [machine_chain hj hp, machine_chain hj' hp'] at hM
    have hr := room hj
    have hr' := room hj'
    rcases lt_or_ge p (A j) with h₁ | h₁
    · rcases lt_or_ge p' (A j') with h₁' | h₁'
      · rw [one h₁, one h₁'] at h
        obtain ⟨e, h⟩ := group (by omega) (by omega) h
        rw [e] at h
        exact before_inj (e ▸ mem hj) (mem hj') h₁ h₁' h
      · have h₂' : 2 * A j' ≤ p' := by
          by_contra hn
          simp [h₁, Nat.not_lt.mpr h₁', Nat.not_le.mp hn] at hM
        rw [one h₁, three h₂'] at h
        have := early hj (r := before {i ∈ range n | g i = g j} A j + p) (by omega)
        omega
    rcases lt_or_ge p (2 * A j) with h₂ | h₂
    · have h₁' : A j' ≤ p' := by
        by_contra hn
        simp [h₂, Nat.not_lt.mpr h₁, Nat.not_le.mp hn] at hM
      have h₂' : p' < 2 * A j' := by
        by_contra hn
        simp [h₂, Nat.not_lt.mpr h₁, Nat.not_lt.mpr h₁', hn] at hM
      rw [two h₁ h₂, two h₁' h₂'] at h
      obtain ⟨e, h⟩ := group (by omega) (by omega) h
      rw [e] at h
      have := before_inj (p := p - A j) (p' := p' - A j') (e ▸ mem hj) (mem hj') (by omega)
        (by omega) (Nat.add_left_cancel h)
      obtain ⟨rfl, _⟩ := this
      exact ⟨rfl, by omega⟩
    · rcases lt_or_ge p' (A j') with h₁' | h₁'
      · rw [one h₁', three h₂] at h
        have := early hj' (r := before {i ∈ range n | g i = g j'} A j' + p') (by omega)
        omega
      · have h₂' : 2 * A j' ≤ p' := by
          by_contra hn
          simp [Nat.not_lt.mpr h₁, Nat.not_lt.mpr h₂, Nat.not_lt.mpr h₁', Nat.not_le.mp hn] at hM
        rw [three h₂, three h₂'] at h
        have := before_inj (w := fun i => W - 2 * A i) (p := p - 2 * A j) (p' := p' - 2 * A j')
          (mem_range.mpr hj) (mem_range.mpr hj') (by omega) (by omega) (Nat.add_left_cancel h)
        obtain ⟨rfl, _⟩ := this
        exact ⟨rfl, by omega⟩
  have chain_filler {j p : ℕ} (hj : j < n) (hp : p < W) :
      machine n W m D A (j * W + p) ≠ machine n W m D A (n * W + slot n W m D A g j p) := by
    rw [machine_chain hj hp, machine_filler]
    have hr := room hj
    rcases lt_or_ge p (A j) with h₁ | h₁
    · have hr' : before {i ∈ range n | g i = g j} A j + p < 2 * D := by omega
      rw [one h₁, ite_eq_left (early hj hr'), job_mod hr', ite_eq_left h₁, ite_eq_left (by omega)]
      simp
    rcases lt_or_ge p (2 * A j) with h₂ | h₂
    · have hr' : D + (before {i ∈ range n | g i = g j} A j + (p - A j)) < 2 * D := by omega
      rw [two h₁ h₂, ite_eq_left (early hj hr'), job_mod hr', ite_eq_right (by omega),
        ite_eq_left h₂, ite_eq_right (by omega)]
      simp
    · rw [three h₂, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
  have chain_lt {j p : ℕ} (hj : j < n) (hp : p < W) : slot n W m D A g j p < n * W := by
    have hr := room hj
    have hl := last hj
    rcases lt_or_ge p (A j) with h₁ | h₁
    · rw [one h₁]
      have := early hj (r := before {i ∈ range n | g i = g j} A j + p) (by omega)
      omega
    rcases lt_or_ge p (2 * A j) with h₂ | h₂
    · rw [two h₁ h₂]
      have := early hj (r := D + (before {i ∈ range n | g i = g j} A j + (p - A j))) (by omega)
      omega
    · rw [three h₂]
      omega
  have chain_step {j p : ℕ} (hj : j < n) (hp : p + 1 < W) :
      slot n W m D A g j p < slot n W m D A g j (p + 1) := by
    have hr := room hj
    rcases lt_or_ge p (A j) with h₁ | h₁
    · rw [one h₁]
      rcases lt_or_ge (p + 1) (A j) with h₁' | h₁'
      · rw [one h₁']
        omega
      · rw [two h₁' (by omega)]
        omega
    rcases lt_or_ge p (2 * A j) with h₂ | h₂
    · rw [two h₁ h₂]
      rcases lt_or_ge (p + 1) (2 * A j) with h₂' | h₂'
      · rw [two (by omega) h₂']
        omega
      · rw [three h₂']
        have := early hj (r := D + (before {i ∈ range n | g i = g j} A j + (p - A j))) (by omega)
        omega
    · rw [three h₂, three (by omega)]
      omega
  have split {i : ℕ} (hi : i < n * W) : i / W < n ∧ i % W < W ∧ i / W * W + i % W = i := by
    have hW : 0 < W := Nat.pos_of_ne_zero fun h => by simp [h] at hi
    exact ⟨(Nat.div_lt_iff_lt_mul hW).mpr hi, Nat.mod_lt _ hW, Nat.div_add_mod' i W⟩
  refine ⟨fun i => if i < n * W then slot n W m D A g (i / W) (i % W) else i - n * W,
    fun i hi => ?_, fun i hi i' hi' hM h => ?_, fun i hi hc => ?_⟩
  · split_ifs with h
    · exact chain_lt (split h).1 (split h).2.1
    · omega
  · split_ifs at h with h₁ h₂ h₂
    · obtain ⟨hj, hp, e⟩ := split h₁
      obtain ⟨hj', hp', e'⟩ := split h₂
      rw [← e, ← e'] at hM
      have := chain_inj hj hj' hp hp' hM h
      rw [← e, ← e', this.1, this.2]
    · obtain ⟨hj, hp, e⟩ := split h₁
      refine absurd ?_ (chain_filler hj hp)
      rw [e, h, hM]
      congr 1
      omega
    · obtain ⟨hj, hp, e⟩ := split h₂
      refine absurd ?_ (chain_filler hj hp)
      rw [e, ← h, ← hM]
      congr 1
      omega
    · omega
  · rcases hc with hc | hc
    · rcases lt_or_ge i (n * W) with h | h
      · obtain ⟨hj, hp, e⟩ := split h
        have hW : 0 < W := by omega
        have h' : i + 1 < n * W := by rwa [← Nat.div_lt_iff_lt_mul hW, ← hc]
        have hp' : i % W + 1 < W := by
          have h₁ := Nat.div_add_mod' (i + 1) W
          have h₂ := Nat.mod_lt (i + 1) hW
          rw [← hc] at h₁
          omega
        have : (i + 1) % W = i % W + 1 := by
          rw [← job_mod (j := i / W) hp', ← Nat.add_assoc, e]
        rw [ite_eq_left h, ite_eq_left h', ← hc, this]
        exact chain_step hj hp'
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      omega

end Backward

/-! ### Groups of three

The values `A j` are those of a 3-PARTITION instance whose numbers are at most `P`, shifted by a
number larger than the sum of any set of them. -/

section Triples

variable {n P B : ℕ} {a : ℕ → ℕ}

-- The number added to all values.
private def shift (n P : ℕ) : ℕ := n * P + P + 1

-- Shifted by a large number, only three values reach the shifted target.
private theorem sum_shift_iff {F : Finset ℕ} (hF : F ⊆ range n) (ha : ∀ j < n, a j ≤ P)
    (hB : B ≤ P) : ∑ j ∈ F, (shift n P + a j) = 3 * shift n P + B ↔ #F = 3 ∧ ∑ j ∈ F, a j = B := by
  have h : ∑ j ∈ F, a j ≤ n * P :=
    (sum_le_card_nsmul F a P fun j hj => ha j (mem_range.mp (hF hj))).trans
      (Nat.mul_le_mul_right P ((card_le_card hF).trans_eq (card_range n)))
  rw [sum_add_distrib, sum_const, smul_eq_mul]
  have hS : shift n P = n * P + P + 1 := rfl
  constructor
  · intro e
    have hc : #F = 3 := by
      rcases lt_trichotomy #F 3 with hc | hc | hc
      · have := Nat.mul_le_mul_right (shift n P) (Nat.le_of_lt_succ hc)
        omega
      · exact hc
      · have := Nat.mul_le_mul_right (shift n P) (Nat.succ_le_of_lt hc)
        omega
    exact ⟨hc, by rw [hc] at e; omega⟩
  · rintro ⟨hc, e⟩
    rw [hc, e]

-- The scheduling instance is feasible exactly when the numbers split into triples of sum `B`.
private theorem exists_packing_iff (ha : ∀ j < n, a j ≤ P) (hB : B ≤ P) :
    (∃ s, IsPacking n (2 * (shift n P + P)) (machine n (2 * (shift n P + P)) (n / 3)
      (3 * shift n P + B) fun j => shift n P + a j) s) ↔
      n % 3 = 0 ∧ ∃ g : ℕ → ℕ, (∀ j < n, g j < n / 3) ∧
        ∀ t < n / 3, #{j ∈ range n | g j = t} = 3 ∧ ∑ j ∈ range n with g j = t, a j = B := by
  have hS : 0 < shift n P := Nat.succ_pos _
  have hA : ∀ j < n, 0 < shift n P + a j ∧ 2 * (shift n P + a j) ≤ 2 * (shift n P + P) :=
    fun j hj => ⟨by omega, by have := ha j hj; omega⟩
  have hm : n / 3 * (2 * (3 * shift n P + B)) ≤ n * (2 * (shift n P + P)) := calc
    _ ≤ n / 3 * (2 * (3 * (shift n P + P))) := Nat.mul_le_mul_left _ (by omega)
    _ = n / 3 * 3 * (2 * (shift n P + P)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self n 3)
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨g, hg, hs⟩ := exists_partition hA hm h
    have hs' : ∀ t < n / 3, #{j ∈ range n | g j = t} = 3 ∧ ∑ j ∈ range n with g j = t, a j = B :=
      fun t ht => (sum_shift_iff (filter_subset _ _) ha hB).mp (hs t ht)
    refine ⟨?_, g, hg, hs'⟩
    have := card_eq_sum_card_fiberwise (s := range n) (t := range (n / 3)) (f := g)
      fun j hj => mem_coe.mpr (mem_range.mpr (hg j (mem_range.mp (mem_coe.mp hj))))
    rw [sum_congr rfl fun t ht => (hs' t (mem_range.mp ht)).1, card_range, sum_const,
      card_range, smul_eq_mul] at this
    omega
  · rintro ⟨-, g, hg, hs⟩
    exact exists_packing (fun j hj => (hA j hj).2) hg fun t ht =>
      (sum_shift_iff (filter_subset _ _) ha hB).mpr (hs t ht)

end Triples

/-! ### The instance as an MPM job shop with precedence arcs -/

section Instances

open MultiPurposeJobShopThreeJobs (Operation opLength eligible)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)

variable {n W m D : ℕ} {A : ℕ → ℕ}

-- The arcs that join consecutive jobs of a chain.
private def arcs (n W : ℕ) : List (ℕ × ℕ) :=
  ((List.range (2 * (n * W))).filter fun i => decide (i + 1 < 2 * (n * W)) &&
    (decide (i / W = (i + 1) / W) || decide (n * W < i + 1))).map fun i => (i, i + 1)

-- The instance with the unit jobs of all chains.
private def twoMachines (n W m D : ℕ) (A : ℕ → ℕ) :
    MultipurposeParallelTwoMachinesUnitChainsMakespanInstance :=
  ((2, (List.range (2 * (n * W))).map fun i => [(1, [machine n W m D A i])], n * W), arcs n W)

private theorem mem_arcs {i k : ℕ} : (i, k) ∈ arcs n W ↔
    k = i + 1 ∧ i + 1 < 2 * (n * W) ∧ (i / W = (i + 1) / W ∨ n * W ≤ i) := by
  simp only [arcs, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq, Nat.lt_succ_iff]
  constructor
  · rintro ⟨_, ⟨-, h⟩, rfl, rfl⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨i, ⟨by omega, h⟩, rfl, rfl⟩

-- The arcs form chains, and every job has one eligible machine, which is `1` or `2`.
private theorem wellFormed_twoMachines : WellFormed (twoMachines n W m D A) := by
  have hlen : (twoMachines n W m D A).1.2.1.length = 2 * (n * W) := by simp [twoMachines]
  have hlt {N : ℕ} {i k : Fin N} (h : Relation.TransGen (Prec (arcs n W)) i k) :
      (i : ℕ) < k := by
    induction h with
    | single h => have := (mem_arcs.mp h).1; omega
    | tail _ h ih => have := (mem_arcs.mp h).1; omega
  have hnext {N : ℕ} {i k : Fin N} (h : ImmediatePredecessor (arcs n W) i k) :
      (k : ℕ) = i + 1 := by
    obtain ⟨c, hc, hk⟩ := Relation.TransGen.head'_iff.mp h.1
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hk with rfl | hk
    · exact (mem_arcs.mp hc).1
    · exact absurd ⟨.single hc, hk⟩ (h.2 c)
  refine ⟨⟨rfl, by simp [twoMachines], by simp [twoMachines], ?_⟩, by simp [twoMachines],
    ⟨fun e he => ?_, fun i h => (hlt h).false⟩, fun i a b ha hb => ?_, fun i a b ha hb => ?_⟩
  · intro job hjob o ho M hM
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hjob
    obtain rfl := List.mem_singleton.mp ho
    obtain rfl := List.mem_singleton.mp hM
    change 1 ≤ machine n W m D A i ∧ machine n W m D A i ≤ 2
    rcases machine_eq (n := n) (W := W) (m := m) (D := D) (A := A) i with h | h <;> simp [h]
  · obtain ⟨h₁, h₂, -⟩ := mem_arcs.mp he
    omega
  · exact Fin.ext ((hnext ha).trans (hnext hb).symm)
  · exact Fin.ext (Nat.succ.inj ((hnext ha).symm.trans (hnext hb)))

-- Schedules of the instance are start times as in `IsPacking`.
private theorem feasible_twoMachines_iff :
    MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible (twoMachines n W m D A) ↔
      ∃ s, IsPacking n W (machine n W m D A) s := by
  let I := (twoMachines n W m D A).1
  have hN : I.2.1.length = 2 * (n * W) := by simp [I, twoMachines]
  have hjob (j : Fin I.2.1.length) : I.2.1.get j = [(1, [machine n W m D A j])] :=
    (List.getElem_map _).trans (by rw [List.getElem_range])
  have hop (t : Operation I) : (I.2.1.get t.1).get t.2 = (1, [machine n W m D A t.1]) :=
    List.mem_singleton.mp (hjob t.1 ▸ List.get_mem (I.2.1.get t.1) t.2)
  have hlen (t : Operation I) : opLength I t = 1 := congrArg Prod.fst (hop t)
  have hel (t : Operation I) : eligible I t = [machine n W m D A t.1] := congrArg Prod.snd (hop t)
  have hone (j : Fin I.2.1.length) : (I.2.1.get j).length = 1 := by rw [hjob]; rfl
  have op {i : ℕ} (hi : i < 2 * (n * W)) : ∃ t : Operation I, (t.1 : ℕ) = i :=
    ⟨⟨⟨i, hi.trans_eq hN.symm⟩, 0, by rw [hone]; exact Nat.one_pos⟩, rfl⟩
  have hext {t t' : Operation I} (h : (t.1 : ℕ) = t'.1) : t = t' := by
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := t'
    obtain rfl : j = j' := Fin.ext h
    have := hone j
    exact congrArg (Sigma.mk j) (Fin.ext (by omega))
  have hlt (t : Operation I) : (t.1 : ℕ) < 2 * (n * W) := t.1.isLt.trans_eq hN
  constructor
  · rintro ⟨a, σ, ⟨ha, hov, -⟩, hprec, hK⟩
    obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, ∀ t : Operation I, s t.1 = σ t := by
      refine ⟨fun i => if h : i < 2 * (n * W) then σ (op h).choose else 0, fun t => ?_⟩
      dsimp only
      rw [dite_eq_left (hlt t), hext (op (hlt t)).choose_spec]
    have ha (t : Operation I) : a t = machine n W m D A t.1 :=
      List.mem_singleton.mp (hel t ▸ ha t)
    refine ⟨s, fun i hi => ?_, fun i hi j hj hM e => ?_, fun i hi h => ?_⟩
    · obtain ⟨t, rfl⟩ := op hi
      have := hK t
      rw [hlen] at this
      rw [hs]
      exact this
    · obtain ⟨t, rfl⟩ := op hi
      obtain ⟨t', rfl⟩ := op hj
      by_contra hne
      have := hov t t' (fun h => hne (by rw [h])) (by rw [ha, ha, hM])
        (by rw [hlen]; exact Nat.one_pos) (by rw [hlen]; exact Nat.one_pos)
      rw [hlen, hlen, ← hs, ← hs, e] at this
      omega
    · obtain ⟨t, ht⟩ := op (i := i) (by omega)
      obtain ⟨t', ht'⟩ := op hi
      have := hprec t t' (mem_arcs.mpr ⟨by rw [ht, ht'], by rwa [ht], by rwa [ht]⟩)
      rwa [hlen, ← hs, ← hs, ht, ht'] at this
  · rintro ⟨s, hK, hinj, harc⟩
    refine ⟨fun t => machine n W m D A t.1, fun t => s t.1,
      ⟨fun t => by rw [hel]; exact List.mem_singleton_self _, fun t t' hne hM _ _ => ?_,
        fun j k k' h => ?_⟩, fun t t' h => ?_, fun t => ?_⟩
    · rw [hlen, hlen]
      have : s t.1 ≠ s t'.1 := fun h => hne (hext (hinj _ (hlt t) _ (hlt t') hM h))
      dsimp only
      omega
    · have := k'.isLt.trans_eq (hone j)
      omega
    · obtain ⟨h₁, h₂, h₃⟩ := mem_arcs.mp h
      rw [hlen]
      dsimp only
      rw [h₁]
      exact harc _ h₂ h₃
    · rw [hlen]
      exact hK _ (hlt t)

end Instances

/-! ### The reduction from 3-PARTITION -/

section Reduction

open ThreePartition (ThreePartitionInstance ThreePartitionFeasible threePartitionDec)
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

-- The assignment of the numbers to triples as a function.
private theorem threePartitionFeasible_iff {i : ThreePartitionInstance} :
    ThreePartitionFeasible i ↔ ∃ g : ℕ → ℕ, (∀ j < i.1.length, g j < i.1.length / 3) ∧
      ∀ t < i.1.length / 3, #{j ∈ range i.1.length | g j = t} = 3 ∧
        ∑ j ∈ range i.1.length with g j = t, i.1.getD j 0 = i.2 := by
  have count (g : ℕ → ℕ) (n t : ℕ) :
      ((List.range n).filter fun j => g j == t).length = #{j ∈ range n | g j = t} := rfl
  constructor
  · rintro ⟨l, -, hl, h⟩
    refine ⟨fun j => l.getD j 0, hl, fun t ht => ?_⟩
    rw [← count, sum_filter]
    exact h t ht
  · rintro ⟨g, hg, h⟩
    have hget {j : ℕ} (hj : j < i.1.length) : ((List.range i.1.length).map g).getD j 0 = g j := by
      simp [List.getD_eq_getElem?_getD, hj]
    refine ⟨(List.range i.1.length).map g, by simp, fun j hj => by rw [hget hj]; exact hg j hj,
      fun t ht => ?_⟩
    obtain ⟨h₁, h₂⟩ := h t ht
    rw [← count] at h₁
    rw [sum_filter] at h₂
    refine ⟨(congrArg List.length (List.filter_congr fun j hj => ?_)).trans h₁,
      (sum_congr rfl fun j hj => ?_).trans h₂⟩
    · rw [hget (List.mem_range.mp hj)]
    · rw [hget (mem_range.mp hj)]

-- The scheduling instance of a 3-PARTITION instance whose numbers are at most the length of `w`.
private def schedule (w : List Bool) (i : ThreePartitionInstance) :
    MultipurposeParallelTwoMachinesUnitChainsMakespanInstance :=
  twoMachines i.1.length (2 * (shift i.1.length w.length + w.length)) (i.1.length / 3)
    (3 * shift i.1.length w.length + i.2) fun j => shift i.1.length w.length + i.1.getD j 0

-- The scheduling instance has the answer of the 3-PARTITION instance.
private theorem schedule_correct {w : List Bool} {i : ThreePartitionInstance}
    (ha : ∀ a ∈ i.1, a ≤ w.length) (hB : i.2 ≤ w.length) :
    WellFormed (schedule w i) ∧
        MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible (schedule w i) ↔
      ThreePartition.WellFormed i ∧ ThreePartitionFeasible i := by
  rw [schedule, and_iff_right wellFormed_twoMachines, feasible_twoMachines_iff,
    exists_packing_iff (fun j hj => ?_) hB, threePartitionFeasible_iff, ThreePartition.WellFormed]
  rw [List.getD_eq_getElem _ _ hj]
  exact ha _ (List.getElem_mem hj)

-- Remainders of raw polynomial-time maps are raw polynomial-time.
@[local fun_prop]
private theorem polyRaw_mod {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun a => f a % g a :=
  (hf.pair hg).comp BinaryNatGcd.raw_natMod

-- The number of jobs is at most a polynomial in the length of the code of `x`, since the cap on the
-- numbers is given in unary.
private theorem polyRaw_schedule :
    PolyRaw fun x : List Bool × ThreePartitionInstance => schedule x.1 x.2 := by
  have hjobs : PolyRaw fun x : List Bool × ThreePartitionInstance =>
      List.range (2 * (x.2.1.length * (2 * (shift x.2.1.length x.1.length + x.1.length)))) := by
    refine PolyRaw.range (by unfold shift; fun_prop)
      (2 * (Polynomial.X * (2 * (Polynomial.X * Polynomial.X + Polynomial.X + 1 + Polynomial.X))))
      fun x => ?_
    have h₁ : x.1.length ≤ (bitEncode x).length := by
      have := PolyRaw.length_le_encode_list x.1
      rw [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    have h₂ : x.2.1.length ≤ (bitEncode x).length := by
      have := PolyRaw.length_le_encode_list x.2.1
      rw [PolyRaw.encode_prod, PolyRaw.encode_prod x.2, List.length_append, List.length_append,
        length_delimit, length_delimit]
      omega
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat, shift]
    gcongr
  unfold schedule twoMachines arcs machine
  unfold shift at *
  fun_prop

-- The code of `a` in front of a bit string `y` decodes as a pair when `y` decodes.
private theorem decode_encode_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (y : List Bool) :
    bitDecode (α := α × β) (delimit (bitEncode a) ++ y) = (bitDecode y).map (a, ·) := by
  have h := decode_pair_isSome (α := α) (β := β) (delimit (bitEncode a) ++ y)
  rw [firstFrame_delimit, afterFrame_delimit, undelimit_delimit, bitDecode_bitEncode] at h
  cases hx : bitDecode (α := α × β) (delimit (bitEncode a) ++ y) with
  | none =>
    rw [hx] at h
    cases hy : bitDecode (α := β) y <;> simp [hy] at h ⊢
  | some p =>
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
    rw [firstFrame_delimit, bitDecode_bitEncode, Option.some.injEq] at h₁
    rw [afterFrame_delimit] at h₂
    rw [h₂, h₁]
    rfl

/-- **SAT reduces to `PMPM2|chains; pᵢ = 1|C_max`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Hoogeveen, van de Velde and Veltman (1994), Theorem 2.7,
with one-machine sets; Brucker (2007), Section 10.1. -/
public theorem satDec_polyManyOneRed_multipurposeParallelTwoMachinesUnitChainsMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelTwoMachinesUnitChainsMakespanDec := by
  obtain ⟨f, hf, hsat, p, hp⟩ := ThreePartition.satDec_polyManyOneRed_threePartition_bounded
  have hdec : IsPolyTime fun y : List Bool =>
      (bitDecode (α := List Bool × ThreePartitionInstance) y).elim ((0, [], 0), [])
        fun q => schedule q.1 q.2 :=
    PolyRaw.decodeElim
      (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
        (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat))
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
      polyRaw_schedule _
  -- The input of the second reduction is the 3-PARTITION instance with a cap on its numbers.
  refine ⟨fun x => bitEncode ((bitDecode (α := List Bool × ThreePartitionInstance)
      (delimit (bitEncode (List.replicate (p.eval x.length) true)) ++ f x)).elim ((0, [], 0), [])
        fun q => schedule q.1 q.2),
    ((polyPack ((polyReplicate p).comp polyEncode) hf).comp hdec).comp polyEncode, fun x => ?_⟩
  dsimp only
  rw [hsat, decode_encode_append]
  cases hx : bitDecode (α := ThreePartitionInstance) (f x) with
  | none =>
    simp [threePartitionDec, multipurposeParallelTwoMachinesUnitChainsMakespanDec, hx,
      bitDecode_bitEncode, WellFormed, MultiPurposeJobShopThreeJobs.MPMWellFormed]
  | some i =>
    obtain ⟨ha, hB⟩ := hp x i hx
    simp only [threePartitionDec, multipurposeParallelTwoMachinesUnitChainsMakespanDec, hx,
      Option.map_some, Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (schedule_correct (by simpa using ha) (by simpa using hB)).symm

end Reduction

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespan
