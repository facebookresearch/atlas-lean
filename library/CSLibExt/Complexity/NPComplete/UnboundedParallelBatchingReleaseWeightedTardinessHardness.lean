/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardinessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# SAT reduces to UNBOUNDED PARALLEL-BATCHING WEIGHTED TARDINESS WITH RELEASE DATES
(`1|p-batch;r_i|Σw_iT_i`)

This module proves `satDec_polyManyOneRed_unboundedParallelBatchingReleaseWeightedTardiness`: a
polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`) to binary-coded
`1|p-batch;r_i|Σw_iT_i` (`unboundedParallelBatchingReleaseWeightedTardinessDec`). It composes the
library's reduction from SAT to binary PARTITION
(`MetaMathlibExt.Complexity.NPComplete.Partition.partition_npComplete`) with a reduction from
PARTITION derived here.

For a PARTITION list `a₀, …, aₙ₋₁` with sum `s`, put `u = 2 * s + 1` and `Rᵢ = (n² - i²) * u` for
`i ≤ n`. The constructed instance has the bound `s` and `2 * n + 1` jobs `(p, r, d, w)`:

* a last job `(2 * n * u + 1, R₀ + s, R₀ + s + 2 * n * u + 1, s + 1)`;
* for each `i < n`, a fixed job `((2 * i + 1) * u, Rᵢ₊₁, Rᵢ + 2 * s, s + 1)`;
* for each `i < n`, an item `((2 * i + 1) * u + 2 * aᵢ, Rᵢ₊₁, R₀ + s + 2 * n * u, 2 * aᵢ)`.

Bit strings that decode to no list are mapped to an ill-formed instance.

Source: the reduction from PARTITION is derived here. The sources of the NP-hardness result are in
`UnboundedParallelBatchingReleaseWeightedTardinessDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardiness

open BoundedParallelBatchingReleaseCompletion (batchLength)
open BitstringEncoding Cslib.Complexity.PolynomialEncoding

/-! ### Schedules of labelled jobs -/

private abbrev Quad := ℕ × ℕ × ℕ × ℕ

-- A schedule of total weighted tardiness at most `K` for the jobs `job x = (p, r, d, w)`: the
-- batch of the job `x` has the index `b x`, the start `t x` and the length `l x`.
private structure Slots {ι : Type} [Fintype ι] (job : ι → Quad) (K : ℕ) (b t l : ι → ℕ) :
    Prop where
  same : ∀ x y, b x = b y → t x = t y ∧ l x = l y
  ord : ∀ x y, b x < b y → t x + l x ≤ t y
  le : ∀ x, (job x).1 ≤ l x
  attained : ∀ x, ∃ y, b y = b x ∧ (job y).1 = l x
  release : ∀ x, (job x).2.1 ≤ t x
  cost : ∑ x, (job x).2.2.2 * (t x + l x - (job x).2.2.1) ≤ K

-- The jobs are given by a list `ls` that contains every label once.
private theorem feasible_iff_slots {ι : Type} [Fintype ι] (job : ι → Quad) {ls : List ι}
    (hnd : ls.Nodup) (hall : ∀ x, x ∈ ls) (K : ℕ) :
    UnboundedParallelBatchingReleaseWeightedTardinessFeasible (ls.map job, K) ↔
      ∃ b t l, Slots job K b t l := by
  classical
  let e : ι ≃ Job (ls.map job, K) :=
    (hnd.getEquivOfForallMemList ls hall).symm.trans (finCongr (List.length_map job).symm)
  have he (x : ι) : (ls.map job).get (e x) = job x := by simp [e]
  have hs (j) : (ls.map job).get j = job (e.symm j) := by rw [← he, e.apply_symm_apply]
  constructor
  · rintro ⟨B, S, hseq, hrel, hcost⟩
    have hlen := le_batchLength_and_exists_eq (proc (ls.map job, K)) B
    refine ⟨B ∘ e, S ∘ B ∘ e, batchLength (proc (ls.map job, K)) B ∘ B ∘ e,
      fun x y h => ⟨congrArg S h, congrArg (batchLength _ B) h⟩, fun x y h => hseq _ _ h,
      fun x => (congrArg Prod.fst (he x)).symm.trans_le (hlen (e x)).1, fun x => ?_,
      fun x => (congrArg (·.2.1) (he x)).symm.trans_le (hrel (e x)), ?_⟩
    · obtain ⟨j, hj, hl⟩ := (hlen (e x)).2
      exact ⟨e.symm j, by simp [hj], (congrArg Prod.fst (hs j)).symm.trans hl⟩
    · refine le_of_eq_of_le ?_ hcost
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← he]
      rfl
  · rintro ⟨b, t, l, h⟩
    obtain ⟨S, hseq, hS⟩ := exists_isBatchSequence_of_slots (p := proc (ls.map job, K))
      (b := b ∘ e.symm) (s := t ∘ e.symm) (L := l ∘ e.symm) (fun _ _ => h.same _ _)
      (fun _ _ => h.ord _ _) (fun j => (congrArg Prod.fst (hs j)).trans_le (h.le _)) fun j => by
        obtain ⟨y, hy, hl⟩ := h.attained (e.symm j)
        exact ⟨e y, by simpa using hy, (congrArg Prod.fst (he y)).trans hl⟩
    refine ⟨b ∘ e.symm, S, hseq, fun j =>
      ((congrArg (·.2.1) (hs j)).trans_le (h.release _)).trans_eq (hS j).1.symm, ?_⟩
    refine le_of_eq_of_le ?_ h.cost
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hS j).2, ← hs]
    rfl

-- If the total volume of the jobs of each batch before that of `z` is at most the batch length,
-- then the total volume of the jobs of all these batches is at most the start of `z`.
private theorem volume_le_start {ι : Type} [Fintype ι] {b t l v : ι → ℕ}
    (hord : ∀ x y, b x < b y → t x + l x ≤ t y) {z : ι}
    (hv : ∀ x, b x < b z → ∑ y, (if b y = b x then v y else 0) ≤ l x) :
    ∑ y, (if b y < b z then v y else 0) ≤ t z := by
  have key : ∀ m ≤ b z, ∀ x, m ≤ b x → ∑ y, (if b y < m then v y else 0) ≤ t x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm x hx
      have hsplit : ∑ y, (if b y < m + 1 then v y else 0) =
          ∑ y, (if b y < m then v y else 0) + ∑ y, if b y = m then v y else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by split_ifs <;> omega
      rw [hsplit]
      by_cases h : ∃ y, b y = m
      · obtain ⟨y, rfl⟩ := h
        exact (Nat.add_le_add (ih (Nat.le_of_succ_le hm) y le_rfl) (hv y hm)).trans (hord y x hx)
      · rw [Finset.sum_eq_zero fun y _ => ite_eq_right fun hy => h ⟨y, hy⟩]
        exact ih (Nat.le_of_succ_le hm) x (Nat.le_of_succ_le hx)
  exact key _ le_rfl z le_rfl

/-! ### The jobs of the reduction -/

-- The time `(n² - i²) u`: the fixed job `i` is released at the time for `i + 1` and lasts until the
-- time for `i` if it starts at its release date.
private def mark (n u i : ℕ) : ℕ := (n * n - i * i) * u

private theorem mark_succ {n i : ℕ} (u : ℕ) (hi : i < n) :
    mark n u (i + 1) + (2 * i + 1) * u = mark n u i := by
  have h : (i + 1) * (i + 1) ≤ n * n := Nat.mul_le_mul hi hi
  have h' : (i + 1) * (i + 1) = i * i + (2 * i + 1) := by ring
  rw [mark, mark, ← Nat.add_mul]
  congr 1
  omega

private theorem mark_anti {n u i k : ℕ} (h : i ≤ k) : mark n u k ≤ mark n u i :=
  Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.mul_le_mul h h) _)

private theorem sum_lengths (n u : ℕ) : ∑ i : Fin n, (2 * (i : ℕ) + 1) * u = mark n u 0 := by
  have h : ∀ m ≤ n, ∑ i ∈ Finset.range m, (2 * i + 1) * u + mark n u m = mark n u 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, add_assoc, add_comm (_ * u), mark_succ u hm]
      exact ih (Nat.le_of_succ_le hm)
  simpa [mark, Finset.sum_range] using h n le_rfl

-- The jobs `(p, r, d, w)` for `n` entries of sum `s`, where `u > 2 * s`.
private def lastJob (n s u : ℕ) : Quad :=
  (2 * n * u + 1, mark n u 0 + s, mark n u 0 + s + 2 * n * u + 1, s + 1)

private def fixedJob (n s u i : ℕ) : Quad :=
  ((2 * i + 1) * u, mark n u (i + 1), mark n u i + 2 * s, s + 1)

private def itemJob (n s u a i : ℕ) : Quad :=
  ((2 * i + 1) * u + 2 * a, mark n u (i + 1), mark n u 0 + s + 2 * n * u, 2 * a)

private def jobOf {n : ℕ} (a : Fin n → ℕ) (s u : ℕ) : Option (Fin n ⊕ Fin n) → Quad
  | none => lastJob n s u
  | some (.inl i) => fixedJob n s u i
  | some (.inr i) => itemJob n s u (a i) i

/-! ### From a schedule to a partition -/

private theorem half_of_slots {n s u : ℕ} {a : Fin n → ℕ} (hu : 2 * s < u) (ha : ∑ i, a i = s)
    {b t l : Option (Fin n ⊕ Fin n) → ℕ} (h : Slots (jobOf a s u) s b t l) :
    ∃ I : Finset (Fin n), (∑ i ∈ I, a i) * 2 = s := by
  classical
  obtain ⟨hsame, hord, hle, -, hrel, hcost⟩ := h
  -- A job of weight `s + 1` is on time.
  have hon (x) (hx : (jobOf a s u x).2.2.2 = s + 1) : t x + l x ≤ (jobOf a s u x).2.2.1 := by
    have h₁ := (Finset.single_le_sum
      (f := fun x => (jobOf a s u x).2.2.2 * (t x + l x - (jobOf a s u x).2.2.1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans hcost
    simp only [hx] at h₁
    refine Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_not_pos fun h₂ => ?_)
    exact absurd ((Nat.le_mul_of_pos_right _ h₂).trans h₁) (Nat.not_succ_le_self s)
  have hlast : t none + l none ≤ mark n u 0 + s + 2 * n * u + 1 := hon none rfl
  have hlast' : mark n u 0 + s ≤ t none := hrel none
  have hlast'' : 2 * n * u + 1 ≤ l none := hle none
  have hfix (i : Fin n) : t (some (.inl i)) + l (some (.inl i)) ≤ mark n u i + 2 * s := hon _ rfl
  have hfix' (i : Fin n) : (2 * i + 1) * u ≤ l (some (.inl i)) := hle (some (.inl i))
  have hitem (i : Fin n) : (2 * i + 1) * u + 2 * a i ≤ l (some (.inr i)) := hle (some (.inr i))
  have hunit (i : ℕ) : u ≤ (2 * i + 1) * u := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  -- Completion times grow with the batch index.
  have hmono {x y} (hxy : b x ≤ b y) : t x + l x ≤ t y + l y := by
    rcases hxy.eq_or_lt with h | h
    · rw [(hsame _ _ h).1, (hsame _ _ h).2]
    · exact (hord _ _ h).trans (Nat.le_add_right _ _)
  have hbefore (i : Fin n) : b (some (.inl i)) < b none := by
    by_contra hge
    have h₁ := hmono (not_lt.mp hge)
    have h₂ := hfix i
    have h₃ : mark n u i ≤ mark n u 0 := mark_anti (Nat.zero_le _)
    have h₄ : u ≤ 2 * n * u := Nat.le_mul_of_pos_left _ (by have := i.isLt; omega)
    omega
  -- A job of index `k` in the batch of the fixed job `i` has `i ≤ k`.
  have hidx (i k : Fin n) {x} (hx : b x = b (some (.inl i))) (hr : mark n u (k + 1) ≤ t x) :
      i ≤ k := by
    by_contra hlt
    have h₁ : mark n u i ≤ mark n u (k + 1) := mark_anti (not_le.mp hlt)
    have h₂ := hfix i
    have h₃ := hfix' i
    have h₄ := hunit i
    rw [(hsame _ _ hx).1] at hr
    omega
  -- The volume of a fixed job is its length, and that of an item its excess length.
  let v : Option (Fin n ⊕ Fin n) → ℕ
    | none => 0
    | some (.inl i) => (2 * i + 1) * u
    | some (.inr i) => 2 * a i
  have hvol (x) (hx : b x < b none) : ∑ y, (if b y = b x then v y else 0) ≤ l x := by
    let J := Finset.univ.filter fun k => b (some (.inr k)) = b x
    have hJ {k} (hk : k ∈ J) : b (some (.inr k)) = b x := (Finset.mem_filter.mp hk).2
    have hsplit : ∑ y, (if b y = b x then v y else 0) =
        ∑ i with b (some (.inl i)) = b x, (2 * (i : ℕ) + 1) * u + ∑ k ∈ J, 2 * a k := by
      simp [Finset.sum_filter, Fintype.sum_option, Fintype.sum_sum_type, v, J]
    have hall : ∑ k ∈ J, 2 * a k ≤ 2 * s := by
      rw [← ha, Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hlen {y} (hy : b y = b x) : l y = l x := (hsame _ _ hy).2
    rw [hsplit]
    by_cases hm : ∃ i, b (some (.inl i)) = b x
    · obtain ⟨i, hi⟩ := hm
      have hone : Finset.univ.filter (fun k => b (some (.inl k)) = b x) = {i} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hk => ?_, fun hk => hk ▸ hi⟩
        exact le_antisymm (hidx k i (hi.trans hk.symm) (hrel (some (.inl i))))
          (hidx i k (hk.trans hi.symm) (hrel (some (.inl k))))
      rw [hone, Finset.sum_singleton]
      by_cases hlate : ∃ k ∈ J, i < k
      · obtain ⟨k, hk, hik⟩ := hlate
        have h₁ := hitem k
        have h₂ : (2 * (i : ℕ) + 1 + 1) * u ≤ (2 * k + 1) * u :=
          Nat.mul_le_mul_right _ (by have := Fin.lt_def.mp hik; omega)
        rw [hlen (hJ hk)] at h₁
        rw [Nat.add_mul _ 1] at h₂
        omega
      · have hsub : J ⊆ {i} := fun k hk => Finset.mem_singleton.mpr <|
          le_antisymm (not_lt.mp fun h => hlate ⟨k, hk, h⟩)
            (hidx i k ((hJ hk).trans hi.symm) (hrel (some (.inr k))))
        rcases Finset.subset_singleton_iff.mp hsub with h | h
        · rw [h, Finset.sum_empty, ← hlen hi]
          exact hfix' i
        · rw [h, Finset.sum_singleton, ← hlen (hJ (h ▸ Finset.mem_singleton_self i))]
          exact hitem i
    · rw [Finset.sum_eq_zero fun k hk => absurd ⟨k, (Finset.mem_filter.mp hk).2⟩ hm, zero_add]
      rcases x with _ | i | k
      · exact absurd hx (lt_irrefl _)
      · exact absurd ⟨i, rfl⟩ hm
      · have h₁ := hitem k
        have h₂ := hunit k
        omega
  let I := Finset.univ.filter fun i => b (some (.inr i)) < b none
  have hearly : mark n u 0 + 2 * ∑ i ∈ I, a i ≤ t none := by
    refine le_of_eq_of_le ?_ (volume_le_start hord hvol)
    simp [Finset.sum_filter, Fintype.sum_option, Fintype.sum_sum_type, v, hbefore, I,
      Finset.mul_sum, sum_lengths]
  have hlate : 2 * ∑ i ∈ Iᶜ, a i ≤ s := by
    refine le_trans ?_ hcost
    rw [Fintype.sum_option, Fintype.sum_sum_type, Finset.mul_sum]
    refine le_trans ?_ ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ Iᶜ))
    have h₁ : t none + l none ≤ t (some (.inr i)) + l (some (.inr i)) := hmono (not_lt.mp fun h =>
      Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    refine Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt ?_)
    change mark n u 0 + s + 2 * n * u < _
    omega
  have := Finset.sum_add_sum_compl I a
  exact ⟨I, by omega⟩

/-! ### From a partition to a schedule -/

private theorem slots_of_half {n s u : ℕ} {a : Fin n → ℕ} (hu : 2 * s < u) (ha : ∑ i, a i = s)
    {I : Finset (Fin n)} (hI : (∑ i ∈ I, a i) * 2 = s) :
    ∃ b t l, Slots (jobOf a s u) s b t l := by
  classical
  -- The batch of the fixed job `i` has number `i + 1` from the end and that of the last job has
  -- number `0`. The batch of number `m + 1` occupies the time from `T (m + 1)` to `T m`.
  let g (i : Fin n) : ℕ := if i ∈ I then 2 * a i else 0
  let T (m : ℕ) : ℕ := mark n u m + ∑ i ∈ Finset.univ.filter fun i : Fin n => m ≤ i, g i
  let L : ℕ → ℕ
    | 0 => 2 * n * u + 1
    | m + 1 => T m - T (m + 1)
  let c : Option (Fin n ⊕ Fin n) → ℕ
    | none => 0
    | some (.inl i) => i + 1
    | some (.inr i) => if i ∈ I then i + 1 else 0
  have hg : ∑ i, g i = s := by
    simp only [g, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Finset.mul_sum, mul_comm, hI]
  have hT₀ : T 0 = mark n u 0 + s := by simp [T, hg]
  have hT_le (m : ℕ) : T m ≤ mark n u m + s :=
    Nat.add_le_add_left ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq hg) _
  have hT_anti : Antitone T := fun m k h => Nat.add_le_add (mark_anti h) <|
    Finset.sum_le_sum_of_subset <| Finset.monotone_filter_right _ fun _ _ => h.trans
  have hT_end (m : ℕ) : T (m + 1) + L (m + 1) = T m := Nat.add_sub_of_le (hT_anti m.le_succ)
  have hL (i : Fin n) : L (i + 1) = (2 * i + 1) * u + g i := by
    have h₁ := mark_succ u i.isLt
    have h₂ : Finset.univ.filter (fun k : Fin n => (i : ℕ) ≤ k) =
        insert i (Finset.univ.filter fun k : Fin n => (i : ℕ) + 1 ≤ k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have h₃ := hT_end i
    simp only [T, h₂] at h₃
    rw [Finset.sum_insert (by simp)] at h₃
    omega
  have hin {i : Fin n} (hi : i ∈ I) : c (some (.inr i)) = i + 1 := ite_eq_left hi
  have hout {i : Fin n} (hi : i ∉ I) : c (some (.inr i)) = 0 := ite_eq_right hi
  have hc (x) : c x ≤ n := by
    rcases x with _ | i | i
    · exact Nat.zero_le _
    · exact i.isLt
    · simp only [c]
      split_ifs <;> omega
  refine ⟨fun x => n - c x, T ∘ c, L ∘ c, fun x y h => ?_, fun x y h => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_, ?_⟩
  · have h' : c x = c y := by
      have := hc x
      have := hc y
      omega
    exact ⟨congrArg T h', congrArg L h'⟩
  · obtain ⟨m, hm⟩ : ∃ m, c x = m + 1 := ⟨c x - 1, by omega⟩
    simp only [Function.comp_apply, hm, hT_end]
    exact hT_anti (by omega)
  · rcases x with _ | i | i
    · exact le_rfl
    · exact (Nat.le_add_right _ _).trans_eq (hL i).symm
    · by_cases hi : i ∈ I
      · simp [hin hi, hL, g, hi, jobOf, itemJob]
      · have h₁ : (2 * (i : ℕ) + 1 + 1) * u ≤ 2 * n * u :=
          Nat.mul_le_mul_right _ (by have := i.isLt; omega)
        have h₂ : a i ≤ s := ha ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
        rw [Nat.add_mul _ 1] at h₁
        change (2 * (i : ℕ) + 1) * u + 2 * a i ≤ L (c (some (.inr i)))
        rw [hout hi]
        change _ ≤ 2 * n * u + 1
        omega
  · suffices h : ∃ y, c y = c x ∧ (jobOf a s u y).1 = L (c x) from
      h.imp fun y hy => ⟨congrArg (n - ·) hy.1, hy.2⟩
    have key (i : Fin n) : ∃ y, c y = i + 1 ∧ (jobOf a s u y).1 = L (i + 1) := by
      by_cases hi : i ∈ I
      · exact ⟨some (.inr i), hin hi, by simp [hL, g, hi, jobOf, itemJob]⟩
      · exact ⟨some (.inl i), rfl, by simp [hL, g, hi, jobOf, fixedJob]⟩
    rcases x with _ | i | i
    · exact ⟨none, rfl, rfl⟩
    · exact key i
    · by_cases hi : i ∈ I
      · exact hin hi ▸ key i
      · exact hout hi ▸ ⟨none, rfl, rfl⟩
  · rcases x with _ | i | i
    · exact hT₀.ge
    · exact Nat.le_add_right _ _
    · exact (Nat.le_add_right _ _).trans (hT_anti (by simp only [c]; split_ifs <;> omega))
  · have hcost₀ : (s + 1) * (T 0 + L 0 - (mark n u 0 + s + 2 * n * u + 1)) = 0 := by
      rw [hT₀]
      exact Nat.mul_eq_zero.mpr (.inr (Nat.sub_self _))
    have hcost₁ (i : Fin n) : (s + 1) * (T (i + 1) + L (i + 1) - (mark n u i + 2 * s)) = 0 := by
      have := hT_le i
      rw [hT_end, Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero]
    have hcost₂ (i : Fin n) : 2 * a i * (T (c (some (.inr i))) + L (c (some (.inr i))) -
        (mark n u 0 + s + 2 * n * u)) + g i = 2 * a i := by
      by_cases hi : i ∈ I
      · have := hT_anti (Nat.zero_le i)
        rw [hin hi, hT_end, Nat.sub_eq_zero_of_le (by omega)]
        simp [g, hi]
      · rw [hout hi, hT₀, show L 0 = 2 * n * u + 1 from rfl, ← Nat.add_assoc,
          Nat.add_sub_cancel_left]
        simp [g, hi]
    have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hcost₂ i
    rw [Finset.sum_add_distrib, hg, ← Finset.mul_sum, ha] at h
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    calc _ = 0 + (0 + s) := congrArg₂ _ hcost₀ (congrArg₂ _
          (Finset.sum_eq_zero fun i _ => hcost₁ i) (Nat.add_right_cancel (h.trans (Nat.two_mul s))))
      _ ≤ s := by omega

/-! ### The reduction on lists -/

private def reduce (as : List ℕ) : UnboundedParallelBatchingReleaseWeightedTardinessInstance :=
  let n := as.length
  let s := as.sum
  let u := 2 * s + 1
  (lastJob n s u :: (as.zipIdx.map (fun x => fixedJob n s u x.2) ++
    as.zipIdx.map fun x => itemJob n s u x.1 x.2), s)

private theorem reduce_correct (as : List ℕ) :
    WellFormed (reduce as) ∧
      UnboundedParallelBatchingReleaseWeightedTardinessFeasible (reduce as) ↔
        Partition.PartitionFeasible as := by
  have hw : WellFormed (reduce as) := by
    intro x hx
    simp only [reduce, List.mem_cons, List.mem_append, List.mem_map] at hx
    rcases hx with rfl | ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩
    · exact Nat.succ_pos _
    · exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    · exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) _
  -- The labels of the jobs, in the order of the list.
  let ls : List (Option (Fin as.length ⊕ Fin as.length)) :=
    none :: ((List.finRange as.length).map (fun i => some (.inl i)) ++
      (List.finRange as.length).map fun i => some (.inr i))
  have hls : reduce as = (ls.map (jobOf (fun i => as[i]) as.sum (2 * as.sum + 1)), as.sum) := by
    simp only [reduce, ls, List.map_cons, List.map_append, List.map_map]
    congr 3 <;> exact List.ext_getElem (by simp) fun _ _ _ => by simp [jobOf]
  have hnd : ls.Nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_append.mpr
    ⟨(List.nodup_finRange _).map ((Option.some_injective _).comp Sum.inl_injective),
      (List.nodup_finRange _).map ((Option.some_injective _).comp Sum.inr_injective), by simp⟩⟩
  have hsum : ∑ i : Fin as.length, as[i] = as.sum := Fin.sum_univ_getElem as
  have hpart (z : ℕ) : (∃ xs : List ℕ, xs.Sublist as ∧ xs.sum = z) ↔
      ∃ I : Finset (Fin as.length), ∑ i ∈ I, as[i] = z := by
    have h := List.exists_sublist_map_sum_eq_iff (List.finRange as.length)
      (List.nodup_finRange _) (fun i => as[i]) z
    rw [show (List.finRange as.length).map (fun i => as[i]) = as from
      List.ext_getElem (by simp) fun _ _ _ => by simp] at h
    simpa using h
  simp only [hw, true_and]
  rw [hls, feasible_iff_slots _ hnd (by rintro (_ | _ | _) <;> simp [ls])]
  constructor
  · rintro ⟨b, t, l, h⟩
    obtain ⟨I, hI⟩ := half_of_slots (Nat.lt_succ_self _) hsum h
    obtain ⟨xs, hxs, hx⟩ := (hpart _).mpr ⟨I, rfl⟩
    exact ⟨xs, hxs, hx ▸ hI⟩
  · rintro ⟨xs, hxs, hx⟩
    obtain ⟨I, hI⟩ := (hpart _).mp ⟨xs, hxs, rfl⟩
    exact slots_of_half (Nat.lt_succ_self _) hsum (hI ▸ hx)

/-! ### Polynomial time -/

open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natSub const cons append listMapIdx)

private theorem polySum : PolyRaw (fun as : List ℕ => as.sum) := by
  have hf (c : ℕ) (as : List ℕ) : as.foldl (fun c a => c + a) c = (c :: as).sum := by
    rw [List.sum_eq_foldl, List.foldl_cons, Nat.zero_add]
  have h := PolyRaw.foldl (f := fun p : ℕ × ℕ => p.1 + p.2) (natAdd fst snd) Polynomial.X
    fun c as => by
      rw [Polynomial.eval_X, hf]
      exact Partition.sum_encoding_length_le (c :: as)
  exact ((pair (const 0) PolyRaw.id).comp h).congr fun as => by simp [hf]

section

variable {α : Type} [BitstringEncoding α] {n s u a i : α → ℕ}

private theorem polyMark (hn : PolyRaw n) (hu : PolyRaw u) (hi : PolyRaw i) :
    PolyRaw fun x => mark (n x) (u x) (i x) :=
  natMul (natSub (natMul hn hn) (natMul hi hi)) hu

private theorem polyLastJob (hn : PolyRaw n) (hs : PolyRaw s) (hu : PolyRaw u) :
    PolyRaw fun x => lastJob (n x) (s x) (u x) := by
  have hp := natMul (natMul (const 2) hn) hu
  have hr := natAdd (polyMark hn hu (const 0)) hs
  exact pair (natAdd hp (const 1)) (pair hr (pair (natAdd (natAdd hr hp) (const 1))
    (natAdd hs (const 1))))

private theorem polyFixedJob (hn : PolyRaw n) (hs : PolyRaw s) (hu : PolyRaw u)
    (hi : PolyRaw i) : PolyRaw fun x => fixedJob (n x) (s x) (u x) (i x) :=
  pair (natMul (natAdd (natMul (const 2) hi) (const 1)) hu)
    (pair (polyMark hn hu (natAdd hi (const 1)))
      (pair (natAdd (polyMark hn hu hi) (natMul (const 2) hs)) (natAdd hs (const 1))))

private theorem polyItemJob (hn : PolyRaw n) (hs : PolyRaw s) (hu : PolyRaw u) (ha : PolyRaw a)
    (hi : PolyRaw i) : PolyRaw fun x => itemJob (n x) (s x) (u x) (a x) (i x) :=
  pair (natAdd (natMul (natAdd (natMul (const 2) hi) (const 1)) hu) (natMul (const 2) ha))
    (pair (polyMark hn hu (natAdd hi (const 1)))
      (pair (natAdd (natAdd (polyMark hn hu (const 0)) hs) (natMul (natMul (const 2) hn) hu))
        (natMul (const 2) ha)))

end

private theorem polyReduce : PolyRaw reduce := by
  have hn : PolyRaw fun as : List ℕ => as.length := PolyRaw.length
  have hu := natAdd (natMul (const 2) polySum) (const 1)
  have hn' : PolyRaw fun q : List ℕ × ℕ × ℕ => q.1.length := fst.comp hn
  have hs' : PolyRaw fun q : List ℕ × ℕ × ℕ => q.1.sum := fst.comp polySum
  have hu' : PolyRaw fun q : List ℕ × ℕ × ℕ => 2 * q.1.sum + 1 := fst.comp hu
  have hfix := listMapIdx (h := fun as : List ℕ => as)
    (f := fun as x => fixedJob as.length as.sum (2 * as.sum + 1) x.2) PolyRaw.id
    (polyFixedJob hn' hs' hu' snd_snd)
  have hitem := listMapIdx (h := fun as : List ℕ => as)
    (f := fun as x => itemJob as.length as.sum (2 * as.sum + 1) x.1 x.2) PolyRaw.id
    (polyItemJob hn' hs' hu' snd_fst snd_snd)
  exact pair (cons (polyLastJob hn polySum hu) (append hfix hitem)) polySum

/-- **SAT reduces to UNBOUNDED PARALLEL-BATCHING WEIGHTED TARDINESS WITH RELEASE DATES
(`1|p-batch;r_i|Σw_iT_i`).** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Brucker et al. (1998); Brucker and Knust, class bat_p. -/
public theorem satDec_polyManyOneRed_unboundedParallelBatchingReleaseWeightedTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unboundedParallelBatchingReleaseWeightedTardinessDec := by
  -- An undecodable bit string goes to one job of processing time `0`.
  have h := (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat) polyReduce
    ([(0, 0, 0, 0)], 0)).comp Complexity.KeyTheorems.PHCollapse.polyEncode
  refine (Partition.partition_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans ⟨_, h, fun x => ?_⟩
  simp only [Function.comp_apply, Partition.partitionDec,
    unboundedParallelBatchingReleaseWeightedTardinessDec, bitDecode_bitEncode]
  cases bitDecode (α := List ℕ) x with
  | none => simp [WellFormed]
  | some as => exact decide_eq_decide.mpr (reduce_correct as).symm

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardiness
