/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopDelaysWeightedDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to F2|p_ij=1;t_j|Σw_jC_j

This module proves `satDec_polyManyOneRed_unitFlowShopDelaysWeighted`: SAT reduces to the
two-machine unit-time flow shop with transportation delays and total weighted completion time.
The reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopDelaysWeighted

open Finset
open MetaMathlibExt BitstringEncoding Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding

/-! ### Schedules at the least possible cost -/

-- Distinct natural numbers `s 0, …, s (a - 1)` have the least possible sum only if they are
-- `0, …, a - 1` in some order.
private theorem lt_of_sum_le {a : ℕ} {s : ℕ → ℕ} (hs : Set.InjOn s (range a)) :
    ∑ k ∈ range a, k ≤ ∑ k ∈ range a, s k ∧
      (∑ k ∈ range a, s k ≤ ∑ k ∈ range a, k → ∀ k < a, s k < a) := by
  set B := (range a).image s
  have hsum : ∑ k ∈ range a, s k = ∑ x ∈ B, x := (sum_image (f := fun x => x) hs).symm
  have hcard : #(B \ range a) = #(range a \ B) := card_sdiff_comm (card_image_of_injOn hs)
  have h₁ : ∑ x ∈ range a \ B, x + #(range a \ B) ≤ #(range a \ B) * a := by
    simpa [sum_add_distrib] using
      sum_le_card_nsmul (range a \ B) (fun x => x + 1) a fun x hx => by
        simpa using (mem_sdiff.mp hx).1
  have h₂ : #(range a \ B) * a ≤ ∑ x ∈ B \ range a, x := by
    simpa [hcard] using card_nsmul_le_sum (B \ range a) (fun x => x) a fun x hx => by
      simpa using (mem_sdiff.mp hx).2
  have h₃ := sum_sdiff_le_sum_sdiff (s := range a) (t := B) (f := fun x => x)
  have h₄ := sum_sdiff_le_sum_sdiff (s := B) (t := range a) (f := fun x => x)
  rw [hsum]
  refine ⟨by omega, fun h k hk => ?_⟩
  have h₀ : B \ range a = ∅ := card_eq_zero.mp (by omega)
  exact mem_range.mp (sdiff_eq_empty_iff_subset.mp h₀ (mem_image_of_mem s (mem_range.mpr hk)))

-- The weight `w k` of a job `k` counts the numbers `a r` above `k`. The bound on the cost is the
-- cost when every job `k` starts at the time `k` on the first machine and never waits. Under this
-- bound no job of positive weight waits, and for every `r` the jobs before `a r` start before the
-- time `a r` on the first machine.
private theorem tight {N R : ℕ} {a w t s₁ s₂ : ℕ → ℕ} (ha : ∀ r < R, a r ≤ N)
    (hw : ∀ k < N, w k = #{r ∈ range R | k < a r}) (hs : Set.InjOn s₁ (range N))
    (ht : ∀ k < N, s₁ k + 1 + t k ≤ s₂ k)
    (hK : ∑ k ∈ range N, w k * (s₂ k + 1) ≤ ∑ k ∈ range N, w k * (k + 2 + t k)) :
    (∀ r < R, ∀ k < a r, s₁ k < a r) ∧ ∀ k < N, 0 < w k → s₂ k = s₁ k + 1 + t k := by
  have layers (f : ℕ → ℕ) :
      ∑ k ∈ range N, w k * f k = ∑ r ∈ range R, ∑ k ∈ range (a r), f k := by
    calc ∑ k ∈ range N, w k * f k
        = ∑ k ∈ range N, ∑ r ∈ range R, if k < a r then f k else 0 := by
          refine sum_congr rfl fun k hk => ?_
          rw [hw k (mem_range.mp hk), ← sum_filter, sum_const, smul_eq_mul]
      _ = ∑ r ∈ range R, ∑ k ∈ range N, if k < a r then f k else 0 := sum_comm
      _ = _ := by
          refine sum_congr rfl fun r hr => ?_
          have := ha r (mem_range.mp hr)
          rw [← sum_filter]
          refine sum_congr (ext fun k => ?_) fun _ _ => rfl
          simp only [mem_filter, mem_range]
          omega
  have hle (r : ℕ) (hr : r ∈ range R) :=
    lt_of_sum_le (hs.mono (by simpa using ha r (mem_range.mp hr)) : Set.InjOn s₁ (range (a r)))
  have hlow : ∑ k ∈ range N, w k * k ≤ ∑ k ∈ range N, w k * s₁ k := by
    rw [layers, layers]
    exact sum_le_sum fun r hr => (hle r hr).1
  -- The cost is the weighted start times and waiting times, up to a constant.
  have hcost : ∑ k ∈ range N, w k * (s₂ k + 1) = ∑ k ∈ range N, w k * s₁ k +
      ∑ k ∈ range N, w k * (s₂ k - (s₁ k + 1 + t k)) + ∑ k ∈ range N, w k * (2 + t k) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (ht k (mem_range.mp hk))
    rw [hd, Nat.add_sub_cancel_left]
    ring
  have hbound : ∑ k ∈ range N, w k * (k + 2 + t k) =
      ∑ k ∈ range N, w k * k + ∑ k ∈ range N, w k * (2 + t k) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  constructor
  · have h : ∑ k ∈ range N, w k * k = ∑ k ∈ range N, w k * s₁ k := by omega
    rw [layers, layers] at h
    have h' := (sum_eq_sum_iff_of_le fun r hr => (hle r hr).1).mp h
    exact fun r hr => (hle r (mem_range.mpr hr)).2 (h' r (mem_range.mpr hr)).ge
  · intro k hk hwk
    have h : ∑ k ∈ range N, w k * (s₂ k - (s₁ k + 1 + t k)) = 0 := by omega
    have h' := sum_eq_zero_iff.mp h k (mem_range.mpr hk)
    have := ht k hk
    rcases Nat.mul_eq_zero.mp h' with h₀ | h₀ <;> omega

-- A schedule of a tabulated instance, with start times as functions on `ℕ`.
private theorem feasible_tabulate {N K : ℕ} {f : ℕ → ℕ × ℕ} :
    UnitFlowShopDelaysWeightedFeasible ((List.range N).map f, K) ↔
      ∃ s₁ s₂ : ℕ → ℕ, (∀ j < N, ∀ k < N, s₁ j = s₁ k → j = k) ∧
        (∀ j < N, ∀ k < N, s₂ j = s₂ k → j = k) ∧ (∀ k < N, s₁ k + 1 + (f k).1 ≤ s₂ k) ∧
        ∑ k ∈ range N, (f k).2 * (s₂ k + 1) ≤ K := by
  have hlen : ((List.range N).map f).length = N := by simp
  have hget (j : Fin ((List.range N).map f).length) : ((List.range N).map f).get j = f j := by
    simp
  simp only [UnitFlowShopDelaysWeightedFeasible, hget]
  constructor
  · rintro ⟨s₁, s₂, h₁, h₂, ht, hK⟩
    let e (s : Fin ((List.range N).map f).length → ℕ) (k : ℕ) : ℕ :=
      if h : k < ((List.range N).map f).length then s ⟨k, h⟩ else 0
    have he (s) (j : Fin ((List.range N).map f).length) : e s j = s j := dite_eq_left j.isLt
    have hinj (s : Fin ((List.range N).map f).length → ℕ)
        (hs : ∀ j k, j ≠ k → s j + 1 ≤ s k ∨ s k + 1 ≤ s j) (j : ℕ) (hj : j < N) (k : ℕ)
        (hk : k < N) (h : e s j = e s k) : j = k := by
      rw [← hlen] at hj hk
      rw [he s ⟨j, hj⟩, he s ⟨k, hk⟩] at h
      by_contra hne
      have := hs ⟨j, hj⟩ ⟨k, hk⟩ (by simpa using hne)
      omega
    refine ⟨e s₁, e s₂, hinj s₁ h₁, hinj s₂ h₂, fun k hk => ?_, ?_⟩
    · rw [← hlen] at hk
      have := ht ⟨k, hk⟩
      rwa [← he s₁ ⟨k, hk⟩, ← he s₂ ⟨k, hk⟩] at this
    · rw [← hlen, ← Fin.sum_univ_eq_sum_range (fun k => (f k).2 * (e s₂ k + 1))]
      simpa only [he] using hK
  · rintro ⟨s₁, s₂, h₁, h₂, ht, hK⟩
    have hlt (j : Fin ((List.range N).map f).length) : j.val < N := by simpa using j.isLt
    have hsep (s : ℕ → ℕ) (hs : ∀ j < N, ∀ k < N, s j = s k → j = k)
        (j k : Fin ((List.range N).map f).length) (hne : j ≠ k) :
        s j + 1 ≤ s k ∨ s k + 1 ≤ s j := by
      have : s j ≠ s k := fun h => hne (Fin.ext (hs j (hlt j) k (hlt k) h))
      omega
    refine ⟨fun j => s₁ j, fun j => s₂ j, hsep s₁ h₁, hsep s₂ h₂, fun j => ht j (hlt j), ?_⟩
    rwa [Fin.sum_univ_eq_sum_range (fun k => (f k).2 * (s₂ k + 1)), hlen]

/-! ### Timetables -/

-- A timetable has `C` classes of `L` jobs. The job `p` of the class `c` takes a position
-- `pos c p < L`, different from those of the other jobs of its class, and then uses the slot
-- `port c p + pos c p`. The slot must be free, and no other job of the timetable may use it.
private structure Timetable (C L : ℕ) (port : ℕ → ℕ → ℕ) (free : ℕ → Bool)
    (pos : ℕ → ℕ → ℕ) : Prop where
  lt : ∀ c < C, ∀ p < L, pos c p < L
  free : ∀ c < C, ∀ p < L, free (port c p + pos c p) = true
  inj : ∀ c < C, ∀ p < L, ∀ q < L, pos c p = pos c q → p = q
  sep : ∀ c < C, ∀ p < L, ∀ d < C, ∀ q < L,
    port c p + pos c p = port d q + pos d q → c = d ∧ p = q

-- The jobs (delay and weight) of the instance for a timetable whose slots are below `M`. First
-- comes a job for each slot `k < M`, then the job `p` of each class `c` at `M + (c * L + p)`. In
-- a schedule at the least possible cost, the jobs of a class start on the first machine in the `L`
-- times from `M + c * L` on, and the slot `k` is the time `M + C * L + 1 + k` on the second
-- machine. The job of the slot `k` starts at the time `k` on the first machine. On the second
-- machine it uses its slot if that is not free, and otherwise a time after all slots.
private def job (C L M : ℕ) (port : ℕ → ℕ → ℕ) (free : ℕ → Bool) (k : ℕ) : ℕ × ℕ :=
  if k < M then (M + C * L + if free k then M else 0, M + C - k)
  else ((C - (k - M) / L) * L + port ((k - M) / L) ((k - M) % L), C - (k - M) / L)

private def tableInstance (C L M : ℕ) (port : ℕ → ℕ → ℕ) (free : ℕ → Bool) :
    UnitFlowShopDelaysWeightedInstance :=
  ((List.range (M + C * L)).map (job C L M port free),
    ((List.range (M + C * L)).map fun k =>
      (job C L M port free k).2 * (k + 2 + (job C L M port free k).1)).sum)

section

variable {C L M : ℕ} {port : ℕ → ℕ → ℕ} {free : ℕ → Bool}

private theorem div_index {c p : ℕ} (hp : p < L) : (c * L + p) / L = c := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp, Nat.add_zero]

private theorem index_inj {c d p q : ℕ} (hp : p < L) (hq : q < L)
    (h : c * L + p = d * L + q) : c = d ∧ p = q := by
  have h₁ := congrArg (· / L) h
  have h₂ := congrArg (· % L) h
  simp only [div_index hp, div_index hq, Nat.mul_add_mod_of_lt hp, Nat.mul_add_mod_of_lt hq]
    at h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem index_lt {c p : ℕ} (hc : c < C) (hp : p < L) : c * L + p < C * L :=
  (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hp)).mp ((div_index hp).trans_lt hc)

private theorem index_cases {k : ℕ} (hk : k < M + C * L) :
    k < M ∨ ∃ c < C, ∃ p < L, k = M + (c * L + p) := by
  by_cases h : k < M
  · exact .inl h
  · have hL : 0 < L := Nat.pos_of_ne_zero fun h₀ => by
      rw [h₀, Nat.mul_zero] at hk
      omega
    refine .inr ⟨(k - M) / L, (Nat.div_lt_iff_lt_mul hL).mpr (by omega), (k - M) % L,
      Nat.mod_lt _ hL, ?_⟩
    have := Nat.div_add_mod' (k - M) L
    omega

private theorem job_slot {k : ℕ} (hk : k < M) :
    job C L M port free k = (M + C * L + if free k then M else 0, M + C - k) := ite_eq_left hk

private theorem job_class {c p : ℕ} (hp : p < L) :
    job C L M port free (M + (c * L + p)) = ((C - c) * L + port c p, C - c) := by
  simp [job, div_index hp, Nat.mul_add_mod_of_lt hp]

-- The hypothesis on the weights in `tight`: every job of a slot is a class of its own.
private theorem weight_eq {k : ℕ} (hk : k < M + C * L) : (job C L M port free k).2 =
    #{r ∈ range (M + C) | k < if r < M then r + 1 else M + (r - M + 1) * L} := by
  rcases index_cases hk with h | ⟨c, hc, p, hp, rfl⟩
  · rw [job_slot h]
    change M + C - k = _
    rw [← Nat.card_Ico]
    refine congrArg card (ext fun r => ?_)
    simp only [mem_Ico, mem_filter, mem_range]
    split_ifs <;> omega
  · rw [job_class hp]
    change C - c = _
    rw [← Nat.add_sub_add_left M, ← Nat.card_Ico]
    refine congrArg card (ext fun r => ?_)
    simp only [mem_Ico, mem_filter, mem_range]
    split_ifs with hr
    · omega
    · rcases Nat.lt_or_ge (r - M) c with h | h
      · have := Nat.mul_le_mul_right L (show r - M + 1 ≤ c by omega)
        omega
      · have := index_lt (show c < r - M + 1 by omega) hp
        omega

private theorem timetable_of_feasible (hport : ∀ c < C, ∀ p < L, port c p + L ≤ M)
    (h : UnitFlowShopDelaysWeightedFeasible (tableInstance C L M port free)) :
    ∃ pos, Timetable C L port free pos := by
  obtain ⟨s₁, s₂, h₁, h₂, ht, hK⟩ := feasible_tabulate.mp h
  obtain ⟨hclass, hwait⟩ := tight (a := fun r => if r < M then r + 1 else M + (r - M + 1) * L)
    (fun r hr => by
      split_ifs with h
      · omega
      · have := Nat.mul_le_mul_right L (show r - M + 1 ≤ C by omega)
        omega)
    (fun k hk => weight_eq hk)
    (fun j hj k hk => h₁ j (by simpa using hj) k (by simpa using hk)) ht hK
  have hs₂ (k : ℕ) (hk : k < M + C * L) : s₂ k = s₁ k + 1 + (job C L M port free k).1 := by
    refine hwait k hk ?_
    rcases index_cases hk with h | ⟨c, hc, p, hp, rfl⟩
    · rw [job_slot h]
      exact Nat.sub_pos_of_lt (by omega)
    · rw [job_class hp]
      exact Nat.sub_pos_of_lt hc
  have hslot (k : ℕ) (hk : k < M) : s₁ k = k := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hle : s₁ k < k + 1 := by simpa [hk] using hclass k (by omega) k (by simp [hk])
      by_contra hne
      exact hne (h₁ _ (by omega) _ (by omega) (ih (s₁ k) (by omega) (by omega)))
  have hfill (c : ℕ) (hc : c ≤ C) : ∀ k < M + c * L, s₁ k < M + c * L := by
    intro k hk
    cases c with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero] at hk ⊢
      rwa [hslot k hk]
    | succ c => simpa using hclass (M + c) (by omega) k (by simpa using hk)
  -- The jobs before the class `c` fill the times before `M + c * L`, so its jobs start later.
  have hrow (c : ℕ) (hc : c < C) (p : ℕ) (hp : p < L) :
      M + c * L ≤ s₁ (M + (c * L + p)) ∧ s₁ (M + (c * L + p)) < M + c * L + L := by
    have hin := index_lt hc hp
    constructor
    · by_contra hlt
      obtain ⟨k, hk, he⟩ := surjOn_of_injOn_of_card_le s₁ (s := range (M + c * L))
        (t := range (M + c * L)) (fun k hk => by simpa using hfill c hc.le k (by simpa using hk))
        (fun j hj k hk => by
          rw [coe_range, Set.mem_Iio] at hj hk
          exact h₁ j (by omega) k (by omega)) le_rfl
        (show s₁ (M + (c * L + p)) ∈ (range (M + c * L) : Set ℕ) by simpa using hlt)
      rw [coe_range, Set.mem_Iio] at hk
      have := h₁ k (by omega) _ (by omega) he
      omega
    · have := hfill (c + 1) hc (M + (c * L + p)) (by rw [Nat.succ_mul]; omega)
      rw [Nat.succ_mul] at this
      omega
  let pos (c p : ℕ) : ℕ := s₁ (M + (c * L + p)) - (M + c * L)
  have hpos (c : ℕ) (hc : c < C) (p : ℕ) (hp : p < L) :
      s₁ (M + (c * L + p)) = M + c * L + pos c p ∧ pos c p < L := by
    have := hrow c hc p hp
    dsimp only [pos]
    omega
  have htime (c : ℕ) (hc : c < C) (p : ℕ) (hp : p < L) :
      s₂ (M + (c * L + p)) = M + C * L + 1 + (port c p + pos c p) := by
    have hin := index_lt hc hp
    have hC : (C - c) * L + c * L = C * L := by rw [← Nat.add_mul, Nat.sub_add_cancel hc.le]
    rw [hs₂ _ (by omega), job_class hp, (hpos c hc p hp).1]
    dsimp only
    omega
  refine ⟨pos, fun c hc p hp => (hpos c hc p hp).2, fun c hc p hp => ?_,
    fun c hc p hp q hq he => ?_, fun c hc p hp d hd q hq he => ?_⟩
  · have hin := index_lt hc hp
    have hz : port c p + pos c p < M := by
      have := hport c hc p hp
      have := (hpos c hc p hp).2
      omega
    by_contra hf
    have := h₂ (port c p + pos c p) (by omega) (M + (c * L + p)) (by omega) (by
      rw [htime c hc p hp, hs₂ _ (by omega), job_slot hz, hslot _ hz, ite_eq_right hf]
      dsimp only
      omega)
    omega
  · have hin := index_lt hc hp
    have hin' := index_lt hc hq
    have := h₁ (M + (c * L + p)) (by omega) (M + (c * L + q)) (by omega)
      (by rw [(hpos c hc p hp).1, (hpos c hc q hq).1, he])
    omega
  · have hin := index_lt hc hp
    have hin' := index_lt hd hq
    have := h₂ (M + (c * L + p)) (by omega) (M + (d * L + q)) (by omega)
      (by rw [htime c hc p hp, htime d hd q hq, he])
    exact index_inj hp hq (by omega)

private theorem feasible_of_timetable (hport : ∀ c < C, ∀ p < L, port c p + L ≤ M)
    {pos : ℕ → ℕ → ℕ} (H : Timetable C L port free pos) :
    UnitFlowShopDelaysWeightedFeasible (tableInstance C L M port free) := by
  let s (k : ℕ) : ℕ :=
    if k < M then k else M + ((k - M) / L * L + pos ((k - M) / L) ((k - M) % L))
  let t (k : ℕ) : ℕ := (job C L M port free k).1
  have hslot (k : ℕ) (hk : k < M) : s k = k := ite_eq_left hk
  have hclass (c p : ℕ) (hp : p < L) : s (M + (c * L + p)) = M + (c * L + pos c p) := by
    simp [s, div_index hp, Nat.mul_add_mod_of_lt hp]
  have htime (c : ℕ) (hc : c < C) (p : ℕ) (hp : p < L) :
      s (M + (c * L + p)) + 1 + t (M + (c * L + p)) =
        M + C * L + 1 + (port c p + pos c p) := by
    have hC : (C - c) * L + c * L = C * L := by rw [← Nat.add_mul, Nat.sub_add_cancel hc.le]
    simp only [hclass c p hp, t, job_class hp]
    omega
  have hinj (j : ℕ) (hj : j < M + C * L) (k : ℕ) (hk : k < M + C * L) (h : s j = s k) :
      j = k := by
    rcases index_cases hj with hj | ⟨c, hc, p, hp, rfl⟩ <;>
      rcases index_cases hk with hk | ⟨d, hd, q, hq, rfl⟩
    · rwa [hslot j hj, hslot k hk] at h
    · rw [hslot j hj, hclass d q hq] at h
      omega
    · rw [hslot k hk, hclass c p hp] at h
      omega
    · rw [hclass c p hp, hclass d q hq] at h
      obtain ⟨rfl, h⟩ := index_inj (H.lt c hc p hp) (H.lt d hd q hq) (Nat.add_left_cancel h)
      rw [H.inj c hc p hp q hq h]
  refine feasible_tabulate.mpr ⟨s, fun k => s k + 1 + t k, hinj, ?_, fun k _ => le_rfl, ?_⟩
  · -- A job of a class never meets the job of a slot, since it uses a free slot.
    have hfree (k : ℕ) (hk : k < M) (c : ℕ) (hc : c < C) (p : ℕ) (hp : p < L) :
        s k + 1 + t k ≠ s (M + (c * L + p)) + 1 + t (M + (c * L + p)) := by
      intro h
      have := hport c hc p hp
      have := H.lt c hc p hp
      have hf := H.free c hc p hp
      rw [htime c hc p hp, hslot k hk] at h
      simp only [t, job_slot hk] at h
      split_ifs at h with hk'
      · omega
      · rw [show port c p + pos c p = k by omega] at hf
        exact hk' hf
    intro j hj k hk h
    dsimp only at h
    rcases index_cases hj with hj | ⟨c, hc, p, hp, rfl⟩ <;>
      rcases index_cases hk with hk | ⟨d, hd, q, hq, rfl⟩
    · simp only [hslot j hj, hslot k hk, t, job_slot hj, job_slot hk] at h
      split_ifs at h <;> omega
    · exact (hfree j hj d hd q hq h).elim
    · exact (hfree k hk c hc p hp h.symm).elim
    · rw [htime c hc p hp, htime d hd q hq] at h
      obtain ⟨rfl, rfl⟩ := H.sep c hc p hp d hd q hq (Nat.add_left_cancel h)
      rfl
  · -- The start times permute the times of each class, whose jobs have the same weight.
    have hinj' : Set.InjOn s (range (M + C * L)) := fun j hj k hk =>
      hinj j (by simpa using hj) k (by simpa using hk)
    have himage : (range (M + C * L)).image s = range (M + C * L) := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) (card_image_of_injOn hinj').ge
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      rw [mem_range] at hk ⊢
      rcases index_cases hk with h | ⟨c, hc, p, hp, rfl⟩
      · rwa [hslot k h]
      · have := index_lt hc (H.lt c hc p hp)
        rw [hclass c p hp]
        omega
    have hw (k : ℕ) (hk : k < M + C * L) :
        (job C L M port free (s k)).2 = (job C L M port free k).2 := by
      rcases index_cases hk with h | ⟨c, hc, p, hp, rfl⟩
      · rw [hslot k h]
      · rw [hclass c p hp, job_class (H.lt c hc p hp), job_class hp]
    have hperm : ∑ k ∈ range (M + C * L), (job C L M port free k).2 * s k =
        ∑ k ∈ range (M + C * L), (job C L M port free k).2 * k := by
      conv_rhs => rw [← himage, sum_image hinj']
      exact sum_congr rfl fun k hk => by rw [hw k (mem_range.mp hk)]
    refine le_of_eq ?_
    calc ∑ k ∈ range (M + C * L), (job C L M port free k).2 * (s k + 1 + t k + 1)
        = ∑ k ∈ range (M + C * L), (job C L M port free k).2 * s k +
          ∑ k ∈ range (M + C * L), (job C L M port free k).2 * (2 + t k) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun k _ => by ring
      _ = ∑ k ∈ range (M + C * L), (job C L M port free k).2 * (k + 2 + t k) := by
          rw [hperm, ← sum_add_distrib]
          exact sum_congr rfl fun k _ => by ring

end

/-! ### The timetable of a formula -/

-- The formula has `n` variables and `n` clauses, and `good j v b` says that the value `b` of the
-- variable `v` satisfies the clause `j`. The timetable has a class for each variable and then a
-- class for each clause, each with `W + 1` jobs for `W = n * (n + 1)`. Its slots form a row of
-- length `W + 1` for each job.
--
-- In the class of a variable, the first `n` jobs belong to the clauses. Either the first `n + 1`
-- jobs all keep their position, for the value false, or each of them moves to the next position,
-- the last one to `0`, for the value true. All later jobs keep their position.
--
-- In the class of a clause, the last job cannot keep its position `W`. It takes the position of
-- another job, which has to go to `W`. This is allowed only for the position that stands for a
-- variable and a value satisfying the clause.

-- The first slot of a job. A job uses its own row, except that the job `j < n` of the variable
-- `v` uses the row of the last job of the clause `j`, from the column `v * (n + 1)` on.
private def port (n W c p : ℕ) : ℕ :=
  if c < n ∧ p < n then ((n + p) * (W + 1) + W) * (W + 1) + c * (n + 1)
  else (c * (W + 1) + p) * (W + 1)

-- The free columns `q` in the row of the job `p` of the class `c`. In the row of the last job of
-- the clause `j`, the columns `v * (n + 1) + j` and `v * (n + 1) + j + 1` are free. The variable
-- `v` uses the first of them if it is false and the second if it is true, and thereby leaves the
-- other one to the clause.
private def freeAt (n W : ℕ) (good : ℕ → ℕ → Bool → Bool) (c p q : ℕ) : Bool :=
  if c < n then decide (q = p) || (decide (p = n) && decide (q = 0))
  else if p = W then
    decide (q < W) && (decide (q % (n + 1) = c - n) || decide (q % (n + 1) = c - n + 1))
  else decide (q = p) || (decide (q = W) &&
    good (c - n) (p / (n + 1)) (decide (p % (n + 1) = c - n)))

private def free (n W : ℕ) (good : ℕ → ℕ → Bool → Bool) (s : ℕ) : Bool :=
  freeAt n W good (s / (W + 1) / (W + 1)) (s / (W + 1) % (W + 1)) (s % (W + 1))

section

variable {n W : ℕ} {good : ℕ → ℕ → Bool → Bool}

private theorem free_index {c p q : ℕ} (hp : p < W + 1) (hq : q < W + 1) :
    free n W good ((c * (W + 1) + p) * (W + 1) + q) = freeAt n W good c p q := by
  rw [free, div_index hq, Nat.mul_add_mod_of_lt hq, div_index hp, Nat.mul_add_mod_of_lt hp]

private theorem port_shared {v j : ℕ} (hv : v < n) (hj : j < n) (q : ℕ) :
    port n W v j + q = ((n + j) * (W + 1) + W) * (W + 1) + (v * (n + 1) + q) := by
  rw [port, ite_eq_left ⟨hv, hj⟩, Nat.add_assoc]

private theorem port_own {c p : ℕ} (h : ¬ (c < n ∧ p < n)) (q : ℕ) :
    port n W c p + q = (c * (W + 1) + p) * (W + 1) + q := by
  rw [port, ite_eq_right h]

private theorem port_le (hW : W = n * (n + 1)) {c p : ℕ} (hc : c < n + n) (hp : p < W + 1) :
    port n W c p + (W + 1) ≤ ((n + n) * (W + 1) + 1) * (W + 1) := by
  by_cases h : c < n ∧ p < n
  · have h₁ := index_lt (C := n + n) (L := W + 1) (show n + p < n + n by omega) W.lt_succ_self
    have h₂ := Nat.mul_le_mul_right (W + 1) (Nat.succ_le_of_lt h₁)
    have h₃ : c * (n + 1) + n < n * (n + 1) := index_lt h.1 n.lt_succ_self
    rw [port_shared h.1 h.2]
    rw [Nat.succ_mul] at h₂ ⊢
    omega
  · have h₁ := index_lt (C := n + n) hc hp
    have h₂ := Nat.mul_le_mul_right (W + 1) (Nat.succ_le_of_lt h₁)
    rw [port_own h]
    rw [Nat.succ_mul] at h₂ ⊢
    omega

private theorem satisfied_of_timetable (hW : W = n * (n + 1)) {pos : ℕ → ℕ → ℕ}
    (H : Timetable (n + n) (W + 1) (port n W) (free n W good) pos) :
    ∃ s : ℕ → Bool, ∀ j < n, ∃ v < n, good j v (s v) = true := by
  have hcol (v : ℕ) (hv : v < n) : v * (n + 1) + n < W := hW ▸ index_lt hv n.lt_succ_self
  have hown (c : ℕ) (hc : c < n + n) (p : ℕ) (hp : p < W + 1) (h : ¬ (c < n ∧ p < n)) :
      freeAt n W good c p (pos c p) = true := by
    have := H.free c hc p hp
    rwa [port_own h, free_index hp (H.lt c hc p hp)] at this
  have hlate (v : ℕ) (hv : v < n) (p : ℕ) (hp : p < W + 1) (h : n < p) : pos v p = p := by
    simpa [freeAt, hv, h.ne'] using hown v (by omega) p hp (by omega)
  have hwrap (v : ℕ) (hv : v < n) : pos v n = n ∨ pos v n = 0 := by
    have := hcol v hv
    simpa [freeAt, hv] using hown v (by omega) n (by omega) (by omega)
  have hstep (v : ℕ) (hv : v < n) (p : ℕ) (hp : p < n) : pos v p = p ∨ pos v p = p + 1 := by
    have h₁ := hcol v hv
    have h₂ := H.lt v (by omega) p (by omega)
    have h₃ : pos v p < n + 1 := by
      by_contra h
      have := H.inj v (by omega) p (by omega) _ h₂ (hlate v hv _ h₂ (by omega)).symm
      omega
    have := H.free v (by omega) p (by omega)
    rw [port_shared hv hp, free_index (by omega) (by omega), freeAt, ite_eq_right (by omega),
      ite_eq_left rfl, Nat.mul_add_mod_of_lt h₃, Nat.add_sub_cancel_left] at this
    simpa using (Bool.and_eq_true_iff.mp this).2
  -- The job `n` of a variable decides the positions of the earlier jobs.
  have hshift (v : ℕ) (hv : v < n) : ∀ p < n, pos v p = p + (decide (pos v n = 0)).toNat := by
    have h₁ := hcol v hv
    rcases hwrap v hv with h | h
    · have hstay (d : ℕ) : ∀ p, p + d = n → pos v p = p := by
        induction d with
        | zero =>
          rintro p rfl
          exact h
        | succ d ih =>
          intro p hp
          refine (hstep v hv p (by omega)).resolve_right fun h' => ?_
          have := H.inj v (by omega) p (by omega) (p + 1) (by omega)
            (h'.trans (ih (p + 1) (by omega)).symm)
          omega
      intro p hp
      rw [hstay (n - p) p (by omega), h, decide_eq_false (by omega)]
      rfl
    · intro p hp
      rw [h]
      induction p with
      | zero =>
        refine (hstep v hv 0 hp).resolve_left fun h' => ?_
        have := H.inj v (by omega) 0 (by omega) n (by omega) (h'.trans h.symm)
        omega
      | succ p ih =>
        refine (hstep v hv (p + 1) hp).resolve_left fun h' => ?_
        have := H.inj v (by omega) (p + 1) (by omega) p (by omega) (h'.trans (ih (by omega)).symm)
        omega
  refine ⟨fun v => decide (pos v n = 0), fun j hj => ?_⟩
  -- The last job of the clause takes the position `r` of another job, which goes to `W`.
  have hlt := H.lt (n + j) (by omega) W (by omega)
  have hlast := hown (n + j) (by omega) W (by omega) (by omega)
  generalize hr : pos (n + j) W = r at hlt hlast
  rw [freeAt, ite_eq_right (by omega), ite_eq_left rfl, Nat.add_sub_cancel_left,
    Bool.and_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq] at hlast
  obtain ⟨hrW, hmod⟩ := hlast
  have hv : r / (n + 1) < n := (Nat.div_lt_iff_lt_mul n.succ_pos).mpr (hW ▸ hrW)
  have hmoved := hown (n + j) (by omega) r hlt (by omega)
  rw [freeAt, ite_eq_right (by omega), ite_eq_right hrW.ne, Nat.add_sub_cancel_left,
    Bool.or_eq_true_iff, decide_eq_true_eq, Bool.and_eq_true_iff] at hmoved
  obtain h | ⟨-, hgood⟩ := hmoved
  · have := H.inj (n + j) (by omega) r hlt W (by omega) (h.trans hr.symm)
    omega
  · -- The variable `r / (n + 1)` leaves the slot of the last job of the clause.
    have hne : r % (n + 1) ≠ j + (decide (pos (r / (n + 1)) n = 0)).toNat := by
      intro h
      have := hcol _ hv
      have := H.sep (n + j) (by omega) W (by omega) (r / (n + 1)) (by omega) j (by omega) (by
        rw [port_own (by omega), port_shared hv hj, hshift _ hv j hj, ← h, hr, Nat.div_add_mod'])
      omega
    refine ⟨r / (n + 1), hv, ?_⟩
    change good j (r / (n + 1)) (decide (pos (r / (n + 1)) n = 0)) = true
    rwa [show decide (pos (r / (n + 1)) n = 0) = decide (r % (n + 1) = j) from ?_]
    rw [decide_eq_decide]
    constructor
    · intro h
      exact hmod.resolve_right (by simpa [h] using hne)
    · intro h
      by_contra h₀
      exact hne (by simp [h, h₀])

private theorem timetable_of_satisfied (hW : W = n * (n + 1)) {s : ℕ → Bool}
    (h : ∀ j < n, ∃ v < n, good j v (s v) = true) :
    ∃ pos, Timetable (n + n) (W + 1) (port n W) (free n W good) pos := by
  choose! v hv hgood using h
  have hcol (v : ℕ) (hv : v < n) : v * (n + 1) + n < W := hW ▸ index_lt hv n.lt_succ_self
  have hb (b : Bool) : b.toNat ≤ 1 := Bool.toNat_le b
  -- The position of the last job of the clause `j`.
  let q (j : ℕ) : ℕ := v j * (n + 1) + (j + (!s (v j)).toNat)
  have hq (j : ℕ) (hj : j < n) : q j < W := by
    have := hcol (v j) (hv j hj)
    have := hb (!s (v j))
    dsimp only [q]
    omega
  let pos (c p : ℕ) : ℕ :=
    if c < n then (if p < n then p + (s c).toNat else if p = n ∧ s c = true then 0 else p)
    else if p = W then q (c - n) else if p = q (c - n) then W else p
  have hshared (c p : ℕ) (hc : c < n) (hp : p < n) : pos c p = p + (s c).toNat := by
    simp only [pos, hc, hp, ↓reduceIte]
  have hlt (c : ℕ) (hc : c < n + n) (p : ℕ) (hp : p < W + 1) : pos c p < W + 1 := by
    have h₁ := hb (s c)
    have h₂ := hcol c
    have h₃ : ¬ c < n → q (c - n) < W := fun h => hq _ (by omega)
    dsimp only [pos]
    split_ifs <;> omega
  -- The job `p` of the variable `c` and the last job of the clause `p` use different slots.
  have hmeet (c p d r : ℕ) (hc : c < n) (hp : p < n) (hd : d < n + n) (hr : r < W + 1)
      (h : ¬ (d < n ∧ r < n)) : port n W c p + pos c p ≠ port n W d r + pos d r := by
    intro he
    have h₁ := hcol c hc
    have h₂ := hb (s c)
    rw [port_shared hc hp, port_own h, hshared c p hc hp] at he
    obtain ⟨h₃, h₄⟩ := index_inj (L := W + 1) (by omega) (hlt d hd r hr) he
    obtain ⟨rfl, rfl⟩ := index_inj (L := W + 1) (by omega) hr h₃
    have h₅ : pos (n + p) W = q p := by simp [pos]
    have h₆ := hb (!s (v p))
    rw [h₅] at h₄
    obtain ⟨rfl, h₇⟩ := index_inj (L := n + 1) (by omega) (by omega) h₄
    cases h : s (v p) <;> simp [h] at h₇
  refine ⟨pos, hlt, fun c hc p hp => ?_, fun c hc p hp r hr he => ?_,
    fun c hc p hp d hd r hr he => ?_⟩
  · by_cases h : c < n ∧ p < n
    · have h₁ := hcol c h.1
      have h₂ := hb (s c)
      rw [port_shared h.1 h.2, hshared c p h.1 h.2, free_index (by omega) (by omega), freeAt,
        ite_eq_right (by omega), ite_eq_left rfl, Nat.mul_add_mod_of_lt (by omega),
        Nat.add_sub_cancel_left]
      cases s c <;> simp <;> omega
    · rw [port_own h, free_index hp (hlt c hc p hp), freeAt]
      by_cases hcn : c < n
      · have hpn : ¬ p < n := fun hpn => h ⟨hcn, hpn⟩
        simp only [pos, hcn, hpn, ↓reduceIte]
        split_ifs with h' <;> simp [h']
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hcn)
        have hj : j < n := by omega
        have h₁ := hq j hj
        have h₂ := hb (!s (v j))
        have hdiv : q j / (n + 1) = v j := div_index (by omega)
        have hmod : q j % (n + 1) = j + (!s (v j)).toNat := Nat.mul_add_mod_of_lt (by omega)
        simp only [pos, hcn, ↓reduceIte, Nat.add_sub_cancel_left]
        split_ifs with h₃ h₄
        · rw [hmod]
          cases s (v j) <;> simp [h₁]
        · have := hgood j hj
          rw [h₄, hdiv, hmod]
          cases hs : s (v j) <;> simp_all
        · simp
  · have h₁ : ¬ c < n → q (c - n) < W := fun h => hq _ (by omega)
    dsimp only [pos] at he
    cases hs : s c <;> simp only [hs, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true,
      and_false, and_true, ↓reduceIte] at he <;> split_ifs at he <;> omega
  · by_cases h : c < n ∧ p < n <;> by_cases h' : d < n ∧ r < n
    · have h₁ := hcol c h.1
      have h₂ := hcol d h'.1
      have h₃ := hb (s c)
      have h₄ := hb (s d)
      rw [port_shared h.1 h.2, port_shared h'.1 h'.2, hshared c p h.1 h.2,
        hshared d r h'.1 h'.2] at he
      obtain ⟨h₅, h₆⟩ := index_inj (L := W + 1) (by omega) (by omega) he
      obtain ⟨h₇, -⟩ := index_inj (L := W + 1) (by omega) (by omega) h₅
      obtain ⟨rfl, -⟩ := index_inj (L := n + 1) (by omega) (by omega) h₆
      exact ⟨rfl, by omega⟩
    · exact (hmeet c p d r h.1 h.2 hd hr h' he).elim
    · exact (hmeet d r c p h'.1 h'.2 hc hp h he.symm).elim
    · rw [port_own h, port_own h'] at he
      exact index_inj hp hr (index_inj (hlt c hc p hp) (hlt d hd r hr) he).1

end

/-! ### Reading a dense formula -/

-- The code of a slot of a clause: `0` if it is empty, `1` for a positive literal and `2` for a
-- negative one.
private def slotCode (x : Option Bool) : ℕ := x.elim 0 fun b => if b then 1 else 2

-- The clauses that `decodeAux` reads from a bit string, with the codes of their slots, and one
-- more row for the unterminated rest of the bit string.
private def rows : List Bool → List (List ℕ)
  | false :: false :: w => [] :: rows w
  | false :: true :: w => (0 :: (rows w).headD []) :: (rows w).tail
  | true :: b :: w => ((if b then 2 else 1) :: (rows w).headD []) :: (rows w).tail
  | _ => [[]]

-- The value `b` of the variable `v` satisfies the clause `j`, or there is no clause `j`.
private def good (T : List (List ℕ)) (j v : ℕ) (b : Bool) : Bool :=
  decide (T.length ≤ j + 1) || decide ((T.getD j []).getD v 0 = if b then 1 else 2)

private theorem rows_cons (w : List Bool) : (rows w).headD [] :: (rows w).tail = rows w := by
  fun_cases rows w <;> rfl

private theorem rows_decodeAux (w : List Bool) (cur : Clause) :
    ∃ t, (cur.reverse.map slotCode ++ (rows w).headD []) :: (rows w).tail =
      (decodeAux w cur).map (List.map slotCode) ++ [t] := by
  induction w, cur using decodeAux.induct with
  | case1 w cur ih =>
    obtain ⟨t, ht⟩ := ih
    rw [List.reverse_nil, List.map_nil, List.nil_append, rows_cons] at ht
    exact ⟨t, by simp [rows, decodeAux, ht]⟩
  | case2 w cur ih => simpa [rows, decodeAux, slotCode] using ih
  | case3 b w cur ih => cases b <;> simpa [rows, decodeAux, slotCode] using ih
  | case4 w cur h₁ h₂ h₃ =>
    rw [decodeAux.eq_4 w cur h₁ h₂ h₃, rows.eq_4 w h₁ h₂ h₃]
    exact ⟨_, rfl⟩

private theorem sat_iff (w : List Bool) :
    SAT w ↔ ∃ s : ℕ → Bool, ∀ j < w.length + (rows w).length, ∃ v < w.length + (rows w).length,
      good (rows w) j v (s v) = true := by
  obtain ⟨t, ht⟩ := rows_decodeAux w []
  rw [List.reverse_nil, List.map_nil, List.nil_append, rows_cons] at ht
  change rows w = (decodeCNF w).map (List.map slotCode) ++ [t] at ht
  have hlen : (rows w).length = (decodeCNF w).length + 1 := by simp [ht]
  have hgood (j : ℕ) (hj : j < (decodeCNF w).length) (v : ℕ) (b : Bool) :
      good (rows w) j v b = true ↔ (decodeCNF w)[j][v]? = some (some b) := by
    have hrow : (rows w).getD j [] = (decodeCNF w)[j].map slotCode := by
      simp [ht, List.getElem?_append_left, hj]
    have hcode : (((decodeCNF w)[j].map slotCode).getD v 0 = if b then 1 else 2) ↔
        (decodeCNF w)[j][v]? = some (some b) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      rcases (decodeCNF w)[j][v]? with _ | _ | b' <;> cases b <;> try cases b'
      all_goals simp [slotCode]
    rw [good, hrow, Bool.or_eq_true_iff, decide_eq_true_eq, decide_eq_true_eq, hcode]
    exact or_iff_right (by omega)
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun v => a.getD v false, fun j hj => ?_⟩
    by_cases hj' : j < (decodeCNF w).length
    · have hmem := List.getElem_mem hj'
      obtain ⟨v, b, hv, hb⟩ := ha _ hmem
      have h₁ := length_le_of_mem_decodeAux w [] _ hmem
      have h₂ := (List.getElem?_eq_some_iff.mp hv).1
      rw [List.length_nil, Nat.zero_add] at h₁
      exact ⟨v, by omega, (hgood j hj' v _).mpr (by simp [hv, hb])⟩
    · exact ⟨0, by omega, by rw [good, decide_eq_true (by omega), Bool.true_or]⟩
  · rintro ⟨s, hs⟩
    refine ⟨(List.range (w.length + (rows w).length)).map s, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨v, hv, h⟩ := hs j (by omega)
    exact ⟨v, s v, (hgood j hj v _).mp h, by simp [hv]⟩

-- The transitions of a scan that writes the encoding of the rows. The state holds the first bit
-- of a pair.
private def readSlot : Option Bool → Bool → Option Bool × List Bool
  | none, a => (some a, [])
  | some false, false => (none, [false])
  | some false, true => (none, [true, false])
  | some true, false => (none, [true, true, true, true, true, false])
  | some true, true => (none, [true, true, true, false, true, true, true, true, true, false])

private theorem scan_readSlot (w : List Bool) :
    StreamScan.scan readSlot (fun _ => [false]) none w = bitEncode (rows w) := by
  induction w using rows.induct with
  | case1 w ih =>
    change [false] ++ StreamScan.scan readSlot (fun _ => [false]) none w = _
    rw [ih]
    rfl
  | case2 w ih =>
    change [true, false] ++ StreamScan.scan readSlot (fun _ => [false]) none w = _
    rw [ih, ← rows_cons w]
    rfl
  | case3 b w ih =>
    rw [← rows_cons w] at ih
    cases b
    · change [true, true, true, true, true, false] ++
        StreamScan.scan readSlot (fun _ => [false]) none w = _
      rw [ih]
      rfl
    · change [true, true, true, false, true, true, true, true, true, false] ++
        StreamScan.scan readSlot (fun _ => [false]) none w = _
      rw [ih]
      rfl
  | case4 w h₁ h₂ h₃ =>
    rw [rows.eq_4 w h₁ h₂ h₃]
    match w, h₁, h₂, h₃ with
    | [], _, _, _ => rfl
    | [_], _, _, _ => rfl
    | false :: false :: w, h₁, _, _ => exact (h₁ w rfl).elim
    | false :: true :: w, _, h₂, _ => exact (h₂ w rfl).elim
    | true :: b :: w, _, _, h₃ => exact (h₃ b w rfl).elim

/-! ### Polynomial time -/

section

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyIf {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hP : PolyRaw fun a => decide (P a)) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if P a then f a else g a :=
  (PolyRaw.ite hP hf hg).congr fun a => by simp

-- An entry of a list, for a default value with an empty encoding.
private theorem polyEntry {d : β} (hd : bitEncode d = []) {l : α → List β} {i : α → ℕ}
    (hl : PolyRaw l) (hi : PolyRaw i) : PolyRaw fun a => (l a).getD (i a) d := by
  have hhead : PolyRaw fun l : List β => l.headD d :=
    ⟨FrameLoop.firstFrame, FrameLoop.polyFirstFrame, fun l => by
      cases l <;> simp [PolyRaw.encode_nil, PolyRaw.encode_cons, hd]⟩
  refine (((hl.pair hi).comp PolyRaw.dropTakeOne).comp hhead).congr fun a => ?_
  simp [List.headD_eq_head?_getD, List.head?_take]

private theorem polyGood {T : α → List (List ℕ)} {j v : α → ℕ} {b : α → Bool} (hT : PolyRaw T)
    (hj : PolyRaw j) (hv : PolyRaw v) (hb : PolyRaw b) :
    PolyRaw fun a => good (T a) (j a) (v a) (b a) :=
  PolyRaw.boolOp or
    (((hT.comp PolyRaw.length).pair (hj.comp PolyRaw.succ)).comp BinaryNatArith.natLe_raw)
    (((polyEntry rfl (polyEntry rfl hT hj) hv).pair
      (PolyRaw.ite hb (PolyRaw.const 1) (PolyRaw.const 2))).comp PolyRaw.natEq)

private theorem polyPort {n W c p : α → ℕ} (hn : PolyRaw n) (hW : PolyRaw W) (hc : PolyRaw c)
    (hp : PolyRaw p) : PolyRaw fun a => port (n a) (W a) (c a) (p a) := by
  have hL := hW.comp PolyRaw.succ
  exact polyIf
    ((PolyRaw.boolOp and ((hc.pair hn).comp PolyRaw.natLt)
      ((hp.pair hn).comp PolyRaw.natLt)).congr fun a => (Bool.decide_and _ _).symm)
    ((((((hn.natAdd hp).natMul hL).natAdd hW).natMul hL).natAdd (hc.natMul (hn.comp PolyRaw.succ))))
    (((hc.natMul hL).natAdd hp).natMul hL)

private theorem polyFree {n W s : α → ℕ} {T : α → List (List ℕ)} (hn : PolyRaw n)
    (hW : PolyRaw W) (hT : PolyRaw T) (hs : PolyRaw s) :
    PolyRaw fun a => free (n a) (W a) (good (T a)) (s a) := by
  have hL := hW.comp PolyRaw.succ
  have hD := hn.comp PolyRaw.succ
  have hr := hs.natDiv hL
  have hc := hr.natDiv hL
  have hmod : PolyRaw fun x : ℕ × ℕ => x.1 % x.2 := BinaryNatArith.natMod_raw
  have hp := (hr.pair hL).comp hmod
  have hq := (hs.pair hL).comp hmod
  have hj := hc.natSub hn
  have hv := (hq.pair hD).comp hmod
  have hqp := (hq.pair hp).comp PolyRaw.natEq
  exact polyIf ((hc.pair hn).comp PolyRaw.natLt)
    (PolyRaw.boolOp or hqp (PolyRaw.boolOp and ((hp.pair hn).comp PolyRaw.natEq)
      ((hq.pair (PolyRaw.const 0)).comp PolyRaw.natEq)))
    (polyIf ((hp.pair hW).comp PolyRaw.natEq)
      (PolyRaw.boolOp and ((hq.pair hW).comp PolyRaw.natLt)
        (PolyRaw.boolOp or ((hv.pair hj).comp PolyRaw.natEq)
          ((hv.pair (hj.comp PolyRaw.succ)).comp PolyRaw.natEq)))
      (PolyRaw.boolOp or hqp (PolyRaw.boolOp and ((hq.pair hW).comp PolyRaw.natEq)
        (polyGood hT hj (hp.natDiv hD)
          ((((hp.pair hD).comp hmod).pair hj).comp PolyRaw.natEq)))))

end

-- The instance for a formula with `n` variables and `n` clauses.
private def formulaInstance (n : ℕ) (T : List (List ℕ)) : UnitFlowShopDelaysWeightedInstance :=
  tableInstance (n + n) (n * (n + 1) + 1)
    (((n + n) * (n * (n + 1) + 1) + 1) * (n * (n + 1) + 1)) (port n (n * (n + 1)))
    (free n (n * (n + 1)) (good T))

private theorem polyFormulaInstance :
    PolyRaw fun a : List Bool × List (List ℕ) => formulaInstance (a.1.length + a.2.length) a.2 := by
  have hn : PolyRaw fun a : List Bool × List (List ℕ) => a.1.length + a.2.length :=
    (PolyRaw.fst.comp PolyRaw.length).natAdd (PolyRaw.snd.comp PolyRaw.length)
  have hW := hn.natMul (hn.comp PolyRaw.succ)
  have hL := hW.comp PolyRaw.succ
  have hC := hn.natAdd hn
  have hM := ((hC.natMul hL).comp PolyRaw.succ).natMul hL
  have hN := hM.natAdd (hC.natMul hL)
  have hrange := PolyRaw.range hN (((Polynomial.X + Polynomial.X) *
      (Polynomial.X * (Polynomial.X + 1) + 1) + 1) * (Polynomial.X * (Polynomial.X + 1) + 1) +
      (Polynomial.X + Polynomial.X) * (Polynomial.X * (Polynomial.X + 1) + 1)) fun a => by
    have h₁ := PolyRaw.length_le_encode_list a.1
    have h₂ := PolyRaw.length_le_encode_list a.2
    refine le_trans (le_of_eq ?_) (TM2Composition.eval_mono _
      (show a.1.length + a.2.length ≤ (bitEncode a).length by
        rw [PolyRaw.encode_prod, List.length_append, length_delimit]
        omega))
    simp
  -- The jobs, as functions of the formula and of their index.
  have hfst {f : List Bool × List (List ℕ) → ℕ} (hf : PolyRaw f) :
      PolyRaw fun p : (List Bool × List (List ℕ)) × ℕ => f p.1 := PolyRaw.fst.comp hf
  have hk : PolyRaw fun p : (List Bool × List (List ℕ)) × ℕ => p.2 := PolyRaw.snd
  have hi := hk.natSub (hfst hM)
  have hc := hi.natDiv (hfst hL)
  have hw := (hfst hC).natSub hc
  have hfree := polyFree (hfst hn) (hfst hW) (PolyRaw.fst.comp PolyRaw.snd) hk
  have hport := polyPort (hfst hn) (hfst hW) hc ((hi.pair (hfst hL)).comp BinaryNatArith.natMod_raw)
  have hjob := polyIf ((hk.pair (hfst hM)).comp PolyRaw.natLt)
    (((hfst hN).natAdd (PolyRaw.ite hfree (hfst hM) (PolyRaw.const 0))).pair
      (((hfst hM).natAdd (hfst hC)).natSub hk))
    (((hw.natMul (hfst hL)).natAdd hport).pair hw)
  -- The PARTITION machine writes the sum of a list as the target of its SUBSET-SUM instance.
  have hsum : PolyRaw fun l : List ℕ => l.sum :=
    ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp FrameLoop.polyFirstFrame,
      fun l => by simp [Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]⟩
  exact (PolyRaw.listMap hrange hjob).pair ((PolyRaw.listMap hrange ((hjob.comp PolyRaw.snd).natMul
    ((hk.natAdd (PolyRaw.const 2)).natAdd (hjob.comp PolyRaw.fst)))).comp hsum)

/-! ### The reduction -/

private def reduce (w : List Bool) : List Bool :=
  bitEncode (formulaInstance (w.length + (rows w).length) (rows w))

private theorem polyReduce : ComplexityTheory.IsPolyTime reduce := by
  have hrows : PolyRaw rows := by
    refine .of_bits (KeyTheorems.PHCollapse.polyDecode ?_)
    rw [← funext scan_readSlot]
    exact StreamScan.polyScan _ _ _
  exact ((PolyRaw.id.pair hrows).comp polyFormulaInstance).isPolyTime.comp
    KeyTheorems.PHCollapse.polyEncode

private theorem reduce_correct (w : List Bool) :
    denseSatDec w = unitFlowShopDelaysWeightedDec (reduce w) := by
  classical
  rw [Bool.eq_iff_iff, denseSatDec, decide_eq_true_eq, sat_iff]
  simp only [reduce, unitFlowShopDelaysWeightedDec, bitDecode_bitEncode]
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨pos, H⟩ := timetable_of_satisfied rfl hs
    exact ⟨trivial, feasible_of_timetable (fun c hc p hp => port_le rfl hc hp) H⟩
  · rintro ⟨-, h⟩
    obtain ⟨pos, H⟩ := timetable_of_feasible (fun c hc p hp => port_le rfl hc hp) h
    exact satisfied_of_timetable rfl H

/-- **SAT reduces to F2|p_ij=1;t_j|Σw_jC_j.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brucker, Cheng, Knust and Shakhlevich (2004). -/
public theorem satDec_polyManyOneRed_unitFlowShopDelaysWeighted :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitFlowShopDelaysWeightedDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopDelaysWeighted
