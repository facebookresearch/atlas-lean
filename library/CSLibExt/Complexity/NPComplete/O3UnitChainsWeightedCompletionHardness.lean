/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletionDefs

import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to the three-machine unit open shop with chains

The objective is the sum of the weighted completion times of the jobs. The reduction preserves
acceptance on every bit string, including malformed encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion

/-! ## Tight three-machine schedules -/

namespace Tight

open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open Finset

/- Rank of `j` under an injective map: the number of values below `f j`. -/
private def rank {n : ℕ} (f : Fin n → ℕ) (j : Fin n) : ℕ := (univ.filter fun i => f i < f j).card

private theorem rank_le {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) (j : Fin n) :
    rank f j ≤ f j := by
  have h := card_le_card_of_injOn (s := univ.filter fun i => f i < f j) (t := range (f j)) f
    (fun i hi => by simpa using (mem_filter.mp hi).2) (fun a _ b _ hab => hf hab)
  simpa [rank] using h

private theorem rank_lt {n : ℕ} {f : Fin n → ℕ} {i j : Fin n} (h : f i < f j) :
    rank f i < rank f j := by
  let A := univ.filter fun x => f x < f i
  have hi : i ∉ A := by simp [A]
  have hle : insert i A ⊆ univ.filter fun x => f x < f j :=
    insert_subset (mem_filter.mpr ⟨mem_univ _, h⟩) fun x hx =>
      mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hx).2).trans h⟩
  have hsize := card_le_card hle
  rw [card_insert_of_notMem hi] at hsize
  exact hsize

private theorem rank_injective {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) :
    Function.Injective (rank f) := by
  intro i j h
  exact hf (le_antisymm (le_of_not_gt fun h' => (rank_lt h').ne h.symm)
    (le_of_not_gt fun h' => (rank_lt h').ne h))

private theorem rank_lt_n {n : ℕ} (f : Fin n → ℕ) (j : Fin n) : rank f j < n := by
  have : (univ.filter fun i => f i < f j).card < (univ : Finset (Fin n)).card :=
    card_lt_card ⟨filter_subset _ _, fun h => by simpa using h (mem_univ j)⟩
  simpa [rank] using this

private theorem sum_rank {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) :
    ∑ j, rank f j = ∑ i ∈ range n, i := by
  apply sum_nbij (fun j => rank f j)
  · intro j _; simpa using rank_lt_n f j
  · intro a _ b _ h; exact rank_injective hf h
  · intro x hx
    have himg : (univ.image (rank f)) = range n := by
      apply eq_of_subset_of_card_le
      · intro y hy; obtain ⟨j, _, rfl⟩ := mem_image.mp hy; simpa using rank_lt_n f j
      · rw [card_image_of_injective _ (rank_injective hf)]; simp
    have : x ∈ univ.image (rank f) := himg ▸ (by simpa using hx)
    obtain ⟨j, _, hj⟩ := mem_image.mp this
    exact ⟨j, mem_univ _, hj⟩
  · intro _ _; rfl

/- Distinct start times on one machine: `∑_j σ_j ≥ 0 + 1 + ⋯ + (n - 1)`. -/
private theorem sum_ge_of_injective {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) :
    ∑ i ∈ range n, i ≤ ∑ j, f j := by
  rw [← sum_rank hf]
  exact sum_le_sum fun j _ => rank_le hf j

private theorem completionTime_eq {n : ℕ} (σ : Fin 3 → Fin n → ℕ) (j : Fin n) :
    completionTime (fun _ _ => 1) (fun j k => σ k j) j =
      max (σ 0 j + 1) (max (σ 1 j + 1) (σ 2 j + 1)) := by
  simp only [completionTime]
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    fin_cases k <;> simp
  · refine max_le ?_ (max_le ?_ ?_)
    · exact Finset.le_sup (f := fun k => σ k j + 1) (mem_univ 0)
    · exact Finset.le_sup (f := fun k => σ k j + 1) (mem_univ 1)
    · exact Finset.le_sup (f := fun k => σ k j + 1) (mem_univ 2)

/- Three distinct start times: `3 C_j ≥ ∑_k σ_kj + 6`. -/
private theorem three_mul_completion {n : ℕ} {σ : Fin 3 → Fin n → ℕ}
    (hj : ∀ j, Function.Injective fun k => σ k j) (j : Fin n) :
    σ 0 j + σ 1 j + σ 2 j + 6 ≤ 3 * completionTime (fun _ _ => 1) (fun j k => σ k j) j := by
  rw [completionTime_eq]
  have h01 : σ 0 j ≠ σ 1 j := fun h => by simpa using hj j h
  have h02 : σ 0 j ≠ σ 2 j := fun h => by simpa using hj j h
  have h12 : σ 1 j ≠ σ 2 j := fun h => by simpa using hj j h
  rcases le_total (σ 0 j) (σ 1 j) with a | a <;> rcases le_total (σ 1 j) (σ 2 j) with b | b <;>
    rcases le_total (σ 0 j) (σ 2 j) with c | c <;>
    simp only [max_eq_left, max_eq_right, Nat.add_le_add_iff_right, a, b, c] <;> omega

/- `∑_j C_j ≥ n(n+3)/2` for every unit three-machine open-shop schedule. -/
private theorem sum_completion_ge {n : ℕ} {A : List (ℕ × ℕ)} {σ : Fin 3 → Fin n → ℕ}
    (hs : IsUnitOpenShopSchedule 3 n A σ) :
    n * (n + 3) ≤ 2 * ∑ j, completionTime (fun _ _ => 1) (fun j k => σ k j) j := by
  have h3 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => three_mul_completion hs.2.1 j
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib] at h3
  have g0 := sum_ge_of_injective (hs.1 0)
  have g1 := sum_ge_of_injective (hs.1 1)
  have g2 := sum_ge_of_injective (hs.1 2)
  have gauss := Finset.sum_range_id_mul_two n
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel] at gauss
    nlinarith

/- Equality case: every machine is busy exactly on `[0, n)` and each job runs on three
consecutive times. -/
private theorem tight_of_eq {n : ℕ} {A : List (ℕ × ℕ)} {σ : Fin 3 → Fin n → ℕ}
    (hs : IsUnitOpenShopSchedule 3 n A σ)
    (heq : 2 * ∑ j, completionTime (fun _ _ => 1) (fun j k => σ k j) j ≤ n * (n + 3)) :
    (∀ k j, σ k j < n) ∧
      ∀ j, σ 0 j + σ 1 j + σ 2 j + 6 = 3 * completionTime (fun _ _ => 1) (fun j k => σ k j) j := by
  set C := fun j => completionTime (fun _ _ => 1) (fun j k => σ k j) j with hC
  have hle : ∀ j ∈ (univ : Finset (Fin n)), σ 0 j + σ 1 j + σ 2 j + 6 ≤ 3 * C j :=
    fun j _ => three_mul_completion hs.2.1 j
  have h3 := sum_le_sum hle
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib] at h3
  have g0 := sum_ge_of_injective (hs.1 0)
  have g1 := sum_ge_of_injective (hs.1 1)
  have g2 := sum_ge_of_injective (hs.1 2)
  have gauss := Finset.sum_range_id_mul_two n
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
  have key : ∀ k, ∑ j, σ k j = ∑ i ∈ range n, i ∧
      ∑ j, (σ 0 j + σ 1 j + σ 2 j + 6) = ∑ j, 3 * C j := by
    intro k
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel] at gauss
      have e1 : ∑ j, (σ 0 j + σ 1 j + σ 2 j + 6) = ∑ j, σ 0 j + ∑ j, σ 1 j + ∑ j, σ 2 j +
          (m + 1) * 6 := by
        simp [sum_add_distrib]
      have e2 : ∑ j, 3 * C j = 3 * ∑ j, C j := by rw [mul_sum]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        refine ⟨by nlinarith, by rw [e1, e2]; nlinarith⟩
  refine ⟨fun k j => ?_, fun j => ?_⟩
  · have hk := (key k).1
    rw [← sum_rank (hs.1 k)] at hk
    have hpt := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ (univ : Finset (Fin n))) =>
      rank_le (hs.1 k) j)).mp hk.symm j (mem_univ _)
    rw [← hpt]
    exact rank_lt_n _ _
  · exact (sum_eq_sum_iff_of_le hle).mp (key 0).2 j (mem_univ _)

/- Three distinct naturals whose sum is `3 · max - 3`: they are consecutive. -/
private theorem consec {a b c : ℕ} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (e : a + b + c + 6 = 3 * max (a + 1) (max (b + 1) (c + 1))) :
    (min a (min b c) ≤ a ∧ a ≤ min a (min b c) + 2) ∧
      (min a (min b c) ≤ b ∧ b ≤ min a (min b c) + 2) ∧
      (min a (min b c) ≤ c ∧ c ≤ min a (min b c) + 2) ∧
      max (a + 1) (max (b + 1) (c + 1)) = min a (min b c) + 3 := by
  simp only [max_def, min_def] at e ⊢
  split_ifs at e ⊢ <;> omega

/- The extraction: in a tight schedule, the block of a job is `⌊s_j / 3⌋` for its first start
`s_j`, and the machine it uses at time `3 b_j + 2` is its lane. -/
private theorem extract {H : ℕ} {A : List (ℕ × ℕ)} {σ : Fin 3 → Fin (3 * H) → ℕ}
    (hs : IsUnitOpenShopSchedule 3 (3 * H) A σ)
    (hlt : ∀ k j, σ k j < 3 * H)
    (hcons : ∀ j, σ 0 j + σ 1 j + σ 2 j + 6 =
      3 * completionTime (fun _ _ => 1) (fun j k => σ k j) j) :
    ∃ (blk : Fin (3 * H) → ℕ) (lane : Fin (3 * H) → Fin 3),
      (∀ j, blk j < H) ∧ Function.Injective (fun j => (blk j, lane j)) ∧
      (∀ i j, UnitFlowShopPrecedenceMakespan.Prec A i j → blk i < blk j) ∧
      ∀ j, 3 * blk j + 3 ≤ completionTime (fun _ _ => 1) (fun j k => σ k j) j := by
  let s : Fin (3 * H) → ℕ := fun j => min (σ 0 j) (min (σ 1 j) (σ 2 j))
  have hdist (j) : σ 0 j ≠ σ 1 j ∧ σ 0 j ≠ σ 2 j ∧ σ 1 j ≠ σ 2 j :=
    ⟨fun h => by simpa using hs.2.1 j h, fun h => by simpa using hs.2.1 j h,
      fun h => by simpa using hs.2.1 j h⟩
  have hc (j) := by
    have e := hcons j
    rw [completionTime_eq] at e
    exact consec (hdist j).1 (hdist j).2.1 (hdist j).2.2 e
  have hCs (j) : completionTime (fun _ _ => 1) (fun j k => σ k j) j = s j + 3 := by
    rw [completionTime_eq]; exact (hc j).2.2.2
  have hrange (j) : ∀ k, s j ≤ σ k j ∧ σ k j ≤ s j + 2 := by
    intro k; fin_cases k
    · exact (hc j).1
    · exact (hc j).2.1
    · exact (hc j).2.2.1
  have hcover (j) (t : ℕ) (h1 : s j ≤ t) (h2 : t ≤ s j + 2) : ∃ k, σ k j = t := by
    have r0 := hrange j 0; have r1 := hrange j 1; have r2 := hrange j 2
    obtain ⟨d1, d2, d3⟩ := hdist j
    by_contra hne
    simp only [not_exists] at hne
    have e0 := hne 0; have e1 := hne 1; have e2 := hne 2
    omega
  choose lane hlane using fun j => hcover j (3 * (s j / 3) + 2) (by omega) (by omega)
  refine ⟨fun j => s j / 3, lane, fun j => ?_, ?_, ?_, fun j => ?_⟩
  · have := hlt 0 j; have := hrange j 0
    change s j / 3 < H
    omega
  · intro i j h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hb, hl⟩ := h
    have hi := hlane i; have hj := hlane j
    rw [hl] at hi
    exact hs.1 (lane j) (hi.trans (by rw [hb]; exact hj.symm))
  · intro i j hij
    have hp := hs.2.2 i j hij
    obtain ⟨k, hk⟩ := hcover i (s i + 2) (by omega) le_rfl
    obtain ⟨k', hk'⟩ := hcover j (s j) le_rfl (by omega)
    have := hp k k'
    change s i / 3 < s j / 3
    omega
  · rw [hCs j]
    change 3 * (s j / 3) + 3 ≤ s j + 3
    omega

/- From blocks and lanes to an open-shop schedule: job `j` runs its operation on machine `k`
at time `3 b_j + (k + ℓ_j) mod 3`. -/
private def ofBlocks {n : ℕ} (blk : Fin n → ℕ) (lane : Fin n → Fin 3) : Fin 3 → Fin n → ℕ :=
  fun k j => 3 * blk j + ((k : ℕ) + lane j) % 3

private theorem ofBlocks_schedule {n : ℕ} {A : List (ℕ × ℕ)} {blk : Fin n → ℕ}
    {lane : Fin n → Fin 3}
    (hinj : Function.Injective fun j => (blk j, lane j))
    (harc : ∀ i j, UnitFlowShopPrecedenceMakespan.Prec A i j → blk i < blk j) :
    IsUnitOpenShopSchedule 3 n A (ofBlocks blk lane) := by
  refine ⟨fun k i j h => ?_, fun j k k' h => ?_, fun i j hij k k' => ?_⟩
  · simp only [ofBlocks] at h
    have hk := Nat.mod_lt ((k : ℕ) + lane i) (show 0 < 3 by norm_num)
    have hk' := Nat.mod_lt ((k : ℕ) + lane j) (show 0 < 3 by norm_num)
    have hb : blk i = blk j := by omega
    have hm : ((k : ℕ) + lane i) % 3 = ((k : ℕ) + lane j) % 3 := by omega
    have hl : lane i = lane j := by
      have := (lane i).isLt; have := (lane j).isLt; have := k.isLt
      apply Fin.ext; omega
    exact hinj (by simp [hb, hl])
  · simp only [ofBlocks] at h
    have := (lane j).isLt; have := k.isLt; have := k'.isLt
    apply Fin.ext; omega
  · have h := harc i j hij
    simp only [ofBlocks]
    have := Nat.mod_lt ((k : ℕ) + lane i) (show 0 < 3 by norm_num)
    omega

private theorem ofBlocks_completion {n : ℕ} (blk : Fin n → ℕ) (lane : Fin n → Fin 3) (j : Fin n) :
    completionTime (fun _ _ => 1) (fun j k => ofBlocks blk lane k j) j = 3 * blk j + 3 := by
  rw [completionTime_eq]
  simp only [ofBlocks]
  have := (lane j).isLt
  have : (lane j : ℕ) = 0 ∨ (lane j : ℕ) = 1 ∨ (lane j : ℕ) = 2 := by omega
  rcases this with h | h | h <;> simp [h]

/- The block sum of a zero-idle block schedule of `3H` jobs. -/
private theorem sum_blocks {H : ℕ} {blk : Fin (3 * H) → ℕ} {lane : Fin (3 * H) → Fin 3}
    (hlt : ∀ j, blk j < H) (hinj : Function.Injective fun j => (blk j, lane j)) :
    2 * ∑ j, (3 * blk j + 3) = 3 * H * (3 * H + 3) := by
  have hbij : ∑ j, (3 * blk j + 3) = ∑ p ∈ range H ×ˢ (univ : Finset (Fin 3)), (3 * p.1 + 3) := by
    apply sum_nbij (fun j => (blk j, lane j))
    · intro j _; simp [hlt j]
    · intro a _ b _ h; exact hinj h
    · intro p hp
      have himg : univ.image (fun j => (blk j, lane j)) = range H ×ˢ (univ : Finset (Fin 3)) := by
        apply eq_of_subset_of_card_le
        · intro y hy; obtain ⟨j, _, rfl⟩ := mem_image.mp hy; simp [hlt j]
        · rw [card_image_of_injective _ hinj]; simp [Nat.mul_comm]
      rw [← himg] at hp
      obtain ⟨j, _, hj⟩ := mem_image.mp hp
      exact ⟨j, mem_univ _, hj⟩
    · intro _ _; rfl
  rw [hbij, sum_product]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have g := Finset.sum_range_id_mul_two H
  have e : ∀ H : ℕ, ∑ x ∈ range H, 3 * (3 * x + 3) = 9 * ∑ x ∈ range H, x + 9 * H := by
    intro H
    induction H with
    | zero => simp
    | succ k ih => rw [sum_range_succ, sum_range_succ, ih]; ring
  rw [e]
  rcases H with _ | m
  · simp
  · simp only [Nat.add_sub_cancel] at g
    nlinarith

/- **Heavy weights force blocks.** With a weight `W` on every job beyond its own weight `v j`, and
`K' < W`, the open-shop instance meets the bound `W · M + K'` (`M = n(n + 3)/2`, `n = 3H`)
exactly when
some zero-idle block schedule with `H` blocks of three lanes has `∑_j v_j (3 b_j + 3) ≤ K'`. -/
private theorem heavy_iff {H : ℕ} {A : List (ℕ × ℕ)} (v : Fin (3 * H) → ℕ) {W K' : ℕ}
    (hW : K' < W) :
    (∃ σ : Fin 3 → Fin (3 * H) → ℕ, IsUnitOpenShopSchedule 3 (3 * H) A σ ∧
      ∑ j, (W + v j) * completionTime (fun _ _ => 1) (fun j k => σ k j) j ≤
        W * (3 * H * (3 * H + 3) / 2) + K') ↔
    ∃ (blk : Fin (3 * H) → ℕ) (lane : Fin (3 * H) → Fin 3), (∀ j, blk j < H) ∧
      Function.Injective (fun j => (blk j, lane j)) ∧
      (∀ i j, UnitFlowShopPrecedenceMakespan.Prec A i j → blk i < blk j) ∧
      ∑ j, v j * (3 * blk j + 3) ≤ K' := by
  have hev : 2 * (3 * H * (3 * H + 3) / 2) = 3 * H * (3 * H + 3) := by
    obtain ⟨r, hr⟩ := Nat.even_mul_succ_self H
    have h9 : 3 * H * (3 * H + 3) = 9 * (H * (H + 1)) := by ring
    rw [h9, hr]
    omega
  constructor
  · rintro ⟨σ, hs, hcost⟩
    have hA := sum_completion_ge hs
    have hsplit : ∑ j, (W + v j) * completionTime (fun _ _ => 1) (fun j k => σ k j) j =
        W * ∑ j, completionTime (fun _ _ => 1) (fun j k => σ k j) j +
          ∑ j, v j * completionTime (fun _ _ => 1) (fun j k => σ k j) j := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [hsplit] at hcost
    have hS : ∑ j, completionTime (fun _ _ => 1) (fun j k => σ k j) j ≤
        3 * H * (3 * H + 3) / 2 := by
      by_contra hgt
      push Not at hgt
      have h1 : W * (3 * H * (3 * H + 3) / 2 + 1) ≤
          W * ∑ j, completionTime (fun _ _ => 1) (fun j k => σ k j) j :=
        Nat.mul_le_mul_left _ hgt
      rw [Nat.mul_succ] at h1
      omega
    obtain ⟨hlt, hcons⟩ := tight_of_eq hs (by omega)
    obtain ⟨blk, lane, hb, hinj, harc, hle⟩ := extract hs hlt hcons
    refine ⟨blk, lane, hb, hinj, harc, ?_⟩
    have hSeq : ∑ j, completionTime (fun _ _ => 1) (fun j k => σ k j) j =
        3 * H * (3 * H + 3) / 2 := by omega
    have hvC : ∑ j, v j * completionTime (fun _ _ => 1) (fun j k => σ k j) j ≤ K' := by
      rw [hSeq] at hcost; omega
    exact (sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hle j)).trans hvC
  · rintro ⟨blk, lane, hb, hinj, harc, hcost⟩
    refine ⟨ofBlocks blk lane, ofBlocks_schedule hinj harc, ?_⟩
    simp only [ofBlocks_completion]
    have hsplit : ∑ j, (W + v j) * (3 * blk j + 3) =
        W * ∑ j, (3 * blk j + 3) + ∑ j, v j * (3 * blk j + 3) := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    have h2 := sum_blocks hb hinj
    rw [hsplit, show ∑ j, (3 * blk j + 3) = 3 * H * (3 * H + 3) / 2 by omega]
    omega

end Tight

/-! ## Occupied intervals and paths of adjacent runs -/

namespace Windows
open Finset

variable {ι : Type} [Fintype ι]

private def busy (s d : ι → ℕ) (t : ℕ) : Finset ι :=
  univ.filter fun i => s i ≤ t ∧ t < s i + d i

private structure Full (s d : ι → ℕ) (H : ℕ) : Prop where
  pos : ∀ i, 0 < d i
  bound : ∀ i, s i + d i ≤ H
  slots : ∀ t < H, (busy s d t).card = 3

private def Apart (s d : ι → ℕ) (A : Finset ι) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → s i + d i ≤ s j ∨ s j + d j ≤ s i

variable {s d : ι → ℕ} {H : ℕ}

private theorem Full.next (h : Full s d H) {t : ℕ} (ht : t < H)
    (he : ∃ i, s i + d i = t) : ∃ j, s j = t := by
  obtain ⟨i, hi⟩ := he
  have := h.pos i
  by_contra! hn
  have hsub : busy s d t ⊂ busy s d (t - 1) := by
    constructor
    · intro j hj
      simp only [busy, mem_filter, mem_univ, true_and] at hj ⊢
      have := hn j
      omega
    · intro hback
      have hmem : i ∈ busy s d (t - 1) := by simp only [busy, mem_filter, mem_univ, true_and]; omega
      have := hback hmem
      simp [busy, hi] at this
  have hc := card_lt_card hsub
  rw [h.slots _ ht, h.slots _ (by omega)] at hc
  omega

-- The path starts after a specified completed run. Every selected run on the path
-- starts at the initial boundary or at a finish of the preceding run.
private theorem Full.path (h : Full s d H) (t : ℕ) (ht : t ≤ H) (he : ∃ i, s i + d i = t) :
    ∃ A : Finset ι, (∀ i ∈ A, t ≤ s i) ∧ Apart s d A ∧
      t + ∑ i ∈ A, d i = H ∧
      ∀ i ∈ A, s i = t + ∑ j ∈ A with s j < s i, d j := by
  classical
  rcases ht.eq_or_lt with rfl | hlt
  · exact ⟨∅, by simp, by simp [Apart], by simp, by simp⟩
  obtain ⟨i, hi⟩ := h.next hlt he
  have hpos := h.pos i
  obtain ⟨A, hA, hdis, hsum, hstart⟩ := h.path (s i + d i) (h.bound i) ⟨i, rfl⟩
  have hni : i ∉ A := fun hmem => by have := hA i hmem; omega
  refine ⟨insert i A, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · omega
    · have := hA j hj; omega
  · intro j hj k hk hjk
    rcases mem_insert.mp hj with hji | hj' <;> rcases mem_insert.mp hk with hki | hk'
    · exact (hjk (hji.trans hki.symm)).elim
    · exact Or.inl (hji.symm ▸ hA _ hk')
    · exact Or.inr (hki.symm ▸ hA _ hj')
    · exact hdis _ hj' _ hk' hjk
  · rw [sum_insert hni]; omega
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · have hempty : (A.filter fun k => s k < s j) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro k hk
        obtain ⟨hk, hlt'⟩ := mem_filter.mp hk
        have := hA k hk
        omega
      rw [filter_insert, ite_eq_right (lt_irrefl _), hempty, sum_empty, add_zero, hi]
    · have hlt' : s i < s j := by have := hA j hj; omega
      rw [filter_insert, ite_eq_left hlt', sum_insert (fun he => hni (mem_filter.mp he).1)]
      have := hstart j hj
      omega
termination_by H - t

end Windows

/-! ## Isolation of a path by residues -/

namespace Windows
open Finset
variable {ι : Type} [Fintype ι] {s d : ι → ℕ} {H L E : ℕ}

private theorem mark_zero (A : Finset ι) (mark : ι → ℕ)
    (hc : Fintype.card ι < E) (hL : E * E < L)
    (ht : L ∣ ∑ i ∈ A, d i)
    (hd : ∀ i ∈ A, (mark i = 0 ∧ L ∣ d i) ∨ (mark i = 1 ∧ L ∣ d i + E) ∨
      (mark i = 2 ∧ d i ≡ E - 1 [MOD L])) : ∀ i ∈ A, mark i = 0 := by
  classical
  have he : 0 < E := by omega
  have hs : ∀ B ⊆ A, ((∑ i ∈ B, d i) + ∑ i ∈ B, (if mark i = 1 then E else 0)) ≡
      (∑ i ∈ B, (if mark i = 2 then E - 1 else 0)) [MOD L] := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert i B hi ih =>
      intro h
      have h1 : d i + (if mark i = 1 then E else 0) ≡
          (if mark i = 2 then E - 1 else 0) [MOD L] := by
        rcases hd i (h (mem_insert_self _ _)) with ⟨hm, hm'⟩ | ⟨hm, hm'⟩ | ⟨hm, hm'⟩
        · simpa [hm] using hm'.modEq_zero_nat
        · simpa [hm] using hm'.modEq_zero_nat
        · simpa [hm] using hm'
      rw [sum_insert hi, sum_insert hi, sum_insert hi, add_add_add_comm]
      exact h1.add (ih (fun j hj => h (mem_insert_of_mem hj)))
  have hr := hs A Subset.rfl
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hr
  set a := (A.filter fun i => mark i = 1).card
  set b := (A.filter fun i => mark i = 2).card
  have ha : a < E := lt_of_le_of_lt (card_le_univ _) hc
  have hb : b < E := lt_of_le_of_lt (card_le_univ _) hc
  have hr' : a * E ≡ b * (E - 1) [MOD L] := by
    simpa only [zero_add] using ((ht.modEq_zero_nat.add_right (a * E)).symm.trans hr)
  unfold Nat.ModEq at hr'
  rw [Nat.mod_eq_of_lt (lt_trans (Nat.mul_lt_mul_of_pos_right ha he) hL),
    Nat.mod_eq_of_lt ((Nat.mul_le_mul hb.le (Nat.sub_le _ _)).trans_lt hL)] at hr'
  have hbez : b * (E - 1) + b = b * E := by rw [← Nat.mul_succ, show (E - 1).succ = E by omega]
  have hbd : E ∣ b := (Nat.dvd_add_iff_right (show E ∣ b * (E - 1) from hr' ▸ dvd_mul_left E a)).mpr
    (hbez.symm ▸ dvd_mul_left E b)
  have hb0 := Nat.eq_zero_of_dvd_of_lt hbd hb
  have ha0 : a = 0 := by rw [hb0, zero_mul] at hr'; exact (mul_eq_zero.mp hr').resolve_right he.ne'
  intro i hi
  rcases hd i hi with hm|hm|hm
  · exact hm.1
  · exact False.elim ((card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hm.1⟩⟩).ne' ha0)
  · exact False.elim ((card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hm.1⟩⟩).ne' hb0)

private theorem isolate (h : Full s d H) (mark : ι → ℕ) (hc : Fintype.card ι < E)
    (hL : E * E < L) (hH : L ∣ H) (he : ∃ i, s i + d i = L)
    (hd : ∀ i, L ≤ s i → (mark i = 0 ∧ L ∣ d i) ∨ (mark i = 1 ∧ L ∣ d i + E) ∨
      (mark i = 2 ∧ d i ≡ E - 1 [MOD L]))
    (hz : L + ∑ i ∈ univ with mark i = 0, d i = H) :
    Apart s d (univ.filter fun i => mark i = 0) ∧
    ∀ i, mark i = 0 → L ≤ s i ∧ L ∣ s i := by
  classical
  have hle : L ≤ H := by obtain ⟨i, hi⟩ := he; rw [← hi]; exact h.bound i
  obtain ⟨A, hA, hdj, hs, hst⟩ := h.path L hle he
  have ht : L ∣ ∑ i ∈ A, d i := (Nat.dvd_add_iff_right (dvd_refl L)).mpr (hs.symm ▸ hH)
  have hm := mark_zero A mark hc hL ht (fun i hi => hd i (hA i hi))
  have hsub : A ⊆ univ.filter fun i => mark i = 0 := fun i hi =>
    mem_filter.mpr ⟨mem_univ _, hm i hi⟩
  have hEq : A = univ.filter fun i => mark i = 0 := by
    refine Subset.antisymm hsub ?_
    intro i hi
    by_contra hn
    have hsum := sum_le_sum_of_subset (show insert i A ⊆ univ.filter fun j => mark j = 0 from
      insert_subset hi hsub) (f := d)
    rw [sum_insert hn] at hsum
    have := h.pos i
    omega
  rw [← hEq]
  refine ⟨hdj, fun i hi => ?_⟩
  have hmem : i ∈ A := hEq.symm ▸ mem_filter.mpr ⟨mem_univ _, hi⟩
  refine ⟨hA i hmem, ?_⟩
  rw [hst i hmem]
  refine dvd_add (dvd_refl _) (Finset.dvd_sum fun j hj => ?_)
  have hj' := (mem_filter.mp hj).1
  have hj0 := hm j hj'
  rcases hd j (hA j hj') with h | h | h
  · exact h.2
  · omega
  · omega

end Windows

/-! ## Runs of the shop instance -/

namespace Windows
open Finset

private structure Data where
  xs : List ℕ
  B : ℕ
  p : ℕ

namespace Data
variable (g : Data)
private abbrev Item := Fin g.xs.length
private abbrev Bin := Fin g.p
private abbrev Run := Fin 3 ⊕ (g.Bin × Fin 5) ⊕ g.Item

private def root (k : Fin 3) : g.Run := .inl k
private def atBin (q : g.Bin) (k : Fin 5) : g.Run := .inr (.inl (q, k))
private def item (j : g.Item) : g.Run := .inr (.inr j)

private def E := 5 * g.p + g.xs.length + 5
private def L := g.E * g.E + 2 * g.E + 1
private def D := 3 * (g.B + 1) + g.B
private def X := g.D * g.L
private def P := 2 * g.X + g.L
private def H := g.L + g.p * g.P
private def base (i : ℕ) := g.L + i * g.P
private def width (j : g.Item) := 2 * (g.xs.get j + (g.B + 1)) * g.L

private def rootLen (k : ℕ) := if k = 0 then g.L else if k = 1 then g.L + g.p else g.L + g.p + g.X

private def partLen (q k : ℕ) :=
  if k < 2 then g.X - g.E else if k = 2 then g.L else
    (if k = 4 ∧ q + 1 = g.p then 0 else g.X) + g.L + (g.E - 1)

private def dur : g.Run → ℕ
  | .inl k => g.rootLen k
  | .inr (.inl (q, k)) => g.partLen q k
  | .inr (.inr j) => g.width j

private def mark : g.Run → ℕ
  | .inl _ => 3
  | .inr (.inl (_, k)) => if k.val < 2 then 1 else if k.val = 2 then 0 else 2
  | .inr (.inr _) => 0

private def Packed := ∃ b : g.Item → g.Bin, ∀ q, ∑ j ∈ univ with b j = q, g.width j = 2 * g.X

private theorem card_lt : Fintype.card g.Run < g.E := by
  simp [Run, Bin, Item, E]; omega

private theorem p_lt : g.p < g.E := by unfold E; omega
private theorem E_lt : 2 * g.E < g.L := by unfold L; omega
private theorem L_pos : 0 < g.L := by have := g.E_lt; omega
private theorem X_ge : g.L ≤ g.X := Nat.le_mul_of_pos_left _ (by unfold D; omega)
private theorem P_pos : 0 < g.P := by unfold P; have := g.L_pos; omega

private theorem dur_pos (r : g.Run) : 0 < g.dur r := by
  have := g.L_pos
  have := g.X_ge
  have := g.E_lt
  rcases r with k | ⟨q, k⟩ | j
  · simp only [dur, rootLen]; split_ifs <;> omega
  · simp only [dur, partLen]; split_ifs <;> omega
  · exact Nat.mul_pos (by omega) g.L_pos

private theorem d0 (q : g.Bin) : g.dur (g.atBin q 0) = g.X - g.E := rfl
private theorem d1 (q : g.Bin) : g.dur (g.atBin q 1) = g.X - g.E := rfl
private theorem d2 (q : g.Bin) : g.dur (g.atBin q 2) = g.L := rfl
private theorem d3 (q : g.Bin) : g.dur (g.atBin q 3) = g.X + g.L + (g.E - 1) := rfl
private theorem d4 (q : g.Bin) : g.dur (g.atBin q 4) =
    (if q.val + 1 = g.p then 0 else g.X) + g.L + (g.E - 1) := by
  simp [dur, atBin, partLen]

private theorem sum_red : ∑ r ∈ univ with g.mark r = 0, g.dur r =
    g.p * g.L + ∑ j, g.width j := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Fin.sum_univ_five, mark, dur, partLen, Bin]

private theorem sum_dur (hp : 0 < g.p) : ∑ r, g.dur r =
    2 * g.H + g.L + g.p * g.L + ∑ j, g.width j := by
  let z : g.Bin := ⟨g.p - 1, by omega⟩
  have hpiece (q : g.Bin) :
      (∑ k, g.dur (g.atBin q k)) + (if q = z then g.X else 0) + 2 =
        2 * g.P + g.L := by
    rw [Fin.sum_univ_five, d0, d1, d2, d3, d4, P]
    have hz : q.val + 1 = g.p ↔ q = z := by rw [Fin.ext_iff]; dsimp [z]; omega
    have := g.E_lt
    have := g.p_lt
    have := g.X_ge
    simp only [hz]; split <;> omega
  have ht := sum_congr (s₁ := univ) rfl fun q (_ : q ∈ (univ : Finset g.Bin)) => hpiece q
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)] at ht
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at ht
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  change g.L + (g.L + g.p) + (g.L + g.p + g.X) +
      ((∑ q, ∑ k, g.dur (g.atBin q k)) + ∑ j, g.width j) = _
  unfold H
  nlinarith

private theorem total_iff (hp : 0 < g.p) : (∑ r, g.dur r) = 3 * g.H ↔
    (∑ j, g.width j) = g.p * (2 * g.X) := by
  rw [g.sum_dur hp, H, P, Nat.mul_add]; constructor <;> intro h <;> nlinarith

private theorem Packed.total {g : Data} (hb : g.Packed) : ∑ j, g.width j = g.p * (2 * g.X) := by
  obtain ⟨b, hb⟩ := hb
  rw [← sum_fiberwise univ b g.width, sum_congr rfl (fun q _ => hb q)]
  simp [Bin]

private structure Ordered (s : g.Run → ℕ) : Prop where
  roots : ∀ k, s (g.root k) = 0
  first : ∀ q, s (g.atBin q 0) + (g.X - g.E) ≤ s (g.atBin q 1)
  second : ∀ q, s (g.atBin q 1) + (g.X - g.E) ≤ s (g.atBin q 2)
  next : ∀ q r : g.Bin, q.val + 1 = r.val → s (g.atBin q 2) + g.L ≤ s (g.atBin r 0)

private theorem red_only (hp : 0 < g.p) {s : g.Run → ℕ} (h : Full s g.dur g.H) (ho : g.Ordered s)
    (ht : (∑ r, g.dur r) = 3 * g.H) :
    Apart s g.dur (univ.filter fun i => g.mark i = 0) ∧
    ∀ i, g.mark i = 0 → g.L ≤ s i ∧ g.L ∣ s i := by
  have hX : g.L ∣ g.X := dvd_mul_left _ _
  have hP : g.L ∣ g.P := dvd_add (dvd_mul_of_dvd_right hX 2) (dvd_refl _)
  have hH : g.L ∣ g.H := dvd_add (dvd_refl _) (dvd_mul_of_dvd_right hP _)
  apply isolate h g.mark g.card_lt (by unfold L; omega) hH
  · exact ⟨g.root 0, by rw [ho.roots, zero_add]; rfl⟩
  · intro i hi
    rcases i with k | ⟨q, k⟩ | j
    · have hk := ho.roots k; unfold root at hk; have := g.L_pos; omega
    · simp only [mark, dur, partLen]
      by_cases hk : k.val < 2
      · right; left
        have := g.X_ge; have := g.E_lt
        simp only [hk, ↓reduceIte, Nat.sub_add_cancel (show g.E ≤ g.X by omega), hX, and_self]
      · by_cases he : k = 2
        · subst k; exact Or.inl ⟨rfl, dvd_refl _⟩
        · right; right
          have hne : k.val ≠ 2 := fun hh => he (Fin.ext hh)
          simp only [hk, hne, ↓reduceIte, true_and]
          have hd : g.L ∣ (if k.val = 4 ∧ q.val + 1 = g.p then 0 else g.X) + g.L := by
            split <;> exact dvd_add (by first | exact dvd_zero _ | exact hX) (dvd_refl _)
          simpa using hd.modEq_zero_nat.add_right (g.E - 1)
    · exact Or.inl ⟨rfl, dvd_mul_left _ _⟩
  · rw [sum_red, (g.total_iff hp).mp ht, H, P]; ring

end Data
end Windows

/-! ## Reading a packing from the separators -/

namespace Windows
open Finset

private theorem grid_eq {p P : ℕ} (t : Fin p → ℕ)
    (h0 : ∀ i, i.val = 0 → P ≤ t i)
    (hstep : ∀ i j, i.val + 1 = j.val → t i + P ≤ t j)
    (hbound : ∀ i, t i ≤ p * P) : ∀ i, t i = (i.val + 1) * P := by
  have hpair (k : ℕ) : ∀ i j : Fin p, i.val + k = j.val → t i + k * P ≤ t j := by
    induction k with
    | zero =>
      intro i j hij
      have : i = j := Fin.ext (by omega)
      simp [this]
    | succ k ih =>
      intro i j hij
      let r : Fin p := ⟨i.val + k, by omega⟩
      have h := ih i r rfl
      have h' := hstep r j (by dsimp [r]; omega)
      rw [Nat.succ_mul]; omega
  intro i
  have hpos := i.isLt
  let a : Fin p := ⟨0, by omega⟩
  let b : Fin p := ⟨p - 1, by omega⟩
  have h := hpair i.val a i (by simp [a])
  have h' := hpair (p - 1 - i.val) i b (by dsimp [b]; omega)
  have hab := h0 a rfl
  have hbb := hbound b
  have e : (p - 1 - i.val) * P + (i.val + 1) * P = p * P := by rw [← add_mul]; congr 1; omega
  rw [Nat.succ_mul] at e ⊢
  omega

private theorem bound_sum {ι : Type} {s d : ι → ℕ} {A : Finset ι} {a b : ℕ}
    (ha : ∀ i ∈ A, a ≤ s i ∧ s i + d i ≤ a + b)
    (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → s i + d i ≤ s j ∨ s j + d j ≤ s i) :
    ∑ i ∈ A, d i ≤ b := by
  let f (i : ι) := Ico (s i) (s i + d i)
  have hsub : A.biUnion f ⊆ Ico a (a + b) := by
    intro t ht
    obtain ⟨i, hi, ht⟩ := mem_biUnion.mp ht
    have := ha i hi
    simp only [f, mem_Ico] at ht ⊢
    omega
  have hdis : (A : Set ι).PairwiseDisjoint f := by
    intro i hi j hj hij
    have := hd i hi j hj hij
    apply disjoint_left.mpr
    intro t h1 h2
    simp only [f, mem_Ico] at h1 h2
    omega
  have hc := card_le_card hsub
  rw [card_biUnion hdis] at hc
  simpa [f] using hc

namespace Data
variable (g : Data) {s : g.Run → ℕ}

private theorem start_ge (h : Full s g.dur g.H) (ho : g.Ordered s) (q : g.Bin) :
    g.L ≤ s (g.atBin q 0) := by
  by_contra! hl
  let t := s (g.atBin q 0)
  have ht : t < g.H := hl.trans_le (Nat.le_add_right _ _)
  have hm (k : Fin 3) : g.root k ∈ busy s g.dur t := by
    have hk : g.L ≤ g.dur (g.root k) := by simp only [dur, root, rootLen]; split_ifs <;> omega
    simp only [busy, mem_filter, mem_univ, true_and, ho.roots, t]; omega
  have hmem : g.atBin q 0 ∈ busy s g.dur t := by
    simp only [busy, mem_filter, mem_univ, true_and, t]; have := g.dur_pos (g.atBin q 0); omega
  let A := univ.image g.root
  have hc : A.card = 3 := by
    rw [show A = _ from rfl, card_image_of_injective _ (show Function.Injective g.root from
      fun _ _ hh => Sum.inl.inj hh)]
    simp
  have hn : g.atBin q 0 ∉ A := by simp [A, root, atBin]
  have hle := card_le_card (insert_subset hmem (show A ⊆ busy s g.dur t from by
    intro k hk; obtain ⟨i, _, rfl⟩ := mem_image.mp hk; exact hm i))
  rw [card_insert_of_notMem hn, hc, h.slots t ht] at hle
  omega

private theorem separator (h : Full s g.dur g.H) (ho : g.Ordered s)
    (hm : ∀ i, g.mark i = 0 → g.L ≤ s i ∧ g.L ∣ s i) :
    ∀ q : g.Bin, s (g.atBin q 2) = (q.val + 1) * g.P := by
  have hd (i : g.Bin) := (hm (g.atBin i 2) rfl).2
  have hdp : g.L ∣ g.P := dvd_add (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_refl _)
  have round (a : ℕ) (q : g.Bin) (ha : g.L ∣ a)
      (hle : a + g.L ≤ s (g.atBin q 0)) : a + g.P ≤ s (g.atBin q 2) := by
    have h1 := ho.first q
    have h2 := ho.second q
    have := g.E_lt
    have := g.X_ge
    have hl : a + g.P < s (g.atBin q 2) + g.L := by unfold P; omega
    exact ((dvd_add ha hdp).modEq_zero_nat.trans (hd q).modEq_zero_nat.symm).le_of_lt_add hl
  apply grid_eq (fun q => s (g.atBin q 2))
  · intro q _
    simpa using round 0 q (dvd_zero _) (by simpa using g.start_ge h ho q)
  · exact fun i j hij => round _ j (hd i) (ho.next i j hij)
  · intro q
    have hb := h.bound (g.atBin q 2)
    rw [d2, H] at hb
    omega

private theorem backward (hp : 0 < g.p) (h : Full s g.dur g.H) (ho : g.Ordered s)
    (ht : (∑ r, g.dur r) = 3 * g.H) : g.Packed := by
  obtain ⟨hdis, hm⟩ := g.red_only hp h ho ht
  have hsep := g.separator h ho hm
  have hred (j : g.Item) : g.item j ∈ univ.filter fun r => g.mark r = 0 :=
    mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hin (j : g.Item) : ∃ q : g.Bin, g.base q ≤ s (g.item j) ∧
      s (g.item j) + g.width j ≤ g.base q + 2 * g.X := by
    have h0 := (hm (g.item j) rfl).1
    have h1 := h.bound (g.item j)
    have h2 := g.dur_pos (g.item j)
    unfold H at h1
    let x := s (g.item j) - g.L
    let q := x / g.P
    have hq : q < g.p := (Nat.div_lt_iff_lt_mul g.P_pos).mpr (by dsimp [x]; omega)
    have hlow : q * g.P ≤ x := Nat.div_mul_le_self _ _
    have hhigh : x < (q + 1) * g.P := (Nat.div_lt_iff_lt_mul g.P_pos).mp (Nat.lt_succ_self q)
    let r : g.Bin := ⟨q, hq⟩
    have hD := hdis _ (hred j) (g.atBin r 2) (mem_filter.mpr ⟨mem_univ _, rfl⟩)
      (by simp [item, atBin])
    rw [hsep, d2, Nat.succ_mul] at hD
    change s (g.item j) + g.width j ≤ q * g.P + g.P ∨ q * g.P + g.P + g.L ≤ s (g.item j) at hD
    refine ⟨r, ?_⟩
    change g.L + q * g.P ≤ _ ∧ _ ≤ g.L + q * g.P + 2 * g.X
    rw [Nat.succ_mul] at hhigh
    dsimp only [x] at hlow hhigh
    have : g.P = 2 * g.X + g.L := rfl
    omega
  choose b hb using hin
  refine ⟨b, ?_⟩
  have hle (q : g.Bin) (_ : q ∈ univ) : (∑ j ∈ univ with b j = q, g.width j) ≤ 2 * g.X := by
    apply bound_sum (s := fun j => s (g.item j)) (a := g.base q)
    · intro i hi
      rw [← (mem_filter.mp hi).2]; exact hb i
    · intro i _ j _ hij
      exact hdis _ (hred i) _ (hred j) (by simpa [item] using hij)
  have heq := (sum_eq_sum_iff_of_le hle).mp (by
    rw [sum_fiberwise, (g.total_iff hp).mp ht]; simp [Bin])
  exact fun q => heq q (mem_univ q)

end Data
end Windows

/-! ## Times and lanes from a packing -/

namespace Windows.Data
open Finset
variable (g : Data) (b : g.Item → g.Bin)

private def offset (j : g.Item) : ℕ := ∑ i ∈ univ with b i = b j ∧ i < j, g.width i

private theorem offset_le (hb : ∀ q, ∑ i ∈ univ with b i = q, g.width i = 2 * g.X) (j : g.Item) :
    g.offset b j + g.width j ≤ 2 * g.X := by
  let A := univ.filter fun i => b i = b j ∧ i < j
  have h : insert j A ⊆ univ.filter fun i => b i = b j := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simp
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
  rw [← hb (b j), add_comm, offset, ← sum_insert (by simp [A] : j ∉ A)]
  exact sum_le_sum_of_subset h

private theorem offset_step {i j : g.Item} (h : b i = b j) (hij : i < j) :
    g.offset b i + g.width i ≤ g.offset b j := by
  let before := univ.filter fun k => b k = b j ∧ k < j
  have hi : i ∈ before := mem_filter.mpr ⟨mem_univ i, h, hij⟩
  have hsub : (univ.filter fun k => b k = b i ∧ k < i) ⊆ before.erase i := by
    intro k hk
    obtain ⟨hu, hb, hki⟩ := mem_filter.mp hk
    exact mem_erase.mpr ⟨hki.ne, mem_filter.mpr ⟨hu, hb.trans h, hki.trans hij⟩⟩
  exact (Nat.add_le_add_right (sum_le_sum_of_subset (f := g.width) hsub) _).trans_eq
    (sum_erase_add before g.width hi)

private def lane : g.Run → Fin 3
  | .inl k => k
  | .inr (.inl (_, k)) => if k = 2 then 0 else if k = 0 ∨ k = 3 then 1 else 2
  | .inr (.inr _) => 0

private def epoch (k : Fin 3) (i : ℕ) := g.base i + (if k = 0 then 0 else g.p - i) +
    (if k = 2 then g.X else 0)

private def time : g.Run → ℕ
  | .inl _ => 0
  | .inr (.inl (q, k)) =>
    g.epoch (g.lane (g.atBin q k)) q + (if k < 2 then 0 else if k = 2 then 2 * g.X else g.X - g.E)
  | .inr (.inr j) => g.base (b j) + g.offset b j

private def period : g.Run → ℕ
  | .inl _ => 0
  | .inr (.inl (q, _)) => q.val + 1
  | .inr (.inr j) => (b j).val + 1

private def cut (k : Fin 3) (i : ℕ) := if i = 0 then 0 else g.epoch k (i - 1)

private theorem epoch_mono (k : Fin 3) : Monotone (g.epoch k) := by
  apply monotone_nat_of_le_succ
  intro i
  have := g.P_pos
  unfold epoch base
  rw [Nat.succ_mul]; split_ifs <;> omega

private theorem cut_mono (k : Fin 3) : Monotone (g.cut k) := by
  intro i j hij
  unfold cut
  split_ifs with hi hj
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact g.epoch_mono k (by omega)

private theorem time_order : g.Ordered (g.time b) := by
  have := g.X_ge
  have := g.E_lt
  have := g.p_lt
  constructor
  · intro k; rfl
  · intro q
    change g.base q + (g.p - q.val) + 0 + 0 + (g.X - g.E) ≤
      g.base q + (g.p - q.val) + g.X + 0
    omega
  · intro q
    change g.base q + (g.p - q.val) + g.X + 0 + (g.X - g.E) ≤
      g.base q + 0 + 0 + 2 * g.X
    omega
  · intro q r h
    change g.base q + 0 + 0 + 2 * g.X + g.L ≤ g.base r + (g.p - r.val) + 0 + 0
    unfold base
    rw [← h, add_mul, one_mul]
    have : g.P = 2 * g.X + g.L := rfl
    omega

variable {g b}

private theorem time_range {g : Data} {b : g.Item → g.Bin} (hp : 0 < g.p)
    (hb : ∀ q, ∑ i ∈ univ with b i = q, g.width i = 2 * g.X) (r : g.Run) :
    g.cut (g.lane r) (g.period b r) ≤ g.time b r ∧
    g.time b r + g.dur r ≤ g.cut (g.lane r) (g.period b r + 1) ∧
    g.time b r + g.dur r ≤ g.H := by
  have := g.X_ge
  have := g.E_lt
  have := g.p_lt
  have hP : g.P = 2 * g.X + g.L := rfl
  rcases r with k | ⟨q, k⟩ | j
  · have hpp : g.P ≤ g.p * g.P := Nat.le_mul_of_pos_left _ hp
    fin_cases k <;> simp [cut, epoch, base, period, time, lane, dur, rootLen, H] <;> omega
  · have hq := q.isLt
    have hqp := Nat.mul_le_mul_right g.P hq
    rw [Nat.succ_mul] at hqp
    have hmore : q.val + 1 < g.p → q.val * g.P + g.P + g.P ≤ g.p * g.P := by
      intro h; simpa only [Nat.succ_mul] using Nat.mul_le_mul_right g.P h
    have hpad : ((if q.val + 1 = g.p then 0 else g.X) = 0 ∧ q.val + 1 = g.p) ∨
        ((if q.val + 1 = g.p then 0 else g.X) = g.X ∧ q.val + 1 < g.p) := by
      split <;> omega
    fin_cases k <;>
      simp [time, atBin, lane, period, cut, epoch, base, dur, partLen, H, Nat.succ_mul] <;> omega
  · have hq := (b j).isLt
    have hqp := Nat.mul_le_mul_right g.P hq
    rw [Nat.succ_mul] at hqp
    have := g.offset_le b hb j
    simp [time, lane, period, cut, epoch, base, dur, H, Nat.succ_mul]
    omega

end Windows.Data

/-! ## Uniqueness within a lane -/

namespace Windows.Data
open Finset
variable {g : Data} {b : g.Item → g.Bin}

private theorem time_unique (hp : 0 < g.p)
    (hb : ∀ q, ∑ i ∈ univ with b i = q, g.width i = 2 * g.X)
    (r w : g.Run) (hl : g.lane r = g.lane w)
    (hr : g.time b r < g.time b w + g.dur w) (hw : g.time b w < g.time b r + g.dur r) : r = w := by
  have hid : g.period b r = g.period b w := by
    obtain ⟨h1, h2, _⟩ := time_range hp hb r
    obtain ⟨h3, h4, _⟩ := time_range hp hb w
    rw [hl] at h1 h2
    rcases lt_trichotomy (g.period b r) (g.period b w) with h | h | h
    · exact (hw.not_ge ((h2.trans (g.cut_mono (g.lane w) h)).trans h3)).elim
    · exact h
    · exact (hr.not_ge ((h4.trans (g.cut_mono (g.lane w) h)).trans h1)).elim
  have hmix (q : g.Bin) (k : Fin 5) (j : g.Item)
      (he : g.lane (g.atBin q k) = 0) (hq : q.val + 1 = (b j).val + 1)
      (h : g.time b (g.atBin q k) < g.time b (g.item j) + g.dur (g.item j)) : False := by
    have hq' : q = b j := Fin.ext (by omega)
    have hk : k = 2 := by fin_cases k <;> simp [lane, atBin] at he ⊢
    subst k q
    have := g.offset_le b hb j
    simp [time, lane, epoch, atBin, item, dur] at h
    omega
  rcases r with a | ⟨q, k⟩ | i <;> rcases w with c | ⟨r, l⟩ | j <;>
    simp only [period, Nat.succ_ne_zero, Nat.zero_ne_add_one, Nat.add_right_cancel_iff] at hid
  · exact congrArg Sum.inl hl
  · have hq : q = r := Fin.ext hid
    subst r
    fin_cases k <;> fin_cases l <;> first | rfl | (simp [lane] at hl; done) |
      (simp [time, lane, atBin, dur, partLen] at hr hw)
  · exact (hmix q k j hl (by omega) hr).elim
  · exact (hmix r l i hl.symm (by omega) hw).elim
  · have he : b i = b j := Fin.ext hid
    change g.base (b i) + g.offset b i < g.base (b j) + g.offset b j + g.width j at hr
    change g.base (b j) + g.offset b j < g.base (b i) + g.offset b i + g.width i at hw
    rw [he] at hr hw
    rcases lt_trichotomy i j with hij | hij | hij
    · have := g.offset_step b he hij; omega
    · rw [hij]
    · have := g.offset_step b he.symm hij; omega

end Windows.Data

/-! ## Unit jobs and the chain relation -/

namespace Windows
open Finset

private abbrev RunCode := (ℕ × ℕ) × ℕ
private abbrev Cell := RunCode × ℕ

private def extra (x : Cell) : ℕ :=
  (if x.1.1.1 = 0 ∨ x.2 ≠ 0 then 1 else 0) + (if x.2 + 1 = x.1.2 then 1 else 0)

private def follows (x y : Cell) : Bool :=
  if x.2 + 1 = x.1.2 then
    x.1.1.1 == 1 && y.1.1.1 == 1 && x.1.1.2 + 1 == y.1.1.2 && y.2 == 0
  else x.1.1.1 == y.1.1.1 && x.1.1.2 == y.1.1.2 && x.2 + 1 == y.2

namespace Data
variable (g : Data)

private abbrev Job := Σ i : g.Run, Fin (g.dur i)

private def stamp : g.Run → ℕ × ℕ
  | .inl k => (0, k.val)
  | .inr (.inl (q, k)) => if k.val < 3 then (1, 3 * q.val + k.val) else (2, 5 * q.val + k.val)
  | .inr (.inr i) => (3, i.val)

private def code (r : g.Run) : RunCode := (g.stamp r, g.dur r)
private def cell (x : g.Job) : Cell := (g.code x.1, x.2.val)

private theorem stamp_inj : Function.Injective g.stamp := by
  rintro (k | ⟨q, i⟩ | j) (l | ⟨r, u⟩ | v) h <;> simp only [stamp] at h <;>
    (try split_ifs at h) <;> simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] at h ⊢ <;> omega

private theorem cell_inj : Function.Injective g.cell := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  simp only [cell, code, Prod.mk.injEq] at h
  have := g.stamp_inj h.1.1
  subst j
  rw [Fin.ext h.2]

private theorem follows_iff (i j : g.Run) (k : Fin (g.dur i)) (l : Fin (g.dur j)) :
    follows (g.cell ⟨i, k⟩) (g.cell ⟨j, l⟩) = true ↔
      (i = j ∧ k.val + 1 = l.val) ∨ (k.val + 1 = g.dur i ∧ l.val = 0 ∧
        (g.stamp i).1 = 1 ∧ (g.stamp j).1 = 1 ∧ (g.stamp i).2 + 1 = (g.stamp j).2) := by
  simp only [follows, cell, code]
  by_cases he : k.val + 1 = g.dur i
  · simp only [he, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
    have hn : i = j → k.val + 1 ≠ l.val := by intro h; subst j; omega
    grind
  · simp only [he, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, false_and, or_false]
    rw [← Prod.ext_iff, g.stamp_inj.eq_iff]

private theorem single {x y z : g.Job} (h : follows (g.cell x) (g.cell y))
    (h' : follows (g.cell x) (g.cell z)) : y = z := by
  rcases x with ⟨i, k⟩; rcases y with ⟨j, l⟩; rcases z with ⟨r, m⟩
  rw [follows_iff] at h h'
  rcases h with ⟨rfl, a⟩ | ⟨a, b, c, d, e⟩ <;> rcases h' with ⟨rfl, f⟩ | ⟨f, u, v, w, y⟩
  · rw [show l = m by ext; omega]
  · omega
  · omega
  · have hr := g.stamp_inj (show g.stamp j = g.stamp r from
      Prod.ext (d.trans w.symm) (e.symm.trans y))
    subst r; rw [show l = m by ext; omega]

private theorem single' {x y z : g.Job} (h : follows (g.cell y) (g.cell x))
    (h' : follows (g.cell z) (g.cell x)) : y = z := by
  rcases x with ⟨i, k⟩; rcases y with ⟨j, l⟩; rcases z with ⟨r, m⟩
  rw [follows_iff] at h h'
  rcases h with ⟨rfl, a⟩ | ⟨a, b, c, d, e⟩ <;> rcases h' with ⟨rfl, f⟩ | ⟨f, u, v, w, y⟩
  · rw [show l = m by ext; omega]
  · omega
  · omega
  · have hr := g.stamp_inj (show g.stamp j = g.stamp r from Prod.ext (c.trans v.symm) (by omega))
    subst r; rw [show l = m by ext; omega]

variable {g}

private theorem Ordered.link {s : g.Run → ℕ} (h : g.Ordered s) {i j : g.Run}
    (hi : (g.stamp i).1 = 1) (hj : (g.stamp j).1 = 1)
    (he : (g.stamp i).2 + 1 = (g.stamp j).2) : s i + g.dur i ≤ s j := by
  rcases i with k | ⟨q, k⟩ | a <;> rcases j with l | ⟨r, l⟩ | b <;>
    simp only [stamp] at hi hj he <;> try omega
  have hk : k.val < 3 := by by_contra hn; simp [hn] at hi
  have hl : l.val < 3 := by by_contra hn; simp [hn] at hj
  simp only [hk, hl, ↓reduceIte] at he
  rcases show (k = 0 ∧ l = 1 ∧ q = r) ∨ (k = 1 ∧ l = 2 ∧ q = r) ∨
      (k = 2 ∧ l = 0 ∧ q.val + 1 = r.val) by
    simp only [Fin.ext_iff]; omega with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hqr⟩
  · exact h.first q
  · exact h.second q
  · exact h.next q r hqr

private def legal (g : Data) (b : g.Job → ℕ) := ∀ x y, follows (g.cell x) (g.cell y) → b x < b y

private def place (g : Data) (s : g.Run → ℕ) (x : g.Job) := s x.1 + x.2.val

private theorem place_legal {s : g.Run → ℕ} (ho : g.Ordered s) : g.legal (g.place s) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  rcases (g.follows_iff i j k l).mp h with ⟨rfl, h⟩ | ⟨h, _, hi, hj, he⟩
  · simp only [place]; omega
  · have := ho.link hi hj he
    simp only [place]; omega

private theorem of_legal {s : g.Run → ℕ} (h : g.legal (g.place s))
    (hr : ∀ k, s (g.root k) = 0) : g.Ordered s := by
  have link (i j : g.Run) (hi : (g.stamp i).1 = 1) (hj : (g.stamp j).1 = 1)
      (he : (g.stamp i).2 + 1 = (g.stamp j).2) : s i + g.dur i ≤ s j := by
    have hp := g.dur_pos i
    have hn := h ⟨i, ⟨g.dur i - 1, by omega⟩⟩ ⟨j, ⟨0, g.dur_pos j⟩⟩
      ((g.follows_iff _ _ _ _).mpr (Or.inr ⟨by dsimp; omega, rfl, hi, hj, he⟩))
    simp only [place] at hn; omega
  exact ⟨hr, fun q => link (g.atBin q 0) (g.atBin q 1) rfl rfl rfl,
    fun q => link (g.atBin q 1) (g.atBin q 2) rfl rfl rfl,
    fun q r he => link (g.atBin q 2) (g.atBin r 0) rfl rfl (by simp [atBin, stamp]; omega)⟩

end Data
end Windows

/-! ## Completion cost of one run -/

namespace Windows.Data
open Finset
variable {g : Data} {b : g.Job → ℕ}

private def start (g : Data) (b : g.Job → ℕ) (r : g.Run) := b ⟨r, ⟨0, g.dur_pos r⟩⟩
private def finish (g : Data) (b : g.Job → ℕ) (r : g.Run) :=
  b ⟨r, ⟨g.dur r - 1, Nat.sub_lt (g.dur_pos r) Nat.one_pos⟩⟩

private def cost (g : Data) (b : g.Job → ℕ) (i : g.Run) :=
  ∑ k : Fin (g.dur i), extra (g.cell ⟨i, k⟩) * (3 * b ⟨i, k⟩ + 3)

private def raw (g : Data) (b : g.Job → ℕ) (i : g.Run) :=
  ∑ k : Fin (g.dur i), (3 * b ⟨i, k⟩ + 3)

private def fee (g : Data) (i : g.Run) := if (g.stamp i).1 = 0 then g.dur i else g.dur i - 1

private theorem cost_identity (g : Data) (b : g.Job → ℕ) (i : g.Run) :
    g.cost b i + (if (g.stamp i).1 = 0 then 0 else 3 * g.start b i + 3) =
      g.raw b i + (3 * g.finish b i + 3) := by
  let a : Fin (g.dur i) := ⟨0, g.dur_pos i⟩
  let z : Fin (g.dur i) := ⟨g.dur i - 1, Nat.sub_lt (g.dur_pos i) Nat.one_pos⟩
  let f (k : Fin (g.dur i)) := 3 * b ⟨i, k⟩ + 3
  let sub (k : Fin (g.dur i)) := if k = a then (if (g.stamp i).1 = 0 then 0 else f k) else 0
  have h : ∀ k : Fin (g.dur i), extra (g.cell ⟨i, k⟩) * f k + sub k =
      f k + (if k = z then f k else 0) := by
    intro k
    have ha : k = a ↔ k.val = 0 := Fin.ext_iff
    have hz : k = z ↔ k.val + 1 = g.dur i := by rw [Fin.ext_iff]; dsimp [z]; omega
    simp only [extra, cell, code, sub, ha, hz, add_mul]
    grind
  have hsum := sum_congr (s₁ := univ) rfl fun k (_ : k ∈ univ) => h k
  unfold sub at hsum
  rw [sum_add_distrib, sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq'] at hsum
  exact hsum

private theorem legal.span (h : g.legal b) (i : g.Run) (k l : Fin (g.dur i)) (hk : k ≤ l) :
    b ⟨i, k⟩ + l.val ≤ b ⟨i, l⟩ + k.val := by
  suffices ∀ n (hn : k.val + n < g.dur i), b ⟨i, k⟩ + n ≤ b ⟨i, ⟨k.val + n, hn⟩⟩ by
    have e : k.val + (l.val - k.val) = l.val := by omega
    have := this (l.val - k.val) (by omega)
    rw [show (⟨k.val + (l.val - k.val), _⟩ : Fin (g.dur i)) = l from Fin.ext e] at this
    omega
  intro n
  induction n with
  | zero => intro; simp
  | succ n ih =>
    intro hn
    have ha : k.val + n < g.dur i := by omega
    have hh := h ⟨i, ⟨k.val + n, ha⟩⟩ ⟨i, ⟨k.val + n.succ, hn⟩⟩
      ((g.follows_iff _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩))
    exact (Nat.succ_le_succ (ih ha)).trans hh

private theorem cost_bound (h : g.legal b) (i : g.Run) :
    g.raw b i + 3 * g.fee i ≤ g.cost b i ∧
    (g.raw b i + 3 * g.fee i = g.cost b i ↔
      (∀ k : Fin (g.dur i), b ⟨i, k⟩ = g.start b i + k.val) ∧
      ((g.stamp i).1 = 0 → g.start b i = 0)) := by
  let a : Fin (g.dur i) := ⟨0, g.dur_pos i⟩
  let z : Fin (g.dur i) := ⟨g.dur i - 1, Nat.sub_lt (g.dur_pos i) Nat.one_pos⟩
  have hi := g.dur_pos i
  have ha (k : Fin (g.dur i)) : g.start b i + k.val ≤ b ⟨i, k⟩ := by
    simpa only [start, a, add_zero] using h.span i a k (Nat.zero_le k.val)
  have hz (k : Fin (g.dur i)) : b ⟨i, k⟩ + (g.dur i - 1) ≤ g.finish b i + k.val :=
    h.span i k z (show k.val ≤ g.dur i - 1 by omega)
  have he : g.start b i + (g.dur i - 1) ≤ g.finish b i := ha z
  have hid := g.cost_identity b i
  unfold fee
  constructor
  · split_ifs at hid ⊢ <;> omega
  constructor
  · intro heq
    constructor
    · intro k
      have := ha k; have := hz k
      split_ifs at hid heq <;> omega
    · intro hi
      simp only [hi, ↓reduceIte] at heq hid
      omega
  · rintro ⟨hk, hr⟩
    have hs : g.finish b i = g.start b i + (g.dur i - 1) := hk z
    by_cases hv : (g.stamp i).1 = 0
    · have := hr hv; simp only [hv, ↓reduceIte] at hid ⊢; omega
    · simp only [hv, ↓reduceIte] at hid ⊢; omega

private theorem fee_eq (g : Data) : ∑ i, g.fee i = (∑ i, g.dur i) - (5 * g.p + g.xs.length) := by
  have h (i : g.Run) : g.fee i + (if (g.stamp i).1 = 0 then 0 else 1) = g.dur i := by
    have := g.dur_pos i; unfold fee; split <;> omega
  have ht := sum_congr (s₁ := univ) rfl fun i (_ : i ∈ univ) => h i
  rw [sum_add_distrib] at ht
  have hm : ∑ i, (if (g.stamp i).1 = 0 then 0 else 1 : ℕ) = 5 * g.p + g.xs.length := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_five, stamp, Bin, Item, Nat.mul_comm]
  rw [hm] at ht
  rw [← ht, Nat.add_sub_cancel]

private theorem cost_iff (h : g.legal b) :
    (∑ x, extra (g.cell x) * (3 * b x + 3)) ≤
      (∑ x, (3 * b x + 3)) + 3 * ((∑ i, g.dur i) - (5 * g.p + g.xs.length)) ↔
    ∃ s, g.Ordered s ∧ b = g.place s := by
  rw [← fee_eq, Fintype.sum_sigma, Fintype.sum_sigma, mul_sum, ← sum_add_distrib]
  have hle (i : g.Run) (_ : i ∈ univ) := (cost_bound h i).1
  change (∑ i, g.cost b i) ≤ (∑ i, (g.raw b i + 3 * g.fee i)) ↔ _
  rw [(sum_le_sum hle).ge_iff_eq, sum_eq_sum_iff_of_le hle]
  constructor
  · intro heq
    have hp i := (cost_bound h i).2.mp (heq i (mem_univ i))
    have hb : b = g.place (g.start b) := by funext ⟨i, k⟩; exact (hp i).1 k
    exact ⟨_, of_legal (hb ▸ h) (fun k => (hp (g.root k)).2 rfl), hb⟩
  · rintro ⟨s, ho, rfl⟩ i _
    apply (cost_bound h i).2.mpr
    constructor
    · intro k; simp [start, place]
    · intro hi
      rcases i with k | ⟨q, k⟩ | j
      · simpa [start, place, root] using ho.roots k
      · simp [stamp] at hi; split at hi <;> simp at hi
      · simp [stamp] at hi

end Windows.Data

/-! ## The occupancy of the three lanes -/

namespace Windows.Data
open Finset
variable {g : Data}

private theorem total_card (g : Data) : Fintype.card g.Job = ∑ i, g.dur i := by
  simp [Job, Fintype.card_sigma]

private theorem full_of_place {s : g.Run → ℕ} {l : g.Job → Fin 3}
    (ht : (∑ i, g.dur i) = 3 * g.H) (hlt : ∀ x, g.place s x < g.H)
    (hinj : Function.Injective fun x => (g.place s x, l x)) : Full s g.dur g.H := by
  have hbd (i) : s i + g.dur i ≤ g.H := by
    have := g.dur_pos i
    have h := hlt ⟨i, ⟨g.dur i - 1, by omega⟩⟩
    simp only [place] at h; omega
  let f (x : g.Job) : Fin g.H × Fin 3 := (⟨g.place s x, hlt x⟩, l x)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card, total_card, ht]
    refine ⟨fun x y h => hinj ?_, by simp [Nat.mul_comm]⟩
    simpa only [f, Prod.mk.injEq, Fin.mk.injEq] using h
  refine ⟨g.dur_pos, hbd, fun t ht' => ?_⟩
  let inv := (Equiv.ofBijective _ hf).symm
  let jk (k : Fin 3) := inv (⟨t, ht'⟩, k)
  have hslot (k : Fin 3) : s (jk k).1 + (jk k).2.val = t ∧ l (jk k) = k := by
    have he : f (jk k) = (⟨t, ht'⟩, k) := (Equiv.ofBijective _ hf).apply_symm_apply _
    simpa only [f, place, Prod.mk.injEq, Fin.mk.injEq] using he
  refine Eq.trans (Eq.symm ?_) (card_fin 3)
  apply card_bij (fun k _ => (jk k).1)
  · intro k _
    have := (hslot k).1
    have := (jk k).2.isLt
    simp only [busy, mem_filter, mem_univ, true_and]; omega
  · intro k _ m _ he
    have hh : jk k = jk m := by
      have h1 := (hslot k).1; have h2 := (hslot m).1
      have hs := congrArg s he
      apply g.cell_inj
      exact Prod.ext (congrArg g.code he) (show (jk k).2.val = (jk m).2.val by omega)
    rw [← (hslot k).2, ← (hslot m).2, hh]
  · intro i hi
    simp only [busy, mem_filter, mem_univ, true_and] at hi
    let x : g.Job := ⟨i, ⟨t - s i, by omega⟩⟩
    refine ⟨l x, mem_univ _, ?_⟩
    have h : x = jk (l x) := by
      apply hinj
      rw [Prod.mk.injEq, (hslot _).2]
      refine ⟨?_, rfl⟩
      exact (Nat.add_sub_of_le hi.1).trans (hslot _).1.symm
    rw [← h]

private theorem placed {b : g.Item → g.Bin} (hp : 0 < g.p)
    (hb : ∀ q, ∑ i ∈ univ with b i = q, g.width i = 2 * g.X) :
    (∀ x, g.place (g.time b) x < g.H) ∧
    Function.Injective (fun x => (g.place (g.time b) x, g.lane x.1)) := by
  constructor
  · rintro ⟨i, k⟩
    have h := (time_range hp hb i).2.2
    simp only [place]; omega
  · rintro ⟨i, k⟩ ⟨j, l⟩ h
    simp only [place, Prod.mk.injEq] at h
    have he := time_unique hp hb i j h.2 (by omega) (by omega)
    subst j
    rw [show k = l by ext; omega]

end Windows.Data

/-! ## Listing the jobs and the arcs -/

namespace Windows
open Finset

private theorem indexed {α β : Type} [Fintype α] (l : List β) (f : α → β)
    (hinj : Function.Injective f) (hcard : l.length = Fintype.card α)
    (hmem : ∀ x, f x ∈ l) : ∃ e : α ≃ Fin l.length, ∀ i, l.get (e i) = f i := by
  choose u hu using fun i => List.get_of_mem (hmem i)
  have h : Function.Bijective u := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin]
    exact ⟨fun i j hij => hinj (by rw [← hu i, ← hu j, hij]), hcard.symm⟩
  exact ⟨Equiv.ofBijective u h, hu⟩

private theorem zip_mem {α : Type} (xs : List α) (i : Fin xs.length) :
    (xs.get i, i.val) ∈ xs.zipIdx := by
  have hi : i.val < xs.zipIdx.length := by simp
  simpa [List.get_eq_getElem] using List.getElem_mem hi

private theorem zip_get {α : Type} {xs : List α} {x : α} {n : ℕ} (h : (x, n) ∈ xs.zipIdx) :
    ∃ i : Fin xs.length, n = i.val ∧ x = xs.get i := by
  obtain ⟨_, h1, h2⟩ := List.mem_zipIdx h
  exact ⟨⟨n, by omega⟩, rfl, by simpa using h2⟩

private def expand (runs : List RunCode) : List Cell :=
  runs.flatMap fun r => (List.range r.2).map fun k => (r, k)

private def edges (xs : List Cell) : List (ℕ × ℕ) :=
  ((xs.zipIdx ×ˢ xs.zipIdx).filter fun t => follows t.1.1 t.2.1).map fun t => (t.1.2, t.2.2)

private theorem edges_nodup (xs : List Cell) : (edges xs).Nodup := by
  have hz : xs.zipIdx.Nodup := List.Nodup.of_map Prod.snd (by
    rw [List.zipIdx_map_snd, ← List.range_eq_range']; exact List.nodup_range)
  refine List.Nodup.map_on ?_ ((hz.product hz).filter _)
  rintro ⟨⟨x, i⟩, ⟨y, j⟩⟩ h ⟨⟨z, k⟩, ⟨w, m⟩⟩ h' he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨hx, hy⟩ := List.mem_product.mp (List.mem_filter.mp h).1
  obtain ⟨hz, hw⟩ := List.mem_product.mp (List.mem_filter.mp h').1
  rw [(List.mem_zipIdx hx).2.2, (List.mem_zipIdx hy).2.2,
    (List.mem_zipIdx hz).2.2, (List.mem_zipIdx hw).2.2]

private theorem edge_iff (xs : List Cell) (a b : ℕ) : (a, b) ∈ edges xs ↔
    ∃ i j : Fin xs.length, a = i.val ∧ b = j.val ∧ follows (xs.get i) (xs.get j) := by
  constructor
  · intro h
    obtain ⟨⟨⟨x, i⟩, ⟨y, j⟩⟩, h, he⟩ := List.mem_map.mp h
    obtain ⟨hmem, hf⟩ := List.mem_filter.mp h
    obtain ⟨hx, hy⟩ := List.mem_product.mp hmem
    obtain ⟨u, rfl, rfl⟩ := zip_get hx
    obtain ⟨v, rfl, rfl⟩ := zip_get hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨u, v, rfl, rfl, hf⟩
  · rintro ⟨i, j, rfl, rfl, h⟩
    exact List.mem_map.mpr ⟨((xs.get i, i.val), (xs.get j, j.val)),
      List.mem_filter.mpr ⟨List.mem_product.mpr ⟨zip_mem xs i, zip_mem xs j⟩, h⟩, rfl⟩

namespace Data
variable (g : Data)

private def runs : List RunCode :=
  ((List.range 3).map fun k => ((0, k), g.rootLen k)) ++
  ((List.range g.p).flatMap fun q => (List.range 5).map fun k =>
    ((if k < 3 then (1, 3 * q + k) else (2, 5 * q + k)), g.partLen q k)) ++
  (g.xs.zipIdx.map fun a => ((3, a.2), 2 * (a.1 + (g.B + 1)) * g.L))

private theorem runs_index : ∃ e : g.Run ≃ Fin g.runs.length, ∀ i, g.runs.get (e i) = g.code i := by
  apply indexed _ _ (fun i j h => g.stamp_inj (congrArg Prod.fst h))
  · simp [runs, Run, Bin, Item, List.length_flatMap, List.map_const', List.sum_replicate]
  rintro (k | ⟨q, k⟩ | j)
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩))))
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨q.val, List.mem_range.mpr q.isLt,
        List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩⟩))))
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, zip_mem g.xs j, rfl⟩))

private def cells := expand g.runs

private theorem cells_len : g.cells.length = ∑ i, g.dur i := by
  obtain ⟨e, he⟩ := g.runs_index
  simp only [cells, expand, List.length_flatMap, List.length_map, List.length_range]
  have h : (g.runs.map Prod.snd) = List.ofFn (fun i => (g.runs.get i).2) := by
    change g.runs.map Prod.snd = List.ofFn (Prod.snd ∘ g.runs.get)
    rw [← List.map_ofFn, List.ofFn_get]
  rw [h, List.sum_ofFn]
  exact (Fintype.sum_equiv e g.dur (fun i => (g.runs.get i).2) (by intro i; rw [he]; rfl)).symm

private theorem cells_index : ∃ e : g.Job ≃ Fin g.cells.length,
    ∀ i, g.cells.get (e i) = g.cell i := by
  obtain ⟨u, hu⟩ := g.runs_index
  apply indexed _ _ g.cell_inj (g.cells_len.trans g.total_card.symm)
  rintro ⟨i, k⟩
  exact List.mem_flatMap.mpr ⟨g.code i, List.mem_iff_get.mpr ⟨_, hu i⟩,
    List.mem_map.mpr ⟨_, List.mem_range.mpr k.isLt, rfl⟩⟩

end Data
end Windows

/-! ## The encoded weights and chains -/

namespace Windows
open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance)
open F3UnitChainsLateJobs (ChainsWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec)
open Finset

private def minimum (h : ℕ) := 3 * h * (3 * h + 3)/2

namespace Data
variable (g : Data)

private def budget := minimum g.H + 3 * (3 * g.H - (5 * g.p + g.xs.length))
private def W := g.budget + 1
private def weights := g.cells.map fun x => g.W + extra x
private def shop : F3UnitChainsWeightedCompletionInstance :=
  (g.weights, edges g.cells, g.W * minimum g.H + g.budget)

private structure Labels (e : g.Job ≃ Fin g.weights.length) : Prop where
  weight : ∀ x, g.weights.get (e x) = g.W + extra (g.cell x)
  arc : ∀ i j, (i, j) ∈ edges g.cells ↔
    ∃ x y, i = (e x).val ∧ j = (e y).val ∧ follows (g.cell x) (g.cell y)

private theorem labels : ∃ e, g.Labels e := by
  obtain ⟨u, hu⟩ := g.cells_index
  let e := u.trans (finCongr (show g.cells.length = g.weights.length by simp [weights]))
  refine ⟨e, fun x => ?_, fun i j => ?_⟩
  · simp only [weights, List.get_eq_getElem, List.getElem_map]
    exact congrArg (fun c => g.W + extra c) (hu x)
  · rw [edge_iff]
    constructor
    · rintro ⟨a, b, rfl, rfl, h⟩
      obtain ⟨x, rfl⟩ := u.surjective a
      obtain ⟨y, rfl⟩ := u.surjective b
      exact ⟨x, y, rfl, rfl, by rwa [hu, hu] at h⟩
    · rintro ⟨x, y, rfl, rfl, h⟩
      exact ⟨u x, u y, rfl, rfl, by rwa [hu, hu]⟩

variable {g} {e : g.Job ≃ Fin g.weights.length}

private theorem Labels.prec (he : g.Labels e) (x y : g.Job) :
    Prec (edges g.cells) (e x) (e y) ↔ follows (g.cell x) (g.cell y) := by
  change ((e x).val, (e y).val) ∈ _ ↔ _
  rw [he.arc]
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq]
  simp

private theorem Labels.chains (he : g.Labels e) {b : g.Job → ℕ} (h : g.legal b) :
    ChainsWellFormed g.weights.length (edges g.cells) := by
  let t (i : ℕ) := if hi : i < g.weights.length then b (e.symm ⟨i, hi⟩) else 0
  have te (i : g.Job) : t (e i).val = b i := by simp [t]
  have tinc {i j : ℕ} (hij : (i, j) ∈ edges g.cells) : t i < t j := by
    obtain ⟨x, y, rfl, rfl, ha⟩ := (he.arc _ _).mp hij
    rw [te, te]; exact h x y ha
  refine ⟨edges_nodup _, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ hij
    obtain ⟨x, y, rfl, rfl, _⟩ := (he.arc _ _).mp hij
    exact ⟨(e x).isLt, (e y).isLt⟩
  · rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl hi
    obtain ⟨x, y, rfl, rfl, ha⟩ := (he.arc _ _).mp hij
    obtain ⟨z, w, rfl, rfl, hb⟩ := (he.arc _ _).mp hkl
    have hx : x = z := e.injective (Fin.ext hi)
    subst z; rw [g.single ha hb]
  · rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl hi
    obtain ⟨x, y, rfl, rfl, ha⟩ := (he.arc _ _).mp hij
    obtain ⟨z, w, rfl, rfl, hb⟩ := (he.arc _ _).mp hkl
    have hx : y = w := e.injective (Fin.ext hi)
    subst w; rw [g.single' ha hb]
  · have htc : ∀ i j, Relation.TransGen (fun a b => (a, b) ∈ edges g.cells) i j → t i < t j := by
      intro i j hh
      induction hh with
      | single h => exact tinc h
      | tail _ h ih => exact ih.trans (tinc h)
    exact fun i hh => (lt_irrefl _ (htc i i hh))

end Data
end Windows

/-! ## Feasibility of the open shop -/

namespace Windows
open Finset Tight
open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance WellFormed)
open UnitFlowShopPrecedenceMakespan (Prec)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)

private theorem heavy {n H : ℕ} (hn : n = 3 * H) {A : List (ℕ × ℕ)} (u v : Fin n → ℕ) {W K : ℕ}
    (hu : ∀ j, u j = W + v j) (hW : K < W) :
    (∃ σ : Fin 3 → Fin n → ℕ, IsUnitOpenShopSchedule 3 n A σ ∧
      ∑ j, u j * completionTime (fun _ _ => 1) (fun j k => σ k j) j ≤ W * minimum H + K) ↔
    ∃ (b : Fin n → ℕ) (l : Fin n → Fin 3), (∀ j, b j < H) ∧
      Function.Injective (fun j => (b j, l j)) ∧ (∀ i j, Prec A i j → b i < b j) ∧
      ∑ j, v j * (3 * b j + 3) ≤ K := by
  subst hn
  simp_rw [hu]
  exact heavy_iff v hW

private theorem tightSum {n H : ℕ} (hn : n = 3 * H) {b : Fin n → ℕ} {l : Fin n → Fin 3}
    (hb : ∀ j, b j < H) (hi : Function.Injective fun j => (b j, l j)) :
    ∑ j, (3 * b j + 3) = minimum H := by
  subst hn
  have := sum_blocks hb hi
  unfold minimum; omega

namespace Data
variable {g : Data} {e : g.Job ≃ Fin g.weights.length}

private theorem cost_of_labels (e : g.Job ≃ Fin g.weights.length) (ht : (∑ i, g.dur i) = 3 * g.H)
    (hn : g.weights.length = 3 * g.H) (b : Fin g.weights.length → ℕ)
    (l : Fin g.weights.length → Fin 3)
    (hlt : ∀ i, b i < g.H) (hi : Function.Injective fun i => (b i, l i)) (hl : g.legal (b ∘ e)) :
    (∑ i, extra (g.cell (e.symm i)) * (3 * b i + 3)) ≤ g.budget ↔
      ∃ s, g.Ordered s ∧ b ∘ e = g.place s := by
  rw [← cost_iff hl, ht]
  have h1 : (∑ i, extra (g.cell (e.symm i)) * (3 * b i + 3)) =
      ∑ x, extra (g.cell x) * (3 * (b ∘ e) x + 3) := by
    symm
    apply Fintype.sum_equiv e
    intro x; simp
  have h2 : (∑ x, (3 * (b ∘ e) x + 3)) = minimum g.H := by
    rw [← tightSum hn hlt hi]
    apply Fintype.sum_equiv e
    intro x; rfl
  rw [h1, h2]; rfl

private theorem shop_iff (hp : 0 < g.p) (ht : (∑ i, g.dur i) = 3 * g.H) :
    (WellFormed g.shop ∧ O3UnitChainsWeightedCompletionFeasible g.shop) ↔ g.Packed := by
  obtain ⟨e, he⟩ := g.labels
  have hn : g.weights.length = 3 * g.H := by rw [weights, List.length_map, cells_len, ht]
  have hw (i : Fin g.weights.length) : g.weights.get i = g.W + extra (g.cell (e.symm i)) := by
    simpa using he.weight (e.symm i)
  have hheavy := heavy hn (A := edges g.cells) g.weights.get _ (W := g.W) (K := g.budget) hw
    (Nat.lt_succ_self _)
  change (WellFormed g.shop ∧ (∃ σ : Fin 3 → Fin g.weights.length → ℕ,
    IsUnitOpenShopSchedule 3 g.weights.length (edges g.cells) σ ∧
    ∑ j, g.weights.get j * completionTime (fun _ _ => 1) (fun j k => σ k j) j ≤
      g.W * minimum g.H + g.budget)) ↔ _
  rw [hheavy]
  constructor
  · rintro ⟨_, b, l, hlt, hi, hprec, hcost⟩
    have hl : g.legal (b ∘ e) := fun x y h => hprec _ _ ((he.prec _ _).mpr h)
    obtain ⟨s, ho, hs⟩ := (cost_of_labels e ht hn b l hlt hi hl).mp hcost
    apply g.backward hp _ ho ht
    apply full_of_place (l := l ∘ e) ht
    · rw [← hs]; exact fun x => hlt (e x)
    · rw [← hs]; exact hi.comp e.injective
  · rintro ⟨a, ha⟩
    have hs := g.time_order a
    have hl := place_legal hs
    obtain ⟨hlt, hi⟩ := placed hp ha
    let b := g.place (g.time a) ∘ e.symm
    let l (i : Fin g.weights.length) := g.lane (e.symm i).1
    have hb : b ∘ e = g.place (g.time a) := by ext; simp [b]
    have hlt' (i) : b i < g.H := hlt (e.symm i)
    have hi' : Function.Injective (fun i => (b i, l i)) := hi.comp e.symm.injective
    refine ⟨he.chains hl, b, l, hlt', hi', ?_, ?_⟩
    · intro i j
      obtain ⟨x, rfl⟩ := e.surjective i
      obtain ⟨y, rfl⟩ := e.surjective j
      rw [he.prec]; intro hx
      simpa [b] using hl x y hx
    · exact (cost_of_labels e ht hn b l hlt' hi' (hb.symm ▸ hl)).mpr ⟨_, hs, hb⟩

end Data
end Windows

/-! ## The three-partition assignment -/

namespace Windows
open ThreePartition (ThreePartitionFeasible ThreePartitionInstance)
open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance)
open MetaMathlibExt.BitstringEncoding (bitEncode)
open Finset

namespace Data
variable (g : Data)

private def Triples := ∃ b : g.Item → g.Bin, ∀ q,
    (univ.filter fun i => b i = q).card = 3 ∧
    ∑ i ∈ univ with b i = q, g.xs.get i = g.B

private theorem packed_iff (hn : g.xs.length = 3 * g.p) : g.Packed ↔ g.Triples := by
  have hw (A : Finset g.Item) : (∑ i ∈ A, g.width i) = 2 * g.X ↔
      (∑ i ∈ A, g.xs.get i) + A.card * (g.B + 1) = g.D := by
    simp only [width, ← sum_mul, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, X]
    rw [← mul_assoc 2 g.D g.L, Nat.mul_left_inj g.L_pos.ne', Nat.mul_right_inj (by decide : 2 ≠ 0)]
    simp only [mul_add]
  constructor
  · rintro ⟨b, hb⟩
    have ht q := (hw _).mp (hb q)
    have hle (q : g.Bin) (_ : q ∈ univ) : (univ.filter fun i => b i = q).card ≤ 3 := by
      have h := ht q
      unfold D at h
      by_contra! hgt
      have := Nat.mul_le_mul_right (g.B + 1) (show 4 ≤ (univ.filter fun i => b i = q).card from hgt)
      omega
    have he := (sum_eq_sum_iff_of_le hle).mp (by
      rw [sum_card_fiberwise_eq_card_filter]; simp [Bin, Item, hn, Nat.mul_comm])
    refine ⟨b, fun q => ⟨he q (mem_univ q), ?_⟩⟩
    have h := ht q
    rw [D, he q (mem_univ q)] at h
    omega
  · rintro ⟨b, hb⟩
    refine ⟨b, fun q => (hw _).mpr ?_⟩
    rw [(hb q).1, (hb q).2, D, add_comm]

private theorem assign_eq (b : g.Item → g.Bin) (ys : List ℕ)
    (hy : ∀ i : g.Item, ys.getD i.val 0 = (b i).val) (q : g.Bin) :
    ((List.range g.xs.length).filter (fun j => ys.getD j 0 == q.val)).length =
      (univ.filter fun i => b i = q).card ∧
    (∑ j ∈ range g.xs.length, if ys.getD j 0 = q.val then g.xs.getD j 0 else 0) =
      ∑ i ∈ univ with b i = q, g.xs.get i := by
  constructor
  · rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      List.toFinset_filter, List.toFinset_range, card_filter, card_filter, sum_range]
    exact sum_congr rfl fun i _ => by simp only [hy, beq_iff_eq, Fin.val_inj]
  · rw [sum_range, sum_filter]
    exact sum_congr rfl fun i _ => by simp only [hy, List.getD_eq_get, Fin.val_inj]

private theorem triples_iff (hp : g.p = g.xs.length / 3) :
    g.Triples ↔ ThreePartitionFeasible (g.xs, g.B) := by
  unfold ThreePartitionFeasible
  simp only [← hp]
  constructor
  · rintro ⟨b, hb⟩
    let ys := List.ofFn fun i => (b i).val
    have hy (i : g.Item) : ys.getD i.val 0 = (b i).val := by
      rw [List.getD_eq_getElem _ _ (by simp [ys]), List.getElem_ofFn]
    refine ⟨ys, by simp [ys], fun i hi => ?_, fun q hq => ?_⟩
    · exact (hy ⟨i, hi⟩).trans_lt (b ⟨i, hi⟩).isLt
    · obtain ⟨h1, h2⟩ := g.assign_eq b ys hy ⟨q, hq⟩
      exact ⟨h1.trans (hb ⟨q, hq⟩).1, h2.trans (hb ⟨q, hq⟩).2⟩
  · rintro ⟨ys, _, hy, hq⟩
    let b : g.Item → g.Bin := fun i => ⟨ys.getD i.val 0, hy _ i.isLt⟩
    refine ⟨b, fun q => ?_⟩
    obtain ⟨h1, h2⟩ := g.assign_eq b ys (fun _ => rfl) q
    exact ⟨h1.symm.trans (hq _ q.isLt).1, h2.symm.trans (hq _ q.isLt).2⟩

end Data

private def data (i : ThreePartitionInstance) : Data := ⟨i.1, i.2, i.1.length/3⟩

private def yes : F3UnitChainsWeightedCompletionInstance := ([], [], 0)
private def no : F3UnitChainsWeightedCompletionInstance := ([], [(0, 0)], 0)

private theorem yes_ok : o3UnitChainsWeightedCompletionDec (bitEncode yes) = true := by
  simp only [o3UnitChainsWeightedCompletionDec,
    MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  simp only [yes, F3UnitChainsWeightedCompletion.WellFormed, F3UnitChainsLateJobs.ChainsWellFormed,
    O3UnitChainsWeightedCompletion.O3UnitChainsWeightedCompletionFeasible, List.length_nil]
  refine ⟨⟨by simp, by simp, by simp, by simp, fun i h => ?_⟩, fun _ _ => 0,
    ⟨fun _ j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩, by simp⟩
  cases h with
  | single h => simp at h
  | tail _ h => simp at h

private theorem no_bad : o3UnitChainsWeightedCompletionDec (bitEncode no) ≠ true := by
  simp [o3UnitChainsWeightedCompletionDec, no, F3UnitChainsWeightedCompletion.WellFormed,
    F3UnitChainsLateJobs.ChainsWellFormed]

private def chooseShop (g : Data) (xs : List Cell) : F3UnitChainsWeightedCompletionInstance :=
  if g.xs.length = 3 * g.p then
    if g.p = 0 then yes else
    if xs.length = 3 * g.H then
      (xs.map fun x => g.W + extra x, edges xs, g.W * minimum g.H + g.budget)
    else no
  else no

private theorem correct (i : ThreePartitionInstance) :
    o3UnitChainsWeightedCompletionDec (bitEncode (chooseShop (data i) (data i).cells)) = true ↔
    ThreePartition.WellFormed i ∧ ThreePartitionFeasible i := by
  let g := data i
  have hp : g.p = g.xs.length/3 := rfl
  have hw : ThreePartition.WellFormed i ↔ g.xs.length = 3 * g.p := by
    change g.xs.length % 3 = 0 ↔ _; omega
  change o3UnitChainsWeightedCompletionDec (bitEncode (chooseShop g g.cells)) = true ↔
    ThreePartition.WellFormed i ∧ ThreePartitionFeasible (g.xs, g.B)
  rw [hw, ← g.triples_iff hp]
  unfold chooseShop
  by_cases hn : g.xs.length = 3 * g.p
  · rw [ite_eq_left hn, and_iff_right hn, ← g.packed_iff hn]
    by_cases hz : g.p = 0
    · rw [ite_eq_left hz, yes_ok]
      have hem : g.xs.length = 0 := by omega
      exact iff_of_true rfl ⟨fun j => False.elim (by have := j.isLt; omega),
        fun q => False.elim (by have := q.isLt; omega)⟩
    rw [ite_eq_right hz, g.cells_len]
    by_cases ht : (∑ r, g.dur r) = 3 * g.H
    · rw [ite_eq_left ht]
      change o3UnitChainsWeightedCompletionDec (bitEncode g.shop) = true ↔ _
      simp only [o3UnitChainsWeightedCompletionDec,
        MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
        decide_eq_true_eq]
      exact Data.shop_iff (by omega) ht
    · rw [ite_eq_right ht]
      exact iff_of_false no_bad (fun h => ht ((g.total_iff (by omega)).mpr h.total))
  · rw [ite_eq_right hn]; exact iff_of_false no_bad (fun h => hn h.1)

end Windows

/-! ## Polynomial-time arithmetic and edge enumeration -/

namespace Windows
open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open ThreePartition (ThreePartitionInstance)
open Cslib.Complexity.PolynomialEncoding
open PolyRaw

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem testEq {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => a x == b x) := by
  apply ((ha.pair hb).comp natEq).congr
  intro x
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem branch {a b : α → ℕ} {u v : α → β} (ha : PolyRaw a) (hb : PolyRaw b)
    (hu : PolyRaw u) (hv : PolyRaw v) : PolyRaw (fun x => if a x = b x then u x else v x) :=
  (PolyRaw.ite ((ha.pair hb).comp natEq) hu hv).congr fun _ => by simp

private theorem branchLt {a b : α → ℕ} {u v : α → β} (ha : PolyRaw a) (hb : PolyRaw b)
    (hu : PolyRaw u) (hv : PolyRaw v) : PolyRaw (fun x => if a x < b x then u x else v x) :=
  (PolyRaw.ite ((ha.pair hb).comp natLt) hu hv).congr fun _ => by simp

private theorem raw_square : PolyRaw (fun xs : List α => xs ×ˢ xs) := by
  have hm : PolyRaw (fun p : List α × α => p.1.map fun y => (p.2, y)) :=
    listMap (f := fun p y => (p.2, y)) fst ((fst.comp snd).pair snd)
  exact listFlatMap (f := fun xs x => xs.map fun y => (x, y)) PolyRaw.id hm

private abbrev PairCells := Cell × Cell

private theorem raw_follows : PolyRaw (fun p : PairCells => follows p.1 p.2) := by
  have hxi : PolyRaw (fun p : PairCells => p.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have hxj : PolyRaw (fun p : PairCells => p.1.1.1.2) := fst.comp (fst.comp (fst.comp snd))
  have hxl : PolyRaw (fun p : PairCells => p.1.1.2) := fst.comp (fst.comp snd)
  have hxk : PolyRaw (fun p : PairCells => p.1.2) := fst.comp snd
  have hyi : PolyRaw (fun p : PairCells => p.2.1.1.1) := snd.comp (fst.comp (fst.comp fst))
  have hyj : PolyRaw (fun p : PairCells => p.2.1.1.2) := snd.comp (fst.comp (fst.comp snd))
  have hyk : PolyRaw (fun p : PairCells => p.2.2) := snd_snd
  exact branch (hxk.natAdd (const 1)) hxl
    (boolOp (· && ·) (boolOp (· && ·) (boolOp (· && ·) (testEq hxi (const 1))
      (testEq hyi (const 1))) (testEq (hxj.natAdd (const 1)) hyj)) (testEq hyk (const 0)))
    (boolOp (· && ·) (boolOp (· && ·) (testEq hxi hyi) (testEq hxj hyj))
      (testEq (hxk.natAdd (const 1)) hyk))

private theorem raw_edges : PolyRaw edges := by
  let T := (Cell × ℕ) × (Cell × ℕ)
  have hf : PolyRaw (fun t : T => follows t.1.1 t.2.1) :=
    ((fst.comp fst).pair snd_fst).comp raw_follows
  have hg : PolyRaw (fun t : T => (t.1.2, t.2.2)) := (fst.comp snd).pair snd_snd
  exact listMap (f := fun _ t => (t.1.2, t.2.2)) (filter_comp (p := fun _ t => follows t.1.1 t.2.1)
    (zipIdx.comp raw_square) (snd.comp hf))
    (snd.comp hg)

private theorem raw_extra : PolyRaw extra := by
  have hk : PolyRaw (fun x : Cell => x.2) := snd
  have ht : PolyRaw (fun x : Cell => x.1.1.1) := fst.comp (fst.comp fst)
  have hn : PolyRaw (fun x : Cell => x.1.2) := fst.comp snd
  have he : PolyRaw (fun x : Cell => if x.1.1.1 = 0 ∨ x.2 ≠ 0 then 1 else 0 : Cell → ℕ) := by
    apply (branch ht (const 0) (const 1) (branch hk (const 0) (const 0) (const 1))).congr
    intro x; split_ifs <;> grind
  exact he.natAdd (branch (hk.natAdd (const 1)) hn (const 1) (const 0))

private abbrev Input := ThreePartitionInstance

private theorem raw_n : PolyRaw (fun i : Input => (data i).xs.length) := fst.comp PolyRaw.length
private theorem raw_p : PolyRaw (fun i : Input => (data i).p) := raw_n.natDiv (const 3)
private theorem raw_E : PolyRaw (fun i : Input => (data i).E) :=
  (((const 5).natMul raw_p).natAdd raw_n).natAdd (const 5)
private theorem raw_L : PolyRaw (fun i : Input => (data i).L) :=
  ((raw_E.natMul raw_E).natAdd ((const 2).natMul raw_E)).natAdd (const 1)
private theorem raw_X : PolyRaw (fun i : Input => (data i).X) :=
  (((const 3).natMul (snd.natAdd (const 1))).natAdd snd).natMul raw_L
private theorem raw_H : PolyRaw (fun i : Input => (data i).H) :=
  raw_L.natAdd (raw_p.natMul (((const 2).natMul raw_X).natAdd raw_L))
private theorem raw_M : PolyRaw (fun i : Input => minimum (data i).H) :=
  let h3 := (const 3).natMul raw_H
  (h3.natMul (h3.natAdd (const 3))).natDiv (const 2)
private theorem raw_budget : PolyRaw (fun i : Input => (data i).budget) :=
  raw_M.natAdd ((const 3).natMul (((const 3).natMul raw_H).natSub
    (((const 5).natMul raw_p).natAdd raw_n)))
private theorem raw_W : PolyRaw (fun i : Input => (data i).W) := raw_budget.natAdd (const 1)

private abbrev Output := F3UnitChainsWeightedCompletion.F3UnitChainsWeightedCompletionInstance
private abbrev Choice := Input × List Cell

private theorem raw_body : PolyRaw (fun p : Choice =>
    (p.2.map fun x => (data p.1).W + extra x, edges p.2,
      (data p.1).W * minimum (data p.1).H + (data p.1).budget)) := by
  have hW : PolyRaw (fun z : Choice × Cell => (data z.1.1).W) := (fst.comp fst).comp raw_W
  have he : PolyRaw (fun z : Choice × Cell => extra z.2) := snd.comp raw_extra
  have hw := listMap (h := fun p : Choice => p.2)
    (f := fun (p : Choice) (x : Cell) => (data p.1).W + extra x) snd (hW.natAdd he)
  have hk := (raw_W.natMul raw_M).natAdd raw_budget
  exact hw.pair ((snd.comp raw_edges).pair (fst.comp hk))

private theorem raw_choose : PolyRaw (fun p : Choice => chooseShop (data p.1) p.2) := by
  have hn : PolyRaw (fun p : Choice => p.2.length) := snd.comp PolyRaw.length
  have hp : PolyRaw (fun p : Choice => (data p.1).p) := fst.comp raw_p
  have hx : PolyRaw (fun p : Choice => p.1.1.length) := fst.comp raw_n
  have hh : PolyRaw (fun p : Choice => 3 * (data p.1).H) := fst.comp ((const 3).natMul raw_H)
  have h1 := branch hn hh raw_body (const no)
  have h2 := branch hp (const 0) (const yes) h1
  have h3 := branch hx ((const 3).natMul hp) h2 (const no)
  exact h3.congr fun _ => rfl

end Windows

/-! ## Polynomial-time run enumeration -/

namespace Windows
open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open PolyRaw

private theorem raw_roots : PolyRaw (fun i : Input =>
    (List.range 3).map fun k => ((0, k), (data i).rootLen k)) := by
  have hk : PolyRaw (fun p : Input × ℕ => p.2) := snd
  have hl := (fst (β := ℕ)).comp raw_L
  have h1 := hl.natAdd (fst.comp raw_p)
  have hr := branch hk (const 0) hl (branch hk (const 1) h1 (h1.natAdd (fst.comp raw_X)))
  exact listMap (f := fun i k => ((0, k), (data i).rootLen k)) (const _)
    (((const 0).pair hk).pair hr)

private abbrev Loop := (Input × ℕ) × ℕ

private theorem raw_part : PolyRaw (fun p : Loop => (data p.1.1).partLen p.1.2 p.2) := by
  have hx : PolyRaw (fun p : Loop => (data p.1.1).X) := (fst.comp fst).comp raw_X
  have hl : PolyRaw (fun p : Loop => (data p.1.1).L) := (fst.comp fst).comp raw_L
  have he : PolyRaw (fun p : Loop => (data p.1.1).E) := (fst.comp fst).comp raw_E
  have hp : PolyRaw (fun p : Loop => (data p.1.1).p) := (fst.comp fst).comp raw_p
  have hk : PolyRaw (fun p : Loop => p.2) := snd
  have hq : PolyRaw (fun p : Loop => p.1.2) := fst.comp snd
  have hz : PolyRaw (fun p : Loop =>
      if p.2 = 4 ∧ p.1.2 + 1 = (data p.1.1).p then 0 else (data p.1.1).X) := by
    apply (branch hk (const 4) (branch (hq.natAdd (const 1)) hp (const 0) hx) hx).congr
    intro p; split_ifs <;> grind
  exact branchLt hk (const 2) (hx.natSub he)
    (branch hk (const 2) hl ((hz.natAdd hl).natAdd (he.natSub (const 1))))

private def partCode (i : Input) (q k : ℕ) : RunCode :=
  ((if k < 3 then (1, 3 * q + k) else (2, 5 * q + k)), (data i).partLen q k)

private theorem raw_parts_row :
    PolyRaw (fun p : Input × ℕ => (List.range 5).map (partCode p.1 p.2)) := by
  have hk : PolyRaw (fun p : Loop => p.2) := snd
  have hq : PolyRaw (fun p : Loop => p.1.2) := fst.comp snd
  have ht := branchLt hk (const 3)
    ((const 1).pair (((const 3).natMul hq).natAdd hk))
    ((const 2).pair (((const 5).natMul hq).natAdd hk))
  have hz :
    PolyRaw (fun z : Loop => partCode z.1.1 z.1.2 z.2) := (ht.pair raw_part).congr fun _ => rfl
  exact listMap (h := fun _ : Input × ℕ => List.range 5)
    (f := fun (p : Input × ℕ) => partCode p.1 p.2) (const (List.range 5)) hz

private theorem raw_parts : PolyRaw (fun i : Input => (List.range (data i).p).flatMap fun q =>
    (List.range 5).map (partCode i q)) := by
  have hqRange := raw_p.range Polynomial.X (fun i => by
    have hi := length_le_encode_list i.1
    simp only [data, Polynomial.eval_X, encode_prod, List.length_append, length_delimit]; omega)
  exact listFlatMap (h := fun i : Input => List.range (data i).p)
    (f := fun (i : Input) q => (List.range 5).map (partCode i q)) hqRange raw_parts_row

private theorem raw_runs : PolyRaw (fun i : Input => (data i).runs) := by
  have hv : PolyRaw (fun p : Input × (ℕ × ℕ) => p.2.1) := snd_fst
  have hb : PolyRaw (fun p : Input × (ℕ × ℕ) => p.1.2) := fst.comp snd
  have ha : PolyRaw (fun i : Input => i.1.zipIdx.map fun a =>
      ((3, a.2), 2 * (a.1 + (i.2 + 1)) * (data i).L)) :=
    listMapIdx (f := fun i a => ((3, a.2), 2 * (a.1 + (i.2 + 1)) * (data i).L)) fst
      (((const 3).pair snd_snd).pair (((const 2).natMul
        (hv.natAdd (hb.natAdd (const 1)))).natMul (fst.comp raw_L)))
  exact (raw_roots.append raw_parts).append ha

end Windows

/-! ## Polynomial bounds on the number of unit jobs -/

noncomputable section
namespace Windows
open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open PolyRaw

private abbrev Padded := List Bool × Input
private abbrev Step := Padded × RunCode

private def fuel (q : Polynomial ℕ) : Polynomial ℕ :=
  let e := 6 * Polynomial.X + 5
  let l := e * e + 2 * e + 1
  (4 * q + 4) * l + l + e

private def cap (q : Polynomial ℕ) (z : Step) := (fuel q).eval (bitEncode z).length

private theorem cap_bound (q : Polynomial ℕ) (y : Padded)
    (hxs : ∀ a ∈ y.2.1, a ≤ q.eval y.1.length) (hb : y.2.2 ≤ q.eval y.1.length)
    (r : RunCode) (hr : r ∈ (data y.2).runs) : r.2 ≤ cap q (y, r) := by
  let n := (bitEncode (y, r)).length
  let g := data y.2
  have ht : y.1.length ≤ n ∧ g.xs.length ≤ n := by
    have h1 := length_le_encode_list y.1
    have h2 := length_le_encode_list y.2.1
    simp only [n, g, data, encode_prod, List.length_append, length_delimit]
    omega
  have heval := TM2Composition.eval_mono q ht.1
  have hB : g.B ≤ q.eval n := hb.trans heval
  have hE : g.E ≤ 6 * n + 5 := by
    have hp : g.p = g.xs.length/3 := rfl
    unfold Data.E; omega
  let L := (6 * n + 5) * (6 * n + 5) + 2 * (6 * n + 5) + 1
  have hL : g.L ≤ L := by
    have := Nat.mul_le_mul hE hE
    unfold Data.L; dsimp [L]; omega
  have hX : g.X ≤ (4 * q.eval n + 4) * L := Nat.mul_le_mul (by unfold Data.D; omega) hL
  have hcap : cap q (y, r) = (4 * q.eval n + 4) * L + L + (6 * n + 5) := by
    simp [cap, fuel, L, n, Polynomial.eval_ofNat]
  rw [hcap]
  obtain ⟨e, he⟩ := g.runs_index
  obtain ⟨i, hi⟩ := List.get_of_mem (show r ∈ g.runs from hr)
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [he] at hi
  rw [← hi]
  change g.dur j ≤ _
  have := g.p_lt
  rcases j with k | ⟨a, k⟩ | j
  · simp only [Data.dur, Data.rootLen]; split_ifs <;> omega
  · simp only [Data.dur, Data.partLen]; split_ifs <;> omega
  · have ha : g.xs.get j ≤ q.eval n := (hxs _ (List.get_mem g.xs j)).trans heval
    have hx : g.width j ≤ (4 * q.eval n + 4) * L := Nat.mul_le_mul (by omega) hL
    change g.width j ≤ _; omega

private def expandSafe (q : Polynomial ℕ) (y : Padded) :=
  (data y.2).runs.flatMap fun r => (List.range (min r.2 (cap q (y, r)))).map fun k => (r, k)

private theorem safe_eq (q : Polynomial ℕ) (y : Padded)
    (hxs : ∀ a ∈ y.2.1, a ≤ q.eval y.1.length) (hb : y.2.2 ≤ q.eval y.1.length) :
    expandSafe q y = (data y.2).cells := by
  unfold expandSafe Data.cells expand
  apply List.flatMap_congr
  intro r hr
  simp only [Nat.min_eq_left (cap_bound q y hxs hb r hr)]

private theorem raw_safe (q : Polynomial ℕ) : PolyRaw (expandSafe q) := by
  have hcap : PolyRaw (cap q) :=
    ((replicateLength (α := Step) (fuel q)).comp PolyRaw.length).congr fun z => by simp [cap]
  have hd : PolyRaw (fun z : Step => z.2.2) := snd_snd
  have hm : PolyRaw (fun z : Step => min z.2.2 (cap q z)) := by
    apply (branchLt hd hcap hd hcap).congr
    intro z; split <;> omega
  have hr := hm.range (fuel q) (fun _ => min_le_right _ _)
  have hmap := listMap (f := fun (z : Step) k => (z.2, k)) hr
    ((fst.comp snd).pair snd)
  exact listFlatMap (f := fun (y : Padded) (r : RunCode) =>
    (List.range (min r.2 (cap q (y, r)))).map fun k => (r, k))
      (snd.comp raw_runs) hmap

private def send (q : Polynomial ℕ) (y : Padded) : Output := chooseShop (data y.2) (expandSafe q y)

private theorem raw_send (q : Polynomial ℕ) : PolyRaw (send q) :=
  (snd.pair (raw_safe q)).comp raw_choose

end Windows
end

/-! ## Reduction on arbitrary inputs -/

namespace Windows
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open FrameLoop

private def decode (x : List Bool) : Input := (bitDecode (α := Input) x).elim ([0], 0) id

private theorem poly_decode : IsPolyTime decode :=
  PolyRaw.decodeElim (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
    PolyRaw.id ([0], 0)

end Windows

open Windows
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open ThreePartition (threePartitionDec satDec_polyManyOneRed_threePartition_bounded)
open Cslib.Complexity.PolynomialEncoding

/-- **SAT reduces to OPEN SHOP `O3|p_ij=1;chains|Σw_iC_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (strongly NP-hard),
citing Timkovsky (2003). -/
public theorem satDec_polyManyOneRed_o3UnitChainsWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec o3UnitChainsWeightedCompletionDec := by
  obtain ⟨f, hf, hred, q, hbound⟩ := satDec_polyManyOneRed_threePartition_bounded
  have hin : PolyRaw (fun x : List Bool => (x, decode (f x))) :=
    PolyRaw.id.pair (PolyRaw.of_bits (hf.comp poly_decode))
  have hout := (hin.comp (raw_send q)).isPolyTime
  refine ⟨fun x => bitEncode (send q (x, decode (f x))),
    hout.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [hred x, Bool.eq_iff_iff]
  have hdec : threePartitionDec (f x) = true ↔
      ThreePartition.WellFormed (decode (f x)) ∧
      ThreePartition.ThreePartitionFeasible (decode (f x)) := by
    cases h : bitDecode (α := Input) (f x) with
    | none => simp [decode, threePartitionDec, h, ThreePartition.WellFormed]
    | some i => simp [decode, threePartitionDec, h]
  have hb : (∀ a ∈ (decode (f x)).1, a ≤ q.eval x.length) ∧ (decode (f x)).2 ≤ q.eval x.length := by
    cases h : bitDecode (α := Input) (f x) with
    | none => simp [decode, h]
    | some i => simpa only [decode, h, Option.elim_some, id] using hbound x i h
  rw [hdec, ← correct]
  change _ ↔ o3UnitChainsWeightedCompletionDec (bitEncode (chooseShop (data (decode (f x)))
    (expandSafe q (x, decode (f x))))) = true
  rw [safe_eq q (x, decode (f x)) hb.1 hb.2]

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
