/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletionDefs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight schedules of the three-machine unit open shop

The total completion time of a unit-time three-machine open-shop schedule of `n` jobs is at
least `n(n + 3)/2`. In the equality case every machine works at each time below `n`, and each
job runs at three consecutive times. With a heavy common weight, meeting a weighted completion
bound becomes a question of placing the jobs in blocks of three lanes.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
namespace Internal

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
@[expose]
public def ofBlocks {n : ℕ} (blk : Fin n → ℕ) (lane : Fin n → Fin 3) : Fin 3 → Fin n → ℕ :=
  fun k j => 3 * blk j + ((k : ℕ) + lane j) % 3

public theorem ofBlocks_schedule {n : ℕ} {A : List (ℕ × ℕ)} {blk : Fin n → ℕ}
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
public theorem sum_blocks {H : ℕ} {blk : Fin (3 * H) → ℕ} {lane : Fin (3 * H) → Fin 3}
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
public theorem heavy_iff {H : ℕ} {A : List (ℕ × ℕ)} (v : Fin (3 * H) → ℕ) {W K' : ℕ}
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

end Internal
end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
