/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HenonWanderingDomain.Geometry

/-!
# The itinerary with infinitely many tangencies

The critical times are separated by segments whose lengths grow like the powers of `3 / 2`. Around
the critical time with index `k` the itinerary is a block whose words have a tenth of the length
of the following segment.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.HenonWanderingDomain

/-- The length of the segment between the critical times with indices `k` and `k + 1`. -/
def segLen (N₀ : ℕ) : ℕ → ℕ
  | 0 => N₀
  | k + 1 => segLen N₀ k + segLen N₀ k / 2 + 1

/-- The critical time with index `k`, minus one. -/
def critTime (N₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => critTime N₀ k + segLen N₀ k

/-- The length of the words of the block with index `k`. -/
def wordLen (N₀ k : ℕ) : ℕ := segLen N₀ k / 10

/-- The first time of the block with index `k`. -/
def blockStart (N₀ k : ℕ) : ℤ := critTime N₀ k + 1 - wordLen N₀ k

/-- The itinerary with the first `K` blocks, whose words are given by `X` and `Y`; before the first
block it has the constant offset `offsetB false`. -/
def itin (N₀ : ℕ) (X : ℕ → ℕ → Bool) (Y : ℕ → ℕ → ℕ) : ℕ → ℤ → Site
  | 0, _ => .reg (offsetB false)
  | K + 1, n => if n < blockStart N₀ K then itin N₀ X Y K n
    else block (critPoint K) (X K) (Y K) (wordLen N₀ K) (n - (critTime N₀ K + 1))

/-- The itinerary with all blocks, whose words are given by `X` and `Y`. -/
def itinLim (N₀ : ℕ) (X : ℕ → ℕ → Bool) (Y : ℕ → ℕ → ℕ) (n : ℤ) : Site :=
  itin N₀ X Y (n + wordLen N₀ 0).toNat n

variable {N₀ : ℕ} {X X' : ℕ → ℕ → Bool} {Y Y' : ℕ → ℕ → ℕ}

/-- The recurrence for the lengths of the segments. -/
theorem segLen_succ (N₀ k : ℕ) : segLen N₀ (k + 1) = segLen N₀ k + segLen N₀ k / 2 + 1 := rfl

/-- Consecutive critical times differ by the length of the segment between them. -/
theorem critTime_succ (N₀ k : ℕ) : critTime N₀ (k + 1) = critTime N₀ k + segLen N₀ k := rfl

/-- The segment with index `k` has length at least `N₀ + k`. -/
theorem le_segLen (N₀ k : ℕ) : N₀ + k ≤ segLen N₀ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [segLen_succ]; omega

private theorem segLen_mono (N₀ : ℕ) : Monotone (segLen N₀) :=
  monotone_nat_of_le_succ fun k => by rw [segLen_succ]; omega

/-- The lengths of the words of the blocks are monotone in the index. -/
theorem wordLen_mono (N₀ : ℕ) : Monotone (wordLen N₀) := fun _ _ h =>
  Nat.div_le_div_right (segLen_mono N₀ h)

/-- If `N₀ ≥ 1000`, the words of the block with index `k + 1` are longer than those of the block
with index `k`. -/
theorem wordLen_lt_succ (hN : 1000 ≤ N₀) (k : ℕ) : wordLen N₀ k + 1 ≤ wordLen N₀ (k + 1) := by
  have := le_segLen N₀ k
  rw [wordLen, wordLen, segLen_succ]
  omega

/-- The first time of the block with index `k + 1`, in terms of the preceding critical time. -/
theorem blockStart_succ (N₀ k : ℕ) :
    blockStart N₀ (k + 1) = critTime N₀ k + 1 + segLen N₀ k - wordLen N₀ (k + 1) := by
  rw [blockStart, critTime_succ]
  push_cast
  ring

private theorem length_le (hN : 1000 ≤ N₀) (k : ℕ) :
    2 * wordLen N₀ k + 33 + wordLen N₀ (k + 1) ≤ segLen N₀ k := by
  have := le_segLen N₀ k
  rw [wordLen, wordLen, segLen_succ]
  omega

private theorem blockStart_lt_succ (hN : 1000 ≤ N₀) (k : ℕ) :
    blockStart N₀ k + 1 ≤ blockStart N₀ (k + 1) := by
  have := length_le hN k
  rw [blockStart_succ, blockStart]
  omega

private theorem blockStart_mono (hN : 1000 ≤ N₀) : Monotone (blockStart N₀) :=
  monotone_nat_of_le_succ fun k => by have := blockStart_lt_succ hN k; omega

private theorem lt_blockStart (hN : 1000 ≤ N₀) (n : ℤ) :
    n < blockStart N₀ (n + wordLen N₀ 0).toNat := by
  have h : ∀ k : ℕ, 1 - (wordLen N₀ 0 : ℤ) + k ≤ blockStart N₀ k := by
    intro k
    induction k with
    | zero => simp [blockStart, critTime]
    | succ k ih =>
      have := blockStart_lt_succ hN k
      push_cast
      omega
  have := h (n + wordLen N₀ 0).toNat
  omega

/-- Before the start of the block with index `K`, the itineraries with `K` and with `K + 1` blocks
agree. -/
theorem itin_of_lt {K : ℕ} {n : ℤ} (h : n < blockStart N₀ K) :
    itin N₀ X Y (K + 1) n = itin N₀ X Y K n := by
  rw [itin, ite_eq_left h]

private theorem itin_of_le (hN : 1000 ≤ N₀) {K K' : ℕ} (hK : K ≤ K') {n : ℤ}
    (h : n < blockStart N₀ K) : itin N₀ X Y K' n = itin N₀ X Y K n := by
  induction K', hK using Nat.le_induction with
  | base => rfl
  | succ K' hK' ih => rw [itin_of_lt (h.trans_le (blockStart_mono hN hK')), ih]

/-- If `N₀ ≥ 1000`, the itinerary with all blocks agrees with the itinerary with `K` blocks before
the start of the block with index `K`. -/
theorem itinLim_eq (hN : 1000 ≤ N₀) {K : ℕ} {n : ℤ} (h : n < blockStart N₀ K) :
    itinLim N₀ X Y n = itin N₀ X Y K n := by
  rw [itinLim]
  rcases le_total K (n + wordLen N₀ 0).toNat with hK | hK
  · exact itin_of_le hN hK h
  · exact (itin_of_le hN hK (lt_blockStart hN n)).symm

/-- The itinerary with `K` blocks only depends on the words with index less than `K`. -/
theorem itin_congr {K : ℕ} (hX : ∀ k < K, X k = X' k) (hY : ∀ k < K, Y k = Y' k) :
    itin N₀ X Y K = itin N₀ X' Y' K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    funext n
    rw [itin, itin, ih (fun k hk => hX k (by omega)) (fun k hk => hY k (by omega)),
      hX K (by omega), hY K (by omega)]

/-- From its start on, the itinerary with `K + 1` blocks is the block with index `K`. -/
theorem itin_last {K : ℕ} {d : ℤ} (hd : -(wordLen N₀ K : ℤ) ≤ d) :
    itin N₀ X Y (K + 1) (critTime N₀ K + 1 + d) =
      block (critPoint K) (X K) (Y K) (wordLen N₀ K) d := by
  have h : ¬ (critTime N₀ K + 1 + d) < blockStart N₀ K := by
    rw [blockStart]
    omega
  rw [itin, ite_eq_right h, add_sub_cancel_left]

-- The blocks of the itinerary.
private theorem itinLim_block (hN : 1000 ≤ N₀) {k : ℕ} {d : ℤ} (hd : -(wordLen N₀ k : ℤ) ≤ d)
    (hd' : d < segLen N₀ k - wordLen N₀ (k + 1)) :
    itinLim N₀ X Y (critTime N₀ k + 1 + d) =
      block (critPoint k) (X k) (Y k) (wordLen N₀ k) d := by
  rw [itinLim_eq hN (K := k + 1) (by rw [blockStart_succ]; omega), itin_last hd]

/-- If all digits are at most `99`, all sites of the itinerary with `K` blocks are admissible. -/
theorem itin_bounded (hY : ∀ k i, Y k i ≤ 99) (K : ℕ) (n : ℤ) : (itin N₀ X Y K n).Bounded := by
  induction K with
  | zero => exact abs_offsetB_le _
  | succ K ih =>
    rw [itin]
    split_ifs
    · exact ih
    · have := critPoint_mem K
      exact block_bounded ⟨by linarith [this.1], by linarith [this.2]⟩ (hY K) _

/-- If all digits are at most `99`, all sites of the itinerary with all blocks are admissible. -/
theorem itinLim_bounded (hY : ∀ k i, Y k i ≤ 99) (n : ℤ) : (itinLim N₀ X Y n).Bounded :=
  itin_bounded hY _ _

/-- If `N₀ ≥ 1000` and all digits are at most `99`, the itinerary with all blocks satisfies
`IsSegment` for the critical times with indices `k` and `k + 1`, with the critical points and the
words of these two blocks. -/
theorem isSegment_itinLim (hN : 1000 ≤ N₀) (hY : ∀ k i, Y k i ≤ 99) (k : ℕ) :
    IsSegment (itinLim N₀ X Y) (critTime N₀ k + 1) (segLen N₀ k) (wordLen N₀ k)
      (wordLen N₀ (k + 1)) (critPoint k) (critPoint (k + 1)) (X k) (X (k + 1)) (Y k)
      (Y (k + 1)) where
  crit_left := critPoint_mem k
  crit_right := critPoint_mem (k + 1)
  digits := hY k
  left := fun d hd hd' => itinLim_block hN (by omega) hd'
  right := fun d hd hd' => by
    have h1 := length_le hN (k + 1)
    have h2 := itinLim_block (X := X) (Y := Y) hN hd (by omega)
    rw [critTime_succ] at h2
    push_cast at h2
    rw [← h2]
    congr 1
    ring
  length := length_le hN k

/-- If `N₀ ≥ 1000`, the site of the itinerary with all blocks at the critical time with index `k` is
the critical point `critPoint k`. -/
theorem itinLim_crit (hN : 1000 ≤ N₀) (k : ℕ) :
    itinLim N₀ X Y (critTime N₀ k + 1) = .crit (critPoint k) := by
  have h1 := length_le hN k
  have := itinLim_block (X := X) (Y := Y) hN (k := k) (d := 0) (by omega) (by omega)
  rwa [add_zero, block_zero] at this

end MathlibExt.Dynamics.HenonWanderingDomain
