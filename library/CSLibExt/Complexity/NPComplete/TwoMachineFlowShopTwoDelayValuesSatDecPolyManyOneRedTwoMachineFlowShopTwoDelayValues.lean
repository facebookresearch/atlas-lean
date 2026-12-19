/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValuesDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# SAT reduces to two-machine flow shop with two delays

* `satDec_polyManyOneRed_twoMachineFlowShopTwoDelayValues`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues

section Helpers

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Computability (encodeNat)

private def block (b : ℕ) : ℕ := 4 * b + 1
private def flank (b : ℕ) : ℕ := 5 * b + 1
private def lag (b : ℕ) : ℕ := 8 * b + 1
private def bound (b : ℕ) : ℕ := 18 * b + 3

-- The first job fixes the outer operations. The next two jobs separate the weight jobs
-- on the first and second machines, respectively. The second-machine separator must start
-- before the first-machine separator finishes. Jobs before the second-machine separator
-- therefore need first-machine space before the first separator. That space and the
-- second-machine space after the second separator each have capacity at most `b`.
private def instanceOf (as : List ℕ) (b : ℕ) : TwoMachineFlowShopTwoDelayValuesInstance :=
  (0, lag b, (flank b, flank b, lag b) :: (block b, 0, lag b) ::
    (0, block b, lag b) :: as.map (fun a => (a, a, 0)), bound b)

private theorem wellFormed_instanceOf (as : List ℕ) (b : ℕ) :
    WellFormed (instanceOf as b) := by
  simp [WellFormed, instanceOf]

private theorem job_getD (as : List ℕ) (b : ℕ) {j : ℕ} (hj : j < as.length) :
    (instanceOf as b).2.2.1.getD (j + 3) (0, 0, 0) =
      (as.getD j 0, as.getD j 0, 0) := by
  simp [instanceOf, hj]

private theorem capacity {idx : Finset ℕ} {t a : ℕ → ℕ} {lo hi : ℕ}
    (hwin : ∀ j ∈ idx, 0 < a j → lo ≤ t j ∧ t j + a j ≤ hi)
    (hsep : ∀ j ∈ idx, ∀ k ∈ idx, j ≠ k →
      t j + a j ≤ t k ∨ t k + a k ≤ t j) :
    idx.sum a ≤ hi - lo := by
  let slots (j : ℕ) := Finset.Ico (t j) (t j + a j)
  have hdisj : (idx : Set ℕ).PairwiseDisjoint slots := by
    intro j hj k hk hjk
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have hz := Finset.mem_Ico.mp hz
    have hz' := Finset.mem_Ico.mp hz'
    rcases hsep j hj k hk hjk with h | h <;> omega
  have hsub : idx.biUnion slots ⊆ Finset.Ico lo hi := by
    intro z hz
    obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hz
    obtain ⟨hl, hh⟩ := hwin j hj (by omega)
    exact Finset.mem_Ico.mpr ⟨hl.trans hlo, hhi.trans_le hh⟩
  simpa [Finset.card_biUnion hdisj, slots] using Finset.card_le_card hsub

private theorem map_range_getD (as : List ℕ) :
    (List.range as.length).map (fun j => as.getD j 0) = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.getD_cons_zero,
      List.map_map, Function.comp_def, List.getD_cons_succ, ih]

private theorem instanceOf_backward {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (h : TwoMachineFlowShopTwoDelayValuesFeasible (instanceOf as b)) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  classical
  obtain ⟨σ₁, σ₂, hfinish, hsep₁, hsep₂, hlag⟩ := h
  have hlen : (instanceOf as b).2.2.1.length = as.length + 3 := by simp [instanceOf]
  have ht0 := hlag 0 (by omega)
  have hd0 := hfinish 0 (by omega)
  change σ₁ 0 + flank b + lag b ≤ σ₂ 0 at ht0
  change σ₂ 0 + flank b ≤ bound b at hd0
  have hstart : σ₁ 0 = 0 := by simp only [flank, lag, bound] at *; omega
  have hend : σ₂ 0 = flank b + lag b := by simp only [flank, lag, bound] at *; omega
  have hu₁ := hsep₁ 0 (by omega) 1 (by omega) (by decide)
  have hu₂ := hlag 1 (by omega)
  have hu₃ := hfinish 1 (by omega)
  change σ₁ 0 + flank b ≤ σ₁ 1 ∨ σ₁ 1 + block b ≤ σ₁ 0 at hu₁
  change σ₁ 1 + block b + lag b ≤ σ₂ 1 at hu₂
  change σ₂ 1 + 0 ≤ bound b at hu₃
  have huLo : flank b ≤ σ₁ 1 := by simp only [block, hstart] at hu₁; omega
  have huHi : σ₁ 1 ≤ flank b + b := by simp only [block, flank, lag, bound] at *; omega
  have hv₁ := hsep₂ 0 (by omega) 2 (by omega) (by decide)
  have hv₂ := hlag 2 (by omega)
  have hv₃ := hfinish 2 (by omega)
  change σ₂ 0 + flank b ≤ σ₂ 2 ∨ σ₂ 2 + block b ≤ σ₂ 0 at hv₁
  change σ₁ 2 + 0 + lag b ≤ σ₂ 2 at hv₂
  change σ₂ 2 + block b ≤ bound b at hv₃
  have hvLo : lag b ≤ σ₂ 2 := by omega
  have hvHi : σ₂ 2 + block b ≤ flank b + lag b := by
    simp only [hend, block, flank, lag, bound] at *
    omega
  let a (j : ℕ) := as.getD j 0
  let t₁ (j : ℕ) := σ₁ (j + 3)
  let t₂ (j : ℕ) := σ₂ (j + 3)
  have hlower j (hj : j < as.length) (ha : 0 < a j) : flank b ≤ t₁ j := by
    have h := hsep₁ 0 (by omega) (j + 3) (by omega) (by omega)
    rw [job_getD as b hj] at h
    change σ₁ 0 + flank b ≤ t₁ j ∨ t₁ j + a j ≤ σ₁ 0 at h
    omega
  have hupper j (hj : j < as.length) (ha : 0 < a j) : t₂ j + a j ≤ flank b + lag b := by
    have h := hsep₂ 0 (by omega) (j + 3) (by omega) (by omega)
    have hd := hfinish (j + 3) (by omega)
    rw [job_getD as b hj] at h hd
    change σ₂ 0 + flank b ≤ t₂ j ∨ t₂ j + a j ≤ σ₂ 0 at h
    change t₂ j + a j ≤ bound b at hd
    simp only [hend, bound, lag, flank] at *
    omega
  let before (j : ℕ) := t₂ j + a j ≤ σ₂ 2
  have hbefore j (hj : j < as.length) (hb : before j) : t₁ j + a j ≤ σ₁ 1 := by
    have h := hsep₁ 1 (by omega) (j + 3) (by omega) (by omega)
    have ht := hlag (j + 3) (by omega)
    rw [job_getD as b hj] at h ht
    change σ₁ 1 + block b ≤ t₁ j ∨ t₁ j + a j ≤ σ₁ 1 at h
    change t₁ j + a j + 0 ≤ t₂ j at ht
    change t₂ j + a j ≤ σ₂ 2 at hb
    simp only [block, flank, lag] at *
    omega
  have hafter j (hj : j < as.length) (hb : ¬ before j) : lag b + block b ≤ t₂ j := by
    have h := hsep₂ 2 (by omega) (j + 3) (by omega) (by omega)
    rw [job_getD as b hj] at h
    change σ₂ 2 + block b ≤ t₂ j ∨ t₂ j + a j ≤ σ₂ 2 at h
    have := h.resolve_right hb
    omega
  have hpair (j k : ℕ) (hj : j < as.length) (hk : k < as.length) (hne : j ≠ k) :
      (t₁ j + a j ≤ t₁ k ∨ t₁ k + a k ≤ t₁ j) ∧
        (t₂ j + a j ≤ t₂ k ∨ t₂ k + a k ≤ t₂ j) := by
    have h₁ := hsep₁ (j + 3) (by omega) (k + 3) (by omega) (by omega)
    have h₂ := hsep₂ (j + 3) (by omega) (k + 3) (by omega) (by omega)
    rw [job_getD as b hj, job_getD as b hk] at h₁ h₂
    exact ⟨h₁, h₂⟩
  let all := Finset.range as.length
  let left := all.filter before
  let right := all.filter (fun j => ¬before j)
  have hl j (hj : j ∈ left) : j < as.length ∧ before j := by simpa [left, all] using hj
  have hr j (hj : j ∈ right) : j < as.length ∧ ¬before j := by simpa [right, all] using hj
  have hleft : left.sum a ≤ b := by
    have h := capacity (idx := left) (lo := flank b) (hi := flank b + b) (t := t₁) (a := a)
      (fun j hj ha => ⟨hlower j (hl j hj).1 ha, (hbefore j (hl j hj).1 (hl j hj).2).trans huHi⟩)
      (fun j hj k hk hn => (hpair j k (hl j hj).1 (hl k hk).1 hn).1)
    omega
  have hright : right.sum a ≤ b := by
    have h := capacity (idx := right) (lo := lag b + block b) (hi := flank b + lag b)
      (t := t₂) (a := a)
      (fun j hj ha => ⟨hafter j (hr j hj).1 (hr j hj).2, hupper j (hr j hj).1 ha⟩)
      (fun j hj k hk hn => (hpair j k (hr j hj).1 (hr k hk).1 hn).2)
    simp only [flank, lag, block] at h
    omega
  have hall : all.sum a = as.sum := by
    change (Finset.range as.length).sum a = as.sum
    rw [← List.toFinset_range, List.sum_toFinset a List.nodup_range]
    exact congrArg List.sum (map_range_getD as)
  have htotal : left.sum a + right.sum a = 2 * b := by
    rw [Finset.sum_filter_add_sum_filter_not all before a, hall, hsum]
  let picked := (List.range as.length).filter (fun j => decide (before j))
  have hset : picked.toFinset = left := by
    ext j
    simp [picked, left, all]
  have hsub := (List.filter_sublist (p := fun j => decide (before j))
    (l := List.range as.length)).map a
  rw [map_range_getD] at hsub
  refine ⟨picked.map a, hsub, ?_⟩
  rw [← List.sum_toFinset a (List.nodup_range.filter _), hset]
  omega

private theorem place {s as : List ℕ} (hs : s.Sublist as) {l r b d : ℕ}
    (hr : b ≤ r) (hl : l + s.sum ≤ b) (hd : r + (as.sum - s.sum) ≤ d) :
    ∃ t : List ℕ, t.length = as.length ∧
      (∀ j < as.length, (l ≤ t.getD j 0 ∧ t.getD j 0 + as.getD j 0 ≤ b) ∨
        (r ≤ t.getD j 0 ∧ t.getD j 0 + as.getD j 0 ≤ d)) ∧
      ∀ j < as.length, ∀ k < as.length, j < k →
        t.getD j 0 + as.getD j 0 ≤ t.getD k 0 ∨
          t.getD k 0 + as.getD k 0 ≤ t.getD j 0 := by
  induction hs generalizing l r with
  | slnil => exact ⟨[], rfl, by simp, by simp⟩
  | @cons s as a hs ih =>
    have hsmall := hs.sum_le_sum (fun _ _ => Nat.zero_le _)
    simp only [List.sum_cons] at hd
    obtain ⟨t, ht, hwin, hpair⟩ := ih (l := l) (r := r + a) (by omega) hl (by omega)
    refine ⟨r :: t, by simp [ht], ?_, ?_⟩
    · rintro (_ | j) hj
      · exact Or.inr ⟨le_rfl, by simpa using (show r + a ≤ d by omega)⟩
      · simp only [List.getD_cons_succ]
        rcases hwin j (by simpa using hj) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h.2⟩
    · rintro (_ | j) hj (_ | k) hk hjk
      · omega
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rcases hwin k (by simpa using hk) with h | h
        · exact Or.inr (h.2.trans hr)
        · exact Or.inl h.1
      · omega
      · simpa only [List.getD_cons_succ] using
          hpair j (by simpa using hj) k (by simpa using hk) (by omega)
  | @cons_cons s as a hs ih =>
    simp only [List.sum_cons] at hl hd
    obtain ⟨t, ht, hwin, hpair⟩ := ih (l := l + a) (r := r) hr (by omega) (by omega)
    refine ⟨l :: t, by simp [ht], ?_, ?_⟩
    · rintro (_ | j) hj
      · exact Or.inl ⟨le_rfl, by simpa using (show l + a ≤ b by omega)⟩
      · simp only [List.getD_cons_succ]
        rcases hwin j (by simpa using hj) with h | h
        · exact Or.inl ⟨by omega, h.2⟩
        · exact Or.inr h
    · rintro (_ | j) hj (_ | k) hk hjk
      · omega
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rcases hwin k (by simpa using hk) with h | h
        · exact Or.inl h.1
        · exact Or.inl (by omega)
      · omega
      · simpa only [List.getD_cons_succ] using
          hpair j (by simpa using hj) k (by simpa using hk) (by omega)

private theorem instanceOf_forward {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (h : ∃ s : List ℕ, s.Sublist as ∧ s.sum = b) :
    TwoMachineFlowShopTwoDelayValuesFeasible (instanceOf as b) := by
  obtain ⟨s, hs, hb⟩ := h
  obtain ⟨t, _, hwin, hpair⟩ := place hs (l := 0) (r := b + block b)
    (b := b) (d := 2 * b + block b) (by omega) (by omega) (by omega)
  let σ₁ : ℕ → ℕ
    | 0 => 0
    | 1 => flank b + b
    | 2 => 0
    | j + 3 => flank b + t.getD j 0
  let σ₂ : ℕ → ℕ
    | 0 => flank b + lag b
    | 1 => bound b
    | 2 => lag b
    | j + 3 => flank b + t.getD j 0 + 2 * b
  have hlen : (instanceOf as b).2.2.1.length = as.length + 3 := by simp [instanceOf]
  refine ⟨σ₁, σ₂, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _ | _ | j) hj
    · change flank b + lag b + flank b ≤ bound b
      simp [flank, lag, bound]; omega
    · exact Nat.le_refl _
    · change lag b + block b ≤ bound b
      simp [lag, block, bound]; omega
    · rw [job_getD as b (show j < as.length by omega)]
      change flank b + t.getD j 0 + 2 * b + as.getD j 0 ≤ bound b
      rcases hwin j (by omega) with h | h <;> simp only [flank, block, bound] at * <;> omega
  · suffices ∀ j < (instanceOf as b).2.2.1.length, ∀ k < (instanceOf as b).2.2.1.length,
        j < k → σ₁ j + ((instanceOf as b).2.2.1.getD j (0, 0, 0)).1 ≤ σ₁ k ∨
          σ₁ k + ((instanceOf as b).2.2.1.getD k (0, 0, 0)).1 ≤ σ₁ j by
      intro j hj k hk hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact this j hj k hk h
      · exact (this k hk j hj h).symm
    rintro (_ | _ | _ | j) hj (_ | _ | _ | k) hk hjk
    all_goals try omega
    all_goals try rw [job_getD as b (show k < as.length by omega)]
    all_goals try rw [job_getD as b (show j < as.length by omega)]
    all_goals simp only [σ₁, instanceOf, List.getD_cons_zero, List.getD_cons_succ]
    · omega
    · omega
    · omega
    · omega
    · rcases hwin k (by omega) with h | h <;> omega
    · omega
    · rcases hpair j (by omega) k (by omega) (by omega) with h | h <;> omega
  · suffices ∀ j < (instanceOf as b).2.2.1.length, ∀ k < (instanceOf as b).2.2.1.length,
        j < k → σ₂ j + ((instanceOf as b).2.2.1.getD j (0, 0, 0)).2.1 ≤ σ₂ k ∨
          σ₂ k + ((instanceOf as b).2.2.1.getD k (0, 0, 0)).2.1 ≤ σ₂ j by
      intro j hj k hk hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact this j hj k hk h
      · exact (this k hk j hj h).symm
    rintro (_ | _ | _ | j) hj (_ | _ | _ | k) hk hjk
    all_goals try omega
    all_goals try rw [job_getD as b (show k < as.length by omega)]
    all_goals try rw [job_getD as b (show j < as.length by omega)]
    all_goals simp only [σ₂, instanceOf, List.getD_cons_zero, List.getD_cons_succ]
    · simp only [flank, lag, bound]; omega
    · simp only [flank, lag, block]; omega
    · rcases hwin k (by omega) with h | h <;> simp only [flank, lag, block] at * <;> omega
    · simp only [lag, block, bound]; omega
    · rcases hwin k (by omega) with h | h <;> simp only [flank, block, bound] at * <;> omega
    · rcases hwin k (by omega) with h | h <;> simp only [flank, lag, block] at * <;> omega
    · rcases hpair j (by omega) k (by omega) (by omega) with h | h <;> omega
  · rintro (_ | _ | _ | j) hj
    · change 0 + flank b + lag b ≤ flank b + lag b
      omega
    · change flank b + b + block b + lag b ≤ bound b
      simp only [flank, block, lag, bound]; omega
    · change 0 + 0 + lag b ≤ lag b
      omega
    · rw [job_getD as b (show j < as.length by omega)]
      change flank b + t.getD j 0 + as.getD j 0 + 0 ≤ flank b + t.getD j 0 + 2 * b
      have hj' : j < as.length := by omega
      have hm : as.getD j 0 ∈ as := by
        rw [List.getD_eq_getElem _ _ hj']
        exact List.getElem_mem hj'
      have hs' := (List.singleton_sublist.mpr hm).sum_le_sum (fun _ _ => Nat.zero_le _)
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs'
      omega

-- Each digit emits the low bit of the new total and passes the quotient to the next digit.
private def affineStep (m c : ℕ) (q : Fin (m + c + 1)) (x : Bool) :
    Fin (m + c + 1) × List Bool :=
  let z := q.val + if x then m else 0
  (⟨z / 2, by have := q.isLt; dsimp [z]; cases x <;> simp <;> omega⟩,
    [decide (z % 2 = 1)])

private def affine (m c : ℕ) : List Bool → List Bool :=
  scan (affineStep m c) (fun q => encodeNat q.val) ⟨c, by omega⟩

private theorem affine_encode {m c : ℕ} (hm : 0 < m) (n : ℕ) :
    affine m c (encodeNat n) = encodeNat (m * n + c) := by
  suffices ∀ (n : ℕ) (q : Fin (m + c + 1)),
      scan (affineStep m c) (fun q => encodeNat q.val) q (encodeNat n) =
        encodeNat (m * n + q.val) by
    exact this n ⟨c, by omega⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q
    by_cases hn : n = 0
    · subst n
      simp [show encodeNat 0 = [] from rfl, scan]
    have hn' : n / 2 < n := by omega
    have hpos : m * n + q.val ≠ 0 := by
      have := Nat.mul_pos hm (Nat.pos_of_ne_zero hn)
      omega
    let z := q.val + if n % 2 = 1 then m else 0
    have he : m * n + q.val = 2 * (m * (n / 2)) + z := by
      have hbit : m * (n % 2) = if n % 2 = 1 then m else 0 := by
        split
        · rename_i h
          simp [h]
        · rw [show n % 2 = 0 by omega]
          simp
      have heq := congrArg (m * ·) (Nat.mod_add_div n 2)
      rw [Nat.mul_add, hbit, Nat.mul_left_comm m 2] at heq
      dsimp [z]
      omega
    conv_lhs => rw [TM2Recursive.encodeNat_eq_cons hn]
    rw [TM2Recursive.encodeNat_eq_cons hpos]
    simp only [scan, affineStep, List.singleton_append, decide_eq_true_eq]
    change decide (z % 2 = 1) :: _ = _
    rw [ih _ hn']
    change decide (z % 2 = 1) :: encodeNat (m * (n / 2) + z / 2) = _
    have hlow : (2 * (m * (n / 2)) + z) % 2 = z % 2 := by omega
    have hhigh : (2 * (m * (n / 2)) + z) / 2 = m * (n / 2) + z / 2 := by omega
    rw [he, hlow, hhigh]

private def item (p : List Bool) : List Bool :=
  delimit (delimit p ++ delimit p)

private theorem polyId : IsPolyTime (id : List Bool → List Bool) := by
  let copy := scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
  have hcopy : copy = id := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => exact congrArg (b :: ·) ih
  rw [← hcopy]
  exact polyScan _ _ _

private theorem polyItem : IsPolyTime item :=
  (polyPack (f := id) (g := delimit) polyId polyDelimit).comp polyDelimit

-- Two nested frames reserve enough input space for the two copies of each weight.
private def initial (xs : List Bool) : List Bool :=
  delimit (delimit (delimit xs))

private def step (s : List Bool) : List Bool :=
  let xs := firstFrame (firstFrame (firstFrame s))
  if xs.isEmpty then s
  else initial (afterFrame xs) ++ (afterFrame s ++ item (firstFrame xs))

private theorem polyInitial : IsPolyTime initial :=
  (polyDelimit.comp polyDelimit).comp polyDelimit

private theorem polyStep : IsPolyTime step := by
  have hx := (polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame
  exact polyIte (hx.comp polyIsEmpty) polyId
    (polyAppend ((hx.comp polyAfterFrame).comp polyInitial)
      (polyAppend polyAfterFrame ((hx.comp polyFirstFrame).comp polyItem)))

private theorem length_step (s : List Bool) : (step s).length ≤ s.length + 12 := by
  have h₁ := length_frames s
  have h₂ := length_frames (firstFrame s)
  have h₃ := length_frames (firstFrame (firstFrame s))
  have h₄ := length_frames (firstFrame (firstFrame (firstFrame s)))
  simp only [step]
  split
  · omega
  · simp only [initial, item, List.length_append, length_delimit]
    omega

private theorem firstFrame_single (x : List Bool) : firstFrame (delimit x) = x := by
  simpa using firstFrame_delimit x []

private theorem step_cons (p xs acc : List Bool) :
    step (initial (delimit p ++ xs) ++ acc) = initial xs ++ (acc ++ item p) := by
  have hp : (delimit p ++ xs).isEmpty = false := by cases p <;> rfl
  simp [step, initial, firstFrame_single, hp]

private theorem step_nil (acc : List Bool) : step (initial [] ++ acc) = initial [] ++ acc := by
  simp [step, initial, firstFrame_single]

private theorem iterate_step (ps : List (List Bool)) (acc : List Bool) (n : ℕ)
    (hn : ps.length ≤ n) :
    step^[n] (initial (ps.flatMap delimit) ++ acc) =
      initial [] ++ (acc ++ ps.flatMap item) := by
  induction n generalizing ps acc with
  | zero =>
    cases ps with
    | nil => simp
    | cons p ps => simp at hn
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases ps with
    | nil =>
      simp only [List.flatMap_nil, step_nil]
      simpa using ih [] acc (by simp)
    | cons p ps =>
      simp only [List.flatMap_cons, step_cons]
      rw [ih ps (acc ++ item p) (by simpa using hn), List.append_assoc]

private def emitItems (xs : List Bool) : List Bool :=
  afterFrame (step^[(bitEncode (initial xs)).length + 1] (initial xs))

private theorem polyEmitItems : IsPolyTime emitItems := by
  have h := IsPolyTime.iterate polyStep 36 (fun s => by
    simp only [length_bitEncode_bits]
    have := length_step s
    omega)
  exact (polyInitial.comp h).comp polyAfterFrame

private theorem emitItems_frames (ps : List (List Bool)) :
    emitItems (ps.flatMap delimit) = ps.flatMap item := by
  have hlen : ps.length ≤ (ps.flatMap delimit).length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.length_append, length_delimit, List.length_cons]
      omega
  have h := iterate_step ps [] ((bitEncode (initial (ps.flatMap delimit))).length + 1)
    (by simp only [length_bitEncode_bits, initial, length_delimit]; omega)
  simp only [List.append_nil, List.nil_append] at h
  unfold emitItems
  rw [h]
  exact afterFrame_delimit _ _

private theorem bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (as : List α) :
    bitEncode (a :: as) = delimit (bitEncode a) ++ bitEncode as := rfl

private theorem emitItems_encode (as : List ℕ) :
    emitItems (as.flatMap fun a => delimit (encodeNat a)) =
      bitEncode (as.map fun a => (a, a, (0 : ℕ))) := by
  rw [show (as.flatMap fun a => delimit (encodeNat a)) = (as.map encodeNat).flatMap delimit by
    simp [List.flatMap_map], emitItems_frames]
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.flatMap_cons, ih, bitEncode_cons]
    change item (encodeNat a) ++ _ =
      delimit (delimit (encodeNat a) ++ (delimit (encodeNat a) ++ [])) ++ _
    simp only [item, List.append_nil]

private def assemble (p r : List Bool) : List Bool :=
  let l := affine 4 1 p
  let f := affine 5 1 p
  let d := affine 8 1 p
  let k := affine 18 3 p
  let main := delimit (delimit f ++ (delimit f ++ d))
  let left := delimit (delimit l ++ (delimit [] ++ d))
  let right := delimit (delimit [] ++ (delimit l ++ d))
  delimit [] ++ (delimit d ++ (delimit (main ++ (left ++ (right ++ emitItems r))) ++ k))

private theorem polyAssemble :
    IsPolyTime (fun x => assemble (firstFrame x) (afterFrame x)) := by
  have ha (m c : ℕ) : IsPolyTime (fun x => affine m c (firstFrame x)) :=
    polyFirstFrame.comp (polyScan _ _ _)
  have hl := ha 4 1
  have hf := ha 5 1
  have hd := ha 8 1
  have hk := ha 18 3
  have hzero := polyConst ([] : List Bool)
  have hm := (polyPack hf (polyPack hf hd)).comp polyDelimit
  have hu := (polyPack hl (polyPack hzero hd)).comp polyDelimit
  have hv := (polyPack hzero (polyPack hl hd)).comp polyDelimit
  have hi := polyAfterFrame.comp polyEmitItems
  exact polyPack hzero (polyPack hd
    (polyPack (polyAppend hm (polyAppend hu (polyAppend hv hi))) hk))

private theorem assemble_encode (as : List ℕ) (b : ℕ) :
    assemble (encodeNat b) (as.flatMap fun a => delimit (encodeNat a)) =
      bitEncode (instanceOf as b) := by
  rw [assemble, affine_encode (by decide), affine_encode (by decide),
    affine_encode (by decide), affine_encode (by decide), emitItems_encode]
  change _ = delimit [] ++ (delimit (encodeNat (lag b)) ++
    (delimit (bitEncode ((flank b, flank b, lag b) :: (block b, 0, lag b) ::
      (0, block b, lag b) :: as.map (fun a => (a, a, 0)))) ++ encodeNat (bound b)))
  rw [bitEncode_cons, bitEncode_cons, bitEncode_cons]
  rfl

private def convertInput (x : List Bool) : List Bool :=
  if (afterFrame x).isEmpty && !(firstFrame x).isEmpty then []
  else assemble (firstFrame x) (afterFrame x)

private theorem polyConvertInput : IsPolyTime convertInput := by
  exact polyIte
    (ComplexityTheory.IsPolyTime.combine Bool.and (polyAfterFrame.comp polyIsEmpty)
      (polyNotB (polyFirstFrame.comp polyIsEmpty)))
    (polyConst []) polyAssemble

private theorem convertInput_correct (x : List Bool) :
    Partition.partitionDec x =
      twoMachineFlowShopTwoDelayValuesDec (convertInput (Partition.reduceToSubsetSum x)) := by
  classical
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp only [Partition.partitionDec, Partition.reduceToSubsetSum, h]
    rfl
  | some as =>
    simp only [Partition.partitionDec, Partition.reduceToSubsetSum, h,
      Cslib.Complexity.Karp.encodeSS, convertInput, firstFrame_delimit, afterFrame_delimit]
    have hvalid : (((as.map (· * 2)).flatMap fun a => delimit (encodeNat a)).isEmpty &&
        !(encodeNat as.sum).isEmpty) = false := by
      cases as with
      | nil => rfl
      | cons a as =>
        cases ha : encodeNat (a * 2) <;> simp [ha, delimit]
    simp only [hvalid, Bool.false_eq_true, ite_false]
    rw [assemble_encode, twoMachineFlowShopTwoDelayValuesDec,
      bitDecode_bitEncode, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    rw [and_iff_right (wellFormed_instanceOf _ _), Partition.feasible_iff_doubled_sublist]
    have hsum : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    exact ⟨instanceOf_forward hsum, instanceOf_backward hsum⟩

end Helpers

/-- **SAT reduces to TWO-MACHINE FLOW SHOP WITH TWO DELAY VALUES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yu (1996), Chapter 2, Theorem 1; Brucker and Knust
(classification tables). -/
public theorem satDec_polyManyOneRed_twoMachineFlowShopTwoDelayValues :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineFlowShopTwoDelayValuesDec
    := by
  obtain ⟨reduce, htime, hcorrect⟩ :=
    Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  refine ⟨fun x => convertInput (Partition.reduceToSubsetSum (reduce x)), ?_, ?_⟩
  · exact (htime.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
      polyConvertInput
  · exact fun x => (hcorrect x).trans (convertInput_correct (reduce x))

end MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues
