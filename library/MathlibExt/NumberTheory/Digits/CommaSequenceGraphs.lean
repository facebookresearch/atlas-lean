/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CommaSequence
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Digits.CommaParent


/-!
# Infinite paths in the base-three comma-child graph

The residue-state table bounds paths that leave the continuing states. Parent recovery
reduces existence to the possible starting values below nine, and the same bound excludes
one child at each branch to prove uniqueness.

## References

* Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and David W. Wilson,
  *The Comma Sequence: A Simple Sequence with Bizarre Properties*, The Fibonacci Quarterly
  62 (2024), no. 3, Theorem 10.1 (`fq-2024-sloane05302024-thm-10.1`).
-/

namespace MetaMathlibExt

private def channel (d n : ℕ) : ℕ :=
  if d = 1 then (n + (if n % 3 = 0 then 0 else if n % 3 = 1 then 11 else 7)) % 12 / 3
  else (n + (if n % 3 = 0 then 0 else if n % 3 = 1 then 5 else 13)) % 15 / 3

private def stateRank (k d n : ℕ) : ℕ :=
  match k % 4, d, channel d n with
  | 0, 1, 0 => 14
  | 0, 1, 1 => 6
  | 0, 1, 2 => 2
  | 0, 1, 3 => 0
  | 0, 2, 0 => 5
  | 0, 2, 1 => 1
  | 0, 2, 2 => 0
  | 0, 2, 3 => 3
  | 0, 2, 4 => 13
  | 1, 1, 0 => 0
  | 1, 1, 1 => 2
  | 1, 1, 2 => 12
  | 1, 1, 3 => 4
  | 1, 2, 0 => 3
  | 1, 2, 1 => 0
  | 1, 2, 2 => 19
  | 1, 2, 3 => 1
  | 1, 2, 4 => 11
  | 2, 1, 0 => 0
  | 2, 1, 1 => 18
  | 2, 1, 2 => 10
  | 2, 1, 3 => 2
  | 2, 2, 0 => 5
  | 2, 2, 1 => 0
  | 2, 2, 2 => 17
  | 2, 2, 3 => 9
  | 2, 2, 4 => 1
  | 3, 1, 0 => 4
  | 3, 1, 1 => 0
  | 3, 1, 2 => 16
  | 3, 1, 3 => 8
  | 3, 2, 0 => 15
  | 3, 2, 1 => 7
  | 3, 2, 2 => 1
  | 3, 2, 3 => 3
  | 3, 2, 4 => 0
  | _, _, _ => 0

private theorem pow_mod_sixty (k : ℕ) (hk : 0 < k) :
    (k % 4 = 0 ∧ 3 ^ k % 60 = 21) ∨
    (k % 4 = 1 ∧ 3 ^ k % 60 = 3) ∨
    (k % 4 = 2 ∧ 3 ^ k % 60 = 9) ∨
    (k % 4 = 3 ∧ 3 ^ k % 60 = 27) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      norm_num
    · have hi := ih (by omega)
      rw [pow_succ, Nat.mul_mod]
      rcases hi with hi | hi | hi | hi <;> omega

private theorem channel_step (d n : ℕ) (hd : d = 1 ∨ d = 2) :
    channel d (n + 3 * (n % 3) + d) = channel d n := by
  rcases hd with rfl | rfl
  · have hb := Nat.mod_lt n (by decide : 0 < 12)
    interval_cases hr : n % 12
    all_goals have h3 : n % 3 = (n % 12) % 3 := by omega
    all_goals simp only [hr] at h3
    all_goals simp only [channel, h3, ↓reduceIte]
    all_goals have h3' : (n + 3 * (n % 3) + 1) % 3 = ((n % 3) + 1) % 3 := by omega
    all_goals simp only [h3, Nat.reduceMod] at h3'
    all_goals simp only [h3', ↓reduceIte]
    all_goals norm_num at h3 h3' ⊢
    all_goals omega
  · have hb := Nat.mod_lt n (by decide : 0 < 15)
    interval_cases hr : n % 15
    all_goals have h3 : n % 3 = (n % 15) % 3 := by omega
    all_goals simp only [hr] at h3
    all_goals simp only [channel, h3, ↓reduceIte, Nat.reduceEqDiff]
    all_goals have h3' : (n + 3 * (n % 3) + 2) % 3 = ((n % 3) + 2) % 3 := by omega
    all_goals simp only [h3, Nat.reduceMod] at h3'
    all_goals simp only [h3', ↓reduceIte]
    all_goals norm_num at h3 h3' ⊢
    all_goals omega

private theorem rank_step_same (k d n : ℕ) (hd : d = 1 ∨ d = 2) :
    stateRank k d (n + 3 * (n % 3) + d) = stateRank k d n := by
  unfold stateRank
  rw [channel_step d n hd]

private def powerResidue (k : ℕ) : ℕ :=
  match k % 4 with | 0 => 21 | 1 => 3 | 2 => 9 | _ => 27

private theorem pow_mod_sixty_eq (k : ℕ) (hk : 0 < k) : 3 ^ k % 60 = powerResidue k := by
  rcases pow_mod_sixty k hk with h | h | h | h <;> simp [powerResidue, h.1, h.2]

private theorem rank_cross_one_table : ∀ j : Fin 4, ∀ t : Fin 9,
    let n := 2 * powerResidue j.val + 60 - t.val
    let m := n + 3 * (n % 3) + 2
    0 < t.val → t.val ≤ 3 * (n % 3) + 2 → 0 < stateRank j.val 1 n →
      0 < stateRank j.val 2 m ∧ stateRank j.val 2 m + 1 ≤ stateRank j.val 1 n := by
  decide

private theorem rank_cross_two_table : ∀ j : Fin 4, ∀ t : Fin 9,
    let n := 3 * powerResidue j.val + 60 - t.val
    let m := n + 3 * (n % 3) + 1
    0 < t.val → t.val ≤ 3 * (n % 3) + 1 → 0 < stateRank j.val 2 n →
      0 < stateRank (j.val + 1) 1 m ∧ stateRank (j.val + 1) 1 m + 1 ≤ stateRank j.val 2 n := by
  decide

private theorem channel_congr (d n m : ℕ) (h : n % 60 = m % 60) :
    channel d n = channel d m := by
  have h3 : n % 3 = m % 3 := by omega
  unfold channel
  rw [h3]
  split_ifs <;> omega

private theorem rank_congr (k l d n m : ℕ) (hk : k % 4 = l % 4)
    (hn : n % 60 = m % 60) : stateRank k d n = stateRank l d m := by
  unfold stateRank
  rw [hk, channel_congr d n m hn]

private theorem rank_cross_one (k P n : ℕ) (hk : 0 < k) (hP : P = 3 ^ k)
    (hn : n < 2 * P) (hm : 2 * P ≤ n + 3 * (n % 3) + 2)
    (hr : 0 < stateRank k 1 n) :
    0 < stateRank k 2 (n + 3 * (n % 3) + 2) ∧
      stateRank k 2 (n + 3 * (n % 3) + 2) + 1 ≤ stateRank k 1 n := by
  have hp := pow_mod_sixty_eq k hk
  rw [← hP] at hp
  have h3b := Nat.mod_lt n (by decide : 0 < 3)
  let t := 2 * P - n
  have ht : 0 < t ∧ t < 9 := by dsimp [t]; omega
  let N := 2 * powerResidue k + 60 - t
  have hpr : 3 ≤ powerResidue k ∧ powerResidue k < 60 := by
    have hb := Nat.mod_lt k (by decide : 0 < 4)
    interval_cases hkm : k % 4 <;> simp [powerResidue, hkm]
  have hres : n % 60 = N % 60 := by dsimp [N, t]; omega
  have hN3 : n % 3 = N % 3 := by omega
  have hnew : (n + 3 * (n % 3) + 2) % 60 = (N + 3 * (N % 3) + 2) % 60 := by
    omega
  have htstep : t ≤ 3 * (N % 3) + 2 := by dsimp [t]; rw [← hN3]; omega
  have hs := rank_congr k (k % 4) 1 n N (by omega) hres
  have hs' := rank_congr k (k % 4) 2 (n + 3 * (n % 3) + 2)
    (N + 3 * (N % 3) + 2) (by omega) hnew
  rw [hs, hs']
  have hpow : powerResidue (k % 4) = powerResidue k := by simp [powerResidue]
  have he := rank_cross_one_table ⟨k % 4, Nat.mod_lt k (by decide)⟩ ⟨t, ht.2⟩
  simp only [hpow] at he
  exact he ht.1 htstep (hs ▸ hr)

private theorem rank_cross_two (k P n : ℕ) (hk : 0 < k) (hP : P = 3 ^ k)
    (hn : n < 3 * P) (hm : 3 * P ≤ n + 3 * (n % 3) + 1)
    (hr : 0 < stateRank k 2 n) :
    0 < stateRank (k + 1) 1 (n + 3 * (n % 3) + 1) ∧
      stateRank (k + 1) 1 (n + 3 * (n % 3) + 1) + 1 ≤ stateRank k 2 n := by
  have hp := pow_mod_sixty_eq k hk
  rw [← hP] at hp
  have h3b := Nat.mod_lt n (by decide : 0 < 3)
  let t := 3 * P - n
  have ht : 0 < t ∧ t < 9 := by dsimp [t]; omega
  let N := 3 * powerResidue k + 60 - t
  have hpr : 3 ≤ powerResidue k ∧ powerResidue k < 60 := by
    have hb := Nat.mod_lt k (by decide : 0 < 4)
    interval_cases hkm : k % 4 <;> simp [powerResidue, hkm]
  have hres : n % 60 = N % 60 := by dsimp [N, t]; omega
  have hN3 : n % 3 = N % 3 := by omega
  have hnew : (n + 3 * (n % 3) + 1) % 60 = (N + 3 * (N % 3) + 1) % 60 := by
    omega
  have htstep : t ≤ 3 * (N % 3) + 1 := by dsimp [t]; rw [← hN3]; omega
  have hs := rank_congr k (k % 4) 2 n N (by omega) hres
  have hs' := rank_congr (k + 1) (k % 4 + 1) 1 (n + 3 * (n % 3) + 1)
    (N + 3 * (N % 3) + 1) (by omega) hnew
  rw [hs, hs']
  have hpow : powerResidue (k % 4) = powerResidue k := by simp [powerResidue]
  have he := rank_cross_two_table ⟨k % 4, Nat.mod_lt k (by decide)⟩ ⟨t, ht.2⟩
  simp only [hpow] at he
  exact he ht.1 htstep (hs ▸ hr)

private def rankAt (k d n : ℕ) : ℕ :=
  if k % 4 = 2 ∧ n + 1 = 2 * 3 ^ k then 6 else stateRank k d n

private theorem special_rank_zero (k n : ℕ) (hk : 0 < k) (hkm : k % 4 = 2)
    (hn : n + 1 = 2 * 3 ^ k) : stateRank k 1 n = 0 := by
  have hp := pow_mod_sixty k hk
  have hpm : 3 ^ k % 60 = 9 := by rcases hp with h | h | h | h <;> omega
  have hn3 : n % 3 = 2 := by omega
  have hc : channel 1 n = 0 := by norm_num [channel, hn3]; omega
  simp [stateRank, hkm, hc]

private theorem candidate_regions (k d n : ℕ) (hk : 2 ≤ k)
    (hd : d = 1 ∨ d = 2) (hnlo : d * 3 ^ k ≤ n) (hnhi : n < (d + 1) * 3 ^ k)
    (y : Fin 3) (hy : IsCommaCandidate 3 n y) :
    let m := n + 3 * (n % 3) + y.val
    (y.val = d ∧ m < (d + 1) * 3 ^ k ∧ Nat.log 3 m = k ∧ commaMsd 3 m = d) ∨
    (d = 1 ∧ y.val = 2 ∧ 2 * 3 ^ k ≤ m ∧ Nat.log 3 m = k ∧ commaMsd 3 m = 2) ∨
    (d = 2 ∧ y.val = 1 ∧ 3 * 3 ^ k ≤ m ∧ Nat.log 3 m = k + 1 ∧ commaMsd 3 m = 1) := by
  let P := 3 ^ k
  let m := n + 3 * (n % 3) + y.val
  have hP : 9 ≤ P := Nat.pow_le_pow_right (n := 3) (i := 2) (by decide) hk
  have hm : n ≤ m ∧ m ≤ n + 8 := by
    have hyb := y.isLt
    have hrb := Nat.mod_lt n (by decide : 0 < 3)
    dsimp [m]
    omega
  have hn : P ≤ n ∧ n < 3 * P := by
    dsimp [P]
    rcases hd with rfl | rfl <;> omega
  have hymsd : commaMsd 3 m = y.val := hy.2
  have hmhi : m < 6 * P := by omega
  by_cases hml : m < 3 * P
  · have hlog : Nat.log 3 m = k := Nat.log_eq_of_pow_le_of_lt_pow (by omega)
      (by simpa [P, pow_succ'] using hml)
    by_cases hmd : m < 2 * P
    · have hmsd : commaMsd 3 m = 1 := commaMsd_eq_of_pow_bounds (k := k) (by omega)
        (by simpa [P, pow_succ'] using hml) (by simp; omega) (by simpa [P] using hmd)
      have hdy : d = 1 ∧ y.val = 1 := by rcases hd with rfl | rfl <;> omega
      exact Or.inl ⟨hdy.2.trans hdy.1.symm, by simpa [hdy.1, P] using hmd, hlog,
        hmsd.trans hdy.1.symm⟩
    · have hmsd : commaMsd 3 m = 2 := commaMsd_eq_of_pow_bounds (k := k) (by omega)
        (by simpa [P, pow_succ'] using hml) (by change 2 * P ≤ m; omega) (by simpa [P] using hml)
      have hy2 : y.val = 2 := by omega
      rcases hd with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, hy2, by omega, hlog, hmsd⟩)
      · exact Or.inl ⟨hy2, by simpa [P] using hml, hlog, hmsd⟩
  · have hlog : Nat.log 3 m = k + 1 := Nat.log_eq_of_pow_le_of_lt_pow
      (by simpa [P, pow_succ'] using (by omega : 3 * P ≤ m))
      (by simp [pow_succ']; dsimp [P] at *; omega)
    have hmsd : commaMsd 3 m = 1 := commaMsd_eq_of_pow_bounds (k := k + 1)
      (by simpa [P, pow_succ'] using (by omega : 3 * P ≤ m))
      (by simp [pow_succ']; dsimp [P] at *; omega)
      (by simpa [P, pow_succ'] using (by omega : 3 * P ≤ m))
      (by rw [pow_succ']; dsimp [P] at hmhi; omega)
    have hdy : d = 2 ∧ y.val = 1 := by rcases hd with rfl | rfl <;> omega
    exact Or.inr (Or.inr ⟨hdy.1, hdy.2, by dsimp [P] at hml; omega, hlog, hmsd⟩)

private theorem bad_step_large (k d n : ℕ) (hk : 2 ≤ k)
    (hd : d = 1 ∨ d = 2) (hnlo : d * 3 ^ k ≤ n) (hnhi : n < (d + 1) * 3 ^ k)
    (y : Fin 3) (hy : IsCommaCandidate 3 n y) (hr : 0 < rankAt k d n) :
    let m := n + 3 * (n % 3) + y.val
    0 < rankAt (Nat.log 3 m) (commaMsd 3 m) m ∧
      2 * Nat.log 3 m + (commaMsd 3 m - 1) + rankAt (Nat.log 3 m) (commaMsd 3 m) m ≤
        2 * k + (d - 1) + rankAt k d n := by
  let P := 3 ^ k
  let m := n + 3 * (n % 3) + y.val
  have hP : 9 ≤ P := Nat.pow_le_pow_right (n := 3) (i := 2) (by decide) hk
  have hpmod := pow_mod_sixty k (by omega)
  have hP3 : P % 3 = 0 := by dsimp [P]; rcases hpmod with h | h | h | h <;> omega
  have hm : n ≤ m ∧ m ≤ n + 8 := by
    have hyb := y.isLt
    have hrb := Nat.mod_lt n (by decide : 0 < 3)
    dsimp [m]
    omega
  rcases candidate_regions k d n hk hd hnlo hnhi y hy with h | h | h
  · obtain ⟨hyval, hmhi, hlog, hmsd⟩ := h
    dsimp only
    rw [hlog, hmsd]
    change 0 < rankAt k d m ∧ 2 * k + (d - 1) + rankAt k d m ≤ 2 * k + (d - 1) + rankAt k d n
    have hs : stateRank k d m = stateRank k d n := by
      simpa [m, hyval] using rank_step_same k d n hd
    have hnnormal : ¬ (k % 4 = 2 ∧ n + 1 = 2 * 3 ^ k) := by
      rintro ⟨hkm, hspecial⟩
      have hn3 : n % 3 = 2 := by dsimp [P] at hP3; omega
      rcases hd with rfl | rfl
      · dsimp [m] at hmhi
        omega
      · omega
    have hnrank : 0 < stateRank k d n := by simpa [rankAt, hnnormal] using hr
    have hmnormal : ¬ (k % 4 = 2 ∧ m + 1 = 2 * 3 ^ k) := by
      rintro ⟨hkm, hspecial⟩
      rcases hd with rfl | rfl
      · have hz := special_rank_zero k m (by omega) hkm hspecial
        omega
      · dsimp [m] at hspecial
        omega
    simp only [rankAt, hnnormal, hmnormal, ↓reduceIte, hs]
    exact ⟨hnrank, le_rfl⟩
  · obtain ⟨rfl, hyval, hmlo, hlog, hmsd⟩ := h
    dsimp only
    rw [hlog, hmsd]
    change 0 < rankAt k 2 m ∧ 2 * k + (2 - 1) + rankAt k 2 m ≤ 2 * k + (1 - 1) + rankAt k 1 n
    have hmnormal : ¬ (k % 4 = 2 ∧ m + 1 = 2 * 3 ^ k) := by omega
    by_cases hnnormal : k % 4 = 2 ∧ n + 1 = 2 * 3 ^ k
    · have hn3 : n % 3 = 2 := by dsimp [P] at hP3; omega
      have hpm : 3 ^ k % 60 = 9 := by rcases hpmod with h | h | h | h <;> omega
      have hm3 : m % 3 = 1 := by dsimp [m]; omega
      have hc : channel 2 m = 0 := by norm_num [channel, hm3]; dsimp [m]; omega
      have hmrank : stateRank k 2 m = 5 := by simp [stateRank, hnnormal.1, hc]
      simp only [rankAt, ite_eq_left hnnormal, ite_eq_right hmnormal, hmrank]
      omega
    · have hnrank : 0 < stateRank k 1 n := by simpa [rankAt, hnnormal] using hr
      have hc : 0 < stateRank k 2 m ∧ stateRank k 2 m + 1 ≤ stateRank k 1 n := by
        simpa only [m, hyval] using rank_cross_one k P n (by omega) rfl (by dsimp [P]; omega)
          (by simpa only [hyval] using hmlo) hnrank
      simp only [rankAt, hnnormal, hmnormal, ↓reduceIte]
      omega
  · obtain ⟨rfl, hyval, hmlo, hlog, hmsd⟩ := h
    dsimp only
    rw [hlog, hmsd]
    change 0 < rankAt (k + 1) 1 m ∧
      2 * (k + 1) + (1 - 1) + rankAt (k + 1) 1 m ≤ 2 * k + (2 - 1) + rankAt k 2 n
    have hnnormal : ¬ (k % 4 = 2 ∧ n + 1 = 2 * 3 ^ k) := by omega
    have hmnormal : ¬ ((k + 1) % 4 = 2 ∧ m + 1 = 2 * 3 ^ (k + 1)) := by
      rw [pow_succ']
      dsimp [P] at hP
      omega
    have hnrank : 0 < stateRank k 2 n := by simpa [rankAt, hnnormal] using hr
    have hc : 0 < stateRank (k + 1) 1 m ∧ stateRank (k + 1) 1 m + 1 ≤ stateRank k 2 n := by
      simpa only [m, hyval] using rank_cross_two k P n (by omega) rfl (by dsimp [P]; omega)
        (by simpa only [hyval] using hmlo) hnrank
    simp only [rankAt, hnnormal, hmnormal, ↓reduceIte]
    omega

private def rank (n : ℕ) : ℕ := rankAt (Nat.log 3 n) (commaMsd 3 n) n

private def potential (n : ℕ) : ℕ := 2 * Nat.log 3 n + (commaMsd 3 n - 1) + rank n

private def Edge (n m : ℕ) : Prop :=
  ∃ y : Fin 3, IsCommaCandidate 3 n y ∧ m = n + 3 * (n % 3) + y.val

private def Path (n : ℕ) (a : ℕ → ℕ) : Prop := a 0 = n ∧ ∀ i, Edge (a i) (a (i + 1))

private theorem edge_strict (n m : ℕ) (h : Edge n m) : n < m := by
  obtain ⟨y, hy, rfl⟩ := h
  have hypos : 0 < y.val := hy.2 ▸ Nat.div_pos
    (Nat.pow_log_le_self 3 hy.1.ne') (Nat.pow_pos (by decide))
  omega

private theorem bad_step_small : ∀ n : Fin 9, ∀ y : Fin 3,
    3 ≤ n.val → IsCommaCandidate 3 n.val y → 0 < rank n.val →
      0 < rank (n.val + 3 * (n.val % 3) + y.val) ∧
        potential (n.val + 3 * (n.val % 3) + y.val) ≤ potential n.val := by
  unfold IsCommaCandidate
  decide

private theorem bad_step (n m : ℕ) (hn : 3 ≤ n) (he : Edge n m) (hr : 0 < rank n) :
    0 < rank m ∧ potential m ≤ potential n := by
  obtain ⟨y, hy, rfl⟩ := he
  by_cases hsmall : n < 9
  · exact bad_step_small ⟨n, hsmall⟩ y hn hy hr
  let k := Nat.log 3 n
  let d := commaMsd 3 n
  let P := 3 ^ k
  have hk : 2 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega : 3 ^ 2 ≤ n)
  have hPpos : 0 < P := Nat.pow_pos (by decide)
  have hnlo : P ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hnhi : n < 3 * P := by
    simpa [P, k, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
  have hdlo : 1 ≤ d := Nat.div_pos hnlo hPpos
  have hdhi : d < 3 := (Nat.div_lt_iff_lt_mul hPpos).2 (by omega)
  have hd : d = 1 ∨ d = 2 := by omega
  have hdb := (Nat.div_eq_iff hPpos).mp (rfl : n / P = d)
  change d * P ≤ n ∧ n ≤ d * P + P - 1 at hdb
  have hdnhi : n < (d + 1) * P := by rw [Nat.succ_mul]; omega
  exact bad_step_large k d n hk hd hdb.1 hdnhi y hy hr

private theorem path_rank_zero (n : ℕ) (a : ℕ → ℕ) (hn : 3 ≤ n) (ha : Path n a) : rank n = 0 := by
  have hs : StrictMono a := strictMono_nat_of_lt_succ fun i => edge_strict _ _ (ha.2 i)
  have hg (i : ℕ) : i + n ≤ a i := by simpa [ha.1] using hs.add_le_nat i 0
  by_contra h
  have hstart : 0 < rank n := by omega
  have hb (i : ℕ) : 0 < rank (a i) ∧ potential (a i) ≤ potential n := by
    induction i with
    | zero => simpa [ha.1] using (And.intro hstart (le_refl (potential n)))
    | succ i ih =>
      have he := bad_step (a i) (a (i + 1)) (by have hi := hg i; omega) (ha.2 i) ih.1
      exact ⟨he.1, he.2.trans ih.2⟩
  let B := 3 ^ (potential n + 1)
  have hi := hb B
  have hlog : Nat.log 3 (a B) + 1 ≤ potential n + 1 := by
    change 0 < rank (a B) ∧
      2 * Nat.log 3 (a B) + (commaMsd 3 (a B) - 1) + rank (a B) ≤ potential n at hi
    omega
  have hpow := Nat.pow_le_pow_right (n := 3) (by decide) hlog
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (a B)
  have hbound : a B < B := lt_of_lt_of_le hlt hpow
  have hge := hg B
  omega

private theorem prepend_path (n m : ℕ) (a : ℕ → ℕ) (he : Edge n m) (ha : Path m a) :
    Path n (fun i => match i with | 0 => n | i + 1 => a i) := by
  refine ⟨rfl, ?_⟩
  intro i
  cases i with
  | zero => simpa [ha.1] using he
  | succ i => exact ha.2 i

private theorem small_infinite_start : ∀ n : Fin 9, ∀ a : ℕ → ℕ,
    0 < n.val → Path n.val a → n.val = 1 ∨ n.val = 5 := by
  intro n a hn ha
  by_cases h3 : 3 ≤ n.val
  · have hr := path_rank_zero n.val a h3 ha
    have hc : ∀ n : Fin 9, 3 ≤ n.val → rank n.val = 0 → n.val = 5 := by decide
    exact Or.inr (hc n h3 hr)
  have h12 : n.val = 1 ∨ n.val = 2 := by omega
  rcases h12 with h | h
  · exact Or.inl h
  · have he := ha.2 0
    have hc : ∀ m : ℕ, Edge 2 m → m = 9 := by
      intro m ⟨y, hy, hm⟩
      have hd : ∀ y : Fin 3, IsCommaCandidate 3 2 y → y.val = 1 := by
        unfold IsCommaCandidate
        decide
      have hy1 := hd y hy
      omega
    have hm : a 1 = 9 := hc _ (by simpa [ha.1, h] using he)
    have htail : Path 9 (fun i => a (i + 1)) := ⟨hm, fun i => ha.2 (i + 1)⟩
    have hr := path_rank_zero 9 _ (by decide) htail
    exact False.elim ((by decide : rank 9 ≠ 0) hr)

private theorem infinite_start_one (n : ℕ) (hn : 0 < n) (ha : ∃ a, Path n a) : ∃ a, Path 1 a := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨a, ha⟩ := ha
    by_cases hsmall : n < 9
    · rcases small_infinite_start ⟨n, hsmall⟩ a hn ha with h | h
      · exact ⟨a, h ▸ ha⟩
      · have he : Edge 1 5 := ⟨1, by unfold IsCommaCandidate; decide, by decide⟩
        exact ⟨_, prepend_path 1 5 a he (h ▸ ha)⟩
    · obtain ⟨p, hp, y, hy, he⟩ := exists_commaParent_of_sq_le 3 n (by decide) (by omega)
      have edge : Edge p n := ⟨y, hy, he⟩
      exact ih p (edge_strict p n edge) hp ⟨_, prepend_path p n a edge ha⟩

private theorem path_exists : ∃ a, Path 1 a := by
  obtain ⟨a, ha, he⟩ := exists_infinite_commaChild_path 3 (by decide)
  exact infinite_start_one (a 0) (ha 0) ⟨a, rfl, he⟩

private theorem branch_children_impossible (k d n : ℕ) (hk : 2 ≤ k)
    (hd : d = 1 ∨ d = 2) (hnlo : d * 3 ^ k ≤ n) (hnhi : n < (d + 1) * 3 ^ k)
    (hy : IsCommaCandidate 3 n (1 : Fin 3)) (hz : IsCommaCandidate 3 n (2 : Fin 3))
    (hr1 : rank (n + 3 * (n % 3) + 1) = 0)
    (hr2 : rank (n + 3 * (n % 3) + 2) = 0) : False := by
  let m1 := n + 3 * (n % 3) + 1
  let m2 := n + 3 * (n % 3) + 2
  have h1 := candidate_regions k d n hk hd hnlo hnhi 1 hy
  have h2 := candidate_regions k d n hk hd hnlo hnhi 2 hz
  norm_num at h1 h2
  have hd1 : d = 1 := by
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega
  norm_num [hd1] at h1 h2
  obtain ⟨hm1hi, hlog1, hmsd1⟩ := h1
  obtain ⟨hm2lo, hlog2, hmsd2⟩ := h2
  change Nat.log 3 m1 = k at hlog1
  change Nat.log 3 m2 = k at hlog2
  change commaMsd 3 m1 = 1 at hmsd1
  change commaMsd 3 m2 = 2 at hmsd2
  have hb1 : m1 + 1 = 2 * 3 ^ k := by dsimp [m1]; omega
  have hb2 : m2 = 2 * 3 ^ k := by dsimp [m2]; omega
  change rank m1 = 0 at hr1
  change rank m2 = 0 at hr2
  have hm13 : m1 % 3 = 2 := by
    have hp := pow_mod_sixty k (by omega)
    rcases hp with h | h | h | h <;> omega
  have hm23 : m2 % 3 = 0 := by
    have hp := pow_mod_sixty k (by omega)
    rcases hp with h | h | h | h <;> omega
  have hmc1 : channel 1 m1 = 0 := by
    have hp := pow_mod_sixty k (by omega)
    rcases hp with h | h | h | h <;> norm_num [channel, hm13] <;> omega
  rcases pow_mod_sixty k (by omega) with h | h | h | h
  · have hnormal : ¬ (k % 4 = 2 ∧ m1 + 1 = 2 * 3 ^ k) := by omega
    have hsr : stateRank k 1 m1 = 14 := by simp [stateRank, h.1, hmc1]
    simp [rank, hlog1, hmsd1, rankAt, hnormal, hsr] at hr1
  · have hnormal : ¬ (k % 4 = 2 ∧ m2 + 1 = 2 * 3 ^ k) := by omega
    have hmc2 : channel 2 m2 = 2 := by norm_num [channel, hm23]; omega
    have hsr : stateRank k 2 m2 = 19 := by simp [stateRank, h.1, hmc2]
    simp [rank, hlog2, hmsd2, rankAt, hnormal, hsr] at hr2
  · simp [rank, hlog1, rankAt, h.1, hb1] at hr1
  · have hnormal : ¬ (k % 4 = 2 ∧ m1 + 1 = 2 * 3 ^ k) := by omega
    have hsr : stateRank k 1 m1 = 4 := by simp [stateRank, h.1, hmc1]
    simp [rank, hlog1, hmsd1, rankAt, hnormal, hsr] at hr1

private theorem edge_rank_unique (n m q : ℕ) (hn : 9 ≤ n)
    (hm : Edge n m) (hq : Edge n q) (hrm : rank m = 0) (hrq : rank q = 0) : m = q := by
  let k := Nat.log 3 n
  let d := commaMsd 3 n
  let P := 3 ^ k
  have hk : 2 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hPpos : 0 < P := Nat.pow_pos (by decide)
  have hnlo : P ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hnhi : n < 3 * P := by
    simpa [P, k, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
  have hdlo : 1 ≤ d := Nat.div_pos hnlo hPpos
  have hdhi : d < 3 := (Nat.div_lt_iff_lt_mul hPpos).2 (by omega)
  have hd : d = 1 ∨ d = 2 := by omega
  have hdb := (Nat.div_eq_iff hPpos).mp (rfl : n / P = d)
  change d * P ≤ n ∧ n ≤ d * P + P - 1 at hdb
  have hdnhi : n < (d + 1) * P := by rw [Nat.succ_mul]; omega
  obtain ⟨y, hy, rfl⟩ := hm
  obtain ⟨z, hz, rfl⟩ := hq
  have hyp : 0 < y.val := hy.2 ▸ Nat.div_pos
    (Nat.pow_log_le_self 3 hy.1.ne') (Nat.pow_pos (by decide))
  have hzp : 0 < z.val := hz.2 ▸ Nat.div_pos
    (Nat.pow_log_le_self 3 hz.1.ne') (Nat.pow_pos (by decide))
  have hyb := y.isLt
  have hzb := z.isLt
  interval_cases hyv : y.val <;> interval_cases hzv : z.val
  · rfl
  · have hy' : y = 1 := Fin.ext hyv
    have hz' : z = 2 := Fin.ext hzv
    subst y z
    exact False.elim (branch_children_impossible k d n hk hd hdb.1 hdnhi hy hz hrm hrq)
  · have hy' : y = 2 := Fin.ext hyv
    have hz' : z = 1 := Fin.ext hzv
    subst y z
    exact False.elim (branch_children_impossible k d n hk hd hdb.1 hdnhi hz hy hrq hrm)
  · rfl

private theorem path_first (a : ℕ → ℕ) (ha : Path 1 a) : a 1 = 5 := by
  have hc : ∀ y : Fin 3, IsCommaCandidate 3 1 y → y.val = 1 ∨ y.val = 2 := by
    unfold IsCommaCandidate
    decide
  obtain ⟨y, hy, hm⟩ := ha.2 0
  rw [ha.1] at hy hm
  change a 1 = 1 + 3 * (1 % 3) + y.val at hm
  norm_num at hm
  rcases hc y hy with h | h
  · omega
  · have hm6 : a 1 = 6 := by omega
    have hr := path_rank_zero 6 (fun i => a (i + 1)) (by decide) ⟨hm6, fun i => ha.2 (i + 1)⟩
    exact False.elim ((by decide : rank 6 ≠ 0) hr)

private theorem path_unique (a b : ℕ → ℕ) (ha : Path 1 a) (hb : Path 1 b) : a = b := by
  have hsa : StrictMono a := strictMono_nat_of_lt_succ fun i => edge_strict _ _ (ha.2 i)
  have hsb : StrictMono b := strictMono_nat_of_lt_succ fun i => edge_strict _ _ (hb.2 i)
  funext i
  induction i with
  | zero => exact ha.1.trans hb.1.symm
  | succ i ih =>
    by_cases hi : i = 0
    · subst i
      exact (path_first a ha).trans (path_first b hb).symm
    have hna : 5 ≤ a i := (path_first a ha) ▸ hsa.monotone (by omega : 1 ≤ i)
    have hnb : 5 ≤ b i := ih ▸ hna
    by_cases hn : a i < 9
    · have ht : Path (a i) (fun j => a (j + i)) :=
        ⟨by simp, fun j => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha.2 (j + i)⟩
      have hn5 : a i = 5 := by
        have hs := small_infinite_start ⟨a i, hn⟩ (fun j => a (j + i))
          (lt_of_lt_of_le (by decide : 0 < 5) hna) ht
        change a i = 1 ∨ a i = 5 at hs
        rcases hs with h | h
        · omega
        · exact h
      have hc : ∀ y : Fin 3, IsCommaCandidate 3 5 y → y.val = 1 := by
        unfold IsCommaCandidate
        decide
      obtain ⟨y, hy, hm⟩ := ha.2 i
      obtain ⟨z, hz, hq⟩ := hb.2 i
      have hy1 := hc y (hn5 ▸ hy)
      have hz1 := hc z (by simpa [← ih, hn5] using hz)
      omega
    · have hma : rank (a (i + 1)) = 0 := path_rank_zero _ (fun j => a (j + (i + 1)))
        (by have h : a i ≤ a (i + 1) := hsa.monotone (Nat.le_succ i); omega)
        ⟨by simp, fun j => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha.2 (j + (i + 1))⟩
      have hmb : rank (b (i + 1)) = 0 := path_rank_zero _ (fun j => b (j + (i + 1)))
        (by have h : b i ≤ b (i + 1) := hsb.monotone (Nat.le_succ i); omega)
        ⟨by simp, fun j => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb.2 (j + (i + 1))⟩
      exact edge_rank_unique (a i) (a (i + 1)) (b (i + 1)) (by omega)
        (ha.2 i) (by simpa [ih] using hb.2 i) hma hmb

@[expose] public section

/-- **There is a unique infinite comma-child path from 1 in base 3.** There is exactly one
sequence $a_0, a_1, \dots$ of natural numbers with $a_0 = 1$ such that for every $i$ there is a
comma candidate digit $y$ of $a_i$ in base $3$ with $a_{i+1} = a_i + 3\,(a_i \bmod 3) + y$,
that is, each $a_{i+1}$ is a base-3 comma-child of $a_i$.

The paper also describes this path (at branch points it alternately takes the lower and the
higher child); that description is not part of this statement.

Source: Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and
David W. Wilson, *The Comma Sequence: A Simple Sequence with Bizarre Properties*, The Fibonacci
Quarterly 62 (2024), no. 3, Theorem 10.1 (`fq-2024-sloane05302024-thm-10.1`). -/
public theorem existsUnique_commaChild_path_base_three :
    ∃! a : ℕ → ℕ, a 0 = 1 ∧
      ∀ i, ∃ y : Fin 3, IsCommaCandidate 3 (a i) y ∧ a (i + 1) = a i + 3 * (a i % 3) + y.val
    := by
  obtain ⟨a, ha⟩ := path_exists
  exact ⟨a, ha, fun b hb => path_unique b a hb ha⟩

end

end MetaMathlibExt
