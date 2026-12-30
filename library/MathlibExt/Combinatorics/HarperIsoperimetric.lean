/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingExpansion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Find
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.LinearCombination

@[expose] public section

section
namespace MathlibExt.Combinatorics.HarperIsoperimetricWanted

/-!
# Harper isoperimetric inequality, ball-comparison form
Scope: the ball-comparison specialization only, over `{0, 1}^n` with closed
expansions at positive natural radii.

ATLAS item N134 (ProbabilisticMethodsInCombinatorics:134). Source:
`Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter9/HarperIsoperimetric.lean`.

Source-to-API map: source lines 42--51 correspond to
`harper_isoperimetric_inequality`, using `Hamming.expansion` and
`Hamming.IsBall` for the definitions at lines 17--39.

This is the full ATLAS N134 ball-comparison target, but not the stronger
simplicial-order or equality-case characterization.
-/

private theorem hammingDist_eq_filter_card {ι F : Type*} [Fintype ι] [DecidableEq F]
    (x y : ι → F) :
    hammingDist x y = (Finset.univ.filter fun i => x i ≠ y i).card := by
  rw [hammingDist]

private theorem expansion_ball_subset {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype F] [DecidableEq F] (c : ι → F) (e t : ℕ) :
    Hamming.expansion (Hamming.ball c e) t ⊆ Hamming.ball c (e + t) := by
  intro x hx
  rw [Hamming.mem_expansion] at hx
  rw [Hamming.mem_ball]
  obtain ⟨a, ha, hxa⟩ := hx
  rw [Hamming.mem_ball] at ha
  calc hammingDist c x ≤ hammingDist c a + hammingDist a x :=
        hammingDist_triangle _ _ _
    _ = hammingDist c a + hammingDist x a := by rw [hammingDist_comm a x]
    _ ≤ e + t := Nat.add_le_add ha hxa

private theorem ball_subset_expansion_ball {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype F] [DecidableEq F] (c : ι → F) (e t : ℕ) :
    Hamming.ball c (e + t) ⊆ Hamming.expansion (Hamming.ball c e) t := by
  intro x hx
  rw [Hamming.mem_ball] at hx
  have hle : (Finset.univ.filter (fun i => x i ≠ c i)).card ≤ e + t := by
    have h := hammingDist_eq_filter_card x c
    rw [hammingDist_comm] at h
    omega
  by_cases hcase : (Finset.univ.filter (fun i => x i ≠ c i)).card ≤ e
  · refine Hamming.mem_expansion.mpr ⟨x, ?_, by simp [hammingDist_self]⟩
    rw [Hamming.mem_ball]
    have h2 : hammingDist c x = (Finset.univ.filter (fun i => x i ≠ c i)).card := by
      rw [hammingDist_comm]; exact hammingDist_eq_filter_card x c
    omega
  · have hlt : e < (Finset.univ.filter (fun i => x i ≠ c i)).card :=
      Nat.lt_of_not_ge hcase
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (le_of_lt hlt)
    set a : ι → F := (fun i => if i ∈ S then x i else c i) with ha
    refine Hamming.mem_expansion.mpr ⟨a, ?_, ?_⟩
    · rw [Hamming.mem_ball]
      have hfilter : (Finset.univ.filter fun i => a i ≠ c i) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha]
        by_cases hi : i ∈ S
        · rw [ite_eq_left hi]
          constructor
          · intro _
            exact hi
          · intro _
            have hmem := hSsub hi
            simpa using hmem
        · rw [ite_eq_right hi]
          simp [hi]
      have hdist : hammingDist c a = S.card := by
        rw [hammingDist_comm, hammingDist_eq_filter_card, hfilter]
      omega
    · have hfilter : (Finset.univ.filter fun i => x i ≠ a i) =
        (Finset.univ.filter (fun j => x j ≠ c j)) \ S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, ha]
        by_cases hi : i ∈ S
        · rw [ite_eq_left hi]
          simp [hi]
        · rw [ite_eq_right hi]
          constructor
          · intro h
            exact ⟨h, hi⟩
          · rintro ⟨h, -⟩
            exact h
      have hdist : hammingDist x a =
          ((Finset.univ.filter (fun j => x j ≠ c j)) \ S).card := by
        rw [hammingDist_eq_filter_card, hfilter]
      rw [hdist, Finset.card_sdiff_of_subset hSsub, hScard]
      omega

private theorem expansion_ball_eq {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype F] [DecidableEq F] (c : ι → F) (e t : ℕ) :
    Hamming.expansion (Hamming.ball c e) t = Hamming.ball c (e + t) :=
  Finset.Subset.antisymm (expansion_ball_subset c e t) (ball_subset_expansion_ball c e t)

/-- Ball volume: partial binomial sum `∑_{i ≤ k} C(n,i)`. -/
private def ballVol (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), n.choose i

private theorem ballVol_zero (n : ℕ) : ballVol n 0 = 1 := by
  simp [ballVol]

private theorem ballVol_succ (n k : ℕ) :
    ballVol n (k + 1) = ballVol n k + n.choose (k + 1) := by
  rw [ballVol, ballVol, Finset.sum_range_succ]

private theorem ballVol_mono {n a b : ℕ} (h : a ≤ b) : ballVol n a ≤ ballVol n b := by
  unfold ballVol
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset_range.mpr (by omega)
  · intro i _ _
    exact Nat.zero_le _

private theorem ballVol_pos (n k : ℕ) : 0 < ballVol n k := by
  unfold ballVol
  have h0 : n.choose 0 ≤ ∑ i ∈ Finset.range (k + 1), n.choose i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  simp only [Nat.choose_zero_right] at h0
  omega

private theorem ballVol_strict_succ {n k : ℕ} (h : k + 1 ≤ n) :
    ballVol n k < ballVol n (k + 1) := by
  rw [ballVol_succ]
  have hc : 0 < n.choose (k + 1) := Nat.choose_pos h
  omega

private theorem ballVol_pascal (n k : ℕ) :
    ballVol (n + 1) (k + 1) = ballVol n (k + 1) + ballVol n k := by
  have h1 : ballVol (n + 1) (k + 1)
      = (∑ i ∈ Finset.range (k + 1), n.choose i)
        + (∑ i ∈ Finset.range (k + 1), n.choose (i + 1)) + 1 := by
    unfold ballVol
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_succ_succ', Finset.sum_add_distrib, Nat.choose_zero_right]
  have h2 : ballVol n (k + 1)
      = (∑ i ∈ Finset.range (k + 1), n.choose (i + 1)) + 1 := by
    unfold ballVol
    rw [Finset.sum_range_succ', Nat.choose_zero_right]
  rw [h1, h2]
  unfold ballVol
  ring

private theorem ballVol_eq_pow {n k : ℕ} (h : n ≤ k) : ballVol n k = 2 ^ n := by
  have hsub : Finset.range (n + 1) ⊆ Finset.range (k + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hsum : (∑ i ∈ Finset.range (n + 1), n.choose i)
      = ∑ i ∈ Finset.range (k + 1), n.choose i := by
    apply Finset.sum_subset hsub
    intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [ballVol, ← hsum, Nat.sum_range_choose]

private theorem ballVol_le_pow (n k : ℕ) : ballVol n k ≤ 2 ^ n := by
  by_cases h : k ≤ n
  · calc ballVol n k ≤ ballVol n n := ballVol_mono h
      _ = 2 ^ n := ballVol_eq_pow le_rfl
  · have h' : n ≤ k := by omega
    rw [ballVol_eq_pow h']

private theorem ballVol_card_ball {n : ℕ} (c : Fin n → Bool) (e : ℕ) :
    (Hamming.ball c e).card = ballVol n e := by
  rw [Hamming.card_ball, ballVol]
  apply Finset.sum_congr rfl
  intro k _
  simp [Fintype.card_fin, Fintype.card_bool]

private theorem ballVol_strictMono {n a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    ballVol n a < ballVol n b := by
  calc ballVol n a < ballVol n (a + 1) := ballVol_strict_succ (by omega)
    _ ≤ ballVol n b := ballVol_mono (by omega)

/-- Chord index: largest `j ≤ n` with `ballVol n j ≤ m`. -/
private def chordIdx (n m : ℕ) : ℕ :=
  Nat.findGreatest (fun j => ballVol n j ≤ m) n

/-- Chord slope on interval `j`: `C(n,j+2)/C(n,j+1)`. -/
private def chordSlope (n j : ℕ) : ℚ :=
  (n.choose (j + 2) : ℚ) / (n.choose (j + 1) : ℚ)

/-- Chord lower bound on `t = 1` expansion size, as a rational. -/
private def chord (n m : ℕ) : ℚ :=
  if m = 0 then 0
  else (ballVol n (chordIdx n m + 1) : ℚ)
    + chordSlope n (chordIdx n m) * ((m : ℚ) - (ballVol n (chordIdx n m) : ℚ))

private theorem chordIdx_le (n m : ℕ) : chordIdx n m ≤ n :=
  Nat.findGreatest_le n

private theorem chordIdx_mem_lower {n m : ℕ} (hm : 0 < m) :
    ballVol n (chordIdx n m) ≤ m := by
  have h := Nat.findGreatest_spec (P := fun j => ballVol n j ≤ m) (m := 0) (n := n)
    (Nat.zero_le n) (by rw [ballVol_zero]; omega)
  exact h

/-- For `m ≠ 0` and `m < 2 ^ n`, the chord index `i = chordIdx n m` satisfies `i < n` and
`ballVol n i ≤ m < ballVol n (i + 1)`. -/
private theorem chordIdx_spec {n m : ℕ} (hm0 : m ≠ 0) (hlt : m < 2 ^ n) :
    chordIdx n m < n ∧ ballVol n (chordIdx n m) ≤ m ∧ m < ballVol n (chordIdx n m + 1) := by
  have hlo := chordIdx_mem_lower (n := n) (Nat.pos_of_ne_zero hm0)
  have hidx : chordIdx n m < n := by
    refine lt_of_le_of_ne (chordIdx_le n m) fun heq => ?_
    rw [heq, ballVol_eq_pow le_rfl] at hlo
    omega
  refine ⟨hidx, hlo, Nat.lt_of_not_ge fun hc => ?_⟩
  have hle : chordIdx n m + 1 ≤ chordIdx n m := Nat.le_findGreatest hidx hc
  omega

private theorem chordSlope_mul (n j : ℕ) (h : j + 1 ≤ n) :
    chordSlope n j * (n.choose (j + 1) : ℚ) = (n.choose (j + 2) : ℚ) := by
  unfold chordSlope
  have hC : (n.choose (j + 1) : ℚ) ≠ 0 := by
    have hpos : 0 < n.choose (j + 1) := Nat.choose_pos h
    exact_mod_cast ne_of_gt hpos
  field_simp

private theorem chordSlope_cont {n j : ℕ} (hj : j + 1 ≤ n) :
    (ballVol n (j + 1) : ℚ) + chordSlope n j * ((ballVol n (j + 1) : ℚ) - ballVol n j)
      = (ballVol n (j + 2) : ℚ) := by
  have hmul := chordSlope_mul n j hj
  have hV : ballVol n (j + 2) = ballVol n (j + 1) + n.choose (j + 2) := by
    have h := ballVol_succ n (j + 1)
    rwa [show j + 1 + 1 = j + 2 from rfl] at h
  have hV' : ballVol n (j + 1) = ballVol n j + n.choose (j + 1) :=
    ballVol_succ n j
  have hcast : ((ballVol n (j + 1) : ℕ) : ℚ) - (ballVol n j : ℕ)
      = (n.choose (j + 1) : ℚ) := by
    have hq : ((ballVol n (j + 1) : ℕ) : ℚ)
        = ((ballVol n j : ℕ) : ℚ) + (n.choose (j + 1) : ℚ) := by
      exact_mod_cast hV'
    linarith
  rw [hcast]
  have hq2 : ((ballVol n (j + 2) : ℕ) : ℚ)
      = ((ballVol n (j + 1) : ℕ) : ℚ) + (n.choose (j + 2) : ℚ) := by
    exact_mod_cast hV
  rw [hq2]
  linarith [hmul]

private theorem chord_eq_of_mem {n m j : ℕ} (hm0 : m ≠ 0) (hlt : m < 2 ^ n)
    (hj : j < n) (hlo : ballVol n j ≤ m) (hhi : m ≤ ballVol n (j + 1)) :
    chord n m = (ballVol n (j + 1) : ℚ)
      + chordSlope n j * ((m : ℚ) - (ballVol n j : ℚ)) := by
  obtain ⟨hidx, hlo', -⟩ := chordIdx_spec hm0 hlt
  have hle_j : j ≤ chordIdx n m :=
    Nat.le_findGreatest (P := fun j => ballVol n j ≤ m) (by omega) hlo
  unfold chord
  rw [ite_eq_right hm0]
  by_cases heq : j = chordIdx n m
  · rw [heq]
  · have hlt_j : j < chordIdx n m := by omega
    have hV1 : ballVol n (j + 1) ≤ ballVol n (chordIdx n m) :=
      ballVol_mono (by omega)
    have hmeq1 : m = ballVol n (j + 1) := by omega
    have hmeq2 : m = ballVol n (chordIdx n m) := by omega
    have hidx_eq : chordIdx n m = j + 1 := by
      by_contra hc
      have hVeq : ballVol n (chordIdx n m) = ballVol n (j + 1) := by omega
      rcases lt_trichotomy (chordIdx n m) (j + 1) with hlt' | heq' | hgt'
      · have hlt'' := ballVol_strictMono (n := n) hlt' (by omega)
        omega
      · exact absurd heq' hc
      · have hlt'' := ballVol_strictMono (n := n) hgt' (chordIdx_le n m)
        omega
    rw [hidx_eq, hmeq1]
    have hnorm : j + 1 + 1 = j + 2 := rfl
    rw [hnorm]
    simp only [sub_self, mul_zero, add_zero]
    exact (chordSlope_cont (n := n) (j := j) (by omega)).symm

private theorem chord_ballVol {n j : ℕ} (hj : j < n) :
    chord n (ballVol n j) = (ballVol n (j + 1) : ℚ) := by
  have hm0 : ballVol n j ≠ 0 := ne_of_gt (ballVol_pos n j)
  have hlt : ballVol n j < 2 ^ n := by
    calc ballVol n j < ballVol n (j + 1) := ballVol_strict_succ (by omega)
      _ ≤ ballVol n n := ballVol_mono (by omega)
      _ = 2 ^ n := ballVol_eq_pow le_rfl
  rw [chord_eq_of_mem hm0 hlt hj le_rfl (ballVol_mono (Nat.le_succ j))]
  simp only [sub_self, mul_zero, add_zero]

private theorem chordSlope_nonneg (n j : ℕ) : 0 ≤ chordSlope n j := by
  unfold chordSlope
  positivity

/-- For `m ≠ 0`, `ballVol n (i + 1) ≤ chord n m`, where `i = chordIdx n m`. -/
private theorem ballVol_le_chord {n m : ℕ} (hm0 : m ≠ 0) :
    (ballVol n (chordIdx n m + 1) : ℚ) ≤ chord n m := by
  have hlo : (ballVol n (chordIdx n m) : ℚ) ≤ m := by
    exact_mod_cast chordIdx_mem_lower (Nat.pos_of_ne_zero hm0)
  rw [chord, ite_eq_right hm0]
  linarith [mul_nonneg (chordSlope_nonneg n (chordIdx n m)) (sub_nonneg.mpr hlo)]

/-- For `m ≠ 0` and `m < 2 ^ n`, `chord n m ≤ ballVol n (i + 2)`, where `i = chordIdx n m`. -/
private theorem chord_le_ballVol {n m : ℕ} (hm0 : m ≠ 0) (hlt : m < 2 ^ n) :
    chord n m ≤ (ballVol n (chordIdx n m + 2) : ℚ) := by
  obtain ⟨hidx, -, hup⟩ := chordIdx_spec hm0 hlt
  have hup' : (m : ℚ) ≤ ballVol n (chordIdx n m + 1) := by exact_mod_cast hup.le
  rw [chord, ite_eq_right hm0, ← chordSlope_cont hidx]
  gcongr
  exact chordSlope_nonneg n _

private theorem chord_nonneg (n m : ℕ) : 0 ≤ chord n m := by
  by_cases hm0 : m = 0
  · rw [chord, ite_eq_left hm0]
  · exact (Nat.cast_nonneg _).trans (ballVol_le_chord hm0)

private theorem chord_eq_pow {n m : ℕ} (h : 2 ^ n ≤ m) :
    chord n m = (((2 ^ n : ℕ)) : ℚ) := by
  have hpos : 0 < 2 ^ n := by positivity
  have hm0 : m ≠ 0 := by omega
  have hidx : chordIdx n m = n := by
    unfold chordIdx
    apply Nat.findGreatest_eq
    show ballVol n n ≤ m
    rw [ballVol_eq_pow le_rfl]
    exact h
  unfold chord
  rw [ite_eq_right hm0, hidx]
  have hV1 : ballVol n (n + 1) = 2 ^ n := ballVol_eq_pow (by omega)
  have hVn : ballVol n n = 2 ^ n := ballVol_eq_pow le_rfl
  have hs : chordSlope n n = 0 := by
    unfold chordSlope
    have c1 : n.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have c2 : n.choose (n + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [c1, c2]
    simp
  rw [hV1, hVn, hs]
  simp

private theorem harperChordBallVolAll (n j : ℕ) :
    chord n (ballVol n j) = (ballVol n (j + 1) : ℚ) := by
  by_cases hj : j < n
  · exact chord_ballVol hj
  · have h1 : ballVol n j = 2 ^ n := ballVol_eq_pow (by omega)
    have h2 : ballVol n (j + 1) = 2 ^ n := ballVol_eq_pow (by omega)
    rw [h1, h2, chord_eq_pow le_rfl]

private theorem chordSlope_eq (n j : ℕ) (h : j + 1 ≤ n) :
    chordSlope n j = (((n - (j + 1) : ℕ)) : ℚ) / ((j + 2 : ℕ) : ℚ) := by
  by_cases h2 : j + 2 ≤ n
  · have hC : (n.choose (j + 1) : ℚ) ≠ 0 := by
      have hpos : 0 < n.choose (j + 1) := Nat.choose_pos (by omega)
      exact_mod_cast ne_of_gt hpos
    have hD : (((j + 2 : ℕ)) : ℚ) ≠ 0 := by
      have hpos : (0 : ℚ) < (((j + 2 : ℕ)) : ℚ) := by
        exact_mod_cast (by omega : 0 < j + 2)
      exact ne_of_gt hpos
    have hkey := Nat.choose_succ_right_eq n (j + 1)
    rw [show j + 1 + 1 = j + 2 from rfl] at hkey
    have hkey' : n.choose (j + 2) * (j + 2)
        = (n - (j + 1)) * n.choose (j + 1) := by
      rw [mul_comm (n - (j + 1)) _]
      exact hkey
    unfold chordSlope
    rw [div_eq_div_iff hC hD]
    exact_mod_cast hkey'
  · have c2 : n.choose (j + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have e0 : n - (j + 1) = 0 := by omega
    unfold chordSlope
    rw [c2, e0]
    simp only [Nat.cast_zero, zero_div]

/-- If `j + 1 ≤ n`, passing from `n` to `n + 1` raises the slope on interval `j` by
`1 / (j + 2)`. -/
private theorem chordSlope_succ_left {n j : ℕ} (h : j + 1 ≤ n) :
    chordSlope (n + 1) j = chordSlope n j + 1 / ((j : ℚ) + 2) := by
  rw [chordSlope_eq n j h, chordSlope_eq (n + 1) j (by omega), Nat.cast_sub h,
    Nat.cast_sub (by omega)]
  push_cast
  ring

/-- If `j + 1 ≤ n`, the slope for `n + 1` on interval `j + 1` is `1 - 1 / (j + 3)` times the
slope for `n` on interval `j`. -/
private theorem chordSlope_succ_succ {n j : ℕ} (h : j + 1 ≤ n) :
    chordSlope (n + 1) (j + 1) = (1 - 1 / (((j + 1 : ℕ) : ℚ) + 2)) * chordSlope n j := by
  rw [chordSlope_eq n j h, chordSlope_eq (n + 1) (j + 1) (by omega), Nat.add_sub_add_right]
  push_cast
  field_simp
  ring

private theorem chord_le_pow (n m : ℕ) : chord n m ≤ (((2 ^ n : ℕ)) : ℚ) := by
  by_cases h : 2 ^ n ≤ m
  · rw [chord_eq_pow h]
  · by_cases hm0 : m = 0
    · unfold chord
      rw [ite_eq_left hm0]
      positivity
    · exact (chord_le_ballVol hm0 (Nat.lt_of_not_ge h)).trans
        (by exact_mod_cast ballVol_le_pow n _)

private theorem chord_zero (n : ℕ) : chord n 0 = 0 := by
  unfold chord
  exact ite_eq_left rfl

private theorem chord_mono {n a b : ℕ} (h : a ≤ b) : chord n a ≤ chord n b := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [chord_zero]
    exact chord_nonneg n b
  · by_cases hb : 2 ^ n ≤ b
    · rw [chord_eq_pow hb]
      exact chord_le_pow n a
    · have hb0 : b ≠ 0 := by omega
      have halt : a < 2 ^ n := by omega
      obtain ⟨hi, hia, -⟩ := chordIdx_spec ha0 halt
      have hij : chordIdx n a ≤ chordIdx n b :=
        Nat.le_findGreatest (P := fun j => ballVol n j ≤ b) hi.le (hia.trans h)
      rcases hij.eq_or_lt with heq | hlt_ij
      · rw [chord, chord, ite_eq_right ha0, ite_eq_right hb0, heq]
        gcongr
        exact chordSlope_nonneg n _
      · calc chord n a ≤ (ballVol n (chordIdx n a + 2) : ℚ) := chord_le_ballVol ha0 halt
          _ ≤ (ballVol n (chordIdx n b + 1) : ℚ) := by
            exact_mod_cast ballVol_mono (by omega)
          _ ≤ chord n b := ballVol_le_chord hb0

/-- Chord combination across a cube split (Harper induction step inequality). -/
private theorem chord_combine {n u v : ℕ} (hvu : v ≤ u) (hu : u ≤ 2 ^ n) :
    chord n u + max (u : ℚ) (chord n v) ≥ chord (n + 1) (u + v) := by
  have hmaxu := le_max_left (u : ℚ) (chord n v)
  have hmaxv := le_max_right (u : ℚ) (chord n v)
  have h2n : (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  by_cases hJ0 : u + v = 0
  · obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := by omega
    simp [chord_zero]
  by_cases hu2 : u = 2 ^ n
  · have hJ := chord_le_pow (n + 1) (u + v)
    rw [h2n, ← hu2, Nat.cast_add] at hJ
    rw [chord_eq_pow hu2.ge, ← hu2]
    linarith
  have hJlt : u + v < 2 ^ (n + 1) := by omega
  -- `c` is the chord interval of `u + v` in dimension `n + 1`.
  obtain ⟨hc, hc_lo, hc_hi⟩ := chordIdx_spec hJ0 hJlt
  have hJU : chord (n + 1) (u + v) = (ballVol (n + 1) (chordIdx (n + 1) (u + v) + 1) : ℚ)
      + chordSlope (n + 1) (chordIdx (n + 1) (u + v))
        * ((u : ℚ) + v - ballVol (n + 1) (chordIdx (n + 1) (u + v))) := by
    rw [chord, ite_eq_right hJ0, Nat.cast_add]
  generalize chordIdx (n + 1) (u + v) = c at hc hc_lo hc_hi hJU
  have hcn : c < n := by
    refine lt_of_le_of_ne (by omega) fun h => ?_
    have hU := ballVol_succ (n + 1) n
    rw [ballVol_eq_pow le_rfl, Nat.choose_self] at hU
    rw [h] at hc_lo
    omega
  have hUq : (ballVol (n + 1) (c + 1) : ℚ) = ballVol n (c + 1) + ballVol n c := by
    exact_mod_cast ballVol_pascal n c
  have hUq' : (ballVol (n + 1) (c + 2) : ℚ) = ballVol n (c + 2) + ballVol n (c + 1) := by
    exact_mod_cast ballVol_pascal n (c + 1)
  have hc_loq : (ballVol (n + 1) c : ℚ) ≤ u + v := by exact_mod_cast hc_lo
  have hc_hiq : (u : ℚ) + v ≤ ballVol (n + 1) (c + 1) := by exact_mod_cast hc_hi.le
  by_cases hHi : ballVol n (c + 1) ≤ u
  · -- Both chords are monotone, so compare them at `ballVol (n + 1) (c + 1)` and
    -- `ballVol n (c + 1)`.
    have hJ : chord (n + 1) (u + v) ≤ (ballVol (n + 1) (c + 2) : ℚ) :=
      (chord_mono hc_hi.le).trans_eq (harperChordBallVolAll (n + 1) (c + 1))
    have hu' : (ballVol n (c + 2) : ℚ) ≤ chord n u :=
      (harperChordBallVolAll n (c + 1)).symm.trans_le (chord_mono hHi)
    have hHiq : (ballVol n (c + 1) : ℚ) ≤ u := by exact_mod_cast hHi
    linarith
  have hu_lt : u < 2 ^ n := by omega
  have hslope := chordSlope_succ_left hcn
  have hfrac : 1 / ((c : ℚ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg c : (0 : ℚ) ≤ c)]
  have hfrac0 : 0 ≤ 1 / ((c : ℚ) + 2) := by positivity
  have hcu : ballVol n c ≤ u → chord n u
      = (ballVol n (c + 1) : ℚ) + chordSlope n c * ((u : ℚ) - ballVol n c) := fun h =>
    chord_eq_of_mem (by omega) hu_lt hcn h (by omega)
  rw [ge_iff_le, hJU]
  by_cases hvC : ballVol n c ≤ v
  · -- `u` and `v` both lie on interval `c`.
    have hcv := chord_eq_of_mem (n := n) (m := v) (j := c) (by have := ballVol_pos n c; omega)
      (by omega) hcn hvC (by omega)
    have hcont := chordSlope_cont (n := n) hcn
    have hcontU := chordSlope_cont (n := n + 1) hc
    have hs : chordSlope n c ≤ chordSlope (n + 1) c := by linarith
    have hprod := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hc_hiq)
    rw [hcu (by omega)]
    rw [hUq] at hprod hcontU ⊢
    linarith
  by_cases hvLow : v + ballVol n c ≤ ballVol (n + 1) c
  · -- `v ≤ ballVol n (c - 1)` (or `c = v = 0`): the lower bound `u` on the maximum suffices.
    have hvLowq : (v : ℚ) + ballVol n c ≤ ballVol (n + 1) c := by exact_mod_cast hvLow
    have huq : (ballVol n c : ℚ) ≤ u := by linarith
    have hprod := mul_nonneg (chordSlope_nonneg (n + 1) c) (sub_nonneg.mpr hvLowq)
    have hprod' := mul_nonneg (sub_nonneg.mpr hfrac) (sub_nonneg.mpr huq)
    rw [hcu (by exact_mod_cast huq), hUq]
    rw [hslope] at hprod ⊢
    linarith
  -- `v` lies on interval `d = c - 1`.
  obtain _ | d := c
  · simp only [ballVol_zero] at hvC hvLow
    omega
  have hUd := ballVol_pascal n d
  have hUdq : (ballVol (n + 1) (d + 1) : ℚ) = ballVol n (d + 1) + ballVol n d := by
    exact_mod_cast hUd
  have hcv := chord_eq_of_mem (n := n) (m := v) (j := d) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hslope' := chordSlope_succ_succ (n := n) (j := d) (by omega)
  rw [hUq]
  rw [hUdq] at hc_loq ⊢
  by_cases huC : ballVol n (d + 1) ≤ u
  · -- `u` lies on interval `c`: average the lower bounds `u` and `chord n v` on the maximum
    -- with weights `1 / (c + 2)` and `1 - 1 / (c + 2)`.
    have hprod := mul_nonneg hfrac0 (sub_nonneg.mpr hmaxu)
    have hprod' := mul_nonneg (sub_nonneg.mpr hfrac) (sub_nonneg.mpr (hcv.ge.trans hmaxv))
    rw [hcu huC]
    linear_combination hprod + hprod' + ((u : ℚ) - ballVol n (d + 1)) * hslope
      + ((v : ℚ) - ballVol n d) * hslope'
  · -- `u` also lies on interval `d`.
    have hs := mul_le_of_le_one_left (chordSlope_nonneg n d) (sub_le_self 1 hfrac0)
    have hprod := mul_nonneg (sub_nonneg.mpr (hslope'.trans_le hs)) (sub_nonneg.mpr hc_loq)
    have hcontd := chordSlope_cont (n := n) (j := d) (by omega)
    rw [chord_eq_of_mem (n := n) (m := u) (j := d) (by omega) hu_lt (by omega) (by omega)
      (by omega)]
    linarith

private theorem harperHammingDistCons {β : Type*} [DecidableEq β] (n : ℕ) (a b : β)
    (x y : Fin n → β) :
    hammingDist (Fin.cons (α := fun _ => β) a x) (Fin.cons (α := fun _ => β) b y)
      = hammingDist x y + (if a = b then 0 else 1) := by
  have e1 : (Finset.univ.filter fun i => Fin.cons (α := fun _ => β) a x i
      ≠ Fin.cons (α := fun _ => β) b y i).card
      = ∑ i : Fin (n + 1), (if Fin.cons (α := fun _ => β) a x i
        ≠ Fin.cons (α := fun _ => β) b y i then (1 : ℕ) else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have e2 : (Finset.univ.filter fun i => x i ≠ y i).card
      = ∑ i : Fin n, (if x i ≠ y i then (1 : ℕ) else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [hammingDist_eq_filter_card]
  rw [e1, e2, Fin.sum_univ_succ]
  have htail : (∑ i : Fin n, (if Fin.cons (α := fun _ => β) a x i.succ
      ≠ Fin.cons (α := fun _ => β) b y i.succ then 1 else 0))
      = ∑ i : Fin n, (if x i ≠ y i then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.cons_succ]
  have hhead : (if Fin.cons (α := fun _ => β) a x 0
      ≠ Fin.cons (α := fun _ => β) b y 0 then (1 : ℕ) else 0)
      = (if a = b then 0 else 1) := by
    simp only [Fin.cons_zero]
    by_cases hab : a = b <;> simp [hab]
  rw [htail, hhead, add_comm]

private theorem harperHammingDistConsEq {β : Type*} [DecidableEq β] (n : ℕ) (a : β)
    (x y : Fin n → β) :
    hammingDist (Fin.cons (α := fun _ => β) a x)
      (Fin.cons (α := fun _ => β) a y) = hammingDist x y := by
  rw [harperHammingDistCons]
  simp

private theorem harperHammingDistConsLe {β : Type*} [DecidableEq β] (n : ℕ) (a b : β)
    (x : Fin n → β) :
    hammingDist (Fin.cons (α := fun _ => β) a x)
      (Fin.cons (α := fun _ => β) b x) ≤ 1 := by
  rw [harperHammingDistCons, hammingDist_self, zero_add]
  by_cases hab : a = b <;> simp [hab]

private def harperConsEmb (n : ℕ) (b : Bool) :
    (Fin n → Bool) ↪ (Fin (n + 1) → Bool) :=
  ⟨Fin.cons (α := fun _ => Bool) b,
    Fin.cons_right_injective (α := fun _ => Bool) b⟩

private theorem harperConsEmbApply (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    harperConsEmb n b y = Fin.cons (α := fun _ => Bool) b y := rfl

private def harperCubeSlice (n : ℕ) (A : Finset (Fin (n + 1) → Bool)) (b : Bool) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun y => Fin.cons (α := fun _ => Bool) b y ∈ A

private theorem harperCubeSliceMem (n : ℕ) (A : Finset (Fin (n + 1) → Bool))
    (b : Bool) (y : Fin n → Bool) :
    y ∈ harperCubeSlice n A b ↔ Fin.cons (α := fun _ => Bool) b y ∈ A := by
  simp only [harperCubeSlice, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem harperCardSliceLe (n : ℕ) (A : Finset (Fin (n + 1) → Bool))
    (b : Bool) :
    (harperCubeSlice n A b).card ≤ 2 ^ n := by
  calc (harperCubeSlice n A b).card ≤ Fintype.card (Fin n → Bool) :=
        Finset.card_le_univ _
    _ = 2 ^ n := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- For any `b`, `S` and `T`, the images of `S` and `T` in the opposite halves `b` and `!b` of
the `(n + 1)`-cube are disjoint. -/
private theorem harperConsEmbDisjoint (n : ℕ) (b : Bool) (S T : Finset (Fin n → Bool)) :
    Disjoint (S.map (harperConsEmb n b)) (T.map (harperConsEmb n (!b))) := by
  rw [Finset.disjoint_left]
  intro z hz0 hz1
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hz0
  obtain ⟨y', _, heq⟩ := Finset.mem_map.mp hz1
  have hcongr := congrFun heq 0
  simp [harperConsEmbApply] at hcongr

/-- For any `b`, the size of `A` is the sum of the sizes of its slices at `b` and `!b`. -/
private theorem harperCardSliceAdd (n : ℕ) (A : Finset (Fin (n + 1) → Bool)) (b : Bool) :
    A.card = (harperCubeSlice n A b).card + (harperCubeSlice n A (!b)).card := by
  have hA : A = (harperCubeSlice n A b).map (harperConsEmb n b) ∪
      (harperCubeSlice n A (!b)).map (harperConsEmb n (!b)) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_map, harperConsEmbApply, harperCubeSliceMem]
    constructor
    · intro hz
      have hhalf : ∀ b', z 0 = b' → ∃ y, Fin.cons (α := fun _ => Bool) b' y ∈ A ∧
          Fin.cons (α := fun _ => Bool) b' y = z := by
        rintro _ rfl
        exact ⟨Fin.tail z, by rwa [Fin.cons_self_tail], Fin.cons_self_tail z⟩
      exact (Bool.eq_or_eq_not (z 0) b).imp (hhalf _) (hhalf _)
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> exact hy
  conv_lhs => rw [hA]
  rw [Finset.card_union_of_disjoint (harperConsEmbDisjoint n b _ _), Finset.card_map,
    Finset.card_map]

/-- For any `A` and `b`, the half `b` of the expansion of `A` by one contains the expansion by one
of the slice at `b` and the slice at `!b`. -/
private theorem harperSliceImageSubset (n : ℕ) (A : Finset (Fin (n + 1) → Bool)) (b : Bool) :
    (Hamming.expansion (harperCubeSlice n A b) 1 ∪ harperCubeSlice n A (!b)).map
      (harperConsEmb n b) ⊆ Hamming.expansion A 1 := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
  rw [harperConsEmbApply]
  rcases Finset.mem_union.mp hy with hyN | hyA
  · obtain ⟨a, ha, hdist⟩ := Hamming.mem_expansion.mp hyN
    exact Hamming.mem_expansion_of_mem ((harperCubeSliceMem n A b a).mp ha)
      (by rwa [harperHammingDistConsEq])
  · exact Hamming.mem_expansion_of_mem ((harperCubeSliceMem n A (!b) y).mp hyA)
      (harperHammingDistConsLe n b (!b) y)

/-- For any `A` and `b`, let `S` and `T` be the slices of `A` at `b` and `!b`, and write `N` for
expansion by one. Then `|N S| + max |S| |N T| ≤ |N A|`. -/
private theorem harperSliceLe (n : ℕ) (A : Finset (Fin (n + 1) → Bool)) (b : Bool) :
    (Hamming.expansion (harperCubeSlice n A b) 1).card
      + max (harperCubeSlice n A b).card
        (Hamming.expansion (harperCubeSlice n A (!b)) 1).card
      ≤ (Hamming.expansion A 1).card := by
  have h := harperSliceImageSubset n A (!b)
  rw [Bool.not_not] at h
  calc (Hamming.expansion (harperCubeSlice n A b) 1).card
        + max (harperCubeSlice n A b).card
          (Hamming.expansion (harperCubeSlice n A (!b)) 1).card
      ≤ (Hamming.expansion (harperCubeSlice n A b) 1 ∪ harperCubeSlice n A (!b)).card
        + (Hamming.expansion (harperCubeSlice n A (!b)) 1 ∪ harperCubeSlice n A b).card :=
        add_le_add (Finset.card_le_card Finset.subset_union_left)
          (max_le (Finset.card_le_card Finset.subset_union_right)
            (Finset.card_le_card Finset.subset_union_left))
    _ = ((Hamming.expansion (harperCubeSlice n A b) 1 ∪ harperCubeSlice n A (!b)).map
          (harperConsEmb n b) ∪
        (Hamming.expansion (harperCubeSlice n A (!b)) 1 ∪ harperCubeSlice n A b).map
          (harperConsEmb n (!b))).card := by
        rw [Finset.card_union_of_disjoint (harperConsEmbDisjoint n b _ _), Finset.card_map,
          Finset.card_map]
    _ ≤ (Hamming.expansion A 1).card :=
        Finset.card_le_card (Finset.union_subset (harperSliceImageSubset n A b) h)

private theorem harperChordLeCardExpansionOne (n : ℕ)
    (A : Finset (Fin n → Bool)) :
    chord n A.card ≤ ((Hamming.expansion A 1).card : ℚ) := by
  induction n with
  | zero =>
    by_cases hA : A = ∅
    · subst hA
      simp [chord_zero]
    · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
      have h1 : (1 : ℚ) ≤ ((Hamming.expansion A 1).card : ℚ) := by
        have hpos : 0 < (Hamming.expansion A 1).card := by
          calc 0 < A.card := Finset.card_pos.mpr hne
            _ ≤ (Hamming.expansion A 1).card :=
              Finset.card_le_card (Hamming.subset_expansion_self A 1)
        exact_mod_cast hpos
      have h2 : chord 0 A.card ≤ 1 := by
        have hle := chord_le_pow 0 A.card
        simpa using hle
      exact le_trans h2 h1
  | succ n IH =>
    -- `b` is the half with the larger slice.
    obtain ⟨b, hle⟩ : ∃ b, (harperCubeSlice n A (!b)).card ≤ (harperCubeSlice n A b).card := by
      rcases le_total (harperCubeSlice n A true).card (harperCubeSlice n A false).card with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    rw [harperCardSliceAdd n A b]
    calc chord (n + 1) ((harperCubeSlice n A b).card + (harperCubeSlice n A (!b)).card)
        ≤ chord n (harperCubeSlice n A b).card
          + max ((harperCubeSlice n A b).card : ℚ)
            (chord n (harperCubeSlice n A (!b)).card) :=
          chord_combine hle (harperCardSliceLe n A b)
      _ ≤ ((Hamming.expansion (harperCubeSlice n A b) 1).card : ℚ)
          + max ((harperCubeSlice n A b).card : ℚ)
            ((Hamming.expansion (harperCubeSlice n A (!b)) 1).card : ℚ) :=
          add_le_add (IH _) (max_le_max le_rfl (IH _))
      _ ≤ ((Hamming.expansion A 1).card : ℚ) := by
          exact_mod_cast harperSliceLe n A b

private theorem harperExpansionAddOne {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype F] [DecidableEq F] (A : Finset (ι → F)) (t : ℕ) :
    Hamming.expansion (Hamming.expansion A t) 1
      ⊆ Hamming.expansion A (t + 1) := by
  intro x hx
  rw [Hamming.mem_expansion] at hx
  obtain ⟨b, hb, hxb⟩ := hx
  obtain ⟨a, ha, hab⟩ := Hamming.mem_expansion.mp hb
  refine Hamming.mem_expansion.mpr ⟨a, ha, ?_⟩
  calc hammingDist x a ≤ hammingDist x b + hammingDist b a :=
        hammingDist_triangle _ _ _
    _ ≤ 1 + t := Nat.add_le_add hxb hab
    _ = t + 1 := by omega

private theorem harperBallVolLeCardExpansion (n : ℕ)
    (A : Finset (Fin n → Bool)) (e : ℕ) (hle : ballVol n e ≤ A.card) (t : ℕ) :
    ballVol n (e + t) ≤ (Hamming.expansion A t).card := by
  induction t with
  | zero =>
    calc ballVol n (e + 0) = ballVol n e := by simp
      _ ≤ A.card := hle
      _ ≤ (Hamming.expansion A 0).card :=
        Finset.card_le_card (Hamming.subset_expansion_self A 0)
  | succ t IH =>
    have hrw : e + (t + 1) = (e + t) + 1 := by omega
    rw [hrw]
    have h1 : ((ballVol n ((e + t) + 1) : ℕ) : ℚ)
        = chord n (ballVol n (e + t)) := (harperChordBallVolAll n (e + t)).symm
    have h2 : chord n (ballVol n (e + t))
        ≤ chord n ((Hamming.expansion A t).card) := chord_mono IH
    have h3 : chord n ((Hamming.expansion A t).card)
        ≤ ((((Hamming.expansion (Hamming.expansion A t) 1).card : ℕ)) : ℚ) :=
      harperChordLeCardExpansionOne n _
    have h4 : (Hamming.expansion (Hamming.expansion A t) 1).card
        ≤ (Hamming.expansion A (t + 1)).card :=
      Finset.card_le_card (harperExpansionAddOne _ t)
    have h5 : ((ballVol n ((e + t) + 1) : ℕ) : ℚ)
        ≤ ((((Hamming.expansion A (t + 1)).card : ℕ)) : ℚ) := by
      calc ((ballVol n ((e + t) + 1) : ℕ) : ℚ)
            = chord n (ballVol n (e + t)) := h1
        _ ≤ chord n ((Hamming.expansion A t).card) := h2
        _ ≤ ((((Hamming.expansion (Hamming.expansion A t) 1).card : ℕ)) : ℚ) := h3
        _ ≤ ((((Hamming.expansion A (t + 1)).card : ℕ)) : ℚ) := by
            exact_mod_cast h4
    exact_mod_cast h5

/--
**Harper's isoperimetric inequality on the Hamming cube.** Let $n$ be a natural number. For
points $x, y \in \{0,1\}^n$, write $d_H(x, y)$ for the Hamming distance between them, the number
of coordinates in which they differ. For a set $S \subseteq \{0,1\}^n$ and a natural number $t$,
write $S_t$ for the set of points $x \in \{0,1\}^n$ with $d_H(x, s) \le t$ for some $s \in S$.
Let $A$ and $B$ be subsets of $\{0,1\}^n$ such that $B$ is a closed Hamming ball, that is,
$B = \{x : d_H(c, x) \le e\}$ for some $c \in \{0,1\}^n$ and some natural number $e$, and such
that $|B| \le |A|$. Then $|B_t| \le |A_t|$ for every natural number $t \ge 1$.

This is only the ball-comparison form of Harper's theorem: it does not assert that a ball
exists at every cardinality and gives no equality cases.

Source: ATLAS ProbabilisticMethodsInCombinatorics, Theorem 9.4.3 (definitions and theorem at
lines 17--51 of `code/Chapter9/HarperIsoperimetric.lean`, target metadata at lines 749--753
of `targets.yaml`, report entry at lines 3800--3826 of `report.json`, all under
`v1/Atlas/ProbabilisticMethodsInCombinatorics` at commit
`e8b31c5cb0bec89b487ce33fe525a2c0b0f8b9c6`); the course text cites Harper without proof.

Source: L. H. Harper, "Optimal numberings and isoperimetric problems on graphs,"
Journal of Combinatorial Theory 1(3) (1966), 385–393, DOI 10.1016/S0021-9800(66)80059-5.

Proves `Wanted` entry `harper_isoperimetric_inequality`.
-/
theorem harper_isoperimetric_inequality
    {n : ℕ}
    (A B : Finset (Fin n → Bool))
    (hB : Hamming.IsBall B)
    (hcard : B.card ≤ A.card)
    (t : ℕ)
    (ht : 0 < t) :
    (Hamming.expansion B t).card ≤ (Hamming.expansion A t).card := by
  obtain ⟨c, e, rfl⟩ := hB
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt ht)
  have hle : ballVol n e ≤ A.card := by
    have hBe : (Hamming.ball c e).card = ballVol n e := ballVol_card_ball c e
    omega
  have hstep : ballVol n (e + (t' + 1)) ≤ (Hamming.expansion A (t' + 1)).card :=
    harperBallVolLeCardExpansion n A e hle (t' + 1)
  have hball : (Hamming.ball c (e + (t' + 1))).card = ballVol n (e + (t' + 1)) :=
    ballVol_card_ball c (e + (t' + 1))
  rw [expansion_ball_eq c e (t' + 1), hball]
  exact hstep

end MathlibExt.Combinatorics.HarperIsoperimetricWanted
end
