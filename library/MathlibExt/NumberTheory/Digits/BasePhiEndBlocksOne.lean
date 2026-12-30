/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiShortEndBlocks
public import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.GeneralizedHofstadterGoldenRatio
import Mathlib.Tactic.LinearCombination

/-!
# Lucas–Wythoff sequences for base phi end blocks ending in one

For each occurring base phi end block of length at least three ending in `1`, the positive
integers with that block form a Lucas–Wythoff sequence. The theorem gives the coefficients
and treats the families `0^k 1` and `1 0^k 1` separately, including the impossible blocks
`1 0^(2m) 1` for `m ≥ 1`.
-/

open scoped goldenRatio

namespace MetaMathlibExt
namespace EndBlockOne

noncomputable section

private def tail (S : Finset ℤ) (k : ℕ) : ℝ :=
  ∑ i ∈ S.filter ((k : ℤ) ≤ ·), ψ ^ (i - k)

private lemma digit {S : Finset ℤ} (h : IsBergmanExpansion S) (k : ℕ) :
    (k : ℤ) ∈ S ↔ φ - 1 < tail S k := h.mem_iff_conj_sum k

private lemma advance (S : Finset ℤ) (k : ℕ) :
    tail S (k + 1) = -φ * (tail S k - if (k : ℤ) ∈ S then 1 else 0) := by
  have he : S.filter ((↑(k + 1 : ℕ) : ℤ) ≤ ·) = (S.filter ((k : ℤ) ≤ ·)).erase k := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi]
    omega
  have hs : (∑ i ∈ (S.filter ((k : ℤ) ≤ ·)).erase k, ψ ^ (i - k)) =
      tail S k - if (k : ℤ) ∈ S then 1 else 0 := by
    unfold tail
    by_cases hk : (k : ℤ) ∈ S
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨hk, le_rfl⟩), ite_eq_left hk,
        sub_self, zpow_zero]
      ring
    · rw [Finset.erase_eq_of_notMem (by simp [hk]), ite_eq_right hk, sub_zero]
  rw [← hs, tail, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.inv_goldenConj, ← zpow_neg_one, ← zpow_add₀ Real.goldenConj_ne_zero]
  congr 1
  omega

private def block (w : List ℕ) (S : Finset ℤ) : Prop := HasDigitBlock S (w.length - 1) w

private lemma cons {w : List ℕ} {S : Finset ℤ} {d : ℕ} :
    block (d :: w) S ↔ ((w.length : ℤ) ∈ S ↔ d = 1) ∧ block w S := by
  simp [block, hasDigitBlock_cons]

private lemma forced {w : List ℕ} {S : Finset ℤ} (hS : IsBergmanExpansion S) :
    block (0 :: 1 :: w) S ↔ block (1 :: w) S := by
  refine ⟨fun h => (cons.mp h).2, fun h => cons.mpr ⟨?_, h⟩⟩
  have := hS _ ((cons.mp h).1.mpr rfl)
  simp [this]

private def A (n : ℕ) := ⌊(n : ℝ) * φ⌋₊
private def B (n : ℕ) := A n + n
private def f (n : ℕ) := Int.fract ((n : ℝ) * φ)
private def initial (n : ℕ) := φ * f n
private def regular (n : ℕ) := φ - φ * initial n
private def term (j : ℕ) (r : ℤ) := generalizedBeatty (lucasNumber (j + 1)) (lucasNumber j) r

private lemma cast_A (n : ℕ) : (A n : ℤ) = ⌊(n : ℝ) * φ⌋ :=
  Int.natCast_floor_eq_floor (by positivity)

private lemma A_A {n : ℕ} (hn : 1 ≤ n) : (A (A n) : ℤ) = A n + (n : ℤ) - 1 := by
  have h := (floor_floor_mul_goldenRatio_mul_goldenRatio hn).1
  rw [floor_mul_goldenRatio_sq] at h
  change A (A n) + 1 = A n + n at h
  omega

private lemma A_B (n : ℕ) : (A (B n) : ℤ) = 2 * (A n : ℤ) + n := by
  have h : (B n : ℝ) * φ - ((2 * (A n : ℤ) + n : ℤ) : ℝ) = (2 - φ) * f n := by
    unfold B f Int.fract
    rw [← cast_A]
    push_cast
    linear_combination (n : ℝ) * Real.goldenRatio_sq
  rw [cast_A, Int.floor_eq_iff]
  have h0 : 0 ≤ f n := Int.fract_nonneg _
  have h1 : f n < 1 := Int.fract_lt_one _
  constructor <;> nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]

private lemma f_A {n : ℕ} (hn : 1 ≤ n) : f (A n) = 1 - (φ - 1) * f n := by
  unfold f Int.fract
  rw [← cast_A, A_A hn, ← cast_A]
  push_cast
  linear_combination (n : ℝ) * Real.goldenRatio_sq

private lemma f_B (n : ℕ) : f (B n) = (2 - φ) * f n := by
  unfold f Int.fract
  rw [← cast_A, A_B, ← cast_A, B]
  push_cast
  linear_combination (n : ℝ) * Real.goldenRatio_sq

private lemma term_A (j : ℕ) (r : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    term j r (A n) = term (j + 1) (r - lucasNumber (j + 1)) n := by
  unfold term generalizedBeatty
  rw [← cast_A, A_A hn, ← cast_A, lucasNumber_add_two j]
  push_cast
  ring

private lemma term_B (j : ℕ) (r : ℤ) (n : ℕ) : term j r (B n) = term (j + 2) r n := by
  unfold term generalizedBeatty
  rw [← cast_A, A_B, ← cast_A, B, lucasNumber_add_two (j + 1), lucasNumber_add_two j]
  push_cast
  ring

private lemma cover (s : ℕ) (hs : s ≤ 1) {n : ℕ} (hn : s ≤ n) :
    (∃ m, 1 ≤ m ∧ A m = n) ∨ ∃ m, s ≤ m ∧ B m = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · exact Or.inr ⟨0, hn, by simp [B, A]⟩
  rcases xor_exists_floor_mul_goldenRatio hp with ⟨h, -⟩ | ⟨⟨m, hm, he⟩, -⟩
  · exact Or.inl h
  · rw [floor_mul_goldenRatio_sq] at he
    exact Or.inr ⟨m, by omega, he⟩

-- Keep the parameter for the entire pair (number, unread sum), not just its first coordinate.
private def Chart (w : List ℕ) (s j : ℕ) (r : ℤ) (g : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (x : ℝ), (∃ S, IsBasePhiExpansion N S ∧ block w S ∧ tail S w.length = x) ↔
    ∃ n, s ≤ n ∧ (N : ℤ) = term j r n ∧ g n = x

private lemma Chart.occ {w s j r g} (h : Chart w s j r g) (N : ℕ) :
    N ∈ basePhiOccurrences (w.length - 1) w ↔ ∃ n, s ≤ n ∧ (N : ℤ) = term j r n := by
  constructor
  · rintro ⟨S, hS, hw⟩
    obtain ⟨n, hn, e, -⟩ := (h N _).mp ⟨S, hS, hw, rfl⟩
    exact ⟨n, hn, e⟩
  · rintro ⟨n, hn, e⟩
    obtain ⟨S, hS, hw, -⟩ := (h N _).mpr ⟨n, hn, e, rfl⟩
    exact ⟨S, hS, hw⟩

private lemma Chart.split {w s j r g} (h : Chart w s j r g) (hs : s ≤ 1)
    {u v : List ℕ} {a b : ℕ → ℝ}
    (hu : ∀ {S}, block u S → block w S) (hv : ∀ {S}, block v S → block w S)
    (disj : ∀ {S}, block u S → block v S → False)
    (lo : ∀ {S n}, IsBergmanExpansion S → block w S → 1 ≤ n → tail S w.length = g (A n) →
      block u S ∧ tail S u.length = a n)
    (hi : ∀ {S n}, IsBergmanExpansion S → block w S → s ≤ n → tail S w.length = g (B n) →
      block v S ∧ tail S v.length = b n) :
    Chart u 1 (j + 1) (r - lucasNumber (j + 1)) a ∧ Chart v s (j + 2) r b := by
  have casesOf {N S} (hS : IsBasePhiExpansion N S) (hw : block w S) :
      (block u S ∧ ∃ n, 1 ≤ n ∧ (N : ℤ) = term (j + 1) (r - lucasNumber (j + 1)) n ∧
        a n = tail S u.length) ∨
      (block v S ∧ ∃ n, s ≤ n ∧ (N : ℤ) = term (j + 2) r n ∧ b n = tail S v.length) := by
    obtain ⟨m, hm, e, hx⟩ := (h N _).mp ⟨S, hS, hw, rfl⟩
    rcases cover s hs hm with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    · obtain ⟨h₁, h₂⟩ := lo hS.1 hw hn hx.symm
      exact Or.inl ⟨h₁, n, hn, e.trans (term_A j r hn), h₂.symm⟩
    · obtain ⟨h₁, h₂⟩ := hi hS.1 hw hn hx.symm
      exact Or.inr ⟨h₁, n, hn, e.trans (term_B j r n), h₂.symm⟩
  constructor <;> intro N x <;> constructor
  · rintro ⟨S, hS, h₁, rfl⟩
    exact ((casesOf hS (hu h₁)).resolve_right fun hv' => disj h₁ hv'.1).2
  · rintro ⟨n, hn, e, rfl⟩
    have hA : s ≤ A n := hs.trans (hn.trans (le_floor_mul_goldenRatio n))
    obtain ⟨S, hS, hw, hx⟩ := (h N _).mpr ⟨A n, hA, e.trans (term_A j r hn).symm, rfl⟩
    exact ⟨S, hS, lo hS.1 hw hn hx⟩
  · rintro ⟨S, hS, h₁, rfl⟩
    exact ((casesOf hS (hv h₁)).resolve_left fun hu' => disj hu'.1 h₁).2
  · rintro ⟨n, hn, e, rfl⟩
    have hB : s ≤ B n := hn.trans (Nat.le_add_left _ _)
    obtain ⟨S, hS, hw, hx⟩ := (h N _).mpr ⟨B n, hB, e.trans (term_B j r n).symm, rfl⟩
    exact ⟨S, hS, hi hS.1 hw hn hx⟩

private lemma start : Chart [0, 1] 0 0 1 initial := by
  have key {N n S} (hS : IsBasePhiExpansion N S) (h0 : (0 : ℤ) ∈ S)
      (e : (N : ℤ) = term 0 1 n) : tail S 2 = initial n := by
    have ht : φ * tail S 0 = φ + f n := by
      simpa only [tail, f, Nat.cast_zero, sub_zero] using hS.conj_sum_of_beatty_one (n := n) e
    have h1 : (1 : ℤ) ∉ S := hS.1 0 h0
    rw [advance S 1, advance S 0, Nat.cast_zero, Nat.cast_one, ite_eq_left h0,
      ite_eq_right h1, sub_zero, initial]
    linear_combination φ * ht
  intro N x
  constructor
  · rintro ⟨S, hS, hw, rfl⟩
    have h0 : (0 : ℤ) ∈ S := by simpa [block, HasDigitBlock] using (forced hS.1).mp hw
    obtain ⟨n, e⟩ := (basePhi_short_end_blocks_iff N).1.mp
      ⟨S, hS, by simp [HasDigitBlock, h0]⟩
    exact ⟨n, Nat.zero_le _, e.symm, (key hS h0 e.symm).symm⟩
  · rintro ⟨n, -, e, rfl⟩
    obtain ⟨S, hS, hw⟩ := (basePhi_short_end_blocks_iff N).1.mpr ⟨n, e.symm⟩
    have h0 : (0 : ℤ) ∈ S := by simpa [HasDigitBlock] using hw
    exact ⟨S, hS, (forced hS.1).mpr (by simp [block, HasDigitBlock, h0]), key hS h0 e⟩

private lemma oneStep {S w n} (hS : IsBergmanExpansion S) (hw : block w S)
    (hx : tail S w.length = φ - f n) :
    block (0 :: 1 :: w) S ∧ tail S (w.length + 2) = regular n := by
  have ht : f n < 1 := Int.fract_lt_one _
  have hk := (digit hS w.length).mpr (by linarith)
  have hk' : (↑(w.length + 1) : ℤ) ∉ S := by push_cast; exact hS _ hk
  refine ⟨(forced hS).mpr (cons.mpr ⟨by simp [hk], hw⟩), ?_⟩
  rw [advance, advance S w.length, ite_eq_right hk', ite_eq_left hk, hx, regular, initial]
  linear_combination φ * Real.goldenRatio_sq

private lemma initial_split {w j} (h : Chart w 0 j 1 initial) :
    Chart (0 :: 1 :: w) 1 (j + 1) (1 - lucasNumber (j + 1)) regular ∧
    Chart (0 :: 0 :: w) 0 (j + 2) 1 initial := by
  refine h.split (by decide) (fun hw => (cons.mp (cons.mp hw).2).2)
    (fun hw => (cons.mp (cons.mp hw).2).2) ?_ ?_ ?_
  · intro S hu hv
    exact Nat.zero_ne_one ((cons.mp (cons.mp hv).2).1.mp ((cons.mp (cons.mp hu).2).1.mpr rfl))
  · intro S n hS hw hn hx
    apply oneStep hS hw
    rw [hx, initial, f_A hn]
    linear_combination -f n * Real.goldenRatio_sq
  · intro S n hS hw _ hx
    have h0 : 0 ≤ f n := Int.fract_nonneg _
    have h1 : f n < 1 := Int.fract_lt_one _
    have he : tail S w.length = (φ - 1) * f n := by
      rw [hx, initial, f_B]
      linear_combination -f n * Real.goldenRatio_sq
    have hk : (w.length : ℤ) ∉ S := by
      rw [digit hS, he]
      nlinarith [Real.one_lt_goldenRatio]
    have he' : tail S (w.length + 1) = -f n := by
      rw [advance, ite_eq_right hk, he]
      linear_combination -f n * Real.goldenRatio_sq
    have hk' : (↑(w.length + 1) : ℤ) ∉ S := by
      rw [digit hS, he']
      linarith [Real.one_lt_goldenRatio]
    refine ⟨cons.mpr ⟨by simp only [List.length_cons, hk', Nat.zero_ne_one],
      cons.mpr ⟨by simp [hk], hw⟩⟩, ?_⟩
    simp only [List.length_cons, advance S (w.length + 1), he', ite_eq_right hk', initial]
    ring

private lemma regular_split {w j r} (h : Chart w 1 j r regular) :
    Chart (0 :: w) 1 (j + 1) (r - lucasNumber (j + 1)) regular ∧
    Chart (0 :: 1 :: w) 1 (j + 2) r regular := by
  refine h.split le_rfl (fun hw => (cons.mp hw).2) (fun hw => (cons.mp (cons.mp hw).2).2)
    ?_ ?_ ?_
  · intro S hu hv
    exact Nat.zero_ne_one ((cons.mp hu).1.mp ((cons.mp (cons.mp hv).2).1.mpr rfl))
  · intro S n hS hw hn hx
    have he : tail S w.length = -1 + φ * f n := by
      rw [hx, regular, initial, f_A hn]
      linear_combination (φ * f n - 1) * Real.goldenRatio_sq
    have hk : (w.length : ℤ) ∉ S := by
      rw [digit hS, he]
      have : f n < 1 := Int.fract_lt_one _
      nlinarith [Real.goldenRatio_pos]
    refine ⟨cons.mpr ⟨by simp [hk], hw⟩, ?_⟩
    rw [List.length_cons, advance, ite_eq_right hk, he, regular, initial]
    ring
  · intro S n hS hw _ hx
    apply oneStep hS hw
    rw [hx, regular, initial, f_B]
    linear_combination (φ - 1) * f n * Real.goldenRatio_sq

private def Z (k : ℕ) := List.replicate k 0 ++ [1]

private lemma Z_succ (k : ℕ) : Z (k + 1) = 0 :: Z k := by
  simp [Z, List.replicate_succ]

private lemma Z_length (k : ℕ) : (Z k).length = k + 1 := by simp [Z]

private lemma zeros (m : ℕ) : Chart (Z (2 * m + 1)) 0 (2 * m) 1 initial := by
  induction m with
  | zero => exact start
  | succ m ih =>
    rw [Nat.mul_succ, Z_succ (2 * m + 2), Z_succ (2 * m + 1)]
    exact (initial_split ih).2

private lemma afterZeros (m : ℕ) :
    Chart (0 :: 1 :: Z (2 * m + 1)) 1 (2 * m + 1) (1 - lucasNumber (2 * m + 1)) regular :=
  (initial_split (zeros m)).1

-- After an even number of zeros the next digit is forced to be zero too.
private lemma extraZero {m : ℕ} {N S} (hS : IsBasePhiExpansion N S) (hw : block (Z (2 * m)) S) :
    (↑(2 * m + 1 : ℕ) : ℤ) ∉ S := by
  cases m with
  | zero =>
    have h0 : (0 : ℤ) ∈ S := by simpa [block, Z, HasDigitBlock] using hw
    simpa using hS.1 0 h0
  | succ m =>
    rw [Nat.mul_succ, Z_succ (2 * m + 1)] at hw
    obtain ⟨hk, hw⟩ := cons.mp hw
    have h0 : (↑(Z (2 * m + 1)).length : ℤ) ∉ S := fun h => Nat.zero_ne_one (hk.mp h)
    obtain ⟨n, -, -, hx⟩ := (zeros m N _).mp ⟨S, hS, hw, rfl⟩
    rw [Nat.mul_succ, ← Z_length (2 * m + 1), digit hS.1, advance, ite_eq_right h0, ← hx]
    have hnn : 0 ≤ initial n := mul_nonneg Real.goldenRatio_pos.le (Int.fract_nonneg _)
    nlinarith [Real.one_lt_goldenRatio]

private lemma zeroEquiv (m N : ℕ) :
    N ∈ basePhiOccurrences (2 * m) (Z (2 * m)) ↔
      N ∈ basePhiOccurrences (2 * m + 1) (Z (2 * m + 1)) := by
  rw [Z_succ]
  constructor
  · rintro ⟨S, hS, hw⟩
    have hb : block (Z (2 * m)) S := by simpa [block, Z_length] using hw
    have hk := extraZero hS hb
    refine ⟨S, hS, ?_⟩
    rw [hasDigitBlock_cons, add_sub_cancel_right]
    push_cast at hk
    exact ⟨by simp [hk], hw⟩
  · rintro ⟨S, hS, hw⟩
    rw [hasDigitBlock_cons, add_sub_cancel_right] at hw
    exact ⟨S, hS, hw.2⟩

private lemma oneEquiv (w : List ℕ) (N : ℕ) :
    N ∈ basePhiOccurrences ((1 :: w).length - 1) (1 :: w) ↔
      N ∈ basePhiOccurrences ((0 :: 1 :: w).length - 1) (0 :: 1 :: w) := by
  constructor
  · rintro ⟨S, hS, hw⟩
    exact ⟨S, hS, (forced hS.1).mpr hw⟩
  · rintro ⟨S, hS, hw⟩
    exact ⟨S, hS, (forced hS.1).mp hw⟩

-- A leading one is accompanied by its forced zero before continuing the recursion.
private def Ordinary (w : List ℕ) : Prop :=
  3 ≤ w.length ∧ ∃ r : ℤ, r ≤ 0 ∧
    if w.head? = some 0 then Chart w 1 (w.length - 3) r regular
    else Chart (0 :: w) 1 (w.length - 2) r regular

private lemma prependZero {w} (h : Ordinary w) : Ordinary (0 :: w) := by
  obtain ⟨hl, r, hr, hc⟩ := h
  refine ⟨by simp; omega, ?_⟩
  simp only [List.head?_cons, ↓reduceIte, List.length_cons]
  split at hc
  · refine ⟨r - lucasNumber (w.length - 3 + 1), by omega, ?_⟩
    rw [show w.length + 1 - 3 = w.length - 3 + 1 by omega]
    exact (regular_split hc).1
  · rw [show w.length + 1 - 3 = w.length - 2 by omega]
    exact ⟨r, hr, hc⟩

private lemma prependOne {w} (h : Ordinary w) (hz : w.head? = some 0) : Ordinary (1 :: w) := by
  obtain ⟨hl, r, hr, hc⟩ := h
  rw [ite_eq_left hz] at hc
  refine ⟨by simp; omega, r, hr, ?_⟩
  simp only [List.head?_cons, List.length_cons, Option.some.injEq, Nat.one_ne_zero, ↓reduceIte]
  rw [show w.length + 1 - 2 = w.length - 3 + 2 by omega]
  exact (regular_split hc).2

private lemma classify {N S} (hS : IsBasePhiExpansion N S) (w : List ℕ)
    (hd : ∀ d ∈ w, d ≤ 1) (hc : List.IsChain (fun a b => ¬ (a = 1 ∧ b = 1)) w)
    (hl : w.getLast? = some 1) (hw : block w S) : (∃ k, w = Z k) ∨ Ordinary w := by
  induction w with
  | nil => simp at hl
  | cons d w ih =>
    rcases w with _ | ⟨b, w⟩
    · have hd1 : d = 1 := by simpa using hl
      exact Or.inl ⟨0, by simp [Z, hd1]⟩
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hl
    have hd' : ∀ a ∈ b :: w, a ≤ 1 := fun a ha => hd a (List.mem_cons_of_mem _ ha)
    have ht := ih hd' hc.2 hl (cons.mp hw).2
    have hle := hd d List.mem_cons_self
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · rcases ht with ⟨k, e⟩ | h
      · exact Or.inl ⟨k + 1, by rw [Z_succ, e]⟩
      · exact Or.inr (prependZero h)
    right
    rcases ht with ⟨k, e⟩ | h
    · rw [e] at hw ⊢
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [show k = 2 * m by omega] at hw
        obtain ⟨hk, hz⟩ := cons.mp hw
        rw [Z_length] at hk
        exact (extraZero hS hz (hk.mpr rfl)).elim
      · rw [show k = 2 * m + 1 by omega]
        refine ⟨by simp [Z_length], 1 - lucasNumber (2 * m + 1), ?_, ?_⟩
        · rw [lucasNumber_add_one_eq_fib_add_fib]
          have : 0 < Nat.fib (2 * m + 2) := Nat.fib_pos.mpr (by omega)
          omega
        · simpa [Z_length] using afterZeros m
    · have hb := hd' b List.mem_cons_self
      have hb0 : b = 0 := by
        have hne : b ≠ 1 := fun h => hc.1 ⟨rfl, h⟩
        omega
      exact prependOne h (by simp [hb0])

private lemma Ordinary.occ {w : List ℕ} (h : Ordinary w) (hd : ∀ d ∈ w, d ≤ 1) :
    ∃ r : ℤ, r ≤ 0 ∧ ∀ N : ℕ, N ∈ basePhiOccurrences (w.length - 1) w ↔
      (N : ℤ) ∈ (if w.head? = some 0 then
        beattySet (lucasNumber (w.length - 2)) (lucasNumber (w.length - 3)) r
      else beattySet (lucasNumber (w.length - 1)) (lucasNumber (w.length - 2)) r) := by
  obtain ⟨hl, r, hr, hc⟩ := h
  refine ⟨r, hr, fun N => ?_⟩
  split at hc <;> rename_i hh
  · rw [ite_eq_left hh, ← show w.length - 3 + 1 = w.length - 2 by omega]
    exact hc.occ N
  · rw [ite_eq_right hh, ← show w.length - 2 + 1 = w.length - 1 by omega]
    have he : ∃ t, w = 1 :: t := by
      cases w with
      | nil => simp at hl
      | cons d t =>
        have hle := hd d List.mem_cons_self
        simp at hh
        exact ⟨t, by rw [show d = 1 by omega]⟩
    obtain ⟨t, rfl⟩ := he
    exact (oneEquiv t N).trans (hc.occ N)

private lemma zeroTerms (m N : ℕ) : N ∈ basePhiOccurrences (2 * m + 1) (Z (2 * m + 1)) ↔
    (N : ℤ) ∈ beattySet₀ (lucasNumber (2 * m + 1)) (lucasNumber (2 * m)) 1 := by
  simpa [Z_length, beattySet₀, Set.mem_range, term, eq_comm] using (zeros m).occ N

private lemma oneTerms (m N : ℕ) : N ∈ basePhiOccurrences (2 * m + 2) (1 :: Z (2 * m + 1)) ↔
    (N : ℤ) ∈ beattySet (lucasNumber (2 * m + 2)) (lucasNumber (2 * m + 1))
      (1 - (lucasNumber (2 * m + 1) : ℤ)) := by
  have h := (oneEquiv (Z (2 * m + 1)) N).trans ((afterZeros m).occ N)
  rw [show (↑(1 :: Z (2 * m + 1)).length : ℤ) - 1 = 2 * m + 2 by
    rw [List.length_cons, Z_length]; omega] at h
  exact h

end
end EndBlockOne

open EndBlockOne

/-- **End blocks ending in $1$ are Lucas–Wythoff sequences.** Let $\varphi$ be the golden ratio
and $L_n$ the Lucas numbers. For integers $p, q, r$ let $V(p, q, r)$ be the set of the integers
$p \lfloor n\varphi \rfloor + qn + r$ with $n \ge 1$, and $V_0(p, q, r)$ the same set with
$n \ge 0$. For a word $w = w_{m-1} \cdots w_0$ of length $m$ over the natural numbers, let $R_w$ be
the set of natural numbers $N$ with a base phi expansion whose digit at position $i$ is $1$
exactly when $w_i = 1$, for $i = m - 1, \dots, 0$. Then:
(1) for every word $w = w_{m-1} \cdots w_0$ of length $m \ge 3$ with letters in $\{0, 1\}$, no two
consecutive letters $1$ and $w_0 = 1$, which is not of the form $0^k 1$ or $1 0^k 1$ with
$k \ge 2$, and for which $R_w$ is nonempty, there is an integer $\gamma \le 0$ such that every
natural number $N \ge 1$ lies in $R_w$ if and only if it lies in $V(L_{m-2}, L_{m-3}, \gamma)$
when $w_{m-1} = 0$, respectively in $V(L_{m-1}, L_{m-2}, \gamma)$ when $w_{m-1} = 1$;
(2) for every $m \ge 1$ and every natural number $N \ge 1$: $N \in R_{0^{2m} 1}$ if and only if
$N \in V_0(L_{2m+1}, L_{2m}, 1)$; $N \in R_{0^{2m+1} 1}$ if and only if
$N \in V_0(L_{2m+1}, L_{2m}, 1)$; $N \notin R_{1 0^{2m} 1}$; and $N \in R_{1 0^{2m+1} 1}$ if and
only if $N \in V(L_{2m+2}, L_{2m+1}, 1 - L_{2m+1})$.

The hypothesis that $R_w$ is nonempty is added to the printed statement: as printed, the
statement fails for $w = 01001$, which never occurs (its end block $1001$ is excluded), while
every $V(p, q, \gamma)$ is nonempty; the source's proof derives its description of $R_w$ only
under the assumption $R_w \ne \emptyset$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Theorem 8 (`integers-2024-A24-thm-8`). -/
public theorem basePhi_end_blocks_one_lucasWythoff :
    (∀ w : List ℕ, 3 ≤ w.length → (∀ d ∈ w, d ≤ 1) →
      List.IsChain (fun a b => ¬ (a = 1 ∧ b = 1)) w → w.getLast? = some 1 →
      (∀ k : ℕ, 2 ≤ k → w ≠ List.replicate k 0 ++ [1]) →
      (∀ k : ℕ, 2 ≤ k → w ≠ 1 :: List.replicate k 0 ++ [1]) →
      (basePhiOccurrences (w.length - 1) w).Nonempty →
        ∃ γ : ℤ, γ ≤ 0 ∧ ∀ N : ℕ, 1 ≤ N →
          (N ∈ basePhiOccurrences (w.length - 1) w ↔
            (N : ℤ) ∈ (if w.head? = some 0 then
              beattySet (lucasNumber (w.length - 2)) (lucasNumber (w.length - 3)) γ
            else beattySet (lucasNumber (w.length - 1)) (lucasNumber (w.length - 2)) γ))) ∧
    ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ, 1 ≤ N →
      (N ∈ basePhiOccurrences (2 * m) (List.replicate (2 * m) 0 ++ [1]) ↔
        (N : ℤ) ∈ beattySet₀ (lucasNumber (2 * m + 1)) (lucasNumber (2 * m)) 1) ∧
      (N ∈ basePhiOccurrences (2 * m + 1) (List.replicate (2 * m + 1) 0 ++ [1]) ↔
        (N : ℤ) ∈ beattySet₀ (lucasNumber (2 * m + 1)) (lucasNumber (2 * m)) 1) ∧
      N ∉ basePhiOccurrences (2 * m + 1) (1 :: List.replicate (2 * m) 0 ++ [1]) ∧
      (N ∈ basePhiOccurrences (2 * m + 2) (1 :: List.replicate (2 * m + 1) 0 ++ [1]) ↔
        (N : ℤ) ∈ beattySet (lucasNumber (2 * m + 2)) (lucasNumber (2 * m + 1))
          (1 - (lucasNumber (2 * m + 1) : ℤ))) := by
  constructor
  · rintro w hl hd hc he hz _ ⟨N, S, hS, hw⟩
    have ho : Ordinary w := (classify hS w hd hc he hw).resolve_left (by
      rintro ⟨k, rfl⟩
      rw [Z_length] at hl
      exact hz k (by omega) rfl)
    obtain ⟨r, hr, h⟩ := ho.occ hd
    exact ⟨r, hr, fun M _ => h M⟩
  · intro m _ N _
    refine ⟨(zeroEquiv m N).trans (zeroTerms m N), zeroTerms m N, ?_, oneTerms m N⟩
    rintro ⟨S, hS, hw⟩
    rw [List.cons_append, hasDigitBlock_cons, add_sub_cancel_right] at hw
    have hb : block (Z (2 * m)) S := by
      rw [block, Z_length]
      simpa [Z] using hw.2
    have hk := extraZero hS hb
    push_cast at hk
    exact hk (hw.1.mpr rfl)

end MetaMathlibExt
