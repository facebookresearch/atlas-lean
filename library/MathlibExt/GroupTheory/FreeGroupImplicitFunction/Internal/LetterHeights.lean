/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.CutNetwork
public import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.TwistedSolutions
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Heights of the words of twisted solutions

Internal helpers for `MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator`.

A letter `0` raises the height by `a`, and a letter `1` lowers it by `b`. For the two words of a
twisted solution, let `a` be the number of their letters `1` and `b` the number of their letters
`0`. Then all their prefixes have heights between `-a` and `b` (`genLetters_height`). The exponents
`Scales.powers K seed` grow so fast that every short list of lengths misses one of many scales. At
this scale the heights satisfy the conditions of `CutNetwork.correct_heights` and
`CutNetwork.exists_strip`, and two copies of one long word start at nearly the same height, by
`CutNetwork.long_match` (`Scales.good_powers`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal

variable {r : ℕ}

/-! ### Twists as substitutions -/

-- The substitution of one twist: `(true, n)` replaces `0` by `1ⁿ 0`, and `(false, n)` replaces `1`
-- by `0ⁿ 1`.
def twSubst (t : Bool × ℕ) (c : Fin 2) : List (Fin 2) :=
  if t.1 then (if c = 0 then List.replicate t.2 1 ++ [0] else [c])
  else (if c = 1 then List.replicate t.2 0 ++ [1] else [c])

theorem twSubst_false_zero (n : ℕ) : twSubst (false, n) 0 = [0] := by simp [twSubst]
theorem twSubst_false_one (n : ℕ) : twSubst (false, n) 1 = List.replicate n 0 ++ [1] := by
  simp [twSubst]
theorem twSubst_true_zero (n : ℕ) : twSubst (true, n) 0 = List.replicate n 1 ++ [0] := by
  simp [twSubst]
theorem twSubst_true_one (n : ℕ) : twSubst (true, n) 1 = [1] := by simp [twSubst]

-- The words of `0` and `1` after a list of twists. The first twist of the list acts last.
def twWords : List (Bool × ℕ) → Fin 2 → List (Fin 2)
  | [], c => [c]
  | t :: ts, c => (twWords ts c).flatMap (twSubst t)

private theorem twWords_append (ts : List (Bool × ℕ)) (t : Bool × ℕ) (c : Fin 2) :
    twWords (ts ++ [t]) c = (twSubst t c).flatMap (twWords ts) := by
  induction ts generalizing c with
  | nil => simp [twWords]
  | cons s ts ih =>
    simp only [List.cons_append, twWords]
    rw [ih, List.flatMap_assoc]

-- The first `l` twists of `generic`.
def twistList (p : ℕ → ℕ) (l : ℕ) : List (Bool × ℕ) :=
  (List.range l).map fun k => (decide (k % 3 = 1), p k)

-- The words of a twisted solution are given by its twists.
theorem genLetters_eq_twWords (p : ℕ → ℕ) (l : ℕ) :
    genLetters p l = twWords (twistList p l) := by
  induction l with
  | zero => funext j; simp [genLetters, twistList, twWords]
  | succ l ih =>
    funext j
    rw [twistList, List.range_succ, List.map_append, List.map_singleton, ← twistList,
      twWords_append, ← ih]
    by_cases hl : l % 3 = 1 <;> fin_cases j <;>
      simp [genLetters, twSubst, hl, List.flatMap_append, List.flatMap_replicate]

/-! ### Heights of the prefixes -/

-- The sum of the weights `w` of the letters.
private def wsum (w : Fin 2 → ℤ) (u : List (Fin 2)) : ℤ := (u.map w).sum

private theorem wsum_append (w : Fin 2 → ℤ) (u v : List (Fin 2)) :
    wsum w (u ++ v) = wsum w u + wsum w v := by simp [wsum]

private theorem wsum_cons (w : Fin 2 → ℤ) (c : Fin 2) (u : List (Fin 2)) :
    wsum w (c :: u) = w c + wsum w u := by simp [wsum]

private theorem wsum_nil (w : Fin 2 → ℤ) : wsum w [] = 0 := by simp [wsum]

private theorem wsum_replicate (w : Fin 2 → ℤ) (n : ℕ) (c : Fin 2) :
    wsum w (List.replicate n c) = n * w c := by
  simp [wsum, List.map_replicate, List.sum_replicate]

private theorem wsum_flatMap (w : Fin 2 → ℤ) (σ : Fin 2 → List (Fin 2)) (u : List (Fin 2)) :
    wsum w (u.flatMap σ) = wsum (fun c => wsum w (σ c)) u := by
  simp [wsum, List.flatMap_def, List.map_flatten, List.sum_flatten, Function.comp_def]

private theorem wsum_linear (w : Fin 2 → ℤ) (u : List (Fin 2)) :
    wsum w u = w 0 * wsum ![1, 0] u + w 1 * wsum ![0, 1] u := by
  induction u with
  | nil => simp [wsum]
  | cons c u ih =>
    rw [wsum_cons, wsum_cons, wsum_cons, ih]
    fin_cases c <;> simp <;> ring

private theorem wsum_count (u : List (Fin 2)) :
    wsum ![1, 0] u = u.count 0 ∧ wsum ![0, 1] u = u.count 1 := by
  induction u with
  | nil => simp [wsum]
  | cons c u ih =>
    rw [wsum_cons, wsum_cons, ih.1, ih.2, List.count_cons, List.count_cons]
    fin_cases c <;> simp <;> ring

-- All prefixes of `u` have heights between `lo` and `hi`, for the letter weights `w` and the height
-- `h` at the start.
private def HeightBand (w : Fin 2 → ℤ) (lo hi : ℤ) : ℤ → List (Fin 2) → Prop
  | h, [] => lo ≤ h ∧ h ≤ hi
  | h, c :: u => lo ≤ h ∧ h ≤ hi ∧ HeightBand w lo hi (h + w c) u

private theorem HeightBand.start {w : Fin 2 → ℤ} {lo hi h : ℤ} {u : List (Fin 2)}
    (H : HeightBand w lo hi h u) : lo ≤ h ∧ h ≤ hi := by
  cases u with
  | nil => exact H
  | cons c u => exact ⟨H.1, H.2.1⟩

private theorem heightBand_append {w : Fin 2 → ℤ} {lo hi : ℤ} (u v : List (Fin 2)) (h : ℤ) :
    HeightBand w lo hi h (u ++ v) ↔
      HeightBand w lo hi h u ∧ HeightBand w lo hi (h + wsum w u) v := by
  induction u generalizing h with
  | nil =>
    rw [List.nil_append, wsum_nil, add_zero]
    exact ⟨fun H => ⟨H.start, H⟩, fun H => H.2⟩
  | cons c u ih =>
    simp only [List.cons_append, HeightBand, ih]
    rw [wsum_cons, ← add_assoc]
    tauto

-- All prefixes have heights in the band.
private theorem HeightBand.take {w : Fin 2 → ℤ} {lo hi : ℤ} :
    ∀ {u : List (Fin 2)} {h : ℤ}, HeightBand w lo hi h u →
      ∀ k, lo ≤ h + wsum w (u.take k) ∧ h + wsum w (u.take k) ≤ hi
  | [], h, H, k => by rw [List.take_nil, wsum_nil, add_zero]; exact H
  | c :: u, h, H, 0 => by rw [List.take_zero, wsum_nil, add_zero]; exact H.start
  | c :: u, h, H, k + 1 => by
    have := HeightBand.take H.2.2 k
    rw [List.take_succ_cons, wsum_cons, ← add_assoc]
    exact this

private theorem band_replicate_up {w : Fin 2 → ℤ} {lo hi : ℤ} (c : Fin 2) (hw : 0 ≤ w c) :
    ∀ (n : ℕ) (h : ℤ), lo ≤ h → h + n * w c ≤ hi → HeightBand w lo hi h (List.replicate n c)
  | 0, h, h1, h2 => ⟨h1, by simpa using h2⟩
  | n + 1, h, h1, h2 => by
    have hn : 0 ≤ (n : ℤ) * w c := mul_nonneg (Int.natCast_nonneg n) hw
    have e : ((n + 1 : ℕ) : ℤ) * w c = n * w c + w c := by push_cast; ring
    rw [e] at h2
    rw [List.replicate_succ]
    exact ⟨h1, by omega, band_replicate_up c hw n (h + w c) (by omega) (by omega)⟩

private theorem band_replicate_down {w : Fin 2 → ℤ} {lo hi : ℤ} (c : Fin 2) (hw : w c ≤ 0) :
    ∀ (n : ℕ) (h : ℤ), h ≤ hi → lo ≤ h + n * w c → HeightBand w lo hi h (List.replicate n c)
  | 0, h, h1, h2 => ⟨by simpa using h2, h1⟩
  | n + 1, h, h1, h2 => by
    have hn : (n : ℤ) * w c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hw
    have e : ((n + 1 : ℕ) : ℤ) * w c = n * w c + w c := by push_cast; ring
    rw [e] at h2
    rw [List.replicate_succ]
    exact ⟨by omega, h1, band_replicate_down c hw n (h + w c) (by omega) (by omega)⟩

-- Substitution of words for letters keeps the heights in a band, if it does so for each letter.
private theorem band_flatMap {w w' : Fin 2 → ℤ} {lo hi lo' hi' : ℤ} {σ : Fin 2 → List (Fin 2)}
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) (hw : ∀ c, wsum w (σ c) = w' c)
    (hc : ∀ c h, lo' ≤ h → h ≤ hi' → lo' ≤ h + w' c → h + w' c ≤ hi' →
      HeightBand w lo hi h (σ c)) :
    ∀ (u : List (Fin 2)) (h : ℤ), HeightBand w' lo' hi' h u →
      HeightBand w lo hi h (u.flatMap σ)
  | [], h, H => ⟨hlo.trans H.1, H.2.trans hhi⟩
  | c :: u, h, H => by
    obtain ⟨h1, h2, H'⟩ := H
    have hs := H'.start
    rw [List.flatMap_cons, heightBand_append, hw c]
    exact ⟨hc c h h1 h2 hs.1 hs.2, band_flatMap hlo hhi hw hc u _ H'⟩

-- The number of letters `0` in the word for the letter `j`.
private def cnt0 (ts : List (Bool × ℕ)) (j : Fin 2) : ℤ := wsum ![1, 0] (twWords ts j)

-- The number of letters `1` in the word for the letter `j`.
private def cnt1 (ts : List (Bool × ℕ)) (j : Fin 2) : ℤ := wsum ![0, 1] (twWords ts j)

private theorem wsum_twWords_cons (w : Fin 2 → ℤ) (t : Bool × ℕ) (ts : List (Bool × ℕ))
    (j : Fin 2) : wsum w (twWords (t :: ts) j) =
      wsum w (twSubst t 0) * cnt0 ts j + wsum w (twSubst t 1) * cnt1 ts j := by
  rw [twWords, wsum_flatMap, wsum_linear]
  rfl

private theorem cnt_false (n : ℕ) (ts : List (Bool × ℕ)) (j : Fin 2) :
    cnt0 ((false, n) :: ts) j = cnt0 ts j + n * cnt1 ts j ∧
      cnt1 ((false, n) :: ts) j = cnt1 ts j := by
  constructor
  · rw [cnt0, wsum_twWords_cons, twSubst_false_zero, twSubst_false_one]
    simp [wsum_append, wsum_replicate, wsum_cons, wsum_nil]
  · rw [cnt1, wsum_twWords_cons, twSubst_false_zero, twSubst_false_one]
    simp [wsum_append, wsum_replicate, wsum_cons, wsum_nil]

private theorem cnt_true (n : ℕ) (ts : List (Bool × ℕ)) (j : Fin 2) :
    cnt0 ((true, n) :: ts) j = cnt0 ts j ∧
      cnt1 ((true, n) :: ts) j = cnt1 ts j + n * cnt0 ts j := by
  constructor
  · rw [cnt0, wsum_twWords_cons, twSubst_true_zero, twSubst_true_one]
    simp [wsum_append, wsum_replicate, wsum_cons, wsum_nil]
  · rw [cnt1, wsum_twWords_cons, twSubst_true_zero, twSubst_true_one]
    simp [wsum_append, wsum_replicate, wsum_cons, wsum_nil]
    ring

-- The matrix of the numbers of letters has determinant one, and all prefixes have heights in the
-- band.
private theorem twWords_band (ts : List (Bool × ℕ)) :
    cnt0 ts 0 * cnt1 ts 1 - cnt1 ts 0 * cnt0 ts 1 = 1 ∧ 0 ≤ cnt0 ts 0 ∧ 0 ≤ cnt1 ts 0 ∧
      0 ≤ cnt0 ts 1 ∧ 0 ≤ cnt1 ts 1 ∧
      ∀ j, HeightBand ![cnt1 ts 0 + cnt1 ts 1, -(cnt0 ts 0 + cnt0 ts 1)]
        (-(cnt1 ts 0 + cnt1 ts 1)) (cnt0 ts 0 + cnt0 ts 1) 0 (twWords ts j) := by
  induction ts with
  | nil =>
    have e0 : cnt0 [] 0 = 1 := by simp [cnt0, twWords, wsum]
    have e1 : cnt1 [] 0 = 0 := by simp [cnt1, twWords, wsum]
    have e2 : cnt0 [] 1 = 0 := by simp [cnt0, twWords, wsum]
    have e3 : cnt1 [] 1 = 1 := by simp [cnt1, twWords, wsum]
    rw [e0, e1, e2, e3]
    refine ⟨by norm_num, by norm_num, le_rfl, le_rfl, by norm_num, fun j => ?_⟩
    fin_cases j <;> simp [twWords, HeightBand]
  | cons t ts ih =>
    obtain ⟨hdet, hA, hB, hC, hD, hband⟩ := ih
    obtain ⟨bb, n⟩ := t
    have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    cases bb with
    | false =>
      obtain ⟨e00, e01⟩ := cnt_false n ts 0
      obtain ⟨e10, e11⟩ := cnt_false n ts 1
      rw [e00, e01, e10, e11]
      have hW : ∀ j, twWords ((false, n) :: ts) j = (twWords ts j).flatMap (twSubst (false, n)) :=
        fun j => rfl
      simp only [hW]
      generalize cnt0 ts 0 = A at *
      generalize cnt1 ts 0 = B at *
      generalize cnt0 ts 1 = C at *
      generalize cnt1 ts 1 = D at *
      have hnB : 0 ≤ (n : ℤ) * B := mul_nonneg hn hB
      have hnD : 0 ≤ (n : ℤ) * D := mul_nonneg hn hD
      have hmul : (n : ℤ) * (B + D) = n * B + n * D := mul_add _ _ _
      refine ⟨?_, by omega, hB, by omega, hD, fun j => ?_⟩
      · have e : (A + n * B) * D - B * (C + n * D) = A * D - B * C := by ring
        rw [e]
        exact hdet
      · refine band_flatMap (w' := ![B + D, -(A + C)]) (lo' := -(B + D)) (hi' := A + C)
          le_rfl (by omega) (fun c => ?_) (fun c h h1 h2 h3 h4 => ?_) _ 0 (hband j)
        · fin_cases c
          · simp [twSubst_false_zero, wsum_cons, wsum_nil]
          · simp [twSubst_false_one, wsum_append, wsum_replicate, wsum_cons, wsum_nil]
            ring
        · fin_cases c
          · change HeightBand _ _ _ h (twSubst (false, n) 0)
            simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at h3 h4
            rw [twSubst_false_zero]
            simp only [HeightBand, Matrix.cons_val_zero]
            omega
          · change HeightBand _ _ _ h (twSubst (false, n) 1)
            simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              at h3 h4
            rw [twSubst_false_one, heightBand_append, wsum_replicate]
            have hw0 : (0 : ℤ) ≤ ![B + D, -(A + ↑n * B + (C + ↑n * D))] 0 := by
              simp only [Matrix.cons_val_zero]
              omega
            have hup : h + (n : ℤ) * ![B + D, -(A + ↑n * B + (C + ↑n * D))] 0 ≤
                A + ↑n * B + (C + ↑n * D) := by
              simp only [Matrix.cons_val_zero]
              omega
            refine ⟨band_replicate_up 0 hw0 n h (by omega) hup, ?_⟩
            simp only [HeightBand, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]
            omega
    | true =>
      obtain ⟨e00, e01⟩ := cnt_true n ts 0
      obtain ⟨e10, e11⟩ := cnt_true n ts 1
      rw [e00, e01, e10, e11]
      have hW : ∀ j, twWords ((true, n) :: ts) j = (twWords ts j).flatMap (twSubst (true, n)) :=
        fun j => rfl
      simp only [hW]
      generalize cnt0 ts 0 = A at *
      generalize cnt1 ts 0 = B at *
      generalize cnt0 ts 1 = C at *
      generalize cnt1 ts 1 = D at *
      have hnA : 0 ≤ (n : ℤ) * A := mul_nonneg hn hA
      have hnC : 0 ≤ (n : ℤ) * C := mul_nonneg hn hC
      have hmul : (n : ℤ) * (A + C) = n * A + n * C := mul_add _ _ _
      refine ⟨?_, hA, by omega, hC, by omega, fun j => ?_⟩
      · have e : A * (D + n * C) - (B + n * A) * C = A * D - B * C := by ring
        rw [e]
        exact hdet
      · refine band_flatMap (w' := ![B + D, -(A + C)]) (lo' := -(B + D)) (hi' := A + C)
          (by omega) le_rfl (fun c => ?_) (fun c h h1 h2 h3 h4 => ?_) _ 0 (hband j)
        · fin_cases c
          · simp [twSubst_true_zero, wsum_append, wsum_replicate, wsum_cons, wsum_nil]
            ring
          · simp [twSubst_true_one, wsum_cons, wsum_nil]
        · have hmul' : (n : ℤ) * -(A + C) = -(n * A + n * C) := by ring
          fin_cases c
          · change HeightBand _ _ _ h (twSubst (true, n) 0)
            simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at h3 h4
            rw [twSubst_true_zero, heightBand_append, wsum_replicate]
            have hw1 : ![B + ↑n * A + (D + ↑n * C), -(A + C)] 1 ≤ 0 := by
              simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
              omega
            have hdown : -(B + ↑n * A + (D + ↑n * C)) ≤
                h + (n : ℤ) * ![B + ↑n * A + (D + ↑n * C), -(A + C)] 1 := by
              simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
              omega
            refine ⟨band_replicate_down 1 hw1 n h (by omega) hdown, ?_⟩
            simp only [HeightBand, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]
            omega
          · change HeightBand _ _ _ h (twSubst (true, n) 1)
            simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              at h3 h4
            rw [twSubst_true_one]
            simp only [HeightBand, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            omega

-- The height of a word: `a` for each letter `0`, and `-b` for each letter `1`.
def cheight (a b : ℤ) (W : List (Fin 2)) : ℤ := a * W.count 0 - b * W.count 1

-- **Heights of twisted solutions.** Let `a` and `b` be the numbers of letters `1` and `0` in the
-- two words together. The first word has height `1`, the second has height `-1`, and every prefix
-- of either has a height between `-a` and `b`.
theorem genLetters_height (p : ℕ → ℕ) (l : ℕ) :
    let U := genLetters p l 0
    let V := genLetters p l 1
    let a : ℤ := U.count 1 + V.count 1
    let b : ℤ := U.count 0 + V.count 0
    cheight a b U = 1 ∧ cheight a b V = -1 ∧
      ∀ (j : Fin 2) (k : ℕ), -a ≤ cheight a b ((genLetters p l j).take k) ∧
        cheight a b ((genLetters p l j).take k) ≤ b := by
  intro U V a b
  obtain ⟨hdet, -, -, -, -, hband⟩ := twWords_band (twistList p l)
  have hc0 : ∀ j, cnt0 (twistList p l) j = (genLetters p l j).count 0 := fun j => by
    rw [cnt0, ← genLetters_eq_twWords, (wsum_count _).1]
  have hc1 : ∀ j, cnt1 (twistList p l) j = (genLetters p l j).count 1 := fun j => by
    rw [cnt1, ← genLetters_eq_twWords, (wsum_count _).2]
  rw [hc0, hc0, hc1, hc1] at hdet
  have hch : ∀ W, cheight a b W = wsum ![a, -b] W := fun W => by
    rw [wsum_linear, (wsum_count W).1, (wsum_count W).2, cheight]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  refine ⟨?_, ?_, fun j k => ?_⟩
  · have e : cheight a b U = (U.count 0 : ℤ) * V.count 1 - U.count 1 * V.count 0 := by
      simp only [cheight, a, b]
      ring
    rw [e]
    exact hdet
  · have e : cheight a b V = -((U.count 0 : ℤ) * V.count 1 - U.count 1 * V.count 0) := by
      simp only [cheight, a, b]
      ring
    rw [e, hdet]
  · have H := hband j
    rw [hc0, hc0, hc1, hc1, ← genLetters_eq_twWords] at H
    have := H.take k
    rw [zero_add, ← hch] at this
    exact this

/-! ### A choice of exponents -/

namespace Scales

open CutNetwork

-- The length of the first word after `i` twists.
private def width (p : ℕ → ℕ) (i : ℕ) : ℕ := (genLetters p i 0).length
-- The length of the second word after `i` twists.
private def depth (p : ℕ → ℕ) (i : ℕ) : ℕ := (genLetters p i 1).length
-- The number of letters `1` in the two words after `i` twists: the step up.
def up (p : ℕ → ℕ) (i : ℕ) : ℤ :=
  ((genLetters p i 0).count 1 : ℤ) + (genLetters p i 1).count 1
-- The number of letters `0` in the two words after `i` twists: the step down.
def down (p : ℕ → ℕ) (i : ℕ) : ℤ :=
  ((genLetters p i 0).count 0 : ℤ) + (genLetters p i 1).count 0

private theorem count_length (u : List (Fin 2)) :
    (u.length : ℤ) = (u.count 0 : ℤ) + u.count 1 := by
  induction u with
  | nil => simp
  | cons i u ih =>
    fin_cases i <;> simp [ih] <;> omega

private theorem height_formula (a b : ℤ) (u : List (Fin 2)) :
    cheight a b u = (u.length : ℤ) * a - (u.count 1 : ℤ) * (a + b) := by
  rw [count_length, cheight]
  ring

-- The height of `uⁿ v`.
private theorem height_repeat (a b : ℤ) (u v : List (Fin 2)) (n : ℕ) :
    cheight a b ((List.replicate n u).flatten ++ v) = n * cheight a b u + cheight a b v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc]
    have happ (s t : List (Fin 2)) :
        cheight a b (s ++ t) = cheight a b s + cheight a b t := by
      simp only [cheight, List.count_append, Nat.cast_add]
      ring
    rw [happ, ih, Nat.cast_succ]
    ring

-- The signs of the heights of the two words go back by one twist.
private theorem previous (p : ℕ → ℕ) (a b : ℤ) (i : ℕ)
    (hu : 0 < cheight a b (genLetters p (i + 1) 0))
    (hv : cheight a b (genLetters p (i + 1) 1) < 0) :
    0 < cheight a b (genLetters p i 0) ∧ cheight a b (genLetters p i 1) < 0 := by
  by_cases he : i % 3 = 1
  · simp only [genLetters, he, ↓reduceIte, one_ne_zero, height_repeat] at hu hv
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (p i)) hv.le
    exact ⟨by omega, hv⟩
  · simp only [genLetters, he, ↓reduceIte, zero_ne_one, height_repeat] at hu hv
    have := mul_nonneg (Int.natCast_nonneg (p i)) hu.le
    exact ⟨hu, by omega⟩

-- The words after `i ≤ l` twists have a positive and a negative height for the steps after `l`
-- twists.
private theorem signs (p : ℕ → ℕ) {i l : ℕ} (hle : i ≤ l) :
    0 < cheight (up p l) (down p l) (genLetters p i 0) ∧
    cheight (up p l) (down p l) (genLetters p i 1) < 0 := by
  induction hle using Nat.decreasingInduction with
  | self =>
    obtain ⟨h₁, h₂, _⟩ := genLetters_height p l
    exact ⟨h₁.symm ▸ (by decide : (0 : ℤ) < 1), h₂.symm ▸ (by decide : (-1 : ℤ) < 0)⟩
  | of_succ i _ ih => exact previous p _ _ i ih.1 ih.2

-- The numbers of letters satisfy a determinant identity.
private theorem continuant (p : ℕ → ℕ) (i : ℕ) :
    (width p i : ℤ) * (genLetters p i 1).count 1 -
      (depth p i : ℤ) * (genLetters p i 0).count 1 = 1 := by
  have h := (genLetters_height p i).1
  rw [← h]
  unfold width depth cheight
  rw [count_length, count_length]
  ring

-- Let `i` be a multiple of three with `i + 2 ≤ l`, and let `p (i + 1)` be positive. For the steps
-- `a` and `b` after `l` twists, the period `a + b` is bounded in both directions by multiples of
-- the height `g > 0` of the first word after `i` twists.
private theorem scale_bounds (p : ℕ → ℕ) {i l : ℕ} (hi : i % 3 = 0) (hl : i + 2 ≤ l)
    (hp : 1 ≤ p (i + 1)) :
    let a := up p l
    let b := down p l
    let q := width p i
    let g := cheight a b (genLetters p i 0)
    0 < g ∧ p i * (q : ℤ) * g ≤ a + b ∧
      a + b ≤ ((p i + 1 : ℤ) * q + depth p i) * g := by
  intro a b q g
  let v := depth p i
  let h := -cheight a b (genLetters p i 1)
  let h' := -cheight a b (genLetters p (i + 1) 1)
  let g' := cheight a b (genLetters p (i + 2) 0)
  have hg : 0 < g := (signs p (by omega : i ≤ l)).1
  have hv : 0 < h' := neg_pos.mpr (signs p (by omega : i + 1 ≤ l)).2
  have hu : 0 < g' := (signs p hl).1
  have h₁ : h = h' + p i * g := by
    simp only [h, h', genLetters, hi, zero_ne_one, ↓reduceIte, height_repeat, g]
    ring
  have h₂ : g = g' + p (i + 1) * h' := by
    unfold g' h' g
    rw [show i + 2 = (i + 1) + 1 by rfl, genLetters]
    simp only [show (i + 1) % 3 = 1 by omega, ↓reduceIte, height_repeat]
    rw [show genLetters p (i + 1) 0 = genLetters p i 0 by simp [genLetters, hi]]
    ring
  have h₃ : h' ≤ g := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ p (i + 1) by exact_mod_cast hp) hv.le
    rw [one_mul] at this
    omega
  have e : a + b = (q : ℤ) * h + v * g := by
    have hc : (q : ℤ) * (genLetters p i 1).count 1 -
        (v : ℤ) * (genLetters p i 0).count 1 = 1 := continuant p i
    calc
      _ = ((q : ℤ) * (genLetters p i 1).count 1 - (v : ℤ) * (genLetters p i 0).count 1) *
          (a + b) := by rw [hc, one_mul]
      _ = _ := by simp only [h, g, height_formula, q, v, depth, width]; ring
  refine ⟨hg, ?_, ?_⟩
  · rw [e, h₁, mul_add, mul_comm (p i : ℤ), mul_assoc]
    have := mul_nonneg (Int.natCast_nonneg q) hv.le
    have := mul_nonneg (Int.natCast_nonneg v) hg.le
    omega
  · calc
      a + b = (q : ℤ) * (h' + p i * g) + v * g := by rw [← h₁, ← e]
      _ ≤ (q : ℤ) * (g + p i * g) + v * g := by
        exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left h₃ _) (by omega)) _
      _ = _ := by unfold v; ring

-- In the same situation, if the exponent `p i` and the length of the first word after `i` twists
-- are large, then short combinations of the steps that are close to zero are zero.
private theorem scale_gap (p : ℕ → ℕ) {i l M : ℕ} (hi : i % 3 = 0) (hl : i + 2 ≤ l)
    (hp : 1 ≤ p (i + 1)) (hlarge : 5 * (2 * M + 2) < p i)
    (hwide : 2 * M + 2 < width p i) :
    let a := up p l
    let b := down p l
    let g := cheight a b (genLetters p i 0)
    Gap a b (2 * g + 2) M := by
  intro a b g
  let q := width p i
  let y : ℤ := (genLetters p i 0).count 1
  have hg : 0 < g := (scale_bounds p hi hl hp).1
  have hs : (p i : ℤ) * q * g ≤ a + b := (scale_bounds p hi hl hp).2.1
  have hq : 2 * (M : ℤ) + 2 < q := by exact_mod_cast hwide
  have hq' : (1 : ℤ) ≤ q := by omega
  refine gap_of_approx (p := y) (g := g) hq ?_ (height_formula _ _ _).symm ?_
  · refine ⟨-(depth p i : ℤ), (genLetters p i 1).count 1, ?_⟩
    rw [← continuant p i]
    unfold y q
    ring
  · rw [abs_of_pos hg]
    have H : (q : ℤ) * (2 * g + 2) + g ≤ 5 * q * g := by
      have h := mul_le_mul_of_nonneg_left (show 2 * g + 2 ≤ 4 * g by omega) (by omega : (0:ℤ) ≤ q)
      have hu := mul_le_mul_of_nonneg_right hq' hg.le
      rw [one_mul] at hu
      calc
        _ ≤ (q : ℤ) * (4 * g) + q * g := add_le_add h hu
        _ = _ := by ring
    have h₁ : 5 * (2 * (M : ℤ) + 2) < p i := by exact_mod_cast hlarge
    calc
      _ ≤ (2 * (M : ℤ) + 2) * (5 * q * g) := mul_le_mul_of_nonneg_left H (by omega)
      _ = 5 * (2 * (M : ℤ) + 2) * q * g := by ring
      _ < (p i : ℤ) * q * g := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₁ (by omega)) hg
      _ ≤ a + b := hs

-- The number of vertices allowed at a scale.
def cap (K S : ℕ) := K * K * (S + 2)

-- The next exponent, a bound for the lengths of the words, and the current scale.
def state (K seed : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (seed, 2, K)
  | i + 1 =>
    let t := state K seed i
    let B := (t.1 + 1) * t.2.1
    let S := if i % 3 = 0 then 4 * t.2.2 + 1 + K * (B * B + 2) else t.2.2
    (t.1 + 1 + 5 * (2 * cap K S + 2), B, S)

-- The exponents.
def powers (K seed i : ℕ) := (state K seed i).1
-- A bound for the lengths of the two words.
private def wide (K seed i : ℕ) := (state K seed i).2.1
-- The scales.
def small (K seed i : ℕ) := (state K seed i).2.2

private theorem wide_next (K seed i : ℕ) :
    wide K seed (i + 1) = (powers K seed i + 1) * wide K seed i := by
  rw [wide, state]; rfl

private theorem small_next (K seed i : ℕ) : small K seed (i + 1) =
    if i % 3 = 0 then 4 * small K seed i + 1 + K * (wide K seed (i + 1) * wide K seed (i + 1) + 2)
    else small K seed i := by
  rw [wide_next, small, state]; rfl

theorem powers_next (K seed i : ℕ) : powers K seed (i + 1) =
    powers K seed i + 1 + 5 * (2 * cap K (small K seed (i + 1)) + 2) := by
  rw [powers, state]; rfl

private theorem width_depth (p : ℕ → ℕ) (i : ℕ) :
    width p (i + 1) = (if i % 3 = 1 then p i * depth p i + width p i else width p i) ∧
    depth p (i + 1) = (if i % 3 = 1 then depth p i else p i * width p i + depth p i) := by
  have rep (n : ℕ) (u : List (Fin 2)) : (List.replicate n u).flatten.length = n * u.length := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul,
        Nat.add_comm]
  by_cases hi : i % 3 = 1 <;> simp only [width, depth, genLetters, hi, ↓reduceIte, zero_ne_one,
    one_ne_zero, List.length_append, rep, and_self]

-- The words are nonempty, and `wide` bounds their lengths.
private theorem capacity (K seed i : ℕ) :
    let p := powers K seed
    1 ≤ width p i ∧ 1 ≤ depth p i ∧ width p i + depth p i ≤ wide K seed i := by
  intro p
  induction i with
  | zero => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ i ih =>
    obtain ⟨hx, hy, hb⟩ := ih
    rw [(width_depth p i).1, (width_depth p i).2, wide_next, Nat.succ_mul]
    have h₁ := Nat.mul_le_mul_left (p i) (show width p i ≤ wide K seed i by omega)
    have h₂ := Nat.mul_le_mul_left (p i) (show depth p i ≤ wide K seed i by omega)
    change _ ∧ _ ∧ _ ≤ p i * wide K seed i + wide K seed i
    split_ifs <;> omega

-- The exponents at `3, 6, 9, …` meet the conditions of `scale_gap`.
private theorem scale_ready (K seed k : ℕ) :
    let i := 3 * (k + 1)
    let M := cap K (small K seed i)
    let p := powers K seed
    5 * (2 * M + 2) < p i ∧ 2 * M + 2 < width p i ∧ 1 ≤ p (i + 1) := by
  intro i M p
  have h₀ : i = 3 * k + 2 + 1 := by unfold i; omega
  have h₁ : small K seed i = small K seed (3 * k + 1) := by
    rw [h₀, small_next, ite_eq_right (by omega : (3 * k + 2) % 3 ≠ 0),
      show 3 * k + 2 = 3 * k + 1 + 1 by rfl, small_next,
      ite_eq_right (by omega : (3 * k + 1) % 3 ≠ 0)]
  have h₂ : 5 * (2 * M + 2) < p (3 * k + 1) := by
    unfold M p
    rw [h₁, powers_next]
    omega
  have h₃ : width p i = p (3 * k + 1) * depth p (3 * k + 1) + width p (3 * k + 1) := by
    rw [h₀, (width_depth _ _).1, ite_eq_right (by omega : (3 * k + 2) % 3 ≠ 1),
      show 3 * k + 2 = 3 * k + 1 + 1 by rfl, (width_depth _ _).1,
      ite_eq_left (by omega : (3 * k + 1) % 3 = 1)]
  have h₄ : p (3 * k + 1) ≤ p (3 * k + 1) * depth p (3 * k + 1) :=
    Nat.le_mul_of_pos_right _ (capacity K seed _).2.1
  refine ⟨?_, by omega, ?_⟩
  · unfold M p
    rw [h₀, powers_next]
    omega
  · unfold p
    rw [powers_next]
    omega

-- A list of at most `K` numbers misses one of `K + 1` successive intervals.
private theorem vacant {K : ℕ} (L : List ℕ) (hL : L.length ≤ K) (s : ℕ → ℕ)
    (h : Monotone s) : ∃ k ≤ K, ∀ n ∈ L, n ≤ s k ∨ s (k + 1) ≤ n := by
  by_contra! hbad
  have hv (i : Fin (K + 1)) : ∃ j : Fin L.length, s i < L[j] ∧ L[j] < s (i + 1) := by
    obtain ⟨n, hn, h₁, h₂⟩ := hbad i (by omega)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hn
    exact ⟨⟨j, hj⟩, h₁, h₂⟩
  choose f hf using hv
  have hne (i j : Fin (K + 1)) (hlt : i < j) : f i ≠ f j := by
    intro he
    have hu := (hf i).2
    rw [he] at hu
    exact not_lt_of_ge (h (show i.val + 1 ≤ j.val from hlt)) ((hf j).1.trans hu)
  have hi : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with hl | hl | hl
    · exact (hne i j hl he).elim
    · exact hl
    · exact (hne j i hl he.symm).elim
  have he := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin, Fintype.card_fin] at he
  omega

-- If a word `w` with `T ≤ K * (|w| + 2)` keeps the heights between `-a` and `b` from the starts `u`
-- and `v`, then `u` and `v` differ by at most `ε`.
def Shared (a b : ℤ) (K T : ℕ) (ε : ℤ) : Prop :=
  ∀ (w : List (Fin 2)) (u v : ℤ), T ≤ K * (w.length + 2) →
    (∀ j ≤ w.length, -a ≤ u + cheight a b (w.take j) ∧ u + cheight a b (w.take j) ≤ b) →
    (∀ j ≤ w.length, -a ≤ v + cheight a b (w.take j) ∧ v + cheight a b (w.take j) ≤ b) →
    |u - v| ≤ ε

-- For the exponents `powers K seed` and the steps after `l` twists, `Shared` holds with the
-- threshold `small K seed (i + 1)`, for every multiple `i` of three with `i + 2 ≤ l`. Here `ε` is
-- one more than the height of the first word after `i` twists.
private theorem scale_shared (K seed : ℕ) {i l : ℕ} (hi : i % 3 = 0) (hl : i + 2 ≤ l) :
    let p := powers K seed
    let a := up p l
    let b := down p l
    let g := cheight a b (genLetters p i 0)
    Shared a b K (small K seed (i + 1)) (g + 1) := by
  intro p a b g w u v hw hu hv
  have hp : 1 ≤ p (i + 1) := by unfold p; rw [powers_next]; omega
  obtain ⟨hg, _, hper⟩ := scale_bounds p hi hl hp
  change 0 < g at hg
  let q := width p i
  let m := (p i + 1) * q + depth p i
  have h₁ : m ≤ wide K seed (i + 1) := by
    obtain ⟨_, _, ht⟩ := capacity K seed i
    have hr := Nat.mul_le_mul_left (p i + 1) ht
    rw [wide_next]
    change m ≤ (p i + 1) * wide K seed i
    apply le_trans _ hr
    unfold m q
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
  have h₂ : q ≤ wide K seed (i + 1) := by
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (p i)))
      ((Nat.le_add_right _ _).trans h₁)
  have hlen : m * q ≤ w.length := by
    have hmul := Nat.mul_le_mul h₁ h₂
    rw [small_next, ite_eq_left hi] at hw
    by_contra! hbad
    have := Nat.mul_le_mul_left K (Nat.add_le_add_right (hbad.le.trans hmul) 2)
    omega
  have hmod : (q : ℤ) * a ≡ g [ZMOD a + b] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-((genLetters p i 0).count 1 : ℤ), ?_⟩
    unfold g q width
    rw [height_formula]
    ring
  have hm : a + b ≤ (m : ℤ) * |g| := by
    rw [abs_of_pos hg]
    unfold m
    push_cast
    exact hper
  have hstep (j : ℕ) (hj : j < m * q) :
      cheight a b (w.take (j + 1)) = cheight a b (w.take j) + a ∨
      cheight a b (w.take (j + 1)) = cheight a b (w.take j) - b := by
    have hj' := hj.trans_le hlen
    rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some]
    generalize w[j] = t
    fin_cases t
    · left; simp [cheight, List.count_append]; ring
    · right; simp [cheight, List.count_append]; ring
  exact (long_match hmod hm (fun j => cheight a b (w.take j)) (by simp [cheight])
    hstep (fun j hj => hu j (hj.trans hlen)) (fun j hj => hv j (hj.trans hlen))).trans
      (by rw [abs_of_pos hg]; omega)

-- After `l` twists, both steps are positive, and the step up is invertible modulo the period. For
-- every list of at most `K` lengths there are `S ≥ K (p 0 + 1)` and `T ≥ 4 S` such that no length
-- lies strictly between them. For at most `K² (S + 2)` vertices, the period is larger than their
-- number plus one, and short combinations of the steps that are close to zero are zero. Moreover,
-- `Shared` holds for `T`.
def GoodScale (K : ℕ) (p : ℕ → ℕ) (l : ℕ) : Prop :=
  let a := up p l
  let b := down p l
  0 < a ∧ 0 < b ∧ (∃ c : ℤ, c * a ≡ 1 [ZMOD a + b]) ∧
  ∀ L : List ℕ, L.length ≤ K → ∃ S T : ℕ, ∃ ε : ℤ,
    K * (p 0 + 1) ≤ S ∧ 4 * S ≤ T ∧ (∀ n ∈ L, n ≤ S ∨ T ≤ n) ∧ 1 ≤ ε ∧
    (∀ M ≤ K * K * (S + 2), Gap a b (2 * ε) M ∧ (M : ℤ) + 1 < a + b) ∧ Shared a b K T ε

-- The exponents `powers K seed` have good scales.
theorem good_powers (K seed : ℕ) : GoodScale K (powers K seed) (3 * (K + 3)) := by
  unfold GoodScale
  intro a b
  let p := powers K seed
  let l := 3 * (K + 3)
  have hpos := signs p (Nat.zero_le l)
  have ha : 0 < a := by simpa [a, l, p, genLetters, cheight] using hpos.1
  have hb : 0 < b := by simpa [b, l, p, genLetters, cheight] using hpos.2
  refine ⟨ha, hb, ⟨width p l, ?_⟩, ?_⟩
  · have h : cheight a b (genLetters p l 0) = 1 := (genLetters_height p l).1
    rw [Int.modEq_iff_dvd, ← h, height_formula]
    exact ⟨-((genLetters p l 0).count 1 : ℤ), by unfold width; ring⟩
  · intro L hL
    have hs : Monotone (small K seed) := by
      apply monotone_nat_of_le_succ
      intro n
      rw [small_next]
      split <;> omega
    obtain ⟨k, hk, hv⟩ := vacant L hL (fun i => small K seed (3 * (i + 1)))
      (fun i j hij => hs (by omega))
    let i := 3 * (k + 1)
    have hi : i % 3 = 0 := by unfold i; omega
    have hl : i + 2 ≤ l := by unfold i l; omega
    have hsame : small K seed (3 * (k + 1 + 1)) = small K seed (i + 1) := by
      rw [show 3 * (k + 1 + 1) = i + 2 + 1 by unfold i; omega, small_next,
        ite_eq_right (by omega : (i + 2) % 3 ≠ 0), show i + 2 = i + 1 + 1 by rfl,
        small_next, ite_eq_right (by omega : (i + 1) % 3 ≠ 0)]
    obtain ⟨hlg, hw, hp⟩ := scale_ready K seed k
    let g := cheight a b (genLetters p i 0)
    obtain ⟨hg, hsize, _⟩ := scale_bounds p hi hl hp
    have hg' : 0 < g := hg
    have hfirst : K * (powers K seed 0 + 1) ≤ small K seed i := by
      apply le_trans _ (hs (by unfold i; omega : 0 + 1 ≤ i))
      rw [small_next, ite_eq_left (by decide : 0 % 3 = 0)]
      have hw₀ : wide K seed (0 + 1) = (powers K seed 0 + 1) * 2 := wide_next _ _ _
      have hww := Nat.le_mul_of_pos_right (wide K seed (0 + 1))
        (show 0 < wide K seed (0 + 1) by omega)
      apply le_trans _ (Nat.le_add_left _ _)
      exact Nat.mul_le_mul_left _ (by omega)
    refine ⟨small K seed i, small K seed (i + 1), g + 1, hfirst, ?_,
      fun n hn => ?_, by omega, fun M hM => ?_, scale_shared K seed hi hl⟩
    · rw [small_next, ite_eq_left hi]; omega
    · rw [← hsame]; exact hv n hn
    · change M ≤ cap K (small K seed i) at hM
      change 2 * cap K (small K seed i) + 2 < width p i at hw
      change 5 * (2 * cap K (small K seed i) + 2) < p i at hlg
      constructor
      · rw [mul_add, mul_one]
        exact scale_gap p hi hl hp (by omega) (by omega)
      · have hsz : (width p i : ℤ) ≤ a + b := by
          apply le_trans _ hsize
          apply le_trans _ (le_mul_of_one_le_right
            (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (by omega))
          exact le_mul_of_one_le_left (by omega) (by omega)
        omega

end Scales

end MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal
