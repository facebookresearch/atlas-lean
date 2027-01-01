/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffTerminalPositions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Fibonacci automaticity of the Komak sequence

A five-state automaton computes the Komak sequence from its greedy Fibonacci digits.
The proof tracks two adjacent Fibonacci valuations and the sign of their golden-ratio error.

## References

* Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions
  or Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6,
  Proposition 6.
-/

namespace MetaMathlibExt

@[expose] public section

private noncomputable abbrev phi := Real.goldenRatio
private noncomputable abbrev alpha : ℝ := phi - 1
private noncomputable abbrev cap : ℝ := 2 - phi
private def delta (q : Fin 5) (b : Bool) : Fin 5 :=
  if b then ![1, 3, 1, 3, 3] q else ![0, 2, 3, 4, 3] q
private def output : Fin 5 → ℕ := ![1, 0, 1, 1, 0]
private def state (w : List Bool) : Fin 5 := w.foldl delta 0
private noncomputable def error (p : ℕ × ℕ) : ℝ := p.2 - phi * p.1
private theorem state_append (w : List Bool) (b : Bool) :
    state (w ++ [b]) = delta (state w) b := by simp [state, List.foldl_append]
private theorem error_read (p : ℕ × ℕ) (b : Bool) :
    error (fibValuePairStep p b) = (1 - phi) * error p + if b then cap else 0 := by
  cases b <;> simp only [fibValuePairStep, error, Bool.false_eq_true, ite_false, ite_true,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_zero]
  all_goals linear_combination -(p.1 : ℝ) * Real.goldenRatio_sq
private theorem transform_bounds (e : ℝ) (b : Bool) (hb : -cap < e ∧ e < alpha) :
    -cap < (1 - phi) * e + (if b then cap else 0) ∧
      (1 - phi) * e + (if b then cap else 0) < alpha := by
  have hd : 1 - phi < 0 := by linarith [Real.one_lt_goldenRatio]
  have hl := mul_lt_mul_of_neg_left hb.2 hd
  have hu := mul_lt_mul_of_neg_left hb.1 hd
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero]
  all_goals dsimp [alpha, cap, phi] at *
  all_goals constructor <;> nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio,
    Real.goldenRatio_lt_two]
private theorem error_bounds (w : List Bool) :
    -cap < error (fibValuePair w) ∧ error (fibValuePair w) < alpha := by
  obtain ⟨h1, h2⟩ := fibValuePair_snd_sub_goldenRatio_mul_fst_mem_Ioo w
  exact ⟨by simp only [cap, error, phi]; linarith, h2⟩
private theorem error_small (p : ℕ × ℕ) (h : -cap < error p ∧ error p < alpha) :
    -1 < error p ∧ error p < 1 := by
  dsimp [alpha, cap, phi] at h
  constructor <;> linarith [h.1, h.2, Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]
private theorem read_bounds (p : ℕ × ℕ) (b : Bool)
    (h : -cap < error p ∧ error p < alpha) :
    -cap < error (fibValuePairStep p b) ∧ error (fibValuePairStep p b) < alpha := by
  rw [error_read]
  exact transform_bounds _ _ h
private noncomputable abbrev A (n : ℕ) : ℕ := ⌊(n : ℝ) * phi⌋₊
private noncomputable abbrev B (n : ℕ) : ℕ := ⌊(n : ℝ) * phi ^ 2⌋₊
private theorem B_eq (n : ℕ) : B n = A n + n := by
  rw [B, Real.goldenRatio_sq, mul_add, mul_one,
    Nat.floor_add_natCast (mul_nonneg n.cast_nonneg Real.goldenRatio_pos.le)]
private theorem B_spacing (i j : ℕ) (h : i < j) : B i + 2 ≤ B j := by
  have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have hp : 2 ≤ phi ^ 2 := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hm : (i : ℝ) * phi ^ 2 + 2 ≤ (j : ℝ) * phi ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg phi)]
  have hf := Nat.floor_mono hm
  have hadd := Nat.floor_add_natCast (mul_nonneg i.cast_nonneg (sq_nonneg phi)) 2
  norm_num only [Nat.cast_ofNat] at hadd
  rw [hadd] at hf
  exact hf
private theorem B_mono (i j : ℕ) (h : i ≤ j) : B i ≤ B j :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg phi))
private theorem komak_flip (n m : ℕ) (hm : m < n) (he : A n = B m + 1) :
    komakG n = 1 - komakG m := by
  have hex : ∃ k < n, A n = B k + 1 := ⟨m, hm, he⟩
  have hfind : Nat.find hex = m := by
    have hf := (Nat.find_spec hex).2
    rcases lt_trichotomy (Nat.find hex) m with h | h | h
    · have := B_spacing _ _ h
      omega
    · exact h
    · have := B_spacing _ _ h
      omega
  rw [komakG.eq_1, dite_eq_left hex, hfind]
private theorem komak_gap (n k : ℕ) (hl : B k + 1 < A n)
    (hu : A n < B (k + 1) + 1) : komakG n = 1 := by
  have hex : ¬∃ m < n, A n = B m + 1 := by
    rintro ⟨m, _, hm⟩
    by_cases h : m ≤ k
    · have := B_mono _ _ h
      omega
    · have := B_mono (k + 1) m (by omega)
      omega
  rw [komakG.eq_1, dite_eq_right hex]
private theorem A_pos (n s : ℕ) (hs : 0 < s)
    (h : 0 < error (n, s) ∧ error (n, s) < 1) : A n + 1 = s := by
  dsimp [error] at h
  have he : A n = s - 1 := by
    apply (Nat.floor_eq_iff (mul_nonneg n.cast_nonneg Real.goldenRatio_pos.le)).mpr
    have hc : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc]
    constructor <;> nlinarith [h.1, h.2]
  omega
private theorem A_neg (n s : ℕ)
    (h : -1 < error (n, s) ∧ error (n, s) < 0) : A n = s := by
  dsimp [error] at h
  apply (Nat.floor_eq_iff (mul_nonneg n.cast_nonneg Real.goldenRatio_pos.le)).mpr
  constructor <;> nlinarith [h.1, h.2]
/-- If the error of `(n, s)` lies strictly between `-cap` and `alpha`, then reading the digit `1`
gives a pair with positive error, and `A (s + 1) + 1 = n + s + 2`, where `A k` is the floor of
`k * phi`. -/
private theorem read_true (n s : ℕ) (hb : -cap < error (n, s) ∧ error (n, s) < alpha) :
    0 < error (fibValuePairStep (n, s) true) ∧ A (s + 1) + 1 = n + s + 2 := by
  have h1 : 0 < error (fibValuePairStep (n, s) true) := by
    rw [error_read, ite_eq_left rfl]
    have h := mul_lt_mul_of_neg_left hb.2 (by linarith [Real.one_lt_goldenRatio] : 1 - phi < 0)
    dsimp [alpha, cap, phi] at *
    nlinarith [Real.goldenRatio_sq]
  exact ⟨h1, A_pos (s + 1) (n + s + 2) (by omega)
    ⟨h1, (error_small _ (read_bounds (n, s) true hb)).2⟩⟩
private theorem step_positive (n s : ℕ) (hns : n < s)
    (he : 0 < error (n, s)) (hb : -cap < error (n, s) ∧ error (n, s) < alpha)
    (h0 : error (fibValuePairStep (n, s) false) < 0) (hs1 : A (s + 1) + 1 = n + s + 2) :
    komakG s = 1 - komakG n ∧ komakG (s + 1) = 1 := by
  have hf := A_pos n s (by omega) ⟨he, (error_small _ hb).2⟩
  have hs := A_neg s (n + s) ⟨(error_small _ (read_bounds (n, s) false hb)).1, h0⟩
  have hB := B_eq n
  have hB' := B_spacing n (n + 1) (by omega)
  exact ⟨komak_flip s n hns (by omega), komak_gap (s + 1) n (by omega) (by omega)⟩
private theorem step_negative (n s : ℕ) (hn : 0 < n) (hns : n < s)
    (he : error (n, s) < 0) (hb : -cap < error (n, s) ∧ error (n, s) < alpha)
    (h0 : 0 < error (fibValuePairStep (n, s) false)) (hs1 : A (s + 1) + 1 = n + s + 2) :
    komakG s = 1 ∧ komakG (s + 1) = 1 - komakG n := by
  have hf := A_neg n s ⟨(error_small _ hb).1, he⟩
  have hs := A_pos s (n + s) (by omega) ⟨h0, (error_small _ (read_bounds (n, s) false hb)).2⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have hp : A m = t := by
    apply A_neg
    dsimp [error, cap, phi] at he hb ⊢
    push_cast at he hb
    constructor <;>
      nlinarith [hb.1, Real.goldenRatio_sq, Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]
  have hB := B_eq m
  have hB' := B_eq (m + 1)
  exact ⟨komak_gap (t + 2) m (by omega) (by omega), komak_flip _ (m + 1) (by omega) (by omega)⟩
private def Spec (p : ℕ × ℕ) (q : Fin 5) : Prop :=
  if q = 0 then p = (0, 0)
  else 0 < p.1 ∧ p.1 < p.2 ∧
    (if q = 1 ∨ q = 3 then 0 < error p else error p < 0) ∧ komakG p.1 = output q
private theorem spec_read (p : ℕ × ℕ) (q : Fin 5) (b : Bool)
    (hb : -cap < error p ∧ error p < alpha) (h : Spec p q) :
    Spec (fibValuePairStep p b) (delta q b) := by
  rcases p with ⟨n, s⟩
  fin_cases q
  · simp only [Spec] at h
    cases h
    cases b <;> simp [Spec, fibValuePairStep, delta, output, error, komakG_one,
      Real.goldenRatio_lt_two]
  all_goals
    simp only [Spec] at h
    obtain ⟨hn, hns, he, hg⟩ := h
    obtain ⟨hr1, hs1⟩ := read_true n s hb
    have hd : 1 - phi < 0 := by linarith [Real.one_lt_goldenRatio]
    have hr0 : error (fibValuePairStep (n, s) false) = (1 - phi) * error (n, s) := by
      simp [error_read]
    -- The error is positive in states 1 and 3 and negative in states 2 and 4.
    first
    | have hr := hr0.trans_lt (mul_neg_of_neg_of_pos hd he)
      have hg' := step_positive n s hns he hb hr hs1
    | have hr := (mul_pos_of_neg_of_neg hd he).trans_eq hr0.symm
      have hg' := step_negative n s hn hns he hb hr hs1
    cases b <;> simp_all [Spec, delta, output, fibValuePairStep]
    omega
private theorem state_spec (w : List Bool) : Spec (fibValuePair w) (state w) := by
  induction w using List.reverseRecOn with
  | nil => simp [Spec, fibValuePair, state]
  | append_singleton w b ih =>
    rw [fibValuePair_append_singleton, state_append]
    exact spec_read _ _ _ (error_bounds w) ih
private theorem word_correct (w : List Bool) : komakG (fibValuePair w).1 = output (state w) := by
  have h := state_spec w
  by_cases hq : state w = 0
  · simp [Spec, hq] at h
    simp [h, hq, output, komakG_zero]
  · exact ((ite_eq_right hq).mp h).2.2.2

/-- **The Komak sequence $g$ is Fibonacci-automatic.** The sequence $g$ of Komak et al. is
Fibonacci-automatic.

Only the existence of an automaton is asserted; the explicit automaton that the source draws
for $g$ is not part of the statement.

Source: Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions
or Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6,
Proposition 6 (`jis-2026-26.1.6-prop-6`). -/
public theorem isFibonacciAutomatic_komakG : IsFibonacciAutomatic komakG := by
  refine ⟨Fin 5, inferInstance, delta, 0, output, ?_⟩
  intro n
  simpa only [fibValuePair_fibRep_fst, state] using word_correct (fibRep n)

end

end MetaMathlibExt
