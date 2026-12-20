/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffTerminalPositions
import MathlibExt.Combinatorics.WythoffMexGoldenRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# A Fibonacci automaton for the level-three Wythoff pairs

Write `a` and `b` for the two mex sequences. Exactly `a j` lower coordinates precede `b j`:
there are `b j - 4` coordinates before it, of which `j` are upper coordinates. Consequently,
`a k = k + 4 + t`, where `t` is the number of lower coordinates at most `k`.

A Fibonacci prefix has value `n` and shifted value `s`. Appending a digit `d` replaces these by
`s + d` and `n + s + 2*d`. Once `n ≥ 5`, the automaton bounds the four lower coordinates
immediately preceding index `n`, relative to `s`. The counting identity transfers these bounds
to the next prefix. Its first bound is exact and gives the output.
-/

namespace MetaMathlibExt

namespace WythoffThree

local notation "a" => wythoffMexA 3
local notation "b" => wythoffMexB 3

-- A cut at an actual term of a strictly increasing sequence determines its index.
private theorem cut_at {f : ℕ → ℕ} (hm : StrictMono f) {i t : ℕ}
    (h : ∀ k, f k < f i ↔ k < t) : t = i := by
  have h₁ := h i
  have h₂ := h t
  rw [hm.lt_iff_lt] at h₁ h₂
  omega

-- In [4,v) the two increasing sequences have initial segments of lengths i and j.
private theorem cuts (v : ℕ) (hv : 4 ≤ v) : ∃ i j : ℕ, v = i + j + 4 ∧
    (∀ k, a k < v ↔ k < i) ∧ (∀ k, b k < v ↔ k < j) := by
  obtain ⟨ha, hb, cover, disj, _, _⟩ := wythoffMex_properties 3 (by decide)
  induction v, hv using Nat.le_induction with
  | base =>
    refine ⟨0, 0, rfl, fun k => ?_, fun k => ?_⟩
    · have := (cover (a k)).2 (Or.inl ⟨k, rfl⟩)
      omega
    · have := (cover (b k)).2 (Or.inr ⟨k, rfl⟩)
      omega
  | succ v hv ih =>
    obtain ⟨i, j, he, hi, hj⟩ := ih
    rcases (cover v).1 (by omega) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hit : i = t := cut_at ha (by simpa only [ht] using hi)
      subst i
      refine ⟨t + 1, j, by omega, fun k => ?_, fun k => ?_⟩
      · rw [Nat.lt_succ_iff, ← ht, ha.le_iff_le, Nat.lt_succ_iff]
      · have := hj k
        have := disj t k
        omega
    · have hit : j = t := cut_at hb (by simpa only [ht] using hj)
      subst j
      refine ⟨i, t + 1, by omega, fun k => ?_, fun k => ?_⟩
      · have := hi k
        have := disj k t
        omega
      · rw [Nat.lt_succ_iff, ← ht, hb.le_iff_le, Nat.lt_succ_iff]

private theorem below_upper (k j : ℕ) : a k < b j ↔ k < a j := by
  have hp := wythoffMex_properties 3 (by decide)
  have hv := (hp.2.2.1 (b j)).2 (Or.inr ⟨j, rfl⟩)
  obtain ⟨i, t, he, hi, ht⟩ := cuts (b j) (by omega)
  have := cut_at hp.2.1 ht
  have : b j = a j + j + 4 := by unfold wythoffMexB; omega
  have : i = a j := by omega
  simpa only [this] using hi k

private theorem rank_bounds (k : ℕ) : k + 4 ≤ a k ∧ ∀ j,
    (a j ≤ k → k + j + 5 ≤ a k) ∧ (k < a j → a k ≤ k + j + 4) := by
  have hp := wythoffMex_properties 3 (by decide)
  have hv := (hp.2.2.1 (a k)).2 (Or.inl ⟨k, rfl⟩)
  obtain ⟨i, t, he, hi, ht⟩ := cuts (a k) (by omega)
  have := cut_at hp.1 hi
  refine ⟨by omega, fun j => ?_⟩
  have := ht j
  have := below_upper k j
  have := hp.2.2.2.1 k j
  constructor <;> omega

private theorem initial : a 0 = 4 ∧ a 1 = 5 ∧ a 2 = 6 ∧ a 3 = 7 ∧
    a 4 = 9 ∧ a 5 = 11 ∧ a 6 = 13 := by
  have h₀ : a 0 = 4 := wythoffMexA_zero 3
  have small (k : ℕ) (hk : k < 4) : a k = k + 4 := by
    have hle := ((rank_bounds k).2 0).2 (show k < a 0 by omega)
    have hge := (rank_bounds k).1
    omega
  have h₁ := small 1 (by decide)
  have h₂ := small 2 (by decide)
  have h₃ := small 3 (by decide)
  have later (k j : ℕ) (h : a j ≤ k) (h' : k < a (j + 1)) : a k = k + j + 5 := by
    have := ((rank_bounds k).2 j).1 h
    have := ((rank_bounds k).2 (j + 1)).2 h'
    omega
  exact ⟨h₀, h₁, h₂, h₃, later 4 0 (by omega) (show 4 < a 1 by omega),
    later 5 1 (by omega) (show 5 < a 2 by omega), later 6 2 (by omega) (show 6 < a 3 by omega)⟩

private def delta (q : Fin 12) (d : Bool) : Fin 12 :=
  if d then ![1, 0, 4, 6, 0, 8, 0, 11, 0, 6, 11, 0] q
  else ![0, 2, 3, 5, 7, 7, 9, 10, 10, 5, 10, 7] q

private def out : Fin 12 → ℕ := ![1, 2, 2, 1, 0, 1, 1, 2, 1, 2, 1, 1]

private def read (p : ℕ × ℕ) (d : Bool) : ℕ × ℕ :=
  (p.2 + d.toNat, p.1 + p.2 + 2 * d.toNat)

private def small : Fin 12 → ℕ × ℕ :=
  ![(0, 0), (1, 2), (2, 3), (3, 5), (4, 7), 0, 0, 0, 0, 0, 0, 0]

-- Column i bounds a(n-i-1) + 4 - s. Only the last column can be inexact.
private def lo : Fin 12 → Fin 4 → ℕ :=
  ![0, 0, 0, 0, 0, ![5, 3, 2, 0], ![5, 3, 1, 0], ![6, 4, 2, 0],
    ![5, 4, 2, 0], ![6, 4, 3, 1], ![5, 4, 2, 0], ![5, 3, 2, 0]]

private def hi (q : Fin 12) (i : Fin 4) : ℕ :=
  lo q i + if i = 3 ∧ (q = 5 ∨ q = 7 ∨ q = 10) then 1 else 0

private def hiFive (q : Fin 12) (i : Fin 5) : ℕ :=
  if h : i.val < 4 then hi q ⟨i, h⟩ else 0

private def Window (p : ℕ × ℕ) (q : Fin 12) : Prop :=
  5 ≤ p.1 ∧ p.1 ≤ p.2 ∧ ∀ i : Fin 4,
    p.2 + lo q i ≤ a (p.1 - (i.val + 1)) + 4 ∧
    a (p.1 - (i.val + 1)) + 4 ≤ p.2 + hi q i

private def Spec (p : ℕ × ℕ) (q : Fin 12) : Prop :=
  if q.val < 5 then p = small q else Window p q

-- For each new bound, l and u select old coordinates on opposite sides of the index.
private theorem brackets : ∀ (q : Fin 12) (d : Bool), 5 ≤ q.val → delta q d ≠ 0 →
    5 ≤ (delta q d).val ∧ ∀ i : Fin 4, ∃ (l : Fin 5) (u : Fin 4),
      hiFive q l + i.val + 1 ≤ 4 + d.toNat ∧ 4 + d.toNat < lo q u + i.val + 1 ∧
      d.toNat + lo (delta q d) i + i.val + l.val ≤ 7 ∧
      6 ≤ d.toNat + hi (delta q d) i + i.val + u.val := by decide

private theorem window_step (n s : ℕ) (q : Fin 12) (d : Bool) (hq : 5 ≤ q.val)
    (hd : delta q d ≠ 0) (w : Window (n, s) q) : Spec (read (n, s) d) (delta q d) := by
  obtain ⟨hn, hns, rows⟩ := w
  change 5 ≤ n at hn
  change n ≤ s at hns
  change ∀ i : Fin 4, s + lo q i ≤ a (n - (i.val + 1)) + 4 ∧
    a (n - (i.val + 1)) + 4 ≤ s + hi q i at rows
  have top (l : Fin 5) : a (n - (l.val + 1)) + 4 ≤ s + hiFive q l := by
    unfold hiFive
    split_ifs with h
    · exact (rows ⟨l, h⟩).2
    · have hl : l.val = 4 := by omega
      have hlast : hi q 3 ≤ 1 := (by decide : ∀ q : Fin 12, hi q 3 ≤ 1) q
      have hrow := (rows 3).2
      have hm := (wythoffMex_properties 3 (by decide)).1 (show n - 5 < n - 4 by omega)
      change a (n - 5) < a (n - 4) at hm
      change a (n - 4) + 4 ≤ s + hi q 3 at hrow
      rw [hl]
      change a (n - 5) + 4 ≤ s + 0
      omega
  obtain ⟨hq', hb⟩ := brackets q d hq hd
  rw [Spec, ite_eq_right (by omega)]
  change 5 ≤ s + d.toNat ∧ s + d.toNat ≤ n + s + 2 * d.toNat ∧ _
  refine ⟨by omega, by omega, fun i => ?_⟩
  obtain ⟨l, u, h₁, h₂, h₃, h₄⟩ := hb i
  let k := s + d.toNat - (i.val + 1)
  have hl := top l
  have hu := (rows u).1
  have hlow := ((rank_bounds k).2 (n - (l.val + 1))).1 (by dsimp [k]; omega)
  have hhigh := ((rank_bounds k).2 (n - (u.val + 1))).2 (by dsimp [k]; omega)
  change n + s + 2 * d.toNat + lo (delta q d) i ≤ a k + 4 ∧
    a k + 4 ≤ n + s + 2 * d.toNat + hi (delta q d) i
  dsimp only [k] at *
  constructor <;> omega

private theorem small_step (q : Fin 5) (d : Bool)
    (ok : d = true → delta ⟨q.val, by omega⟩ true ≠ 0) :
    Spec (read (small ⟨q.val, by omega⟩) d) (delta ⟨q.val, by omega⟩ d) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := initial
  fin_cases q <;> cases d <;> first
    | exact (ok rfl rfl).elim
    | norm_num [Spec, Window, read, small, delta, lo, hi, Fin.forall_fin_succ,
        h₀, h₁, h₂, h₃, h₄, h₅, h₆]

private theorem step_spec (p : ℕ × ℕ) (q : Fin 12) (d : Bool) (h : Spec p q)
    (ok : d = true → delta q true ≠ 0) : Spec (read p d) (delta q d) := by
  by_cases hq : q.val < 5
  · rw [Spec, ite_eq_left hq] at h
    subst p
    exact small_step ⟨q.val, hq⟩ d ok
  · rw [Spec, ite_eq_right hq] at h
    have hd : delta q d ≠ 0 := by
      cases d
      · exact (by decide : ∀ q : Fin 12, 5 ≤ q.val → delta q false ≠ 0) q (by omega)
      · exact ok rfl
    exact window_step p.1 p.2 q d (by omega) hd h

-- The shift error stays strictly between φ - 2 and φ - 1, even for untrimmed words.
private noncomputable abbrev phi := Real.goldenRatio
private noncomputable def err (p : ℕ × ℕ) : ℝ := p.2 - phi * p.1
private def Frame (p : ℕ × ℕ) : Prop := phi - 2 < err p ∧ err p < phi - 1

private theorem frame_step (p : ℕ × ℕ) (d : Bool) (h : Frame p) : Frame (read p d) := by
  have he : err (read p d) = (1 - phi) * err p + (2 - phi) * d.toNat := by
    simp only [err, read, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination -(p.1 : ℝ) * Real.goldenRatio_sq
  have hn : 1 - phi < 0 := by linarith [Real.one_lt_goldenRatio]
  have hl := mul_lt_mul_of_neg_left h.2 hn
  have hu := mul_lt_mul_of_neg_left h.1 hn
  unfold Frame
  rw [he]
  cases d <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one,
    mul_zero, add_zero, mul_one]
  all_goals constructor <;> nlinarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two]

private theorem frame_fold (w : List Bool) (p : ℕ × ℕ) (h : Frame p) :
    Frame (w.foldl read p) := by
  induction w generalizing p with
  | nil => exact h
  | cons d w ih => exact ih _ (frame_step p d h)

-- The value after k trailing zeros. A digit at the next position has weight F(k+2).
private def weight : ℕ → ℕ × ℕ → ℕ
  | 0, p => p.1
  | k + 1, p => Nat.fib k * p.1 + Nat.fib (k + 1) * p.2

private theorem weight_read (k : ℕ) (p : ℕ × ℕ) (d : Bool) :
    weight k (read p d) = weight (k + 1) p + d.toNat * Nat.fib (k + 2) := by
  cases k with
  | zero => simp [weight, read]
  | succ k =>
    change Nat.fib k * (p.2 + d.toNat) + Nat.fib (k + 1) * (p.1 + p.2 + 2 * d.toNat) =
      Nat.fib (k + 1) * p.1 + Nat.fib (k + 2) * p.2 + d.toNat * Nat.fib (k + 3)
    rw [show Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) from Nat.fib_add_two,
      Nat.fib_add_two (n := k)]
    ring

private theorem digits (k r : ℕ) (p : ℕ × ℕ) (q : Fin 12) (hr : r < Nat.fib (k + 2))
    (allow : delta q true = 0 → r < Nat.fib (k + 1)) (h : Spec p q) :
    let w := fibGreedyDigits k r
    (w.foldl read p).1 = weight k p + r ∧ Spec (w.foldl read p) (w.foldl delta q) := by
  induction k generalizing r p q with
  | zero =>
    have : r = 0 := by simpa using hr
    simpa [fibGreedyDigits, weight, this] using h
  | succ k ih =>
    change r < Nat.fib (k + 3) at hr
    dsimp only [fibGreedyDigits]
    split_ifs with take
    · have hsum : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have hrem : r - Nat.fib (k + 2) < Nat.fib (k + 1) := by omega
      have hlegal : delta q true ≠ 0 := fun hz => (Nat.not_lt.mpr take) (allow hz)
      obtain ⟨hv, hs⟩ := ih _ _ _ (hrem.trans_le Nat.fib_le_fib_succ) (fun _ => hrem)
        (step_spec p q true h (fun _ => hlegal))
      refine ⟨?_, hs⟩
      rw [weight_read] at hv
      simp only [List.foldl_cons, Bool.toNat_true, one_mul] at hv ⊢
      omega
    · have hz : delta (delta q false) true ≠ 0 :=
        (by decide : ∀ q : Fin 12, delta (delta q false) true ≠ 0) q
      obtain ⟨hv, hs⟩ := ih r (read p false) (delta q false) (Nat.lt_of_not_ge take)
        (fun he => (hz he).elim) (step_spec p q false h (by simp))
      refine ⟨?_, hs⟩
      simpa only [List.foldl_cons, weight_read, Bool.toNat_false, zero_mul, add_zero] using hv

private theorem count_bound (n k fuel : ℕ) (h : n < Nat.fib (k + fuel + 2)) :
    n < Nat.fib (fibDigitCount n fuel k + 2) := by
  induction fuel generalizing k with
  | zero => exact h
  | succ f ih =>
    simp only [fibDigitCount]
    split
    · assumption
    · exact ih (k + 1) (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h)

private theorem fold_trim (w : List Bool) :
    (w.dropWhile (· = false)).foldl delta 0 = w.foldl delta 0 := by
  induction w with
  | nil => rfl
  | cons d w ih => cases d <;> first | exact ih | rfl

private theorem readout (p : ℕ × ℕ) (q : Fin 12) (hn : 0 < p.1) (h : Spec p q) :
    a (p.1 - 1) = p.2 + out q := by
  by_cases hq : q.val < 5
  · rw [Spec, ite_eq_left hq] at h
    subst p
    obtain ⟨h₀, h₁, h₂, h₃, _, _, _⟩ := initial
    fin_cases q <;> norm_num [small, out, h₀, h₁, h₂, h₃] at *
  · rw [Spec, ite_eq_right hq] at h
    obtain ⟨hl, hu⟩ := h.2.2 0
    have e : ∀ t : Fin 12, 5 ≤ t.val → lo t 0 = out t + 4 ∧ hi t 0 = out t + 4 := by decide
    obtain ⟨el, eu⟩ := e q (by omega)
    change p.2 + lo q 0 ≤ a (p.1 - 1) + 4 at hl
    change a (p.1 - 1) + 4 ≤ p.2 + hi q 0 at hu
    omega

private def correction (n : ℕ) : ℕ := out ((fibRep n).foldl delta 0)

private theorem lower_formula (n : ℕ) :
    (a n : ℤ) = ⌊((n + 2 : ℕ) : ℝ) * phi⌋ + correction (n + 1) - 1 := by
  let k := fibDigitCount (n + 1) (n + 1 + 1) 0
  let w := fibGreedyDigits k (n + 1)
  let p := w.foldl read (0, 0)
  have bound : n + 1 < Nat.fib (k + 2) := by
    apply count_bound
    rw [Nat.zero_add]
    change n + 1 < Nat.fib (n + 1 + 3)
    have := Nat.le_fib_add_one (n + 1 + 3)
    omega
  obtain ⟨hn, hs⟩ := digits k (n + 1) (0, 0) 0 bound
    (fun hz => ((by decide : delta 0 true ≠ 0) hz).elim) rfl
  have hw : weight k (0, 0) = 0 := by cases k <;> simp [weight]
  have hval : p.1 = n + 1 := by simpa only [hw, zero_add] using hn
  have ho := readout p (w.foldl delta 0) (by omega) hs
  have hcorr : correction (n + 1) = out (w.foldl delta 0) := congrArg out (fold_trim w)
  have hf := frame_fold w (0, 0) (by
    simp [Frame, err, phi, Real.one_lt_goldenRatio, Real.goldenRatio_lt_two])
  change phi - 2 < (p.2 : ℝ) - phi * p.1 ∧ (p.2 : ℝ) - phi * p.1 < phi - 1 at hf
  have hfloor : ⌊((n + 2 : ℕ) : ℝ) * phi⌋ = (p.2 : ℤ) + 1 := by
    rw [hval] at hf
    apply Int.floor_eq_iff.mpr
    push_cast at hf ⊢
    constructor <;> nlinarith [hf.1, hf.2]
  rw [hval, Nat.add_sub_cancel] at ho
  rw [hfloor, hcorr, ho, Nat.cast_add]
  omega

end WythoffThree

open WythoffThree in
/-- **Golden-ratio formula for Wythoff's game with terminal positions up to total 3.** Let
$\varphi$ be the golden ratio. Let $a_n$ be the least integer greater than $3$ that differs from
$a_i$ and $b_i$ for all $i < n$, and let $b_n = a_n + n + 4$. Then there is a Fibonacci-automatic
sequence $g_3 : \mathbb{N} \to \mathbb{N}$ with $g_3(n) \le 2$ for all $n$ such that, for every
$n \ge 0$, $a_n = \lfloor (n + 2)\varphi \rfloor + g_3(n + 1) - 1$ and
$b_n = \lfloor (n + 2)\varphi^2 \rfloor + g_3(n + 1) + 1$.

Here $(a_n, b_n)$ are the mex pairs of $K^3$, Wythoff's game in which every position $(x, y)$
with $x + y \le 3$ is terminal; by Theorem 17 of the source they are its non-terminal
P-positions with $a_n < b_n$.

Source: Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions
or Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6,
Theorem 13 (`jis-2026-26.1.6-thm-13`). -/
public theorem exists_fibonacciAutomatic_wythoffTerminal_three :
    ∃ g₃ : ℕ → ℕ, IsFibonacciAutomatic g₃ ∧ (∀ n, g₃ n ≤ 2) ∧ ∀ n,
      (wythoffMexA 3 n : ℤ) = ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋ + g₃ (n + 1) - 1 ∧
      (wythoffMexB 3 n : ℤ) = ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋ + g₃ (n + 1) + 1 := by
  refine ⟨correction, ⟨Fin 12, inferInstance, delta, 0, out, fun _ => rfl⟩,
    fun n => (by decide : ∀ q : Fin 12, out q ≤ 2) _, fun n => ⟨lower_formula n, ?_⟩⟩
  have he : ⌊((n + 2 : ℕ) : ℝ) * phi ^ 2⌋ =
      ⌊((n + 2 : ℕ) : ℝ) * phi⌋ + (n + 2 : ℕ) := by
    rw [Real.goldenRatio_sq, mul_add, mul_one, ← Int.cast_natCast, Int.floor_add_intCast]
  rw [he, wythoffMexB]
  have h := lower_formula n
  change (wythoffMexA 3 n : ℤ) = _ at h
  push_cast at h ⊢
  omega

end MetaMathlibExt
