/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiShortEndBlocks
public import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.DiophantineApproximation.ThreeGap
import MathlibExt.NumberTheory.GeneralizedHofstadterGoldenRatio
import Mathlib.Tactic.LinearCombination

/-!
# End blocks ending in `0` of base phi expansions

The numbers whose base phi expansion ends with a given block `w` of digits ending in `0` form a
generalized Beatty set `V(p, q, γ)` with Lucas numbers `p` and `q`, or the union of two such sets
when `w` consists of zeros only (`basePhi_end_blocks_lucasWythoff`).

## References

* F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24
  (arXiv:2305.08349), Theorem 7.
-/

open scoped goldenRatio

namespace MetaMathlibExt

open BasePhiWindow

namespace BasePhiEndBlocks

/-! ### Tail sums -/

-- For an expansion `S` and a position `k`, let `y_k(S) = ∑ ψ ^ (i - k)` over the positions
-- `i ≥ k` of `S`, where `ψ = 1 - φ`. Then `y_k = d_k + ψ y_{k+1}` for the digit `d_k` at position
-- `k`, and `y_k` lies in `(φ - 1, φ)` when `d_k = 1` and in `(-1, φ - 1)` when `d_k = 0`
-- (`BasePhiConjugate.sum_zpow_sub_bounds`). So the next digit is read off from `y_k`.

/- The sum of `ψ ^ (i - k)` over the positions `i ≥ k` of `S`. -/
private noncomputable abbrev tailSum (S : Finset ℤ) (k : ℤ) : ℝ :=
  ∑ i ∈ S.filter (fun i => k ≤ i), ψ ^ (i - k)

/- Peeling off the digit at position `k`. -/
private theorem tailSum_eq (S : Finset ℤ) (k : ℤ) :
    tailSum S k = (if k ∈ S then 1 else 0) + ψ * tailSum S (k + 1) := by
  have hψ0 : ψ ≠ 0 := Real.goldenConj_ne_zero
  simp only [tailSum, Finset.sum_filter, Finset.mul_sum]
  rw [← Finset.sum_ite_eq' S k (fun _ => (1 : ℝ)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i k with h | rfl | h
  · simp [show ¬ k ≤ i by omega, show ¬ k + 1 ≤ i by omega, show i ≠ k by omega]
  · simp
  · have h1 : k ≤ i := h.le
    have h2 : k + 1 ≤ i := h
    have h3 : i ≠ k := h.ne'
    simp only [h1, h2, h3, ↓reduceIte, zero_add]
    rw [← zpow_one_add₀ hψ0]
    congr 1
    ring

/- With the digit `0` at position `0`, `φ y_0 = -y_1`. -/
private theorem phi_mul_tailSum_zero {S : Finset ℤ} (h0 : (0 : ℤ) ∉ S) :
    φ * tailSum S 0 = -tailSum S 1 := by
  have e := tailSum_eq S 0
  simp only [h0, ↓reduceIte, zero_add] at e
  rw [e, ← mul_assoc, Real.goldenRatio_mul_goldenConj]
  ring

/-! ### Wythoff sequences -/

/- The lower Wythoff sequence `A(j) = ⌊jφ⌋`: `⌊A(j) φ⌋ = A(j) + j - 1` and
`{A(j) φ} = 1 - {jφ}(φ - 1)`, for `j ≥ 1`. -/
private theorem floor_fract_lower {j : ℕ} (hj : 1 ≤ j) :
    ⌊(⌊(j : ℝ) * φ⌋₊ : ℝ) * φ⌋ = ⌊(j : ℝ) * φ⌋ + j - 1 ∧
      Int.fract ((⌊(j : ℝ) * φ⌋₊ : ℝ) * φ) = 1 - Int.fract ((j : ℝ) * φ) * (φ - 1) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) * φ := by positivity
  have hx : ((⌊(j : ℝ) * φ⌋₊ : ℤ) : ℝ) = ⌊(j : ℝ) * φ⌋ := by
    rw [Int.natCast_floor_eq_floor hj0]
  have hfl := (floor_floor_mul_goldenRatio_mul_goldenRatio hj).1
  rw [floor_mul_goldenRatio_sq] at hfl
  have hfl' : ⌊(⌊(j : ℝ) * φ⌋₊ : ℝ) * φ⌋ = ⌊(j : ℝ) * φ⌋ + j - 1 := by
    rw [← Int.natCast_floor_eq_floor (show (0 : ℝ) ≤ (⌊(j : ℝ) * φ⌋₊ : ℝ) * φ by positivity),
      ← Int.natCast_floor_eq_floor hj0]
    omega
  refine ⟨hfl', ?_⟩
  rw [Int.fract, hfl', Int.fract]
  push_cast
  have hsq := Real.goldenRatio_sq
  have e : ((⌊(j : ℝ) * φ⌋₊ : ℕ) : ℝ) = (⌊(j : ℝ) * φ⌋ : ℝ) := by exact_mod_cast hx
  rw [e]
  linear_combination (j : ℝ) * hsq

/- The upper Wythoff sequence `B(j) = ⌊jφ⌋ + j`: `⌊B(j) φ⌋ = 2 ⌊jφ⌋ + j` and
`{B(j) φ} = {jφ}(2 - φ)`, for `j ≥ 1`. -/
private theorem floor_fract_upper {j : ℕ} (hj : 1 ≤ j) :
    ⌊((⌊(j : ℝ) * φ⌋₊ + j : ℕ) : ℝ) * φ⌋ = 2 * ⌊(j : ℝ) * φ⌋ + j ∧
      Int.fract (((⌊(j : ℝ) * φ⌋₊ + j : ℕ) : ℝ) * φ) = Int.fract ((j : ℝ) * φ) * (2 - φ) := by
  have hf0 : 0 < Int.fract ((j : ℝ) * φ) := by
    simpa using Int.fract_intCast_mul_pos_of_irrational Real.goldenRatio_irrational
      (m := (j : ℤ)) (by omega)
  have hf1 := Int.fract_lt_one ((j : ℝ) * φ)
  have hj0 : (0 : ℝ) ≤ (j : ℝ) * φ := by positivity
  have hx : ((⌊(j : ℝ) * φ⌋₊ : ℕ) : ℝ) = (⌊(j : ℝ) * φ⌋ : ℝ) := by
    exact_mod_cast Int.natCast_floor_eq_floor hj0
  have hφ2 := Real.goldenRatio_lt_two
  have hsq := Real.goldenRatio_sq
  have key : ((⌊(j : ℝ) * φ⌋₊ + j : ℕ) : ℝ) * φ =
      ((2 * ⌊(j : ℝ) * φ⌋ + j : ℤ) : ℝ) + Int.fract ((j : ℝ) * φ) * (2 - φ) := by
    rw [Int.fract]
    push_cast
    rw [hx]
    linear_combination (j : ℝ) * hsq
  have hlo : 0 ≤ Int.fract ((j : ℝ) * φ) * (2 - φ) := mul_nonneg hf0.le (by linarith)
  have hhi : Int.fract ((j : ℝ) * φ) * (2 - φ) < 1 := by nlinarith [Real.one_lt_goldenRatio]
  have hfl : ⌊((⌊(j : ℝ) * φ⌋₊ + j : ℕ) : ℝ) * φ⌋ = 2 * ⌊(j : ℝ) * φ⌋ + j := by
    rw [key, Int.floor_eq_iff]
    constructor <;> linarith
  refine ⟨hfl, ?_⟩
  rw [Int.fract, hfl, key]
  ring

/- For `j ≥ 1`, `V(p, q, r)(A(j)) = V(p + q, p, r - p)(j)` and
`V(p, q, r)(B(j)) = V(2p + q, p + q, r)(j)`. This restates Lemma 3 of the paper, which is still a
wanted statement (`generalizedBeatty_comp_wythoff`). -/
private theorem generalizedBeatty_wythoff (p q r : ℤ) {j : ℕ} (hj : 1 ≤ j) :
    generalizedBeatty p q r ⌊(j : ℝ) * φ⌋₊ = generalizedBeatty (p + q) p (r - p) j ∧
      generalizedBeatty p q r (⌊(j : ℝ) * φ⌋₊ + j) =
        generalizedBeatty (2 * p + q) (p + q) r j := by
  have hc : ((⌊(j : ℝ) * φ⌋₊ : ℕ) : ℤ) = ⌊(j : ℝ) * φ⌋ :=
    Int.natCast_floor_eq_floor (by positivity)
  simp only [generalizedBeatty]
  rw [(floor_fract_lower hj).1, (floor_fract_upper hj).1]
  push_cast
  rw [hc]
  constructor <;> ring

/- Every `n ≥ 1` is a term of the lower or of the upper Wythoff sequence (Rayleigh's theorem); the
fractional part `{nφ}` tells which. -/
private theorem exists_lower_of_lt_fract {n : ℕ} (hn : 1 ≤ n)
    (h : 2 - φ < Int.fract ((n : ℝ) * φ)) : ∃ j : ℕ, 1 ≤ j ∧ n = ⌊(j : ℝ) * φ⌋₊ := by
  rcases xor_exists_floor_mul_goldenRatio (by omega : 0 < n) with ⟨⟨j, hj, hjn⟩, -⟩ |
    ⟨⟨j, hj, hjn⟩, -⟩
  · exact ⟨j, hj, hjn.symm⟩
  · exfalso
    rw [floor_mul_goldenRatio_sq] at hjn
    rw [← hjn, (floor_fract_upper hj).2] at h
    have := Int.fract_lt_one ((j : ℝ) * φ)
    have := Real.goldenRatio_lt_two
    nlinarith

private theorem exists_upper_of_fract_lt {n : ℕ} (hn : 1 ≤ n)
    (h : Int.fract ((n : ℝ) * φ) < 2 - φ) : ∃ j : ℕ, 1 ≤ j ∧ n = ⌊(j : ℝ) * φ⌋₊ + j := by
  rcases xor_exists_floor_mul_goldenRatio (by omega : 0 < n) with ⟨⟨j, hj, hjn⟩, -⟩ |
    ⟨⟨j, hj, hjn⟩, -⟩
  · exfalso
    rw [← hjn, (floor_fract_lower hj).2] at h
    have := Int.fract_lt_one ((j : ℝ) * φ)
    have := Real.one_lt_goldenRatio
    nlinarith
  · exact ⟨j, hj, by rw [← hjn, floor_mul_goldenRatio_sq]⟩

/-! ### The window, and the digit `0` at position `0` -/

/- The window of an expansion `S` of `N`, with the junction condition, the coordinate
`t = aφ - b` as `φ` times the tail sum at `0`, and the digit at position `0` read off from `t`. -/
private theorem window_tail {N : ℕ} {S : Finset ℤ} (hS : IsBasePhiExpansion N S) :
    ∃ a b c : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ (N : ℤ) = a + b + c ∧ a * φ - b = φ * tailSum S 0 ∧
      -φ < a * φ - b ∧ a * φ - b < φ + 1 ∧ 0 ≤ c * φ - b ∧ c * φ - b < φ ∧
      (1 < a * φ - b → c * φ - b < 1) ∧ ((0 : ℤ) ∈ S → 1 < a * φ - b) ∧
      ((0 : ℤ) ∉ S → a * φ - b < 1) := by
  obtain ⟨a, b, c, ha, hb, hsum, k1, k2, k3, k4, d0, d0', -, -, -, -, -, dm'⟩ := window hS
  have k5 : 1 < a * φ - b → c * φ - b < 1 := fun h1 => by
    have h0 : (0 : ℤ) ∈ S := by
      by_contra h0
      linarith [d0' h0]
    exact dm' fun hm => hS.1 (-1) hm (by simpa using h0)
  have ht := coord_eq_mul_sum hS hsum k1 k2 k3 k4 k5
  exact ⟨a, b, c, ha, hb, hsum, by simpa [tailSum] using ht, k1, k2, k3, k4, k5, d0, d0'⟩

/- The triple of the expansion: a triple in the window with the same sum is the one of
`window_tail`, so its `t` is `φ` times the tail sum at `0`. -/
private theorem tail_of_triple {N : ℕ} {S : Finset ℤ} (hS : IsBasePhiExpansion N S)
    {a b c : ℤ} (hsum : (N : ℤ) = a + b + c) (h1 : -φ < a * φ - b) (h2 : a * φ - b < 1)
    (h3 : 0 ≤ c * φ - b) (h4 : c * φ - b < φ) :
    (a * φ - b : ℝ) = -tailSum S 1 ∧ (0 : ℤ) ∉ S := by
  obtain ⟨a', b', c', -, -, hsum', ht', k1, k2, k3, k4, k5, d0, -⟩ := window_tail hS
  have hφ := Real.one_lt_goldenRatio
  obtain ⟨rfl, rfl, rfl⟩ := window_unique (hsum'.symm.trans hsum) k1 k2 k3 k4 k5 h1
    (by linarith) h3 h4 (fun h => absurd h (by linarith))
  have h0 : (0 : ℤ) ∉ S := fun h => by linarith [d0 h]
  exact ⟨by rw [ht', phi_mul_tailSum_zero h0], h0⟩

/-! ### Occurrence sets as generalized Beatty sequences -/

-- Each occurrence set is listed by a generalized Beatty sequence `V(p, q, r)(n)`, `n ≥ 1`, such
-- that `y_k` of the expansion of the `n`-th term is an affine function of the fractional part
-- `{nφ}`. The induction on the block starts at the block `0` at position `0`, read off from the
-- window of `BasePhiWindow.window` and `BasePhiWindow.coord_eq_mul_sum`.

/- `SeqInv p q r w Y C`: the terms `V(p, q, r)(n)`, `n ≥ 1`, are positive; the expansion of the
`n`-th term has the block `w` at positions `k - 1, …, 0`, `k` the length of `w`, and the tail sum
`Y {nφ}` at `k`; and every `N ≥ 1` with an expansion that has the block `w` there and a tail sum at
`k` satisfying `C` is a term. -/
private def SeqInv (p q r : ℤ) (w : List ℕ) (Y : ℝ → ℝ) (C : ℝ → Prop) : Prop :=
  (∀ n : ℕ, 1 ≤ n → 1 ≤ generalizedBeatty p q r n) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ S, IsBasePhiExpansion (generalizedBeatty p q r n).toNat S →
      HasDigitBlock S (w.length - 1) w ∧ tailSum S w.length = Y (Int.fract ((n : ℝ) * φ))) ∧
  (∀ N : ℕ, 1 ≤ N → ∀ S, IsBasePhiExpansion N S → HasDigitBlock S (w.length - 1) w →
      C (tailSum S w.length) → ∃ n : ℕ, 1 ≤ n ∧ (N : ℤ) = generalizedBeatty p q r n)

/- The block `0` at position `0` with a negative tail sum at `1`: the terms of `V(1, 2, 0)`. -/
private theorem seqInv_zero_neg : SeqInv 1 2 0 [0] (fun f => -f) (fun y => y < 0) := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hφ0 := Real.goldenRatio_pos
  refine ⟨fun n hn => ?_, fun n hn S hS => ?_, fun N hN S hS hw hC => ?_⟩
  · have : (0 : ℤ) ≤ ⌊(n : ℝ) * φ⌋ := Int.floor_nonneg.mpr (by positivity)
    simp only [generalizedBeatty]
    omega
  · have hf0 : 0 < Int.fract ((n : ℝ) * φ) := by
      simpa using Int.fract_intCast_mul_pos_of_irrational Real.goldenRatio_irrational
        (m := (n : ℤ)) (by omega)
    have hf1 := Int.fract_lt_one ((n : ℝ) * φ)
    have hF : (0 : ℤ) ≤ ⌊(n : ℝ) * φ⌋ := Int.floor_nonneg.mpr (by positivity)
    have hsum : (((generalizedBeatty 1 2 0 n).toNat : ℕ) : ℤ) = n + ⌊(n : ℝ) * φ⌋ + n := by
      simp only [generalizedBeatty]
      omega
    have hfr : Int.fract ((n : ℝ) * φ) = ((n : ℤ) : ℝ) * φ - (⌊(n : ℝ) * φ⌋ : ℤ) := by
      rw [Int.fract]
      push_cast
      ring
    obtain ⟨ht, h0⟩ := tail_of_triple hS hsum (by rw [← hfr]; linarith) (by rw [← hfr]; linarith)
      (by rw [← hfr]; linarith) (by rw [← hfr]; linarith)
    refine ⟨?_, ?_⟩
    · rw [List.length_singleton, Nat.cast_one, sub_self, hasDigitBlock_cons]
      exact ⟨by simpa using h0, hasDigitBlock_nil S _⟩
    simp only [List.length_singleton, Nat.cast_one]
    linarith
  · rw [List.length_singleton, Nat.cast_one, sub_self, hasDigitBlock_cons] at hw
    replace hw : (0 : ℤ) ∉ S := fun h => absurd (hw.1.mp h) (by norm_num)
    simp only [List.length_singleton, Nat.cast_one] at hC
    obtain ⟨a, b, c, ha, hb, hsum, ht, k1, k2, k3, k4, -, -, -⟩ := window_tail hS
    rw [phi_mul_tailSum_zero hw] at ht
    have hlo : -1 < tailSum S 1 := by
      by_cases h1 : (1 : ℤ) ∈ S
      · linarith [((BasePhiConjugate.sum_zpow_sub_bounds hS.1 1).1 h1).1]
      · exact ((BasePhiConjugate.sum_zpow_sub_bounds hS.1 1).2 h1).1
    have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have ha1 : 1 ≤ a := by
      by_contra h
      have h' : a = 0 := by omega
      rw [h'] at ht
      push_cast at ht
      linarith
    have hfl : ⌊(a : ℝ) * φ⌋ = b := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    have hca1 : -1 < c - a := by
      have : (-1 : ℝ) < ((c - a : ℤ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    have hca2 : c - a < 1 := by
      have : ((c - a : ℤ) : ℝ) < 1 := by push_cast; nlinarith
      exact_mod_cast this
    have hcast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha
    refine ⟨a.toNat, by omega, ?_⟩
    simp only [generalizedBeatty, hcast, hfl]
    omega

/- The block `0` at position `0` with a positive tail sum at `1`: the terms of `V(2, -1, 1)`. -/
private theorem seqInv_zero_pos : SeqInv 2 (-1) 1 [0] (fun f => φ * f) (fun y => 0 < y) := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hφ0 := Real.goldenRatio_pos
  have hsq := Real.goldenRatio_sq
  refine ⟨fun n hn => ?_, fun n hn S hS => ?_, fun N hN S hS hw hC => ?_⟩
  · have : (n : ℤ) ≤ ⌊(n : ℝ) * φ⌋ := Int.le_floor.mpr (by push_cast; nlinarith)
    simp only [generalizedBeatty]
    omega
  · have hf0 : 0 < Int.fract ((n : ℝ) * φ) := by
      simpa using Int.fract_intCast_mul_pos_of_irrational Real.goldenRatio_irrational
        (m := (n : ℤ)) (by omega)
    have hf1 := Int.fract_lt_one ((n : ℝ) * φ)
    have hF : (n : ℤ) ≤ ⌊(n : ℝ) * φ⌋ := Int.le_floor.mpr (by push_cast; nlinarith)
    have hsum : (((generalizedBeatty 2 (-1) 1 n).toNat : ℕ) : ℤ) =
        (⌊(n : ℝ) * φ⌋ - n) + n + (⌊(n : ℝ) * φ⌋ - n + 1) := by
      simp only [generalizedBeatty]
      omega
    have hfr : (⌊(n : ℝ) * φ⌋ : ℝ) = n * φ - Int.fract ((n : ℝ) * φ) := by
      rw [Int.fract]
      ring
    have ht : ((⌊(n : ℝ) * φ⌋ - n : ℤ) : ℝ) * φ - ((n : ℤ) : ℝ) = -φ * Int.fract ((n : ℝ) * φ) := by
      push_cast
      rw [hfr]
      linear_combination (n : ℝ) * hsq
    have hs : ((⌊(n : ℝ) * φ⌋ - n + 1 : ℤ) : ℝ) * φ - ((n : ℤ) : ℝ) =
        φ * (1 - Int.fract ((n : ℝ) * φ)) := by
      push_cast
      rw [hfr]
      linear_combination (n : ℝ) * hsq
    obtain ⟨ht', h0⟩ := tail_of_triple hS hsum (by rw [ht]; nlinarith) (by rw [ht]; nlinarith)
      (by rw [hs]; nlinarith) (by rw [hs]; nlinarith)
    refine ⟨?_, ?_⟩
    · rw [List.length_singleton, Nat.cast_one, sub_self, hasDigitBlock_cons]
      exact ⟨by simpa using h0, hasDigitBlock_nil S _⟩
    simp only [List.length_singleton, Nat.cast_one]
    linarith
  · rw [List.length_singleton, Nat.cast_one, sub_self, hasDigitBlock_cons] at hw
    replace hw : (0 : ℤ) ∉ S := fun h => absurd (hw.1.mp h) (by norm_num)
    simp only [List.length_singleton, Nat.cast_one] at hC
    obtain ⟨a, b, c, ha, hb, hsum, ht, k1, k2, k3, k4, -, -, -⟩ := window_tail hS
    rw [phi_mul_tailSum_zero hw] at ht
    have hhi : tailSum S 1 < φ := by
      by_cases h1 : (1 : ℤ) ∈ S
      · exact ((BasePhiConjugate.sum_zpow_sub_bounds hS.1 1).1 h1).2
      · linarith [((BasePhiConjugate.sum_zpow_sub_bounds hS.1 1).2 h1).2]
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : 1 ≤ b := by
      by_contra h
      have h' : b = 0 := by omega
      rw [h'] at ht
      push_cast at ht
      nlinarith
    have hfl : ⌊(b : ℝ) * φ⌋ = a + b := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> nlinarith
    have hca1 : 0 < c - a := by
      have : (0 : ℝ) < ((c - a : ℤ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    have hca2 : c - a < 2 := by
      have : ((c - a : ℤ) : ℝ) < 2 := by push_cast; nlinarith
      exact_mod_cast this
    have hcast : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb
    refine ⟨b.toNat, by omega, ?_⟩
    simp only [generalizedBeatty, hcast, hfl]
    omega

/- An expansion of `N ≥ 1` with the digit `0` at position `0` has a nonzero tail sum at `1`. -/
private theorem tailSum_one_ne_zero {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ}
    (hS : IsBasePhiExpansion N S) (h0 : (0 : ℤ) ∉ S) : tailSum S 1 ≠ 0 := by
  intro h
  obtain ⟨a, b, c, ha, hb, hsum, ht, k1, k2, k3, k4, -, -, -⟩ := window_tail hS
  rw [phi_mul_tailSum_zero h0, h, neg_zero] at ht
  have ha0 : a = 0 := by
    by_contra ha0
    exact (Real.goldenRatio_irrational.intCast_mul ha0).ne_int b (by linarith)
  rw [ha0] at ht
  push_cast at ht
  have hb0 : b = 0 := by exact_mod_cast (show (b : ℝ) = 0 by linarith)
  rw [hb0] at k3 k4
  push_cast at k3 k4
  have hφ := Real.one_lt_goldenRatio
  have hc0 : 0 ≤ c := by
    have : (0 : ℝ) ≤ c := by nlinarith
    exact_mod_cast this
  have hc1 : c < 1 := by
    have : (c : ℝ) < 1 := by nlinarith
    exact_mod_cast this
  omega

/-! ### Prepending a digit to the block -/

/- A tail sum below `φ - 1` gives the digit `0`, and then `y_{k+1} = -φ y_k`. -/
private theorem digit_zero_of_tailSum_lt {S : Finset ℤ} (hS : IsBergmanExpansion S) {k : ℤ}
    (h : tailSum S k < φ - 1) : k ∉ S ∧ tailSum S (k + 1) = -φ * tailSum S k := by
  have hk : k ∉ S := fun hk => by linarith [((BasePhiConjugate.sum_zpow_sub_bounds hS k).1 hk).1]
  refine ⟨hk, ?_⟩
  have e := tailSum_eq S k
  simp only [hk, ↓reduceIte, zero_add] at e
  rw [e]
  linear_combination (tailSum S (k + 1)) * Real.goldenRatio_mul_goldenConj

/- A tail sum above `φ - 1` gives the digit `1`, and then `y_{k+1} = -φ (y_k - 1)`. -/
private theorem digit_one_of_lt_tailSum {S : Finset ℤ} (hS : IsBergmanExpansion S) {k : ℤ}
    (h : φ - 1 < tailSum S k) : k ∈ S ∧ tailSum S (k + 1) = -φ * (tailSum S k - 1) := by
  have hk : k ∈ S := by
    by_contra hk
    linarith [((BasePhiConjugate.sum_zpow_sub_bounds hS k).2 hk).2]
  refine ⟨hk, ?_⟩
  have e := tailSum_eq S k
  simp only [hk, ↓reduceIte] at e
  rw [e]
  linear_combination (tailSum S (k + 1)) * Real.goldenRatio_mul_goldenConj

/- The digit `0` at `k`: `y_k = ψ y_{k+1}`. -/
private theorem tailSum_of_not_mem {S : Finset ℤ} {k : ℤ} (hk : k ∉ S) :
    tailSum S k = ψ * tailSum S (k + 1) := by
  have e := tailSum_eq S k
  simpa only [hk, ↓reduceIte, zero_add] using e

private theorem phi_facts :
    1 < φ ∧ φ < 2 ∧ φ ^ 2 = φ + 1 ∧ φ * (2 - φ) = φ - 1 ∧ φ ^ 2 * (2 - φ) = 1 := by
  have hsq := Real.goldenRatio_sq
  refine ⟨Real.one_lt_goldenRatio, Real.goldenRatio_lt_two, hsq, ?_, ?_⟩
  · linear_combination (-1 : ℝ) * hsq
  · linear_combination (1 - φ) * hsq

-- Prepending a digit to the block selects the terms at the indices of one of the Wythoff
-- sequences `A(j) = ⌊jφ⌋` or `B(j) = ⌊jφ⌋ + j`, since `{A(j) φ} = 1 - {jφ}/φ` and
-- `{B(j) φ} = {jφ}/φ²`, and `V(p, q, r) ∘ A` and `V(p, q, r) ∘ B` are again generalized Beatty
-- sequences (Lemma 3 of the paper, still a wanted statement, `generalizedBeatty_comp_wythoff`; it
-- is proved here as a private helper).

/- After a block whose next digit is forced to be `0` (tail sum `φ f - 1`), prepend `0`. -/
private theorem seqInv_zero_cons_of_low {p q r : ℤ} {w : List ℕ}
    (h : SeqInv p q r w (fun f => φ * f - 1) (fun _ => True)) :
    SeqInv p q r (0 :: w) (fun f => φ - φ ^ 2 * f) (fun _ => True) := by
  obtain ⟨hφ1, hφ2, hsq, -, -⟩ := phi_facts
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun n hn S hS => ?_, fun N hN S hS hw _ => ?_⟩
  · obtain ⟨hw, ht⟩ := h2 n hn S hS
    have hf0 : 0 < Int.fract ((n : ℝ) * φ) := by
      simpa using Int.fract_intCast_mul_pos_of_irrational Real.goldenRatio_irrational
        (m := (n : ℤ)) (by omega)
    have hf1 := Int.fract_lt_one ((n : ℝ) * φ)
    obtain ⟨hk, ht'⟩ := digit_zero_of_tailSum_lt hS.1 (k := (w.length : ℤ))
      (by rw [ht]; nlinarith)
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, Nat.cast_succ, add_sub_cancel_right, hasDigitBlock_cons]
      exact ⟨by simpa using hk, hw⟩
    rw [List.length_cons, Nat.cast_succ, ht', ht]
    ring
  · rw [List.length_cons, Nat.cast_succ, add_sub_cancel_right, hasDigitBlock_cons] at hw
    exact h3 N hN S hS hw.2 trivial

/- Prepend `1`: the terms at the upper Wythoff indices. -/
private theorem seqInv_one_cons {p q r : ℤ} {w : List ℕ}
    (h : SeqInv p q r w (fun f => φ - φ ^ 2 * f) (fun _ => True)) :
    SeqInv (2 * p + q) (p + q) r (1 :: w) (fun f => φ * f - 1) (fun _ => True) := by
  obtain ⟨hφ1, hφ2, hsq, -, hφ4⟩ := phi_facts
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j hj => ?_, fun j hj S hS => ?_, fun N hN S hS hw _ => ?_⟩
  · rw [← (generalizedBeatty_wythoff p q r hj).2]
    exact h1 _ (by omega)
  · rw [← (generalizedBeatty_wythoff p q r hj).2] at hS
    obtain ⟨hw, ht⟩ := h2 _ (by omega) S hS
    rw [(floor_fract_upper hj).2] at ht
    have hf0 : 0 < Int.fract ((j : ℝ) * φ) := by
      simpa using Int.fract_intCast_mul_pos_of_irrational Real.goldenRatio_irrational
        (m := (j : ℤ)) (by omega)
    have hf1 := Int.fract_lt_one ((j : ℝ) * φ)
    have ht2 : tailSum S w.length = φ - Int.fract ((j : ℝ) * φ) := by
      rw [ht]
      linear_combination (Int.fract ((j : ℝ) * φ) * (φ - 1)) * hsq
    obtain ⟨hk, ht'⟩ := digit_one_of_lt_tailSum hS.1 (k := (w.length : ℤ)) (by rw [ht2]; linarith)
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, Nat.cast_succ, add_sub_cancel_right, hasDigitBlock_cons]
      exact ⟨by simpa using hk, hw⟩
    rw [List.length_cons, Nat.cast_succ, ht', ht2]
    linear_combination (-1 : ℝ) * hsq
  · rw [List.length_cons, Nat.cast_succ, add_sub_cancel_right, hasDigitBlock_cons] at hw
    obtain ⟨hk, hw'⟩ := hw
    obtain ⟨n, hn, hNn⟩ := h3 N hN S hS hw' trivial
    obtain ⟨-, ht⟩ := h2 n hn S (by rw [← hNn, Int.toNat_natCast]; exact hS)
    have hlt : φ - 1 < tailSum S w.length :=
      ((BasePhiConjugate.sum_zpow_sub_bounds hS.1 _).1 (by simpa using hk)).1
    rw [ht] at hlt
    obtain ⟨j, hj, rfl⟩ := exists_upper_of_fract_lt hn (by nlinarith)
    exact ⟨j, hj, by rw [hNn, (generalizedBeatty_wythoff p q r hj).2]⟩

/- Prepend `0` to a block whose next digit is free: the terms at the lower Wythoff indices. -/
private theorem seqInv_zero_cons_of_high {p q r : ℤ} {w : List ℕ}
    (h : SeqInv p q r w (fun f => φ - φ ^ 2 * f) (fun _ => True)) :
    SeqInv (p + q) p (r - p) (0 :: w) (fun f => φ - φ ^ 2 * f) (fun _ => True) := by
  obtain ⟨hφ1, hφ2, hsq, -, hφ4⟩ := phi_facts
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j hj => ?_, fun j hj S hS => ?_, fun N hN S hS hw _ => ?_⟩
  · rw [← (generalizedBeatty_wythoff p q r hj).1]
    exact h1 _ (by have := le_floor_mul_goldenRatio j; omega)
  · rw [← (generalizedBeatty_wythoff p q r hj).1] at hS
    obtain ⟨hw, ht⟩ := h2 _ (by have := le_floor_mul_goldenRatio j; omega) S hS
    rw [(floor_fract_lower hj).2] at ht
    have hf0 : 0 < Int.fract ((j : ℝ) * φ) := by
      simpa using Int.fract_intCast_mul_pos_of_irrational Real.goldenRatio_irrational
        (m := (j : ℤ)) (by omega)
    have hf1 := Int.fract_lt_one ((j : ℝ) * φ)
    have ht2 : tailSum S w.length = φ * Int.fract ((j : ℝ) * φ) - 1 := by
      rw [ht]
      linear_combination (φ * Int.fract ((j : ℝ) * φ) - 1) * hsq
    obtain ⟨hk, ht'⟩ := digit_zero_of_tailSum_lt hS.1 (k := (w.length : ℤ))
      (by rw [ht2]; nlinarith)
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, Nat.cast_succ, add_sub_cancel_right, hasDigitBlock_cons]
      exact ⟨by simpa using hk, hw⟩
    rw [List.length_cons, Nat.cast_succ, ht', ht2]
    ring
  · rw [List.length_cons, Nat.cast_succ, add_sub_cancel_right, hasDigitBlock_cons] at hw
    obtain ⟨hk, hw'⟩ := hw
    obtain ⟨n, hn, hNn⟩ := h3 N hN S hS hw' trivial
    obtain ⟨-, ht⟩ := h2 n hn S (by rw [← hNn, Int.toNat_natCast]; exact hS)
    have hlt : tailSum S w.length < φ - 1 :=
      ((BasePhiConjugate.sum_zpow_sub_bounds hS.1 _).2 (by simpa using hk)).2
    rw [ht] at hlt
    obtain ⟨j, hj, rfl⟩ := exists_lower_of_lt_fract hn (by nlinarith)
    exact ⟨j, hj, by rw [hNn, (generalizedBeatty_wythoff p q r hj).1]⟩

/- A block of zeros with a positive tail sum: prepending `0` and asking for a negative tail sum
selects the terms at the upper Wythoff indices. -/
private theorem seqInv_neg_of_pos {p q r : ℤ} {w : List ℕ}
    (h : SeqInv p q r w (fun f => φ * f) (fun y => 0 < y)) :
    SeqInv (2 * p + q) (p + q) r (0 :: w) (fun f => -f) (fun y => y < 0) := by
  obtain ⟨hφ1, hφ2, hsq, hφ3, hφ4⟩ := phi_facts
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j hj => ?_, fun j hj S hS => ?_, fun N hN S hS hw hC => ?_⟩
  · rw [← (generalizedBeatty_wythoff p q r hj).2]
    exact h1 _ (by omega)
  · rw [← (generalizedBeatty_wythoff p q r hj).2] at hS
    obtain ⟨hw, ht⟩ := h2 _ (by omega) S hS
    rw [(floor_fract_upper hj).2] at ht
    have hf0 : 0 < Int.fract ((j : ℝ) * φ) := by
      simpa using Int.fract_intCast_mul_pos_of_irrational Real.goldenRatio_irrational
        (m := (j : ℤ)) (by omega)
    have hf1 := Int.fract_lt_one ((j : ℝ) * φ)
    obtain ⟨hk, ht'⟩ := digit_zero_of_tailSum_lt hS.1 (k := (w.length : ℤ))
      (by rw [ht]; nlinarith)
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, Nat.cast_succ, add_sub_cancel_right, hasDigitBlock_cons]
      exact ⟨by simpa using hk, hw⟩
    rw [List.length_cons, Nat.cast_succ, ht', ht]
    linear_combination (Int.fract ((j : ℝ) * φ) * (φ - 1)) * hsq
  · rw [List.length_cons, Nat.cast_succ, add_sub_cancel_right, hasDigitBlock_cons] at hw
    obtain ⟨hk, hw'⟩ := hw
    have hk' : (w.length : ℤ) ∉ S := by simpa using hk
    rw [List.length_cons, Nat.cast_succ] at hC
    have hpos : 0 < tailSum S w.length := by
      rw [tailSum_of_not_mem hk']
      nlinarith [Real.goldenConj_neg]
    obtain ⟨n, hn, hNn⟩ := h3 N hN S hS hw' hpos
    obtain ⟨-, ht⟩ := h2 n hn S (by rw [← hNn, Int.toNat_natCast]; exact hS)
    have hlt : tailSum S w.length < φ - 1 :=
      ((BasePhiConjugate.sum_zpow_sub_bounds hS.1 _).2 hk').2
    rw [ht] at hlt
    obtain ⟨j, hj, rfl⟩ := exists_upper_of_fract_lt hn (by nlinarith)
    exact ⟨j, hj, by rw [hNn, (generalizedBeatty_wythoff p q r hj).2]⟩

/- A block of zeros with a negative tail sum: prepending `0` gives a positive tail sum, with the
same terms. -/
private theorem seqInv_pos_of_neg {p q r : ℤ} {w : List ℕ}
    (h : SeqInv p q r w (fun f => -f) (fun y => y < 0)) :
    SeqInv p q r (0 :: w) (fun f => φ * f) (fun y => 0 < y) := by
  obtain ⟨hφ1, hφ2, hsq, -, -⟩ := phi_facts
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun n hn S hS => ?_, fun N hN S hS hw hC => ?_⟩
  · obtain ⟨hw, ht⟩ := h2 n hn S hS
    have hf0 : 0 < Int.fract ((n : ℝ) * φ) := by
      simpa using Int.fract_intCast_mul_pos_of_irrational Real.goldenRatio_irrational
        (m := (n : ℤ)) (by omega)
    have hf1 := Int.fract_lt_one ((n : ℝ) * φ)
    obtain ⟨hk, ht'⟩ := digit_zero_of_tailSum_lt hS.1 (k := (w.length : ℤ))
      (by rw [ht]; linarith)
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, Nat.cast_succ, add_sub_cancel_right, hasDigitBlock_cons]
      exact ⟨by simpa using hk, hw⟩
    rw [List.length_cons, Nat.cast_succ, ht', ht]
    ring
  · rw [List.length_cons, Nat.cast_succ, add_sub_cancel_right, hasDigitBlock_cons] at hw
    obtain ⟨hk, hw'⟩ := hw
    have hk' : (w.length : ℤ) ∉ S := by simpa using hk
    rw [List.length_cons, Nat.cast_succ] at hC
    have hneg : tailSum S w.length < 0 := by
      rw [tailSum_of_not_mem hk']
      nlinarith [Real.goldenConj_neg]
    exact h3 N hN S hS hw' hneg

/- A block of zeros with a positive tail sum: prepending `1` selects the terms at the lower
Wythoff indices. -/
private theorem seqInv_one_cons_of_pos {p q r : ℤ} {w : List ℕ}
    (h : SeqInv p q r w (fun f => φ * f) (fun y => 0 < y)) :
    SeqInv (p + q) p (r - p) (1 :: w) (fun f => φ * f - 1) (fun _ => True) := by
  obtain ⟨hφ1, hφ2, hsq, hφ3, hφ4⟩ := phi_facts
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j hj => ?_, fun j hj S hS => ?_, fun N hN S hS hw _ => ?_⟩
  · rw [← (generalizedBeatty_wythoff p q r hj).1]
    exact h1 _ (by have := le_floor_mul_goldenRatio j; omega)
  · rw [← (generalizedBeatty_wythoff p q r hj).1] at hS
    obtain ⟨hw, ht⟩ := h2 _ (by have := le_floor_mul_goldenRatio j; omega) S hS
    rw [(floor_fract_lower hj).2] at ht
    have hf0 : 0 < Int.fract ((j : ℝ) * φ) := by
      simpa using Int.fract_intCast_mul_pos_of_irrational Real.goldenRatio_irrational
        (m := (j : ℤ)) (by omega)
    have hf1 := Int.fract_lt_one ((j : ℝ) * φ)
    have ht2 : tailSum S w.length = φ - Int.fract ((j : ℝ) * φ) := by
      rw [ht]
      linear_combination (-Int.fract ((j : ℝ) * φ)) * hsq
    obtain ⟨hk, ht'⟩ := digit_one_of_lt_tailSum hS.1 (k := (w.length : ℤ)) (by rw [ht2]; linarith)
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, Nat.cast_succ, add_sub_cancel_right, hasDigitBlock_cons]
      exact ⟨by simpa using hk, hw⟩
    rw [List.length_cons, Nat.cast_succ, ht', ht2]
    linear_combination (-1 : ℝ) * hsq
  · rw [List.length_cons, Nat.cast_succ, add_sub_cancel_right, hasDigitBlock_cons] at hw
    obtain ⟨hk, hw'⟩ := hw
    have hk' : (w.length : ℤ) ∈ S := by simpa using hk
    have hgt : φ - 1 < tailSum S w.length :=
      ((BasePhiConjugate.sum_zpow_sub_bounds hS.1 _).1 hk').1
    obtain ⟨n, hn, hNn⟩ := h3 N hN S hS hw' (by linarith)
    obtain ⟨-, ht⟩ := h2 n hn S (by rw [← hNn, Int.toNat_natCast]; exact hS)
    rw [ht] at hgt
    obtain ⟨j, hj, rfl⟩ := exists_lower_of_lt_fract hn (by nlinarith)
    exact ⟨j, hj, by rw [hNn, (generalizedBeatty_wythoff p q r hj).1]⟩

/- The tail sum of an expansion of `N ≥ 1` after a block of zeros is never `0`. -/
private theorem tailSum_ne_zero_cons {w : List ℕ}
    (h : ∀ N : ℕ, 1 ≤ N → ∀ S, IsBasePhiExpansion N S → HasDigitBlock S (w.length - 1) w →
      tailSum S w.length ≠ 0) :
    ∀ N : ℕ, 1 ≤ N → ∀ S, IsBasePhiExpansion N S → HasDigitBlock S ((0 :: w).length - 1) (0 :: w) →
      tailSum S (0 :: w).length ≠ 0 := by
  intro N hN S hS hw h0
  rw [List.length_cons, Nat.cast_succ, add_sub_cancel_right, hasDigitBlock_cons] at hw
  obtain ⟨hk, hw'⟩ := hw
  have hk' : (w.length : ℤ) ∉ S := by simpa using hk
  rw [List.length_cons, Nat.cast_succ] at h0
  exact h N hN S hS hw' (by rw [tailSum_of_not_mem hk', h0, mul_zero])

/-! ### Blocks of zeros, and blocks ending in `0` -/

-- The blocks of zeros split by the sign of `y_k` into two such sequences.

/- The block of `k ≥ 1` zeros: the expansions with a negative tail sum at `k` give
`V(L_k, L_{k-1}, r)` and those with a positive one `V(L_{k-1}, L_k - L_{k-1}, r')`, with offsets
`r, r' ∈ {0, 1}` by parity, and the tail sum at `k` is never `0`. -/
private theorem seqInv_zeros (k : ℕ) (hk : 1 ≤ k) :
    SeqInv (lucasNumber k) (lucasNumber (k - 1)) (if Even k then 1 else 0) (List.replicate k 0)
        (fun f => -f) (fun y => y < 0) ∧
      SeqInv (lucasNumber (k - 1)) ((lucasNumber k : ℤ) - lucasNumber (k - 1))
        (if Even (k - 1) then 1 else 0) (List.replicate k 0) (fun f => φ * f) (fun y => 0 < y) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ S, IsBasePhiExpansion N S →
        HasDigitBlock S ((List.replicate k 0).length - 1) (List.replicate k 0) →
        tailSum S (List.replicate k 0).length ≠ 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [lucasNumber_one, lucasNumber_zero] using seqInv_zero_neg
    · simpa [lucasNumber_one, lucasNumber_zero] using seqInv_zero_pos
    · intro N hN S hS hw
      simp only [List.replicate_one, List.length_singleton, Nat.cast_one] at hw ⊢
      rw [sub_self, hasDigitBlock_cons] at hw
      exact tailSum_one_ne_zero hN hS fun h => absurd (hw.1.mp h) (by norm_num)
  | succ k hk ih =>
    obtain ⟨hQ, hP, hC⟩ := ih
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hL := lucasNumber_add_two m
    simp only [Nat.add_sub_cancel] at hQ hP hC ⊢
    rw [List.replicate_succ]
    refine ⟨?_, ?_, tailSum_ne_zero_cons hC⟩
    · convert seqInv_neg_of_pos hP using 1
      · push_cast [hL]
        ring
      · ring
      · simp [Nat.even_add_one]
    · convert seqInv_pos_of_neg hQ using 1
      push_cast [hL]
      ring

/- Words over `{0, 1}` ending in `0`, with no two adjacent letters `1`, not all `0`. -/
private theorem seqInv_word : ∀ w : List ℕ, 2 ≤ w.length → (∀ d ∈ w, d ≤ 1) →
    List.IsChain (fun a b => ¬ (a = 1 ∧ b = 1)) w → w.getLast? = some 0 →
    w ≠ List.replicate w.length 0 →
    ∃ γ : ℤ, γ ≤ 0 ∧
      if w.head? = some 0 then
        SeqInv (lucasNumber (w.length - 2)) (lucasNumber (w.length - 3)) γ w
          (fun f => φ - φ ^ 2 * f) (fun _ => True)
      else
        SeqInv (lucasNumber (w.length - 1)) (lucasNumber (w.length - 2)) γ w
          (fun f => φ * f - 1) (fun _ => True) := by
  intro w
  induction w with
  | nil => intro h; simp at h
  | cons d rest ih =>
    intro hlen hd hchain hlast hne
    have hd1 : d ≤ 1 := hd d (by simp)
    have hrest1 : 1 ≤ rest.length := by simp at hlen; omega
    have hrest_ne : rest ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast' : rest.getLast? = some 0 := by
      obtain ⟨e, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
      simpa [List.getLast?_cons_cons] using hlast
    by_cases hz : rest = List.replicate rest.length 0
    · -- the block `1 0^k`
      set k := rest.length with hk
      have hd' : d = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with h | h
        · refine absurd (List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩) hne
          rcases List.mem_cons.mp hb with rfl | hb
          · exact h
          · exact (List.eq_replicate_iff.mp hz).2 b hb
        · exact h
      subst hd'
      obtain ⟨-, hP, -⟩ := seqInv_zeros k hrest1
      have hinv := seqInv_one_cons_of_pos hP
      have hpos : 1 ≤ lucasNumber (k - 1) := by
        rcases Nat.eq_zero_or_pos (k - 1) with h | h
        · rw [h, lucasNumber_zero]; omega
        · obtain ⟨j, hj⟩ : ∃ j, k - 1 = j + 1 := ⟨k - 2, by omega⟩
          rw [hj, lucasNumber_add_one_eq_fib_add_fib]
          have := Nat.fib_pos.mpr (show 0 < j + 2 by omega)
          omega
      refine ⟨(if Even (k - 1) then 1 else 0) - lucasNumber (k - 1), ?_, ?_⟩
      · split_ifs <;> omega
      · rw [← hz] at hinv
        simp only [List.head?_cons, Option.some.injEq, one_ne_zero, ↓reduceIte, List.length_cons,
          Nat.add_sub_cancel, ← hk]
        convert hinv using 1
        · ring
        · congr 1
    · -- `rest` is itself such a word
      have hd_rest : ∀ e ∈ rest, e ≤ 1 := fun e he => hd e (by simp [he])
      have hchain_rest : List.IsChain (fun a b => ¬ (a = 1 ∧ b = 1)) rest := hchain.tail
      obtain ⟨e, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
      have hlen2 : 2 ≤ (e :: rest').length := by
        by_contra hlt
        have hr' : rest' = [] :=
          List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at hlt; omega)
        subst hr'
        have : e = 0 := by simpa using hlast'
        subst this
        exact hz rfl
      obtain ⟨γ, hγ, hinv⟩ := ih hlen2 hd_rest hchain_rest hlast' hz
      have he1 : e ≤ 1 := hd_rest e (by simp)
      have hde : ¬ (d = 1 ∧ e = 1) := (List.isChain_cons_cons.mp hchain).1
      -- a block starting with `0` has length at least `3`
      have hlen3 : e = 0 → 3 ≤ (e :: rest').length := by
        intro he0
        by_contra hlt
        have h2 : rest'.length = 1 := by
          rw [List.length_cons] at hlen2 hlt
          omega
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h2
        have : x = 0 := by simpa using hlast'
        subst this
        subst he0
        exact hz rfl
      set n := (e :: rest').length with hn
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with rfl | rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he1 with rfl | rfl
      · -- `0 0 …`
        have h3 := hlen3 rfl
        simp only [List.head?_cons, ↓reduceIte] at hinv
        have hL := lucasNumber_add_two (n - 3)
        rw [show n - 3 + 2 = n - 1 by omega, show n - 3 + 1 = n - 2 by omega] at hL
        refine ⟨γ - lucasNumber (n - 2), by omega, ?_⟩
        simp only [List.head?_cons, ↓reduceIte, List.length_cons, ← hn]
        convert seqInv_zero_cons_of_high hinv using 1
        · rw [show n + 1 - 2 = n - 1 by omega, hL]
          push_cast
          ring
        · rw [show n + 1 - 3 = n - 2 by omega]
      · -- `0 1 …`
        simp only [List.head?_cons, Option.some.injEq, one_ne_zero, ↓reduceIte] at hinv
        refine ⟨γ, hγ, ?_⟩
        simp only [List.head?_cons, ↓reduceIte, List.length_cons, ← hn]
        rw [show n + 1 - 2 = n - 1 by omega, show n + 1 - 3 = n - 2 by omega]
        exact seqInv_zero_cons_of_low hinv
      · -- `1 0 …`
        have h3 := hlen3 rfl
        simp only [List.head?_cons, ↓reduceIte] at hinv
        have hL := lucasNumber_add_two (n - 2)
        have hL' := lucasNumber_add_two (n - 3)
        rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at hL
        rw [show n - 3 + 2 = n - 1 by omega, show n - 3 + 1 = n - 2 by omega] at hL'
        refine ⟨γ, hγ, ?_⟩
        simp only [List.head?_cons, Option.some.injEq, one_ne_zero, ↓reduceIte, List.length_cons,
          ← hn, Nat.add_sub_cancel]
        convert seqInv_one_cons hinv using 1
        · rw [hL, hL']
          push_cast
          ring
        · rw [show n + 1 - 2 = n - 1 by omega, hL']
          push_cast
          ring
      · exact absurd ⟨rfl, rfl⟩ hde

/-! ### Reading off the occurrence sets -/

private theorem mem_iff_of_seqInv {p q r : ℤ} {w : List ℕ} {Y : ℝ → ℝ}
    (h : SeqInv p q r w Y (fun _ => True)) {N : ℕ} (hN : 1 ≤ N) :
    N ∈ basePhiOccurrences (w.length - 1) w ↔ (N : ℤ) ∈ beattySet p q r := by
  constructor
  · rintro ⟨S, hS, hw⟩
    obtain ⟨n, hn, hNn⟩ := h.2.2 N hN S hS hw trivial
    exact ⟨n, hn, hNn⟩
  · rintro ⟨n, hn, hNn⟩
    obtain ⟨S, hS⟩ := exists_isBasePhiExpansion N
    exact ⟨S, hS, (h.2.1 n hn S (by rw [← hNn, Int.toNat_natCast]; exact hS)).1⟩

private theorem mem_iff_of_zeros {p q r p' q' r' : ℤ} {w : List ℕ}
    (hQ : SeqInv p q r w (fun f => -f) (fun y => y < 0))
    (hP : SeqInv p' q' r' w (fun f => φ * f) (fun y => 0 < y))
    (hC : ∀ N : ℕ, 1 ≤ N → ∀ S, IsBasePhiExpansion N S → HasDigitBlock S (w.length - 1) w →
      tailSum S w.length ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    N ∈ basePhiOccurrences (w.length - 1) w ↔
      (N : ℤ) ∈ beattySet p q r ∪ beattySet p' q' r' := by
  constructor
  · rintro ⟨S, hS, hw⟩
    rcases lt_or_gt_of_ne (hC N hN S hS hw) with h | h
    · obtain ⟨n, hn, hNn⟩ := hQ.2.2 N hN S hS hw h
      exact Or.inl ⟨n, hn, hNn⟩
    · obtain ⟨n, hn, hNn⟩ := hP.2.2 N hN S hS hw h
      exact Or.inr ⟨n, hn, hNn⟩
  · obtain ⟨S, hS⟩ := exists_isBasePhiExpansion N
    rintro (⟨n, hn, hNn⟩ | ⟨n, hn, hNn⟩)
    · exact ⟨S, hS, (hQ.2.1 n hn S (by rw [← hNn, Int.toNat_natCast]; exact hS)).1⟩
    · exact ⟨S, hS, (hP.2.1 n hn S (by rw [← hNn, Int.toNat_natCast]; exact hS)).1⟩

private theorem disjoint_of_zeros {p q r p' q' r' : ℤ} {w : List ℕ}
    (hQ : SeqInv p q r w (fun f => -f) (fun y => y < 0))
    (hP : SeqInv p' q' r' w (fun f => φ * f) (fun y => 0 < y)) :
    Disjoint (beattySet p q r) (beattySet p' q' r') := by
  rw [Set.disjoint_left]
  rintro x ⟨n, hn, rfl⟩ ⟨n', hn', hx⟩
  have hpos := hQ.1 n hn
  obtain ⟨S, hS⟩ := exists_isBasePhiExpansion (generalizedBeatty p q r n).toNat
  have ht := (hQ.2.1 n hn S hS).2
  have ht' := (hP.2.1 n' hn' S (by rw [← hx]; exact hS)).2
  have := Int.fract_intCast_mul_pos_of_irrational Real.goldenRatio_irrational (m := (n : ℤ))
    (by omega)
  have := Int.fract_intCast_mul_pos_of_irrational Real.goldenRatio_irrational (m := (n' : ℤ))
    (by omega)
  push_cast at *
  have := Real.goldenRatio_pos
  rw [ht] at ht'
  nlinarith

private theorem mem_beattySet₀_zero_iff {p q x : ℤ} :
    x ∈ beattySet₀ p q 0 ↔ x = 0 ∨ x ∈ beattySet p q 0 := by
  constructor
  · rintro ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl (by simp [generalizedBeatty])
    · exact Or.inr ⟨n, hn, rfl⟩
  · rintro (rfl | ⟨n, -, rfl⟩)
    · exact ⟨0, by simp [generalizedBeatty]⟩
    · exact ⟨n, rfl⟩

/- The block of `k ≥ 1` zeros, read off as a union of two disjoint generalized Beatty sets. -/
private theorem zeros_iff {k : ℕ} (hk : 1 ≤ k) {N : ℕ} (hN : 1 ≤ N) :
    (N ∈ basePhiOccurrences ((k : ℤ) - 1) (List.replicate k 0) ↔
      (N : ℤ) ∈ beattySet (lucasNumber k) (lucasNumber (k - 1)) (if Even k then 1 else 0) ∪
        beattySet (lucasNumber (k - 1)) ((lucasNumber k : ℤ) - lucasNumber (k - 1))
          (if Even (k - 1) then 1 else 0)) ∧
    Disjoint (beattySet (lucasNumber k) (lucasNumber (k - 1)) (if Even k then 1 else 0))
      (beattySet (lucasNumber (k - 1)) ((lucasNumber k : ℤ) - lucasNumber (k - 1))
        (if Even (k - 1) then 1 else 0)) ∧
    (0 : ℤ) ∉ beattySet (lucasNumber k) (lucasNumber (k - 1)) (if Even k then 1 else 0) ∧
    (0 : ℤ) ∉ beattySet (lucasNumber (k - 1)) ((lucasNumber k : ℤ) - lucasNumber (k - 1))
      (if Even (k - 1) then 1 else 0) := by
  obtain ⟨hQ, hP, hC⟩ := seqInv_zeros k hk
  have hlen : ((List.replicate k 0).length : ℤ) - 1 = (k : ℤ) - 1 := by simp
  refine ⟨?_, disjoint_of_zeros hQ hP, ?_, ?_⟩
  · rw [← hlen]
    exact mem_iff_of_zeros hQ hP hC hN
  · rintro ⟨n, hn, h⟩
    have := hQ.1 n hn
    omega
  · rintro ⟨n, hn, h⟩
    have := hP.1 n hn
    omega

end BasePhiEndBlocks

open BasePhiEndBlocks in
/-- **End blocks ending in $0$ are Lucas–Wythoff sequences.** Let $\varphi$ be the golden ratio
and $L_n$ the Lucas numbers. For integers $p, q, r$ let $V(p, q, r)$ be the set of the integers
$p \lfloor n\varphi \rfloor + qn + r$ with $n \ge 1$, and $V_0(p, q, r)$ the same set with
$n \ge 0$. For a word $w = w_{m-1} \cdots w_0$ of length $m$ over the natural numbers, let $R_w$ be
the set of natural numbers $N$ with a base phi expansion whose digit at position $i$ is $1$
exactly when $w_i = 1$, for $i = m - 1, \dots, 0$. Then:
(1) for every word $w = w_{m-1} \cdots w_0$ of length $m \ge 2$ with letters in $\{0, 1\}$, no two
consecutive letters $1$, $w_0 = 0$ and $w \ne 0^m$, there is an integer $\gamma \le 0$ such that
every natural number $N \ge 1$ lies in $R_w$ if and only if it lies in
$V(L_{m-2}, L_{m-3}, \gamma)$ when $w_{m-1} = 0$, respectively in $V(L_{m-1}, L_{m-2}, \gamma)$
when $w_{m-1} = 1$;
(2) for every $m \ge 1$ and every natural number $N \ge 1$, $N \in R_{0^{2m}}$ if and only if
$N \in V(L_{2m}, L_{2m-1}, 1) \cup V_0(L_{2m-1}, L_{2m-2}, 0)$, and $N \in R_{0^{2m+1}}$ if and
only if $N \in V_0(L_{2m+1}, L_{2m}, 0) \cup V(L_{2m}, L_{2m-1}, 1)$; moreover
$V(L_{2m}, L_{2m-1}, 1)$ and $V_0(L_{2m-1}, L_{2m-2}, 0)$ are disjoint, and
$V_0(L_{2m+1}, L_{2m}, 0)$ and $V(L_{2m}, L_{2m-1}, 1)$ are disjoint.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Theorem 7 (`integers-2024-A24-thm-7`). -/
public theorem basePhi_end_blocks_lucasWythoff :
    (∀ w : List ℕ, 2 ≤ w.length → (∀ d ∈ w, d ≤ 1) →
      List.IsChain (fun a b => ¬ (a = 1 ∧ b = 1)) w → w.getLast? = some 0 →
      w ≠ List.replicate w.length 0 →
        ∃ γ : ℤ, γ ≤ 0 ∧ ∀ N : ℕ, 1 ≤ N →
          (N ∈ basePhiOccurrences (w.length - 1) w ↔
            (N : ℤ) ∈ (if w.head? = some 0 then
              beattySet (lucasNumber (w.length - 2)) (lucasNumber (w.length - 3)) γ
            else beattySet (lucasNumber (w.length - 1)) (lucasNumber (w.length - 2)) γ))) ∧
    ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ, 1 ≤ N →
      (N ∈ basePhiOccurrences (2 * m - 1) (List.replicate (2 * m) 0) ↔
        (N : ℤ) ∈ beattySet (lucasNumber (2 * m)) (lucasNumber (2 * m - 1)) 1 ∪
          beattySet₀ (lucasNumber (2 * m - 1)) (lucasNumber (2 * m - 2)) 0) ∧
      (N ∈ basePhiOccurrences (2 * m) (List.replicate (2 * m + 1) 0) ↔
        (N : ℤ) ∈ beattySet₀ (lucasNumber (2 * m + 1)) (lucasNumber (2 * m)) 0 ∪
          beattySet (lucasNumber (2 * m)) (lucasNumber (2 * m - 1)) 1) ∧
      Disjoint (beattySet (lucasNumber (2 * m)) (lucasNumber (2 * m - 1)) 1)
        (beattySet₀ (lucasNumber (2 * m - 1)) (lucasNumber (2 * m - 2)) 0) ∧
      Disjoint (beattySet₀ (lucasNumber (2 * m + 1)) (lucasNumber (2 * m)) 0)
        (beattySet (lucasNumber (2 * m)) (lucasNumber (2 * m - 1)) 1) := by
  refine ⟨fun w hlen hd hchain hlast hne => ?_, fun m hm N hN => ?_⟩
  · obtain ⟨γ, hγ, hinv⟩ := seqInv_word w hlen hd hchain hlast hne
    refine ⟨γ, hγ, fun N hN => ?_⟩
    split_ifs at hinv ⊢
    · exact mem_iff_of_seqInv hinv hN
    · exact mem_iff_of_seqInv hinv hN
  -- the Lucas recurrence at the indices used
  have hL1 := lucasNumber_add_two (2 * m - 2)
  have hL2 := lucasNumber_add_two (2 * m - 1)
  rw [show 2 * m - 2 + 2 = 2 * m by omega, show 2 * m - 2 + 1 = 2 * m - 1 by omega] at hL1
  rw [show 2 * m - 1 + 2 = 2 * m + 1 by omega, show 2 * m - 1 + 1 = 2 * m by omega] at hL2
  have hdiff1 : (lucasNumber (2 * m) : ℤ) - lucasNumber (2 * m - 1) = lucasNumber (2 * m - 2) := by
    rw [hL1]
    push_cast
    ring
  have hdiff2 : (lucasNumber (2 * m + 1) : ℤ) - lucasNumber (2 * m) = lucasNumber (2 * m - 1) := by
    rw [hL2]
    push_cast
    ring
  have hev1 : Even (2 * m) := even_two_mul m
  have hev2 : ¬ Even (2 * m - 1) := by
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega]
    exact Nat.not_even_two_mul_add_one _
  have hev3 : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
  obtain ⟨iff1, disj1, z1Q, -⟩ := zeros_iff (k := 2 * m) (by omega) hN
  obtain ⟨iff2, disj2, -, z2P⟩ := zeros_iff (k := 2 * m + 1) (by omega) hN
  simp only [hev1, hev2, ↓reduceIte, hdiff1] at iff1 disj1 z1Q
  simp only [hev1, hev3, ↓reduceIte, Nat.add_sub_cancel, hdiff2] at iff2 disj2 z2P
  have hpos1 : ((2 * m : ℕ) : ℤ) - 1 = 2 * (m : ℤ) - 1 := by push_cast; ring
  have hpos2 : ((2 * m + 1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) := by push_cast; ring
  rw [hpos1] at iff1
  rw [hpos2] at iff2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iff1, Set.mem_union, Set.mem_union, mem_beattySet₀_zero_iff]
    simp [show N ≠ 0 by omega]
  · rw [iff2, Set.mem_union, Set.mem_union, mem_beattySet₀_zero_iff]
    simp [show N ≠ 0 by omega]
  · rw [Set.disjoint_right]
    intro x hx hx'
    rcases mem_beattySet₀_zero_iff.mp hx with rfl | hx
    · exact z1Q hx'
    · exact Set.disjoint_right.mp disj1 hx hx'
  · rw [Set.disjoint_left]
    intro x hx hx'
    rcases mem_beattySet₀_zero_iff.mp hx with rfl | hx
    · exact z2P hx'
    · exact Set.disjoint_left.mp disj2 hx hx'

end MetaMathlibExt
