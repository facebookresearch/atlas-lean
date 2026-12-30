/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffTerminalPositions
import MathlibExt.Combinatorics.WythoffMexGoldenRatio
import Mathlib.Tactic.LinearCombination

/-!
# Golden-ratio formula for Wythoff's game with terminal positions up to total 4

We prove `MetaMathlibExt.exists_fibonacciAutomatic_wythoffTerminal_four`: the mex sequence `a`
of `K^4` satisfies `a n = ⌊(n + 2)φ⌋ + g₄ (n + 1)` for a Fibonacci-automatic sequence `g₄` with
values at most `2`, and `b n = a n + n + 5` then gives the formula for `b`.

* The mex sequence satisfies `a n = n + 5 + k`, where `k` is the number of indices `j` with
  `a j ≤ n` (`mex_rec`).
* Reading the greedy Fibonacci digits of `m` gives `m` together with the value `s` of the same
  digits with place values shifted by one, and `⌊(m + 1)φ⌋ = s + 1` (`floor_coords`).
* A state of the automaton at `m ≥ 1` records `g = a (m - 1) - s - 1` and the offsets
  `a (m - 1) - a (m - 1 - j)` for `j < min 8 m`. Appending a digit `e` sends `(m, s)` to
  `(s + e, m + s + 2e)`, and the recursion computes the new state from the old one. The 29
  states reachable from the state of `m = 1` are listed explicitly, and `decide` checks that
  they are closed under this update and satisfy the conditions under which it is correct
  (`reach_closed`). The output `g` is the sequence `g₄`.

The source proves its Theorem 14 with the software Walnut, for a sequence `g₄` that it obtains
from a morphism and a coding (Section 3.3, pp. 14–15); the automaton and the argument here are
different. The digits are read with `fibValuePair` from
`MathlibExt.Combinatorics.WythoffTerminalPositions`, and `floor_coords` follows from the bound
`fibValuePair_snd_sub_goldenRatio_mul_fst_mem_Ioo` proved there.

## References

* [Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions or Blocking
  Maneuvers* (Section 3.3 and Theorem 14, pp. 14–15)][renard2026wythoff]
-/

namespace MetaMathlibExt

namespace exists_fibonacciAutomatic_wythoffTerminal_four

local notation "a" => wythoffMexA 4

/-! ### The recursion `a n = n + 5 + #{j | a j ≤ n}` -/

private theorem mex_strictMono : StrictMono a := (wythoffMex_properties 4 (by norm_num)).1

-- `a n` is the least `m > 4` that differs from `a i` and from `b i = a i + i + 5` for `i < n`.
private theorem mex_spec (n : ℕ) :
    4 < a n ∧ (∀ i < n, a n ≠ a i ∧ a n ≠ a i + i + 5) ∧
      ∀ m, 4 < m → (∀ i < n, m ≠ a i ∧ m ≠ a i + i + 5) → a n ≤ m := by
  obtain ⟨-, -, hcover, hdisj, -, -⟩ := wythoffMex_properties 4 (by norm_num)
  have hb (i : ℕ) : wythoffMexB 4 i = a i + i + 5 := rfl
  refine ⟨(hcover _).2 (Or.inl ⟨n, rfl⟩), fun i hi => ⟨(mex_strictMono hi).ne', ?_⟩,
    fun m hm h => ?_⟩
  · rw [← hb]
    exact hdisj n i
  · rcases (hcover m).1 hm with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact mex_strictMono.monotone (not_lt.mp fun hk => (h k hk).1 rfl)
    · rw [hb] at h ⊢
      by_cases hk : k < n
      · exact absurd rfl (h k hk).2
      · have := mex_strictMono.monotone (not_lt.mp hk)
        omega

private theorem mex_ge (n : ℕ) : n + 5 ≤ a n := by
  simpa [wythoffMexA_zero] using mex_strictMono.add_le_nat n 0

private theorem exists_gt (n : ℕ) : ∃ k, n < a k :=
  ⟨n, by have := mex_ge n; omega⟩

-- The number of terms of the mex sequence that are at most `n`.
private noncomputable def cnt (n : ℕ) : ℕ := Nat.find (exists_gt n)

private theorem lt_cnt (n : ℕ) : n < a (cnt n) := Nat.find_spec (exists_gt n)

private theorem cnt_le {n k : ℕ} (h : n < a k) : cnt n ≤ k := Nat.find_min' (exists_gt n) h

private theorem le_of_lt_cnt {n j : ℕ} (h : j < cnt n) : a j ≤ n :=
  not_lt.mp (Nat.find_min (exists_gt n) h)

private theorem cnt_succ (n : ℕ) :
    cnt (n + 1) = cnt n ∨ cnt (n + 1) = cnt n + 1 ∧ a (cnt n) = n + 1 := by
  have h1 := lt_cnt n
  have h2 := lt_cnt (n + 1)
  have hle : cnt n ≤ cnt (n + 1) := cnt_le (by omega)
  have hle' : cnt (n + 1) ≤ cnt n + 1 :=
    cnt_le (by have := mex_strictMono (show cnt n < cnt n + 1 by omega); omega)
  rcases Nat.lt_or_ge (cnt n) (cnt (n + 1)) with h | h
  · have := le_of_lt_cnt h
    right
    constructor <;> omega
  · left
    omega

-- `a n = n + 5 + cnt n`: every `m` with `4 < m < n + 5 + cnt n` is some `a i` or `a i + i + 5`
-- with `i < n`, and `n + 5 + cnt n` is neither.
private theorem mex_eq (n : ℕ) : a n = n + 5 + cnt n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨h4, hfresh, hmin⟩ := mex_spec n
    apply le_antisymm
    · apply hmin _ (by omega)
      intro i hi
      have hai := ih i hi
      have hci : cnt i ≤ cnt n := cnt_le (by have := lt_cnt n; omega)
      refine ⟨by omega, ?_⟩
      rcases le_or_gt (a i) n with h | h
      · have : i < cnt n := by
          by_contra hc
          have := mex_strictMono.monotone (not_lt.mp hc)
          have := lt_cnt n
          omega
        omega
      · have := cnt_le h
        omega
    · by_contra hlt
      have hcover : ∀ m, 4 < m → m < n + 5 + cnt n →
          ∃ i < n, m = a i ∨ m = a i + i + 5 := by
        intro m hm4 hmM
        have hex : ∃ j, m ≤ a j := ⟨m, by have := mex_ge m; omega⟩
        obtain ⟨j, hj1, hj2⟩ : ∃ j, m ≤ a j ∧ ∀ i < j, a i < m :=
          ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_le.mp (Nat.find_min hex hi)⟩
        rcases Nat.lt_or_ge j n with hjn | hjn
        · rcases hj1.lt_or_eq with hlt' | heq
          · cases j with
            | zero =>
              have h0 : a 0 = 5 := wythoffMexA_zero 4
              omega
            | succ j =>
              have hj := hj2 j (Nat.lt_succ_self j)
              have e1 := ih (j + 1) hjn
              have e2 := ih j (by omega)
              rcases cnt_succ j with hc | ⟨hc, hac⟩
              · omega
              · refine ⟨cnt j, ?_, Or.inr ?_⟩
                · have := mex_ge (cnt j)
                  omega
                · omega
          · exact ⟨j, hjn, Or.inl heq⟩
        · obtain _ | n := n
          · have : cnt 0 = 0 := by
              have := cnt_le (show 0 < a 0 by have := mex_ge 0; omega)
              omega
            omega
          · have hl := hj2 n (by omega)
            have e := ih n (Nat.lt_succ_self n)
            rcases cnt_succ n with hc | ⟨hc, hac⟩
            · omega
            · refine ⟨cnt n, ?_, Or.inr ?_⟩
              · have := mex_ge (cnt n)
                omega
              · omega
      obtain ⟨i, hi, h | h⟩ := hcover (a n) h4 (by omega)
      · exact (hfresh i hi).1 h
      · exact (hfresh i hi).2 h

-- If exactly `k` terms of the mex sequence are at most `n`, then `a n = n + 5 + k`.
private theorem mex_rec {n k : ℕ} (hlo : k = 0 ∨ a (k - 1) ≤ n) (hhi : n < a k) :
    a n = n + 5 + k := by
  have hk : cnt n = k := by
    apply le_antisymm (cnt_le hhi)
    by_contra h
    rcases hlo with rfl | hlo
    · omega
    · have := mex_strictMono.monotone (show cnt n ≤ k - 1 by omega)
      have := lt_cnt n
      omega
  rw [mex_eq, hk]

/-! ### Reading Fibonacci digits

Reading the digits of `m` gives the pair `fibValuePair (fibRep m) = (m, s)`, where `s` is the
value of the same digits with the place values shifted by one; then `s = ⌊(m + 1)φ⌋ - 1`. -/

private theorem floor_coords (w : List Bool) :
    ⌊(((fibValuePair w).1 + 1 : ℕ) : ℝ) * Real.goldenRatio⌋ =
      ((fibValuePair w).2 : ℤ) + 1 := by
  obtain ⟨h1, h2⟩ := fibValuePair_snd_sub_goldenRatio_mul_fst_mem_Ioo w
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-! ### The automaton

`Window (g, O) (m, s)` says that `a (m - 1 - j) + O[j] = s + 1 + g` for `j < O.length`, where
`O` has `8` entries or one entry for each of the `m` terms; with `O[0] = 0` it records
`a (m - 1) = s + 1 + g` and the offsets of the preceding terms below `a (m - 1)`. When a digit
is read, `nextE` updates the state, which is correct whenever `sideE` holds. -/

-- The least index `j` with `t < O[j]`, or the length of `O` if there is none.
private def firstAbove (O : List ℕ) (t : ℕ) : ℕ := O.findIdx fun y => decide (t < y)

private theorem firstAbove_le_length (O : List ℕ) (t : ℕ) : firstAbove O t ≤ O.length :=
  List.findIdx_le_length

private theorem le_of_lt_firstAbove {O : List ℕ} {t j : ℕ} (h : j < firstAbove O t) :
    O[j]'(h.trans_le (firstAbove_le_length O t)) ≤ t := by
  simpa using List.not_of_lt_findIdx h

private theorem lt_of_firstAbove_eq {O : List ℕ} {t j : ℕ} (hj : j < O.length)
    (h : firstAbove O t = j) : t < O[j] := by
  simpa using ((List.findIdx_eq hj).mp h).1

private theorem firstAbove_le_of_lt {O : List ℕ} {t j : ℕ} (hj : j < O.length)
    (h : t < O[j]) : firstAbove O t ≤ j := by
  by_contra hc
  have := le_of_lt_firstAbove (not_le.mp hc)
  omega

private theorem firstAbove_mono (O : List ℕ) {t u : ℕ} (htu : t ≤ u) :
    firstAbove O t ≤ firstAbove O u := by
  by_contra hc
  have hlt := not_le.mp hc
  have h1 := lt_of_firstAbove_eq (hlt.trans_le (firstAbove_le_length O t)) rfl
  have h2 := le_of_lt_firstAbove hlt
  omega

private theorem getD_of_lt {O : List ℕ} {i d : ℕ} (h : i < O.length) : O.getD i d = O[i] := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_of_le {O : List ℕ} {i d : ℕ} (h : O.length ≤ i) : O.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, h]

-- The state after reading a digit `e ∈ {0, 1}`.
private def nextE (x : ℕ × List ℕ) (e : ℕ) : ℕ × List ℕ :=
  (3 - e - firstAbove x.2 (1 + x.1 - e),
    (List.range (if x.2.length ≤ 7 then min 8 (4 + x.2.getD (x.2.length - 1) 0 - x.1 + e)
      else 8)).map fun k => k + firstAbove x.2 (1 + x.1 - e + k) - firstAbove x.2 (1 + x.1 - e))

private def next (x : ℕ × List ℕ) (b : Bool) : ℕ × List ℕ := nextE x (if b then 1 else 0)

-- Conditions on a state under which `nextE` is correct.
private def sideE (x : ℕ × List ℕ) (e : ℕ) : Bool :=
  (x.2.getD 0 1 == 0) && decide (x.1 ≤ 2) && decide (firstAbove x.2 (1 + x.1 - e) ≤ 3 - e) &&
    (decide (x.2.length ≤ 7) || decide (1 + x.1 - e + 7 < x.2.getD 7 0))

private def side (x : ℕ × List ℕ) (b : Bool) : Bool := sideE x (if b then 1 else 0)

private def Window (x : ℕ × List ℕ) (p : ℕ × ℕ) : Prop :=
  1 ≤ x.2.length ∧ x.2.length ≤ p.1 ∧ (x.2.length = p.1 ∨ x.2.length = 8) ∧
    ∀ k (hk : k < x.2.length), a (p.1 - 1 - k) + x.2[k] = p.2 + 1 + x.1

private theorem propagateE {g : ℕ} {O : List ℕ} {m s e : ℕ} (he : e ≤ 1)
    (hx : Window (g, O) (m, s)) (hs : sideE (g, O) e = true) :
    Window (nextE (g, O) e) (s + e, m + s + 2 * e) := by
  obtain ⟨hlen1, hlenm, hcomp, hval⟩ := hx
  simp only [sideE, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  obtain ⟨⟨⟨hhead, hg⟩, hN⟩, hfull⟩ := hs
  dsimp only at hlen1 hlenm hcomp hval hhead hg hN hfull
  have hO0 : O[0] = 0 := by rwa [getD_of_lt hlen1] at hhead
  have key : ∀ k, k < s + e → (O.length ≤ 7 ∨ 1 + g - e + k < O.getD 7 0) →
      a (s + e - 1 - k) = s + e - 1 - k + 5 + (m - firstAbove O (1 + g - e + k)) := by
    intro k hk hcase
    have hNle := firstAbove_le_length O (1 + g - e + k)
    have hNpos : 0 < firstAbove O (1 + g - e + k) := by
      by_contra hc
      have := lt_of_firstAbove_eq hlen1 (Nat.eq_zero_of_not_pos hc)
      omega
    apply mex_rec
    · by_cases hlt : firstAbove O (1 + g - e + k) < O.length
      · right
        have h1 := lt_of_firstAbove_eq hlt rfl
        have h2 := hval _ hlt
        rw [show m - firstAbove O (1 + g - e + k) - 1 = m - 1 - firstAbove O (1 + g - e + k)
          by omega]
        omega
      · left
        rcases hcase with h7 | h7
        · rcases hcomp with h | h <;> omega
        · exfalso
          have h8 : 7 < O.length := by
            by_contra hc
            rw [getD_of_le (by omega)] at h7
            omega
          rw [getD_of_lt h8] at h7
          have := firstAbove_le_of_lt h8 h7
          omega
    · have hj : firstAbove O (1 + g - e + k) - 1 < O.length := by omega
      have h1 := le_of_lt_firstAbove
        (show firstAbove O (1 + g - e + k) - 1 < firstAbove O (1 + g - e + k) by omega)
      have h2 := hval _ hj
      rw [show m - firstAbove O (1 + g - e + k) = m - 1 - (firstAbove O (1 + g - e + k) - 1)
        by omega]
      omega
  have hsm : m + 1 ≤ s := by
    have h0 := hval 0 hlen1
    have := mex_ge (m - 1 - 0)
    omega
  have hcomplete : O.length ≤ 7 →
      O.length = m ∧ 4 + O.getD (O.length - 1) 0 - g + e = s + e := by
    intro h7
    have hm : O.length = m := by rcases hcomp with h | h <;> omega
    refine ⟨hm, ?_⟩
    rw [getD_of_lt (by omega)]
    have := hval (O.length - 1) (by omega)
    rw [show m - 1 - (O.length - 1) = 0 by omega, wythoffMexA_zero] at this
    omega
  have hlen : (nextE (g, O) e).2.length =
      if O.length ≤ 7 then min 8 (4 + O.getD (O.length - 1) 0 - g + e) else 8 := by
    simp [nextE]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlen]
    split_ifs <;> omega
  · rw [hlen]
    split_ifs with h7
    · have := hcomplete h7
      omega
    · omega
  · rw [hlen]
    split_ifs with h7
    · have := hcomplete h7
      omega
    · omega
  · intro k hk
    have hk' := hk
    rw [hlen] at hk'
    have hks : k < s + e := by
      split_ifs at hk' with h7
      · have := hcomplete h7
        omega
      · omega
    have hcase : O.length ≤ 7 ∨ 1 + g - e + k < O.getD 7 0 := by
      by_cases h7 : O.length ≤ 7
      · exact Or.inl h7
      · simp only [h7, ↓reduceIte] at hk'
        rcases hfull with hf | hf
        · exact absurd hf h7
        · exact Or.inr (by omega)
    have hak := key k hks hcase
    have hmono := firstAbove_mono O (show 1 + g - e ≤ 1 + g - e + k by omega)
    have hNk := firstAbove_le_length O (1 + g - e + k)
    simp only [nextE, List.getElem_map, List.getElem_range]
    omega

private theorem propagate {x : ℕ × List ℕ} {p : ℕ × ℕ} (b : Bool) (hx : Window x p)
    (hs : side x b = true) : Window (next x b) (fibValuePairStep p b) := by
  obtain ⟨g, O⟩ := x
  obtain ⟨m, s⟩ := p
  cases b
  · simpa [next, fibValuePairStep] using propagateE (e := 0) (by norm_num) hx hs
  · simpa [next, fibValuePairStep] using propagateE (e := 1) (by norm_num) hx hs

-- The states reachable from `(2, [0])`, the state of `m = 1`.
private def reach : List (ℕ × List ℕ) := [(2, [0]), (2, [0, 1]), (1, [0, 1, 2]),
  (0, [0, 1, 2, 3]), (0, [0, 1, 2, 3, 4]), (0, [0, 2, 3, 4, 5, 6]), (1, [0, 2, 4, 5, 6, 7, 8]),
  (1, [0, 2, 4, 6, 7, 8, 9, 10]), (1, [0, 2, 4, 6, 8, 9, 10, 11]),
  (2, [0, 2, 4, 6, 8, 10, 11, 12]), (1, [0, 1, 3, 5, 7, 9, 11, 12]),
  (1, [0, 2, 3, 5, 7, 9, 11, 13]), (1, [0, 1, 3, 4, 6, 8, 10, 12]),
  (1, [0, 2, 3, 5, 6, 8, 10, 12]), (1, [0, 1, 3, 4, 6, 7, 9, 11]),
  (1, [0, 2, 3, 5, 6, 8, 9, 11]), (0, [0, 1, 3, 4, 6, 7, 9, 10]),
  (1, [0, 2, 4, 5, 7, 8, 10, 11]), (0, [0, 1, 3, 5, 6, 8, 9, 11]),
  (1, [0, 2, 3, 5, 7, 8, 10, 11]), (1, [0, 2, 4, 5, 7, 9, 10, 12]),
  (0, [0, 1, 3, 5, 6, 8, 10, 11]), (1, [0, 2, 3, 5, 7, 8, 10, 12]),
  (1, [0, 1, 3, 5, 6, 8, 10, 11]), (1, [0, 1, 3, 4, 6, 8, 9, 11]),
  (1, [0, 2, 3, 5, 6, 8, 10, 11]), (1, [0, 2, 4, 5, 7, 8, 10, 12]),
  (1, [0, 1, 3, 5, 6, 8, 9, 11]), (0, [0, 1, 3, 4, 6, 8, 9, 11])]

private theorem reach_closed : ∀ x ∈ reach, ∀ b : Bool, next x b ∈ reach ∧ side x b = true := by
  decide

private abbrev State := Option {x // x ∈ reach}

private def delta : State → Bool → State
  | none, false => none
  | none, true => some ⟨(2, [0]), by decide⟩
  | some x, b => some ⟨next x.1 b, (reach_closed x.1 x.2 b).1⟩

private def output : State → ℕ
  | none => 1
  | some x => x.1.1

private def Spec : State → ℕ × ℕ → Prop
  | none, p => p = (0, 0)
  | some x, p => Window x.1 p

private theorem state_spec (w : List Bool) : Spec (w.foldl delta none) (fibValuePair w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [List.foldl_append, fibValuePair_append_singleton]
    simp only [List.foldl_cons, List.foldl_nil]
    generalize w.foldl delta none = q at ih
    rcases q with _ | x
    · simp only [Spec] at ih
      rw [ih]
      cases b
      · rfl
      · refine ⟨by decide, by decide, Or.inl rfl, fun k hk => ?_⟩
        have hk0 : k = 0 := by simpa using hk
        subst hk0
        simp [fibValuePairStep, wythoffMexA_zero]
    · exact propagate b ih (reach_closed x.1 x.2 b).2

end exists_fibonacciAutomatic_wythoffTerminal_four

open exists_fibonacciAutomatic_wythoffTerminal_four in
/-- **Golden-ratio formula for Wythoff's game with terminal positions up to total 4.** Let
$\varphi$ be the golden ratio. Let $a_n$ be the least natural number greater than $4$ that
differs from $a_i$ and $b_i$ for all $i < n$, and let $b_n = a_n + n + 5$. Then there is a
Fibonacci-automatic sequence $g_4 : \mathbb{N} \to \mathbb{N}$ with $g_4(n) \le 2$ for all $n$
such that, for every $n \ge 0$, $a_n = \lfloor (n + 2)\varphi \rfloor + g_4(n + 1)$ and
$b_n = \lfloor (n + 2)\varphi^2 \rfloor + g_4(n + 1) + 3$.

Here $(a_n, b_n)$ are the mex pairs of $K^4$, Wythoff's game in which every position $(x, y)$
with $x + y \le 4$ is terminal; by Theorem 17 of the source they are its non-terminal
P-positions with $a_n < b_n$.

Source: Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions
or Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6,
Theorem 14 (`jis-2026-26.1.6-thm-14`). -/
public theorem exists_fibonacciAutomatic_wythoffTerminal_four :
    ∃ g₄ : ℕ → ℕ, IsFibonacciAutomatic g₄ ∧ (∀ n, g₄ n ≤ 2) ∧ ∀ n,
      (wythoffMexA 4 n : ℤ) = ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋ + g₄ (n + 1) ∧
      (wythoffMexB 4 n : ℤ) = ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋ + g₄ (n + 1) + 3 := by
  refine ⟨fun n => output ((fibRep n).foldl delta none),
    ⟨State, inferInstance, delta, none, output, fun _ => rfl⟩, fun n => ?_, fun n => ?_⟩
  · change output ((fibRep n).foldl delta none) ≤ 2
    generalize (fibRep n).foldl delta none = q
    rcases q with _ | ⟨x, hx⟩
    · simp [output]
    · have := (reach_closed x hx false).2
      simp only [side, sideE, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.1.2
  · dsimp only
    have hrep := fibValuePair_fibRep_fst (n + 1)
    have hspec := state_spec (fibRep (n + 1))
    have hfl : ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋ =
        ((fibValuePair (fibRep (n + 1))).2 : ℤ) + 1 := by
      have := floor_coords (fibRep (n + 1))
      rwa [hrep] at this
    have hfl2 : ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋ =
        ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋ + (n + 2 : ℕ) := by
      rw [Real.goldenRatio_sq, mul_add, mul_one, ← Int.cast_natCast, Int.floor_add_intCast]
    generalize (fibRep (n + 1)).foldl delta none = q at hspec ⊢
    rcases q with _ | ⟨x, hx⟩
    · simp only [Spec] at hspec
      rw [hspec] at hrep
      simp at hrep
    · simp only [Spec] at hspec
      obtain ⟨hlen1, -, -, hval⟩ := hspec
      have h0 := hval 0 hlen1
      have hside := (reach_closed x hx false).2
      simp only [side, sideE, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hside
      rw [getD_of_lt hlen1] at hside
      have hx0 : x.2[0] = 0 := hside.1.1.1
      rw [hrep, hx0] at h0
      have ha : wythoffMexA 4 n = (fibValuePair (fibRep (n + 1))).2 + 1 + x.1 := by simpa using h0
      simp only [output]
      rw [hfl2, hfl, wythoffMexB, ha]
      push_cast
      omega

end MetaMathlibExt
