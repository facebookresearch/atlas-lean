/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.SortingByReversals

/-!
# The greedy breakpoint algorithm for unsigned sorting by reversals

An unsigned permutation `π` of `1, …, n` is framed by `π_0 = 0` and `π_{n+1} = n + 1`. A reversal
`(i, j)` with `1 ≤ i < j ≤ n` reverses the block `π_i … π_j`. A breakpoint is an adjacent pair
`(π_t, π_{t+1})`, `0 ≤ t ≤ n`, whose values do not differ by one; `φ(π)` is the number of
breakpoints. A strip is a maximal run of positions without breakpoints; a strip is decreasing if its
values decrease, where a single element is a decreasing strip unless it is `π_0` or `π_{n+1}`.
`OPT(π)` is the least number of reversals that sort `π`.

The greedy algorithm repeatedly chooses a reversal removing the most breakpoints, resolving ties
among reversals that remove one breakpoint in favour of reversals that leave a decreasing strip
(Fig. 2).

**Theorem 1** (Kececioglu–Sankoff 1995). The greedy algorithm sorts every permutation `π` with
at most `φ(π)` reversals.

**Corollary 1** (Kececioglu–Sankoff 1995). Since a reversal removes at most two breakpoints,
`OPT(π) ≥ φ(π)/2`, so the greedy algorithm uses at most `2 OPT(π)` reversals.

A greedy run is any sequence of reversals in which each reversal is a greedy choice at a
permutation other than the identity; every choice the algorithm may make is covered. Theorem 1
is stated as: every greedy run has at most `φ(π)` reversals, and some greedy run reaches the
identity. Corollary 1 is stated as `greedyRun_length_le_two_mul_udist`, from Theorem 1 and
`ub_le_two_mul_udist`. The `O(n²)` time and `O(n)` space bounds, and the paper's exact
branch-and-bound algorithm, are not stated.

Unsigned permutations, block reversals, the framed breakpoint count `φ` and the reversal distance
are the canonical `UValid`, `revBlock`, `ubreaks` and `udist` of
`CSLibExt.Bioinformatics.Rearrangement.SortingByReversals` (lists over `ℤ`, zero-based positions:
the block `π_i … π_j` is `revBlock π (i - 1) (j - 1)`), where `ubreaks_eq_zero_iff` shows that the
identity is the only unsigned permutation without breakpoints.

Sources: J. Kececioglu and D. Sankoff, "Exact and approximation algorithms for sorting by
reversals, with application to genome rearrangement", Algorithmica 13(1-2):180-210, 1995,
doi:10.1007/BF01188586, Theorem 1 and Corollary 1.

The proof uses the breakpoint count minus one when a decreasing strip exists. A neutral reversal
creates such a strip; the one-breakpoint tie rule preserves the credit when needed; losing it on a
two-breakpoint improvement still decreases the potential.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.GreedyReversal

open Cslib.Bioinformatics.Rearrangement.SortingByReversals

/-- The identity permutation `[1, …, n]`. -/
def identity (n : ℕ) : List ℤ :=
  (List.Icc 1 n).map Int.ofNat

/-- The framed list `[0, π_1, …, π_n, n + 1]`. -/
def framed (n : ℕ) (π : List ℤ) : List ℤ :=
  0 :: π ++ [Int.ofNat (n + 1)]

/-- A reversal of an unsigned permutation of `1, …, n`, in zero-based positions: `i < j < n`, so
the block has at least two elements (a one-element reversal changes nothing). -/
def IsReversal (n : ℕ) (r : ℕ × ℕ) : Prop :=
  r.1 < r.2 ∧ r.2 < n

/-- The number of breakpoints removed by the reversal `r` (negative if it creates more breakpoints
than it removes). -/
def removal (n : ℕ) (π : List ℤ) (r : ℕ × ℕ) : ℤ :=
  (ubreaks n π : ℤ) - ubreaks n (revBlock π r.1 r.2)

/-- `π` has a decreasing strip: some framed position `1 ≤ t ≤ n` is a strip of a single element
(breakpoints on both sides, `isGap = 1`), or has `π_{t+1} + 1 = π_t` (it lies in a decreasing
strip of length at least two). -/
def HasDecreasingStrip (n : ℕ) (π : List ℤ) : Prop :=
  ∃ t, 1 ≤ t ∧ t ≤ n ∧
    ((isGap ((framed n π).getD (t - 1) 0) ((framed n π).getD t 0) = 1 ∧
        isGap ((framed n π).getD t 0) ((framed n π).getD (t + 1) 0) = 1) ∨
      (framed n π).getD (t + 1) 0 + 1 = (framed n π).getD t 0)

/-- `r` is a greedy choice at `π` (Kececioglu–Sankoff, Fig. 2): a reversal removing the most
breakpoints among all reversals, resolving ties among reversals that remove one breakpoint in
favour of reversals that leave a decreasing strip: if `r` removes exactly one breakpoint and some
reversal removing exactly one breakpoint leaves a decreasing strip, then so does `r`. Ties among
reversals removing two (or at most zero) breakpoints are unrestricted. -/
def IsGreedyChoice (n : ℕ) (π : List ℤ) (r : ℕ × ℕ) : Prop :=
  IsReversal n r ∧ (∀ r', IsReversal n r' → removal n π r' ≤ removal n π r) ∧
    (removal n π r = 1 →
      (∃ r', IsReversal n r' ∧ removal n π r' = 1 ∧
        HasDecreasingStrip n (revBlock π r'.1 r'.2)) →
      HasDecreasingStrip n (revBlock π r.1 r.2))

/-- A greedy run from `π`: a sequence of reversals, each a greedy choice at a permutation that is
not the identity. -/
inductive GreedyRun (n : ℕ) : List ℤ → List (ℕ × ℕ) → Prop where
  | nil (π : List ℤ) : GreedyRun n π []
  | cons (π : List ℤ) (r : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
      π ≠ identity n → IsGreedyChoice n π r → GreedyRun n (revBlock π r.1 r.2) rest →
        GreedyRun n π (r :: rest)

/-- The result of applying the reversals `rs` in order to `π`. -/
def applyAll (π : List ℤ) (rs : List (ℕ × ℕ)) : List ℤ :=
  rs.foldl (fun l r => revBlock l r.1 r.2) π

private theorem length_of_valid {n : ℕ} {p : List ℤ} (h : UValid n p) : p.length = n :=
  h.length_eq.trans (target_length n)

private theorem mem_body {n : ℕ} {p : List ℤ} (h : UValid n p) (x : ℤ) :
    x ∈ p ↔ 1 ≤ x ∧ x ≤ (n : ℤ) := by
  rw [h.mem_iff, List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm0 : m ∈ List.range' 1 n := by simpa [List.Icc] using hm
    obtain ⟨i, hi, he⟩ := List.mem_range'.mp hm0
    simp only [Int.ofNat_eq_natCast]
    omega
  · intro hx
    refine ⟨x.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
    have hmem : x.toNat ∈ List.range' 1 n := by
      exact List.mem_range'.mpr ⟨x.toNat - 1, by omega, by omega⟩
    simpa [List.Icc] using hmem

private theorem body_nodup {n : ℕ} {p : List ℤ} (h : UValid n p) : p.Nodup := by
  apply h.nodup_iff.mpr
  clear h
  induction n with
  | zero => simp [List.Icc]
  | succ n ih =>
    rw [target_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy
    have hv : UValid n ((List.Icc 1 n).map Int.ofNat) := List.Perm.refl _
    have hx' := (mem_body hv x).mp hx
    have hy' : y = Int.ofNat (n + 1) := List.mem_singleton.mp hy
    simp only [Int.ofNat_eq_natCast] at hy'
    omega

private theorem mem_frame {n : ℕ} {p : List ℤ} (h : UValid n p) (x : ℤ) :
    x ∈ framed n p ↔ 0 ≤ x ∧ x ≤ (n : ℤ) + 1 := by
  simp only [framed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_body h,
    Int.ofNat_eq_natCast]
  omega

private theorem nodup_frame {n : ℕ} {p : List ℤ} (h : UValid n p) :
    (framed n p).Nodup := by
  unfold framed
  rw [List.nodup_append, List.nodup_cons]
  refine ⟨⟨?_, body_nodup h⟩, by simp, ?_⟩
  · intro hm
    have hh := (mem_body h 0).mp hm
    omega
  · intro x hx y hy
    simp only [List.mem_cons, mem_body h] at hx
    have hy' : y = Int.ofNat (n + 1) := List.mem_singleton.mp hy
    simp only [Int.ofNat_eq_natCast] at hy'
    omega

private def value (n : ℕ) (p : List ℤ) (t : ℕ) : ℤ := (framed n p).getD t 0

private theorem length_frame {n : ℕ} {p : List ℤ} (h : UValid n p) :
    (framed n p).length = n + 2 := by simp [framed, length_of_valid h, Nat.add_assoc]

private theorem getD_get {xs : List ℤ} {i : ℕ} (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem value_inj {n : ℕ} {p : List ℤ} (h : UValid n p) {i j : ℕ}
    (hi : i ≤ n + 1) (hj : j ≤ n + 1) (he : value n p i = value n p j) : i = j := by
  have hi' : i < (framed n p).length := by rw [length_frame h]; omega
  have hj' : j < (framed n p).length := by rw [length_frame h]; omega
  unfold value at he
  rw [getD_get hi', getD_get hj'] at he
  exact (nodup_frame h).eq_of_getElem_eq hi' hj' he

private theorem value_range {n : ℕ} {p : List ℤ} (h : UValid n p) {i : ℕ}
    (hi : i ≤ n + 1) : 0 ≤ value n p i ∧ value n p i ≤ (n : ℤ) + 1 := by
  have hi' : i < (framed n p).length := by rw [length_frame h]; omega
  unfold value
  rw [getD_get hi']
  exact (mem_frame h _).mp (List.getElem_mem hi')

private theorem exists_value {n : ℕ} {p : List ℤ} (h : UValid n p) {z : ℤ}
    (hl : 0 ≤ z) (hr : z ≤ (n : ℤ) + 1) : ∃ i ≤ n + 1, value n p i = z := by
  obtain ⟨i, hi, hz⟩ := List.getElem_of_mem ((mem_frame h z).mpr ⟨hl, hr⟩)
  exact ⟨i, by rw [length_frame h] at hi; omega, (getD_get hi).trans hz⟩

private theorem value_zero (n : ℕ) (p : List ℤ) : value n p 0 = 0 := rfl

private theorem value_last {n : ℕ} {p : List ℤ} (h : UValid n p) :
    value n p (n + 1) = (n : ℤ) + 1 := by
  have hl := length_of_valid h
  unfold value framed
  rw [List.getD_eq_getElem?_getD]
  change ((p ++ [Int.ofNat (n + 1)])[n]?).getD 0 = _
  rw [List.getElem?_append_right (show p.length ≤ n by omega), hl, Nat.sub_self]
  simp

private theorem value_interior {n : ℕ} {p : List ℤ} (h : UValid n p) {i : ℕ}
    (h0 : 0 < i) (hn : i ≤ n) : 1 ≤ value n p i ∧ value n p i ≤ (n : ℤ) := by
  have hv := value_range h (i := i) (by omega)
  have ha : value n p i ≠ 0 := by
    intro hz
    have he := value_inj h (i := i) (j := 0) (by omega) (by omega)
      (hz.trans (value_zero n p).symm)
    omega
  have hb : value n p i ≠ (n : ℤ) + 1 := by
    intro hz
    have he := value_inj h (i := i) (j := n + 1) (by omega) (by omega)
      (hz.trans (value_last h).symm)
    omega
  omega

private theorem gap_zero (x y : ℤ) : isGap x y = 0 ↔ y = x + 1 ∨ x = y + 1 := by
  unfold isGap
  split <;> omega

private theorem gap_one (x y : ℤ) : isGap x y = 1 ↔ y ≠ x + 1 ∧ x ≠ y + 1 := by
  have hh := gap_zero x y
  have hb := isGap_le_one x y
  omega

-- A bad interior vertex has no ascending edge touching it. Endpoints are
-- treated separately: isolated sentinels do not count as decreasing strips.
private def bad (n : ℕ) (p : List ℤ) (t : ℕ) : Prop :=
  0 < t ∧ t ≤ n ∧ value n p t ≠ value n p (t - 1) + 1 ∧
    value n p (t + 1) ≠ value n p t + 1

private theorem desc_forward_bad {n : ℕ} {p : List ℤ} (h : UValid n p) {t : ℕ}
    (ht0 : 0 < t) (htn : t ≤ n)
    (hdec : value n p (t + 1) + 1 = value n p t) : bad n p t := by
  refine ⟨ht0, htn, ?_, by omega⟩
  intro ha
  have e := value_inj h (i := t - 1) (j := t + 1) (by omega) (by omega) (by omega)
  omega

private theorem decreasing_iff_bad {n : ℕ} {p : List ℤ} (h : UValid n p) :
    HasDecreasingStrip n p ↔ ∃ t, bad n p t := by
  constructor
  · rintro ⟨t, ht0, htn, hg | hd⟩
    · exact ⟨t, by omega, htn, (gap_one _ _).mp hg.1 |>.1, (gap_one _ _).mp hg.2 |>.1⟩
    · exact ⟨t, desc_forward_bad h (by omega) htn hd⟩
  · rintro ⟨t, ht0, htn, hp, hn⟩
    by_cases hright : value n p (t + 1) + 1 = value n p t
    · exact ⟨t, by omega, htn, Or.inr hright⟩
    by_cases hleft : value n p t + 1 = value n p (t - 1)
    · have hz : t - 1 ≠ 0 := by
        intro he
        rw [he, value_zero] at hleft
        have hh := value_interior h ht0 htn
        omega
      refine ⟨t - 1, by omega, by omega, Or.inr ?_⟩
      change value n p (t - 1 + 1) + 1 = value n p (t - 1)
      rwa [show t - 1 + 1 = t by omega]
    · exact ⟨t, by omega, htn, Or.inl
        ⟨(gap_one _ _).mpr ⟨hp, fun e => hleft e.symm⟩,
          (gap_one _ _).mpr ⟨hn, fun e => hright e.symm⟩⟩⟩

private theorem getD_append_left {a b : List ℤ} {k : ℕ} (hk : k < a.length) :
    (a ++ b).getD k 0 = a.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem getD_append_right {a b : List ℤ} {k : ℕ} (hk : a.length ≤ k) :
    (a ++ b).getD k 0 = b.getD (k - a.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

private theorem getD_reverse {a : List ℤ} {k : ℕ} (hk : k < a.length) :
    a.reverse.getD k 0 = a.getD (a.length - 1 - k) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse hk,
    ← List.getD_eq_getElem?_getD]

private theorem valid_reverse {n : ℕ} {p : List ℤ} (h : UValid n p) {i j : ℕ}
    (hr : i < j ∧ j < n) : UValid n (revBlock p i j) :=
  revBlock_valid n p i j h (Nat.le_of_lt hr.1) (by rw [length_of_valid h]; exact hr.2)

-- Frame coordinates are one larger than the zero-based reversal indices.
private theorem value_rev {n : ℕ} {p : List ℤ} (h : UValid n p) {i j : ℕ}
    (hr : i < j ∧ j < n) (k : ℕ) :
    value n (revBlock p i j) k =
      value n p (if i < k ∧ k ≤ j + 1 then i + j + 2 - k else k) := by
  let a := [0] ++ p.take i
  let b := (p.drop i).take (j + 1 - i)
  let c := p.drop (j + 1) ++ [Int.ofNat (n + 1)]
  have hlen := length_of_valid h
  have hj : j < p.length := by omega
  have ha : a.length = i + 1 := by
    simp only [a, List.length_append, List.length_singleton, List.length_take, hlen]
    omega
  have hb : b.length = j + 1 - i := by
    simp only [b, List.length_take, List.length_drop, hlen]
    omega
  have hab : (a ++ b).length = j + 2 := by rw [List.length_append, ha, hb]; omega
  have habr : (a ++ b.reverse).length = j + 2 := by
    rw [List.length_append, List.length_reverse, ha, hb]
    omega
  have e : framed n p = (a ++ b) ++ c := frame_eq _ _ _ _ (Nat.le_of_lt hr.1) hj
  have er : framed n (revBlock p i j) = (a ++ b.reverse) ++ c := frameR_eq _ _ _ _
  unfold value
  rw [er, e]
  by_cases hk : i < k
  · by_cases hk' : k ≤ j + 1
    · rw [ite_eq_left ⟨hk, hk'⟩]
      have h₂ : i + 1 ≤ i + j + 2 - k := by omega
      have h₃ : i + j + 2 - k < j + 2 := by omega
      rw [getD_append_left (a := a ++ b.reverse) (by omega),
        getD_append_left (a := a ++ b) (by omega),
        getD_append_right (a := a) (by omega),
        getD_append_right (a := a) (by omega), getD_reverse (by omega)]
      congr 1
      omega
    · rw [ite_eq_right (fun h' => hk' h'.2),
        getD_append_right (a := a ++ b.reverse) (by omega),
        getD_append_right (a := a ++ b) (by omega), hab, habr]
  · rw [ite_eq_right (fun h' => hk h'.1),
      getD_append_left (a := a ++ b.reverse) (by omega),
      getD_append_left (a := a ++ b) (by omega),
      getD_append_left (a := a) (by omega), getD_append_left (a := a) (by omega)]

private theorem value_rev_before {n : ℕ} {p : List ℤ} (h : UValid n p) {i j k : ℕ}
    (hr : i < j ∧ j < n) (hk : k ≤ i) : value n (revBlock p i j) k = value n p k := by
  rw [value_rev h hr, ite_eq_right (fun e => by omega)]

private theorem value_rev_after {n : ℕ} {p : List ℤ} (h : UValid n p) {i j k : ℕ}
    (hr : i < j ∧ j < n) (hk : j + 1 < k) : value n (revBlock p i j) k = value n p k := by
  rw [value_rev h hr, ite_eq_right (fun e => by omega)]

private theorem value_rev_inside {n : ℕ} {p : List ℤ} (h : UValid n p) {i j k : ℕ}
    (hr : i < j ∧ j < n) (h₁ : i < k) (h₂ : k ≤ j + 1) :
    value n (revBlock p i j) k = value n p (i + j + 2 - k) := by
  rw [value_rev h hr, ite_eq_left ⟨h₁, h₂⟩]

private def gapAt (n : ℕ) (p : List ℤ) (i : ℕ) : ℕ :=
  isGap (value n p i) (value n p (i + 1))

private theorem getD_last (l : List ℤ) (hne : l ≠ []) :
    l.getD (l.length - 1) 0 = l.getLast hne := by
  rw [List.getLast_eq_getElem, getD_get]

private theorem getD_head (l : List ℤ) (hne : l ≠ []) : l.getD 0 0 = l.head hne := by
  rw [List.head_eq_getElem, getD_get]

-- The internal contribution is the same after reversal. Only its two seams change.
private theorem removal_seams {n : ℕ} {p : List ℤ} (h : UValid n p) {i j : ℕ}
    (hr : i < j ∧ j < n) :
    removal n p (i, j) = (gapAt n p i : ℤ) + gapAt n p (j + 1) -
      gapAt n (revBlock p i j) i - gapAt n (revBlock p i j) (j + 1) := by
  let a := [0] ++ p.take i
  let b := (p.drop i).take (j + 1 - i)
  let c := p.drop (j + 1) ++ [Int.ofNat (n + 1)]
  let q := revBlock p i j
  have hlen := length_of_valid h
  have ha : a.length = i + 1 := by
    simp only [a, List.length_append, List.length_singleton, List.length_take, hlen]
    omega
  have hb : b.length = j + 1 - i := by
    simp only [b, List.length_take, List.length_drop, hlen]
    omega
  have hab : (a ++ b).length = j + 2 := by rw [List.length_append, ha, hb]; omega
  have ha0 : a ≠ [] := by simp [a]
  have hb0 : b ≠ [] := mid_nonempty p i j (Nat.le_of_lt hr.1) (by omega)
  have hc0 : c ≠ [] := by simp [c]
  have hbr : b.reverse ≠ [] := by simpa using hb0
  have ep : framed n p = (a ++ b) ++ c := frame_eq _ _ _ _ (Nat.le_of_lt hr.1) (by omega)
  have eq' : framed n q = (a ++ b.reverse) ++ c := frameR_eq _ _ _ _
  have e1 : value n p i = a.getLast ha0 := by
    unfold value
    rw [ep, getD_append_left (a := a ++ b) (by omega),
      getD_append_left (a := a) (by omega), ← getD_last a ha0, ha]
    rfl
  have e2 : value n p (i + 1) = b.head hb0 := by
    unfold value
    rw [ep, getD_append_left (a := a ++ b) (by omega),
      getD_append_right (a := a) (by omega), ha, Nat.sub_self, getD_head b hb0]
  have e3 : value n p (j + 1) = b.getLast hb0 := by
    unfold value
    rw [ep, getD_append_left (a := a ++ b) (by omega),
      getD_append_right (a := a) (by omega), ← getD_last b hb0]
    congr 1
    omega
  have e4 : value n p (j + 2) = c.head hc0 := by
    unfold value
    rw [ep, getD_append_right (a := a ++ b) (by omega), hab, Nat.sub_self, getD_head c hc0]
  have f1 : value n q i = value n p i := value_rev_before h hr (Nat.le_refl _)
  have f2 : value n q (i + 1) = value n p (j + 1) := by
    change value n (revBlock p i j) (i + 1) = _
    rw [value_rev_inside h hr (by omega) (by omega), show i + j + 2 - (i + 1) = j + 1 by omega]
  have f3 : value n q (j + 1) = value n p (i + 1) := by
    change value n (revBlock p i j) (j + 1) = _
    rw [value_rev_inside h hr (by omega) (by omega), show i + j + 2 - (j + 1) = i + 1 by omega]
  have f4 : value n q (j + 2) = value n p (j + 2) := value_rev_after h hr (by omega)
  have hp := gapCount_concat_eq a b c ha0 hb0 hc0
  have hq := gapCount_concat_eq a b.reverse c ha0 hbr hc0
  rw [gapCount_reverse, List.head_reverse hbr, List.getLast_reverse hbr] at hq
  change (gapCount (framed n p) : ℤ) - gapCount (framed n q) = _
  rw [ep, eq', hp, hq]
  change _ = (gapAt n p i : ℤ) + gapAt n p (j + 1) - gapAt n q i - gapAt n q (j + 1)
  simp only [gapAt, f1, f2, f3, f4, e1, e2, e3, e4]
  omega

private theorem no_desc_edge {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hn : ¬ HasDecreasingStrip n p) {i : ℕ} (hi : i ≤ n) :
    value n p i ≠ value n p (i + 1) + 1 := by
  intro he
  by_cases h0 : i = 0
  · subst i
    rw [value_zero] at he
    change 0 = value n p 1 + 1 at he
    have h1 := (value_range h (i := 1) (by omega)).1
    omega
  · exact hn ⟨i, by omega, hi, Or.inr he.symm⟩

private theorem gap_zero_ascending {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hn : ¬ HasDecreasingStrip n p) {i : ℕ} (hi : i ≤ n) (hg : gapAt n p i = 0) :
    value n p (i + 1) = value n p i + 1 :=
  ((gap_zero _ _).mp hg).resolve_right (no_desc_edge h hn hi)

private theorem interior_ascending {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hn : ¬ HasDecreasingStrip n p) {k : ℕ} (h0 : 0 < k) (hk : k ≤ n) :
    value n p k = value n p (k - 1) + 1 ∨ value n p (k + 1) = value n p k + 1 := by
  by_cases hl : value n p k = value n p (k - 1) + 1
  · exact Or.inl hl
  by_cases hr : value n p (k + 1) = value n p k + 1
  · exact Or.inr hr
  exact False.elim (hn ((decreasing_iff_bad h).mpr ⟨k, h0, hk, hl, hr⟩))

private theorem flip_ascending {n : ℕ} {p : List ℤ} (h : UValid n p) {i j k : ℕ}
    (hr : i < j ∧ j < n) (h₁ : i < k) (h₂ : k ≤ j)
    (ha : value n p (k + 1) = value n p k + 1) :
    HasDecreasingStrip n (revBlock p i j) := by
  let t := i + j + 1 - k
  have ht : i < t ∧ t ≤ j := by dsimp [t]; omega
  refine ⟨t, by omega, by omega, Or.inr ?_⟩
  change value n (revBlock p i j) (t + 1) + 1 = value n (revBlock p i j) t
  rw [value_rev_inside h hr (by omega) (by omega), value_rev_inside h hr ht.1 (by omega)]
  have et : i + j + 2 - (t + 1) = k := by dsimp [t]; omega
  have et' : i + j + 2 - t = k + 1 := by dsimp [t]; omega
  rwa [et, et', eq_comm]

private theorem neutral_makes_decreasing {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hn : ¬ HasDecreasingStrip n p) {i j : ℕ} (hr : i < j ∧ j < n)
    (hzero : removal n p (i, j) = 0) : HasDecreasingStrip n (revBlock p i j) := by
  by_cases has : HasDecreasingStrip n (revBlock p i j)
  · exact has
  have oldL : value n p (i + 1) = value n p i + 1 := by
    rcases interior_ascending h hn (k := i + 1) (by omega) (by omega) with he | he
    · simpa only [Nat.add_sub_cancel] using he
    · exact False.elim (has (flip_ascending h hr (by omega) (by omega) he))
  have oldR : value n p (j + 2) = value n p (j + 1) + 1 := by
    rcases interior_ascending h hn (k := j + 1) (by omega) (by omega) with he | he
    · have vj : value n p (j + 1) = value n p j + 1 := by
        simpa only [Nat.add_sub_cancel] using he
      exact False.elim (has (flip_ascending h hr (by omega) (by omega) vj))
    · exact he
  have g₁ : gapAt n p i = 0 := (gap_zero _ _).mpr (Or.inl oldL)
  have g₂ : gapAt n p (j + 1) = 0 := (gap_zero _ _).mpr (Or.inl oldR)
  have hs := removal_seams h hr
  rw [hzero, g₁, g₂] at hs
  have hq : gapAt n (revBlock p i j) i = 0 := by omega
  have newL := gap_zero_ascending (valid_reverse h hr) has (i := i) (by omega) hq
  rw [value_rev_inside h hr (by omega) (by omega), value_rev_before h hr (Nat.le_refl _),
    show i + j + 2 - (i + 1) = j + 1 by omega] at newL
  have he := value_inj h (i := i + 1) (j := j + 1) (by omega) (by omega) (oldL.trans newL.symm)
  omega

-- A reversal cut through two gaps that leaves no decreasing strip must
-- have reversed exactly the old bad vertices, provided any seam outside
-- the block that stops being a gap was already incident to a good vertex.
private theorem bad_interval {n : ℕ} {p : List ℤ} (h : UValid n p) {i j : ℕ}
    (hr : i < j ∧ j < n) (hn : ¬ HasDecreasingStrip n (revBlock p i j))
    (g₁ : gapAt n p i = 1) (g₂ : gapAt n p (j + 1) = 1)
    (left : ¬ bad n p i ∨ gapAt n (revBlock p i j) i = 1)
    (right : ¬ bad n p (j + 2) ∨ gapAt n (revBlock p i j) (j + 1) = 1) (k : ℕ) :
    bad n p k ↔ i < k ∧ k ≤ j + 1 := by
  have hq := valid_reverse h hr
  have out : ∀ t, bad n (revBlock p i j) t → False :=
    fun t ht => hn ((decreasing_iff_bad hq).mpr ⟨t, ht⟩)
  constructor
  · intro hk
    by_cases h₁ : k ≤ i
    · by_cases he : k = i
      · subst k
        apply False.elim
        rcases left with h' | h'
        · exact h' hk
        · refine out i ⟨hk.1, hk.2.1, ?_, ((gap_one _ _).mp h').1⟩
          rw [value_rev_before h hr (Nat.le_refl _), value_rev_before h hr (by omega)]
          exact hk.2.2.1
      · apply False.elim
        refine out k ⟨hk.1, hk.2.1, ?_, ?_⟩
        · rw [value_rev_before h hr h₁, value_rev_before h hr (by omega)]
          exact hk.2.2.1
        · rw [value_rev_before h hr (by omega), value_rev_before h hr h₁]
          exact hk.2.2.2
    by_cases h₂ : k ≤ j + 1
    · exact ⟨by omega, h₂⟩
    by_cases he : k = j + 2
    · subst k
      apply False.elim
      rcases right with h' | h'
      · exact h' hk
      · refine out (j + 2) ⟨hk.1, hk.2.1, ?_, ?_⟩
        · have e : j + 2 - 1 = j + 1 := by omega
          rw [e]
          exact ((gap_one _ _).mp h').1
        · rw [value_rev_after h hr (by omega), value_rev_after h hr (by omega)]
          exact hk.2.2.2
    · apply False.elim
      refine out k ⟨hk.1, hk.2.1, ?_, ?_⟩
      · rw [value_rev_after h hr (by omega), value_rev_after h hr (by omega)]
        exact hk.2.2.1
      · rw [value_rev_after h hr (by omega), value_rev_after h hr (by omega)]
        exact hk.2.2.2
  · rintro ⟨hi, hj⟩
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro he
      by_cases hx : k = i + 1
      · subst k
        exact ((gap_one _ _).mp g₁).1 (by simpa only [Nat.add_sub_cancel] using he)
      · have ek : k - 1 + 1 = k := by omega
        exact hn (flip_ascending h hr (k := k - 1) (by omega) (by omega) (by rwa [ek]))
    · intro he
      by_cases hx : k = j + 1
      · subst k
        exact ((gap_one _ _).mp g₂).1 he
      · exact hn (flip_ascending h hr hi (by omega) he)

private theorem desc_backward_bad {n : ℕ} {p : List ℤ} (h : UValid n p) {t : ℕ}
    (ht0 : 0 < t) (htn : t ≤ n)
    (hd : value n p t + 1 = value n p (t - 1)) : bad n p t := by
  refine ⟨ht0, htn, by omega, ?_⟩
  intro ha
  have e := value_inj h (i := t - 1) (j := t + 1) (by omega) (by omega) (by omega)
  omega

private theorem bad_min {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hb : ∃ t, bad n p t) :
    ∃ t, bad n p t ∧ ∀ s, bad n p s → value n p t ≤ value n p s := by
  classical
  have hex : ∃ m : ℕ, ∃ t, bad n p t ∧ (value n p t).toNat = m := by
    obtain ⟨t, ht⟩ := hb
    exact ⟨_, t, ht, rfl⟩
  obtain ⟨t, ht, he⟩ := Nat.find_spec hex
  refine ⟨t, ht, fun s hs => ?_⟩
  have key := Nat.find_min' hex ⟨s, hs, rfl⟩
  have vt := (value_interior h ht.1 ht.2.1).1
  have vs := (value_interior h hs.1 hs.2.1).1
  omega

private theorem bad_max {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hb : ∃ t, bad n p t) :
    ∃ t, bad n p t ∧ ∀ s, bad n p s → value n p s ≤ value n p t := by
  classical
  have hex : ∃ m : ℕ, ∃ t, bad n p t ∧ n - (value n p t).toNat = m := by
    obtain ⟨t, ht⟩ := hb
    exact ⟨_, t, ht, rfl⟩
  obtain ⟨t, ht, he⟩ := Nat.find_spec hex
  refine ⟨t, ht, fun s hs => ?_⟩
  have key := Nat.find_min' hex ⟨s, hs, rfl⟩
  obtain ⟨vt, vt'⟩ := value_interior h ht.1 ht.2.1
  obtain ⟨vs, vs'⟩ := value_interior h hs.1 hs.2.1
  omega

-- The least value in a decreasing strip and its predecessor each meet a
-- gap on their right. The predecessor does not lie in a decreasing strip.
private theorem min_right_gaps {n : ℕ} {p : List ℤ} (h : UValid n p) {t : ℕ}
    (ht : bad n p t) (hm : ∀ u, bad n p u → value n p t ≤ value n p u) :
    ∃ s ≤ n, ¬ bad n p s ∧ value n p s + 1 = value n p t ∧
      gapAt n p s = 1 ∧ gapAt n p t = 1 := by
  obtain ⟨vt, vt'⟩ := value_interior h ht.1 ht.2.1
  obtain ⟨s, hs, he⟩ := exists_value h (z := value n p t - 1) (by omega) (by omega)
  have hsn : s ≤ n := by
    by_cases eq : s = n + 1
    · rw [eq, value_last h] at he
      omega
    · omega
  have ns : ¬ bad n p s := by
    intro hu
    have hv := hm s hu
    omega
  refine ⟨s, hsn, ns, by omega, ?_, ?_⟩
  · apply (gap_one _ _).mpr
    constructor
    · intro asc
      have hit := value_inj h (i := s + 1) (j := t) (by omega) (by have := ht.2.1; omega)
        (by omega)
      have e : t - 1 = s := by omega
      exact ht.2.2.1 (by rw [e]; omega)
    · intro dec
      by_cases h0 : s = 0
      · subst s
        rw [value_zero] at dec
        change 0 = value n p 1 + 1 at dec
        have h1 := (value_range h (i := 1) (by omega)).1
        omega
      · exact ns (desc_forward_bad h (by omega) hsn dec.symm)
  · apply (gap_one _ _).mpr
    refine ⟨ht.2.2.2, ?_⟩
    intro dec
    have hn : t + 1 ≤ n := by
      by_cases eq : t + 1 = n + 1
      · rw [eq, value_last h] at dec
        omega
      · have ht' := ht.2.1
        omega
    have hback : bad n p (t + 1) :=
      desc_backward_bad h (by omega) hn (by rw [Nat.add_sub_cancel]; exact dec.symm)
    have hh := hm (t + 1) hback
    omega

-- The corresponding right-to-left statement for the largest bad value.
private theorem max_left_gaps {n : ℕ} {p : List ℤ} (h : UValid n p) {t : ℕ}
    (ht : bad n p t) (hm : ∀ u, bad n p u → value n p u ≤ value n p t) :
    ∃ s, 0 < s ∧ s ≤ n + 1 ∧ ¬ bad n p s ∧ value n p t + 1 = value n p s ∧
      gapAt n p (s - 1) = 1 ∧ gapAt n p (t - 1) = 1 := by
  obtain ⟨vt, vt'⟩ := value_interior h ht.1 ht.2.1
  obtain ⟨s, hs, he⟩ := exists_value h (z := value n p t + 1) (by omega) (by omega)
  have hs0 : 0 < s := by
    by_cases eq : s = 0
    · rw [eq, value_zero] at he
      omega
    · omega
  have ns : ¬ bad n p s := by
    intro hu
    have hv := hm s hu
    omega
  have st : s - 1 + 1 = s := by omega
  have tt : t - 1 + 1 = t := by have := ht.1; omega
  refine ⟨s, hs0, hs, ns, he.symm, ?_, ?_⟩
  · unfold gapAt
    rw [st]
    apply (gap_one _ _).mpr
    constructor
    · intro asc
      have hit := value_inj h (i := s - 1) (j := t) (by omega) (by have := ht.2.1; omega)
        (by omega)
      have e : t + 1 = s := by omega
      exact ht.2.2.2 (by rwa [e])
    · intro dec
      by_cases eq : s = n + 1
      · have hv := (value_range h (i := s - 1) (by omega)).2
        rw [eq, value_last h] at dec
        rw [eq] at hv
        omega
      · exact ns (desc_backward_bad h hs0 (by omega) dec.symm)
  · unfold gapAt
    rw [tt]
    apply (gap_one _ _).mpr
    refine ⟨ht.2.2.1, ?_⟩
    intro dec
    have ht0 : 0 < t - 1 := by
      by_cases eq : t - 1 = 0
      · rw [eq, value_zero] at dec
        omega
      · omega
    have hfor : bad n p (t - 1) := desc_forward_bad h ht0 (by have := ht.2.1; omega)
      (by rw [tt]; exact dec.symm)
    have hh := hm (t - 1) hfor
    omega

private def helpful (n : ℕ) (p : List ℤ) (i j : ℕ) : Prop :=
  2 ≤ removal n p (i, j) ∨
    removal n p (i, j) = 1 ∧ HasDecreasingStrip n (revBlock p i j)

private theorem consecutive_right_join {n : ℕ} {p : List ℤ} (h : UValid n p) {s t : ℕ}
    (hs : s ≤ n) (ht : t ≤ n) (good : ¬ bad n p s)
    (consec : value n p s + 1 = value n p t)
    (gs : gapAt n p s = 1) (gt : gapAt n p t = 1) :
    ∃ i j, (i < j ∧ j < n) ∧ (helpful n p i j ∨
      (∀ k, bad n p k ↔ i < k ∧ k ≤ j + 1) ∧ gapAt n (revBlock p i j) i = 0) := by
  let i := min s t
  let b := max s t
  have order : (i = s ∧ b = t) ∨ (i = t ∧ b = s) := by
    by_cases hh : s ≤ t
    · exact Or.inl ⟨Nat.min_eq_left hh, Nat.max_eq_right hh⟩
    · have hh' : t ≤ s := by omega
      exact Or.inr ⟨Nat.min_eq_right hh', Nat.max_eq_left hh'⟩
  have dist : i + 1 < b := by
    have distinct : s ≠ t := by intro he; simp only [he] at consec; omega
    have adj₁ : s + 1 ≠ t := by
      intro he
      exact ((gap_one _ _).mp gs).1 (by rw [he]; exact consec.symm)
    have adj₂ : t + 1 ≠ s := by
      intro he
      exact ((gap_one _ _).mp gt).2 (by rw [he]; exact consec.symm)
    rcases order with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · have hle : i ≤ b := Nat.le_trans (Nat.min_le_left s t) (Nat.le_max_left s t)
      omega
    · have hle : i ≤ b := Nat.le_trans (Nat.min_le_left s t) (Nat.le_max_left s t)
      omega
  let j := b - 1
  have ej : j + 1 = b := by dsimp [j]; omega
  have bn : b ≤ n := by rcases order with ⟨_, he⟩ | ⟨_, he⟩ <;> omega
  have hr : i < j ∧ j < n := by omega
  have g₁ : gapAt n p i = 1 := by rcases order with ⟨he, _⟩ | ⟨he, _⟩ <;> rwa [he]
  have g₂ : gapAt n p (j + 1) = 1 := by
    rw [ej]
    rcases order with ⟨_, he⟩ | ⟨_, he⟩ <;> rwa [he]
  have leftFixed : value n (revBlock p i j) i = value n p i :=
    value_rev_before h hr (Nat.le_refl _)
  have leftSwap : value n (revBlock p i j) (i + 1) = value n p b := by
    rw [value_rev_inside h hr (by omega) (by omega), show i + j + 2 - (i + 1) = b by omega]
  have joined : gapAt n (revBlock p i j) i = 0 := by
    unfold gapAt
    rw [leftFixed, leftSwap]
    apply (gap_zero _ _).mpr
    rcases order with ⟨he, he'⟩ | ⟨he, he'⟩
    · rw [he, he']; exact Or.inl consec.symm
    · rw [he, he']; exact Or.inr consec.symm
  have score := removal_seams h hr
  rw [g₁, g₂, joined] at score
  have bound := isGap_le_one (value n (revBlock p i j) (j + 1))
    (value n (revBlock p i j) (j + 1 + 1))
  change gapAt n (revBlock p i j) (j + 1) ≤ 1 at bound
  refine ⟨i, j, hr, ?_⟩
  by_cases ht₂ : 2 ≤ removal n p (i, j)
  · exact Or.inl (Or.inl ht₂)
  have one : removal n p (i, j) = 1 := by omega
  by_cases hd : HasDecreasingStrip n (revBlock p i j)
  · exact Or.inl (Or.inr ⟨one, hd⟩)
  have asc := gap_zero_ascending (valid_reverse h hr) hd (i := i) (by omega) joined
  rw [leftFixed, leftSwap] at asc
  have fixedGood : ¬ bad n p i := by
    rcases order with ⟨he, _⟩ | ⟨he, he'⟩
    · rwa [he]
    · rw [he, he'] at asc
      omega
  exact Or.inr ⟨bad_interval h hr hd g₁ g₂ (Or.inl fixedGood) (Or.inr (by omega)), joined⟩

private theorem consecutive_left_join {n : ℕ} {p : List ℤ} (h : UValid n p) {t s : ℕ}
    (ht0 : 0 < t) (ht : t ≤ n) (hs0 : 0 < s) (hs : s ≤ n + 1) (good : ¬ bad n p s)
    (consec : value n p t + 1 = value n p s)
    (gt : gapAt n p (t - 1) = 1) (gs : gapAt n p (s - 1) = 1) :
    ∃ i j, (i < j ∧ j < n) ∧ (helpful n p i j ∨
      (∀ k, bad n p k ↔ i < k ∧ k ≤ j + 1) ∧ gapAt n (revBlock p i j) i = 1) := by
  let a := min s t
  let b := max s t
  have order : (a = s ∧ b = t) ∨ (a = t ∧ b = s) := by
    by_cases hh : s ≤ t
    · exact Or.inl ⟨Nat.min_eq_left hh, Nat.max_eq_right hh⟩
    · have hh' : t ≤ s := by omega
      exact Or.inr ⟨Nat.min_eq_right hh', Nat.max_eq_left hh'⟩
  have dist : a + 1 < b := by
    have distinct : s ≠ t := by intro he; simp only [he] at consec; omega
    have adj₁ : t + 1 ≠ s := by
      intro he
      have e : s - 1 = t := by omega
      have eq : s - 1 + 1 = s := by omega
      exact ((gap_one _ _).mp gs).1 (by rw [eq, e]; exact consec.symm)
    have adj₂ : s + 1 ≠ t := by
      intro he
      have e : t - 1 = s := by omega
      have eq : t - 1 + 1 = t := by omega
      exact ((gap_one _ _).mp gt).2 (by rw [eq, e]; exact consec.symm)
    have hle : a ≤ b := Nat.le_trans (Nat.min_le_left s t) (Nat.le_max_left s t)
    rcases order with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> omega
  have ha : a > 0 := by rcases order with ⟨he, _⟩ | ⟨he, _⟩ <;> omega
  have bn : b ≤ n + 1 := by rcases order with ⟨_, he⟩ | ⟨_, he⟩ <;> omega
  let i := a - 1
  let j := b - 2
  have ei : i + 1 = a := by dsimp [i]; omega
  have ej : j + 1 = b - 1 := by dsimp [j]; omega
  have ej' : j + 1 + 1 = b := by omega
  have hr : i < j ∧ j < n := by omega
  have g₁ : gapAt n p i = 1 := by
    change gapAt n p (a - 1) = 1
    rcases order with ⟨he, _⟩ | ⟨he, _⟩ <;> rwa [he]
  have g₂ : gapAt n p (j + 1) = 1 := by
    rw [ej]
    rcases order with ⟨_, he⟩ | ⟨_, he⟩ <;> rwa [he]
  have rightFixed : value n (revBlock p i j) (j + 1 + 1) = value n p b := by
    rw [value_rev_after h hr (by omega), ej']
  have rightSwap : value n (revBlock p i j) (j + 1) = value n p a := by
    rw [value_rev_inside h hr (by omega) (Nat.le_refl _),
      show i + j + 2 - (j + 1) = a by omega]
  have joined : gapAt n (revBlock p i j) (j + 1) = 0 := by
    unfold gapAt
    rw [rightFixed, rightSwap]
    apply (gap_zero _ _).mpr
    rcases order with ⟨he, he'⟩ | ⟨he, he'⟩
    · rw [he, he']; exact Or.inr consec.symm
    · rw [he, he']; exact Or.inl consec.symm
  have score := removal_seams h hr
  rw [g₁, g₂, joined] at score
  have bound := isGap_le_one (value n (revBlock p i j) i) (value n (revBlock p i j) (i + 1))
  change gapAt n (revBlock p i j) i ≤ 1 at bound
  refine ⟨i, j, hr, ?_⟩
  by_cases ht₂ : 2 ≤ removal n p (i, j)
  · exact Or.inl (Or.inl ht₂)
  have one : removal n p (i, j) = 1 := by omega
  by_cases hd : HasDecreasingStrip n (revBlock p i j)
  · exact Or.inl (Or.inr ⟨one, hd⟩)
  have asc := gap_zero_ascending (valid_reverse h hr) hd (i := j + 1) (by omega) joined
  rw [rightFixed, rightSwap] at asc
  have fixedGood : ¬ bad n p (j + 2) := by
    have eq : j + 2 = b := by omega
    rw [eq]
    rcases order with ⟨he, he'⟩ | ⟨_, he⟩
    · rw [he, he'] at asc
      omega
    · rwa [he]
  have gg : gapAt n (revBlock p i j) i = 1 := by omega
  exact Or.inr ⟨bad_interval h hr hd g₁ g₂ (Or.inr gg) (Or.inl fixedGood), gg⟩

private theorem useful_if_decreasing {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hd : HasDecreasingStrip n p) : ∃ i j, (i < j ∧ j < n) ∧ helpful n p i j := by
  have he := (decreasing_iff_bad h).mp hd
  obtain ⟨t, ht, hm⟩ := bad_min h he
  obtain ⟨s, hs, good, hc, ga, gb⟩ := min_right_gaps h ht hm
  obtain ⟨i, j, hr, hh | ⟨il, gl⟩⟩ := consecutive_right_join h hs ht.2.1 good hc ga gb
  · exact ⟨i, j, hr, hh⟩
  obtain ⟨t', ht', hm'⟩ := bad_max h he
  obtain ⟨s', hp', hs', good', hc', ga', gb'⟩ := max_left_gaps h ht' hm'
  obtain ⟨i', j', hr', hh | ⟨ir, gr⟩⟩ :=
    consecutive_left_join h ht'.1 ht'.2.1 hp' hs' good' hc' gb' ga'
  · exact ⟨i', j', hr', hh⟩
  have hI : i = i' := by
    have l := (ir (i + 1)).mp ((il (i + 1)).mpr ⟨by omega, by omega⟩)
    have r := (il (i'+1)).mp ((ir (i'+1)).mpr ⟨by omega, by omega⟩)
    omega
  have hJ : j = j' := by
    have l := (ir (j + 1)).mp ((il (j + 1)).mpr ⟨by omega, by omega⟩)
    have r := (il (j'+1)).mp ((ir (j'+1)).mpr ⟨by omega, by omega⟩)
    omega
  rw [← hI, ← hJ, gl] at gr
  omega

private theorem gapCount_zero_of_all (l : List ℤ)
    (h : ∀ k, k + 1 < l.length → isGap (l.getD k 0) (l.getD (k + 1) 0) = 0) :
    gapCount l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      have first : isGap a b = 0 := h 0 (by simp)
      have rest := ih fun k hk => h (k + 1) (by simp only [List.length_cons] at *; omega)
      change isGap a b + gapCount (b :: l) = 0
      rw [first, rest]

private theorem prefix_ascending {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hn : ¬ HasDecreasingStrip n p) (k : ℕ) (hk : k ≤ n + 1)
    (hg : ∀ t < k, gapAt n p t = 0) : value n p k = (k : ℤ) := by
  induction k with
  | zero => exact value_zero n p
  | succ k ih =>
    have h1 := gap_zero_ascending h hn (i := k) (by omega) (hg k (by omega))
    have h2 := ih (by omega) (fun t ht => hg t (by omega))
    change value n p (k + 1) = ((k + 1 : ℕ) : ℤ)
    omega

private theorem suffix_ascending {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hn : ¬ HasDecreasingStrip n p) (d k : ℕ) (hdk : k + d = n + 1)
    (hg : ∀ t, k ≤ t → t ≤ n → gapAt n p t = 0) : value n p k = (k : ℤ) := by
  induction d generalizing k with
  | zero =>
    have hk : k = n + 1 := by omega
    rw [hk, value_last h]
    omega
  | succ d ih =>
    have h1 := ih (k + 1) (by omega) (fun t hl hr => hg t (by omega) hr)
    have h2 := gap_zero_ascending h hn (i := k) (by omega) (hg k (by omega) (by omega))
    omega

private theorem gap_bound (n : ℕ) (p : List ℤ) (i : ℕ) : gapAt n p i ≤ 1 :=
  isGap_le_one _ _

private theorem nonnegative_if_no_decreasing {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hid : p ≠ identity n) (hn : ¬ HasDecreasingStrip n p) :
    ∃ i j, (i < j ∧ j < n) ∧ 0 ≤ removal n p (i, j) := by
  have ex : ∃ a ≤ n, gapAt n p a = 1 := by
    by_cases ex : ∃ a ≤ n, gapAt n p a = 1
    · exact ex
    have hz : ubreaks n p = 0 := by
      apply gapCount_zero_of_all
      intro k hk
      change k + 1 < (framed n p).length at hk
      rw [length_frame h] at hk
      have hb := gap_bound n p k
      have h1 : gapAt n p k ≠ 1 := fun e => ex ⟨k, by omega, e⟩
      change gapAt n p k = 0
      omega
    exact False.elim (hid ((ubreaks_eq_zero_iff h).mp hz))
  obtain ⟨a, ha, ga⟩ := ex
  have ex' : ∃ b ≤ n, b ≠ a ∧ gapAt n p b = 1 := by
    by_cases ex' : ∃ b ≤ n, b ≠ a ∧ gapAt n p b = 1
    · exact ex'
    have all : ∀ t ≤ n, t ≠ a → gapAt n p t = 0 := by
      intro t ht he
      have h1 : gapAt n p t ≠ 1 := fun e => ex' ⟨t, ht, he, e⟩
      have hb := gap_bound n p t
      omega
    have L := prefix_ascending h hn a (by omega) (fun t ht => all t (by omega) (by omega))
    have R := suffix_ascending h hn (n - a) (a + 1) (by omega)
      (fun t hl hr => all t hr (by omega))
    have gg : gapAt n p a = 0 := (gap_zero _ _).mpr (Or.inl (by omega))
    omega
  obtain ⟨b, hb, he, gb⟩ := ex'
  have two : ∃ i j, i < j ∧ j ≤ n ∧ gapAt n p i = 1 ∧ gapAt n p j = 1 := by
    by_cases hab : a < b
    · exact ⟨a, b, hab, hb, ga, gb⟩
    · exact ⟨b, a, by omega, ha, gb, ga⟩
  obtain ⟨i, k, hk, hkn, gl, gr⟩ := two
  have sep : i + 1 < k := by
    by_cases eq : k = i + 1
    · subst k
      exfalso
      refine hn ⟨i + 1, by omega, hkn, Or.inl ⟨?_, gr⟩⟩
      change gapAt n p (i + 1 - 1) = 1
      rwa [Nat.add_sub_cancel]
    · omega
  let j := k - 1
  have ej : j + 1 = k := by dsimp [j]; omega
  have hr : i < j ∧ j < n := by omega
  have hs := removal_seams h hr
  rw [gl, ej, gr] at hs
  refine ⟨i, j, hr, ?_⟩
  have hb₁ := gap_bound n (revBlock p i j) i
  have hb₂ := gap_bound n (revBlock p i j) k
  omega

private theorem identity_value (n : ℕ) (k : ℕ) (hk : k ≤ n + 1) :
    value n (identity n) k = (k : ℤ) := by
  have frame_id (m : ℕ) : framed m (identity m) = (List.range' 0 (m + 2)).map Int.ofNat := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hs : framed (m + 1) (identity (m + 1)) =
          framed m (identity m) ++ [Int.ofNat (m + 1 + 1)] := framed_succ m
      have rr : List.range' 0 (m + 1 + 2) = List.range' 0 (m + 2) ++ [m + 2] := by
        change List.range' 0 ((m + 2) + 1) = _
        rw [List.range'_concat]
        simp
      rw [hs, ih, rr, List.map_append]
      rfl
  unfold value
  rw [frame_id n, getD_get (by simp; omega), List.getElem_map, List.getElem_range']
  simp

private theorem no_decreasing_identity (n : ℕ) : ¬ HasDecreasingStrip n (identity n) := by
  rintro ⟨t, ht, hn, hgap | hd⟩
  · have hzero : gapAt n (identity n) t = 0 := (gap_zero _ _).mpr (Or.inl (by
      rw [identity_value n t (by omega), identity_value n (t + 1) (by omega)]
      omega))
    exact Nat.zero_ne_one (hzero.symm.trans hgap.2)
  · change value n (identity n) (t + 1) + 1 = value n (identity n) t at hd
    rw [identity_value n (t + 1) (by omega), identity_value n t (by omega)] at hd
    omega

private theorem positive_of_decreasing {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hd : HasDecreasingStrip n p) : 0 < ubreaks n p := by
  by_cases e : ubreaks n p = 0
  · have hp : p = identity n := (ubreaks_eq_zero_iff h).mp e
    exact False.elim (no_decreasing_identity n (hp ▸ hd))
  · omega

private theorem removal_le_two {n : ℕ} {p : List ℤ} (h : UValid n p) {i j : ℕ}
    (hr : IsReversal n (i, j)) : removal n p (i, j) ≤ 2 := by
  have z := removal_seams (i := i) (j := j) h hr
  have a := gap_bound n p i
  have b := gap_bound n p (j + 1)
  omega

private theorem exists_greedy {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hn : p ≠ identity n) : ∃ r, IsGreedyChoice n p r := by
  classical
  have bound (r : ℕ × ℕ) (hr : IsReversal n r) : removal n p r ≤ 2 := by
    rcases r with ⟨i, j⟩
    exact removal_le_two h hr
  by_cases ex2 : ∃ r, IsReversal n r ∧ removal n p r = 2
  · obtain ⟨r, hr, he⟩ := ex2
    refine ⟨r, hr, fun s hs => ?_, ?_⟩
    · rw [he]
      exact bound s hs
    · omega
  have bound1 (r : ℕ × ℕ) (hr : IsReversal n r) : removal n p r ≤ 1 := by
    have h₂ := bound r hr
    have not2 : removal n p r ≠ 2 := fun e => ex2 ⟨r, hr, e⟩
    omega
  by_cases ex1good : ∃ r, IsReversal n r ∧ removal n p r = 1 ∧
      HasDecreasingStrip n (revBlock p r.1 r.2)
  · obtain ⟨r, hr, he, hd⟩ := ex1good
    refine ⟨r, hr, fun s hs => ?_, fun _ _ => hd⟩
    rw [he]
    exact bound1 s hs
  by_cases ex1 : ∃ r, IsReversal n r ∧ removal n p r = 1
  · obtain ⟨r, hr, he⟩ := ex1
    refine ⟨r, hr, fun s hs => ?_, fun _ hh => False.elim (ex1good hh)⟩
    rw [he]
    exact bound1 s hs
  have bound0 (r : ℕ × ℕ) (hr : IsReversal n r) : removal n p r ≤ 0 := by
    have h₁ := bound1 r hr
    have not1 : removal n p r ≠ 1 := fun e => ex1 ⟨r, hr, e⟩
    omega
  by_cases hd : HasDecreasingStrip n p
  · obtain ⟨i, j, hr, hh | ⟨hh, _⟩⟩ := useful_if_decreasing h hd
    · have zz := bound0 (i, j) hr
      omega
    · have zz := bound0 (i, j) hr
      omega
  obtain ⟨i, j, hr, h0⟩ := nonnegative_if_no_decreasing h hn hd
  have h0' := bound0 (i, j) hr
  exact ⟨(i, j), hr, fun s hs => by have := bound0 s hs; omega, fun ho _ => by omega⟩

-- Charge a neutral reversal to the decreasing strip it creates. A
-- one-breakpoint improvement cannot discard that credit while an equally
-- good choice preserves it, and an improvement of two pays for losing it.
private noncomputable def potential (n : ℕ) (p : List ℤ) : ℕ := by
  classical
  exact if HasDecreasingStrip n p then ubreaks n p - 1 else ubreaks n p

private theorem potential_le (n : ℕ) (p : List ℤ) : potential n p ≤ ubreaks n p := by
  classical
  by_cases e : HasDecreasingStrip n p
  · simp only [potential, ite_eq_left e]
    omega
  · simp only [potential, ite_eq_right e, Nat.le_refl]

private theorem greedy_decreases {n : ℕ} {p : List ℤ} (h : UValid n p)
    (hid : p ≠ identity n) {i j : ℕ} (hg : IsGreedyChoice n p (i, j)) :
    potential n (revBlock p i j) < potential n p := by
  classical
  let q := revBlock p i j
  have hr : i < j ∧ j < n := hg.1
  have hq := valid_reverse h hr
  change potential n q < potential n p
  have score : removal n p (i, j) = (ubreaks n p : ℤ) - ubreaks n q := rfl
  by_cases hp : HasDecreasingStrip n p
  · obtain ⟨u, v, hu, hhelp⟩ := useful_if_decreasing h hp
    have hmax := hg.2.1 (u, v) hu
    have hmin : 1 ≤ removal n p (i, j) := by rcases hhelp with l | ⟨l, _⟩ <;> omega
    by_cases hdec : HasDecreasingStrip n q
    · have hb : 0 < ubreaks n q := positive_of_decreasing hq hdec
      simp only [potential, ite_eq_left hp, ite_eq_left hdec]
      omega
    · have htwo : 2 ≤ removal n p (i, j) := by
        rcases hhelp with hh | ⟨hh, hd⟩
        · omega
        · by_cases hh' : removal n p (i, j) = 1
          · exact False.elim (hdec (hg.2.2 hh' ⟨(u, v), hu, hh, hd⟩))
          · omega
      simp only [potential, ite_eq_left hp, ite_eq_right hdec]
      omega
  · obtain ⟨u, v, hu, hh⟩ := nonnegative_if_no_decreasing h hid hp
    have hmax := hg.2.1 (u, v) hu
    have hmin : 0 ≤ removal n p (i, j) := by omega
    by_cases hdec : HasDecreasingStrip n q
    · have hb : 0 < ubreaks n q := positive_of_decreasing hq hdec
      simp only [potential, ite_eq_right hp, ite_eq_left hdec]
      omega
    · have hne : removal n p (i, j) ≠ 0 :=
        fun he => hdec (neutral_makes_decreasing h hp hr he)
      simp only [potential, ite_eq_right hp, ite_eq_right hdec]
      omega

private theorem greedyRun_bound {n : ℕ} {p : List ℤ} {rs : List (ℕ × ℕ)}
    (hr : GreedyRun n p rs) (hp : UValid n p) : rs.length ≤ potential n p := by
  induction hr with
  | nil p => exact Nat.zero_le _
  | cons p r rs hn hg _ ih =>
    obtain ⟨i, j⟩ := r
    have hd := greedy_decreases hp hn hg
    have len : rs.length ≤ potential n (revBlock p i j) :=
      ih (valid_reverse (i := i) (j := j) hp hg.1)
    change rs.length + 1 ≤ potential n p
    omega

private theorem greedyRun_sorts (n : ℕ) (p : List ℤ) (h : UValid n p) :
    ∃ rs, GreedyRun n p rs ∧ applyAll p rs = identity n := by
  suffices steps : ∀ a (p : List ℤ), potential n p = a → UValid n p →
      ∃ rs, GreedyRun n p rs ∧ applyAll p rs = identity n from
    steps (potential n p) p rfl h
  intro a
  refine Nat.strongRecOn a ?_
  intro m ih p hm hp
  by_cases hs : p = identity n
  · exact ⟨[], GreedyRun.nil _, hs⟩
  obtain ⟨⟨i, j⟩, hg⟩ := exists_greedy hp hs
  have hd := greedy_decreases hp hs hg
  obtain ⟨rs, hr, he⟩ := ih (potential n (revBlock p i j)) (by omega) _ rfl
    (valid_reverse hp hg.1)
  exact ⟨(i, j)::rs, GreedyRun.cons _ _ _ hs hg hr, he⟩

/-- **The greedy algorithm sorts within `φ(π)` reversals** (Kececioglu–Sankoff 1995,
Theorem 1). For every unsigned permutation `π` of `1, …, n` (`UValid n π`), every greedy run
from `π` has at most `ubreaks n π` reversals, and some greedy run from `π` ends at the
identity.

Source: J. Kececioglu and D. Sankoff, Algorithmica 13 (1995) 180-210, Theorem 1.

Source: J. Kececioglu and D. Sankoff, author's copy of the same paper (revised 19 February 1993),
Theorem 1, p. 8, <https://www.cs.arizona.edu/~kece/Research/papers/KS95.ps>. -/
theorem greedyRun_length_le_and_sorts (n : ℕ) {π : List ℤ} (hπ : UValid n π) :
    (∀ rs, GreedyRun n π rs → rs.length ≤ ubreaks n π) ∧
      ∃ rs, GreedyRun n π rs ∧ applyAll π rs = identity n :=
  ⟨fun _ hr => Nat.le_trans (greedyRun_bound hr hπ) (potential_le n π), greedyRun_sorts n π hπ⟩

/-- **Greedy sorting uses at most twice the reversal distance** (Kececioglu–Sankoff 1995,
Corollary 1). Every greedy run from an unsigned permutation of `1, …, n` has at most twice its
unsigned reversal distance many reversals. This includes unfinished prefixes of greedy sorting
runs.

Source: J. Kececioglu and D. Sankoff, "Exact and approximation algorithms for sorting by
reversals, with application to genome rearrangement", Algorithmica 13 (1995), 180–210,
Corollary 1, doi:10.1007/BF01188586. -/
theorem greedyRun_length_le_two_mul_udist (n : ℕ) (π : List ℤ) (hπ : UValid n π)
    (rs : List (ℕ × ℕ)) (hrs : GreedyRun n π rs) : rs.length ≤ 2 * udist n π hπ :=
  Nat.le_trans ((greedyRun_length_le_and_sorts n hπ).1 rs hrs) (ub_le_two_mul_udist hπ)

end Cslib.Bioinformatics.Rearrangement.GreedyReversal
