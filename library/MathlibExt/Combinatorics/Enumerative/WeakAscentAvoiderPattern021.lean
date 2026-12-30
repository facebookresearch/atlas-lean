/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderProfile
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderRun
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Weak ascent sequences that avoid `021`

* `paths_start_zeros021`: a recursion for the numbers of weak ascent sequences that avoid a set of
  patterns of length three with `021`, but without `000`, `001` and `012`.
* `paths_021_eq`: seven pairs of such sets with the same numbers.
* `paths_021_add_two`: for one such set, the numbers `a n` of these sequences of length `n + 1`
  satisfy `a (n + 2) = 2 * a (n + 1) + 2 ^ n`.
-/

namespace MetaMathlibExt.WeakAscentProfile

open List
open AscentProfile (Flags Sym anyUsed killAbove killBelow sweep)

@[expose] public section

-- The numbers of paths from the states of the sequences that avoid `021`. Here `z` and `m` say
-- whether the letter `0` and the largest letter are usable, `d` whether other letters occur, `a`
-- whether the last letter is `0`, and `j` is the number of usable values above the largest letter.
-- In `tail021`, no larger value is usable.
def tail021 (F : Flags) : ℕ → Bool → Bool → Bool → ℕ
  | 0, _, _, _ => 1
  | n + 1, z, d, m =>
    (if z then tail021 F n (!F.p100) d (m && !(F.p101 || F.p102 && d)) else 0) +
      if m then tail021 F n (z && !(F.p110 || F.p010 || F.p120 && d)) d (!F.p011) else 0

def open021 (F : Flags) : ℕ → Bool → Bool → Bool → Bool → ℕ → ℕ
  | 0, _, _, _, _, _ => 1
  | n + 1, z, d, m, a, j =>
    (if z then if F.p102 then tail021 F n (!F.p100) d (m && !(F.p101 || d))
      else open021 F n (!F.p100) d (m && !F.p101) true (j + a.toNat) else 0) +
      (if m then open021 F n (z && !(F.p110 || F.p010 || F.p120 && d)) d (!F.p011) false (j + 1)
        else 0) +
      ∑ i ∈ Finset.range j, open021 F n (z && !(F.p010 || F.p120)) true (!F.p011) false (i + 1)

-- The same for the words that consist of zeros.
def zeros021 (F : Flags) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, j => zeros021 F n (j + 1) +
      ∑ i ∈ Finset.range j, open021 F n (!F.p010) false (!F.p011) false (i + 1)

end

private theorem paths_tail021 {F : Flags} (h0 : F.p000 = false) (h1 : F.p001 = false) :
    ∀ (n : ℕ) (z m a₁ a₂ : Bool) (d : ℕ), paths F n
      (false, letter z a₁ :: (replicate d .dead ++ [letter m a₂])) =
        tail021 F n z (decide (0 < d)) m
  | 0, _, _, _, _, _ => rfl
  | n + 1, z, m, a₁, a₂, d => by
    have ih := paths_tail021 h0 h1 n
    have e1 : upd F false [] true a₁ (replicate d .dead ++ [letter m a₂]) =
        (false, letter (!F.p100) true :: (replicate d .dead ++
          [letter (m && !(F.p101 || F.p102 && decide (0 < d))) true])) := by
      simp [upd, anyUsed_deads_append, anyUsed_letter, sweep_deads_append, sweep_letter,
        killAbove, h0, h1, anyUsed, sweep]
    have e2 : upd F false ([letter z a₁] ++ replicate d .dead) true a₂ [] =
        (false, letter (z && !(F.p110 || F.p010 || F.p120 && decide (0 < d))) false ::
          (replicate d .dead ++ [letter (!F.p011) true])) := by
      simp [upd, anyUsed_deads, anyUsed_letter, sweep_letter, sweep_deads, killBelow, h0,
        anyUsed, sweep]
    rw [paths_succ, sum_kids_letter, nil_append, kids_deads_append, sum_kids_letter, e1, e2, ih, ih]
    simp [tail021]

private theorem sum_range_flip' (f : ℕ → ℕ) (j : ℕ) :
    ∑ k ∈ Finset.range j, f (j - k) = ∑ k ∈ Finset.range j, f (k + 1) := by
  rw [← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun k hk => congrArg f (by have := Finset.mem_range.mp hk; omega)

private theorem paths_open021 {F : Flags} (h0 : F.p000 = false) (h1 : F.p001 = false)
    (h2 : F.p012 = false) (h3 : F.p021 = true) : ∀ (n : ℕ) (z m a : Bool) (d j : ℕ), paths F n
      (true, letter z a :: (replicate d .dead ++ letter m true :: replicate j (.site false true))) =
        open021 F n z (decide (0 < d)) m a j
  | 0, _, _, _, _, _ => rfl
  | n + 1, z, m, a, d, j => by
    have ih := paths_open021 h0 h1 h2 h3 n
    have e1 : paths F n (upd F true [] true a (replicate d .dead ++ letter m true ::
        replicate j (.site false true))) = if F.p102 then
          tail021 F n (!F.p100) (decide (0 < d)) (m && !(F.p101 || decide (0 < d)))
        else open021 F n (!F.p100) (decide (0 < d)) (m && !F.p101) true (j + a.toNat) := by
      cases h : F.p102
      · rw [ite_eq_right (by simp), ← ih]
        congr 1
        cases a <;> simp [upd, anyUsed_deads_append, anyUsed_letter, anyUsed_run_nil,
          sweep_deads_append, sweep_letter, sweep_run_nil, killAbove, h0, h1, h, anyUsed, sweep,
          replicate_succ' (n := j)]
      · rw [ite_eq_left rfl, ← paths_tail021 h0 h1 n _ _ true true]
        congr 1
        simp [upd, anyUsed_deads_append, anyUsed_letter, anyUsed_run_nil,
          sweep_deads_append, sweep_letter, sweep_run_nil, killAbove, h0, h1, h, anyUsed, sweep]
    have e2 : upd F true ([letter z a] ++ replicate d .dead) true true
        (replicate j (.site false true)) =
        (true, letter (z && !(F.p110 || F.p010 || F.p120 && decide (0 < d))) false ::
          (replicate d .dead ++ letter (!F.p011) true ::
            replicate (j + 1) (.site false true))) := by
      simp [upd, anyUsed_deads, anyUsed_letter, sweep_letter, sweep_deads, anyUsed_run_nil,
        sweep_run_nil, killBelow, killAbove, h0, h1, h2, replicate_succ' (n := j)]
    have e3 (k : ℕ) (hk : k ∈ Finset.range j) : upd F true ([letter z a] ++ replicate d .dead ++
        [letter m true] ++ replicate k (.site false true)) false true
          (replicate (j - 1 - k) (.site false true) ++ []) =
        (true, letter (z && !(F.p010 || F.p120)) false :: (replicate (d + 1) .dead ++
          letter (!F.p011) true :: replicate (j - k) (.site false true))) := by
      have hj : j - k = j - 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
      simp [upd, anyUsed_run_nil, anyUsed_letter, sweep_letter, anyUsed_deads_append,
        sweep_deads_append, sweep_run_nil, killAbove, killBelow, h2, h3, letter_false, hj,
        replicate_succ' (n := j - 1 - k), replicate_succ' (n := d)]
    have h := sum_kids_run F true false true [] (paths F n) j
      ([letter z a] ++ replicate d .dead ++ [letter m true])
    rw [append_nil] at h
    rw [paths_succ, sum_kids_letter, nil_append, kids_deads_append, sum_kids_letter, h, e1, e2, ih,
      Finset.sum_congr rfl fun k hk => by rw [e3 k hk, ih],
      sum_range_flip' fun k => open021 F n _ _ _ _ k, open021]
    simp
    omega

public theorem paths_start_zeros021 {F : Flags} (h0 : F.p000 = false) (h1 : F.p001 = false)
    (h2 : F.p012 = false) (h3 : F.p021 = true) (n : ℕ) : paths F n start = zeros021 F n 1 := by
  have key : ∀ n j : ℕ, paths F n (true, letter true true :: replicate j (.site false true)) =
      zeros021 F n j := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih =>
      intro j
      have e1 : upd F true [] true true (replicate j (.site false true)) =
          (true, letter true true :: replicate (j + 1) (.site false true)) := by
        simp [upd, anyUsed_run_nil, sweep_run_nil, killAbove, h0, h1, anyUsed, sweep,
          replicate_succ' (n := j)]
      have e2 (k : ℕ) (hk : k ∈ Finset.range j) : upd F true ([letter true true] ++
          replicate k (.site false true)) false true
            (replicate (j - 1 - k) (.site false true) ++ []) =
          (true, letter (!F.p010) false :: (replicate 0 .dead ++
            letter (!F.p011) true :: replicate (j - k) (.site false true))) := by
        have hj : j - k = j - 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
        simp [upd, anyUsed_run_nil, anyUsed_letter, sweep_run_nil, sweep_letter, killAbove,
          killBelow, h2, h3, hj, replicate_succ' (n := j - 1 - k)]
      have h := sum_kids_run F true false true [] (paths F n) j [letter true true]
      rw [append_nil] at h
      rw [paths_succ, sum_kids_letter, nil_append, h, Finset.sum_congr rfl fun k hk => by
        rw [e2 k hk, paths_open021 h0 h1 h2 h3],
        sum_range_flip' fun k => open021 F n _ _ _ _ k, zeros021, ← ih, e1]
      simp
  exact key n 1

/-! ### Sets of patterns with the same numbers -/

-- The number of ways to append `n` weakly increasing letters that are at least the largest letter,
-- if `j` larger values are usable.
@[expose] public def asc : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, j => ∑ i ∈ Finset.range (j + 1), asc n (i + 1)

public theorem asc_succ (n j : ℕ) :
    asc (n + 1) j = asc n (j + 1) + ∑ i ∈ Finset.range j, asc n (i + 1) := by
  rw [asc, Finset.sum_range_succ, Nat.add_comm]

public theorem open021_false {F : Flags} (h : F.p011 = false) : ∀ (n : ℕ) (d a : Bool) (j : ℕ),
    open021 F n false d true a j = asc n j
  | 0, _, _, _ => rfl
  | n + 1, d, a, j => by
    simp [open021, h, open021_false h n, asc_succ]

private theorem zeros021_congr {F F' : Flags} (h : ∀ n j, open021 F n (!F.p010) false (!F.p011)
    false j = open021 F' n (!F'.p010) false (!F'.p011) false j) : ∀ n j : ℕ,
      zeros021 F n j = zeros021 F' n j
  | 0, _ => rfl
  | n + 1, j => by simp only [zeros021, h, zeros021_congr h n]

private theorem open021_add_asc (n : ℕ) : ∀ j : ℕ,
    open021 (forbid [21, 100, 102, 120, 201, 210]) n true false true false j = n + asc n j ∧
    open021 (forbid [21, 102, 110, 120, 201, 210]) n true false true false j = n + asc n j ∧
    open021 (forbid [21, 101, 102, 120, 201, 210]) n true false true false j = n + asc n j := by
  have h1 := open021_false (F := forbid [21, 100, 102, 120, 201, 210]) (by simp)
  have h2 := open021_false (F := forbid [21, 102, 110, 120, 201, 210]) (by simp)
  have h3 := open021_false (F := forbid [21, 101, 102, 120, 201, 210]) (by simp)
  have ht (n : ℕ) : tail021 (forbid [21, 100, 102, 120, 201, 210]) n false false true = 1 ∧
      tail021 (forbid [21, 102, 110, 120, 201, 210]) n false false true = 1 ∧
      tail021 (forbid [21, 102, 110, 120, 201, 210]) n true false true = n + 1 ∧
      tail021 (forbid [21, 101, 102, 120, 201, 210]) n true false false = 1 := by
    induction n with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ n ih => simp [tail021, ih]
  induction n with
  | zero => exact fun j => ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    intro j
    simp [open021, ih, h1, h2, h3, ht, asc_succ]
    omega

private theorem open021_asc_add_asc (n : ℕ) : ∀ j : ℕ,
    (∀ d, open021 (forbid [21, 100, 101, 102, 201, 210]) (n + 1) true d true false j =
      asc n j + asc (n + 1) j) ∧
    open021 (forbid [21, 100, 101, 120, 201, 210]) (n + 1) true false true false j =
      asc n j + asc (n + 1) j ∧
    open021 (forbid [21, 100, 110, 120, 201, 210]) (n + 1) true false true false j =
      asc n j + asc (n + 1) j ∧
    open021 (forbid [21, 101, 110, 120, 201, 210]) (n + 1) true false true false j =
      asc n j + asc (n + 1) j := by
  have h2 := open021_false (F := forbid [21, 100, 101, 120, 201, 210]) (by simp)
  have h3 := open021_false (F := forbid [21, 100, 110, 120, 201, 210]) (by simp)
  have h4 := open021_false (F := forbid [21, 101, 110, 120, 201, 210]) (by simp)
  have h5 (n : ℕ) : ∀ (d : Bool) (j : ℕ),
      open021 (forbid [21, 101, 110, 120, 201, 210]) n true d false true j = asc n j := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => intro d j; simp [open021, ih, h4, asc_succ]
  have h6 (n j : ℕ) : open021 (forbid [21, 100, 101, 120, 201, 210]) (n + 1) false false false true
      j = ∑ i ∈ Finset.range j, asc n (i + 1) := by simp [open021, h2]
  have h7 (n : ℕ) (d : Bool) :
      tail021 (forbid [21, 100, 101, 102, 201, 210]) (n + 1) false d false = 0 := by simp [tail021]
  induction n with
  | zero => intro j; simp [open021, tail021, asc]; omega
  | succ n ih =>
    intro j
    have a1 := asc_succ n j
    have a2 := asc_succ (n + 1) j
    have i1 (d : Bool) (j : ℕ) := (ih j).1 d
    have i2 (j : ℕ) := (ih j).2.1
    refine ⟨fun d => ?_, ?_, ?_, ?_⟩ <;> rw [open021]
    · simp [i1, h7, Finset.sum_add_distrib]; omega
    · simp [i2, h2, h6]; omega
    · simp [h3]; omega
    · simp [h4, h5]; omega

private theorem open021_120_201 (n : ℕ) : ∀ j : ℕ,
    open021 (forbid [21, 100, 120, 201, 210]) n true false true false j =
      open021 (forbid [21, 110, 120, 201, 210]) n true false true false j ∧
    open021 (forbid [21, 101, 120, 201, 210]) n true false true false j =
      open021 (forbid [21, 110, 120, 201, 210]) n true false true false j := by
  have h1 := open021_false (F := forbid [21, 100, 120, 201, 210]) (by simp)
  have h2 := open021_false (F := forbid [21, 101, 120, 201, 210]) (by simp)
  have h3 := open021_false (F := forbid [21, 110, 120, 201, 210]) (by simp)
  have h4 (n : ℕ) : ∀ (d : Bool) (j : ℕ),
      open021 (forbid [21, 101, 120, 201, 210]) n true d false true j = asc n j := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => intro d j; simp [open021, ih, h2, asc_succ]
  have h5 (n j : ℕ) : open021 (forbid [21, 110, 120, 201, 210]) n true false true true j +
      asc n (j + 1) = asc n j +
        open021 (forbid [21, 110, 120, 201, 210]) n true false true false (j + 1) := by
    cases n with
    | zero => rfl
    | succ n => simp [open021, h3, asc_succ]; omega
  induction n with
  | zero => exact fun j => ⟨rfl, rfl⟩
  | succ n ih =>
    intro j
    have h := h5 n j
    simp [open021, ih, h1, h2, h3, h4]; omega

public theorem paths_021_eq (n : ℕ) :
    paths (forbid [21, 100, 102, 120, 201, 210]) n start =
      paths (forbid [21, 101, 102, 120, 201, 210]) n start ∧
    paths (forbid [21, 102, 110, 120, 201, 210]) n start =
      paths (forbid [21, 101, 102, 120, 201, 210]) n start ∧
    paths (forbid [21, 100, 101, 102, 201, 210]) n start =
      paths (forbid [21, 101, 110, 120, 201, 210]) n start ∧
    paths (forbid [21, 100, 101, 120, 201, 210]) n start =
      paths (forbid [21, 101, 110, 120, 201, 210]) n start ∧
    paths (forbid [21, 100, 110, 120, 201, 210]) n start =
      paths (forbid [21, 101, 110, 120, 201, 210]) n start ∧
    paths (forbid [21, 100, 120, 201, 210]) n start =
      paths (forbid [21, 110, 120, 201, 210]) n start ∧
    paths (forbid [21, 101, 120, 201, 210]) n start =
      paths (forbid [21, 110, 120, 201, 210]) n start := by
  have h (n j : ℕ) : open021 (forbid [21, 100, 101, 102, 201, 210]) n true false true false j =
        open021 (forbid [21, 101, 110, 120, 201, 210]) n true false true false j ∧
      open021 (forbid [21, 100, 101, 120, 201, 210]) n true false true false j =
        open021 (forbid [21, 101, 110, 120, 201, 210]) n true false true false j ∧
      open021 (forbid [21, 100, 110, 120, 201, 210]) n true false true false j =
        open021 (forbid [21, 101, 110, 120, 201, 210]) n true false true false j := by
    cases n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n => simp [open021_asc_add_asc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [paths_start_zeros021 rfl rfl rfl rfl, paths_start_zeros021 rfl rfl rfl rfl] <;>
    exact zeros021_congr (fun n j => by simp [open021_add_asc, open021_120_201, h]) n 1

public theorem paths_021_add_two (n : ℕ) :
    paths (forbid [11, 21, 101, 110, 120, 201, 210]) (n + 2) start =
      2 * paths (forbid [11, 21, 101, 110, 120, 201, 210]) (n + 1) start + 2 ^ n := by
  simp only [paths_start_zeros021 (F := forbid [11, 21, 101, 110, 120, 201, 210]) rfl rfl rfl rfl]
  let F := forbid [11, 21, 101, 110, 120, 201, 210]
  let D (n j : ℕ) := open021 F n false true false false j
  let O (n j : ℕ) := open021 F n true false false true j
  let A (n j : ℕ) := open021 F n true false false false j
  let E (n j : ℕ) := zeros021 F n j
  have hD (n j : ℕ) : D (n + 1) j = ∑ i ∈ Finset.range j, D n (i + 1) := by simp [D, F, open021]
  have hO (n j : ℕ) : O (n + 1) j = O n (j + 1) + ∑ i ∈ Finset.range j, D n (i + 1) := by
    simp [O, D, F, open021]
  have hA (n j : ℕ) : A (n + 1) j = O n j + ∑ i ∈ Finset.range j, D n (i + 1) := by
    simp [O, D, A, F, open021]
  have hE (n j : ℕ) : E (n + 1) j = E n (j + 1) + ∑ i ∈ Finset.range j, A n (i + 1) := by
    simp [E, A, F, zeros021]
  have h0 (j : ℕ) : D 0 j = 1 ∧ O 0 j = 1 ∧ A 0 j = 1 ∧ E 0 j = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have o1 (n : ℕ) : ∀ j, O (n + 1) (j + 1) = O (n + 1) j + O n (j + 1) := by
    induction n with
    | zero => intro j; simp [hO, h0]; omega
    | succ n ih =>
      intro j
      have h1 := hO (n + 1) (j + 1)
      have h2 := hO (n + 1) j
      have h3 := hO n (j + 1)
      have h4 := hD n (j + 1)
      rw [Finset.sum_range_succ] at h1
      have := ih (j + 1)
      omega
  have o2 (n : ℕ) : O n 1 = 2 ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 := o1 n 0
      have h2 := hO n 0
      simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_add, Nat.add_zero] at h1 h2
      rw [h1, h2, ih, Nat.pow_succ]
      omega
  have a1 (n j : ℕ) : A (n + 2) (j + 1) = A (n + 2) j + A (n + 1) (j + 1) := by
    have h1 := hA (n + 1) (j + 1)
    have h2 := hA (n + 1) j
    have h3 := hA n (j + 1)
    have h4 := hD n (j + 1)
    rw [Finset.sum_range_succ] at h1
    have := o1 n j
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have a2 (n j : ℕ) : ∑ i ∈ Finset.range j, A (n + 1) (i + 1) + 2 ^ n = A (n + 2) j := by
    induction j with
    | zero => simpa [hA, o2] using (hO n 0).symm
    | succ j ih => rw [Finset.sum_range_succ, a1]; omega
  have e1 (n : ℕ) : ∀ j, E (n + 2) (j + 1) = E (n + 2) j + E (n + 1) (j + 1) + 2 ^ n := by
    induction n with
    | zero => intro j; simp [hE, hA, h0, Finset.sum_range_succ]; omega
    | succ n ih =>
      intro j
      have h1 := hE (n + 2) (j + 1)
      have h2 := hE (n + 2) j
      have h3 := hE (n + 1) (j + 1)
      have h4 := a2 n (j + 1)
      have h5 := ih (j + 1)
      rw [Finset.sum_range_succ] at h1
      rw [Nat.pow_succ]
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega
  have h1 := e1 n 0
  have h2 := hE (n + 1) 0
  simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_add, Nat.add_zero, Nat.add_assoc,
    Nat.reduceAdd] at h1 h2
  change E (n + 2) 1 = 2 * E (n + 1) 1 + 2 ^ n
  omega

end MetaMathlibExt.WeakAscentProfile
