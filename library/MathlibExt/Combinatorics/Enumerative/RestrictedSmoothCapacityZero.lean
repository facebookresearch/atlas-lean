/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RestrictedSmoothWordCount
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Zero-capacity restricted smooth words ending at a fixed letter

A restricted smooth word of capacity zero ending at $i \ge 3$ starts with 12 and never
returns to 1. Delete the initial 1 and lower the other letters by one: the result is a smooth
word of capacity zero ending at $i-1$. Raising those letters and prepending 1 is the inverse.
Mansour and Shattuck's formula (43) thus follows from their Theorem 6.
-/

namespace MetaMathlibExt

open Finset Polynomial

@[expose] public section

/-- **Capacity distribution of restricted smooth words with a given last letter.** For natural
numbers $n$ and $i$, $r^*(n, i; q)$ is the polynomial $\sum_w q^{\mathrm{cap}(w)}$ in
$\mathbb{Z}[q]$, where $w$ ranges over the restricted smooth words of length $n$ (smooth words
with no two adjacent letters equal to $1$) whose last letter is $i$, and $\mathrm{cap}(w)$ is the
capacity of $w$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 4, definition of `r*(n, i; q)`. -/
public noncomputable def restrictedSmoothCapacityDist (n i : ℕ) : ℤ[X] :=
  capacityDist (wordsEndingIn (restrictedSmoothWords n) i)
end

namespace RestrictedSmoothCapacityZero

private def raiseWord {m : ℕ} (w : Fin (m + 1) → ℕ) : Fin (m + 2) → ℕ :=
  Fin.cons 1 fun j => w j + 1

private def lowerTail {m : ℕ} (w : Fin (m + 2) → ℕ) : Fin (m + 1) → ℕ :=
  fun j => w j.succ - 1

/-- **Capacity under word raising.** Let $m$ be a nonnegative integer and let
$w = (w_0,\ldots,w_m)$ be a word of nonnegative integers. Then $(1,w_0+1,\ldots,w_m+1)$
has the same capacity as $w$. View each letter as a column height. Capacity is the sum of the
water depths at all columns. At each column, take the smaller of the maximum heights strictly
to its left and strictly to its right, with empty maxima taken as $0$. The depth is the amount
by which this value exceeds the column height, or $0$ if it does not. -/
public theorem capacity_raiseWord {m : ℕ} (w : Fin (m + 1) → ℕ) :
    wordCapacity (Fin.cons 1 fun j => w j + 1) = wordCapacity w := by
  change wordCapacity (raiseWord w) = wordCapacity w
  have hsup (s : Finset (Fin (m + 2))) : s.sup (raiseWord w) - 1 =
      s.sup (fun k => raiseWord w k - 1) :=
    apply_sup_eq_sup_comp_of_linearOrder (fun x : ℕ => x - 1)
      (fun _ _ h => Nat.sub_le_sub_right h _) rfl
  have hmap (s : Finset (Fin (m + 1))) :
      (s.map (Fin.succEmb _)).sup (fun k => raiseWord w k - 1) = s.sup w := by
    rw [sup_map]
    simp [Function.comp_def, raiseWord]
  have hleft (j : Fin (m + 1)) :
      univ.filter (· < j.succ) = insert 0 ((univ.filter (· < j)).map (Fin.succEmb _)) := by
    ext k
    refine Fin.cases ?_ (fun a => ?_) k
    · simp
    · simp [Fin.succ_lt_succ_iff]
  have hright (j : Fin (m + 1)) :
      univ.filter (j.succ < ·) = (univ.filter (j < ·)).map (Fin.succEmb _) := by
    ext k
    refine Fin.cases ?_ (fun a => ?_) k
    · simp
    · simp [Fin.succ_lt_succ_iff]
  rw [wordCapacity, wordCapacity, Fin.sum_univ_succ]
  have hempty : (univ.filter (· < (0 : Fin (m + 2)))) = ∅ := by simp
  rw [hempty, sup_empty]
  simp only [Nat.bot_eq_zero, zero_min, Nat.zero_sub, zero_add]
  refine sum_congr rfl fun j _ => ?_
  have hl : (univ.filter (· < j.succ)).sup (raiseWord w) - 1 =
      (univ.filter (· < j)).sup w := by
    rw [hsup, hleft, sup_insert, hmap]
    simp [raiseWord]
  have hr : (univ.filter (j.succ < ·)).sup (raiseWord w) - 1 =
      (univ.filter (j < ·)).sup w := by
    rw [hsup, hright, hmap]
  change min ((univ.filter (· < j.succ)).sup (raiseWord w))
    ((univ.filter (j.succ < ·)).sup (raiseWord w)) - (w j + 1) = _
  omega

/-- In a restricted smooth word `w` of length `m + 2` with capacity `0` whose last letter is at
least `2`, every letter after the first is at least `2`: a return to `1` would hold water
between the forced second letter `2` and the final letter. -/
public theorem dry_tail_ge_two {m : ℕ} {w : Fin (m + 2) → ℕ}
    (hw : w ∈ restrictedSmoothWords (m + 2)) (he : 2 ≤ w (Fin.last (m + 1)))
    (hd : wordCapacity w = 0) (j : Fin (m + 1)) : 2 ≤ w j.succ := by
  obtain ⟨hpos, hfirst, hstep⟩ := (mem_restrictedSmoothWords_iff _).mp hw
  have hzero := hfirst 0 rfl
  let one : Fin (m + 2) := (0 : Fin (m + 1)).succ
  have htwo : w one = 2 := by
    have := hstep 0 one rfl
    have := hpos one
    omega
  by_contra! h
  have hwj : w j.succ = 1 := by have := hpos j.succ; omega
  have hj : one < j.succ := by
    apply Fin.succ_lt_succ_iff.mpr
    apply lt_of_le_of_ne (Fin.zero_le j)
    intro e
    have hh : w one = w j.succ := congrArg (fun k : Fin (m + 1) => w k.succ) e
    omega
  have hj' : j.succ < Fin.last (m + 1) := by
    apply lt_of_le_of_ne (Fin.le_last j.succ)
    intro e
    have := congrArg w e
    omega
  have leftBound : w one ≤ (univ.filter (· < j.succ)).sup w :=
    le_sup (mem_filter.mpr ⟨mem_univ _, hj⟩)
  have rightBound : w (Fin.last (m + 1)) ≤ (univ.filter (j.succ < ·)).sup w :=
    le_sup (mem_filter.mpr ⟨mem_univ _, hj'⟩)
  rw [wordCapacity] at hd
  have hterm := sum_eq_zero_iff.mp hd _ (mem_univ j.succ)
  change min ((univ.filter (· < j.succ)).sup w) ((univ.filter (j.succ < ·)).sup w) - w j.succ = 0
    at hterm
  have hmin : 2 ≤ min ((univ.filter (· < j.succ)).sup w) ((univ.filter (j.succ < ·)).sup w) :=
    le_min (by omega) (by omega)
  omega

/-- **Smoothness under word raising.** Let $m$ be a nonnegative integer and let
$w = (w_0,\ldots,w_m)$ be a word of positive integers. Then $(1,w_0+1,\ldots,w_m+1)$ is a
restricted smooth word if and only if $w$ is a smooth word. A nonempty word of positive
integers is smooth exactly when it starts with $1$ and adjacent letters differ by at most $1$.
A restricted smooth word is a smooth word with no two consecutive copies of $1$. -/
public theorem raise_mem_iff {m : ℕ} {w : Fin (m + 1) → ℕ} (hp : ∀ j, 1 ≤ w j) :
    (Fin.cons 1 fun j => w j + 1) ∈ restrictedSmoothWords (m + 2) ↔
      w ∈ smoothWords (m + 1) := by
  change raiseWord w ∈ restrictedSmoothWords (m + 2) ↔ w ∈ smoothWords (m + 1)
  rw [mem_restrictedSmoothWords_iff, mem_smoothWords_iff]
  constructor
  · rintro ⟨_, _, hs⟩
    have hz : w 0 = 1 := by
      have h := hs 0 (0 : Fin (m + 1)).succ rfl
      simp only [raiseWord, Fin.cons_zero, Fin.cons_succ] at h
      have := hp 0
      omega
    refine ⟨hp, fun j hj => by rw [show j = 0 from Fin.ext hj, hz], fun a b hab => ?_⟩
    have h := hs a.succ b.succ (by simp [hab])
    simp only [raiseWord, Fin.cons_succ] at h
    omega
  · rintro ⟨_, h0, hs⟩
    refine ⟨fun j => Fin.cases (by simp [raiseWord]) (fun v => by simp [raiseWord]) j,
      fun j hj => by rw [show j = 0 from Fin.ext hj]; rfl, ?_⟩
    intro a b hab
    have hb : b ≠ 0 := by intro h; subst b; simp at hab
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hb
    refine Fin.cases ?_ (fun a => ?_) a hab
    · intro hab
      have : b = 0 := Fin.ext (by simpa using hab)
      simp [raiseWord, this, h0 0 rfl]
    · intro hab
      have h := hs a b (by simpa using hab)
      have := hp a
      simp only [raiseWord, Fin.cons_succ]
      omega

private theorem zeroDist_reduce (m a : ℕ) (ha : 2 ≤ a) :
    (restrictedSmoothCapacityDist (m + 2) (a + 1)).eval 0 =
      (smoothCapacityDist (m + 1) a).eval 0 := by
  let s := (wordsEndingIn (restrictedSmoothWords (m + 2)) (a + 1))
  let t := (wordsEndingIn (smoothWords (m + 1)) a)
  let dry (n : ℕ) (u : Fin n → ℕ) := wordCapacity u = 0
  have liftMem (w : Fin (m + 1) → ℕ) (hp : ∀ j, 1 ≤ w j) :
      raiseWord w ∈ s.filter (dry _) ↔ w ∈ t.filter (dry _) := by
    simp only [s, t, dry, mem_filter, mem_wordsEndingIn_iff, raiseWord, capacity_raiseWord,
      raise_mem_iff hp]
    refine and_congr (and_congr Iff.rfl ?_) Iff.rfl
    change (∃ _ : 0 < m + 2, w (Fin.last m) + 1 = a + 1) ↔
      ∃ _ : 0 < m + 1, w (Fin.last m) = a
    simp
  have det (u : Fin (m + 2) → ℕ) (hu : u ∈ s.filter (dry _)) :
      (∀ j, 1 ≤ lowerTail u j) ∧ raiseWord (lowerTail u) = u := by
    obtain ⟨hu', hd⟩ := mem_filter.mp hu
    obtain ⟨hmem, j, hj, hend⟩ := mem_filter.mp hu'
    have hlast : j = Fin.last (m + 1) := Fin.ext (by simp; omega)
    have ht := dry_tail_ge_two hmem (by rw [← hlast, hend]; omega) hd
    refine ⟨fun k => by have := ht k; dsimp [lowerTail]; omega, ?_⟩
    have h0 := ((mem_restrictedSmoothWords_iff _).mp hmem).2.1 0 rfl
    refine funext (Fin.cases (by simpa [raiseWord] using h0.symm) (fun k => ?_))
    have := ht k
    simp only [raiseWord, lowerTail, Fin.cons_succ]
    omega
  have hc : (s.filter (dry _)).card = (t.filter (dry _)).card := by
    apply card_nbij' lowerTail raiseWord
    · intro u hu
      have ⟨hp, he⟩ := det u hu
      exact (liftMem _ hp).mp (he ▸ hu)
    · intro w hw
      have hp := ((mem_smoothWords_iff _).mp (mem_filter.mp (mem_filter.mp hw).1).1).1
      exact (liftMem _ hp).mpr hw
    · intro u hu
      exact (det u hu).2
    · intro w _
      funext j
      simp [lowerTail, raiseWord]
  change (capacityDist s).eval 0 = (capacityDist t).eval 0
  simp only [capacityDist, eval_finsetSum, eval_pow, eval_X, zero_pow_eq]
  rw [← sum_filter, ← sum_filter]
  simpa only [sum_const, nsmul_eq_mul, mul_one] using congrArg (fun k : ℕ => (k : ℤ)) hc

end RestrictedSmoothCapacityZero

open RestrictedSmoothCapacityZero in
/-- **Zero-capacity restricted smooth words with a given last letter.** For natural numbers $n$
and $i$ with $3 \le i \le n$, let $r^*(n, i; q)$ be the capacity distribution of the restricted
smooth words of length $n$ ending in $i$. Its value at $q = 0$, which is the number of such words
of capacity $0$, is
$$r^*(n, i; 0) = \sum_{j=i-3}^{n-3} \binom{n-3}{j}.$$

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Theorem 10 (`integers-2025-A5-thm-10`). -/
public theorem restrictedSmoothCapacityDist_eval_zero (n i : ℕ) (hi : 3 ≤ i)
    (hin : i ≤ n) :
    (restrictedSmoothCapacityDist n i).eval 0 =
      ∑ j ∈ Finset.Icc (i - 3) (n - 3), ((n - 3).choose j : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, i = a + 1 := ⟨i - 1, by omega⟩
  rw [zeroDist_reduce m a (by omega), smoothCapacityDist_eval_zero (m + 1) a (by omega) (by omega)]
  rw [show a + 1 - 3 = a - 2 by omega, show m + 2 - 3 = m + 1 - 2 by omega]

end MetaMathlibExt
