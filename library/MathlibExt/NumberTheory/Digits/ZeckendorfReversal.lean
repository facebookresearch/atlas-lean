/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionLStarBarDecomposition
public import MathlibExt.NumberTheory.Digits.ZeckendorfSubcollection
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Reversal and rounding in periodic Zeckendorf collections

When a nonzero finite string has an admissible upper bound in ascending lexicographic order,
rounding it to the least such bound commutes with inserting zeros at the low end. Thus for
a string of width `t` at most `periodicTheta L t`, the finite reversals in the definition of
`zeckendorfRevBar` applied to its reversal stabilise at every width `n ≥ t`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Reversal of the first $n$ entries.** For $n \in \mathbb N$ and a coefficient function
$\varepsilon : \mathbb N \to \mathbb N$, $\mathrm{rev}_n(\varepsilon)$ is the finitely supported
coefficient function whose entry at index $j$ is $\varepsilon(n - 1 - j)$ for $j < n$ and $0$
for $j \ge n$ (indices start at $0$). In the paper's one-based indexing this is
$\mathrm{rev}_n(\varepsilon) = (\varepsilon_n, \dots, \varepsilon_1)$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 5. -/
public noncomputable def zeckendorfRev (n : ℕ) (ε : ℕ → ℕ) : ℕ →₀ ℕ :=
  ∑ j ∈ Finset.range n, Finsupp.single j (ε (n - 1 - j))

/-- The digit at `i` after reversal is the reflected digit for `i < n`, and zero otherwise. -/
public theorem zeckendorfRev_apply (n : ℕ) (ε : ℕ → ℕ) (i : ℕ) :
    zeckendorfRev n ε i = if i < n then ε (n - 1 - i) else 0 := by
  simp [zeckendorfRev, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

/-- **Reversal of the first three entries.** For every coefficient function
$\varepsilon : \mathbb N \to \mathbb N$, $\mathrm{rev}_3(\varepsilon)$ is the finitely supported
coefficient function with entries $\varepsilon(2)$, $\varepsilon(1)$, $\varepsilon(0)$ at
indices $0$, $1$, $2$ and $0$ at every other index. In the paper's one-based indexing,
$\mathrm{rev}_3(\varepsilon) = (\varepsilon_3, \varepsilon_2, \varepsilon_1)$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 5. -/
public theorem zeckendorfRev_three (ε : ℕ → ℕ) :
    zeckendorfRev 3 ε =
      Finsupp.single 0 (ε 2) + Finsupp.single 1 (ε 1) + Finsupp.single 2 (ε 0) := by
  simp [zeckendorfRev, Finset.sum_range_succ]

/-- **The coefficient function $\bar\mu$.** Let $E$ be a set of finitely supported coefficient
functions $\mathbb{N} \to \mathbb{N}$ and $\mu$ a finitely supported coefficient function. If
$\mu$ has an immediate predecessor $\check\mu$ in $E$ (the largest element of $E$ that is
$<_a \mu$ in the ascending lexicographic order) and $\check\mu$ has an immediate successor in
$E$ (the smallest element of $E$ that is $>_a \check\mu$), then $\bar\mu$ is that immediate
successor; otherwise $\bar\mu = 0$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 20. -/
public noncomputable def zeckendorfBar (E : Set (ℕ →₀ ℕ)) (μ : ℕ →₀ ℕ) : ℕ →₀ ℕ := by
  classical
  exact if h : ∃ μb μc, IsImmediatePredecessor E μ μc ∧ IsImmediateSuccessor E μc μb then
    h.choose else 0

/-- **The bar of a coefficient function is a successor of its predecessor.** Let $E$ be a set of
finitely supported coefficient functions $\mathbb{N} \to \mathbb{N}$ and $\mu$ a finitely supported
coefficient function. Call $\nu$ an immediate predecessor of $\mu$ in $E$ if it is a largest
element of $E$ that is $<_a \mu$ in the ascending lexicographic order, and call $\xi$ an immediate
successor of $\nu$ in $E$ if it is a smallest element of $E$ that is $>_a \nu$. Let $\bar\mu$ be an
immediate successor in $E$ of an immediate predecessor of $\mu$ in $E$ if such a pair exists, and
$\bar\mu = 0$ otherwise. If some immediate predecessor of $\mu$ in $E$ has an immediate successor
in $E$, then $\bar\mu$ is the immediate successor in $E$ of some immediate predecessor of $\mu$ in
$E$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 20. -/
public theorem zeckendorfBar_spec {E : Set (ℕ →₀ ℕ)} {μ : ℕ →₀ ℕ}
    (h : ∃ μb μc, IsImmediatePredecessor E μ μc ∧ IsImmediateSuccessor E μc μb) :
    ∃ μc, IsImmediatePredecessor E μ μc ∧ IsImmediateSuccessor E μc (zeckendorfBar E μ) := by
  rw [zeckendorfBar, dite_eq_left h]
  exact h.choose_spec

/-- **The map $\overline{\mathrm{rev}}$.** Fix a list $L$, and let $E$ be its periodic Zeckendorf
collection, $\bar\beta^1$ the maximal $L^*$-block starting at index $0$, $<_d$ the descending
lexicographic order, $\mathrm{rev}_n$ the reversal of the first $n$ entries, and $\bar\mu$ the
bar of a finitely supported $\mu$ relative to $E$. For a coefficient function
$\varepsilon : \mathbb N \to \mathbb N$, if $\varepsilon <_d \bar\beta^1$ fails then
$\overline{\mathrm{rev}}(\varepsilon) = \bar\beta^1$. If $\varepsilon <_d \bar\beta^1$, then
for each index $i$ the entry of $\overline{\mathrm{rev}}(\varepsilon)$ at $i$ is the eventual
value, as $n \to \infty$, of the entry of $\mathrm{rev}_n(\overline{\mathrm{rev}_n(\varepsilon)})$
at $i$ when that entry is eventually constant, and $0$ when it is not.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 23. -/
public noncomputable def zeckendorfRevBar (L : List ℕ) (ε : ℕ → ℕ) : ℕ → ℕ := by
  classical
  exact if DescLexLT ε (maxLStarBlock L 0) then
    fun i => if h : ∃ v, ∀ᶠ n in Filter.atTop,
        zeckendorfRev n (zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n ε)) i = v
      then h.choose else 0
  else maxLStarBlock L 0

/-- **$\overline{\mathrm{rev}}$ of a function not below $\bar\beta^1$.** Let $L$ be a list of
natural numbers, let $\bar\beta^1$ be the maximal $L^*$-block starting at index $0$, let $<_d$ be
the descending lexicographic order, and let $\overline{\mathrm{rev}}$ be the map determined by
$L$. For every coefficient function $\varepsilon : \mathbb N \to \mathbb N$ such that
$\varepsilon <_d \bar\beta^1$ fails, $\overline{\mathrm{rev}}(\varepsilon) = \bar\beta^1$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 23. -/
public theorem zeckendorfRevBar_of_not_descLexLT (L : List ℕ) {ε : ℕ → ℕ}
    (h : ¬ DescLexLT ε (maxLStarBlock L 0)) : zeckendorfRevBar L ε = maxLStarBlock L 0 := by
  rw [zeckendorfRevBar, ite_eq_right h]

end

open subcollectionLT_eval_eq_eval_bar

namespace ZeckendorfReversal

variable {L : List ℕ} {x y : ℕ →₀ ℕ} {s m : ℕ}

private noncomputable def pad (x : ℕ →₀ ℕ) := x.mapDomain Nat.succ

private noncomputable def trim (x : ℕ →₀ ℕ) :=
  x.comapDomain Nat.succ Nat.succ_injective.injOn

private theorem pad_zero (x : ℕ →₀ ℕ) : pad x 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range x 0 (by simp)

private theorem pad_succ (x : ℕ →₀ ℕ) (j : ℕ) : pad x (j + 1) = x j :=
  Finsupp.mapDomain_apply_of_injective Nat.succ_injective x j

private theorem theta_succ (L : List ℕ) (m i : ℕ) :
    periodicTheta L (m + 1) (i + 1) = periodicTheta L m i := by
  simp only [periodicTheta_apply, Nat.add_lt_add_iff_right, Nat.add_sub_cancel,
    show m - (i + 1) = m - 1 - i by omega]

-- A maximal block can absorb the new zero. It becomes a proper block if the next
-- periodic digit is positive, and remains maximal if that digit is zero.
private theorem pad_maximal (L : List ℕ) (m : ℕ) :
    IsLBlock L (pad (periodicTheta L m)) 0 (m + 1) := by
  refine ⟨by omega, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos (periodicTheta L (m + 1) 0) with h | h
  · left
    refine ⟨rfl, ?_⟩
    ext (_ | j)
    · rw [pad_zero, h]
    · rw [pad_succ, theta_succ]
  · right
    refine ⟨?_, by rwa [pad_zero], by ext; simp⟩
    ext (_ | j) <;> simp [pad_succ, theta_succ]

private theorem pad_mem (hx : x ∈ periodicZeckendorfCollection L) :
    pad x ∈ periodicZeckendorfCollection L := by
  classical
  obtain ⟨bs, hb, hp, rfl⟩ := hx
  let start (b : (ℕ →₀ ℕ) × ℕ × ℕ) :=
    if b.2.1 = 0 ∧ b.1 = periodicTheta L b.2.2 then 0 else b.2.1 + 1
  let f (b : (ℕ →₀ ℕ) × ℕ × ℕ) := (pad b.1, start b, b.2.2 + 1)
  refine ⟨bs.map f, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨⟨z, l, u⟩, hz, rfl⟩ := List.mem_map.mp hc
    obtain ⟨_, hlu, h⟩ := hb _ hz
    change IsLBlock L (pad z) (if l = 0 ∧ z = periodicTheta L u then 0 else l + 1) (u + 1)
    split
    · rename_i hmax
      rw [hmax.2]
      exact pad_maximal L u
    · rename_i hn
      obtain ⟨he, hlt, hzero⟩ := h.resolve_left hn
      refine ⟨by omega, Nat.succ_lt_succ hlu, Or.inr ⟨?_, ?_, ?_⟩⟩
      · ext (_ | i)
        · simp
        · simpa only [Finsupp.filter_apply, pad_succ, theta_succ, Nat.succ_lt_succ_iff] using
            DFunLike.congr_fun he i
      · rwa [pad_succ, theta_succ]
      · ext (_ | i)
        · simp [pad_zero]
        · simpa only [Finsupp.filter_apply, pad_succ, Nat.succ_lt_succ_iff, Finsupp.zero_apply]
            using DFunLike.congr_fun hzero i
  · rw [List.pairwise_map]
    apply hp.imp_of_mem
    intro a b ha hb' hab
    have ha' := (hb a ha).1
    have hb'' := (hb b hb').1
    dsimp only [f, start]
    split_ifs <;> omega
  · clear hb hp
    induction bs with
    | nil => exact Finsupp.mapDomain_zero
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      exact Finsupp.mapDomain_add

private theorem trim_block (h : IsLBlock L x s (m + 1)) (hm : 0 < m) :
    IsLBlock L (trim x) (s - 1) m := by
  have hs := h.2.1
  refine ⟨hm, by omega, ?_⟩
  rcases h.2.2 with ⟨rfl, rfl⟩ | ⟨he, hlt, hz⟩
  · exact Or.inl ⟨rfl, Finsupp.ext (theta_succ L m)⟩
  cases s with
  | zero =>
    left
    refine ⟨rfl, Finsupp.ext fun j => ?_⟩
    change x (j + 1) = _
    rw [← theta_succ]
    simpa [Finsupp.filter_apply] using DFunLike.congr_fun he (j + 1)
  | succ s =>
    refine Or.inr ⟨?_, ?_, ?_⟩
    · ext j
      simpa [Finsupp.filter_apply, trim, Finsupp.comapDomain_apply, theta_succ] using
        DFunLike.congr_fun he (j + 1)
    · rwa [theta_succ] at hlt
    · ext j
      simpa [Finsupp.filter_apply, trim, Finsupp.comapDomain_apply] using
        DFunLike.congr_fun hz (j + 1)

private theorem trim_mem (hx : x ∈ periodicZeckendorfCollection L) :
    trim x ∈ periodicZeckendorfCollection L := by
  obtain ⟨bs, hb, hp, rfl⟩ := hx
  let keep (b : (ℕ →₀ ℕ) × ℕ × ℕ) := decide (1 < b.2.2)
  let f (b : (ℕ →₀ ℕ) × ℕ × ℕ) := (trim b.1, b.2.1 - 1, b.2.2 - 1)
  refine ⟨(bs.filter keep).map f, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨⟨z, l, u⟩, hz, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hz, hu⟩ := List.mem_filter.mp hz
    change decide (1 < u) = true at hu
    cases u with
    | zero => contradiction
    | succ m => exact trim_block (hb _ hz) (Nat.lt_of_succ_lt_succ (of_decide_eq_true hu))
  · exact (hp.filter keep).map f fun a b h => h.imp (Nat.sub_le_sub_right · 1)
      (Nat.sub_le_sub_right · 1)
  · clear hp
    induction bs with
    | nil => ext; simp [trim]
    | cons b bs ih =>
      have ht := ih fun c hc => hb c (List.mem_cons_of_mem _ hc)
      rw [List.map_cons, List.sum_cons, show ∀ a b, trim (a + b) = trim a + trim b from
        fun a b => Finsupp.comapDomain_add a b _ _ _, ht, List.filter_cons]
      split
      · rfl
      · rename_i hn
        have hz : trim b.1 = 0 := by
          have hu : b.2.2 ≤ 1 := le_of_not_gt fun h => hn (decide_eq_true h)
          exact Finsupp.ext fun j => (hb b (by simp)).digit_zero (j := j + 1) fun h => by
            have := h.2
            omega
        rw [hz, zero_add]

-- In colex order, padding with zero is left adjoint to dropping the low digit.
private theorem pad_le : toColex (pad x) ≤ toColex y ↔ toColex x ≤ toColex (trim y) := by
  rw [← not_lt, ← not_lt, ← asc_iff, ← asc_iff]
  apply not_congr
  constructor
  · rintro ⟨_ | k, hk, he⟩
    · rw [pad_zero] at hk
      omega
    · rw [pad_succ] at hk
      refine ⟨k, hk, fun j hj => ?_⟩
      exact (he (j + 1) (Nat.succ_lt_succ hj)).trans (pad_succ x j)
  · rintro ⟨k, hk, he⟩
    refine ⟨k + 1, by rwa [pad_succ], ?_⟩
    rintro (_ | j) hj
    · omega
    · rw [pad_succ]
      exact he j (Nat.lt_of_succ_lt_succ hj)

private theorem pad_mono (h : toColex x ≤ toColex y) : toColex (pad x) ≤ toColex (pad y) := by
  rw [pad_le, show trim (pad y) = y from Finsupp.ext (pad_succ y)]
  exact h

/-- For any finitely supported digit string `y`, only finitely many members of the periodic
Zeckendorf collection of `L` are at most `y` in colexicographic order. -/
public theorem finite_segment (L : List ℕ) (y : ℕ →₀ ℕ) :
    {z ∈ periodicZeckendorfCollection L | toColex z ≤ toColex y}.Finite := by
  obtain ⟨m, hm⟩ := y.support.finite_toSet.bddAbove
  have hy (j : ℕ) (hj : m < j) : y j = 0 :=
    Finsupp.notMem_support_iff.mp fun hj' => hj.not_ge (hm hj')
  refine (Set.finite_Icc 0 (zeckendorfRev (m + 1) fun _ => L.sum)).subset ?_
  rintro z ⟨hz, hzy⟩
  refine ⟨zero_le, fun i => ?_⟩
  by_cases hi : i < m + 1
  · rw [zeckendorfRev_apply, ite_eq_left hi]
    exact periodicZeckendorfCollection_digit_le_sum hz i
  · have hz0 : z i = 0 := by
      rcases hzy.eq_or_lt with he | hlt
      · rw [toColex.injective he, hy i (by omega)]
      obtain ⟨k, hk, hgt⟩ := asc_iff.mpr hlt
      have hkm : k ≤ m := le_of_not_gt fun h => by rw [hy k h] at hk; omega
      rw [hgt i (by omega), hy i (by omega)]
    rw [hz0]
    exact Nat.zero_le _

-- Given any admissible upper bound, the bar is the least such upper bound.
private theorem bar_bounds (hx : x ≠ 0) (hy : y ∈ periodicZeckendorfCollection L)
    (hxy : toColex x ≤ toColex y) :
    let b := zeckendorfBar (periodicZeckendorfCollection L) x
    b ∈ periodicZeckendorfCollection L ∧ toColex x ≤ toColex b ∧
      ∀ z ∈ periodicZeckendorfCollection L, toColex x ≤ toColex z → toColex b ≤ toColex z := by
  let E := periodicZeckendorfCollection L
  have h0 : toColex (0 : ℕ →₀ ℕ) < toColex x :=
    (Finsupp.toColex_monotone (zero_le : 0 ≤ x)).lt_of_ne (toColex.injective.ne hx.symm)
  have hfin : {z ∈ E | toColex z < toColex x}.Finite :=
    (finite_segment L x).subset fun _ hz => ⟨hz.1, hz.2.le⟩
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image _ toColex hfin
    ⟨0, ⟨[], by simp⟩, h0⟩
  have hpred : IsImmediatePredecessor E x p := by
    refine ⟨hp.1, asc_iff.mpr hp.2, fun z hz hzx => ?_⟩
    exact (hmax z ⟨hz, asc_iff.mp hzx⟩).eq_or_lt.imp (fun e => toColex.injective e) asc_iff.mpr
  have hfin' : {z ∈ E | toColex p < toColex z ∧ toColex z ≤ toColex y}.Finite :=
    (finite_segment L y).subset fun _ hz => ⟨hz.1, hz.2.2⟩
  obtain ⟨b, hb, hmin⟩ := Set.exists_min_image _ toColex hfin' ⟨y, hy, hp.2.trans_le hxy, le_rfl⟩
  have hsucc : IsImmediateSuccessor E p b := by
    refine ⟨hb.1, asc_iff.mpr hb.2.1, fun z hz hpz => ?_⟩
    rcases le_or_gt (toColex z) (toColex y) with h | h
    · exact (hmin z ⟨hz, asc_iff.mp hpz, h⟩).eq_or_lt.imp
        (fun e => toColex.injective e.symm) asc_iff.mpr
    · exact Or.inr (asc_iff.mpr (hb.2.2.trans_lt h))
  obtain ⟨q, hq, hs⟩ := zeckendorfBar_spec (E := E) (μ := x) ⟨b, p, hpred, hsucc⟩
  refine ⟨hs.1, le_of_not_gt fun h => (asc_iff.mp hs.2.1).not_ge ((below_pred hq hs.1).mp h), ?_⟩
  intro z hz hxz
  rcases hs.2.2 z hz (asc_iff.mpr ((asc_iff.mp hq.2.1).trans_le hxz)) with rfl | h
  · exact le_rfl
  · exact (asc_iff.mp h).le

private theorem bar_pad (hx : x ≠ 0) (hy : y ∈ periodicZeckendorfCollection L)
    (hxy : toColex x ≤ toColex y) :
    zeckendorfBar (periodicZeckendorfCollection L) (pad x) =
      pad (zeckendorfBar (periodicZeckendorfCollection L) x) := by
  have hx' : pad x ≠ 0 := fun h => hx (Finsupp.ext fun i => by rw [← pad_succ, h]; rfl)
  obtain ⟨hb, hxb, hmin⟩ := bar_bounds hx hy hxy
  obtain ⟨hc, hxc, hmin'⟩ := bar_bounds hx' (pad_mem hy) (pad_mono hxy)
  exact toColex.injective (le_antisymm (hmin' _ (pad_mem hb) (pad_mono hxb))
    (pad_le.mpr (hmin _ (trim_mem hc) (pad_le.mp hxc))))

private theorem rev_rev (hx : ∀ j, m ≤ j → x j = 0) : zeckendorfRev m (zeckendorfRev m x) = x := by
  ext i
  by_cases hi : i < m
  · rw [zeckendorfRev_apply, ite_eq_left hi, zeckendorfRev_apply, ite_eq_left (by omega),
      show m - 1 - (m - 1 - i) = i by omega]
  · rw [zeckendorfRev_apply, ite_eq_right hi, hx i (not_lt.mp hi)]

private theorem rev_pad (n : ℕ) (x : ℕ →₀ ℕ) :
    zeckendorfRev (n + 1) (pad x) = zeckendorfRev n x := by
  ext i
  rw [zeckendorfRev_apply, zeckendorfRev_apply, Nat.add_sub_cancel]
  rcases lt_trichotomy i n with hi | rfl | hi
  · rw [ite_eq_left (by omega), ite_eq_left hi, show n - i = n - 1 - i + 1 by omega, pad_succ]
  · simp [pad_zero]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

-- Increasing the width pads the inner reversal. Rounding commutes with padding,
-- and the outer reversal then undoes the padding exactly, even beyond the width.
private theorem stable (hx : x ≠ 0) (hs : ∀ j, m ≤ j → x j = 0)
    (hy : y ∈ periodicZeckendorfCollection L) (hxy : toColex x ≤ toColex y)
    (n : ℕ) (hn : m ≤ n) :
    zeckendorfRev n (zeckendorfBar (periodicZeckendorfCollection L)
      (zeckendorfRev n (zeckendorfRev m x))) =
      zeckendorfRev m (zeckendorfBar (periodicZeckendorfCollection L) x) := by
  let a (k : ℕ) := zeckendorfRev k (zeckendorfRev m x)
  have hstep (k : ℕ) (hk : m ≤ k) : a (k + 1) = pad (a k) := by
    ext (_ | i)
    · simp [a, zeckendorfRev_apply, pad_zero, not_lt.mpr hk]
    · rw [pad_succ]
      simp only [a, zeckendorfRev_apply, Nat.add_lt_add_iff_right, Nat.add_sub_cancel,
        show k - (i + 1) = k - 1 - i by omega]
  have hu (k : ℕ) (hk : m ≤ k) : a k ≠ 0 ∧
      ∃ z ∈ periodicZeckendorfCollection L, toColex (a k) ≤ toColex z := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [show a m = x from rev_rev hs]
      exact ⟨hx, y, hy, hxy⟩
    | succ k hk ih =>
      obtain ⟨h, z, hz, haz⟩ := ih
      rw [hstep k hk]
      refine ⟨fun he => h (Finsupp.ext fun i => ?_), pad z, pad_mem hz, pad_mono haz⟩
      rw [← pad_succ, he]; rfl
  induction n, hn using Nat.le_induction with
  | base => rw [rev_rev hs]
  | succ k hk ih =>
    obtain ⟨h, z, hz, haz⟩ := hu k hk
    change zeckendorfRev (k + 1) (zeckendorfBar _ (a (k + 1))) = _
    rw [hstep k hk, bar_pad h hz haz, rev_pad]
    exact ih

private theorem rev_lt {f g : ℕ → ℕ} (h : AscLexLT (zeckendorfRev m f) (zeckendorfRev m g)) :
    toLex f < toLex g := by
  obtain ⟨k, hk, hgt⟩ := h
  rw [zeckendorfRev_apply, zeckendorfRev_apply] at hk
  have hkm : k < m := by by_contra hn; simp [hn] at hk
  rw [ite_eq_left hkm, ite_eq_left hkm] at hk
  refine ⟨m - 1 - k, fun j hj => ?_, hk⟩
  have e := hgt (m - 1 - j) (by omega)
  rw [zeckendorfRev_apply, zeckendorfRev_apply, ite_eq_left (by omega), ite_eq_left (by omega),
    show m - 1 - (m - 1 - j) = j by omega] at e
  exact e

private theorem theta_lt (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (m : ℕ) :
    toLex ⇑(zeckendorfRev m (periodicTheta L m)) < toLex (maxLStarBlock L 0) := by
  apply Pi.toLex_strictMono
  have hv (i : ℕ) : zeckendorfRev m (periodicTheta L m) i =
      if i < m then maxLStarBlock L 0 i else 0 := by
    rw [zeckendorfRev_apply]
    split
    · rw [periodicTheta_apply, ite_eq_left (by omega), maxLStarBlock_of_le (Nat.zero_le _),
        show m - 1 - (m - 1 - i) = i by omega, Nat.sub_zero]
    · rfl
  refine lt_of_le_not_ge (fun i => by rw [hv]; split <;> simp) ?_
  intro h
  have hi := h (m * L.length)
  have hm : m ≤ m * L.length := Nat.le_mul_of_pos_right m (by omega)
  rw [hv, ite_eq_right (not_lt.mpr hm), maxLStarBlock_of_le (Nat.zero_le _), Nat.sub_zero,
    Nat.mul_mod_left] at hi
  exact he (Nat.eq_zero_of_le_zero hi)

private theorem revBar_eq {ε : ℕ → ℕ} (h : toLex ε < toLex (maxLStarBlock L 0))
    (hv : ∀ᶠ n in Filter.atTop,
      zeckendorfRev n (zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n ε)) = x) :
    zeckendorfRevBar L ε = ⇑x := by
  obtain ⟨k, hbefore, hk⟩ := h
  have hd : DescLexLT ε (maxLStarBlock L 0) := ⟨k, hk, hbefore⟩
  rw [zeckendorfRevBar, ite_eq_left hd]
  funext i
  split
  · rename_i he
    obtain ⟨n, hn, hn'⟩ := (he.choose_spec.and hv).exists
    exact hn.symm.trans (DFunLike.congr_fun hn' i)
  · rename_i hn
    exact (hn ⟨x i, hv.mono fun _ e => DFunLike.congr_fun e i⟩).elim

end ZeckendorfReversal

open ZeckendorfReversal

/-- The bar of a nonzero member of the periodic collection is the member itself. -/
public theorem zeckendorfBar_eq_of_mem_periodic {L : List ℕ} {x : ℕ →₀ ℕ}
    (hm : x ∈ periodicZeckendorfCollection L) (hne : x ≠ 0) :
    zeckendorfBar (periodicZeckendorfCollection L) x = x := by
  obtain ⟨_, hle, hmin⟩ := bar_bounds hne hm le_rfl
  exact toColex.injective (le_antisymm (hmin x hm le_rfl) hle)

/-- Let `L` have length at least two and nonzero head. For any nonzero coefficient function
supported below `t ≥ 1`, applying `zeckendorfRevBar` to its width-`t` reversal gives the
width-`t` reversal of its bar if it is at most `periodicTheta L t` in ascending lexicographic
order, and the maximal infinite block starting at zero if it is larger. -/
public theorem zeckendorfRevBar_zeckendorfRev_of_support {L : List ℕ}
    (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) {μ : ℕ →₀ ℕ} (hne : μ ≠ 0)
    {t : ℕ} (ht : 1 ≤ t) (hs : ∀ j, t ≤ j → μ j = 0) :
    ((μ = periodicTheta L t ∨ AscLexLT μ (periodicTheta L t)) →
      zeckendorfRevBar L (zeckendorfRev t μ) =
        ⇑(zeckendorfRev t (zeckendorfBar (periodicZeckendorfCollection L) μ))) ∧
    (AscLexLT (periodicTheta L t) μ → zeckendorfRevBar L (zeckendorfRev t μ) =
      maxLStarBlock L 0) := by
  have hr : zeckendorfRev t (maxLStarBlock L 0) = periodicTheta L t := by
    ext i
    simp [zeckendorfRev_apply, periodicTheta_apply, maxLStarBlock]
  have hd := rev_rev hs
  constructor
  · intro h
    have hle : toColex μ ≤ toColex (periodicTheta L t) :=
      h.elim (fun e => (congrArg toColex e).le) (fun hlt => (asc_iff.mp hlt).le)
    apply revBar_eq
    · rcases h with rfl | hlt
      · exact theta_lt hl he t
      · exact rev_lt (m := t) (by rwa [hd, hr])
    · exact Filter.eventually_atTop.mpr ⟨t, stable hne hs (periodicTheta_mem ht) hle⟩
  · intro h
    apply zeckendorfRevBar_of_not_descLexLT
    rintro ⟨k, hk, hbefore⟩
    have hlt : toLex (maxLStarBlock L 0) < toLex ⇑(zeckendorfRev t μ) :=
      rev_lt (m := t) (by rwa [hr, hd])
    exact hlt.not_gt ⟨k, hbefore, hk⟩

/-- **$\overline{\mathrm{rev}}$ of the reversal of an element of $\tilde E$ (Lemma 12).** Let $L$
and $\tilde L$ form a periodic Zeckendorf pair, let $E$ and $\tilde E$ be the periodic Zeckendorf
collections determined by $L$ and $\tilde L$, and index coefficient functions from $0$. Let
$\mu \in \tilde E$ and $t \ge 1$ be such that $\mu_{t-1} \ne 0$ and $\mu_j = 0$ for all $j \ge t$.
Let $\overline{\mathrm{rev}}$ be the map determined by $L$, $\bar\beta^1$ the maximal $L^*$-block
starting at index $0$, $\mathrm{rev}_t$ the reversal of the first $t$ entries, $\bar\mu$ the bar
of $\mu$ relative to $E$, $<_a$ the ascending lexicographic order, and $\theta^{t+1}$ the maximal
$L$-block that vanishes from index $t$ on. If $\mu = \theta^{t+1}$ or $\mu <_a \theta^{t+1}$,
then $\overline{\mathrm{rev}}(\mathrm{rev}_t(\mu)) = \mathrm{rev}_t(\bar\mu)$; if
$\theta^{t+1} <_a \mu$, then $\overline{\mathrm{rev}}(\mathrm{rev}_t(\mu)) = \bar\beta^1$.

In the paper $t$ is the order of $\mu$, and $\theta^{t+1}$ appears as the immediate predecessor
$\hat\beta^{t+1}$ in $E$ of the basis function $\beta^{t+1}$, whose only nonzero entry is a $1$
at index $t$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Lemma 12 (`integers-2025-A25-lem-12`). -/
public theorem zeckendorfRevBar_zeckendorfRev_of_order {L L' : List ℕ}
    (hp : IsPeriodicZeckendorfPair L L') {μ : ℕ →₀ ℕ} (hμ : μ ∈ periodicZeckendorfCollection L')
    {t : ℕ} (ht : 1 ≤ t) (hord : μ (t - 1) ≠ 0 ∧ ∀ j, t ≤ j → μ j = 0) :
    ((μ = periodicTheta L t ∨ AscLexLT μ (periodicTheta L t)) →
      zeckendorfRevBar L (zeckendorfRev t μ) =
        ⇑(zeckendorfRev t (zeckendorfBar (periodicZeckendorfCollection L) μ))) ∧
    (AscLexLT (periodicTheta L t) μ → zeckendorfRevBar L (zeckendorfRev t μ) =
      maxLStarBlock L 0) := by
  -- Membership in the larger collection is part of the statement; the general
  -- reversal formula only needs the support bound and nonvanishing.
  have _ := hμ
  apply zeckendorfRevBar_zeckendorfRev_of_support hp.two_le_length hp.head_ne_zero _ ht hord.2
  exact fun h => hord.1 (by rw [h]; rfl)

end MetaMathlibExt
