/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import MathlibExt.GroupTheory.BurnsidePaqbReduction
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.LinearCombination
import MathlibExt.GroupTheory.BurnsidePaqb.ClassSum

/-!
# Conjugacy classes of dihedral groups

In the dihedral group $D_n$ of order $2n$, the conjugates of a rotation are itself and its
inverse, and the conjugates of a reflection $r^k s$ are the reflections $r^{k + 2t} s$. So
for odd $n$ all reflections form one class, while for even $n$ they form two classes, according
to the parity of the exponent of $r$.

## Main statements

* `DihedralGroup.range_conjClass_two_mul`: the conjugacy classes of $D_{2m}$ for every
  $m \ge 1$.
* `DihedralGroup.range_conjClass_two_mul_of_two_le`: the same for $m \ge 2$, as the source
  states it.
* `DihedralGroup.range_conjClass_two_mul_add_one`: the conjugacy classes of $D_{2m+1}$ for
  every $m$.
* `DihedralGroup.range_conjClass_two_mul_add_one_of_one_le`: the same for $m \ge 1$, as the
  source states it.

## Implementation notes

A conjugacy class is the finset `BurnsidePaqb.conjClass g`, so the set of all classes is the
range of `BurnsidePaqb.conjClass`. The statements use Mathlib's model of $D_n$, in which
`r k` is the rotation $r^k$ and the reflections are the elements `sr k`. A power $r^k s$ is
written `r 1 ^ k * sr i` for the reflection $s$ = `sr i`, and the statements hold for every
reflection $s$. The proofs compute conjugates with Mathlib's rules for multiplying rotations
and reflections.

## References

* [K. Conrad, *Dihedral groups* (§4, Theorem 4.1, pp. 7–8)][conrad2026dihedral]
-/

@[expose] public section

namespace DihedralGroup

open BurnsidePaqb

section Conjugates

variable {n : ℕ}

-- A conjugate of a rotation is the rotation or its inverse.
private theorem conj_r (c : DihedralGroup n) (k : ZMod n) :
    c * r k * c⁻¹ = r k ∨ c * r k * c⁻¹ = r (-k) := by
  rcases c with i | i
  · left; simp
  · right; simp

private theorem isConj_r_iff (g : DihedralGroup n) (k : ZMod n) :
    IsConj g (r k) ↔ g = r k ∨ g = r (-k) := by
  rw [isConj_comm, isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact conj_r c k
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨sr 0, by simp⟩

-- A conjugate of the reflection `sr k` is a reflection `sr (k + 2 * t)`.
private theorem conj_sr (c : DihedralGroup n) (k : ZMod n) :
    ∃ t : ZMod n, c * sr k * c⁻¹ = sr (k + 2 * t) := by
  rcases c with i | i
  · exact ⟨-i, by simp; ring⟩
  · exact ⟨i - k, by simp; ring⟩

private theorem isConj_sr_iff (g : DihedralGroup n) (k : ZMod n) :
    IsConj g (sr k) ↔ ∃ t : ZMod n, g = sr (k + 2 * t) := by
  rw [isConj_comm, isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact conj_sr c k
  · rintro ⟨t, rfl⟩
    exact ⟨r (-t), by simp; ring⟩

private theorem r_one_pow_mul_sr (k : ℕ) (i : ZMod n) :
    r 1 ^ k * sr i = sr (i - (k : ZMod n)) := by
  rw [r_one_pow, r_mul_sr]

private theorem r_one_zpow_neg (j : ℕ) :
    (r 1 : DihedralGroup n) ^ (-(j : ℤ)) = r (-(j : ZMod n)) := by
  rw [r_one_zpow]
  push_cast
  rfl

variable [NeZero n]

private theorem conjClass_r (k : ZMod n) : conjClass (r k) = {r k, r (-k)} := by
  ext x
  rw [mem_conjClass_iff, isConj_r_iff, Finset.mem_insert, Finset.mem_singleton]

private theorem conjClass_r_neg (k : ZMod n) : conjClass (r (-k)) = conjClass (r k) := by
  rw [conjClass_r, conjClass_r, neg_neg, Finset.pair_comm]

private theorem conjClass_one : conjClass (1 : DihedralGroup n) = {1} := by
  ext x
  rw [mem_conjClass_iff, isConj_one_left, Finset.mem_singleton]

private theorem conjClass_sr_add (k t : ZMod n) :
    conjClass (sr (k + 2 * t)) = conjClass (sr k) :=
  conjClass_eq_of_isConj ((isConj_sr_iff _ _).2 ⟨t, rfl⟩)

private theorem pair_eq_conjClass (j : ℕ) :
    ({r 1 ^ j, r 1 ^ (-(j : ℤ))} : Finset (DihedralGroup n)) = conjClass (r (j : ZMod n)) := by
  rw [conjClass_r, r_one_pow, r_one_zpow_neg]

-- Up to inversion, rotations have exponents between 0 and ⌊n/2⌋. Two consecutive
-- reflections represent all reflection classes, though their classes may coincide.
private theorem range_conjClass (i : ZMod n) :
    Set.range (conjClass (G := DihedralGroup n)) =
      (fun j : ℕ => conjClass (r (j : ZMod n))) '' Set.Iic (n / 2) ∪
        {conjClass (sr i), conjClass (sr (i - 1))} := by
  ext C
  simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k | k, rfl⟩
    · left
      refine ⟨k.valMinAbs.natAbs, k.natAbs_valMinAbs_le, ?_⟩
      rw [ZMod.natCast_natAbs_valMinAbs]
      split
      · rfl
      · exact conjClass_r_neg k
    · right
      obtain ⟨j, hj⟩ := ZMod.natCast_zmod_surjective (i - k)
      obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j <;>
        rw [← conjClass_sr_add k t] <;> push_cast at hj
      · left; congr 2; linear_combination hj
      · right; congr 2; linear_combination hj
  · rintro (⟨j, -, rfl⟩ | rfl | rfl) <;> exact ⟨_, rfl⟩

end Conjugates

section Even

variable {m : ℕ} [NeZero m]

-- Shifting the initial exponent by one gives the other reflection class.
private theorem image_eq_conjClass_sr (i : ZMod (2 * m)) (a : ℕ) :
    (Finset.range m).image (fun j => r 1 ^ (2 * j + a) * sr i) =
      conjClass (sr (i - (a : ZMod (2 * m)))) := by
  ext x
  rw [Finset.mem_image, mem_conjClass_iff, isConj_sr_iff]
  constructor
  · rintro ⟨j, -, rfl⟩
    refine ⟨-j, ?_⟩
    rw [r_one_pow_mul_sr]
    push_cast
    ring_nf
  · rintro ⟨t, rfl⟩
    refine ⟨(-t).val % m, Finset.mem_range.2 (Nat.mod_lt _ (NeZero.pos m)), ?_⟩
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.mod_modEq (-t).val m).mul_left' 2)
    rw [r_one_pow_mul_sr, Nat.cast_add, h, Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val]
    ring_nf

end Even

/-- **Conjugacy classes of a dihedral group of even degree.** Let $m \ge 1$ and $n = 2m$, and
let $D_n$ be the dihedral group of order $2n$. Let $r$ be the rotation through $2\pi/n$ and $s$
any reflection, so that the elements of $D_n$ are the rotations $r^k$ and the reflections
$r^k s$ for $0 \le k < n$. Then the conjugacy classes of $D_n$ are the two singletons $\{1\}$
and $\{r^m\}$, the sets $\{r^j, r^{-j}\}$ for $1 \le j < m$, and the two sets
$\{r^{2j} s : 0 \le j < m\}$ and $\{r^{2j+1} s : 0 \le j < m\}$, and these last two sets are
different.

Source: derived here from the rules for multiplying rotations and reflections; for $m \ge 2$,
these are the classes that [K. Conrad, *Dihedral groups* (§4, Theorem 4.1(2),
pp. 7–8)][conrad2026dihedral] lists, for a reflection $s$ whose axis contains a vertex. -/
theorem range_conjClass_two_mul (m : ℕ) [NeZero m] (i : ZMod (2 * m)) :
    Set.range (conjClass (G := DihedralGroup (2 * m))) =
      ({{1}, {r 1 ^ m}} : Set (Finset (DihedralGroup (2 * m)))) ∪
        (fun j : ℕ => ({r 1 ^ j, r 1 ^ (-(j : ℤ))} : Finset (DihedralGroup (2 * m)))) ''
          Set.Ico 1 m ∪
        {(Finset.range m).image (fun j => r 1 ^ (2 * j) * sr i),
          (Finset.range m).image (fun j => r 1 ^ (2 * j + 1) * sr i)} ∧
      (Finset.range m).image (fun j => r 1 ^ (2 * j) * sr i) ≠
        (Finset.range m).image (fun j => r 1 ^ (2 * j + 1) * sr i) := by
  refine ⟨?_, ?_⟩
  · have hI : Set.Iic (2 * m / 2) = {0, m} ∪ Set.Ico 1 m := by
      ext j
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ico]
      omega
    have hm1 : conjClass (r (m : ZMod (2 * m))) = {r 1 ^ m} := by
      rw [conjClass_r, r_one_pow]
      have : (-(m : ZMod (2 * m))) = m := by
        rw [neg_eq_iff_add_eq_zero, ← two_mul]
        simpa only [Nat.cast_mul, Nat.cast_two] using ZMod.natCast_self (2 * m)
      rw [this, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
    have hE := image_eq_conjClass_sr i 0
    simp only [Nat.add_zero, Nat.cast_zero, sub_zero] at hE
    rw [range_conjClass i, hI, Set.image_union, Set.image_pair, Nat.cast_zero, ← one_def,
      conjClass_one, hm1, hE, image_eq_conjClass_sr i 1, Nat.cast_one]
    simp_rw [pair_eq_conjClass]
  · intro h
    have hs : sr i ∈ (Finset.range m).image (fun j => r 1 ^ (2 * j) * sr i) :=
      Finset.mem_image.2 ⟨0, Finset.mem_range.2 (NeZero.pos m), by simp⟩
    rw [h, Finset.mem_image] at hs
    obtain ⟨j, hj, hji⟩ := hs
    rw [r_one_pow_mul_sr, sr.injEq, sub_eq_self, ZMod.natCast_eq_zero_iff] at hji
    obtain ⟨c, hc⟩ := hji
    rw [mul_assoc] at hc
    omega

/-- **Conjugacy classes in a dihedral group with even rotation order.** Let $n = 2m \ge 4$. In
the dihedral group $D_n$ of order $2n$, let $r$ be the counterclockwise rotation through
$2\pi/n$ and $s$ a reflection, for example one whose axis contains a vertex. Then the
conjugacy classes of $D_n$ are the two singletons $\{1\}$ and $\{r^m\}$; the sets
$\{r^j, r^{-j}\}$ for $1 \le j < m$; and $\{r^{2j} s : 0 \le j < m\}$ and
$\{r^{2j+1} s : 0 \le j < m\}$, which are two different classes of reflections.

Source: [K. Conrad, *Dihedral groups* (§2, p. 3, and §4, Theorem 4.1(2),
pp. 7–8)][conrad2026dihedral]. -/
theorem range_conjClass_two_mul_of_two_le {m : ℕ} (hm : 2 ≤ m) (i : ZMod (2 * m)) :
    haveI : NeZero m := ⟨by omega⟩
    Set.range (conjClass (G := DihedralGroup (2 * m))) =
      ({{1}, {r 1 ^ m}} : Set (Finset (DihedralGroup (2 * m)))) ∪
        (fun j : ℕ => ({r 1 ^ j, r 1 ^ (-(j : ℤ))} : Finset (DihedralGroup (2 * m)))) ''
          Set.Ico 1 m ∪
        {(Finset.range m).image (fun j => r 1 ^ (2 * j) * sr i),
          (Finset.range m).image (fun j => r 1 ^ (2 * j + 1) * sr i)} ∧
      (Finset.range m).image (fun j => r 1 ^ (2 * j) * sr i) ≠
        (Finset.range m).image (fun j => r 1 ^ (2 * j + 1) * sr i) :=
  haveI : NeZero m := ⟨by omega⟩
  range_conjClass_two_mul m i

section Odd

variable {m : ℕ}

private theorem two_mul_succ_eq_one : (2 * ((m + 1 : ℕ) : ZMod (2 * m + 1))) = 1 := by
  have : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  push_cast at this ⊢
  linear_combination this

private theorem conjClass_sr_odd (k : ZMod (2 * m + 1)) :
    conjClass (sr k) =
      (Finset.range (2 * m + 1)).image (fun j : ℕ => sr (k - (j : ZMod (2 * m + 1)))) := by
  ext x
  rw [mem_conjClass_iff, isConj_sr_iff, Finset.mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(-(2 * t)).val, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val]
    ring_nf
  · rintro ⟨j, -, rfl⟩
    refine ⟨((m + 1 : ℕ) : ZMod (2 * m + 1)) * (-(j : ZMod (2 * m + 1))), ?_⟩
    rw [← mul_assoc, two_mul_succ_eq_one, one_mul]
    ring_nf

end Odd

/-- **Conjugacy classes of a dihedral group of odd degree.** Let $m \ge 0$ and $n = 2m + 1$, and
let $D_n$ be the dihedral group of order $2n$. Let $r$ be the rotation through $2\pi/n$ and $s$
any reflection, so that the elements of $D_n$ are the rotations $r^k$ and the reflections
$r^k s$ for $0 \le k < n$. Then the conjugacy classes of $D_n$ are $\{1\}$, the sets
$\{r^j, r^{-j}\}$ for $1 \le j \le m$, and the set $\{r^j s : 0 \le j < n\}$ of all
reflections.

Source: derived here from the rules for multiplying rotations and reflections; for $m \ge 1$,
these are the classes that [K. Conrad, *Dihedral groups* (§4, Theorem 4.1(1),
pp. 7–8)][conrad2026dihedral] lists. -/
theorem range_conjClass_two_mul_add_one (m : ℕ) (i : ZMod (2 * m + 1)) :
    Set.range (conjClass (G := DihedralGroup (2 * m + 1))) =
      ({{1}} : Set (Finset (DihedralGroup (2 * m + 1)))) ∪
        (fun j : ℕ => ({r 1 ^ j, r 1 ^ (-(j : ℤ))} : Finset (DihedralGroup (2 * m + 1)))) ''
          Set.Icc 1 m ∪
        {(Finset.range (2 * m + 1)).image (fun j => r 1 ^ j * sr i)} := by
  have hR : (Finset.range (2 * m + 1)).image (fun j => r 1 ^ j * sr i) = conjClass (sr i) := by
    rw [conjClass_sr_odd]
    simp only [r_one_pow_mul_sr]
  have hsame := conjClass_sr_add (i - 1) ((m + 1 : ℕ) : ZMod (2 * m + 1))
  rw [two_mul_succ_eq_one, sub_add_cancel] at hsame
  have hI : Set.Iic ((2 * m + 1) / 2) = {0} ∪ Set.Icc 1 m := by
    ext j
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc]
    omega
  rw [range_conjClass i, hI, Set.image_union, Set.image_singleton, Nat.cast_zero, ← one_def,
    conjClass_one, ← hsame, Set.pair_eq_singleton, hR]
  simp_rw [pair_eq_conjClass]

/-- **Conjugacy classes in a dihedral group with odd rotation order.** Let $n = 2m + 1 \ge 3$. In
the dihedral group $D_n$ of order $2n$, let $r$ be the counterclockwise rotation through
$2\pi/n$ and $s$ a reflection. Then the conjugacy classes of $D_n$ are $\{1\}$; the sets
$\{r^j, r^{-j}\}$ for $1 \le j \le m$; and $\{r^j s : 0 \le j < n\}$, a single class of
reflections. The assumption $m \ge 1$, which is the source's standing assumption $n \ge 3$,
is not needed: the classes are the same for $m = 0$.

Source: [K. Conrad, *Dihedral groups* (§2, p. 3, and §4, Theorem 4.1(1),
pp. 7–8)][conrad2026dihedral]. -/
theorem range_conjClass_two_mul_add_one_of_one_le {m : ℕ} (_hm : 1 ≤ m) (i : ZMod (2 * m + 1)) :
    Set.range (conjClass (G := DihedralGroup (2 * m + 1))) =
      ({{1}} : Set (Finset (DihedralGroup (2 * m + 1)))) ∪
        (fun j : ℕ => ({r 1 ^ j, r 1 ^ (-(j : ℤ))} : Finset (DihedralGroup (2 * m + 1)))) ''
          Set.Icc 1 m ∪
        {(Finset.range (2 * m + 1)).image (fun j => r 1 ^ j * sr i)} :=
  range_conjClass_two_mul_add_one m i

end DihedralGroup
