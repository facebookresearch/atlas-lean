/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.QuaternionMoments
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Sparsity and the quaternion character moment

The restriction congruences force the squared column norm to be a multiple of four. A column
of squared norm at most four with trivial entry one consequently has exactly three other
entries, all signs. The three signed moments then force a nontrivial zero defect.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

private theorem one_neg (a b c u v w : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < u) (h1 : (1 : ℤ) + a + b - c = 0) (h2 : (u : ℤ) + v - w = 0)
    (h3 : (u : ℂ) ^ 2 / a + (v : ℂ) ^ 2 / b - (w : ℂ) ^ 2 / c = 0) : False := by
  have hd : c = 1 + a + b := by omega
  have hw : w = u + v := by omega
  rw [hw, Nat.cast_add] at h3
  have hm : c * (b * u ^ 2 + a * v ^ 2) = a * b * (u + v) ^ 2 := by
    apply Nat.cast_injective (R := ℂ)
    push_cast
    field_simp [Nat.cast_ne_zero.mpr ha.ne', Nat.cast_ne_zero.mpr hb.ne',
      Nat.cast_ne_zero.mpr hc.ne'] at h3
    linear_combination h3
  exact hu.ne' (quaternion_one_negative_moment a b c u v ha hb hd hm).1

private theorem two_neg (a b c u v w j k : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hv : 0 < v) (h1 : (1 : ℤ) + a - b - c = 0) (h2 : (u : ℤ) - v - w = 0)
    (hj : (b : ℤ) = 4 * j + 2 * v + 3) (hk : (c : ℤ) = 4 * k + 2 * w + 3)
    (h3 : (u : ℂ) ^ 2 / a - (v : ℂ) ^ 2 / b - (w : ℂ) ^ 2 / c = 0) : False := by
  have hd : a + 1 = b + c := by omega
  have hu : u = v + w := by omega
  rw [hu, Nat.cast_add] at h3
  have hm : b * c * (v + w) ^ 2 = a * (c * v ^ 2 + b * w ^ 2) := by
    apply Nat.cast_injective (R := ℂ)
    push_cast
    field_simp [Nat.cast_ne_zero.mpr ha.ne', Nat.cast_ne_zero.mpr hb.ne',
      Nat.cast_ne_zero.mpr hc.ne'] at h3
    linear_combination h3
  exact hv.ne' (quaternion_two_negative_moment a b c v w j k hd (by omega) (by omega) hm).1

private theorem support_three {X : Type*} [DecidableEq X] (B : Finset X) (o : X) (ho : o ∈ B)
    (b : X → ℤ) (h0 : b o = 1) (h : ∑ i ∈ B, (b i) ^ 2 = 4) :
    let S := (B.erase o).filter (fun i ↦ b i ≠ 0)
    S.card = 3 ∧ ∀ i ∈ S, b i = 1 ∨ b i = -1 := by
  intro S
  have hs : ∑ i ∈ S, b i ^ 2 = 3 := by
    have he := Finset.sum_erase_add B (fun i ↦ b i ^ 2) ho
    rw [h0, one_pow, h] at he
    have hsum : (∑ i ∈ S, b i ^ 2) = ∑ i ∈ B.erase o, b i ^ 2 :=
      Finset.sum_subset (Finset.filter_subset ..) (fun i hi hn ↦ by
        have hz : b i = 0 := by_contra fun he' ↦ hn (Finset.mem_filter.mpr ⟨hi, he'⟩)
        rw [hz]; decide)
    omega
  have hsign (i : X) (hi : i ∈ S) : b i = 1 ∨ b i = -1 := by
    have hle := Finset.single_le_sum (f := fun x ↦ b x ^ 2) (fun x _ ↦ sq_nonneg _) hi
    rw [hs] at hle
    have hn := (Finset.mem_filter.mp hi).2
    have hupper : b i < 2 := by
      by_contra hh
      have hp := mul_nonneg (by omega : 0 ≤ b i - 2) (by omega : 0 ≤ b i + 2)
      nlinarith only [hp, hle]
    have hlower : -2 < b i := by
      by_contra hh
      have hp := mul_nonneg (by omega : 0 ≤ -b i - 2) (by omega : 0 ≤ -b i + 2)
      nlinarith only [hp, hle]
    omega
  refine ⟨?_, hsign⟩
  have he (i : X) (hi : i ∈ S) : b i ^ 2 = 1 := by
    rcases hsign i hi with h | h <;> rw [h] <;> decide
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  exact_mod_cast hs

/-- **Sparse signed quaternion data force a second zero defect.** Let $B$ be finite with a
marked entry $o$ of degree and column value one and defect zero. Give each entry a positive
integer degree $d$, integer column value $b$, and nonnegative integers $r,m$ with
$d=4m+2r-3b$. Suppose $\sum b^2\le4$ and the three signed sums of $d,r,r^2/d$ with weights $b$
all vanish. Then some entry other than $o$ has $r=0$. Zero column entries are allowed.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§14, signed degrees and class-square moments, pp. 322–323)][dade1971simple]. -/
public theorem sparse_quaternion_moments {X : Type*} (B : Finset X) (o : X) (ho : o ∈ B)
    (d r m : X → ℕ) (b : X → ℤ) (hd : ∀ i ∈ B, 0 < d i) (hd0 : d o = 1) (hb0 : b o = 1)
    (hr0 : r o = 0) (hres : ∀ i ∈ B, (d i : ℤ) = 4 * m i + 2 * r i - 3 * b i)
    (hnorm : ∑ i ∈ B, b i ^ 2 ≤ 4) (h1 : ∑ i ∈ B, b i * d i = 0)
    (h2 : ∑ i ∈ B, b i * r i = 0) (h3 : ∑ i ∈ B, (b i : ℂ) * ((r i : ℂ) ^ 2 / d i) = 0) :
    ∃ i ∈ B, i ≠ o ∧ r i = 0 := by
  classical
  by_contra hn
  have hpos (i : X) (hi : i ∈ B) (hne : i ≠ o) : 0 < r i := Nat.pos_of_ne_zero fun hz ↦
    hn ⟨i, hi, hne, hz⟩
  have hsum := Finset.sum_congr rfl (fun i (hi : i ∈ B) ↦
    (show b i * (d i : ℤ) = 4 * (b i * m i) + 2 * (b i * r i) - 3 * b i ^ 2 by
      rw [hres i hi]; ring))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2] at hsum
  have hlower := Finset.single_le_sum (f := fun i ↦ b i ^ 2) (fun i _ ↦ sq_nonneg _) ho
  rw [hb0, one_pow] at hlower
  have he : ∑ i ∈ B, b i ^ 2 = 4 := by omega
  let S := (B.erase o).filter (fun i ↦ b i ≠ 0)
  obtain ⟨hcard, hsign⟩ := support_three B o ho b hb0 he
  change S.card = 3 at hcard
  obtain ⟨i, j, k, hij, hik, hjk, hS⟩ := Finset.card_eq_three.mp hcard
  have hi : i ∈ S := by rw [hS]; simp
  have hj : j ∈ S := by rw [hS]; simp
  have hk : k ∈ S := by rw [hS]; simp
  have hmem {a : X} (h : a ∈ S) : a ≠ o ∧ a ∈ B := Finset.mem_erase.mp (Finset.mem_filter.mp h).1
  have hdi := hd i (hmem hi).2
  have hdj := hd j (hmem hj).2
  have hdk := hd k (hmem hk).2
  have hri := hpos i (hmem hi).2 (hmem hi).1
  have hrj := hpos j (hmem hj).2 (hmem hj).1
  have hrk := hpos k (hmem hk).2 (hmem hk).1
  have hmi := hres i (hmem hi).2
  have hmj := hres j (hmem hj).2
  have hmk := hres k (hmem hk).2
  have hfour {A : Type} [AddCommMonoid A] (f : X → A) (hz : ∀ a, b a = 0 → f a = 0) :
      ∑ a ∈ B, f a = f o + f i + f j + f k := by
    have he' : ∑ a ∈ S, f a = ∑ a ∈ B.erase o, f a :=
      Finset.sum_subset (Finset.filter_subset ..) (fun a ha hn' ↦ hz a (by_contra fun h ↦
        hn' (Finset.mem_filter.mpr ⟨ha, h⟩)))
    rw [← Finset.sum_erase_add B f ho, ← he', hS]
    simp [hij, hik, hjk, add_comm, add_left_comm]
  rw [hfour (fun a ↦ b a * (d a : ℤ)) (fun a h ↦ by simp [h]), hb0, hd0] at h1
  rw [hfour (fun a ↦ b a * (r a : ℤ)) (fun a h ↦ by simp [h]), hb0, hr0] at h2
  rw [hfour (fun a ↦ (b a : ℂ) * ((r a : ℂ) ^ 2 / d a)) (fun a h ↦ by simp [h]), hb0, hr0] at h3
  rcases hsign i hi with ei | ei <;> rcases hsign j hj with ej | ej <;>
    rcases hsign k hk with ek | ek <;> rw [ei, ej, ek] at h1 h2 h3 <;>
    rw [ei] at hmi <;> rw [ej] at hmj <;> rw [ek] at hmk <;>
    norm_num at h1 h2 h3 hmi hmj hmk
  · omega
  · exact one_neg _ _ _ (r i) (r j) (r k) hdi hdj hdk hri (by omega) (by omega)
      (by linear_combination h3)
  · exact one_neg _ _ _ (r i) (r k) (r j) hdi hdk hdj hri (by omega) (by omega)
      (by linear_combination h3)
  · exact two_neg _ _ _ (r i) (r j) (r k) (m j) (m k) hdi hdj hdk hrj (by omega) (by omega)
      (by omega) (by omega) (by linear_combination h3)
  · exact one_neg _ _ _ (r j) (r k) (r i) hdj hdk hdi hrj (by omega) (by omega)
      (by linear_combination h3)
  · exact two_neg _ _ _ (r j) (r i) (r k) (m i) (m k) hdj hdi hdk hri (by omega) (by omega)
      (by omega) (by omega) (by linear_combination h3)
  · exact two_neg _ _ _ (r k) (r i) (r j) (m i) (m j) hdk hdi hdj hri (by omega) (by omega)
      (by omega) (by omega) (by linear_combination h3)
  · omega

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
