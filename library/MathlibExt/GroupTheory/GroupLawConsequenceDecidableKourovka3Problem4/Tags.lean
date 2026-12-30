/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed differences and signed tags

For any `N` and bit table `f` with `∀ q x, f q x ≠ 0 → 0 < x`, we can choose two
binary logarithms whose product extends by zero to a shift-invariant lamp. For
every `q < N` and all integer shifts `d, e`, its four-term difference at indices
`5d` and `(1 + 30q)d + 30Ne` on input `a` equals `f q (d*e)` if `a ≠ 0` and
`d.natAbs = 1`, and vanishes otherwise.
-/

noncomputable section

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel

/-- A scalar on rational functions, zero at zero and invariant under monomial shifts. -/
public structure Lamp where
  val : K → F
  off : val 0 = 0
  shift : ∀ (d : ℤ) (a : K), val (RatFunc.X ^ d * a) = val a

attribute [local instance] Classical.propDecidable

variable {A B : ℤ → F}

/-- Multiply the two binary logarithms away from zero and extend by zero. -/
@[expose] public def pair (u : Bit A) (v : Bit B) : Lamp where
  val a := if a = 0 then 0 else u.val a * v.val a
  off := by simp
  shift d a := by
    by_cases ha : a = 0
    · simp [ha]
    have h := zpow_ne_zero d (RatFunc.X_ne_zero (K := AlgebraicClosure F))
    simp [ha, h, u.product h ha, v.product h ha, u.power, v.power]

/-- Four evaluations with the two indices independently multiplied by 1 or 3. -/
@[expose] public def delta (f : Lamp) (n m : ℤ) (a : K) : F :=
  f.val (bin n * (bin m * a)) + f.val (bin n * (bin (3*m) * a)) +
    f.val (bin (3*n) * (bin m * a)) + f.val (bin (3*n) * (bin (3*m) * a))

private theorem entry (u : Bit A) (v : Bit B) {n m : ℤ} {a : K}
    (hn : n ≠ 0) (hm : m ≠ 0) (ha : a ≠ 0) :
    (pair u v).val (bin n * (bin m * a)) =
      (A n + (A m + u.val a)) * (B n + (B m + v.val a)) := by
  have h := mul_ne_zero (bin_ne hm) ha
  simp only [pair, ite_eq_right (mul_ne_zero (bin_ne hn) h), u.product (bin_ne hn) h,
    v.product (bin_ne hn) h, u.product (bin_ne hm) ha, v.product (bin_ne hm) ha,
    u.value hn, u.value hm, v.value hn, v.value hm]

private theorem expand (a b c d e f g h x y : F) :
    (a + (c + x)) * (e + (g + y)) + (a + (d + x)) * (e + (h + y)) +
    (b + (c + x)) * (f + (g + y)) + (b + (d + x)) * (f + (h + y)) =
      (a+b) * (g+h) + (c+d) * (e+f) := by
  ring_nf
  simp [CharTwo.two_eq_zero, show (4 : F) = 0 by decide]

/-- For arbitrary bit prescriptions realized by `u,v`, the mixed difference on a nonzero
lamp is the sum of the two cross products of differences. -/
public theorem delta_pair (u : Bit A) (v : Bit B) (n m : ℤ) {a : K} (ha : a ≠ 0) :
    delta (pair u v) n m a =
      (A n + A (3*n)) * (B m + B (3*m)) + (A m + A (3*m)) * (B n + B (3*n)) := by
  by_cases hn : n = 0
  · simp [hn, delta, bin, CharTwo.add_self_eq_zero, Lamp.off]
  by_cases hm : m = 0
  · simp [hm, delta, bin, CharTwo.add_self_eq_zero, Lamp.off]
  have hn' : 3*n ≠ 0 := by omega
  have hm' : 3*m ≠ 0 := by omega
  rw [delta, entry u v hn hm ha, entry u v hn hm' ha, entry u v hn' hm ha,
    entry u v hn' hm' ha, expand]

/-- Encode state `q` and signed shifts `d,e` with modulus `30N`. -/
@[expose] public def tag (N q : ℕ) (d y : ℤ) : ℤ := (1+30*(q:ℤ))*d + 30*(N:ℤ)*y

private def left (n : ℤ) : F := if n.natAbs = 5 then 1 else 0

private def right (N : ℕ) (f : ℕ → ℤ → F) (n : ℤ) : F := by
  classical
  exact
    if (∃ q : ℕ, q < N ∧ ∃ x : ℤ, (n.natAbs : ℤ) = tag N q 1 x ∧ f q x ≠ 0)
      ∧ Odd n ∧ ¬3 ∣ n ∧ ¬5 ∣ n then 1 else 0

private theorem tag_inj {N i j : ℕ} (hi : i < N) (hj : j < N) {x y : ℤ}
    (h : tag N i 1 x = tag N j 1 y) : i = j ∧ x = y := by
  unfold tag at h
  have he : (i:ℤ) + N*x = (j:ℤ) + N*y := by linarith
  have hp : (0:ℤ) < N := by omega
  have h₁ := (Int.ediv_emod_unique (a := (j:ℤ) + N*y) (q := x) (r := i) hp).2
    ⟨he, by omega, by omega⟩
  have h₂ := (Int.ediv_emod_unique (a := (j:ℤ) + N*y) (q := y) (r := j) hp).2
    ⟨rfl, by omega, by omega⟩
  omega

private theorem decode {N i : ℕ} (hi : i < N) (f : ℕ → ℤ → F) (hf : ∀ i x, f i x ≠ 0 → 0 < x)
    (x : ℤ) : right N f (tag N i 1 x) = f i x := by
  have htag (j : ℕ) (y : ℤ) : tag N j 1 y = 1+30*((j:ℤ)+N*y) := by unfold tag; ring
  unfold right
  split_ifs with h
  · obtain ⟨⟨j, hj, y, habs, hy⟩, -⟩ := h
    have eq : tag N i 1 x = tag N j 1 y := by
      rw [htag, htag] at habs ⊢
      omega
    obtain ⟨rfl, rfl⟩ := tag_inj hi hj eq
    exact (by decide +kernel : ∀ r : F, r ≠ 0 → 1 = r) _ hy
  · by_contra hne
    have hn := Ne.symm hne
    have hx := hf _ _ hn
    have hx' : (0:ℤ) ≤ N*x := by positivity
    apply h
    refine ⟨⟨i, hi, x, ?_, hn⟩, ?_, ?_, ?_⟩
    · rw [htag]; omega
    · exact ⟨15*((i:ℤ)+N*x), by rw [htag]; ring⟩
    · rw [htag]; omega
    · rw [htag]; omega

private theorem flip (N : ℕ) (f : ℕ → ℤ → F) (n : ℤ) :
    right N f (-n) = right N f n := by
  simp [right]

/-- A table supported on positive arguments can be read by one lamp, for all signed
shifts and all states below `N`. A zero input lamp or a nonunit first shift gives zero. -/
public theorem guard (N : ℕ) (f : ℕ → ℤ → F) (hf : ∀ q x, f q x ≠ 0 → 0 < x) :
    ∃ l : Lamp, ∀ q, q < N → ∀ (d e : ℤ) (a : K),
      delta l (5*d) (tag N q d e) a =
        if a ≠ 0 ∧ d.natAbs = 1 then f q (d*e) else 0 := by
  obtain ⟨u⟩ := bit_exists left (by simp [left]) (by
    rintro n ⟨k, rfl⟩
    exact ite_eq_right (by omega))
  obtain ⟨v⟩ := bit_exists (right N f) (flip N f) (by
    intro n hn
    simp [right, Int.not_odd_iff_even.mpr hn])
  refine ⟨pair u v, fun q hq d e a => ?_⟩
  by_cases ha : a = 0
  · simp [ha, delta, Lamp.off]
  have l₃ (n : ℤ) : left (3*n) = 0 := ite_eq_right (by omega)
  have r₃ (n : ℤ) : right N f (3*n) = 0 := by simp [right]
  have r₅ : right N f (5*d) = 0 := by simp [right]
  rw [delta_pair u v _ _ ha, l₃, l₃, r₃, r₃, r₅, add_zero, add_zero, add_zero,
    add_zero, mul_zero, add_zero]
  by_cases hd : d.natAbs = 1
  · rw [ite_eq_left ⟨ha, hd⟩, left, ite_eq_left (by omega), one_mul]
    rcases show d = 1 ∨ d = -1 by omega with rfl | rfl
    · rw [one_mul, decode hq f hf]
    · rw [neg_one_mul, show tag N q (-1) e = -tag N q 1 (-e) by unfold tag; ring,
        flip, decode hq f hf]
  · rw [ite_eq_right (by simp [hd]), left, ite_eq_right (by omega), zero_mul]

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel
