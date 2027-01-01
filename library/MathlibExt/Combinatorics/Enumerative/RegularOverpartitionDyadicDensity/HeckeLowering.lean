/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Degree reduction by a binary Hecke operator

On power series over the field with two elements, extracting even coefficients undoes
squaring. If this extraction fixes a series `r`, it takes `r^j` to `r^⌈j/2⌉`.
For an odd index, a bound on the Hecke images of the positive even powers of `r`,
together with vanishing on `r`, then gives a strict degree drop on its polynomial span.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open PowerSeries

local notation "S" => PowerSeries (ZMod 2)

/-- The span over `ZMod 2` of the powers of a binary power series `r` with exponent
strictly less than `n`. -/
@[expose] public noncomputable def powerSpan (r : S) (n : ℕ) : Submodule (ZMod 2) S :=
  Submodule.span (ZMod 2) ((r ^ ·) '' Set.Iio n)

/-- The linear operator on binary series sending the coefficient sequence `a` to
`n ↦ a (p * n) + (if p ∣ n then a (n / p) else 0)`, including at zero. -/
@[expose] public noncomputable def heckeModTwo (p : ℕ) : S →ₗ[ZMod 2] S where
  toFun f := mk fun n => coeff (p * n) f + if p ∣ n then coeff (n / p) f else 0
  map_add' f g := by
    ext n
    simp only [coeff_mk, map_add]
    split <;> abel
  map_smul' a f := by
    ext n
    simp only [coeff_mk, coeff_smul, RingHom.id_apply, smul_add]
    split <;> simp

/-- At every natural index, the coefficient of `heckeModTwo p f` is the sum of the
coefficient at the multiple and, for indices divisible by `p`, the one at the quotient. -/
public theorem coeff_heckeModTwo (p : ℕ) (f : S) (n : ℕ) :
    coeff n (heckeModTwo p f) =
      coeff (p * n) f + if p ∣ n then coeff (n / p) f else 0 :=
  by simp [heckeModTwo]

/-- Extract the coefficients numbered `0, 2, 4, …`. -/
private noncomputable def evenCoeffs : S →ₗ[ZMod 2] S where
  toFun f := mk fun n => coeff (2 * n) f
  map_add' f g := by ext; simp
  map_smul' a f := by ext; simp

local notation "V" => PowerSeries.expand 2 (by decide : (2 : ℕ) ≠ 0)

private theorem evenCoeffs_expand_mul (f g : S) :
    evenCoeffs (V f * g) = f * evenCoeffs g := by
  apply PowerSeries.ext
  intro n
  simp only [evenCoeffs, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (V f) * coeff j g), Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i f * coeff (2 * j) g)]
  rw [← Finset.sum_filter_of_ne (p := fun i => 2 ∣ i) (by
    intro i _ hi
    by_contra h
    exact hi (by rw [coeff_expand_of_not_dvd _ _ _ h, zero_mul]))]
  refine Finset.sum_bij' (fun i _ => i / 2) (fun i _ => 2 * i) ?_ ?_ ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_range]
    intros
    omega
  · simp only [Finset.mem_filter, Finset.mem_range]
    intros
    omega
  · simp only [Finset.mem_filter]
    intros
    omega
  · intros
    omega
  · intro i hi
    obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hi).2
    rw [coeff_expand_mul, Nat.mul_div_cancel_left _ (by decide), Nat.mul_sub]

private theorem heckeModTwo_one {p : ℕ} (hp : p ≠ 0) : heckeModTwo p 1 = 0 := by
  ext n
  rw [coeff_heckeModTwo, map_zero, coeff_one, coeff_one]
  by_cases hn : n = 0
  · simp [hn, CharTwo.add_self_eq_zero]
  simp only [mul_eq_zero, hp, hn, or_self, ite_false, zero_add]
  split
  next h =>
    obtain ⟨i, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp), ite_eq_right (by grind)]
  · rfl

private theorem evenCoeffs_heckeModTwo {p : ℕ} (hp : Odd p) (f : S) :
    evenCoeffs (heckeModTwo p f) = heckeModTwo p (evenCoeffs f) := by
  ext n
  simp only [evenCoeffs, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_heckeModTwo,
    (Nat.coprime_two_right.mpr hp).dvd_mul_left, mul_left_comm p 2 n]
  split
  next h => rw [Nat.mul_div_assoc _ h]
  · rfl

private theorem expand_heckeModTwo {p : ℕ} (hp : Odd p) (f : S) :
    V (heckeModTwo p f) = heckeModTwo p (V f) := by
  ext n
  by_cases hn : 2 ∣ n
  · obtain ⟨i, rfl⟩ := hn
    rw [coeff_expand_mul, coeff_heckeModTwo, coeff_heckeModTwo, mul_left_comm p 2 i,
      coeff_expand_mul]
    simp only [(Nat.coprime_two_right.mpr hp).dvd_mul_left]
    split
    next h => rw [Nat.mul_div_assoc _ h, coeff_expand_mul]
    · rfl
  rw [coeff_expand_of_not_dvd _ _ _ hn, coeff_heckeModTwo, coeff_expand_of_not_dvd _ _ _
    (mt (Nat.coprime_two_left.mpr hp).dvd_mul_left.mp hn), zero_add]
  split
  next h =>
    exact (coeff_expand_of_not_dvd _ _ _ fun hd =>
      hn (dvd_trans hd (Nat.div_dvd_of_dvd h))).symm
  · rfl

/-- For an odd `p`, let `r` be a binary series fixed by even coefficient extraction
and killed by `heckeModTwo p`. Suppose the image of `r^(2d)` is in the span of the powers
through `2d` for each positive `d`. Then the operator sends the span through `n` into the
span of exponents strictly below `n`, for every natural `n`. -/
public theorem heckeModTwo_lowers {p : ℕ} (hp : Odd p) (r : S)
    (hu : ∀ n, coeff (2 * n) r = coeff n r) (hr : heckeModTwo p r = 0)
    (hdeg : ∀ d : ℕ, 0 < d → heckeModTwo p (r ^ (2 * d)) ∈ powerSpan r (2 * d + 1))
    (n : ℕ) {f : S} (hf : f ∈ powerSpan r (n + 1)) :
    heckeModTwo p f ∈ powerSpan r n := by
  have mono : Monotone (powerSpan r) :=
    fun _ _ h => Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))
  have mem {i d : ℕ} (hi : i < d) : r ^ i ∈ powerSpan r d :=
    Submodule.subset_span ⟨i, hi, rfl⟩
  have vu (g : S) : evenCoeffs (V g) = g := by
    ext
    simp [evenCoeffs]
  have vr (i : ℕ) : V (r ^ i) = r ^ (2 * i) := by
    rw [map_pow, pow_mul]
    have he := FiniteField.PowerSeries.expand_card r
    simp only [ZMod.card] at he
    rw [he]
  have ur (i : ℕ) : evenCoeffs (r ^ (2 * i + 1)) = r ^ (i + 1) := by
    have he : evenCoeffs r = r := by ext; simp [evenCoeffs, hu]
    rw [pow_succ, ← vr, evenCoeffs_expand_mul, he, pow_succ]
  have extract (i : ℕ) :
      powerSpan r (2 * i + 1) ≤ (powerSpan r (i + 1)).comap evenCoeffs := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change j < 2 * i + 1 at hj
    change evenCoeffs (r ^ j) ∈ powerSpan r (i + 1)
    obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
    · rw [← vr, vu]
      exact mem (by omega)
    · rw [ur]
      exact mem (by omega)
  have bound (i : ℕ) (hi : 0 < i) : heckeModTwo p (r ^ i) ∈ powerSpan r (i + 1) := by
    have h := Submodule.mem_comap.mp (extract i (hdeg i hi))
    rwa [← vr, ← expand_heckeModTwo hp, vu] at h
  have lower (d : ℕ) : heckeModTwo p (r ^ d) ∈ powerSpan r d := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases h0 : d = 0
      · rw [h0, pow_zero, heckeModTwo_one (by obtain ⟨k, hk⟩ := hp; omega)]
        exact (powerSpan r _).zero_mem
      by_cases h1 : d = 1
      · rw [h1, pow_one, hr]
        exact (powerSpan r _).zero_mem
      obtain ⟨i, rfl | rfl⟩ : ∃ i, d = 2 * i ∨ d = 2 * i + 1 := ⟨d / 2, by omega⟩
      · rw [← vr, ← expand_heckeModTwo hp]
        have h : powerSpan r i ≤ (powerSpan r (2 * i)).comap (V).toLinearMap := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, hj, rfl⟩
          change j < i at hj
          change V (r ^ j) ∈ powerSpan r (2 * i)
          rw [vr]
          exact mem (by omega)
        exact h (ih i (by omega))
      · have split (j : ℕ) : powerSpan r (j + 1) =
            Submodule.span (ZMod 2) (insert (r ^ j) ((r ^ ·) '' Set.Iio j)) := by
          rw [powerSpan, show Set.Iio (j + 1) = insert j (Set.Iio j) from
            Order.Iio_succ_eq_insert j, Set.image_insert_eq]
        have h := bound (2 * i + 1) (by omega)
        rw [split] at h
        obtain ⟨a, g, hg, eq⟩ := Submodule.mem_span_insert.mp h
        change g ∈ powerSpan r (2 * i + 1) at hg
        have small : a • r ^ (i + 1) ∈ powerSpan r (i + 1) := by
          have hs := ih (i + 1) (by omega)
          rw [← ur i, ← evenCoeffs_heckeModTwo hp, eq, map_add, map_smul, ur] at hs
          exact ((powerSpan r _).add_mem_iff_left (extract i hg)).mp hs
        -- Multiplication by r^i restores the discarded powers of r.
        have mul : powerSpan r (i + 1) ≤
            (powerSpan r (2 * i + 1)).comap (LinearMap.mul (ZMod 2) S (r ^ i)) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, hj, rfl⟩
          change j < i + 1 at hj
          change r ^ i * r ^ j ∈ powerSpan r (2 * i + 1)
          rw [← pow_add]
          exact mem (by omega)
        have ht : r ^ i * (a • r ^ (i + 1)) ∈ powerSpan r (2 * i + 1) := mul small
        rw [mul_smul_comm, ← pow_add, show i + (i + 1) = 2 * i + 1 by omega] at ht
        rw [eq]
        exact (powerSpan r _).add_mem ht hg
  apply (show powerSpan r (n + 1) ≤ (powerSpan r n).comap (heckeModTwo p) from ?_) hf
  apply Submodule.span_le.mpr
  rintro _ ⟨d, hd, rfl⟩
  exact mono (Nat.le_of_lt_succ hd) (lower d)

end MetaMathlibExt.RegularOverpartitionDyadicDensity
