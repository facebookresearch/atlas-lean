/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Diagonal sums of families of power series

For a sequence `f` of rational power series and a power series `y` without constant term, `diag y f`
is the series `∑ₖ yᵏ fₖ`. This module also defines the generating function `gf` of a sequence of
natural numbers.
-/

namespace MetaMathlibExt.WeakAscentProfile

open PowerSeries

-- The generating function of a sequence of natural numbers.
@[expose] public noncomputable def gf (a : ℕ → ℕ) : ℚ⟦X⟧ := mk fun n => (a n : ℚ)

public theorem gf_eq {a b : ℕ → ℕ} (h0 : a 0 = 1) (h : ∀ n, a (n + 1) = b n) :
    gf a = 1 + X * gf b := by
  simpa [gf, h0, h, add_comm] using eq_X_mul_shift_add_const (gf a)

public theorem gf_add (a b : ℕ → ℕ) : gf (fun n => a n + b n) = gf a + gf b := by
  ext n; simp [gf]

public theorem gf_sum (s : Finset ℕ) (a : ℕ → ℕ → ℕ) :
    gf (fun n => ∑ i ∈ s, a n i) = ∑ i ∈ s, gf fun n => a n i := by
  ext n; simp [gf]

public theorem gf_injective : Function.Injective gf := fun _ _ h =>
  funext fun n => by simpa [gf] using congrArg (coeff n) h

public theorem eq_zero_of_dvd {ι : Type*} {d : ι → ℚ⟦X⟧}
    (h : ∀ n, (∀ i, X ^ n ∣ d i) → ∀ i, X ^ (n + 1) ∣ d i) (i : ι) : d i = 0 := by
  have h' (n : ℕ) : ∀ i, X ^ n ∣ d i := by
    induction n with
    | zero => simp
    | succ n ih => exact h n ih
  ext n
  exact X_pow_dvd_iff.mp (h' (n + 1) i) n n.lt_succ_self

private theorem eq_of_dvd {a b : ℚ⟦X⟧} (h : ∀ n, X ^ n ∣ a - b) : a = b :=
  sub_eq_zero.mp (eq_zero_of_dvd (d := fun _ : Unit => a - b) (fun n _ _ => h (n + 1)) ())

-- The sum of the series `y ^ k * f k` for a series `y` without constant term.
@[expose] public noncomputable def diag (y : ℚ⟦X⟧) (f : ℕ → ℚ⟦X⟧) : ℚ⟦X⟧ :=
  mk fun n => coeff n (∑ k ∈ Finset.range (n + 1), y ^ k * f k)

private theorem diag_spec {y : ℚ⟦X⟧} (hy : X ∣ y) (f : ℕ → ℚ⟦X⟧) (N : ℕ) :
    X ^ N ∣ diag y f - ∑ k ∈ Finset.range N, y ^ k * f k := by
  refine X_pow_dvd_iff.mpr fun m hm => ?_
  rw [map_sub, diag, coeff_mk, map_sum, map_sum, sub_eq_zero]
  refine Finset.sum_subset (Finset.range_subset_range.mpr hm) fun k _ hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  exact X_pow_dvd_iff.mp ((pow_dvd_pow_of_dvd hy k).mul_right _) m hk

private theorem diag_eq {y : ℚ⟦X⟧} (hy : X ∣ y) {f : ℕ → ℚ⟦X⟧} {s : ℚ⟦X⟧}
    (h : ∀ N, X ^ N ∣ s - ∑ k ∈ Finset.range N, y ^ k * f k) : diag y f = s :=
  eq_of_dvd fun N => by simpa using dvd_sub (diag_spec hy f N) (h N)

public theorem dvd_diag {y : ℚ⟦X⟧} (hy : X ∣ y) {f : ℕ → ℚ⟦X⟧} {n : ℕ} (h : ∀ k, X ^ n ∣ f k) :
    X ^ n ∣ diag y f := by
  have := dvd_add (diag_spec hy f n) (Finset.dvd_sum fun k (_ : k ∈ Finset.range n) =>
    (h k).mul_left (y ^ k))
  simpa using this

public theorem diag_add (y : ℚ⟦X⟧) (f g : ℕ → ℚ⟦X⟧) :
    diag y (fun k => f k + g k) = diag y f + diag y g := by
  ext n; simp [diag, mul_add, Finset.sum_add_distrib]

public theorem diag_sub (y : ℚ⟦X⟧) (f g : ℕ → ℚ⟦X⟧) :
    diag y (fun k => f k - g k) = diag y f - diag y g := by
  ext n; simp [diag, mul_sub, Finset.sum_sub_distrib]

public theorem diag_sum (y : ℚ⟦X⟧) (s : Finset ℕ) (f : ℕ → ℕ → ℚ⟦X⟧) :
    diag y (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, diag y (f i) := by
  ext n
  simp only [diag, coeff_mk, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

public theorem diag_mul {y : ℚ⟦X⟧} (hy : X ∣ y) (c : ℚ⟦X⟧) (f : ℕ → ℚ⟦X⟧) :
    diag y (fun k => c * f k) = c * diag y f :=
  diag_eq hy fun N => by
    have := (diag_spec hy f N).mul_left c
    rw [mul_sub, Finset.mul_sum] at this
    simpa only [mul_left_comm] using this

public theorem diag_succ {y : ℚ⟦X⟧} (hy : X ∣ y) (f : ℕ → ℚ⟦X⟧) :
    diag y f = f 0 + y * diag y (fun k => f (k + 1)) :=
  diag_eq hy fun N => by
    cases N with
    | zero => simp
    | succ N =>
      have := mul_dvd_mul hy (diag_spec hy (fun k => f (k + 1)) N)
      rw [← pow_succ', mul_sub, Finset.mul_sum] at this
      rw [Finset.sum_range_succ']
      simpa [pow_succ', mul_assoc, add_sub_add_right_eq_sub, add_comm (f 0)] using this

public theorem diag_flip {y : ℚ⟦X⟧} (hy : X ∣ y) (f : ℕ → ℕ → ℚ⟦X⟧) :
    diag y (fun j => ∑ k ∈ Finset.range (j + 1), f k (j - k)) = diag y fun k => diag y (f k) :=
  diag_eq hy fun N => by
    have h1 : ∑ j ∈ Finset.range N, y ^ j * ∑ k ∈ Finset.range (j + 1), f k (j - k) =
        ∑ k ∈ Finset.range N, y ^ k * ∑ l ∈ Finset.range (N - k), y ^ l * f k l := by
      have := Finset.sum_range_diag_flip N fun k l => y ^ k * (y ^ l * f k l)
      simp only [Finset.mul_sum]
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hk)]
    have h2 : X ^ N ∣ ∑ k ∈ Finset.range N, y ^ k *
        (diag y (f k) - ∑ l ∈ Finset.range (N - k), y ^ l * f k l) :=
      Finset.dvd_sum fun k hk => by
        have := mul_dvd_mul (pow_dvd_pow_of_dvd hy k) (diag_spec hy (f k) (N - k))
        rwa [← pow_add, Nat.add_sub_cancel' (Finset.mem_range.mp hk).le] at this
    have := dvd_add (diag_spec hy (fun k => diag y (f k)) N) h2
    rw [h1]
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    simpa using this

public theorem diag_shift {y : ℚ⟦X⟧} (hy : X ∣ y) (f : ℕ → ℕ → ℚ⟦X⟧) :
    diag y (fun j => ∑ k ∈ Finset.range (j + 1), f k (j + 1 - k)) =
      diag y fun k => diag y fun j => f k (j + 1) := by
  rw [← diag_flip hy]
  congr 1; funext j
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.sub_add_comm (Finset.mem_range_succ_iff.mp hk)]

public theorem diag_conv {y : ℚ⟦X⟧} (hy : X ∣ y) (f g : ℕ → ℚ⟦X⟧) :
    diag y (fun j => ∑ k ∈ Finset.range (j + 1), f k * g (j - k)) = diag y f * diag y g := by
  rw [diag_flip hy fun k l => f k * g l, mul_comm, ← diag_mul hy]
  congr 1; funext k; rw [diag_mul hy, mul_comm]

-- A family that is determined by the next members.
public theorem eq_diag {e g : ℕ → ℚ⟦X⟧} (h : ∀ j, e j = g j + X * e (j + 1)) : e 0 = diag X g := by
  have := eq_zero_of_dvd (d := fun j => e j - diag X fun k => g (j + k)) (fun n ih j => by
    rw [h, diag_succ dvd_rfl]
    have := mul_dvd_mul_left X (ih (j + 1))
    rw [← pow_succ', mul_sub] at this
    simpa [Nat.add_assoc, Nat.add_comm 1] using this) 0
  simpa [sub_eq_zero] using this

end MetaMathlibExt.WeakAscentProfile
