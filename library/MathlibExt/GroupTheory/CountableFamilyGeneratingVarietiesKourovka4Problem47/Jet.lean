/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Odd multiples of a shift in characteristic two

Prescribe bits at the primes and extend them additively over products. A linear
functional on fractions of power series detects this character in the change of
slope under a two-coordinate shift. We also record the diagonal calculation for
symmetric forms over the two-element field used to read off this change.
-/

public noncomputable section

namespace GroupLawSeparation

/-- The two-element field used for the bits and the permutation module. -/
abbrev F := ZMod 2

/-- Sum of the assigned bits over the prime factors with multiplicity, zero at zero. -/
def χ (b : ℕ → F) (n : ℕ) : F := Finsupp.linearCombination ℕ b n.factorization

/-- At a prime the character is the assigned bit, by `Nat.Prime.factorization`
and `Finsupp.linearCombination_single`. -/
theorem χ_prime (b : ℕ → F) {p : ℕ} (hp : p.Prime) : χ b p = b p := by
  simp [χ, hp.factorization]

private theorem χ_mul (b : ℕ → F) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    χ b (m * n) = χ b m + χ b n := by
  rw [χ, Nat.factorization_mul hm hn, map_add]
  rfl

/-- Fraction field of formal power series over the two-element field. -/
abbrev K := FractionRing (PowerSeries F)

private abbrev P := PowerSeries F

private def inc : P →ₐ[F] K := IsScalarTower.toAlgHom F P K

private def t : K := inc PowerSeries.X

private theorem t_ne : t ≠ 0 :=
  (show Function.Injective inc from IsFractionRing.injective P K).ne
    PowerSeries.X_ne_zero |>.trans_eq (map_zero inc)

private def series (n : ℕ) : P :=
  if n = 0 then 1 else PowerSeries.X ^ n * (1 + PowerSeries.X ^ n)⁻¹

private theorem triangular (i n : ℕ) (h : i ≤ n) :
    PowerSeries.coeff i (series n) = if n = i then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    have : i = 0 := by omega
    simp [series, this]
  rw [series, ite_eq_right hn, PowerSeries.coeff_X_pow_mul']
  rcases h.eq_or_lt with rfl | h
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv, zero_pow hn]
  · simp [not_le.mpr h, h.ne']

private theorem indep : LinearIndependent F series := by
  classical
  rw [linearIndependent_iff']
  intro s g h i hi
  by_contra hgi
  let r := s.filter fun j => g j ≠ 0
  have hr : r.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  let k := r.min' hr
  obtain ⟨hk, hkg⟩ := Finset.mem_filter.mp (show k ∈ r from r.min'_mem hr)
  have hh := congrArg (PowerSeries.coeff k) h
  rw [map_sum, Finset.sum_eq_single_of_mem k hk, map_smul, triangular k k le_rfl] at hh
  · simp [hkg] at hh
  · intro j hj hjk
    by_cases hz : g j = 0
    · simp [hz]
    have hkj : k ≤ j := Finset.min'_le r j (Finset.mem_filter.mpr ⟨hj, hz⟩)
    simp [triangular k j hkj, hjk]

private theorem linear_extension (b : ℕ → F) :
    ∃ L : K →ₗ[F] F, ∀ n, L (inc (series n)) = b n := by
  have hu := indep.map' inc.toLinearMap (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective P K))
  obtain ⟨L, hL⟩ := ((Finsupp.linearCombination F b).comp hu.repr).exists_extend
  refine ⟨L, fun n => ?_⟩
  let v : Submodule.span F (Set.range (inc.toLinearMap ∘ series)) :=
    ⟨inc (series n), Submodule.subset_span ⟨n, rfl⟩⟩
  have e := LinearMap.congr_fun hL v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hu.repr_eq_single n v rfl,
    Finsupp.linearCombination_single, one_smul] at e
  exact e

private theorem den_inv {n : ℕ} (hn : n ≠ 0) :
    (1 + t ^ n) * inc ((1 + PowerSeries.X ^ n)⁻¹) = 1 := by
  have h := PowerSeries.mul_inv_cancel (1 + PowerSeries.X ^ n : P) (by simp [zero_pow hn])
  simpa [t] using congrArg inc h

private theorem den_ne {n : ℕ} (hn : n ≠ 0) : 1 + t ^ n ≠ 0 :=
  left_ne_zero_of_mul_eq_one (den_inv hn)

private def L (b : ℕ → F) := (linear_extension (χ b)).choose

private theorem L_one (b : ℕ → F) : L b 1 = 0 := by
  simpa [L, series, χ] using (linear_extension (χ b)).choose_spec 0

private theorem L_frac (b : ℕ → F) {n : ℕ} (hn : n ≠ 0) :
    L b (t ^ n / (1 + t ^ n)) = χ b n := by
  rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right (den_inv hn)]
  simpa [series, hn, t, L] using (linear_extension (χ b)).choose_spec n

/-- The translation space consists of pairs in the fraction field `K`. -/
abbrev A := K × K

/-- Shift by an integer, multiplying both coordinates by the corresponding
power of the series variable after adding that integer times the first to the second. -/
def shift (d : ℤ) (a : A) : A :=
  (t ^ d * a.1, t ^ d * (a.2 + d * a.1))

/-- On the first coordinate, shifting multiplies by an integer power of the series variable. -/
theorem shift_fst (d : ℤ) (a : A) :
    (shift d a).1 = (algebraMap (PowerSeries F) K PowerSeries.X) ^ d * a.1 := by
  simp [shift, t, inc]

/-- Shifting by zero fixes every pair. -/
@[simp] theorem shift_zero (a : A) : shift 0 a = a := by simp [shift]

/-- Each integer shift preserves addition. -/
theorem shift_add (d : ℤ) (a c : A) : shift d (a + c) = shift d a + shift d c := by
  ext <;> simp only [shift, Prod.fst_add, Prod.snd_add] <;> ring

/-- Successive integer shifts compose by addition of their indices. -/
theorem shift_shift (d e : ℤ) (a : A) : shift d (shift e a) = shift (d + e) a := by
  ext <;> simp only [shift, zpow_add₀ t_ne, Int.cast_add] <;> ring

/-- Add the shifted pair to the original pair. -/
@[expose] def H (d : ℤ) (a : A) : A := a + shift d a

/-- At index one the sum of the first coordinates for the pair (1, 0) is nonzero. -/
theorem H_one_fst : (H 1 (1, 0)).1 ≠ 0 := by
  simpa [H, shift] using den_ne (n := 1) one_ne_zero

/-- Apply a linear functional to the second coordinate divided by the first,
using zero when the first coordinate vanishes. The functional kills one and
takes $t^n/(1+t^n)$ to the character at each positive $n$, where $t$ is the
image of the series variable. -/
def observe (b : ℕ → F) (a : A) : F := L b (a.2 / a.1)

/-- The zero pair has observation zero for every bit assignment. -/
@[simp] theorem observe_zero (b : ℕ → F) : observe b 0 = 0 := by simp [observe]

/-- Integer shifts preserve the observation for every bit assignment. -/
theorem observe_shift (b : ℕ → F) (d : ℤ) (a : A) :
    observe b (shift d a) = observe b a := by
  by_cases ha : a.1 = 0
  · simp [observe, shift, ha]
  have he : (a.2 + d * a.1) / a.1 = a.2 / a.1 + d • (1 : K) := by
    rw [add_div, mul_div_cancel_right₀ _ ha, zsmul_eq_mul, mul_one]
  simp only [observe, shift, mul_div_mul_left _ _ (zpow_ne_zero d t_ne), he, map_add,
    map_zsmul, L_one, smul_zero, add_zero]

/-- In a module over the two-element field, each vector added to itself
is zero, by `ZModModule.add_self` and `Module.addCommMonoidToAddCommGroup`. -/
theorem add_twice {V : Type} [AddCommMonoid V] [Module F V] (v : V) : v + v = 0 := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup F
  exact ZModModule.add_self v

/-- An integer shift fixes the zero pair. -/
@[simp] theorem shift_origin (d : ℤ) : shift d 0 = 0 := by simp [shift]

private theorem observe_pos (b : ℕ → F) {n : ℕ} (hn : n ≠ 0) (a : A) (ha : a.1 ≠ 0) :
    observe b (H n a) = observe b a + n * χ b n := by
  have hz := den_ne hn
  have he : a.1 + t ^ n * a.1 ≠ 0 := by simpa [add_mul] using mul_ne_zero hz ha
  have hs : (a.2 + t ^ n * (a.2 + n * a.1)) / (a.1 + t ^ n * a.1) =
      a.2 / a.1 + n • (t ^ n / (1 + t ^ n)) := by
    rw [nsmul_eq_mul]
    field_simp
    ring
  simp only [observe, H, shift, Prod.snd_add, Prod.fst_add, zpow_natCast, Int.cast_natCast,
    hs, map_add, map_nsmul, L_frac b hn]
  rw [nsmul_eq_mul]

private theorem observe_abs (b : ℕ → F) (d : ℤ) (a : A) :
    observe b (H d a) = observe b (H d.natAbs a) := by
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · simp
  · rw [Int.natAbs_neg, Int.natAbs_natCast, ← observe_shift b (-(n : ℤ)) (H n a)]
    simp [H, shift_add, shift_shift, add_comm]

/-- The multiplier is one precisely when the index is odd and the first coordinate
of the pair is nonzero, and zero otherwise. -/
@[expose] def gate (d : ℤ) (a : A) : F := by
  classical
  exact if Odd d ∧ a.1 ≠ 0 then 1 else 0

/-- The shift by one and a pair with nonzero first coordinate give multiplier one. -/
theorem gate_one {a : A} (ha : a.1 ≠ 0) : gate 1 a = 1 := by
  simp [gate, ha]

/-- For any integer index and any odd natural multiplier, the change in observation
of the pair plus its shift is the character of the multiplier if the index is odd
and the first coordinate is nonzero, and is zero otherwise. -/
theorem jet (b : ℕ → F) {m : ℕ} (hm : Odd m) (d : ℤ) (a : A) :
    observe b (H (m * d) a) + observe b (H d a) = χ b m * gate d a := by
  by_cases ha : a.1 = 0
  · simp [observe, H, shift, gate, ha]
  by_cases hd : d = 0
  · simp [hd, gate, CharTwo.add_self_eq_zero]
  have hn : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hm' : (m : F) = 1 := by
    rw [CharTwo.natCast_eq_ite, ite_eq_right (Nat.not_even_iff_odd.mpr hm)]
  rw [observe_abs, observe_abs b d, Int.natAbs_mul, Int.natAbs_natCast,
    observe_pos b (mul_ne_zero hm0 hn) a ha, observe_pos b hn a ha,
    χ_mul b hm0 hn, Nat.cast_mul, hm', one_mul, mul_add, add_add_add_comm,
    CharTwo.add_self_eq_zero, zero_add, CharTwo.add_cancel_right]
  by_cases ho : Odd d
  · rw [CharTwo.natCast_eq_ite, ite_eq_right (Nat.not_even_iff_odd.mpr ho.natAbs)]
    simp [gate, ho, ha]
  · have he : Even d.natAbs := by simpa [← Nat.not_odd_iff_even, Int.natAbs_odd] using ho
    simp [CharTwo.natCast_eq_ite, he, gate, ho]

variable {I : Type}

/-- If a bilinear form with the second argument transformed linearly is symmetric
on basis pairs and its basis diagonal is a function times a constant, its diagonal
on any finitely supported vector over the two-element field is the linear extension
of that function times the same constant. -/
theorem diag (B : (I →₀ F) →ₗ[F] (I →₀ F) →ₗ[F] F)
    (T : (I →₀ F) →ₗ[F] (I →₀ F)) (g : I → F) (c : F)
    (hs : ∀ i j, B (Finsupp.single i 1) (T (Finsupp.single j 1)) =
      B (Finsupp.single j 1) (T (Finsupp.single i 1)))
    (hd : ∀ i, B (Finsupp.single i 1) (T (Finsupp.single i 1)) = g i * c) (v : I →₀ F) :
    B v (T v) = Finsupp.linearCombination F g v * c := by
  have symm (a b : I →₀ F) : B a (T b) = B b (T a) := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a a' ha ha' => simp [ha, ha']
    | single i s =>
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add b b' hb hb' => simp [hb, hb']
      | single j t =>
        have e (k : I) (l : F) : Finsupp.single k l = l • Finsupp.single k (1 : F) := by simp
        rw [e i s, e j t]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hs i j]
        ring
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, ha, hb, symm a b,
      map_add, add_mul, add_assoc, ← add_assoc (B b (T a)), CharTwo.add_self_eq_zero, zero_add]
  | single i s =>
    have hs1 : Finsupp.single i s = s • Finsupp.single i (1 : F) := by simp
    have hsq : s * s = s := (by decide +kernel : ∀ x : ZMod 2, x * x = x) s
    rw [Finsupp.linearCombination_single, hs1, map_smul, map_smul, LinearMap.smul_apply,
      map_smul, hd, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsq, mul_assoc]

end GroupLawSeparation
