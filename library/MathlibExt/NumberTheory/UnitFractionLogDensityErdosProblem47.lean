/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Unit fractions in sets with large reciprocal sum (Erdős Problem 47)

Erdős Problem 47: if `δ > 0`, `N` is large in terms of `δ` and `A ⊆ {1, …, N}` has `∑_{a ∈ A} 1/a >
δ log N`, must some `S ⊆ A` have `∑_{n ∈ S} 1/n = 1`?
-/

@[expose] public section

namespace MathlibExt.NumberTheory.UnitFractionLogDensityErdosProblem47Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #47, https://www.erdosproblems.com/47 (status PROVED
(LEAN)) (not read; unverified). UnsolvedMath record UM-30006696 (`EP-47`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0 (not read; unverified).

Sums are real. `S` is a finite subset of `A`; a sum equal to `1` forces `S` nonempty. Compared with
the formal-conjectures statement `ErdosProblems/47.lean` (equivalent; no code imported)
(not read; unverified).
-/

/-- Erdős Problem 47: for every `δ > 0` and all `N` large in terms of `δ`, every
`A ⊆ {1, …, N}` with `∑_{a ∈ A} 1/a > δ log N` has a subset `S` with `∑_{n ∈ S} 1/n = 1`. -/
def logDenseReciprocalSumHasUnitSubsetSum : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    δ * Real.log N < ∑ a ∈ A, (1 : ℝ) / a → ∃ S ⊆ A, ∑ n ∈ S, (1 : ℝ) / n = 1

private noncomputable def mass (S : Finset ℕ) := ∑ n ∈ S, (1 : ℝ) / n

/-- Orthogonality counts subsets whose scaled reciprocal sum is divisible by `L`. -/
private theorem sum_prod_one_add_eq_card (A : Finset ℕ) (L : ℕ) (hL : 0 < L) :
    ∑ h ∈ Finset.range L,
        ∏ n ∈ A, (1 + Complex.exp (2 * Real.pi * Complex.I / L) ^ (h * (L / n))) =
      L * ((A.powerset.filter fun S => L ∣ ∑ n ∈ S, L / n).card : ℂ) := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / L) with hζdef
  have hζ : IsPrimitiveRoot ζ L := Complex.isPrimitiveRoot_exp L hL.ne'
  have hgeom : ∀ k : ℕ, ∑ h ∈ Finset.range L, ζ ^ (h * k) = L * (if L ∣ k then 1 else 0) := by
    intro k
    split_ifs with hk
    · obtain ⟨m, rfl⟩ := hk
      have h1 : ∀ h : ℕ, ζ ^ (h * (L * m)) = 1 := fun h => by
        rw [show h * (L * m) = L * (h * m) by ring, pow_mul, hζ.pow_eq_one, one_pow]
      simp [h1]
    · have hne : ζ ^ k ≠ 1 := fun h1 => hk ((hζ.pow_eq_one_iff_dvd k).1 h1)
      have h0 : ∑ h ∈ Finset.range L, (ζ ^ k) ^ h = 0 := by
        rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
          zero_div]
      simpa [← pow_mul, mul_comm] using h0
  calc ∑ h ∈ Finset.range L, (∏ n ∈ A, (1 + ζ ^ (h * (L / n))))
      = ∑ h ∈ Finset.range L, ∑ S ∈ A.powerset, ζ ^ (h * (∑ n ∈ S, L / n)) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.prod_one_add]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
    _ = ∑ S ∈ A.powerset, ∑ h ∈ Finset.range L, ζ ^ (h * (∑ n ∈ S, L / n)) :=
        Finset.sum_comm
    _ = ∑ S ∈ A.powerset, (L : ℂ) * (if L ∣ ∑ n ∈ S, L / n then 1 else 0) := by
        simp_rw [hgeom]
    _ = L * ((A.powerset.filter fun S => L ∣ ∑ n ∈ S, L / n).card : ℂ) := by
        rw [← Finset.mul_sum, Finset.sum_boole]

private theorem mass_eq_one (S : Finset ℕ) (L : ℕ) (hL : 0 < L)
    (hS : ∀ n ∈ S, 0 < n ∧ n ∣ L) (hlt : mass S < 2) (hne : S.Nonempty)
    (hdvd : L ∣ ∑ n ∈ S, L / n) : mass S = 1 := by
  obtain ⟨c, hc⟩ := hdvd
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hsum : ((∑ n ∈ S, L / n : ℕ) : ℝ) = L * ∑ n ∈ S, (1 : ℝ) / n := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Nat.cast_div (hS n hn).2 (by exact_mod_cast (hS n hn).1.ne')]
    ring
  have he : mass S = (c : ℝ) := by
    rw [hc, Nat.cast_mul] at hsum
    exact mul_left_cancel₀ hLr.ne' hsum.symm
  have hp : 0 < mass S := Finset.sum_pos (fun n hn => by have := (hS n hn).1; positivity) hne
  rw [he] at hp hlt ⊢
  have h1 : 0 < c := by exact_mod_cast hp
  have h2 : c < 2 := by exact_mod_cast hlt
  rw [show c = 1 by omega, Nat.cast_one]

/-- `cos (π t) ≤ 1 - 2 t ^ 2` for `|t| ≤ 1 / 2`. -/
private theorem cos_pi_mul_le (t : ℝ) (ht : |t| ≤ 1 / 2) :
    Real.cos (Real.pi * t) ≤ 1 - 2 * t ^ 2 := by
  have h1 : Real.cos (Real.pi * t) = Real.cos (Real.pi * |t|) := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, mul_neg, Real.cos_neg]
  rw [h1]
  set u := Real.pi * |t| / 2 with hudef
  have hpi := Real.pi_pos
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ Real.pi / 2 := by
    rw [hudef]
    have := abs_nonneg t
    nlinarith
  have hsin : |t| ≤ Real.sin u := by
    have := Real.mul_le_sin hu0 hu1
    calc |t| = 2 / Real.pi * u := by rw [hudef]; field_simp
      _ ≤ _ := this
  have hcos : Real.cos (Real.pi * |t|) = 1 - 2 * Real.sin u ^ 2 := by
    rw [show Real.pi * |t| = 2 * u by rw [hudef]; ring, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hcos]
  have : t ^ 2 ≤ Real.sin u ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) hsin 2
  linarith

/-- `1 + exp (2πix) = 2 cos (πx) exp (πix)`. -/
private theorem one_add_exp_eq (x : ℝ) :
    1 + Complex.exp (2 * Real.pi * Complex.I * x) =
      2 * Complex.cos (Real.pi * x) * Complex.exp (Real.pi * x * Complex.I) := by
  rw [Complex.two_cos, add_mul, ← Complex.exp_add, ← Complex.exp_add]
  have e1 : (Real.pi : ℂ) * x * Complex.I + Real.pi * x * Complex.I =
      2 * Real.pi * Complex.I * x := by ring
  have e2 : -((Real.pi : ℂ) * x) * Complex.I + Real.pi * x * Complex.I = 0 := by ring
  rw [e1, e2, Complex.exp_zero]
  ring

/-- `‖1 + exp (2πix)‖ ≤ 2 exp (-2 (x - round x) ^ 2)`. -/
private theorem norm_one_add_exp_le (x : ℝ) :
    ‖1 + Complex.exp (2 * Real.pi * Complex.I * x)‖ ≤ 2 * Real.exp (-2 * (x - round x) ^ 2) := by
  set t := x - round x with htdef
  have ht : |t| ≤ 1 / 2 := abs_sub_round x
  have hx : Complex.exp (2 * Real.pi * Complex.I * x) =
      Complex.exp (2 * Real.pi * Complex.I * t) := by
    have : (2 * Real.pi * Complex.I * x : ℂ) =
        2 * Real.pi * Complex.I * t + (round x : ℤ) * (2 * Real.pi * Complex.I) := by
      rw [htdef]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hx]
  have hfac : 1 + Complex.exp (2 * Real.pi * Complex.I * t) =
      Complex.exp ((Real.pi * t : ℝ) * Complex.I) * (2 * Complex.cos (Real.pi * t : ℝ)) := by
    rw [one_add_exp_eq t, mul_comm, Complex.ofReal_mul]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_cos, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hpi := Real.pi_pos
  have hc0 : 0 ≤ Real.cos (Real.pi * t) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · have := neg_abs_le t
      nlinarith
    · have := le_abs_self t
      nlinarith
  rw [abs_of_nonneg hc0]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have := cos_pi_mul_le t ht
  have := Real.add_one_le_exp (-2 * t ^ 2)
  nlinarith

/-- With `ζ = exp (2πi / L)`, `L > 0` and `n` a positive divisor of `L`,
`ζ ^ (h * (L / n)) = exp (2πi h / n)`. -/
private theorem zeta_pow_eq (L n h : ℕ) (hL : 0 < L) (hn : 0 < n) (hnL : n ∣ L) :
    Complex.exp (2 * Real.pi * Complex.I / L) ^ (h * (L / n)) =
      Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) / n)) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  rw [Nat.cast_mul, Nat.cast_div hnL (by exact_mod_cast hn.ne')]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp

/-- Minor-arc bound: `‖∏_{n ∈ B} (1 + ζ ^ (h * (L / n)))‖ ≤ 2 ^ |B| exp (-2 ∑_{n ∈ B} ‖h / n‖²)`,
where `‖x‖` is the distance from `x` to the nearest integer. -/
private theorem norm_prod_one_add_le (B : Finset ℕ) (L h : ℕ) (hL : 0 < L)
    (hB : ∀ n ∈ B, 0 < n ∧ n ∣ L) :
    ‖∏ n ∈ B, (1 + Complex.exp (2 * Real.pi * Complex.I / L) ^ (h * (L / n)))‖ ≤
      2 ^ B.card * Real.exp (-2 * ∑ n ∈ B, ((h : ℝ) / n - round ((h : ℝ) / n)) ^ 2) := by
  rw [norm_prod]
  calc ∏ n ∈ B, ‖1 + Complex.exp (2 * Real.pi * Complex.I / L) ^ (h * (L / n))‖
      ≤ ∏ n ∈ B, (2 * Real.exp (-2 * ((h : ℝ) / n - round ((h : ℝ) / n)) ^ 2)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun n hn => ?_
        rw [zeta_pow_eq L n h hL (hB n hn).1 (hB n hn).2]
        exact_mod_cast norm_one_add_exp_le ((h : ℝ) / n)
    _ = 2 ^ B.card * Real.exp (-2 * ∑ n ∈ B, ((h : ℝ) / n - round ((h : ℝ) / n)) ^ 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.mul_sum, Real.exp_sum]

/-- `(∏_{n ∈ B} (1 + exp (2πi k/n))) exp (-2πi k/d) =
2 ^ |B| (∏_{n ∈ B} cos (π k/n)) exp (2πi k (∑_{n ∈ B} 1/n / 2 - 1/d))`. -/
private theorem prod_one_add_exp_mul_exp (B : Finset ℕ) (k d : ℝ) :
    (∏ n ∈ B, (1 + Complex.exp (2 * Real.pi * Complex.I * ((k / n : ℝ) : ℂ)))) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((k / d : ℝ) : ℂ))) =
      2 ^ B.card * ((∏ n ∈ B, Real.cos (Real.pi * (k / n)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((k * ((∑ n ∈ B, (1 : ℝ) / n) / 2 - 1 / d) : ℝ) : ℂ)) := by
  rw [Finset.prod_congr rfl fun (n : ℕ) _ => one_add_exp_eq (k / n), Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, ← Complex.exp_sum, mul_assoc, ← Complex.exp_add]
  have hsum : (∑ n ∈ B, (Real.pi : ℂ) * ((k / n : ℝ) : ℂ) * Complex.I) =
      Real.pi * k * Complex.I * ∑ n ∈ B, ((1 / n : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    ring
  have harg : (Real.pi : ℂ) * k * Complex.I * ∑ n ∈ B, ((1 / n : ℝ) : ℂ) +
      -(2 * Real.pi * Complex.I * ((k / d : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * ((k * ((∑ n ∈ B, (1 : ℝ) / n) / 2 - 1 / d) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsum, harg]
  push_cast
  ring

private theorem central_term_eq (B : Finset ℕ) (L h : ℕ) (k : ℤ) (hL : 0 < L)
    (hB : ∀ n ∈ B, 0 < n ∧ n ∣ L) (hk : (L : ℤ) ∣ (h : ℤ) - k) :
    ∏ n ∈ B, (1 + Complex.exp (2 * Real.pi * Complex.I / L) ^ (h * (L / n))) =
      2 ^ B.card * ((∏ n ∈ B, Real.cos (Real.pi * ((k : ℝ) / n)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * (mass B / 2 - 1) : ℝ) : ℂ)) := by
  obtain ⟨m, hm⟩ := hk
  have hm' : (h : ℂ) = (k : ℂ) + (L : ℂ) * m := by
    have := congrArg (fun z : ℤ => (z : ℂ)) hm
    push_cast at this
    linear_combination this
  have hprod := prod_one_add_exp_mul_exp B k 1
  have hz : Complex.exp (-(2 * Real.pi * Complex.I * (((k : ℝ) / 1 : ℝ) : ℂ))) = 1 := by
    rw [show -(2 * Real.pi * Complex.I * (((k : ℝ) / 1 : ℝ) : ℂ)) =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hz, mul_one, div_one] at hprod
  unfold mass
  rw [← hprod]
  refine Finset.prod_congr rfl fun n hn => ?_
  rw [zeta_pow_eq L n h hL (hB n hn).1 (hB n hn).2]
  congr 1
  obtain ⟨c, hc⟩ := (hB n hn).2
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (hB n hn).1.ne'
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨c * m, ?_⟩
  have hLc : (L : ℂ) = n * c := by exact_mod_cast hc
  push_cast
  rw [hm', hLc]
  field_simp

/-- `Re (2^c P exp (2πi x)) = 2^c P cos (2π x)` for real `P`, `x`. -/
private theorem re_two_pow_mul_exp (c : ℕ) (P x : ℝ) :
    ((2 : ℂ) ^ c * (P : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))).re =
      2 ^ c * P * Real.cos (2 * Real.pi * x) := by
  have h1 : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (2 : ℂ) ^ c * (P : ℂ) = ((2 ^ c * P : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem central_nonneg (B : Finset ℕ) (L h K : ℕ) (k : ℤ) (hL : 0 < L)
    (hB : ∀ n ∈ B, 0 < n ∧ n ∣ L) (hk : (L : ℤ) ∣ (h : ℤ) - k) (hkK : |(k : ℝ)| ≤ K)
    (hK : ∀ n ∈ B, 2 * K ≤ n) (hθ : 8 * ((K : ℝ) * |mass B / 2 - 1|) ≤ 1) :
    0 ≤ (∏ n ∈ B, (1 + Complex.exp (2 * Real.pi * Complex.I / L) ^ (h * (L / n)))).re := by
  rw [central_term_eq B L h k hL hB hk, re_two_pow_mul_exp]
  have hpi := Real.pi_pos
  have hcos (x : ℝ) (hx : |x| ≤ 1 / 2) : 0 ≤ Real.cos (Real.pi * x) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · nlinarith [(abs_le.mp hx).1]
    · nlinarith [(abs_le.mp hx).2]
  refine mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun n hn => hcos _ ?_)) ?_
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (hB n hn).1
    rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    linarith [show 2 * (K : ℝ) ≤ n by exact_mod_cast hK n hn]
  · rw [mul_comm 2 Real.pi, mul_assoc]
    apply hcos
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_right hkK (abs_nonneg (mass B / 2 - 1))]

/- Frequency estimates -/

private noncomputable def energy (B : Finset ℕ) (h : ℕ) : ℝ :=
  ∑ n ∈ B, ((h : ℝ) / n - round ((h : ℝ) / n)) ^ 2

private def nearMultiple (L K h z : ℕ) : Prop :=
  ∃ j : ℕ, h ≤ j + K ∧ j ≤ h + K ∧ L ∣ z * j

private def arcControl (B : Finset ℕ) (L K : ℕ) : Prop :=
  ∀ h ∈ Finset.Ico (K + 1) (L - K), ∃ z : ℕ, 0 < z ∧ nearMultiple L K h z ∧
    Real.log (32 * (2 * K + 1 : ℝ) * (z : ℝ) ^ 2 * (z + 1)) ≤ 2 * energy B h

private theorem nearMultiple_card_le (S : Finset ℕ) (L K z : ℕ) (hz : 0 < z)
    (hS : S ⊆ Finset.Ico (K + 1) (L - K)) (hnear : ∀ h ∈ S, nearMultiple L K h z) :
    S.card ≤ z * (2 * K + 1) := by
  unfold nearMultiple at hnear
  choose! j hj using hnear
  let f (h : ℕ) := (z * j h / L, j h + K - h)
  suffices S.card ≤ ((Finset.range z) ×ˢ (Finset.range (2 * K + 1))).card by
    simpa using this
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro h hh
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp (hS hh)
    have h3 := (hj h hh).2.1
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < L)).mpr
      (Nat.mul_lt_mul_of_pos_left (by omega : j h < L) hz)),
      Finset.mem_range.mpr (by change j h + K - h < 2 * K + 1; omega)⟩
  · intro a ha b hb he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    have hje : j a = j b := by
      apply Nat.mul_left_cancel hz
      rw [← Nat.mul_div_cancel' (hj a ha).2.2, ← Nat.mul_div_cancel' (hj b hb).2.2, he₁]
    have ha' := (hj a ha).1
    have hb' := (hj b hb).1
    omega

private theorem arcControl_sum_le (B : Finset ℕ) (L K : ℕ) (ha : arcControl B L K) :
    ∑ h ∈ Finset.Ico (K + 1) (L - K), Real.exp (-2 * energy B h) ≤ 1 / 32 := by
  unfold arcControl at ha
  choose! z hz using ha
  set I := Finset.Ico (K + 1) (L - K)
  let m := I.sup z + 1
  have hm : 1 ≤ m := by unfold m; omega
  have hmaps : ∀ h ∈ I, z h ∈ Finset.Ico 1 m := fun h hh =>
    Finset.mem_Ico.mpr ⟨(hz h hh).1, Nat.lt_succ_of_le (Finset.le_sup hh)⟩
  let f (t : ℕ) : ℝ := -(1 / t) / 32
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ t ∈ Finset.Ico 1 m, (f (t + 1) - f t) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht0 : 0 < t := (Finset.mem_Ico.mp ht).1
      let S := I.filter fun h => z h = t
      have hnear : ∀ h ∈ S, nearMultiple L K h t := by
        intro h hh
        obtain ⟨hi, rfl⟩ := Finset.mem_filter.mp hh
        exact (hz h hi).2.1
      have hcard := nearMultiple_card_le S L K t ht0 (Finset.filter_subset _ _) hnear
      let D := 32 * (2 * K + 1 : ℝ) * (t : ℝ) ^ 2 * (t + 1)
      have hD : 0 < D := by unfold D; positivity
      have hterm : ∀ h ∈ S, Real.exp (-2 * energy B h) ≤ 1 / D := by
        intro h hh
        obtain ⟨hi, hzt⟩ := Finset.mem_filter.mp hh
        have hlog := (hz h hi).2.2
        rw [hzt] at hlog
        rw [neg_mul, Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le hD ((Real.log_le_iff_le_exp hD).mp hlog)
      refine le_trans (Finset.sum_le_card_nsmul S _ _ hterm) ?_
      rw [nsmul_eq_mul]
      calc
        _ ≤ ((t * (2 * K + 1) : ℕ) : ℝ) * (1 / D) := by gcongr
        _ = _ := by
          unfold f D
          push_cast
          field_simp
          ring
    _ ≤ 1 / 32 := by
      rw [Finset.sum_Ico_sub f hm]
      unfold f
      push_cast
      linarith [show 0 ≤ (1 : ℝ) / m by positivity]

private theorem character_sum_gt (B : Finset ℕ) (L K : ℕ) (hL : 0 < L)
    (hB : ∀ n ∈ B, 0 < n ∧ n ∣ L) (hK : ∀ n ∈ B, 2 * K ≤ n)
    (hθ : 8 * ((K : ℝ) * |mass B / 2 - 1|) ≤ 1) (ha : arcControl B L K)
    (hsize : (L : ℝ) ≤ 2 ^ B.card / 8) :
    (L : ℝ) < (∑ h ∈ Finset.range L,
      ∏ n ∈ B, (1 + Complex.exp (2 * Real.pi * Complex.I / L) ^ (h * (L / n)))).re := by
  let T (h : ℕ) := ∏ n ∈ B, (1 + Complex.exp (2 * Real.pi * Complex.I / L) ^ (h * (L / n)))
  let M := Finset.Ico (K + 1) (L - K)
  let U := (Finset.range L).erase 0
  have hMU : M ⊆ U := by
    intro h hh
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hh
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hcen : 0 ≤ ∑ h ∈ U \ M, (T h).re := by
    refine Finset.sum_nonneg fun h hh => ?_
    obtain ⟨hu, hm⟩ := Finset.mem_sdiff.mp hh
    have hl := Finset.mem_range.mp (Finset.mem_erase.mp hu).2
    rw [Finset.mem_Ico] at hm
    by_cases hk : h ≤ K
    · apply central_nonneg B L h K h hL hB (by simp) _ hK hθ
      simpa using hk
    · apply central_nonneg B L h K ((h : ℤ) - L) hL hB (by simp) _ hK hθ
      push_cast
      rw [abs_le]
      exact_mod_cast (show -(K : ℤ) ≤ (h : ℤ) - L ∧ (h : ℤ) - L ≤ K by omega)
  have hminor : -(2 ^ B.card * (1 / 32 : ℝ)) ≤ ∑ h ∈ M, (T h).re := by
    have hm := mul_le_mul_of_nonneg_left (arcControl_sum_le B L K ha)
      (by positivity : (0 : ℝ) ≤ 2 ^ B.card)
    refine le_trans (neg_le_neg hm) ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun h _ => ?_
    have ht : ‖T h‖ ≤ 2 ^ B.card * Real.exp (-2 * energy B h) :=
      norm_prod_one_add_le B L h hL hB
    linarith [Complex.abs_re_le_norm (T h), neg_abs_le (T h).re]
  have h0 : (T 0).re = 2 ^ B.card := by
    have he : (2 : ℂ) ^ B.card = ((2 ^ B.card : ℝ) : ℂ) := by push_cast; rfl
    simp only [T, zero_mul, pow_zero, one_add_one_eq_two, Finset.prod_const, he, Complex.ofReal_re]
  change (L : ℝ) < (∑ h ∈ Finset.range L, T h).re
  rw [Complex.re_sum, ← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hL), h0,
    ← Finset.sum_sdiff hMU]
  linarith [show (0 : ℝ) < 2 ^ B.card by positivity]

/- Divisor fibres and their concentration in short intervals -/

private def covered (h K n : ℕ) : Prop :=
  ∃ j : ℕ, h ≤ j + K ∧ j ≤ h + K ∧ n ∣ j

private theorem energy_of_misses (B M : Finset ℕ) (R K h : ℕ) (hM : M ⊆ B)
    (hB : ∀ n ∈ M, 0 < n ∧ n ≤ R ∧ ¬covered h K n) :
    (M.card : ℝ) * ((K : ℝ) / R) ^ 2 ≤ energy B h := by
  unfold energy
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine le_trans (Finset.sum_le_sum ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hM fun _ _ _ => sq_nonneg _)
  intro n hn
  obtain ⟨hn0, hnR, hmiss⟩ := hB n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnR' : (n : ℝ) ≤ R := by exact_mod_cast hnR
  let r := round ((h : ℝ) / n)
  have hr : 0 ≤ r := by
    by_contra! hneg
    have hr' : (r : ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
    have hdist : |(h : ℝ) / n - r| ≤ 1 / 2 := abs_sub_round _
    linarith [(abs_le.mp hdist).2, show 0 ≤ (h : ℝ) / n by positivity]
  have hdist : (K : ℝ) / R ≤ |(h : ℝ) / n - r| := by
    apply le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg K) hn' hnR')
    rw [show (h : ℝ) / n - r = (h - (r : ℝ) * n) / n by field_simp,
      abs_div, abs_of_pos hn', div_le_div_iff_of_pos_right hn']
    by_contra! hlt
    apply hmiss
    refine ⟨r.toNat * n, ?_, ?_, dvd_mul_left _ _⟩ <;>
      have hrn : (r.toNat : ℝ) = r := by exact_mod_cast Int.toNat_of_nonneg hr
    · have h1 := (abs_lt.mp hlt).2
      have : (h : ℝ) ≤ r.toNat * (n : ℝ) + K := by
        rw [hrn]; linarith
      exact_mod_cast this
    · have h1 := (abs_lt.mp hlt).1
      have : (r.toNat : ℝ) * n ≤ h + (K : ℝ) := by
        rw [hrn]; linarith
      exact_mod_cast this
  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hdist 2

private def fibre (F : ℕ → Finset ℕ) (S : Finset ℕ) (q : ℕ) := S.filter fun n => q ∈ F n

private theorem incidence_bound (F : ℕ → Finset ℕ) (M E : Finset ℕ) (D c : ℕ)
    (hD : 0 < D) (hF : ∀ n ∈ M, (F n).card ≤ D)
    (he : ∀ q ∈ E, c * D ≤ (fibre F M q).card) : E.card * c ≤ M.card := by
  apply Nat.le_of_mul_le_mul_right _ hD
  calc
    _ = ∑ _q ∈ E, c * D := by simp [mul_assoc]
    _ ≤ ∑ q ∈ E, (fibre F M q).card := Finset.sum_le_sum he
    _ = ∑ n ∈ M, (E.filter fun q => q ∈ F n).card := by
      exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E) (t := M)
        (fun q n => q ∈ F n)
    _ ≤ ∑ _n ∈ M, D := Finset.sum_le_sum fun n hn =>
      (Finset.card_le_card (show (E.filter fun q => q ∈ F n) ⊆ F n from
        fun q hq => (Finset.mem_filter.mp hq).2)).trans (hF n hn)
    _ = _ := by simp

private theorem log_cost_le (E : Finset ℕ) (K R : ℕ) (he : E.Nonempty)
    (hE : ∀ q ∈ E, 0 < q ∧ q ≤ R) :
    Real.log (32 * (2 * K + 1 : ℝ) * ((∏ q ∈ E, q : ℕ) : ℝ) ^ 2 *
      (((∏ q ∈ E, q : ℕ) : ℝ) + 1)) ≤ E.card * Real.log (64 * (2 * K + 1 : ℝ) * (R : ℝ) ^ 3) := by
  set z := ∏ q ∈ E, q
  have hz0 : 0 < z := Finset.prod_pos fun q hq => (hE q hq).1
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast hz0
  have hzR : (z : ℝ) ≤ (R : ℝ) ^ E.card := by
    exact_mod_cast Finset.prod_le_pow_card E id R (fun q hq => (hE q hq).2)
  let W := 64 * (2 * K + 1 : ℝ)
  have hW : 1 ≤ W := by unfold W; linarith [Nat.cast_nonneg (α := ℝ) K]
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  calc
    _ ≤ 32 * (2 * K + 1 : ℝ) * (z : ℝ) ^ 2 * (2 * z) := by gcongr; linarith
    _ = W * (z : ℝ) ^ 3 := by unfold W; ring
    _ ≤ W ^ E.card * ((R : ℝ) ^ E.card) ^ 3 := by
      gcongr
      exact le_self_pow₀ hW (Finset.card_pos.mpr he).ne'
    _ = _ := by rw [← pow_mul, mul_comm E.card, pow_mul, ← mul_pow]

private def concentrated (A : Finset ℕ) (F : ℕ → Finset ℕ) (T : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ h : ℕ, K < h → ∃ j : ℕ, h ≤ j + K ∧ j ≤ h + K ∧ ∀ q ∈ A.biUnion F, ¬q ∣ j →
    ∀ S ⊆ fibre F A q, (∀ n ∈ S, covered h K n) → S.card ≤ T q

private theorem arcControl_of_concentrated (A B : Finset ℕ) (F : ℕ → Finset ℕ) (T : ℕ → ℕ)
    (K R D c : ℕ) (hBA : B ⊆ A) (hD : 0 < D) (hB : ∀ n ∈ B, 0 < n ∧ n ≤ R ∧ (F n).card ≤ D)
    (hQ : ∀ q ∈ B.biUnion F, 0 < q ∧ q ≤ R ∧ T q + c * D ≤ (fibre F B q).card)
    (hcost : Real.log (64 * (2 * K + 1 : ℝ) * (R : ℝ) ^ 3) ≤ 2 * c * ((K : ℝ) / R) ^ 2)
    (hconc : concentrated A F T K) : arcControl B ((B.biUnion F).lcm id) K := by
  classical
  set Q := B.biUnion F
  set L := Q.lcm id
  intro h hh
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hh
  obtain ⟨j, hj₁, hj₂, hj⟩ := hconc h h1
  let E := Q.filter fun q => ¬q ∣ j
  let M := B.filter fun n => ¬covered h K n
  have hE : E.Nonempty := by
    by_contra hnone
    have hLj : L ∣ j := Finset.lcm_dvd fun q hq => by
      by_contra hqj
      exact hnone ⟨q, Finset.mem_filter.mpr ⟨hq, hqj⟩⟩
    have := Nat.le_of_dvd (by omega : 0 < j) hLj
    omega
  have hE' : ∀ q ∈ E, 0 < q ∧ q ≤ R := fun q hq =>
    have h := hQ q (Finset.mem_filter.mp hq).1
    ⟨h.1, h.2.1⟩
  refine ⟨∏ q ∈ E, q, Finset.prod_pos fun q hq => (hE' q hq).1, ⟨j, hj₁, hj₂, ?_⟩, ?_⟩
  · apply Finset.lcm_dvd
    intro q hq
    by_cases hd : q ∣ j
    · exact dvd_mul_of_dvd_right hd _
    · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hq, hd⟩)) _
  have hm : E.card * c ≤ M.card := by
    refine incidence_bound F M E D c hD (fun n hn => (hB n (Finset.mem_filter.mp hn).1).2.2) ?_
    intro q hq
    obtain ⟨hqQ, hqj⟩ := Finset.mem_filter.mp hq
    have hqA : q ∈ A.biUnion F := by
      obtain ⟨n, hn, hqn⟩ := Finset.mem_biUnion.mp hqQ
      exact Finset.mem_biUnion.mpr ⟨n, hBA hn, hqn⟩
    have hc := hj q hqA hqj ((fibre F B q).filter (covered h K)) (fun n hn => by
      obtain ⟨hnB, hqn⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_filter.mpr ⟨hBA hnB, hqn⟩) (fun n hn => (Finset.mem_filter.mp hn).2)
    have heq : fibre F M q = (fibre F B q).filter fun n => ¬covered h K n := by
      ext n
      simp only [M, fibre, Finset.mem_filter, and_assoc, and_comm, and_left_comm]
    rw [heq]
    have := Finset.card_filter_add_card_filter_not (s := fibre F B q) (covered h K)
    have := (hQ q hqQ).2.2
    omega
  have he := energy_of_misses B M R K h (Finset.filter_subset _ _) fun n hn => by
    obtain ⟨hnB, hn'⟩ := Finset.mem_filter.mp hn
    exact ⟨(hB n hnB).1, (hB n hnB).2.1, hn'⟩
  refine le_trans (log_cost_le E K R hE hE') ?_
  have hm' : (E.card : ℝ) * c ≤ M.card := by exact_mod_cast hm
  nlinarith only [he, mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) E.card),
    mul_le_mul_of_nonneg_right hm' (sq_nonneg ((K : ℝ) / R))]

private theorem mass_mul_le_card {X : ℕ} {S : Finset ℕ} (hX : 0 < X) (hS : ∀ n ∈ S, X ≤ n) :
    mass S * X ≤ S.card := by
  unfold mass
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _n ∈ S, (1 : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hx : (X : ℝ) ≤ n := by exact_mod_cast hS n hn
      have hn' : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hx
      rw [one_div, inv_mul_le_iff₀ hn', mul_one]
      exact hx
    _ = _ := by simp

private theorem prune_fibres (A : Finset ℕ) (F : ℕ → Finset ℕ) (W : ℕ → ℕ) (X : ℕ)
    (hX : 0 < X) (hA : ∀ n ∈ A, X ≤ n) (hma : 3 ≤ mass A)
    (hbudget : ∑ q ∈ A.biUnion F, W q ≤ X) :
    ∃ S ⊆ A, 2 ≤ mass S ∧ ∀ q ∈ S.biUnion F, W q ≤ (fibre F S q).card := by
  let Good (S : Finset ℕ) := 2 * (X : ℝ) + ((∑ q ∈ S.biUnion F, W q : ℕ) : ℝ) ≤ mass S * X
  have hX' : (0 : ℝ) < X := by positivity
  have hg : Good A := by
    unfold Good
    have hb : ((∑ q ∈ A.biUnion F, W q : ℕ) : ℝ) ≤ X := by exact_mod_cast hbudget
    nlinarith
  obtain ⟨S, hS, hmin⟩ := (A.powerset.filter Good).exists_min_image Finset.card
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, hg⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  obtain ⟨hSA, hmass⟩ := hS
  unfold Good at hmass
  refine ⟨S, hSA, ?_, fun q hq => ?_⟩
  · apply le_of_mul_le_mul_right _ hX'
    exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hmass
  by_contra! hlt
  set U := fibre F S q
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hsub : (S \ U).biUnion F ⊆ (S.biUnion F).erase q := by
    intro p hp
    obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hnS, hnu⟩ := Finset.mem_sdiff.mp hn
    exact Finset.mem_erase.mpr ⟨fun he => hnu (Finset.mem_filter.mpr ⟨hnS, he ▸ hpn⟩),
      Finset.mem_biUnion.mpr ⟨n, hnS, hpn⟩⟩
  have hsum : (∑ p ∈ (S \ U).biUnion F, W p) + U.card ≤ ∑ p ∈ S.biUnion F, W p := by
    exact (Nat.add_le_add (Finset.sum_le_sum_of_subset hsub) hlt.le).trans
      (Finset.sum_erase_add _ W hq).le
  have hsum' := Nat.cast_le (α := ℝ) |>.mpr hsum
  rw [Nat.cast_add] at hsum'
  have hmu := mass_mul_le_card hX (S := U) fun n hn => hA n (hSA (hUS hn))
  have hsplit : mass (S \ U) + mass U = mass S := Finset.sum_sdiff hUS
  have hg' : Good (S \ U) := by
    unfold Good
    linarith only [hmass, hmu, hsum', congrArg (fun x : ℝ => x * X) hsplit]
  have hle := hmin (S \ U) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hSA), hg'⟩)
  obtain ⟨n, hn, hqn⟩ := Finset.mem_biUnion.mp hq
  exact (Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr
    ⟨n, hn, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨hn, hqn⟩)⟩)).not_ge hle

private theorem trim_fibres (A : Finset ℕ) (F : ℕ → Finset ℕ) (W : ℕ → ℕ) (X : ℕ)
    (hX : 0 < X) (hA : ∀ n ∈ A, X ≤ n) (hma : 3 ≤ mass A)
    (hbudget : ∑ q ∈ A.biUnion F, W q ≤ X) :
    ∃ B ⊆ A, 2 - 1 / (X : ℝ) ≤ mass B ∧ mass B < 2 ∧
      ∀ q ∈ B.biUnion F, W q ≤ (fibre F B q).card := by
  classical
  obtain ⟨S, hSA, hs, hfs⟩ := prune_fibres A F W X hX hA hma hbudget
  let Good (B : Finset ℕ) := 2 - 1 / (X : ℝ) ≤ mass B ∧
    ∀ q ∈ B.biUnion F, W q ≤ (fibre F B q).card
  have hs' : Good S := ⟨(sub_le_self _ (by positivity)).trans hs, hfs⟩
  obtain ⟨B, hB, hmin⟩ := (A.powerset.filter Good).exists_min_image Finset.card
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSA, hs'⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hB
  obtain ⟨hBA, hm, hf⟩ := hB
  refine ⟨B, hBA, hm, ?_, hf⟩
  by_contra! hb
  let P := (B.biUnion F).filter fun q => (fibre F B q).card = W q
  let U := P.biUnion (fibre F B)
  have hu : U.card ≤ X := by
    calc
      U.card ≤ ∑ q ∈ P, (fibre F B q).card := Finset.card_biUnion_le
      _ = ∑ q ∈ P, W q := Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp hq).2
      _ ≤ _ := (Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans
        (Finset.biUnion_subset_biUnion_of_subset_left F hBA))).trans hbudget
  have hXB : X < B.card := by
    have hu' := mass_mul_le_card hX (S := B) fun n hn => hA n (hBA hn)
    have : (X : ℝ) < B.card := by nlinarith [show (0 : ℝ) < X by positivity]
    exact_mod_cast this
  obtain ⟨n, hn, hnu⟩ := Finset.exists_mem_notMem_of_card_lt_card (hu.trans_lt hXB)
  refine (Finset.card_lt_card (Finset.erase_ssubset hn)).not_ge (hmin (B.erase n)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hBA), ?_⟩))
  constructor
  · have hsum : mass (B.erase n) + 1 / n = mass B := B.sum_erase_add (fun i => (1 : ℝ) / i) hn
    have hxn : (X : ℝ) ≤ n := by exact_mod_cast hA n (hBA hn)
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < X) hxn]
  · intro q hq
    have hqB := Finset.biUnion_subset_biUnion_of_subset_left F (Finset.erase_subset n B) hq
    have hqcard := hf q hqB
    rw [show fibre F (B.erase n) q = (fibre F B q).erase n by exact Finset.filter_erase _ _ _]
    by_cases hnf : n ∈ fibre F B q
    · have hne : (fibre F B q).card ≠ W q := fun he =>
        hnu (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqB, he⟩, hnf⟩)
      rw [Finset.card_erase_of_mem hnf]
      omega
    · rwa [Finset.erase_eq_of_notMem hnf]

private theorem lcm_small (Q : Finset ℕ) (R c m : ℕ) (hQ : Q.Nonempty)
    (hQr : ∀ q ∈ Q, 0 < q ∧ q ≤ R) (hc : 8 * R ≤ 2 ^ c) (hm : Q.card * c ≤ m) :
    ((Q.lcm id : ℕ) : ℝ) ≤ 2 ^ m / 8 := by
  have hpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq => (hQr q hq).1
  have hle : Q.lcm id ≤ ∏ q ∈ Q, q := Nat.le_of_dvd hpos
    (Finset.lcm_dvd fun q hq => Finset.dvd_prod_of_mem id hq)
  rw [le_div_iff₀ (by norm_num), mul_comm]
  suffices 8 * Q.lcm id ≤ 2 ^ m by exact_mod_cast this
  calc
    _ ≤ 8 ^ Q.card * R ^ Q.card := Nat.mul_le_mul
      (le_self_pow₀ (by decide) (Finset.card_pos.mpr hQ).ne')
      (hle.trans (Finset.prod_le_pow_card Q id R (fun q hq => (hQr q hq).2)))
    _ = (8 * R) ^ Q.card := (mul_pow _ _ _).symm
    _ ≤ (2 ^ c) ^ Q.card := Nat.pow_le_pow_left hc _
    _ ≤ 2 ^ m := by rw [← pow_mul, mul_comm c]; exact Nat.pow_le_pow_right (by decide) hm

/- Harmonic sums of divisors -/

open scoped ArithmeticFunction

private theorem mass_nonneg (S : Finset ℕ) : 0 ≤ mass S :=
  Finset.sum_nonneg fun n _ => by positivity

private theorem mass_le_log (S : Finset ℕ) (x : ℝ) (hx : 1 ≤ x)
    (hS : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ x) : mass S ≤ 1 + Real.log x := by
  have hs : S ⊆ Finset.Icc 1 ⌊x⌋₊ := fun n hn =>
    Finset.mem_Icc.mpr ⟨(hS n hn).1, Nat.le_floor (hS n hn).2⟩
  have h := harmonic_floor_le_one_add_log x hx
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simp only [Rat.cast_inv, Rat.cast_natCast] at h
  unfold mass
  simp only [one_div]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) h

private theorem divisor_pos {d n : ℕ} (h : d ∈ n.divisors) : 0 < d :=
  Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h).1 (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2)

private theorem divisor_pairs_le (S U V : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ a b, 0 ≤ f a b)
    (hp : ∀ n ∈ S, ∀ a ∈ n.divisors, a ∈ U ∧ n / a ∈ V) :
    ∑ n ∈ S, ∑ a ∈ n.divisors, f a (n / a) ≤ ∑ a ∈ U, ∑ b ∈ V, f a b := by
  let g (p : (n : ℕ) × ℕ) := (p.2, p.1 / p.2)
  have key (p : (n : ℕ) × ℕ) (hp : p ∈ S.sigma Nat.divisors) : (g p).1 * (g p).2 = p.1 :=
    Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).2).1
  rw [Finset.sum_sigma' S Nat.divisors (fun n a => f a (n / a)),
    ← Finset.sum_product U V (fun p => f p.1 p.2)]
  refine Finset.sum_le_sum_of_injOn g ?_ ?_ (fun _ _ => le_rfl) (fun p _ _ => hf _ _)
  · intro p hp q hq he
    have h1 := (key p hp).symm.trans ((congrArg (fun z : ℕ × ℕ => z.1 * z.2) he).trans (key q hq))
    have h2 : p.2 = q.2 := congrArg Prod.fst he
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro p hp'
    obtain ⟨⟨n, a⟩, hna, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨hn, ha⟩ := Finset.mem_sigma.mp hna
    exact Finset.mem_product.mpr (hp n hn a ha)

private def smallDivs (j R : ℕ) := j.divisors.filter (· ≤ R)

private theorem mass_product_le (j k R : ℕ) (hR : 0 < R) :
    mass (smallDivs j R) * mass (smallDivs k R) ≤
      mass (Nat.gcd j k).divisors * (1 + Real.log ((R : ℝ) ^ 2)) := by
  let S := (smallDivs j R) ×ˢ (smallDivs k R)
  let g (p : ℕ × ℕ) := Nat.gcd (j / p.1) p.2
  let e (p : ℕ × ℕ) := (g p, p.1 * (p.2 / g p))
  have hg (p : ℕ × ℕ) (hp : p ∈ S) : 0 < g p ∧ g p ∣ p.2 ∧ p.1 * g p = j.gcd (p.1 * p.2) := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    have hd := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
    have hgb : g p ∣ p.2 := Nat.gcd_dvd_right _ _
    refine ⟨Nat.pos_of_dvd_of_pos hgb (divisor_pos (Finset.mem_filter.mp hb).1), hgb, ?_⟩
    rw [show g p = (j / p.1).gcd p.2 by rfl, ← Nat.gcd_mul_left, Nat.mul_div_cancel' hd]
  have he (p : ℕ × ℕ) (hp : p ∈ S) : (e p).1 * (e p).2 = p.1 * p.2 := by
    change g p * (p.1 * (p.2 / g p)) = _
    rw [mul_left_comm, Nat.mul_div_cancel' (hg p hp).2.1]
  have hm (U V : Finset ℕ) : mass U * mass V = ∑ p ∈ U ×ˢ V, (1 : ℝ) / ↑(p.1 * p.2) := by
    unfold mass
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast; ring
  let I := Finset.Icc 1 (R ^ 2)
  have hi : mass I ≤ 1 + Real.log ((R : ℝ) ^ 2) := by
    apply mass_le_log I _ (one_le_pow₀ (by exact_mod_cast hR))
    intro n hn
    exact ⟨(Finset.mem_Icc.mp hn).1, by exact_mod_cast (Finset.mem_Icc.mp hn).2⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (mass_nonneg _))
  rw [hm, hm]
  refine Finset.sum_le_sum_of_injOn e ?_ ?_ (fun p hp => by rw [he p hp])
    (fun _ _ _ => by positivity)
  · intro p hp q hq heq
    have hprod := (he p hp).symm.trans ((congrArg (fun z : ℕ × ℕ => z.1 * z.2) heq).trans (he q hq))
    have hgcd : g p = g q := congrArg Prod.fst heq
    have hfirst : p.1 = q.1 := by
      apply Nat.eq_of_mul_eq_mul_right (hg q hq).1
      rw [← hgcd, (hg p hp).2.2, hprod, hgcd, (hg q hq).2.2]
    refine Prod.ext hfirst ?_
    rw [hfirst] at hprod
    exact Nat.mul_left_cancel
      (divisor_pos (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).1) hprod
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hu, huR⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨hv, hvR⟩ := Finset.mem_filter.mp ha₂
    have hu0 := divisor_pos hu
    have hv0 := divisor_pos hv
    have hgj : g a ∣ j :=
      (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hu).1)
    have hgk : g a ∣ k := (hg a ha).2.1.trans (Nat.mem_divisors.mp hv).1
    refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hgj hgk, ?_⟩,
      Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) (Nat.pos_of_ne_zero
        (Nat.mem_divisors.mp hu).2)).ne'
    · exact Nat.mul_pos hu0 (Nat.div_pos (Nat.le_of_dvd hv0 (hg a ha).2.1) (hg a ha).1)
    · rw [sq]
      exact Nat.mul_le_mul huR ((Nat.div_le_self _ _).trans hvR)

private noncomputable def divisorScale (R : ℕ) : ℝ := (1 + Real.log (Real.log R)) ^ 2 + 1

private theorem mangoldt_divisor_bound (g R : ℕ) (hg : 0 < g) (hgR : g ≤ R)
    (hR : 1 ≤ Real.log R) : ∑ d ∈ g.divisors, Λ d / d ≤ divisorScale R := by
  set t := Real.log R
  have ht : 0 < t := zero_lt_one.trans_le hR
  have hlog := Real.log_nonneg hR
  set S := g.divisors.filter fun d : ℕ => (d : ℝ) ≤ t
  have hm : mass S ≤ 1 + Real.log t := mass_le_log S t hR fun d hd =>
    ⟨divisor_pos (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩
  have hlg : Real.log g ≤ t := Real.log_le_log (by positivity) (by exact_mod_cast hgR)
  calc
    _ ≤ ∑ d ∈ g.divisors, ((if (d : ℝ) ≤ t then Real.log t * (1 / d) else 0) + Λ d / t) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd0 : (0 : ℝ) < d := by exact_mod_cast divisor_pos hd
      have hpos : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      split_ifs with h
      · rw [← mul_div_assoc, mul_one]
        exact (div_le_div_of_nonneg_right
          (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hd0 h)) hd0.le).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [zero_add]
        exact div_le_div_of_nonneg_left hpos ht (not_le.mp h).le
    _ = Real.log t * mass S + Real.log g / t := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_div,
        ArithmeticFunction.vonMangoldt_sum]
      rfl
    _ ≤ _ := by
      unfold divisorScale
      nlinarith [div_le_one_of_le₀ hlg ht.le, mul_le_mul_of_nonneg_left hm hlog]

private theorem mass_divisors_le (g R : ℕ) (hg : 0 < g) (hgR : g ≤ R) (hR : 1 ≤ Real.log R) :
    mass g.divisors ≤ 2 * (1 + 2 * divisorScale R) := by
  let t := divisorScale R
  have ht : 0 < t := by unfold t divisorScale; positivity
  have hmul : ∑ n ∈ g.divisors, Real.log n / n ≤ t * mass g.divisors := by
    let f (a b : ℕ) := Λ a / a * (1 / (b : ℝ))
    have hsum := divisor_pairs_le g.divisors g.divisors g.divisors f (fun a b => by
      unfold f
      have : 0 ≤ Λ a := ArithmeticFunction.vonMangoldt_nonneg
      positivity) (fun n hn a ha => by
        have hng := (Nat.mem_divisors.mp hn).1
        have han := (Nat.mem_divisors.mp ha).1
        exact ⟨Nat.mem_divisors.mpr ⟨han.trans hng, hg.ne'⟩,
          Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd han).trans hng, hg.ne'⟩⟩)
    calc
      _ = ∑ n ∈ g.divisors, ∑ a ∈ n.divisors, f a (n / a) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [← ArithmeticFunction.vonMangoldt_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha0 : (0 : ℝ) < a := by exact_mod_cast divisor_pos ha
        unfold f
        rw [Nat.cast_div (Nat.mem_divisors.mp ha).1 ha0.ne']
        field_simp
      _ ≤ _ := hsum
      _ = (∑ a ∈ g.divisors, Λ a / a) * mass g.divisors := by
        unfold mass f
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mangoldt_divisor_bound g R hg hgR hR) (mass_nonneg _)
  let S := g.divisors.filter fun n : ℕ => (n : ℝ) ≤ Real.exp (2 * t)
  have hs : mass S ≤ 1 + 2 * t := by
    have h := mass_le_log S (Real.exp (2 * t)) (Real.one_le_exp (by positivity)) fun n hn =>
      ⟨divisor_pos (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩
    rwa [Real.log_exp] at h
  have hbd : 2 * t * mass g.divisors ≤ 2 * t * mass S + ∑ n ∈ g.divisors, Real.log n / n := by
    unfold S mass
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast divisor_pos hn
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast divisor_pos hn)
    split_ifs with h
    · exact le_add_of_nonneg_right (by positivity)
    · rw [mul_zero, zero_add, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right ((Real.lt_log_iff_exp_lt hn0).mpr (not_le.mp h)).le hn0.le
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [hmul, hbd, mul_le_mul_of_nonneg_left hs ht.le]

private theorem divisor_count_bound (S : Finset ℕ) (j R : ℕ) (Y U : ℝ) (hU : 0 ≤ U)
    (hS : ∀ b ∈ S, b ∈ smallDivs j R ∧ Y ≤ Real.log b ∧ (b : ℝ) ≤ U) :
    S.card * Y ≤ 8 * U * mass (smallDivs j R) := by
  let f (d a : ℕ) := if (d : ℝ) ≤ U / a then Λ d else 0
  have hf (d a : ℕ) : 0 ≤ f d a := by
    unfold f
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  have hpair : ∀ b ∈ S, ∀ d ∈ b.divisors, d ∈ Finset.Icc 0 R ∧ b / d ∈ smallDivs j R := by
    intro b hb d hd
    obtain ⟨hbj, hbR⟩ := Finset.mem_filter.mp (hS b hb).1
    have hdb := (Nat.mem_divisors.mp hd).1
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_of_dvd (divisor_pos hbj) hdb).trans hbR⟩,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hdb).trans
        (Nat.mem_divisors.mp hbj).1, (Nat.mem_divisors.mp hbj).2⟩, (Nat.div_le_self _ _).trans hbR⟩⟩
  calc
    _ = ∑ _b ∈ S, Y := by simp
    _ ≤ ∑ b ∈ S, ∑ d ∈ b.divisors, f d (b / d) := by
      refine Finset.sum_le_sum fun b hb => ?_
      refine (hS b hb).2.1.trans ?_
      rw [← ArithmeticFunction.vonMangoldt_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have ha := divisor_pos (Finset.mem_filter.mp (hpair b hb d hd).2).1
      have he : (d : ℝ) * ((b / d : ℕ) : ℝ) = b := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      have hda : (d : ℝ) ≤ U / ((b / d : ℕ) : ℝ) :=
        (le_div_iff₀ (by positivity)).mpr (he.le.trans (hS b hb).2.2)
      simp only [f, ite_eq_left hda, le_refl]
    _ ≤ _ := divisor_pairs_le S _ _ f hf hpair
    _ ≤ _ := by
      rw [Finset.sum_comm]
      unfold mass
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha0 := divisor_pos (Finset.mem_filter.mp ha).1
      have hpsi := Chebyshev.psi_le_const_mul_self (show 0 ≤ U / a by positivity)
      rw [Chebyshev.psi_eq_sum_Icc] at hpsi
      unfold f
      rw [← Finset.sum_filter]
      have hsub : (Finset.Icc 0 R).filter (fun d : ℕ => (d : ℝ) ≤ U / a) ⊆
          Finset.Icc 0 ⌊U / a⌋₊ := fun d hd =>
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor (Finset.mem_filter.mp hd).2⟩
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (hpsi.trans ?_)
      have h4 : Real.log 4 + 4 ≤ 8 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      refine (mul_le_mul_of_nonneg_right h4 (show 0 ≤ U / a by positivity)).trans ?_
      exact le_of_eq (by ring)

private theorem heavy_divisors_unique (j k R : ℕ) (H : ℝ) (hR : 0 < R)
    (hlog : 1 ≤ Real.log R) (hj : 0 < j) (hjk : j ≤ k + R) (hkj : k ≤ j + R)
    (hbound : 2 * (1 + 2 * divisorScale R) * (1 + Real.log ((R : ℝ) ^ 2)) ≤ H ^ 2)
    (hH : 0 ≤ H) (hjH : H < mass (smallDivs j R)) (hkH : H < mass (smallDivs k R)) : j = k := by
  by_contra hne
  have hg : 0 < Nat.gcd j k := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left j k) hj
  have hgR : Nat.gcd j k ≤ R := by
    have h1 := Nat.gcd_dvd_left j k
    have h2 := Nat.gcd_dvd_right j k
    rcases lt_or_gt_of_ne hne with h | h
    · exact (Nat.le_of_dvd (by omega : 0 < k - j) (Nat.dvd_sub h2 h1)).trans (by omega)
    · exact (Nat.le_of_dvd (by omega : 0 < j - k) (Nat.dvd_sub h1 h2)).trans (by omega)
  have hlog' : 0 ≤ 1 + Real.log ((R : ℝ) ^ 2) := by
    rw [Real.log_pow]; push_cast; linarith
  have hle := (mass_product_le j k R hR).trans ((mul_le_mul_of_nonneg_right
    (mass_divisors_le _ _ hg hgR hlog) hlog').trans hbound)
  rw [sq] at hle
  exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hkH.le hH)
    (mul_lt_mul_of_pos_right hjH (hH.trans_lt hkH))).not_ge hle

private theorem common_heavy_point (h K R : ℕ) (H : ℝ) (hh : K < h) (hK : 2 * K ≤ R)
    (hR : 0 < R) (hlog : 1 ≤ Real.log R) (hH : 0 ≤ H)
    (hbound : 2 * (1 + 2 * divisorScale R) * (1 + Real.log ((R : ℝ) ^ 2)) ≤ H ^ 2) :
    ∃ j : ℕ, h ≤ j + K ∧ j ≤ h + K ∧ ∀ k : ℕ, h ≤ k + K → k ≤ h + K → k ≠ j →
      mass (smallDivs k R) ≤ H := by
  by_cases h : ∃ j : ℕ, h ≤ j + K ∧ j ≤ h + K ∧ H < mass (smallDivs j R)
  · obtain ⟨j, hj, hj', hhigh⟩ := h
    refine ⟨j, hj, hj', fun k hk hk' hne => le_of_not_gt fun hgt => hne ?_⟩
    exact heavy_divisors_unique k j R H hR hlog (by omega) (by omega) (by omega) hbound hH hgt hhigh
  · rename_i h₀
    exact ⟨h₀, by omega, by omega, fun k hk hk' _ => le_of_not_gt fun hgt => h ⟨k, hk, hk', hgt⟩⟩

private theorem carrier_card_le (S : Finset ℕ) (h K a R : ℕ) (H Y : ℝ) (hh : K < h)
    (ha : 2 * K < a) (hH : 0 ≤ H)
    (hlight : ∀ k : ℕ, h ≤ k + K → k ≤ h + K → a ∣ k → mass (smallDivs k R) ≤ H)
    (hS : ∀ n ∈ S, n ≤ R ∧ a ∣ n ∧ Y ≤ Real.log ((n / a : ℕ) : ℝ) ∧ covered h K n) :
    S.card * Y ≤ 8 * R * H * (1 / a) := by
  rcases S.eq_empty_or_nonempty with he | ⟨m, hm⟩
  · rw [he, Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
  obtain ⟨_, ham, _, k, hk, hk', hmk⟩ := hS m hm
  have hak := ham.trans hmk
  have hka := hlight k hk hk' hak
  have ha0 : 0 < a := by omega
  have hk0 : 0 < k := by omega
  have hmul : ∀ n ∈ S, a * (n / a) = n := fun n hn => Nat.mul_div_cancel' (hS n hn).2.1
  have hinj : Set.InjOn (fun n : ℕ => n / a) (S : Set ℕ) := fun n hn p hp he =>
    (hmul n hn).symm.trans ((congrArg (a * ·) he).trans (hmul p hp))
  let V := S.image fun n => n / a
  have hv : ∀ b ∈ V, b ∈ smallDivs k R ∧ Y ≤ Real.log b ∧ (b : ℝ) ≤ (R : ℝ) / a := by
    intro b hb
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hnR, han, hy, k', hk₁, hk₂, hnk'⟩ := hS n hn
    have hak' := han.trans hnk'
    have he : k' = k := by
      rcases lt_trichotomy k' k with hl | he | hl
      · have := Nat.le_of_dvd (by omega : 0 < k - k') (Nat.dvd_sub hak hak')
        omega
      · exact he
      · have := Nat.le_of_dvd (by omega : 0 < k' - k) (Nat.dvd_sub hak' hak)
        omega
    subst k'
    refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.div_dvd_of_dvd han).trans hnk', hk0.ne'⟩, (Nat.div_le_self _ _).trans hnR⟩, hy, ?_⟩
    rw [Nat.cast_div han (by positivity)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hnR) (by positivity)
  have ht := divisor_count_bound V k R Y (R / (a : ℝ)) (by positivity) hv
  rw [show V.card = S.card from Finset.card_image_of_injOn hinj] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left hka (by positivity : 0 ≤ 8 * ((R : ℝ) / a))).trans
    (le_of_eq (by ring)))

private theorem concentrated_of_carriers (A : Finset ℕ) (F C : ℕ → Finset ℕ) (T : ℕ → ℕ)
    (K R : ℕ) (H Y : ℝ) (hK : 2 * K ≤ R) (hR : 0 < R) (hlog : 1 ≤ Real.log R)
    (hH : 0 ≤ H) (hY : 0 < Y)
    (hbound : 2 * (1 + 2 * divisorScale R) * (1 + Real.log ((R : ℝ) ^ 2)) ≤ H ^ 2)
    (hC : ∀ q ∈ A.biUnion F, ∀ a ∈ C q, 2 * K < a ∧ q ∣ a)
    (hT : ∀ q ∈ A.biUnion F, 8 * R * H * mass (C q) ≤ T q * Y)
    (hA : ∀ n ∈ A, n ≤ R ∧ ∀ q ∈ F n, ∃ a ∈ C q, a ∣ n ∧ Y ≤ Real.log ((n / a : ℕ) : ℝ)) :
    concentrated A F T K := by
  classical
  intro h hh
  obtain ⟨j, hj, hj', hlight⟩ := common_heavy_point h K R H hh hK hR hlog hH hbound
  refine ⟨j, hj, hj', fun q hq hqj S hsub hcov => ?_⟩
  have hw : ∀ n ∈ S, ∃ a ∈ C q, a ∣ n ∧ Y ≤ Real.log ((n / a : ℕ) : ℝ) := by
    intro n hn
    obtain ⟨hnA, hqn⟩ := Finset.mem_filter.mp (hsub hn)
    exact (hA n hnA).2 q hqn
  choose! f hf using hw
  have hcard : (S.card : ℝ) ≤ T q := by
    apply le_of_mul_le_mul_right _ hY
    refine le_trans ?_ (hT q hq)
    have he : S.card = ∑ a ∈ C q, (S.filter fun n => f n = a).card := by
      simpa using (Finset.sum_fiberwise_of_maps_to (s := S) (t := C q) (g := f)
        (fun n hn => (hf n hn).1) (fun _ => 1 : ℕ → ℕ)).symm
    rw [he, Nat.cast_sum, Finset.sum_mul, mass, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨haK, hqa⟩ := hC q hq a ha
    refine carrier_card_le _ h K a R H Y hh haK hH (fun k hk hk' hak =>
      hlight k hk hk' (fun he => hqj (he ▸ hqa.trans hak))) ?_
    intro n hn
    obtain ⟨hnS, rfl⟩ := Finset.mem_filter.mp hn
    exact ⟨(hA n (Finset.mem_filter.mp (hsub hnS)).1).1, (hf n hnS).2.1,
      (hf n hnS).2.2, hcov n hnS⟩
  exact_mod_cast hcard

/- Prime powers and rough cofactors -/

private def pp (n : ℕ) := n.divisors.filter IsPrimePow

private theorem pp_lcm (n : ℕ) (hn : n ≠ 0) : n ∣ (pp n).lcm id := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  by_cases hk : k = 0
  · simp [hk]
  exact Finset.dvd_lcm (f := id) (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn⟩,
    ⟨p, k, hp.prime, Nat.pos_of_ne_zero hk, rfl⟩⟩)

private theorem mass_multiply_le (A B S : Finset ℕ) (hA : ∀ a ∈ A, 0 < a)
    (hcop : ∀ a ∈ A, ∀ b ∈ B, a.Coprime b)
    (hS : ∀ a ∈ A, ∀ b ∈ B, a * b ∈ S) : mass A * mass B ≤ mass S := by
  let f (p : ℕ × ℕ) := p.1 * p.2
  have hi : Set.InjOn f (↑(A ×ˢ B) : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    change p.1 * p.2 = q.1 * q.2 at he
    have h1 : p.1 = q.1 := Nat.dvd_antisymm
      ((hcop _ hp₁ _ hq₂).dvd_of_dvd_mul_right (he ▸ dvd_mul_right p.1 p.2))
      ((hcop _ hq₁ _ hp₂).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right q.1 q.2))
    rw [h1] at he
    exact Prod.ext h1 (Nat.mul_left_cancel (hA _ hq₁) he)
  have hs : (A ×ˢ B).image f ⊆ S := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact hS _ ha _ hb
  unfold mass
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product A B (fun p => (1 : ℝ) / p.1 * (1 / p.2))]
  refine Finset.sum_le_sum_of_injOn f hi hs (fun p _ => ?_) (fun _ _ _ => by positivity)
  unfold f
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

private theorem mass_dvd_ge_one (n : ℕ) (hn : 0 < n) : 1 ≤ mass n.divisors := by
  have h := Finset.single_le_sum (f := fun d : ℕ => (1 : ℝ) / d)
    (s := n.divisors) (fun _ _ => by positivity) (Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩)
  simpa only [mass, Nat.cast_one, div_one] using h

private theorem pp_mass_le (n : ℕ) : mass (pp n) ≤ 2 * Real.log (mass n.divisors) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [pp, mass]
  | prime_pow p k hp =>
    let x := mass (p ^ k).divisors
    have hx1 : 1 ≤ x := mass_dvd_ge_one _ (pow_pos hp.pos k)
    have hx : x ≤ 2 := by
      unfold x mass
      rw [Nat.sum_divisors_prime_pow hp]
      have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      calc
        _ ≤ ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [div_pow, one_pow, Nat.cast_pow]
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hp' _)
        _ ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          rw [div_le_iff_of_neg (by norm_num : (1 / 2 : ℝ) - 1 < 0)]
          linarith [show 0 ≤ (1 / 2 : ℝ) ^ (k + 1) by positivity]
    have hsum : mass (pp (p ^ k)) + 1 ≤ x := by
      have hsub : pp (p ^ k) ⊆ (p ^ k).divisors.erase 1 := fun d hd =>
        Finset.mem_erase.mpr ⟨fun he => not_isPrimePow_one (he ▸ (Finset.mem_filter.mp hd).2),
          (Finset.mem_filter.mp hd).1⟩
      have h1 : 1 ∈ (p ^ k).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hp.pos k).ne'⟩
      have h := (p ^ k).divisors.sum_erase_add (fun a => (1 : ℝ) / a) h1
      rw [Nat.cast_one, div_one] at h
      exact (add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => by positivity)) _).trans h.le
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hlog := Real.one_sub_inv_le_log_of_pos hx0
    have hinv : 1 - x⁻¹ ≤ Real.log x := hlog
    have hlog0 := Real.log_nonneg hx1
    have hmul := mul_le_mul_of_nonneg_left hinv hx0.le
    rw [mul_sub, mul_inv_cancel₀ hx0.ne', mul_one] at hmul
    change mass (pp (p ^ k)) ≤ 2 * Real.log x
    nlinarith
  | coprime a b ha hb hab ih₁ ih₂ =>
    have hpp : pp (a * b) = pp a ∪ pp b := by
      unfold pp
      rw [Nat.mul_divisors_filter_prime_pow hab, Finset.filter_union]
    have hmul := mass_multiply_le a.divisors b.divisors (a * b).divisors
      (fun _ => divisor_pos) (fun i hi j hj =>
        (hab.of_dvd_left (Nat.mem_divisors.mp hi).1).of_dvd_right (Nat.mem_divisors.mp hj).1)
      (fun i hi j hj => Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp hi).1
        (Nat.mem_divisors.mp hj).1, (Nat.mul_pos (by omega) (by omega)).ne'⟩)
    have ha' : 0 < mass a.divisors := zero_lt_one.trans_le (mass_dvd_ge_one _ (by omega))
    have hb' : 0 < mass b.divisors := zero_lt_one.trans_le (mass_dvd_ge_one _ (by omega))
    have hlog := Real.log_le_log (mul_pos ha' hb') hmul
    rw [Real.log_mul ha'.ne' hb'.ne'] at hlog
    rw [hpp, show mass (pp a ∪ pp b) = mass (pp a) + mass (pp b) from
      Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hab)]
    linarith

private def primePowersUpTo (N : ℕ) := (Finset.Icc 1 N).filter IsPrimePow

private theorem mass_mono {A B : Finset ℕ} (h : A ⊆ B) : mass A ≤ mass B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

private theorem primePowers_mass (N : ℕ) (hn : 0 < N) (hlog : 1 ≤ Real.log N) :
    mass (primePowersUpTo N) ≤ 2 * (Real.log 64 + 2 * Real.log (Real.log N)) := by
  let G := ∏ n ∈ Finset.Icc 1 N, n
  have hg : 0 < G := Finset.prod_pos fun n hn => (Finset.mem_Icc.mp hn).1
  have hGN : G ≤ N ^ N := by
    simpa [G] using Finset.prod_le_pow_card (Finset.Icc 1 N) id N
      (fun n hn => (Finset.mem_Icc.mp hn).2)
  have hsub : primePowersUpTo N ⊆ pp G := by
    intro q hq
    obtain ⟨hqn, hpp⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Finset.dvd_prod_of_mem id hqn, hg.ne'⟩, hpp⟩
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hlog' : 1 ≤ Real.log ((N ^ N : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact one_le_mul_of_one_le_of_one_le hn' hlog
  have ht : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlog
  have hsize : mass G.divisors ≤ 64 * (Real.log N) ^ 2 := by
    apply le_trans (mass_divisors_le G _ hg hGN hlog')
    unfold divisorScale
    rw [Nat.cast_pow, Real.log_pow, Real.log_mul (by positivity) ht.ne']
    have h1 : 0 ≤ Real.log (Real.log N) := Real.log_nonneg hlog
    have h2 := Real.log_le_sub_one_of_pos ht
    have h3 : (1 + (Real.log N + Real.log (Real.log N))) ^ 2 ≤ (2 * Real.log N) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hpos := zero_lt_one.trans_le (mass_dvd_ge_one _ hg)
  have h := Real.log_le_log hpos hsize
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at h
  exact (mass_mono hsub).trans ((pp_mass_le _).trans (mul_le_mul_of_nonneg_left h (by norm_num)))

private def rough (u : ℝ) (r : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ r → u < Real.log p

private noncomputable def roughSet (N : ℕ) (u : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (rough u)

private theorem factor_rough (m : ℕ) (u : ℝ) (hm : 0 < m) :
    ∃ r b : ℕ, m = r * b ∧ rough u r ∧ ∀ p : ℕ, p.Prime → p ∣ b → Real.log p ≤ u := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hr : rough u m
    · exact ⟨m, 1, (mul_one m).symm, hr, fun p hp hd => (hp.not_dvd_one hd).elim⟩
    unfold rough at hr
    push Not at hr
    obtain ⟨p, hp, hd, hu⟩ := hr
    obtain ⟨k, hk⟩ := hd
    have hk0 : 0 < k := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hk; omega
    have hkm : k < m := by nlinarith [hp.two_le]
    obtain ⟨r, b, hb, hru, hs⟩ := ih k hkm hk0
    refine ⟨r, p * b, by rw [hk, hb]; ring, hru, fun q hq hqpb => ?_⟩
    rcases hq.dvd_mul.mp hqpb with hqp | hqb
    · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp]
    · exact hs q hq hqb

private theorem mass_roughSet (N : ℕ) (u : ℝ) (hu : 0 < u) (hN : 0 < N) :
    mass (roughSet N u) * u ≤ 1 + Real.log N + u := by
  classical
  let W := ⌊Real.exp u⌋₊
  let I := Finset.Icc 1 W
  have hw : u ≤ mass I := by
    have h := log_le_harmonic_floor (Real.exp u) (Real.exp_pos _).le
    rw [Real.log_exp, harmonic_eq_sum_Icc, Rat.cast_sum] at h
    simpa only [mass, I, W, Rat.cast_inv, Rat.cast_natCast, one_div] using h
  have hw' : 0 < W := Nat.le_floor (by simpa using Real.one_le_exp hu.le)
  have hwle : Real.log W ≤ u := (Real.log_le_iff_le_exp (by positivity)).mpr
    (Nat.floor_le (Real.exp_pos _).le)
  have hcop : ∀ r ∈ roughSet N u, ∀ a ∈ I, r.Coprime a := by
    intro r hr a ha
    obtain ⟨ha0, haw⟩ := Finset.mem_Icc.mp ha
    refine Nat.coprime_of_dvd fun p hp hpr hpa => ?_
    have hru : rough u r := (Finset.mem_filter.mp hr).2
    have hpw := (Nat.le_of_dvd ha0 hpa).trans haw
    exact (hru p hp hpr).not_ge ((Real.log_le_log (by exact_mod_cast hp.pos)
      (by exact_mod_cast hpw)).trans hwle)
  have hr (r : ℕ) (hr : r ∈ roughSet N u) := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
  have hm := mass_multiply_le (roughSet N u) I (Finset.Icc 1 (N * W))
    (fun r h => (hr r h).1) hcop (fun r h a ha => Finset.mem_Icc.mpr
      ⟨Nat.mul_pos (hr r h).1 (Finset.mem_Icc.mp ha).1,
        Nat.mul_le_mul (hr r h).2 (Finset.mem_Icc.mp ha).2⟩)
  have hs := mass_le_log (Finset.Icc 1 (N * W)) ((N * W : ℕ) : ℝ)
    (by exact_mod_cast Nat.mul_pos hN hw') (fun n hn =>
      ⟨(Finset.mem_Icc.mp hn).1, by exact_mod_cast (Finset.mem_Icc.mp hn).2⟩)
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at hs
  linarith [mul_le_mul_of_nonneg_left hw (mass_nonneg (roughSet N u))]

private def products (A B : Finset ℕ) := (A ×ˢ B).image fun p => p.1 * p.2

private theorem mass_products (A B : Finset ℕ) : mass (products A B) ≤ mass A * mass B := by
  unfold products mass
  refine le_trans (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)) ?_
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  push_cast; exact le_of_eq (by ring)

private theorem pp_subset (N n : ℕ) (hn : n ≤ N) : pp n ⊆ primePowersUpTo N := by
  intro q hq
  obtain ⟨hd, hp⟩ := Finset.mem_filter.mp hq
  have hqn := Nat.mem_divisors.mp hd
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨divisor_pos hd,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hqn.2) hqn.1).trans hn⟩, hp⟩

private theorem pp_mean (S : Finset ℕ) (N : ℕ) (hs : S ⊆ Finset.Icc 1 N) :
    ∑ n ∈ S, (pp n).card * ((1 : ℝ) / n) ≤ mass (primePowersUpTo N) * mass (Finset.Icc 1 N) := by
  let Q := primePowersUpTo N
  let I := Finset.Icc 1 N
  have hsum (n : ℕ) (hn : n ∈ S) : (pp n).card * ((1 : ℝ) / n) =
      ∑ q ∈ Q, if q ∈ pp n then (1 : ℝ) / n else 0 := by
    rw [← Finset.sum_filter, show Q.filter (· ∈ pp n) = pp n by
      exact Finset.ext fun q => Finset.mem_filter.trans ⟨And.right,
        fun h => ⟨pp_subset N n (Finset.mem_Icc.mp (hs hn)).2 h, h⟩⟩]
    simp
  rw [Finset.sum_congr rfl hsum, Finset.sum_comm]
  change _ ≤ (∑ q ∈ Q, (1 : ℝ) / q) * mass I
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [← Finset.sum_filter]
  have sub : S.filter (fun n => q ∈ pp n) ⊆ products {q} I := by
    intro n hn
    obtain ⟨hnS, hqn⟩ := Finset.mem_filter.mp hn
    have hd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hqn).1).1
    obtain ⟨hn0, hnN⟩ := Finset.mem_Icc.mp (hs hnS)
    have hdiv := Nat.div_pos (Nat.le_of_dvd hn0 hd) (Nat.pos_of_dvd_of_pos hd hn0)
    exact Finset.mem_image.mpr ⟨(q, n / q), Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _, Finset.mem_Icc.mpr ⟨hdiv, (Nat.div_le_self _ _).trans hnN⟩⟩,
      Nat.mul_div_cancel' hd⟩
  exact (mass_mono sub).trans ((mass_products _ _).trans (by simp [mass]))

private theorem smooth_log_le (n b : ℕ) (u : ℝ) (hn : 0 < n) (hb : b ∣ n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ b → Real.log p ≤ u) (hu : 0 ≤ u) :
    Real.log b ≤ (pp n).card * u := by
  have hsub : pp b ⊆ pp n := by
    intro d hd
    obtain ⟨hd', hp⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.mem_divisors.mp hd').1.trans hb, hn.ne'⟩, hp⟩
  calc
    Real.log b = ∑ d ∈ pp b, Λ d := by
      rw [← ArithmeticFunction.vonMangoldt_sum, pp, Finset.sum_filter_of_ne
        (fun _ _ h => ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h)]
    _ ≤ ∑ _d ∈ pp b, u := by
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hd', hp⟩ := Finset.mem_filter.mp hd
      have hd1 : d ≠ 1 := fun he => not_isPrimePow_one (he ▸ hp)
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hp]
      exact hs _ (Nat.minFac_prime hd1) ((Nat.minFac_dvd d).trans (Nat.mem_divisors.mp hd').1)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hu

/- Sifting and selection of a dense band -/

private def usable (N : ℕ) (t : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ n ≤ N ∧ Real.exp (20 * t ^ 30) ≤ n ∧ ((pp n).card : ℝ) ≤ t ^ 2 ∧
    ∀ q ∈ pp n, q * Real.exp (10 * t ^ 30) ≤ n ∧
      ∃ r ∈ roughSet N (t ^ 28), ∃ b : ℕ, n = q * r * b ∧
        t ^ 24 ≤ Real.log b ∧ Real.log b ≤ t ^ 30

private noncomputable def initial (u : ℝ) := Finset.Icc 1 ⌊Real.exp u⌋₊

private theorem mass_initial (u : ℝ) (hu : 0 ≤ u) : mass (initial u) ≤ 1 + u := by
  have h := mass_le_log (initial u) (Real.exp u) (Real.one_le_exp hu) fun n hn =>
    ⟨(Finset.mem_Icc.mp hn).1, (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans
      (Nat.floor_le (Real.exp_pos _).le)⟩
  rwa [Real.log_exp] at h

private theorem usable_of_avoids (N n : ℕ) (t : ℝ) (ht : 1 ≤ t) (hn : n ∈ Finset.Icc 1 N)
    (h1 : n ∉ initial (20 * t ^ 30)) (h2 : ((pp n).card : ℝ) ≤ t ^ 2)
    (h3 : n ∉ products (primePowersUpTo N) (initial (10 * t ^ 30)))
    (h4 : n ∉ products (primePowersUpTo N) (products (roughSet N (t ^ 28)) (initial (t ^ 24)))) :
    usable N t n := by
  classical
  obtain ⟨hn0, hnN⟩ := Finset.mem_Icc.mp hn
  refine ⟨hn0, hnN, le_of_not_gt fun h => h1 (Finset.mem_Icc.mpr ⟨hn0, Nat.le_floor h.le⟩),
    h2, fun q hq => ?_⟩
  have hqQ := pp_subset N n hnN hq
  have hd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1).1
  have hq0 := Nat.pos_of_dvd_of_pos hd hn0
  have hm0 := Nat.div_pos (Nat.le_of_dvd hn0 hd) hq0
  have heq := Nat.mul_div_cancel' hd
  constructor
  · have hbig : Real.exp (10 * t ^ 30) ≤ ((n / q : ℕ) : ℝ) := by
      refine le_of_not_gt fun h => h3 (Finset.mem_image.mpr ⟨(q, n / q),
        Finset.mem_product.mpr ⟨hqQ, Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor h.le⟩⟩, heq⟩)
    exact (mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg q)).trans (by exact_mod_cast heq.le)
  obtain ⟨r, b, he, hr, hs⟩ := factor_rough (n / q) (t ^ 28) hm0
  rw [he, ← mul_assoc] at heq
  have hrn : r ∣ n := heq ▸ dvd_mul_of_dvd_left (dvd_mul_left r q) b
  have hbn : b ∣ n := heq ▸ dvd_mul_left b (q * r)
  have hr0 := Nat.pos_of_dvd_of_pos hrn hn0
  have hb0 := Nat.pos_of_dvd_of_pos hbn hn0
  have hnr : r ∈ roughSet N (t ^ 28) := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hr0, (Nat.le_of_dvd hn0 hrn).trans hnN⟩, hr⟩
  refine ⟨r, hnr, b, heq.symm, ?_, ?_⟩
  · by_contra! h
    have hb := (Real.log_le_iff_le_exp (by positivity : (0 : ℝ) < b)).mp h.le
    have hbp : r * b ∈ products (roughSet N (t ^ 28)) (initial (t ^ 24)) :=
      Finset.mem_image.mpr ⟨(r, b), Finset.mem_product.mpr ⟨hnr,
        Finset.mem_Icc.mpr ⟨hb0, Nat.le_floor hb⟩⟩, rfl⟩
    exact h4 (Finset.mem_image.mpr ⟨(q, r * b), Finset.mem_product.mpr ⟨hqQ, hbp⟩,
      (mul_assoc q r b).symm.trans heq⟩)
  · refine (smooth_log_le n b _ hn0 hbn hs (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_right h2 (show 0 ≤ t ^ 28 by positivity)).trans (le_of_eq (by ring))

private theorem mass_sdiff (A B : Finset ℕ) : mass A ≤ mass (A \ B) + mass B := by
  have h : mass (A \ (A ∩ B)) + mass (A ∩ B) = mass A := Finset.sum_sdiff Finset.inter_subset_left
  rw [show A \ (A ∩ B) = A \ B by ext; simp] at h
  exact h.ge.trans (add_le_add le_rfl (mass_mono Finset.inter_subset_right))

private theorem sift_mass (A : Finset ℕ) (N : ℕ) (t : ℝ) (hA : A ⊆ Finset.Icc 1 N)
    (ht : 1 ≤ t) (hN : 0 < N) (htN : Real.log N = t ^ 32)
    (hQ : mass (primePowersUpTo N) ≤ t) (hr : mass (roughSet N (t ^ 28)) ≤ 3 * t ^ 4) :
    ∃ U ⊆ A, (∀ n ∈ U, usable N t n) ∧ mass A ≤ mass U + 40 * t ^ 31 := by
  let Q := primePowersUpTo N
  let R := roughSet N (t ^ 28)
  let V := A.filter fun n : ℕ => t ^ 2 < ((pp n).card : ℝ)
  let B := initial (20 * t ^ 30)
  let C := products Q (initial (10 * t ^ 30))
  let D := products Q (products R (initial (t ^ 24)))
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hv : mass V ≤ 2 * t ^ 31 := by
    have hi := mass_le_log (Finset.Icc 1 N) N (by exact_mod_cast hN)
      (fun n hn => ⟨(Finset.mem_Icc.mp hn).1, by exact_mod_cast (Finset.mem_Icc.mp hn).2⟩)
    rw [htN] at hi
    apply le_of_mul_le_mul_left _ (show 0 < t ^ 2 by positivity)
    calc
      _ = ∑ n ∈ V, t ^ 2 * ((1 : ℝ) / n) := Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ V, (pp n).card * ((1 : ℝ) / n) := Finset.sum_le_sum fun n hn =>
        mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hn).2.le (by positivity)
      _ ≤ _ := pp_mean V N ((Finset.filter_subset _ _).trans hA)
      _ ≤ t * (1 + t ^ 32) := mul_le_mul hQ hi (mass_nonneg _) ht0.le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ ht (n := 32)) ht0.le]
  have hb : mass B ≤ 21 * t ^ 31 := by
    refine (mass_initial _ (by positivity)).trans ?_
    linarith [one_le_pow₀ ht (n := 30), pow_le_pow_right₀ ht (show 30 ≤ 31 by decide)]
  have hc : mass C ≤ 11 * t ^ 31 := by
    refine (mass_products _ _).trans ((mul_le_mul hQ (mass_initial _ (by positivity))
      (mass_nonneg _) ht0.le).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ ht (n := 30)) ht0.le]
  have hd : mass D ≤ 6 * t ^ 31 := by
    have h1 : mass (initial (t ^ 24)) ≤ 2 * t ^ 24 :=
      (mass_initial _ (by positivity)).trans (by linarith [one_le_pow₀ ht (n := 24)])
    have h2 := (mass_products R _).trans (mul_le_mul hr h1 (mass_nonneg _) (by positivity))
    refine (mass_products Q _).trans ((mul_le_mul hQ h2 (mass_nonneg _) ht0.le).trans ?_)
    linarith [pow_le_pow_right₀ ht (show 29 ≤ 31 by decide)]
  let U := (((A \ V) \ B) \ C) \ D
  refine ⟨U, fun n hn => ?_, fun n hn => ?_, ?_⟩
  · simp only [U, Finset.mem_sdiff] at hn
    exact hn.1.1.1.1
  · simp only [U, Finset.mem_sdiff] at hn
    obtain ⟨⟨⟨⟨hn, hv⟩, hb⟩, hc⟩, hd⟩ := hn
    exact usable_of_avoids N n t ht (hA hn) hb
      (le_of_not_gt fun hl => hv (Finset.mem_filter.mpr ⟨hn, hl⟩)) hc hd
  · unfold U
    linarith only [hv, hb, hc, hd, mass_sdiff A V, mass_sdiff (A \ V) B,
      mass_sdiff ((A \ V) \ B) C, mass_sdiff (((A \ V) \ B) \ C) D]

private theorem dense_band (U : Finset ℕ) (N : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hN : 16 ≤ δ * Real.log N) (hu : U ⊆ Finset.Icc 1 N) (hm : δ * Real.log N / 2 ≤ mass U) :
    ∃ S ⊆ U, 3 ≤ mass S ∧ ∃ X ∈ S, ∃ R ∈ S, (R : ℝ) ≤ Real.exp (16 / δ) * X ∧
      ∀ n ∈ S, X ≤ n ∧ n ≤ R := by
  let f (n : ℕ) := ⌊δ * Real.log n / 16⌋₊
  let I := Finset.range (f N + 1)
  have hmaps : ∀ n ∈ U, f n ∈ I := by
    intro n hn
    obtain ⟨hn0, hnN⟩ := Finset.mem_Icc.mp (hu hn)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by exact_mod_cast hnN)) hδ.le) (by norm_num))))
  have hex : ∃ i ∈ I, 3 ≤ mass (U.filter fun n => f n = i) := by
    by_contra! he
    have hsum : mass U ≤ ∑ _i ∈ I, (3 : ℝ) := by
      unfold mass
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      exact Finset.sum_le_sum fun i hi => (he i hi).le
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one] at hsum
    have hf : (f N : ℝ) ≤ δ * Real.log N / 16 := Nat.floor_le (by linarith)
    linarith
  obtain ⟨i, _, hi⟩ := hex
  let S := U.filter fun n => f n = i
  have hne : S.Nonempty := by
    by_contra! he
    change 3 ≤ mass S at hi
    norm_num [he, mass] at hi
  let X := S.min' hne
  let R := S.max' hne
  have hx : X ∈ S := S.min'_mem hne
  have hr : R ∈ S := S.max'_mem hne
  refine ⟨S, Finset.filter_subset _ _, hi, X, hx, R, hr, ?_, fun n hn =>
    ⟨S.min'_le n hn, S.le_max' n hn⟩⟩
  obtain ⟨hxu, hfx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hru, hfr⟩ := Finset.mem_filter.mp hr
  have hX : (1 : ℝ) ≤ X := by exact_mod_cast (Finset.mem_Icc.mp (hu hxu)).1
  have hR : 0 < R := (Finset.mem_Icc.mp (hu hru)).1
  have hx0 : (0 : ℝ) < X := by linarith
  have hxlog : (f X : ℝ) ≤ δ * Real.log X / 16 :=
    Nat.floor_le (by have := Real.log_nonneg hX; positivity)
  have hrlog : δ * Real.log R / 16 < (f R : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hfr, ← hfx] at hrlog
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) hx0.ne', Real.log_exp]
  rw [← sub_le_iff_le_add, le_div_iff₀ hδ]
  linarith

private theorem scale_estimates (t : ℝ) (ht : 1000000 ≤ t) (N : ℕ) (hN : 0 < N)
    (htN : Real.log N = t ^ 32) : mass (primePowersUpTo N) ≤ t ∧
    mass (roughSet N (t ^ 28)) ≤ 3 * t ^ 4 ∧ 1 + Real.log (Real.log N) ≤ t / 16 := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hlog : 1 ≤ Real.log N := htN.symm ▸ one_le_pow₀ ht1
  have hloglog : 1 + Real.log (Real.log N) ≤ t / 16 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < t / 1024 by positivity)
    rw [Real.log_div ht0.ne' (by norm_num)] at h
    rw [htN, Real.log_pow]
    push_cast
    rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.log_pow] at h
    push_cast at h
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 32 by norm_num)]
  refine ⟨(primePowers_mass N hN hlog).trans ?_, ?_, hloglog⟩
  · linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 by norm_num)]
  · apply le_of_mul_le_mul_right _ (show 0 < t ^ 28 by positivity)
    refine (mass_roughSet N _ (by positivity) hN).trans ?_
    rw [htN]
    linarith [one_le_pow₀ ht1 (n := 32), pow_le_pow_right₀ ht1 (show 28 ≤ 32 by decide)]

private theorem obtain_usable_band (A : Finset ℕ) (N : ℕ) (δ t : ℝ) (hδ : 0 < δ)
    (hlarge : 80 ≤ δ * t) (hexp : Real.exp (16 / δ) ≤ t) (ht : 1000000 ≤ t)
    (hN : 0 < N) (htN : Real.log N = t ^ 32) (hA : A ⊆ Finset.Icc 1 N)
    (hm : δ * Real.log N ≤ mass A) :
    ∃ S ⊆ A, 3 ≤ mass S ∧ (∀ n ∈ S, usable N t n) ∧ ∃ X ∈ S, ∃ R ∈ S,
      (R : ℝ) ≤ t * X ∧ ∀ n ∈ S, X ≤ n ∧ n ≤ R := by
  have ht1 : 1 ≤ t := by linarith
  obtain ⟨hq, hr, _⟩ := scale_estimates t ht N hN htN
  obtain ⟨U, hUA, hu, hmu⟩ := sift_mass A N t hA ht1 hN htN hq hr
  have h1 : 80 * t ^ 31 ≤ δ * Real.log N := by
    rw [htN]
    linarith only [mul_le_mul_of_nonneg_right hlarge (show 0 ≤ t ^ 31 by positivity)]
  have h2 : 16 ≤ δ * Real.log N := by linarith [one_le_pow₀ ht1 (n := 31)]
  obtain ⟨S, hs, hmS, X, hx, R, hr', hRX, hS⟩ := dense_band U N δ hδ h2 (hUA.trans hA)
    (by linarith)
  exact ⟨S, hs.trans hUA, hmS, fun n hn => hu n (hs hn), X, hx, R, hr',
    hRX.trans (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _)), hS⟩

/- Parameters for the character sum -/

private theorem exp_pow_scale (t : ℝ) (k : ℕ) :
    Real.exp (k * t ^ 30) = (Real.exp (t ^ 30)) ^ k := Real.exp_nat_mul _ k

private theorem choose_radius (X R : ℕ) (E t : ℝ) (ht : 1000000 ≤ t) (hE : t ^ 30 ≤ E)
    (hx : E ^ 20 ≤ X) (hr : (R : ℝ) ≤ t * X) :
    ∃ K : ℕ, 0 < K ∧ 4 * K ≤ X ∧ 2 * (K : ℝ) * E < X ∧
      (R : ℝ) ≤ 2 * K * t * E ^ 2 := by
  have ht1 : 1 ≤ t := by linarith
  have hEt : t ≤ E := (le_self_pow₀ ht1 (by decide : 30 ≠ 0)).trans hE
  have he : 8 ≤ E := by linarith
  have he1 : 1 ≤ E := by linarith
  have he0 : 0 < E := by linarith
  let K := ⌊(X : ℝ) / E ^ 2⌋₊
  have hle : (K : ℝ) * E ^ 2 ≤ X := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hlt : (X : ℝ) < ((K : ℝ) + 1) * E ^ 2 :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hk1 : (1 : ℝ) ≤ K := by
    exact_mod_cast (show 1 ≤ K from Nat.le_floor (by
      rw [Nat.cast_one, le_div_iff₀ (by positivity), one_mul]
      exact (pow_le_pow_right₀ he1 (by decide)).trans hx))
  have hk0 : (0 : ℝ) < K := by linarith
  have hx2 : (X : ℝ) ≤ 2 * K * E ^ 2 := hlt.le.trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hr' : (R : ℝ) ≤ 2 * K * t * E ^ 2 := by
    linarith only [hr, mul_le_mul_of_nonneg_left hx2 (show 0 ≤ t by linarith)]
  refine ⟨K, by exact_mod_cast hk0, ?_, ?_, hr'⟩
  · have h4 : 4 * (K : ℝ) ≤ X := by
      linarith only [hle, mul_le_mul_of_nonneg_left (show 4 ≤ E ^ 2 by nlinarith) hk0.le]
    exact_mod_cast h4
  · linarith only [hle, mul_lt_mul_of_pos_left (show 2 * E < E ^ 2 by nlinarith) hk0]

private theorem scale_log_bound (t : ℝ) (ht : 1000000 ≤ t) (K R : ℕ) (hkr : K ≤ R)
    (hr : 0 < R) (hlog : Real.log R ≤ t ^ 32) :
    Real.log (64 * (2 * K + 1 : ℝ) * (R : ℝ) ^ 3) ≤ 200 * t ^ 32 := by
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have hk : (K : ℝ) ≤ R := by exact_mod_cast hkr
  have hbig : 1 ≤ t ^ 32 := one_le_pow₀ (by linarith)
  calc
    _ ≤ Real.log (192 * (R : ℝ) ^ 4) := by
      refine Real.log_le_log (by positivity) ?_
      linarith only [mul_le_mul_of_nonneg_right (show 2 * (K : ℝ) + 1 ≤ 3 * R by linarith)
        (show (0 : ℝ) ≤ R ^ 3 by positivity)]
    _ ≤ _ := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 192)]

private theorem choose_penalty (t E : ℝ) (K R : ℕ) (ht : 1000000 ≤ t) (he : t ^ 30 ≤ E)
    (hk : K ≤ R) (hr : 0 < R) (hlog : Real.log R ≤ t ^ 32)
    (hrk : (R : ℝ) ≤ 2 * K * t * E ^ 2) :
    ∃ c : ℕ, 8 * R ≤ 2 ^ c ∧ (c : ℝ) ≤ 2 * E ^ 6 ∧
      Real.log (64 * (2 * K + 1 : ℝ) * (R : ℝ) ^ 3) ≤ 2 * c * ((K : ℝ) / R) ^ 2 := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have he1 := (one_le_pow₀ ht1).trans he
  have he0 : 0 < E := by linarith
  have h60 : 400 * t ^ 34 ≤ E ^ 2 := by
    calc
      _ ≤ t * t ^ 34 := by gcongr; linarith
      _ = t ^ 35 := by ring
      _ ≤ t ^ 60 := pow_le_pow_right₀ ht1 (by decide)
      _ = (t ^ 30) ^ 2 := by ring
      _ ≤ _ := by gcongr
  let c := ⌈E ^ 6⌉₊
  have hc : E ^ 6 ≤ (c : ℝ) := Nat.le_ceil _
  refine ⟨c, ?_, ?_, ?_⟩
  · have h2 : 1 / 2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hc' : 400 * t ^ 32 ≤ (c : ℝ) := by
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (show 32 ≤ 34 by decide))
        (by norm_num : (0 : ℝ) ≤ 400)).trans
        (h60.trans ((pow_le_pow_right₀ he1 (by decide)).trans hc))
    have hbound : 8 * (R : ℝ) ≤ (2 : ℝ) ^ c := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8),
        one_le_pow₀ ht1 (n := 32), mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) c)]
    exact_mod_cast hbound
  · exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ E ^ 6)).le.trans
      (by linarith [one_le_pow₀ he1 (n := 6)])
  · refine (scale_log_bound t ht K R hk hr hlog).trans ?_
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ ≤ 200 * t ^ 32 * (2 * (K : ℝ) * t * E ^ 2) ^ 2 := by gcongr
      _ = 2 * (400 * t ^ 34) * E ^ 4 * (K : ℝ) ^ 2 := by ring
      _ ≤ 2 * (E ^ 2) * E ^ 4 * (K : ℝ) ^ 2 := by gcongr
      _ = 2 * E ^ 6 * (K : ℝ) ^ 2 := by ring
      _ ≤ _ := by gcongr

private theorem divisor_scale_bound (R N : ℕ) (t : ℝ) (ht : 1000000 ≤ t)
    (hr : 0 < R) (hrn : R ≤ N) (hlog : 1 ≤ Real.log R) (htN : Real.log N = t ^ 32)
    (hloglog : 1 + Real.log (Real.log N) ≤ t / 16) :
    2 * (1 + 2 * divisorScale R) * (1 + Real.log ((R : ℝ) ^ 2)) ≤ (t ^ 17) ^ 2 := by
  have ht1 : 1 ≤ t := by linarith
  have hle := Real.log_le_log (show (0 : ℝ) < R by positivity) (by exact_mod_cast hrn : (R : ℝ) ≤ N)
  have hl := Real.log_le_log (zero_lt_one.trans_le hlog) hle
  have hsq := pow_le_pow_left₀ (show 0 ≤ 1 + Real.log (Real.log R) by
    linarith [Real.log_nonneg hlog]) (show 1 + Real.log (Real.log R) ≤ t / 16 by linarith) 2
  have h1 : 2 * (1 + 2 * divisorScale R) ≤ t ^ 2 / 4 := by
    unfold divisorScale
    linarith only [hsq, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000000) ht 2]
  rw [Real.log_pow]; push_cast
  have h2 : 1 + 2 * Real.log R ≤ 4 * t ^ 32 := by linarith
  exact (mul_le_mul h1 h2 (by linarith) (by positivity)).trans (le_of_eq (by ring))

private noncomputable def threshold (R : ℕ) (t : ℝ) (q : ℕ) :=
  ⌈24 * R / t ^ 3 * (1 / (q : ℝ))⌉₊

private theorem threshold_budget (Q : Finset ℕ) (R X c D : ℕ) (E t : ℝ)
    (ht : 1000000 ≤ t) (he : t ^ 30 ≤ E) (hc : (c : ℝ) ≤ 2 * E ^ 6)
    (hd : (D : ℝ) ≤ 2 * t ^ 2) (hr : (R : ℝ) ≤ t * X)
    (hq : ∀ q ∈ Q, 0 < q ∧ q * E ^ 10 ≤ R) (hm : mass Q ≤ t) :
    ∑ q ∈ Q, (threshold R t q + c * D) ≤ X := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hte := (le_self_pow₀ ht1 (by decide : 30 ≠ 0)).trans he
  have he0 : 0 < E := by linarith
  have he1 : 1 ≤ E := by linarith
  have hsub : Q ⊆ Finset.Icc 1 ⌊(R : ℝ) / E ^ 10⌋₊ := fun q h =>
    Finset.mem_Icc.mpr ⟨(hq q h).1, Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (hq q h).2)⟩
  have hcard : (Q.card : ℝ) ≤ (R : ℝ) / E ^ 10 := by
    have hnat := Finset.card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hnat
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
  have hcd : (1 : ℝ) + c * (D : ℝ) ≤ 5 * E ^ 8 := by
    have hd' : (D : ℝ) ≤ 2 * E ^ 2 := hd.trans (by gcongr)
    linarith only [mul_le_mul hc hd' (Nat.cast_nonneg _) (by positivity), one_le_pow₀ he1 (n := 8)]
  have h1 : (Q.card : ℝ) * (1 + c * (D : ℝ)) ≤ (X : ℝ) / 2 := by
    calc
      _ ≤ (t * X / E ^ 10) * (5 * E ^ 8) := by
        exact mul_le_mul (hcard.trans (by gcongr)) hcd (by positivity) (by positivity)
      _ = (X : ℝ) * (5 * t / E ^ 2) := by field_simp
      _ ≤ (X : ℝ) * (1 / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      _ = _ := by ring
  have h2 : 24 * R / t ^ 3 * mass Q ≤ (X : ℝ) / 2 := by
    calc
      _ ≤ 24 * (t * X) / t ^ 3 * t :=
        mul_le_mul (by gcongr) hm (mass_nonneg _) (by positivity)
      _ = X * (24 / t) := by field_simp
      _ ≤ (X : ℝ) * (1 / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ ht0]; linarith
      _ = _ := by ring
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  calc
    _ ≤ ∑ q ∈ Q, (24 * R / t ^ 3 * (1 / (q : ℝ)) + (1 + c * (D : ℝ))) := by
      refine Finset.sum_le_sum fun q _ => ?_
      unfold threshold
      linarith only [Nat.ceil_lt_add_one (show 0 ≤ 24 * R / t ^ 3 * (1 / (q : ℝ)) by positivity)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      unfold mass at h2
      linarith only [h1, h2]

private theorem carriers_concentrated (S : Finset ℕ) (N X R K : ℕ) (t E : ℝ)
    (ht : 1000000 ≤ t) (hE : E = Real.exp (t ^ 30))
    (hr : 0 < R) (hkr : 2 * K ≤ R) (hlog : 1 ≤ Real.log R)
    (hbound : 2 * (1 + 2 * divisorScale R) * (1 + Real.log ((R : ℝ) ^ 2)) ≤ (t ^ 17) ^ 2)
    (hK : 2 * (K : ℝ) * E < X) (hrm : mass (roughSet N (t ^ 28)) ≤ 3 * t ^ 4)
    (hs : ∀ n ∈ S, usable N t n) (hs' : ∀ n ∈ S, X ≤ n ∧ n ≤ R) :
    concentrated S pp (threshold R t) K := by
  let C (q : ℕ) := (products {q} (roughSet N (t ^ 28))).filter fun a => 2 * K < a
  have ht0 : 0 < t := by linarith
  refine concentrated_of_carriers S pp C _ K R (t ^ 17) (t ^ 24) hkr hr hlog
    (by positivity) (by positivity) hbound ?_ ?_ ?_
  · intro q hq a ha
    obtain ⟨ha, hak⟩ := Finset.mem_filter.mp ha
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp ha
    have hx : x = q := Finset.mem_singleton.mp (Finset.mem_product.mp hxy).1
    subst x
    exact ⟨hak, dvd_mul_right _ _⟩
  · intro q hq
    have hmc : mass (C q) ≤ (1 / (q : ℝ)) * (3 * t ^ 4) := by
      refine (mass_mono (Finset.filter_subset _ _)).trans ((mass_products _ _).trans ?_)
      rw [show mass {q} = (1 : ℝ) / q by simp [mass]]
      exact mul_le_mul_of_nonneg_left hrm (by positivity)
    refine (mul_le_mul_of_nonneg_left hmc (by positivity : (0 : ℝ) ≤ 8 * R * t ^ 17)).trans ?_
    calc
      _ = (24 * R / t ^ 3 * (1 / (q : ℝ))) * t ^ 24 := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  · intro n hn
    refine ⟨(hs' n hn).2, fun q hq => ?_⟩
    obtain ⟨r, hrr, b, he, hb, hb'⟩ := ((hs n hn).2.2.2.2 q hq).2
    have hb0 : 0 < b := Nat.pos_of_dvd_of_pos (he ▸ dvd_mul_left b (q * r)) (hs n hn).1
    have hbE : (b : ℝ) ≤ E := hE.symm ▸ (Real.log_le_iff_le_exp (by positivity)).mp hb'
    have hk : 2 * K < q * r := by
      by_contra! hle
      have hle' : ((q * r : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hle
      have hnX : (X : ℝ) ≤ ((q * r : ℕ) : ℝ) * b := by
        exact_mod_cast (show X ≤ q * r * b from (hs' n hn).1.trans he.le)
      exact (hnX.trans (mul_le_mul hle' hbE (by positivity) (by positivity))).not_gt hK
    refine ⟨q * r, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(q, r),
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hrr⟩, rfl⟩, hk⟩, ⟨b, he⟩, ?_⟩
    rwa [he, Nat.mul_div_cancel_left _ (by omega : 0 < q * r)]

private theorem concentrated_window_exists : ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ,
    N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → δ * Real.log N ≤ mass A →
    ∃ S ⊆ A, ∃ (F : ℕ → Finset ℕ) (T : ℕ → ℕ) (X R K D c : ℕ),
      0 < K ∧ 4 * K ≤ X ∧ 0 < R ∧ 0 < D ∧ 8 * R ≤ 2 ^ c ∧
      3 ≤ mass S ∧ (∀ n ∈ S, X ≤ n ∧ n ≤ R ∧ (F n).card ≤ D ∧ n ∣ (F n).lcm id) ∧
      (∀ q ∈ S.biUnion F, 0 < q ∧ q ≤ R) ∧ (∑ q ∈ S.biUnion F, (T q + c * D)) ≤ X ∧
      Real.log (64 * (2 * K + 1 : ℝ) * (R : ℝ) ^ 3) ≤ 2 * c * ((K : ℝ) / R) ^ 2 ∧
      concentrated S F T K := by
  intro δ hδ
  let t₀ := max 1000000 (max (80 / δ) (Real.exp (16 / δ)))
  refine ⟨⌈Real.exp (t₀ ^ 32)⌉₊, fun N hn A hA hm => ?_⟩
  have hN' : Real.exp (t₀ ^ 32) ≤ N := Nat.ceil_le.mp hn
  have hN : 0 < N := by exact_mod_cast (Real.exp_pos _).trans_le hN'
  have hln : t₀ ^ 32 ≤ Real.log N := by simpa using Real.log_le_log (Real.exp_pos _) hN'
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  let t := Real.log N ^ (((32 : ℕ) : ℝ)⁻¹)
  have htN : Real.log N = t ^ 32 := (Real.rpow_inv_natCast_pow hl0 (by norm_num)).symm
  have h₀ : t₀ ≤ t := by
    have h := Real.rpow_le_rpow (show 0 ≤ t₀ ^ 32 by positivity) hln
      (show (0 : ℝ) ≤ ((32 : ℕ) : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (show 0 ≤ t₀ by unfold t₀; positivity) (by norm_num)] at h
  have ht : 1000000 ≤ t := le_of_max_le_left h₀
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hlarge : 80 ≤ δ * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (le_of_max_le_left (le_of_max_le_right h₀))
  obtain ⟨S, hSA, hmS, hs, X, hx, R, hr, hrx, hs'⟩ := obtain_usable_band A N δ t hδ hlarge
    (le_of_max_le_right (le_of_max_le_right h₀)) ht hN htN hA hm
  obtain ⟨hQ, hrough, hloglog⟩ := scale_estimates t ht N hN htN
  let E := Real.exp (t ^ 30)
  have he : t ^ 30 ≤ E := by unfold E; linarith [Real.add_one_le_exp (t ^ 30)]
  have hxe : E ^ 20 ≤ X := by
    rw [← exp_pow_scale]
    push_cast
    exact (hs X hx).2.2.1
  have hxr := (hs' R hr).1
  have hr0 := (hs R hr).1
  have hrn := (hs R hr).2.1
  have hlr : 1 ≤ Real.log R := by
    have h := Real.log_le_log (Real.exp_pos _) (hs R hr).2.2.1
    rw [Real.log_exp] at h
    linarith [one_le_pow₀ ht1 (n := 30)]
  obtain ⟨K, hk0, hkx, hke, hrk⟩ := choose_radius X R E t ht he hxe hrx
  obtain ⟨c, hc, hce, hcost⟩ := choose_penalty t E K R ht he (by omega) hr0
    ((Real.log_le_log (by positivity) (by exact_mod_cast hrn : (R : ℝ) ≤ N)).trans htN.le) hrk
  have hbound := divisor_scale_bound R N t ht hr0 hrn hlr htN hloglog
  let D := ⌈t ^ 2⌉₊
  have hd : (D : ℝ) ≤ 2 * t ^ 2 := (Nat.ceil_lt_add_one (sq_nonneg t)).le.trans
    (by linarith [one_le_pow₀ ht1 (n := 2)])
  have hd0 : 0 < D := by
    exact_mod_cast lt_of_lt_of_le (show 0 < t ^ 2 by positivity) (Nat.le_ceil _)
  have hqm : S.biUnion pp ⊆ primePowersUpTo N := by
    intro q hq
    obtain ⟨n, hn, hqn⟩ := Finset.mem_biUnion.mp hq
    exact pp_subset N n (hs n hn).2.1 hqn
  have hqR : ∀ q ∈ S.biUnion pp, 0 < q ∧ q ≤ R ∧ q * E ^ 10 ≤ R := by
    intro q hq
    obtain ⟨n, hn, hqn⟩ := Finset.mem_biUnion.mp hq
    have hd := (Finset.mem_filter.mp hqn).1
    refine ⟨divisor_pos hd, (Nat.le_of_dvd (hs n hn).1 (Nat.mem_divisors.mp hd).1).trans
      (hs' n hn).2, ?_⟩
    rw [← exp_pow_scale]
    push_cast
    exact ((hs n hn).2.2.2.2 q hqn).1.trans (Nat.cast_le.mpr (hs' n hn).2)
  refine ⟨S, hSA, pp, threshold R t, X, R, K, D, c, hk0, hkx, hr0, hd0, hc, hmS,
    fun n hn => ?_, fun q h => ⟨(hqR q h).1, (hqR q h).2.1⟩,
    threshold_budget _ R X c D E t ht he hce hd hrx (fun q h =>
      ⟨(hqR q h).1, (hqR q h).2.2⟩) ((mass_mono hqm).trans hQ), hcost,
    carriers_concentrated S N X R K t E ht rfl hr0 (by omega) hlr hbound hke hrough hs hs'⟩
  exact ⟨(hs' n hn).1, (hs' n hn).2, Nat.cast_le.mp ((hs n hn).2.2.2.1.trans (Nat.le_ceil _)),
    pp_lcm n (hs n hn).1.ne'⟩

private theorem regular_block_exists : ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ,
    N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → δ * Real.log N ≤ mass A →
    ∃ B ⊆ A, ∃ L K : ℕ, 0 < L ∧ (∀ n ∈ B, 0 < n ∧ n ∣ L) ∧ (∀ n ∈ B, 2 * K ≤ n) ∧
      (L : ℝ) ≤ 2 ^ B.card / 8 ∧ mass B < 2 ∧ 8 * ((K : ℝ) * |mass B / 2 - 1|) ≤ 1 ∧
      arcControl B L K := by
  intro δ hδ
  obtain ⟨N₀, hex⟩ := concentrated_window_exists δ hδ
  refine ⟨N₀, fun N hN A hA hmass => ?_⟩
  obtain ⟨S, hSA, F, T, X, R, K, D, c, hK, hX, hR, hD, hc, hm, hS, hq, hbud,
    hcost, hconc⟩ := hex N hN A hA hmass
  have hx : 0 < X := by omega
  obtain ⟨B, hBS, hlow, hhigh, hf⟩ := trim_fibres S F (fun q => T q + c * D) X hx
    (fun n hn => (hS n hn).1) hm hbud
  have hone : 1 ≤ mass B := by
    have : (1 : ℝ) / X ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hx) (by positivity)
    linarith
  have hxb : X ≤ B.card := by
    have h1 := mass_mul_le_card hx (S := B) fun n hn => (hS n (hBS hn)).1
    have : (X : ℝ) ≤ B.card := by nlinarith [Nat.cast_nonneg (α := ℝ) X]
    exact_mod_cast this
  set Q := B.biUnion F
  set L := Q.lcm id
  have hQ : Q ⊆ S.biUnion F := Finset.biUnion_subset_biUnion_of_subset_left F hBS
  have hqr : ∀ q ∈ Q, 0 < q ∧ q ≤ R := fun q h => hq q (hQ h)
  have hL : 0 < L := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun q h => (hqr q h).1.ne')
  have hb : ∀ n ∈ B, 2 * K < n ∧ n ∣ L := by
    intro n hn
    obtain ⟨hxn, _, _, hd⟩ := hS n (hBS hn)
    exact ⟨by omega, hd.trans (Finset.lcm_mono (show F n ⊆ Q from
      fun q hqn => Finset.mem_biUnion.mpr ⟨n, hn, hqn⟩))⟩
  obtain ⟨n, hn⟩ := Finset.card_pos.mp (hx.trans_le hxb)
  have hKL := (hb n hn).1.trans_le (Nat.le_of_dvd hL (hb n hn).2)
  have hne : Q.Nonempty := by
    by_contra! he
    have : L = 1 := by simp [L, he]
    omega
  have hcard : Q.card * c ≤ B.card := by
    calc
      _ = ∑ _q ∈ Q, c := by simp
      _ ≤ ∑ q ∈ Q, (T q + c * D) := Finset.sum_le_sum fun q _ =>
        (Nat.le_mul_of_pos_right c hD).trans (Nat.le_add_left _ _)
      _ ≤ X := (Finset.sum_le_sum_of_subset hQ).trans hbud
      _ ≤ _ := hxb
  have hB : ∀ i ∈ B, 0 < i ∧ i ≤ R ∧ (F i).card ≤ D := fun i hi =>
    have h := hS i (hBS hi)
    ⟨hx.trans_le h.1, h.2.1, h.2.2.1⟩
  refine ⟨B, hBS.trans hSA, L, K, hL, fun i hi => ⟨(hB i hi).1, (hb i hi).2⟩,
    fun i hi => (hb i hi).1.le, lcm_small Q R c B.card hne hqr hc hcard, hhigh, ?_,
    arcControl_of_concentrated S B F T K R D c hBS hD hB (fun q h =>
      ⟨(hqr q h).1, (hqr q h).2, hf q h⟩) hcost hconc⟩
  rw [abs_of_nonpos (by linarith : mass B / 2 - 1 ≤ 0)]
  have hkt : 4 * (K : ℝ) ≤ X := by exact_mod_cast hX
  have hbound : 4 * (K : ℝ) * (1 / X) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact hkt
  nlinarith [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) K)]

/--
Resolved true: Bloom (Theorem 3) proved that `∑_{n ∈ A} 1/n ≥ C (log log log N / log log N) log N`
already forces a subset with reciprocal sum `1`, and this threshold is below `δ log N` for large
`N`; Liu and Sawhney improved the threshold to `(log N) ^ (4/5 + o(1))`. Source: T. F. Bloom, Erdős
Problems, Problem #47, https://www.erdosproblems.com/47 (status PROVED (LEAN))
(not read; unverified); resolution: T. F. Bloom, On a density conjecture about unit fractions,
arXiv:2112.03726 (2021), Theorem 3: for an
absolute constant C, every A ⊆ {1, …, N} with ∑_{n ∈ A} 1/n ≥ C (log log log N / log log N) log N
has a subset S with ∑_{n ∈ S} 1/n = 1; erdosproblems.com/47, https://arxiv.org/abs/2112.03726
(not read; unverified).
-/
public theorem logDenseReciprocalSumHasUnitSubsetSum_holds :
    logDenseReciprocalSumHasUnitSubsetSum := by
  intro δ hδ
  obtain ⟨N₀, hreg⟩ := regular_block_exists δ hδ
  refine ⟨N₀, fun N hN A hA hmass => ?_⟩
  obtain ⟨B, hBA, L, K, hL, hB, hK, hsize, hlt, hθ, ha⟩ := hreg N hN A hA hmass.le
  have hpos := character_sum_gt B L K hL hB hK hθ ha hsize
  rw [sum_prod_one_add_eq_card B L hL] at hpos
  let F := B.powerset.filter fun S => L ∣ ∑ n ∈ S, L / n
  have hre : ((L : ℂ) * (F.card : ℂ)).re = (L : ℝ) * F.card := by simp
  rw [hre] at hpos
  have hcard : 1 < F.card := by
    have : (1 : ℝ) < F.card := by nlinarith [show (0 : ℝ) < L by positivity]
    exact_mod_cast this
  obtain ⟨S, hSF, hSne⟩ : ∃ S ∈ F, S.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    by_cases he : a = ∅
    · exact ⟨b, hb, Finset.nonempty_iff_ne_empty.mpr fun h => hab (he.trans h.symm)⟩
    · exact ⟨a, ha, Finset.nonempty_iff_ne_empty.mpr he⟩
  obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hSF
  have hSB := Finset.mem_powerset.mp hs
  exact ⟨S, hSB.trans hBA, mass_eq_one S L hL (fun n hn => hB n (hSB hn))
    ((mass_mono hSB).trans_lt hlt) hSne hd⟩

end MathlibExt.NumberTheory.UnitFractionLogDensityErdosProblem47Wanted
