/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MetabelianConjugacy.UnitIndependence
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Existence of certificates for the independence of integral units

Let `u` be a finite family of units of a commutative ring, with the units and their
inverses integral over `ℤ`. If they remain multiplicatively independent under a ring map
to a finite-dimensional commutative `ℚ`-algebra acting by left multiplication, the matrix
representation has a certificate (`complete`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianConjugacy.Internal.UnitIndependence

open Matrix Module

section Growth

private theorem geom_bound {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.Ico N (2 * N + 1), w ^ n‖ ≤ 2 / ‖w - 1‖ := by
  have h := geom_sum_Ico_mul w (show N ≤ 2 * N + 1 by omega)
  have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have h2 : ∑ n ∈ Finset.Ico N (2 * N + 1), w ^ n = (w ^ (2 * N + 1) - w ^ N) / (w - 1) := by
    rw [← h, mul_div_cancel_right₀ _ hne]
  rw [h2, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖w ^ (2 * N + 1) - w ^ N‖ ≤ ‖w ^ (2 * N + 1)‖ + ‖w ^ N‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by
      rw [norm_pow, norm_pow]
      exact add_le_add (pow_le_one₀ (norm_nonneg _) hw) (pow_le_one₀ (norm_nonneg _) hw)
    _ = 2 := by norm_num

/-- For finitely many complex numbers in the closed unit disc, at least one on the unit
circle, and positive integer weights, the sum of squared norms of their weighted power sums
from `N` to `2 * N` is at least `N + 1 - C` for some constant `C` independent of `N`. -/
private theorem growth_aux {ι : Type*} (S : Finset ι) (b : ι → ℂ) (d : ι → ℕ) (hd : ∀ i ∈ S,
    1 ≤ d i)
    {i0 : ι} (hi0 : i0 ∈ S) (hmax : ∀ i ∈ S, ‖b i‖ ≤ 1) (h1 : ‖b i0‖ = 1) :
    ∃ C : ℝ, ∀ N : ℕ, (N + 1 : ℝ) - C ≤
      ∑ n ∈ Finset.Ico N (2 * N + 1), ‖∑ i ∈ S, (d i : ℂ) * b i ^ n‖ ^ 2 := by
  classical
  set w : ι × ι → ℂ := fun p => b p.1 * (starRingEnd ℂ) (b p.2) with hw
  set m : ι × ι → ℝ := fun p => (d p.1 : ℝ) * d p.2 with hm
  have hwle : ∀ p ∈ S ×ˢ S, ‖w p‖ ≤ 1 := by
    intro p hp
    rw [Finset.mem_product] at hp
    simp only [hw, norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (hmax _ hp.1) (norm_nonneg _) (hmax _ hp.2)
  set E := (S ×ˢ S).filter (fun p => w p = 1) with hE
  set F := (S ×ˢ S).filter (fun p => w p ≠ 1) with hF
  refine ⟨∑ p ∈ F, m p * (2 / ‖w p - 1‖), fun N => ?_⟩
  -- expand the squared norms
  have hsq : ∀ n, ‖∑ i ∈ S, (d i : ℂ) * b i ^ n‖ ^ 2 =
      (∑ p ∈ S ×ˢ S, (m p : ℂ) * w p ^ n).re := by
    intro n
    rw [← Complex.normSq_eq_norm_sq]
    set z := ∑ i ∈ S, (d i : ℂ) * b i ^ n with hz
    have : Complex.normSq z = (z * (starRingEnd ℂ) z).re := by
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [this, hz, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hw, hm, map_mul, map_pow, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have hswap : ∑ n ∈ Finset.Ico N (2 * N + 1), ‖∑ i ∈ S, (d i : ℂ) * b i ^ n‖ ^ 2 =
      (∑ p ∈ S ×ˢ S, (m p : ℂ) * ∑ n ∈ Finset.Ico N (2 * N + 1), w p ^ n).re := by
    simp_rw [hsq, ← Complex.re_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p => w p = 1), Complex.add_re]
  have hEsum : (∑ p ∈ E, (m p : ℂ) * ∑ n ∈ Finset.Ico N (2 * N + 1), w p ^ n).re =
      (N + 1) * ∑ p ∈ E, m p := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : w p = 1 := (Finset.mem_filter.mp hp).2
    rw [hp1]
    simp only [one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [show 2 * N + 1 - N = N + 1 by omega]
    simp only [Nat.cast_add, Nat.cast_one, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hE1 : (1 : ℝ) ≤ ∑ p ∈ E, m p := by
    have hmem : (i0, i0) ∈ E := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi0, hi0⟩, ?_⟩
      simp only [hw, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
      norm_num
    have hnn : ∀ p ∈ E, 0 ≤ m p := fun p _ => by positivity
    calc (1 : ℝ) ≤ m (i0, i0) := by
          simp only [hm]
          have := hd i0 hi0
          have h' : (1 : ℝ) ≤ d i0 := by exact_mod_cast this
          nlinarith
      _ ≤ ∑ p ∈ E, m p := Finset.single_le_sum hnn hmem
  have hFsum : -(∑ p ∈ F, m p * (2 / ‖w p - 1‖)) ≤
      (∑ p ∈ F, (m p : ℂ) * ∑ n ∈ Finset.Ico N (2 * N + 1), w p ^ n).re := by
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpF := Finset.mem_filter.mp hp
    have hb := geom_bound (hwle p hpF.1) hpF.2 N
    have hmnn : 0 ≤ m p := by simp only [hm]; positivity
    have hre : |((m p : ℂ) * ∑ n ∈ Finset.Ico N (2 * N + 1), w p ^ n).re| ≤
        m p * (2 / ‖w p - 1‖) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmnn]
      exact mul_le_mul_of_nonneg_left hb hmnn
    linarith [(abs_le.mp hre).1]
  have hN : (0 : ℝ) ≤ N + 1 := by positivity
  nlinarith [hEsum, hE1, hFsum]

private theorem exists_large_power {ι : Type*} (S : Finset ι) (a : ι → ℂ) (d : ι → ℕ)
    (hd : ∀ i ∈ S, 1 ≤ d i) {i0 : ι} (hi0 : i0 ∈ S) {P K : ℝ} (hP : 0 ≤ P)
    (hPa : P < ‖a i0‖ ^ 2) (hK : 0 ≤ K) :
    ∃ n : ℕ, K * P ^ n < ‖∑ i ∈ S, (d i : ℂ) * a i ^ n‖ ^ 2 := by
  classical
  obtain ⟨i1, hi1, hmax⟩ := Finset.exists_max_image S (fun i => ‖a i‖) ⟨i0, hi0⟩
  set ρ := ‖a i1‖ with hρ
  have hρ0 : ‖a i0‖ ≤ ρ := hmax i0 hi0
  have hρpos : 0 < ρ := by
    have : 0 < ‖a i0‖ ^ 2 := lt_of_le_of_lt hP hPa
    have h' : 0 < ‖a i0‖ := by
      rcases (norm_nonneg (a i0)).lt_or_eq with h | h
      · exact h
      · rw [← h] at this; simp at this
    linarith
  set b : ι → ℂ := fun i => a i / (ρ : ℂ) with hb
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
  have hbn : ∀ i, ‖b i‖ = ‖a i‖ / ρ := fun i => by
    simp only [hb, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos]
  obtain ⟨C, hC⟩ := growth_aux S b d hd hi1 (fun i hi => by
      rw [hbn]; exact (div_le_one hρpos).mpr (hmax i hi))
    (by rw [hbn, div_self hρpos.ne'])
  set q := P / ρ ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by positivity)]
    exact lt_of_lt_of_le hPa (pow_le_pow_left₀ (norm_nonneg _) hρ0 2)
  -- choose `N`
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, K * q ^ N1 < 1 / 2 := by
    rcases hq0.lt_or_eq with hq0' | hq0'
    · obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * (K + 1)) by positivity)
        hq1
      refine ⟨N1, ?_⟩
      calc K * q ^ N1 ≤ (K + 1) * q ^ N1 := by nlinarith [pow_nonneg hq0 N1]
        _ < (K + 1) * (1 / (2 * (K + 1))) := by gcongr
        _ = 1 / 2 := by field_simp
    · exact ⟨1, by rw [← hq0']; simp⟩
  obtain ⟨N2, hN2⟩ := exists_nat_gt (2 * C)
  set N := max N1 N2 with hN
  have hsum := hC N
  -- some term in the window is at least `1 / 2`
  obtain ⟨n, hn, hbig⟩ : ∃ n ∈ Finset.Ico N (2 * N + 1),
      1 / 2 < ‖∑ i ∈ S, (d i : ℂ) * b i ^ n‖ ^ 2 := by
    by_contra! h
    have h1 : ∑ n ∈ Finset.Ico N (2 * N + 1), ‖∑ i ∈ S, (d i : ℂ) * b i ^ n‖ ^ 2 ≤
        ∑ n ∈ Finset.Ico N (2 * N + 1), (1 / 2 : ℝ) := Finset.sum_le_sum h
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * N + 1 - N = N + 1 by omega] at h1
    have hN2' : (N2 : ℝ) ≤ N := by exact_mod_cast le_max_right N1 N2
    push_cast at h1
    nlinarith
  refine ⟨n, ?_⟩
  have hnN : N ≤ n := (Finset.mem_Ico.mp hn).1
  have hKq : K * q ^ n < 1 / 2 := by
    have : q ^ n ≤ q ^ N1 := pow_le_pow_of_le_one hq0 hq1.le (le_trans (le_max_left _ _) hnN)
    nlinarith [mul_le_mul_of_nonneg_left this hK]
  have hsc : ∑ i ∈ S, (d i : ℂ) * a i ^ n = (ρ : ℂ) ^ n * ∑ i ∈ S, (d i : ℂ) * b i ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hb, div_pow]
    field_simp
  rw [hsc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos, mul_pow]
  have hPq : K * P ^ n = K * q ^ n * (ρ ^ n) ^ 2 := by
    rw [hq, div_pow, ← pow_mul, mul_comm 2 n, pow_mul]
    field_simp
  rw [hPq, mul_comm ((ρ ^ n) ^ 2)]
  have : 0 < (ρ ^ n) ^ 2 := by positivity
  nlinarith

end Growth

section Logarithms

variable {A : Type*} [CommRing A] [Algebra ℚ A]

open IsNilpotent in
private theorem exp_remainder' {x : A} (hx : IsNilpotent x) : x ^ 2 ∣ exp x - 1 - x := by
  obtain ⟨n, hn⟩ := hx
  rw [exp_eq_sum (pow_eq_zero_of_le (show n ≤ 2 + n by omega) hn), Finset.sum_range_add]
  have h2 : (∑ i ∈ Finset.range 2, ((i.factorial : ℚ)⁻¹) • x ^ i) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [h2, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
  rw [← Ideal.mem_span_singleton]
  apply Ideal.sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr (pow_dvd_pow _ (by omega)))

open IsNilpotent in
/-- A unipotent element of a commutative `ℚ`-algebra is an exponential of a nilpotent one. -/
private theorem exp_exists (v : A) {k : ℕ} (h : (v - 1) ^ k = 0) :
    ∃ x, IsNilpotent x ∧ exp x = v := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero] at h
    exact ⟨0, ⟨1, pow_one _⟩, (subsingleton_of_zero_eq_one h.symm).elim _ _⟩
  | succ k ih =>
    by_cases hk : k = 0
    · subst k; rw [pow_one, sub_eq_zero] at h
      exact ⟨0, ⟨1, pow_one _⟩, by rw [h, exp_zero]⟩
    have hn : IsNilpotent (v - 1) := ⟨_, h⟩
    let w := exp (-(v - 1)) * v
    have hd : (v - 1) ^ 2 ∣ w - 1 := by
      have hu := exp_neg_mul_exp_self hn
      have hh : (v - 1) ^ 2 ∣ v - exp (v - 1) := by
        have h' := dvd_neg.mpr (exp_remainder' hn)
        convert! h' using 1; abel
      have he : w - 1 = exp (-(v - 1)) * (v - exp (v - 1)) := by rw [mul_sub, hu]
      rw [he]; exact dvd_mul_of_dvd_right hh _
    have hv : (w - 1) ^ k = 0 := by
      apply zero_dvd_iff.mp
      rw [← h]
      exact dvd_trans (pow_dvd_pow _ (show k + 1 ≤ 2 * k by omega))
        (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hd _)
    obtain ⟨y, hy, he⟩ := ih w hv
    refine ⟨v - 1 + y, (Commute.all _ _).isNilpotent_add hn hy, ?_⟩
    rw [exp_add_of_commute (Commute.all _ _) hn hy, he]
    unfold w
    rw [← mul_assoc, exp_mul_exp_neg_self hn, one_mul]

end Logarithms

section Complement

/-- Complete a finite family of integer vectors to a rational spanning family, with no
nonzero integer combination of the new vectors in the rational span of the old ones. -/
private theorem exists_complement {r s : ℕ} (z : Fin r → Fin s → ℤ) :
    ∃ (q : ℕ) (y : Fin q → Fin s → ℤ),
      Submodule.span ℚ (Set.range (fun j => fun i => (z j i : ℚ)) ∪
        Set.range (fun k => fun i => (y k i : ℚ))) = ⊤ ∧
      ∀ b : Fin q → ℤ, (fun i => ((∑ k, b k • y k) i : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun j => fun i => (z j i : ℚ))) → b = 0 := by
  classical
  set Z := Submodule.span ℚ (Set.range (fun j => fun i => (z j i : ℚ))) with hZ
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Z
  set q := finrank ℚ W
  let bW := Module.finBasis ℚ W
  set y' : Fin q → Fin s → ℚ := fun k => (bW k : Fin s → ℚ) with hy'
  set den : Fin q → ℕ := fun k => ∏ i, (y' k i).den with hden
  have hden0 : ∀ k, 0 < den k := fun k => Finset.prod_pos fun i _ => (y' k i).den_pos
  have intg (t : ℚ) (m : ℕ) (ht : t.den ∣ m) : ∃ n : ℤ, (n : ℚ) = t * m := by
    obtain ⟨c, hc⟩ := ht
    exact ⟨t.num * c, by rw [hc]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]⟩
  choose y hy using fun k i => intg (y' k i) (den k)
    (Finset.dvd_prod_of_mem (fun i => (y' k i).den) (Finset.mem_univ i))
  have hyq : ∀ k, (fun i => (y k i : ℚ)) = (den k : ℚ) • y' k := fun k => by
    funext i; rw [hy, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hspanW : Submodule.span ℚ (Set.range (fun k => fun i => (y k i : ℚ))) = W := by
    have h1 : Submodule.span ℚ (Set.range y') = W := by
      have := bW.span_eq
      rw [← Submodule.map_subtype_top W, ← this, Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← h1]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      show (fun i => (y k i : ℚ)) ∈ _
      rw [hyq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      show y' k ∈ _
      have : y' k = ((den k : ℚ))⁻¹ • (fun i => (y k i : ℚ)) := by
        rw [hyq, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (hden0 k).ne'), one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨q, y, ?_, ?_⟩
  · rw [Submodule.span_union, hspanW]
    exact hW.sup_eq_top
  · intro b hb
    have hbW : (fun i => ((∑ k, b k • y k) i : ℚ)) ∈ W := by
      rw [← hspanW]
      have : (fun i => ((∑ k, b k • y k) i : ℚ)) = ∑ k, (b k : ℚ) • (fun i => (y k i : ℚ)) := by
        funext i; simp [Finset.sum_apply]
      rw [this]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have h0 : (fun i => ((∑ k, b k • y k) i : ℚ)) = 0 := by
      have := hW.inf_eq_bot
      rw [Submodule.eq_bot_iff] at this
      exact this _ (Submodule.mem_inf.mpr ⟨hb, hbW⟩)
    have h1 : ∑ k, ((b k : ℚ) * den k) • bW k = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
      rw [← h0]
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
        Pi.smul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hy]; simp only [hy']; ring
    have h2 := Fintype.linearIndependent_iff.mp bW.linearIndependent _ h1
    funext k
    have := h2 k
    rw [mul_eq_zero] at this
    rcases this with h | h
    · exact_mod_cast h
    · exact absurd h (by exact_mod_cast (hden0 k).ne')

end Complement

section Discrete

private theorem injective_of_discrete {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Ψ : (Fin q → ℝ) →ₗ[ℝ] E)
    (hZ : ∀ b : Fin q → ℤ, Ψ (fun k => (b k : ℝ)) = 0 → b = 0)
    (hfin : Set.Finite {x | ∃ b : Fin q → ℤ, Ψ (fun k => (b k : ℝ)) = x ∧ ‖x‖ ≤ 1}) :
    Function.Injective Ψ := by
  classical
  set v : Fin q → E := fun k => Ψ (Pi.single k 1) with hv
  have hΨ : ∀ t : Fin q → ℝ, Ψ t = ∑ k, t k • v k := by
    intro t
    conv_lhs => rw [show t = ∑ k, t k • (Pi.single k 1 : Fin q → ℝ) by
      funext i; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    simp only [map_smul, hv]
  have hvZ : LinearIndependent ℤ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have h1 : Ψ (fun k => (c k : ℝ)) = 0 := by
      rw [hΨ, ← hc]
      exact Finset.sum_congr rfl fun k _ => (Int.cast_smul_eq_zsmul ℝ (c k) (v k))
    exact congrFun (hZ c h1)
  -- discreteness of the integer span
  set F := {x | ∃ b : Fin q → ℤ, Ψ (fun k => (b k : ℝ)) = x ∧ ‖x‖ ≤ 1} with hF
  have hmemH : ∀ h ∈ Submodule.span ℤ (Set.range v), ∃ b : Fin q → ℤ,
      Ψ (fun k => (b k : ℝ)) = h := by
    intro h hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hh
    exact ⟨c, by rw [hΨ]; exact Finset.sum_congr rfl fun k _ =>
      (Int.cast_smul_eq_zsmul ℝ (c k) (v k))⟩
  obtain ⟨ε, hε, hεF⟩ : ∃ ε > 0, ∀ x ∈ F, x ≠ 0 → ε ≤ ‖x‖ := by
    set G := (hfin.toFinset.filter (fun x => x ≠ 0)).image (fun x => ‖x‖) with hG
    by_cases hGe : G.Nonempty
    · refine ⟨G.min' hGe, ?_, fun x hx hx0 => G.min'_le _ ?_⟩
      · obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp (G.min'_mem hGe)
        rw [← hy']
        exact norm_pos_iff.mpr (Finset.mem_filter.mp hy).2
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
          ⟨hfin.mem_toFinset.mpr hx, hx0⟩, rfl⟩
    · refine ⟨1, one_pos, fun x hx hx0 => ?_⟩
      exact absurd ⟨‖x‖, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
        ⟨hfin.mem_toFinset.mpr hx, hx0⟩, rfl⟩⟩ hGe
  have hdisc : DiscreteTopology (Submodule.span ℤ (Set.range v)) := by
    apply discreteTopology_of_isOpen_singleton_zero
    rw [Metric.isOpen_singleton_iff]
    refine ⟨min ε 1, lt_min hε one_pos, fun y hy => ?_⟩
    rw [dist_zero_right] at hy
    by_contra hy0
    have hy0' : (y : E) ≠ 0 := fun h => hy0 (Subtype.ext h)
    obtain ⟨b, hb⟩ := hmemH y y.2
    have hyF : (y : E) ∈ F := ⟨b, hb, by
      have : ‖(y : E)‖ < 1 := lt_of_lt_of_le hy (min_le_right _ _)
      exact this.le⟩
    have := hεF _ hyF hy0'
    have h2 : ‖(y : E)‖ < ε := lt_of_lt_of_le hy (min_le_left _ _)
    exact absurd this (not_le.mpr h2)
  have hrank := Real.finrank_eq_int_finrank_of_discrete hdisc
  have hvR : LinearIndependent ℝ v := by
    rw [linearIndependent_iff_card_eq_finrank_span, hrank]
    exact (finrank_span_eq_card hvZ).symm
  intro t t' htt
  have h0 : ∑ k, (t k - t' k) • v k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hΨ, htt, sub_self]
  funext k
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hvR _ h0 k)

end Discrete

section Complete

variable {B : Type*} [CommRing B] {s D : ℕ} (ρ : B →+* Matrix (Fin D) (Fin D) ℚ) (u : Fin s → Bˣ)

private theorem trace_growth {P : ℚ} (hP : 0 ≤ P) {g : Fin s → ℤ} {χ0 : Fin s → ℂ}
    (hχ0 : χ0 ∈ wts (cφ ρ) u) (hbig : (P : ℝ) < ‖cpow χ0 g‖ ^ 2) :
    ∃ n : ℕ, P ^ n * (D : ℚ) ^ 2 < (Matrix.trace (mat ρ u g ^ n)) ^ 2 := by
  have hd : ∀ χ ∈ wts (cφ ρ) u, 1 ≤ finrank ℂ (V (cφ ρ) u χ) := fun χ hχ => by
    have := (mem_wts (cφ ρ) u).mp hχ
    exact Nat.one_le_iff_ne_zero.mpr (fun h => this (Submodule.finrank_eq_zero.mp h))
  obtain ⟨n, hn⟩ := exists_large_power (wts (cφ ρ) u) (fun χ => cpow χ g)
    (fun χ => finrank ℂ (V (cφ ρ) u χ)) hd hχ0 (by exact_mod_cast hP) hbig
    (show (0 : ℝ) ≤ (D : ℝ) ^ 2 by positivity)
  refine ⟨n, ?_⟩
  rw [← trace_mat_pow ρ u g n] at hn
  have h1 : ‖((Matrix.trace (mat ρ u g ^ n) : ℚ) : ℂ)‖ ^ 2 =
      (((Matrix.trace (mat ρ u g ^ n) : ℚ) : ℝ)) ^ 2 := by
    simp [Complex.norm_ratCast, sq_abs]
  rw [h1] at hn
  have : ((P ^ n * (D : ℚ) ^ 2 : ℚ) : ℝ) < (((Matrix.trace (mat ρ u g ^ n)) ^ 2 : ℚ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

private theorem norm_cpow_eq_exp {χ : Fin s → ℂ} (hχ : ∀ i, χ i ≠ 0) (e : Fin s → ℤ) :
    ‖cpow χ e‖ = Real.exp (∑ i, (e i : ℝ) * Real.log ‖χ i‖) := by
  rw [cpow, norm_prod, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_zpow, ← Real.rpow_intCast, Real.rpow_def_of_pos (norm_pos_iff.mpr (hχ i)), mul_comm]

private theorem wp_integral (hint : ∀ i, IsIntegral ℤ (u i : B) ∧ IsIntegral ℤ ((u i)⁻¹ : Bˣ).val)
    (e : Fin s → ℤ) : IsIntegral ℤ (wp u e : B) := by
  classical
  have key : ∀ S : Finset (Fin s), IsIntegral ℤ ((∏ i ∈ S, u i ^ e i : Bˣ) : B) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using isIntegral_one
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Units.val_mul]
      refine IsIntegral.mul ?_ ih
      rcases Int.eq_nat_or_neg (e a) with ⟨n, hn | hn⟩
      · rw [hn, zpow_natCast, Units.val_pow_eq_pow_val]; exact (hint a).1.pow n
      · rw [hn, _root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
        exact (hint a).2.pow n
  exact key Finset.univ

end Complete

section Main

variable {B : Type*} [CommRing B] {s D : ℕ} (u : Fin s → Bˣ)

/-- A finite family of units of a commutative ring, integral over `ℤ` with inverses
integral over `ℤ`, has a certificate if it remains multiplicatively independent under
`leftMulMatrix bC ∘ π` for a ring map `π` to a finite-dimensional commutative `ℚ`-algebra
with basis `bC`. -/
theorem complete {C : Type*} [CommRing C] [Algebra ℚ C] (bC : Basis (Fin D) ℚ C) (π : B →+* C)
    (hint : ∀ i, IsIntegral ℤ (u i : B) ∧ IsIntegral ℤ ((u i)⁻¹ : Bˣ).val)
    (hind : ∀ e, mat ((Algebra.leftMulMatrix bC).toRingHom.comp π) u e = 1 → e = 0) :
    Nonempty (Cert (mat ((Algebra.leftMulMatrix bC).toRingHom.comp π) u)) := by
  classical
  set ρ := (Algebra.leftMulMatrix bC).toRingHom.comp π with hρ
  have hint' : ∀ e, IsIntegral ℤ (mat ρ u e) := fun e =>
    (wp_integral u hint e).map ρ.toIntAlgHom
  set Φ := wts (cφ ρ) u with hΦ
  -- the lattice of exponents whose weights all have norm one
  let Lam : Submodule ℤ (Fin s → ℤ) :=
    { carrier := {e | ∀ χ ∈ Φ, ‖cpow χ e‖ = 1}
      add_mem' := fun {a b} ha hb χ hχ => by
        simp only [Set.mem_ofPred_eq] at ha hb
        rw [cpow_add (cpow_ne_zero_of_mem ρ u hχ), norm_mul, ha χ hχ, hb χ hχ, one_mul]
      zero_mem' := fun χ hχ => by simp [cpow]
      smul_mem' := fun c a ha χ hχ => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [cpow_zsmul (cpow_ne_zero_of_mem ρ u hχ), norm_zpow, ha χ hχ, _root_.one_zpow] }
  obtain ⟨r, bL⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin s)) Lam
  set lam : Fin r → Fin s → ℤ := fun j => (bL j : Fin s → ℤ) with hlam
  have hlamL : ∀ j, ∀ χ ∈ Φ, ‖cpow χ (lam j)‖ = 1 := fun j => (bL j).2
  choose N hN hNe using fun j => periodic_of_norm_one ρ u hint' (hlamL j)
  set z : Fin r → Fin s → ℤ := fun j => (N j : ℤ) • lam j with hz
  have hzu : ∀ j, IsNilpotent (mat ρ u (z j) - 1) := fun j =>
    unipotent_of_weights ρ u _ (hNe j)
  -- logarithms in `C`
  have hCnil : ∀ j, ∃ k, (π (wp u (z j) : B) - 1) ^ k = 0 := by
    intro j
    obtain ⟨k, hk⟩ := hzu j
    refine ⟨k, Algebra.leftMulMatrix_injective bC ?_⟩
    rw [map_pow, map_sub, map_one, map_zero]
    exact hk
  choose x hx hxexp using fun j => (hCnil j).elim fun k hk => exp_exists _ hk
  set L : Fin r → Matrix (Fin D) (Fin D) ℚ := fun j => Algebra.leftMulMatrix bC (x j) with hL
  have hLexp : ∀ j, IsNilpotent.exp (L j) = mat ρ u (z j) := fun j => by
    rw [hL, ← IsNilpotent.map_exp (hx j), hxexp j]; rfl
  -- the complement
  obtain ⟨q, y, hspan, hcompl⟩ := exists_complement z
  -- elements of `Lam` lie in the rational span of `z`
  have hLamZ : ∀ e ∈ Lam, (fun i => (e i : ℚ)) ∈
      Submodule.span ℚ (Set.range (fun j => fun i => (z j i : ℚ))) := by
    intro e he
    have hrepr := bL.sum_repr ⟨e, he⟩
    have h1 : (fun i => (e i : ℚ)) =
        ∑ j, ((bL.repr ⟨e, he⟩ j : ℚ) / N j) • (fun i => (z j i : ℚ)) := by
      funext i
      have h2 := congrArg (fun w : Lam => (((w : Fin s → ℤ) i : ℤ) : ℚ)) hrepr
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Int.cast_sum, Int.cast_mul] at h2
      rw [← h2]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hz, Int.cast_mul,
        Int.cast_natCast]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hNj : (N j : ℚ) ≠ 0 := by exact_mod_cast (hN j).ne'
      field_simp
      ring
    rw [h1]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- bounds
  set R : Fin q → ℚ := fun k =>
    max (max (entrySum (mat ρ u (y k))) (entrySum (mat ρ u (-y k)))) 1 with hR
  have hR1 : ∀ k, 1 ≤ R k := fun k => le_max_right _ _
  set P : ℚ := ∏ k, R k with hP
  have hP1 : 1 ≤ P := by
    calc (1 : ℚ) = ∏ _k : Fin q, (1 : ℚ) := by simp
      _ ≤ P := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun k _ => hR1 k
  have hP0 : (0 : ℚ) ≤ P := le_trans zero_le_one hP1
  -- the logarithmic map
  let Ψ : (Fin q → ℝ) →ₗ[ℝ] (Φ → ℝ) :=
    { toFun := fun t χ => ∑ i, (∑ k, t k * (y k i : ℝ)) * Real.log ‖(χ : Fin s → ℂ) i‖
      map_add' := fun t t' => by
        funext χ
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c t => by
        funext χ
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring }
  have hΨc : ∀ (b : Fin q → ℤ) (χ : Φ), Ψ (fun k => (b k : ℝ)) χ =
      Real.log ‖cpow χ.1 (∑ k, b k • y k)‖ := by
    intro b χ
    rw [norm_cpow_eq_exp (cpow_ne_zero_of_mem ρ u χ.2), Real.log_exp]
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul]
  have hZ : ∀ b : Fin q → ℤ, Ψ (fun k => (b k : ℝ)) = 0 → b = 0 := by
    intro b hb
    apply hcompl b
    apply hLamZ
    intro χ hχ
    have h1 := congrFun hb ⟨χ, hχ⟩
    rw [hΨc] at h1
    exact Real.eq_one_of_pos_of_log_eq_zero
      (norm_pos_iff.mpr (cpow_ne_zero' (cpow_ne_zero_of_mem ρ u hχ) _)) h1
  have hfin : Set.Finite {v | ∃ b : Fin q → ℤ, Ψ (fun k => (b k : ℝ)) = v ∧ ‖v‖ ≤ 1} := by
    obtain ⟨X, hX, hmem⟩ := eig_in_finite ρ u hint' (R := Real.exp 1) (Real.exp_pos 1).le
    refine (Set.Finite.pi (t := fun _ : Φ => (fun w : ℂ => Real.log ‖w‖) '' X)
      (fun _ => hX.image _)).subset ?_
    rintro v ⟨b, rfl, hv⟩ χ -
    refine ⟨cpow χ.1 (∑ k, b k • y k), hmem _ ?_ χ.1 χ.2, (hΨc b χ).symm⟩
    intro χ' hχ'
    have h1 : ‖Ψ (fun k => (b k : ℝ)) ⟨χ', hχ'⟩‖ ≤ 1 := (norm_le_pi_norm (Ψ _) ⟨χ', hχ'⟩).trans hv
    rw [Real.norm_eq_abs, hΨc] at h1
    have hpos := norm_pos_iff.mpr (cpow_ne_zero' (cpow_ne_zero_of_mem ρ u hχ') (∑ k, b k • y k))
    calc ‖cpow χ' (∑ k, b k • y k)‖ = Real.exp (Real.log ‖cpow χ' (∑ k, b k • y k)‖) :=
          (Real.exp_log hpos).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp h1).2
  have hinj := injective_of_discrete Ψ hZ hfin
  obtain ⟨K, hK, hanti⟩ := Ψ.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hinj)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hKt : ∀ t, ‖t‖ ≤ (K : ℝ) * ‖Ψ t‖ := fun t => by
    simpa using hanti.le_mul_dist t 0
  have hlogP : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast hP1)
  obtain ⟨T, hT⟩ := exists_nat_gt ((K : ℝ) * (Real.log (P : ℝ) / 2 + 1))
  have hT0 : 0 < T := by
    have : (0 : ℝ) < T := lt_of_le_of_lt (by positivity) hT
    exact_mod_cast this
  refine ⟨{ r := r, q := q, z := z, L := L, y := y, R := R, T := T
            nil := fun j => (hx j).map (Algebra.leftMulMatrix bC)
            comm := fun j k => (Commute.all (x j) (x k)).map (Algebra.leftMulMatrix bC)
            exp := hLexp
            indep := ?_
            span := hspan
            bound := fun k => ⟨le_trans (le_max_left _ _) (le_max_left _ _),
              le_trans (le_max_right _ _) (le_max_left _ _)⟩
            Tpos := hT0
            net := ?_ }⟩
  · -- linear independence of the logarithms
    refine Fintype.linearIndependent_iff.mpr fun g hg j => ?_
    set m : ℕ := ∏ j, (g j).den with hm
    have hm0 : 0 < m := Finset.prod_pos fun j _ => (g j).den_pos
    have intg (t : ℚ) (ht : t.den ∣ m) : ∃ n : ℤ, (n : ℚ) = t * m := by
      obtain ⟨c, hc⟩ := ht
      exact ⟨t.num * c, by rw [hc]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]⟩
    choose a ha using fun j => intg (g j) (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    have hsum : ∑ j, (a j : ℚ) • L j = 0 := by
      have : ∑ j, (a j : ℚ) • L j = (m : ℚ) • ∑ j, g j • L j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha, smul_smul, mul_comm]
      rw [this, hg, smul_zero]
    have hmat := mat_sum_exp ρ u z L (fun j => (hx j).map (Algebra.leftMulMatrix bC))
      (fun j k => (Commute.all (x j) (x k)).map (Algebra.leftMulMatrix bC)) hLexp a
    rw [hsum, IsNilpotent.exp_zero] at hmat
    have h0 := hind _ hmat
    have h1 : ∑ j, (a j * N j) • bL j = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hz, hlam, smul_smul]
    have h2 := Fintype.linearIndependent_iff.mp bL.linearIndependent _ h1 j
    have h3 : a j = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h (by exact_mod_cast (hN j).ne')
    have h4 : g j * m = 0 := by rw [← ha, h3, Int.cast_zero]
    rcases mul_eq_zero.mp h4 with h | h
    · exact h
    · exact absurd h (by exact_mod_cast hm0.ne')
  · -- the net
    rintro c hc ⟨k0, hk0⟩
    set t : Fin q → ℝ := fun k => (c k : ℝ) with ht
    have hnorm : (T : ℝ) ≤ ‖t‖ := by
      have := norm_le_pi_norm t k0
      rw [Real.norm_eq_abs, ht] at this
      have h' : |(c k0 : ℝ)| = T := by rw [← Int.cast_abs, hk0]; push_cast; rfl
      rw [h'] at this
      exact this
    have hbig : Real.log (P : ℝ) / 2 + 1 < ‖Ψ t‖ := by
      have h1 := (hnorm.trans (hKt t))
      have h2 : (K : ℝ) * (Real.log (P : ℝ) / 2 + 1) < K * ‖Ψ t‖ := lt_of_lt_of_le hT h1
      exact lt_of_mul_lt_mul_left h2 hK'.le
    obtain ⟨χ, hχbig⟩ : ∃ χ : Φ, Real.log (P : ℝ) / 2 < |Ψ t χ| := by
      by_contra! h
      have : ‖Ψ t‖ ≤ Real.log (P : ℝ) / 2 :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun χ => by
          rw [Real.norm_eq_abs]; exact h χ
      linarith
    rw [ht, hΨc] at hχbig
    set g := ∑ k, c k • y k with hg
    have hχne := cpow_ne_zero_of_mem ρ u χ.2
    have hpos := norm_pos_iff.mpr (cpow_ne_zero' hχne g)
    have hPpos : (0 : ℝ) < P := by exact_mod_cast lt_of_lt_of_le zero_lt_one hP1
    have hsq : ∀ w : ℝ, 0 < w → Real.log (P : ℝ) / 2 < Real.log w → (P : ℝ) < w ^ 2 := by
      intro w hw hl
      have : Real.log (P : ℝ) < Real.log (w ^ 2) := by
        rw [Real.log_pow]; push_cast; linarith
      exact (Real.log_lt_log_iff hPpos (by positivity)).mp this
    rcases le_or_gt 0 (Real.log ‖cpow χ.1 g‖) with hl | hl
    · rw [abs_of_nonneg hl] at hχbig
      obtain ⟨n, hn⟩ := trace_growth ρ u hP0 χ.2 (hsq _ hpos hχbig)
      exact ⟨n, Or.inl hn⟩
    · rw [abs_of_neg hl] at hχbig
      have h1 : Real.log ‖cpow χ.1 (-g)‖ = -Real.log ‖cpow χ.1 g‖ := by
        rw [cpow_neg hχne, norm_inv, Real.log_inv]
      have hpos' := norm_pos_iff.mpr (cpow_ne_zero' hχne (-g))
      obtain ⟨n, hn⟩ := trace_growth ρ u hP0 χ.2 (hsq _ hpos' (by rw [h1]; exact hχbig))
      exact ⟨n, Or.inr hn⟩

end Main


end MathlibExt.GroupTheory.MetabelianConjugacy.Internal.UnitIndependence
