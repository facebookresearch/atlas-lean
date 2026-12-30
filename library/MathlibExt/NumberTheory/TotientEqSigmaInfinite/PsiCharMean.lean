/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.BilinearSieve
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.PolyaVinogradov

/-!
# Mean values of von Mangoldt and prime character sums over prime moduli

The mean value estimates for von Mangoldt and log-weighted prime sums over nonprincipal characters
of prime moduli are formalized here. Credits: Vaughan's identity, the Pólya–Vinogradov bound and
the bilinear large sieve.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open Finset

/-- Prime powers contribute little: for a Dirichlet character `χ` and `x : ℕ`,
`‖∑_{p ≤ x} χ(p) log p - ∑_{n ≤ x} χ(n) Λ(n)‖ ≤ 2 √x (log x)²`. -/
theorem thetaChar_sub_psiChar {r : ℕ} (χ : DirichletCharacter ℂ r) (x : ℕ) :
    ‖∑ p ∈ (range (x + 1)).filter Nat.Prime, χ p * ((Real.log p : ℝ) : ℂ) -
        ∑ n ∈ range (x + 1), χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
      2 * Real.sqrt x * Real.log x ^ 2 := by
  rw [norm_sub_rev]
  calc
    _ ≤ Chebyshev.psi x - Chebyshev.theta x := by
      rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
        ← Nat.range_succ_eq_Icc_zero, sum_filter, sum_filter, ← sum_sub_distrib,
        ← sum_sub_distrib]
      apply norm_sum_le_of_le
      intro n _
      by_cases hn : n.Prime
      · simp [hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
      · simp only [hn, ite_false, sub_zero, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
    _ ≤ _ := by
      by_cases hx : 3 ≤ x
      · have hx' : (3 : ℝ) ≤ x := by exact_mod_cast hx
        have hlog : 1 ≤ Real.log x :=
          (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_three.le.trans hx')
        exact (Chebyshev.psi_sub_theta_le ((by norm_num : (1 : ℝ) ≤ 3).trans hx')).trans
          (mul_le_mul_of_nonneg_left (le_self_pow₀ hlog (by decide)) (by positivity))
      · rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
        have hz (n : ℕ) (hn : n ∈ (Ioc 0 x).filter (fun n => ¬n.Prime)) :
            ArithmeticFunction.vonMangoldt n = 0 := by
          obtain ⟨hn, hnp⟩ := mem_filter.mp hn
          have hn2 : n ≠ 2 := fun h => hnp (h.symm ▸ Nat.prime_two)
          obtain ⟨hn0, hnx⟩ := mem_Ioc.mp hn
          rw [show n = 1 by omega, ArithmeticFunction.vonMangoldt_apply_one]
        rw [sum_eq_zero hz]
        positivity

section

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

-- We work with Dirichlet convolutions so that the two short factors can be summed
-- separately before applying Pólya–Vinogradov.
private noncomputable def short (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

private noncomputable def long (U : ℕ) (f : ArithmeticFunction ℝ) := f - short U f

private lemma long_apply (U n : ℕ) (f : ArithmeticFunction ℝ) :
    long U f n = if U < n then f n else 0 := by
  change f n - (if n ≤ U then f n else 0) = _
  split_ifs <;> first | omega | simp

-- The short Λ term allows this convolution identity to hold even below the cutoff.
private lemma vaughan_all (U : ℕ) :
    vonMangoldt = short U vonMangoldt + short U μ * log -
      short U μ * (short U vonMangoldt * ζ) + long U vonMangoldt * (long U μ * ζ) := by
  unfold long
  rw [sub_mul (μ : ArithmeticFunction ℝ), coe_moebius_mul_coe_zeta,
    ← vonMangoldt_mul_zeta]
  ring

private noncomputable def twisted {r : ℕ} (χ : DirichletCharacter ℂ r)
    (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => χ n * (f n : ℂ), by simp⟩

private noncomputable def psi {r : ℕ} (χ : DirichletCharacter ℂ r) (x : ℕ)
    (f : ArithmeticFunction ℝ) : ℂ := ∑ n ∈ Ioc 0 x, χ n * (f n : ℂ)

private lemma psi_conv {r : ℕ} (χ : DirichletCharacter ℂ r) (x : ℕ)
    (f g : ArithmeticFunction ℝ) :
    psi χ x (f * g) = ∑ n ∈ Ioc 0 x, (twisted χ f * twisted χ g) n := by
  refine sum_congr rfl fun n _ => ?_
  simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, mul_sum, Complex.ofReal_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, map_mul, mul_mul_mul_comm]
  rfl

private lemma psi_mul {r : ℕ} (χ : DirichletCharacter ℂ r) (x : ℕ)
    (f g : ArithmeticFunction ℝ) :
    psi χ x (f * g) = ∑ m ∈ Ioc 0 x, χ m * (f m : ℂ) * psi χ (x / m) g := by
  rw [psi_conv, sum_Ioc_mul_eq_sum_sum]
  rfl

private lemma range_eq_Ioc_sum (x : ℕ) (f : ℕ → ℂ) (hf : f 0 = 0) :
    ∑ n ∈ range (x + 1), f n = ∑ n ∈ Ioc 0 x, f n := by
  symm
  apply sum_subset (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2))
  intro n hn h
  have he : n = 0 := by simp only [mem_range, mem_Ioc] at hn h; omega
  exact he ▸ hf

private lemma short_bound {r : ℕ} (χ : DirichletCharacter ℂ r) (U x : ℕ)
    (f : ArithmeticFunction ℝ) (g : ℕ → ℂ) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hf : ∀ n ≤ x, |f n| ≤ H) (hg : ∀ n ∈ Ioc 0 x, ‖g n‖ ≤ B) :
    ‖∑ n ∈ Ioc 0 x, χ n * (short U f n : ℂ) * g n‖ ≤ U * H * B := by
  have hs : Ioc 0 (min U x) ⊆ Ioc 0 x := Ioc_subset_Ioc_right (min_le_right ..)
  rw [← sum_subset hs (by
    intro n hn h
    have hnu : ¬ n ≤ U := fun h' => h (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,
      le_min h' (mem_Ioc.mp hn).2⟩)
    simp [short, hnu])]
  calc
    _ ≤ ∑ _n ∈ Ioc 0 (min U x), H * B := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
      have hnu := (mem_Ioc.mp hn).2.trans (min_le_left U x)
      simp only [short, coe_mk, ite_eq_left hnu, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)).trans
        (hf n (mem_Ioc.mp (hs hn)).2)) (hg n (hs hn)) (norm_nonneg _) hH
    _ ≤ _ := by
      rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, ← mul_assoc]
      gcongr
      exact min_le_left ..

private lemma mangoldt_log_bound {x : ℕ} {L : ℝ} (hx : 1 + Real.log (x + 1) ≤ L)
    (n : ℕ) (hn : n ≤ x) : |vonMangoldt n| ≤ L := by
  rw [abs_of_nonneg vonMangoldt_nonneg]
  have hlog := Real.log_natCast_nonneg (x + 1)
  push_cast at hlog
  rcases eq_or_ne n 0 with rfl | h
  · rw [ArithmeticFunction.map_zero]; linarith
  apply vonMangoldt_le_log.trans
  exact (Real.log_le_log (by positivity)
    (show (n : ℝ) ≤ x + 1 by exact_mod_cast Nat.le_succ_of_le hn)).trans (by linarith)

private lemma moebius_bound (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := n))

private lemma pzeta_bound {r Q x : ℕ} (hr : r.Prime) (hrQ : r ≤ Q) (hQx : Q ≤ x)
    (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1) {L : ℝ} (hx : 1 + Real.log (x + 1) ≤ L)
    (y : ℕ) : ‖psi χ y ζ‖ ≤ Real.sqrt Q * L := by
  have h : Ico 1 (1 + y) = Ioc 0 y := by ext; simp; omega
  have hs := polya_vinogradov_prime hr χ hχ 1 y
  rw [h] at hs
  have he : psi χ y ζ = ∑ n ∈ Ioc 0 y, χ n := by
    refine sum_congr rfl fun n hn => ?_
    simp [natCoe_apply, zeta_apply, (mem_Ioc.mp hn).1.ne']
  rw [he]
  have hL := Real.log_le_log (show 0 < (r : ℝ) by exact_mod_cast hr.pos)
    (show (r : ℝ) ≤ x + 1 by exact_mod_cast Nat.le_succ_of_le (hrQ.trans hQx))
  exact hs.trans (mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hrQ))
    (by linarith) (by have := Real.log_natCast_nonneg r; linarith) (by positivity))

private lemma plog_bound {r Q x : ℕ} (hr : r.Prime) (hrQ : r ≤ Q) (hQx : Q ≤ x)
    (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1) {L : ℝ} (hx : 1 + Real.log (x + 1) ≤ L)
    (y : ℕ) (hy : y ≤ x) : ‖psi χ y log‖ ≤ 2 * Real.sqrt Q * L * L := by
  have h := polya_vinogradov_log hr χ hχ y
  rw [range_eq_Ioc_sum y _ (by simp)] at h
  have hL := Real.log_le_log (show 0 < (r : ℝ) by exact_mod_cast hr.pos)
    (show (r : ℝ) ≤ x + 1 by exact_mod_cast Nat.le_succ_of_le (hrQ.trans hQx))
  have h₀ := Real.log_natCast_nonneg r
  have h₁ := Real.log_natCast_nonneg (y + 1)
  push_cast at h₁
  have hL' : 0 ≤ L := by linarith
  have hyl := Real.log_le_log (by positivity) (show (y : ℝ) + 1 ≤ x + 1 by gcongr)
  refine h.trans ?_
  gcongr <;> linarith

private noncomputable def remainder (U : ℕ) :=
  long U vonMangoldt * (long U μ * ζ)

private lemma psi_decomp {r : ℕ} (χ : DirichletCharacter ℂ r) (x U : ℕ) :
    psi χ x vonMangoldt = psi χ x (short U vonMangoldt) + psi χ x (short U μ * log) -
      psi χ x (short U μ * (short U vonMangoldt * ζ)) + psi χ x (remainder U) := by
  conv_lhs => rw [vaughan_all U]
  simp only [psi, remainder, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  have sub (f g : ArithmeticFunction ℝ) : (f - g) n = f n - g n := rfl
  simp only [_root_.add_apply, sub, Complex.ofReal_add, Complex.ofReal_sub,
    mul_add, mul_sub]

private lemma linear_bound {r Q x U : ℕ} (hr : r.Prime) (hrQ : r ≤ Q) (hQx : Q ≤ x)
    (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1) {L : ℝ} (hx : 1 + Real.log (x + 1) ≤ L)
    (hL : 1 ≤ L) (hU : 1 ≤ (U : ℝ)) (hu : (U : ℝ) ^ 2 * Real.sqrt Q ≤ Real.sqrt x) :
    ‖psi χ x vonMangoldt‖ ≤ 4 * Real.sqrt x * L ^ 2 + ‖psi χ x (remainder U)‖ := by
  have hq : 1 ≤ Real.sqrt Q := Real.one_le_sqrt.mpr (by exact_mod_cast hr.one_lt.le.trans hrQ)
  have h0 : 0 ≤ L := by linarith
  have h1 : ‖psi χ x (short U vonMangoldt)‖ ≤ U * L * (1 : ℝ) := by
    simpa only [psi, mul_one] using short_bound χ U x vonMangoldt (fun _ => 1)
      h0 zero_le_one (mangoldt_log_bound hx) (fun _ _ => (norm_one (α := ℂ)).le)
  have h2 : ‖psi χ x (short U μ * log)‖ ≤ U * (1 : ℝ) * (2 * Real.sqrt Q * L * L) := by
    rw [psi_mul]
    exact short_bound χ U x _ _ zero_le_one (by positivity) (fun n _ => moebius_bound n)
      (fun n _ => plog_bound hr hrQ hQx χ hχ hx _ (Nat.div_le_self _ _))
  have h3 : ‖psi χ x (short U μ * (short U vonMangoldt * ζ))‖ ≤
      U * (1 : ℝ) * (U * L * (Real.sqrt Q * L)) := by
    rw [psi_mul]
    refine short_bound χ U x _ _ zero_le_one (by positivity) (fun n _ => moebius_bound n)
      (fun n _ => ?_)
    rw [psi_mul]
    exact short_bound χ U _ _ _ h0 (by positivity)
      (fun m hm => mangoldt_log_bound hx m (hm.trans (Nat.div_le_self x n)))
      (fun _ _ => pzeta_bound hr hrQ hQx χ hχ hx _)
  rw [psi_decomp χ x U]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_sub_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans ?_)
  calc
    _ ≤ (U : ℝ) * L * (U * Real.sqrt Q * L) +
        U * U * (2 * Real.sqrt Q * L * L) + U * (1 : ℝ) * (U * L * (Real.sqrt Q * L)) := by
      have ht : 1 ≤ (U : ℝ) * Real.sqrt Q * L := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hU hq) hL
      gcongr
    _ = 4 * ((U : ℝ) ^ 2 * Real.sqrt Q) * L ^ 2 := by ring
    _ ≤ _ := by gcongr

private lemma tail_zero (U n : ℕ) (hn : n ≤ U) : (long U μ * ζ) n = (0 : ℝ) := by
  rw [coe_mul_zeta_apply]
  refine sum_eq_zero fun d hd => ?_
  rw [long_apply, ite_eq_right (not_lt.mpr ((Nat.divisor_le hd).trans hn))]

private lemma tail_bound (U n : ℕ) : |(long U μ * ζ) n| ≤ (n.divisors.card : ℝ) := by
  rw [coe_mul_zeta_apply]
  calc
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
      rw [long_apply]
      split
      · exact moebius_bound d
      · simp
    _ = _ := by simp

private def width (j : ℕ) := 2 ^ (j + 1)

private def layer (x : ℕ) (j : ℕ × ℕ) :=
  ((Ioc 0 x ×ˢ Ioc 0 x).filter (fun p => p.1 * p.2 ≤ x)).filter
    fun p => (Nat.log 2 p.1, Nat.log 2 p.2) = j

private noncomputable def block (x j : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) : ℂ :=
  if n ∈ Ioc 0 x ∧ Nat.log 2 n = j then (f n : ℂ) else 0

-- Both coefficient sequences are bounded by τ(n) L. The harmonic second moment
-- costs L⁴, so each square-root energy costs at most L³ times the square root of the width.
private lemma block_energy (x j : ℕ) (f : ArithmeticFunction ℝ) {L : ℝ}
    (hL : 1 ≤ L) (hx : 1 + Real.log (x + 1) ≤ L)
    (hf : ∀ n ∈ Ioc 0 x, |f n| ≤ (n.divisors.card : ℝ) * L) :
    Real.sqrt (∑ n ∈ range (width j), ‖block x j f n‖ ^ 2) ≤ Real.sqrt (width j) * L ^ 3 := by
  have h0 : 0 ≤ L := by linarith
  have hm := MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le 2 x
  have hl : 1 + Real.log x ≤ L := by
    by_cases h : x = 0
    · simpa [h] using hL
    exact (add_le_add_right (Real.log_le_log (by positivity)
      (show (x : ℝ) ≤ x + 1 by linarith)) 1).trans hx
  have hs : Icc 1 x = Ioc 0 x := by ext; simp; omega
  rw [hs] at hm
  rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨by positivity, ?_⟩
  calc
    _ = ∑ n ∈ (range (width j)).filter (fun n => n ∈ Ioc 0 x ∧ Nat.log 2 n = j),
        |f n| ^ 2 := by
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      unfold block
      split <;> simp
    _ ≤ ∑ n ∈ Ioc 0 x, (width j : ℝ) * L ^ 2 * ((n.divisors.card : ℝ) ^ 2 / n) := by
      refine (sum_le_sum (g := fun n : ℕ => (width j : ℝ) * L ^ 2 *
        ((n.divisors.card : ℝ) ^ 2 / n)) ?_).trans (sum_le_sum_of_subset_of_nonneg
          (fun n hn => (mem_filter.mp hn).2.1) (by intros; positivity))
      intro n hn
      have hn' := (mem_filter.mp hn).2.1
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast (mem_Ioc.mp hn').1
      have hnw : (n : ℝ) ≤ width j := by exact_mod_cast (mem_range.mp (mem_filter.mp hn).1).le
      refine (pow_le_pow_left₀ (abs_nonneg _) (hf n hn') 2).trans ?_
      calc
        _ = (n : ℝ) * L ^ 2 * ((n.divisors.card : ℝ) ^ 2 / n) := by field_simp
        _ ≤ _ := by gcongr
    _ ≤ (width j : ℝ) * L ^ 2 * L ^ 4 := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hm.trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg x; linarith) hl 4)
    _ = _ := by ring

private noncomputable def layerSum {r : ℕ} (χ : DirichletCharacter ℂ r) (x U : ℕ)
    (j : ℕ × ℕ) := ∑ p ∈ layer x j, twisted χ (long U vonMangoldt) p.1 *
      twisted χ (long U μ * ζ) p.2

private lemma psi_layers {r : ℕ} (χ : DirichletCharacter ℂ r) (x U : ℕ) :
    psi χ x (remainder U) = ∑ j ∈ range (Nat.log 2 x + 1) ×ˢ range (Nat.log 2 x + 1),
      layerSum χ x U j := by
  rw [remainder, psi_conv, sum_Ioc_mul_eq_sum_prod_filter]
  symm
  refine sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (Nat.log 2 p.1, Nat.log 2 p.2)) ?_ _
  intro p hp
  obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
  simp only [mem_product, mem_range]
  exact ⟨Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (mem_Ioc.mp h1).2),
    Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (mem_Ioc.mp h2).2)⟩

private lemma layer_eq {r : ℕ} (χ : DirichletCharacter ℂ r) (x U : ℕ) (j : ℕ × ℕ) :
    layerSum χ x U j = ∑ m ∈ range (width j.1),
      ∑ n ∈ (range (width j.2)).filter (fun n => ((m * n : ℕ) : ℝ) ≤ x),
        block x j.1 (long U vonMangoldt) m * block x j.2 (long U μ * ζ) n * χ (m * n) := by
  let T := (range (width j.1) ×ˢ range (width j.2)).filter fun p => p.1 * p.2 ≤ x
  let F (p : ℕ × ℕ) := block x j.1 (long U vonMangoldt) p.1 *
    block x j.2 (long U μ * ζ) p.2 * χ (p.1 * p.2)
  have hs : layer x j ⊆ T := by
    intro p hp
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    unfold T width
    rw [← he]
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_pow_succ_log_self (b := 2) (by decide) p.1),
       mem_range.mpr (Nat.lt_pow_succ_log_self (b := 2) (by decide) p.2)⟩, (mem_filter.mp hp').2⟩
  calc
    _ = ∑ p ∈ layer x j, F p := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hp', he⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp').1
      simp only [twisted, coe_mk, F, block, h1, h2, ← he, and_self, ite_true, map_mul]
      ring
    _ = ∑ p ∈ T, F p := by
      apply sum_subset hs
      intro p hp h
      unfold F block
      split_ifs with h1 h2
      · exact (h (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h1.1, h2.1⟩,
          (mem_filter.mp hp).2⟩, Prod.ext h1.2 h2.2⟩)).elim
      all_goals simp
    _ = _ := by simp only [T, F, sum_filter, sum_product, Nat.cast_le]

private lemma quarter_formula {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    (q ^ (9 / 8 : ℝ) * x ^ (7 / 8 : ℝ)) ^ 2 * (x / q) ^ (1 / 4 : ℝ) = q ^ 2 * x ^ 2 := by
  rw [Real.div_rpow hx.le hq.le, mul_pow,
    ← Real.rpow_mul_natCast hq.le, ← Real.rpow_mul_natCast hx.le]
  rw [show ∀ a b c d : ℝ, a * b * (c / d) = a / d * (b * c) from by intros; ring,
    ← Real.rpow_sub hq, ← Real.rpow_add hx]
  norm_num

private lemma quarter_floor {q x : ℝ} (hq : 0 < q) (hx : q ≤ x) :
    let U := ⌊(x / q) ^ (1 / 4 : ℝ)⌋₊
    1 ≤ (U : ℝ) ∧ (U : ℝ) ^ 2 * Real.sqrt q ≤ Real.sqrt x := by
  have hx' := hq.trans_le hx
  have h : 1 ≤ (x / q) ^ (1 / 4 : ℝ) := Real.one_le_rpow (one_le_div hq |>.mpr hx) (by norm_num)
  refine ⟨Nat.one_le_cast.mpr ((Nat.one_le_floor_iff _).mpr h), ?_⟩
  calc
    _ ≤ ((x / q) ^ (1 / 4 : ℝ)) ^ 2 * Real.sqrt q := by
      gcongr
      exact Nat.floor_le (by linarith)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity), show (1 / 4 : ℝ) * ↑(2 : ℕ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hq.ne']

-- A layer with a nonzero summand contains a pair m,n above ⌊v⌋ and with mn ≤ x.
-- Its widths M,N therefore satisfy MN ≤ 4x, Mv ≤ 2x and Nv ≤ 2x. Squaring the
-- sieve factor allows the mixed terms to be bounded using T²v = Q²x².
private lemma product_bound {M N q x v T : ℝ} (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hx : 0 ≤ x) (hv : 0 < v) (ht : 0 ≤ T) (he : T ^ 2 * v = q ^ 2 * x ^ 2)
    (hmn : M * N ≤ 4 * x) (hmv : M * v ≤ 2 * x) (hnv : N * v ≤ 2 * x) :
    Real.sqrt ((M + 2 * q ^ 2) * (N + 2 * q ^ 2)) * Real.sqrt M * Real.sqrt N ≤
      8 * (x + T + q ^ 2 * Real.sqrt x) := by
  have aux (y : ℝ) (hy : y * v ≤ 2 * x) : y * q ^ 2 * x ≤ 2 * T ^ 2 := by
    apply le_of_mul_le_mul_right _ hv
    rw [mul_assoc 2, he]
    calc
      _ = y * v * (q ^ 2 * x) := by ring
      _ ≤ 2 * x * (q ^ 2 * x) := by gcongr
      _ = _ := by ring
  rw [mul_assoc, ← Real.sqrt_mul hm, ← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (M * N + 2 * M * q ^ 2 + 2 * N * q ^ 2 + 4 * q ^ 4) * (4 * x) := by
      rw [show M * N + 2 * M * q ^ 2 + 2 * N * q ^ 2 + 4 * q ^ 4 =
        (M + 2 * q ^ 2) * (N + 2 * q ^ 2) by ring]
      gcongr
    _ ≤ 16 * x ^ 2 + 32 * T ^ 2 + 16 * (q ^ 2 * Real.sqrt x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx]
      linarith only [aux M hmv, aux N hnv, mul_le_mul_of_nonneg_right hmn hx]
    _ ≤ _ := by
      have hq' : 0 ≤ q ^ 2 * Real.sqrt x := by positivity
      generalize q ^ 2 * Real.sqrt x = z at *
      nlinarith only [sq_nonneg x, sq_nonneg T, sq_nonneg z, mul_nonneg hx ht,
        mul_nonneg hx hq', mul_nonneg ht hq']

private lemma log_width {x : ℕ} {N L : ℝ} (hx : 1 + Real.log (x + 1) ≤ L) (hL : 1 ≤ L)
    (hN : N ≤ 2 * x) (hn : 0 ≤ N) : Real.logb 2 (N + 1) + 2 ≤ 6 * L := by
  have h := Real.log_le_log (by positivity) (show N + 1 ≤ ((x : ℝ) + 1) ^ 2 by nlinarith)
  rw [Real.log_pow] at h
  push_cast at h
  rw [Real.logb, ← le_sub_iff_add_le, div_le_iff₀ (Real.log_pos (by norm_num))]
  nlinarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show 0 ≤ 6 * L - 2 by linarith)]

private lemma family_size (Q : ℕ) : ((twists Q).card : ℝ) ≤ (Q : ℝ) ^ 2 := by
  classical
  suffices (twists Q).card ≤ Q ^ 2 by exact_mod_cast this
  rw [twists, card_sigma, ← Nat.primesLE_eq_filter_range]
  calc
    _ ≤ ∑ _r ∈ Q.primesLE, Q := by
      refine sum_le_sum fun r hr => ?_
      have : NeZero r := ⟨(Nat.prime_of_mem_primesLE hr).ne_zero⟩
      refine card_erase_le.trans ?_
      rw [card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact (Nat.totient_le r).trans (Nat.le_of_mem_primesLE hr)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, sq]
      apply Nat.mul_le_mul_right
      have hs : Q.primesLE ⊆ Icc 1 Q := fun r hr =>
        mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hr).one_le, Nat.le_of_mem_primesLE hr⟩
      simpa using card_le_card hs

private lemma layer_width {x U : ℕ} {j p : ℕ × ℕ} (hp : p ∈ layer x j)
    (hp₁ : U < p.1) (hp₂ : U < p.2) {v : ℝ} (hu : U = ⌊v⌋₊) (hv : 0 < v) :
    (width j.1 : ℝ) * width j.2 ≤ 4 * x ∧ (width j.1 : ℝ) * v ≤ 2 * x ∧
      (width j.2 : ℝ) * v ≤ 2 * x ∧ (width j.2 : ℝ) ≤ 2 * x := by
  obtain ⟨hp', rfl⟩ := mem_filter.mp hp
  obtain ⟨hp'', hprod⟩ := mem_filter.mp hp'
  have hx' : (p.1 : ℝ) * p.2 ≤ x := by exact_mod_cast hprod
  have hw (n : ℕ) (hn : U < n) : (width (Nat.log 2 n) : ℝ) ≤ 2 * n ∧ v ≤ (n : ℝ) := by
    constructor
    · have h := Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.zero_lt_of_lt hn))
      unfold width
      rw [pow_succ']
      exact_mod_cast Nat.mul_le_mul_left 2 h
    · rw [hu] at hn
      exact (Nat.lt_floor_add_one v).le.trans (by exact_mod_cast hn)
  obtain ⟨h1, hv1⟩ := hw _ hp₁
  obtain ⟨h2, hv2⟩ := hw _ hp₂
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ (2 * (p.1 : ℝ)) * (2 * p.2) := by gcongr
      _ ≤ _ := by linarith
  · calc
      _ ≤ (2 * (p.1 : ℝ)) * p.2 := by gcongr
      _ ≤ _ := by linarith
  · calc
      _ ≤ (2 * (p.2 : ℝ)) * p.1 := by gcongr
      _ ≤ _ := by linarith
  · exact h2.trans (by exact_mod_cast Nat.mul_le_mul_left 2 (mem_Ioc.mp (mem_product.mp hp'').2).2)

private lemma energy_mangoldt (x U j : ℕ) {L : ℝ} (hL : 1 ≤ L) (hx : 1 + Real.log (x + 1) ≤ L) :
    Real.sqrt (∑ n ∈ range (width j), ‖block x j (long U vonMangoldt) n‖ ^ 2) ≤
      Real.sqrt (width j) * L ^ 3 := by
  apply block_energy x j _ hL hx
  intro n hn
  have h1 : 1 ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨n, Nat.mem_divisors_self n (mem_Ioc.mp hn).1.ne'⟩
  have h2 : L ≤ (n.divisors.card : ℝ) * L := le_mul_of_one_le_left (by linarith) h1
  rw [long_apply]
  split
  · exact (mangoldt_log_bound hx _ (mem_Ioc.mp hn).2).trans h2
  · rw [abs_zero]; linarith

private lemma energy_tail (x U j : ℕ) {L : ℝ} (hL : 1 ≤ L) (hx : 1 + Real.log (x + 1) ≤ L) :
    Real.sqrt (∑ n ∈ range (width j), ‖block x j (long U μ * ζ) n‖ ^ 2) ≤
      Real.sqrt (width j) * L ^ 3 := by
  exact block_energy x j _ hL hx fun n _ => (tail_bound U n).trans
    (le_mul_of_one_le_right (by positivity) hL)

private lemma layer_bound {Q x U : ℕ} (j : ℕ × ℕ) {L v T : ℝ} (hL : 1 ≤ L)
    (hx : 1 + Real.log (x + 1) ≤ L) (hu : U = ⌊v⌋₊) (hv : 0 < v) (ht : 0 ≤ T)
    (he : T ^ 2 * v = (Q : ℝ) ^ 2 * (x : ℝ) ^ 2) :
    ∑ i ∈ twists Q, ‖layerSum i.2 x U j‖ ≤
      48 * ((x : ℝ) + T + (Q : ℝ) ^ 2 * Real.sqrt x) * L ^ 7 := by
  have h0 : 0 ≤ L := by linarith
  by_cases hp : ∃ p ∈ layer x j, U < p.1 ∧ U < p.2
  · obtain ⟨p, hp, h1, h2⟩ := hp
    obtain ⟨hmn, hmv, hnv, hn⟩ := layer_width hp h1 h2 hu hv
    have hs := product_bound (by positivity) (by positivity) (by positivity) hv ht he hmn hmv hnv
    have hb := bilinear_hyperbolic Q (width j.1) (width j.2) x
      (block x j.1 (long U vonMangoldt)) (block x j.2 (long U μ * ζ))
    simp_rw [layer_eq]
    rw [twists, sum_sigma]
    refine hb.trans ?_
    let A := Real.sqrt (((width j.1 : ℝ) + 2 * (Q : ℝ) ^ 2) *
      ((width j.2 : ℝ) + 2 * (Q : ℝ) ^ 2))
    have hlog : 0 ≤ Real.logb 2 ((width j.2 : ℝ) + 1) := by
      rw [Real.logb]
      exact div_nonneg (Real.log_nonneg (by simp)) (Real.log_nonneg (by norm_num))
    calc
      _ ≤ 6 * L * A * (Real.sqrt (width j.1) * L ^ 3) * (Real.sqrt (width j.2) * L ^ 3) := by
        have hA : 0 ≤ A := Real.sqrt_nonneg _
        apply mul_le_mul _ (energy_tail x U j.2 hL hx) (by positivity) (by positivity)
        apply mul_le_mul _ (energy_mangoldt x U j.1 hL hx) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (log_width hx hL hn (by positivity)) hA
      _ = 6 * (A * Real.sqrt (width j.1) * Real.sqrt (width j.2)) * L ^ 7 := by ring
      _ ≤ 6 * (8 * ((x : ℝ) + T + (Q : ℝ) ^ 2 * Real.sqrt x)) * L ^ 7 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
          (by positivity)
      _ = _ := by ring
  · have hz (i : Σ r : ℕ, DirichletCharacter ℂ r) : layerSum i.2 x U j = 0 := by
      refine sum_eq_zero fun p h => ?_
      by_cases h1 : U < p.1
      · have h2 := not_lt.mp (fun h2 => hp ⟨p, h, h1, h2⟩)
        simp only [twisted, coe_mk, tail_zero U p.2 h2, Complex.ofReal_zero, mul_zero]
      · simp only [twisted, coe_mk, long_apply, ite_eq_right h1, Complex.ofReal_zero,
          mul_zero, zero_mul]
    simp only [hz, norm_zero, sum_const_zero]
    positivity

private lemma log_majorant {x : ℕ} (hx : 2 ≤ x) :
    1 ≤ 4 * Real.log x ∧ 1 + Real.log (x + 1) ≤ 4 * Real.log x := by
  have h : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hlog := Real.log_le_log (by norm_num) h
  have hsum := Real.log_le_log (by positivity) (show (x : ℝ) + 1 ≤ 2 * x by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at hsum
  constructor <;> linarith [Real.log_two_gt_d9]

private lemma remainder_bound {Q x U : ℕ} {L v T : ℝ} (hx' : 2 ≤ x) (hL : 1 ≤ L)
    (hx : 1 + Real.log (x + 1) ≤ L) (hu : U = ⌊v⌋₊) (hv : 0 < v) (ht : 0 ≤ T)
    (he : T ^ 2 * v = (Q : ℝ) ^ 2 * (x : ℝ) ^ 2) :
    ∑ i ∈ twists Q, ‖psi i.2 x (remainder U)‖ ≤
      1728 * ((x : ℝ) + T + (Q : ℝ) ^ 2 * Real.sqrt x) * L ^ 9 := by
  let J := range (Nat.log 2 x + 1)
  let B := (x : ℝ) + T + (Q : ℝ) ^ 2 * Real.sqrt x
  have h0 : 0 ≤ L := by linarith
  have hJ : (J.card : ℝ) ≤ 6 * L := by
    have h1 := Real.natLog_le_logb x 2
    push_cast at h1
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (show 0 < (x : ℝ) by exact_mod_cast (show 0 < x by omega))
      (show (x : ℝ) ≤ x + 1 by linarith)
    have h3 := log_width hx hL (show (x : ℝ) ≤ 2 * x by linarith) (by positivity)
    simp only [J, card_range, Nat.cast_add, Nat.cast_one]
    linarith
  calc
    _ ≤ ∑ i ∈ twists Q, ∑ j ∈ J ×ˢ J, ‖layerSum i.2 x U j‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [psi_layers]
      exact norm_sum_le _ _
    _ ≤ ∑ _j ∈ J ×ˢ J, 48 * B * L ^ 7 := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => layer_bound j hL hx hu hv ht he
    _ ≤ (6 * L) * (6 * L) * (48 * B * L ^ 7) := by
      rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]
      have hB : 0 ≤ B := by unfold B; positivity
      gcongr
    _ = _ := by unfold B; ring

private lemma total_bound {Q x U : ℕ} {L v T : ℝ} (hx' : 2 ≤ x) (hQx : Q ≤ x)
    (hL : 1 ≤ L) (hx : 1 + Real.log (x + 1) ≤ L) (hu : U = ⌊v⌋₊) (hv : 0 < v)
    (ht : 0 ≤ T) (he : T ^ 2 * v = (Q : ℝ) ^ 2 * (x : ℝ) ^ 2) (hu1 : 1 ≤ (U : ℝ))
    (hu2 : (U : ℝ) ^ 2 * Real.sqrt Q ≤ Real.sqrt x) :
    ∑ i ∈ twists Q, ‖psi i.2 x vonMangoldt‖ ≤
      1736 * ((x : ℝ) + T + (Q : ℝ) ^ 2 * Real.sqrt x) * L ^ 9 := by
  classical
  let B := (x : ℝ) + T + (Q : ℝ) ^ 2 * Real.sqrt x
  have h0 : 0 ≤ L := by linarith
  have hb : (Q : ℝ) ^ 2 * Real.sqrt x ≤ B := le_add_of_nonneg_left (by positivity)
  have hc : ((twists Q).card : ℝ) * (4 * Real.sqrt x * L ^ 2) ≤ 8 * B * L ^ 9 := by
    calc
      _ ≤ (Q : ℝ) ^ 2 * (4 * Real.sqrt x * L ^ 2) :=
        mul_le_mul_of_nonneg_right (family_size Q) (by positivity)
      _ = 4 * ((Q : ℝ) ^ 2 * Real.sqrt x) * L ^ 2 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  calc
    _ ≤ ∑ i ∈ twists Q, (4 * Real.sqrt x * L ^ 2 + ‖psi i.2 x (remainder U)‖) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hr, hχ⟩ := mem_sigma.mp hi
      exact linear_bound (mem_filter.mp hr).2 (Nat.le_of_lt_succ (mem_range.mp
        (mem_filter.mp hr).1)) hQx i.2 (mem_erase.mp hχ).1 hx hL hu1 hu2
    _ ≤ 8 * B * L ^ 9 + 1728 * B * L ^ 9 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add hc (remainder_bound hx' hL hx hu hv ht he)
    _ = _ := by unfold B; ring

open scoped Classical in
/-- There are `C > 0` and a natural number `k` such that for natural numbers `x ≥ 2` and `Q ≤ x`,
`∑_{r ≤ Q prime} ∑_{χ ≠ 1 (mod r)} |∑_{n ≤ x} χ(n) Λ(n)|` is at most
`C (x + Q^{9/8} x^{7/8} + Q² √x) (log x)^k`. -/
private theorem psiChar_mean_value : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ Q x : ℕ, 2 ≤ x → Q ≤ x →
    ∑ r ∈ (range (Q + 1)).filter Nat.Prime,
      ∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
        ‖∑ n ∈ range (x + 1), χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
      C * ((x : ℝ) + (Q : ℝ) ^ (9 / 8 : ℝ) * (x : ℝ) ^ (7 / 8 : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt x) *
        Real.log x ^ k := by
  refine ⟨1736 * 4 ^ 9, by positivity, 9, ?_⟩
  intro Q x hx hQx
  obtain ⟨hL, hxL⟩ := log_majorant hx
  have hlog := Real.log_natCast_nonneg x
  by_cases hQ : Q = 0
  · subst Q
    simp only [zero_add, range_one, filter_singleton, Nat.not_prime_zero, ite_false, sum_empty]
    positivity
  have hq : 0 < (Q : ℝ) := by positivity
  have hq' : (Q : ℝ) ≤ x := by exact_mod_cast hQx
  have hx' := hq.trans_le hq'
  let v := ((x : ℝ) / Q) ^ (1 / 4 : ℝ)
  let T := (Q : ℝ) ^ (9 / 8 : ℝ) * (x : ℝ) ^ (7 / 8 : ℝ)
  obtain ⟨hu1, hu2⟩ := quarter_floor hq hq'
  calc
    _ = ∑ i ∈ twists Q, ‖psi i.2 x vonMangoldt‖ := by
      rw [twists, sum_sigma]
      refine sum_congr rfl fun r _ => sum_congr rfl fun χ _ => ?_
      rw [range_eq_Ioc_sum x _ (by simp)]
      rfl
    _ ≤ 1736 * ((x : ℝ) + T + (Q : ℝ) ^ 2 * Real.sqrt x) * (4 * Real.log x) ^ 9 :=
      total_bound (v := v) hx hQx hL hxL rfl (by unfold v; positivity)
        (by unfold T; positivity) (quarter_formula hq hx') hu1 hu2
    _ = _ := by unfold T; ring

end

open scoped Classical in
/-- There are `C > 0` and a natural number `k` such that for natural numbers `x ≥ 2` and `Q ≤ x`,
`∑_{r ≤ Q prime} ∑_{χ ≠ 1 (mod r)} |∑_{p ≤ x prime} χ(p) log p|` is at most
`C (x + Q^{9/8} x^{7/8} + Q² √x) (log x)^k`. -/
theorem thetaChar_mean_value : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ Q x : ℕ, 2 ≤ x → Q ≤ x →
    ∑ r ∈ (range (Q + 1)).filter Nat.Prime,
      ∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
        ‖∑ p ∈ (range (x + 1)).filter Nat.Prime, χ p * ((Real.log p : ℝ) : ℂ)‖ ≤
      C * ((x : ℝ) + (Q : ℝ) ^ (9 / 8 : ℝ) * (x : ℝ) ^ (7 / 8 : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt x) *
        Real.log x ^ k := by
  obtain ⟨C, hC, k, h⟩ := psiChar_mean_value
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * (Real.log 2 ^ 2)⁻¹ + 2 * (Real.log 2 ^ k)⁻¹, by positivity, k + 2, ?_⟩
  intro Q x hx hQ
  let F (r : ℕ) := (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1
  let E := 2 * Real.sqrt x * Real.log x ^ 2
  let T := (x : ℝ) + (Q : ℝ) ^ (9 / 8 : ℝ) * (x : ℝ) ^ (7 / 8 : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt x
  let P (r : ℕ) (χ : DirichletCharacter ℂ r) :=
    ‖∑ n ∈ range (x + 1), χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖
  have hE : 0 ≤ E := by unfold E; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have herr : ∑ r ∈ Q.primesLE, ∑ _χ ∈ F r, E ≤ (Q : ℝ) ^ 2 * E := by
    rw [Nat.primesLE_eq_filter_range, sum_sigma', sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (family_size Q) hE
  -- Use log x ≥ log 2 rather than log x ≥ 1, since the range starts at x = 2.
  have hpow (a b : ℕ) : Real.log x ^ a ≤ (Real.log 2 ^ b)⁻¹ * Real.log x ^ (a + b) := by
    rw [le_inv_mul_iff₀ (by positivity), add_comm, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog.le
      (Real.log_le_log (by norm_num) (by exact_mod_cast hx)) b) (by positivity)
  calc
    _ ≤ ∑ r ∈ Q.primesLE, ∑ χ ∈ F r, (P r χ + E) := by
      exact sum_le_sum fun r _ => sum_le_sum fun χ _ =>
        sub_le_iff_le_add'.mp ((norm_sub_norm_le ..).trans (thetaChar_sub_psiChar χ x))
    _ ≤ C * T * Real.log x ^ k + (Q : ℝ) ^ 2 * E := by
      simp_rw [sum_add_distrib]
      exact add_le_add (h Q x hx hQ) herr
    _ ≤ C * T * Real.log x ^ k + 2 * T * Real.log x ^ 2 := by
      apply add_le_add_right
      have ht : (Q : ℝ) ^ 2 * Real.sqrt x ≤ T := le_add_of_nonneg_left (by positivity)
      calc
        _ = 2 * ((Q : ℝ) ^ 2 * Real.sqrt x) * Real.log x ^ 2 := by unfold E; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
          (sq_nonneg _)
    _ ≤ C * T * ((Real.log 2 ^ 2)⁻¹ * Real.log x ^ (k + 2)) +
        2 * T * ((Real.log 2 ^ k)⁻¹ * Real.log x ^ (k + 2)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hpow k 2) (by positivity)
      · rw [Nat.add_comm k 2]
        exact mul_le_mul_of_nonneg_left (hpow 2 k) (by positivity)
    _ = _ := by unfold T; ring

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
