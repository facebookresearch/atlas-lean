/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HyperharmonicEulerSums
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry17Bernoullipolysymmetry
import MathlibExt.Analysis.SpecialFunctions.Gamma.DigammaSeriesClosedForms
import MathlibExt.Analysis.SpecialFunctions.Gamma.PolygammaOne
import MathlibExt.NumberTheory.CatalanOddMultipleHarmonicDivTsum
import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum
import MathlibExt.NumberTheory.OddZetaDirichletBetaEuler
import MathlibExt.NumberTheory.OddZetaDirichletBetaEulerDirichletBetaTwoMulAddOne

/-!
# Products of quarter-shift central binomial odd harmonic sums

Differentiate the multichoose series for $B(a,b)$ in both parameters. The derivatives
are multiples of $B(a,b)$ by polynomials in digamma differences and higher polygammas.
At $b=1/2$ and $a=1/4,3/4$ these factors lie in the beta period algebra: splitting the
odd integers modulo four reduces the polygamma series to zeta and Dirichlet beta values.
The two remaining beta factors multiply to $4π$.
-/

namespace MetaMathlibExt
namespace QuarterEulerSum

open Finset Filter Set Real
open scoped Topology
open MathlibExt.Analysis.Ramanujan.Part1Ch7.DirichletBeta
open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry17Bernoullipolysymmetry

local notation "P" => eulerSumBetaPeriodAlgebra

private lemma rat_mem (q : ℚ) : (q : ℂ) ∈ P := eulerSumBetaPeriodAlgebra.algebraMap_mem q

private lemma inv_nat_mem (n : ℕ) : (n : ℂ)⁻¹ ∈ P := by
  simpa using rat_mem (n : ℚ)⁻¹

private lemma zeta_mem (s : ℕ) (hs : 2 ≤ s) : riemannZeta s ∈ P := by
  obtain ⟨_, hπ, ho, _⟩ := generators_mem_eulerSumBetaPeriodAlgebra
  rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show s = 2 * m by omega, Nat.cast_mul, Nat.cast_two,
      riemannZeta_two_mul_nat (by omega : m ≠ 0), div_eq_mul_inv]
    exact mul_mem (mul_mem (mul_mem (mul_mem (pow_mem (neg_mem (one_mem P)) _)
      (pow_mem (show (2 : ℂ) ∈ P by simp) _)) (pow_mem hπ _))
      (rat_mem _)) (inv_nat_mem _)
  · rw [show s = 2 * (m - 1) + 3 by omega]
    push_cast
    exact ho _

private lemma beta_mem (s : ℕ) (hs : 2 ≤ s) :
    (∑' n : ℕ, (-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ s) ∈ P := by
  obtain ⟨_, hπ, _, he⟩ := generators_mem_eulerSumBetaPeriodAlgebra
  rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show s = 2 * (m - 1) + 2 by omega]
    simpa only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_natCast] using he (m - 1)
  · have ht := ramanujan_part1_ch7_entry17_bernoullipolysymmetry.2.1 s
      (by simp only [Complex.natCast_re]; exact_mod_cast (by omega : 0 < s))
    unfold chapter7DirichletBetaPartialSum at ht
    have cp (z : ℂ) : Complex.cpow z s = z ^ s := Complex.cpow_natCast _ _
    simp only [chapter7DirichletBetaTerm, cp,
      Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one] at ht
    have hsum' : Summable (fun n : ℕ => (-1 : ℂ) ^ n / (2 * n + 1 : ℂ) ^ s) := by
      simpa only [div_eq_mul_inv, one_mul] using (hasSum_one_div_odd_pow s hs).summable.alternating
    rw [tendsto_nhds_unique hsum'.hasSum.tendsto_sum_nat ht, hm, Nat.cast_add,
      Nat.cast_mul, Nat.cast_two, Nat.cast_one,
      dirichletBeta_two_mul_add_one, div_eq_mul_inv, mul_inv, ← inv_pow]
    exact mul_mem (mul_mem (pow_mem hπ _) (intCast_mem P _))
      (mul_mem (pow_mem (by simpa using inv_nat_mem 2) _) (inv_nat_mem _))

private noncomputable def shifted (s : ℕ) (x : ℂ) (n : ℕ) : ℂ := 1 / (n + x) ^ s

private lemma quarter_sums (s : ℕ) (hs : 2 ≤ s) :
    (∑' n, shifted s (1 / 4) n) ∈ P ∧ (∑' n, shifted s (3 / 4) n) ∈ P ∧
    (∑' n, shifted s (5 / 4) n) ∈ P := by
  let f (n : ℕ) := 1 / (2 * n + 1 : ℂ) ^ s
  let g (n : ℕ) := (-1 : ℂ) ^ n * f n
  have hf : Summable f := (hasSum_one_div_odd_pow s hs).summable
  have hg : Summable g := hf.alternating
  have split (u : ℕ → ℂ) (hu : Summable u) := tsum_even_add_odd (f := u)
    (hu.comp_injective (by intro i j h; omega))
    (hu.comp_injective (by intro i j h; dsimp at h; omega))
  have hsum : (∑' n, f (2 * n)) + (∑' n, f (2 * n + 1)) ∈ P := by
    rw [split f hf, (show (∑' n, f n) = _ from (hasSum_one_div_odd_pow s hs).tsum_eq)]
    rw [one_div, ← inv_pow]
    exact mul_mem (sub_mem (one_mem P) (pow_mem (by simpa using inv_nat_mem 2) _)) (zeta_mem s hs)
  have hdiff : (∑' n, f (2 * n)) - (∑' n, f (2 * n + 1)) ∈ P := by
    have h : (∑' n, g n) ∈ P := by simpa [g, f, div_eq_mul_inv] using beta_mem s hs
    rw [← split g hg] at h
    simpa only [g, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul,
      tsum_neg, sub_eq_add_neg] using h
  have h4 : (4 : ℂ) ^ s ∈ P := pow_mem (by simp) _
  have half {z : ℂ} (h : z + z ∈ P) : z ∈ P := by
    simpa only [show (2 : ℂ)⁻¹ * (z + z) = z by ring] using
      mul_mem (show (2 : ℂ)⁻¹ ∈ P by simpa using inv_nat_mem 2) h
  have ev (n : ℕ) : shifted s (1 / 4) n = 4 ^ s * f (2 * n) := by
    simp only [shifted, f, Nat.cast_mul, Nat.cast_two]
    rw [show (n : ℂ) + 1 / 4 = (2 * (2 * n) + 1) / 4 by ring, div_pow, div_div_eq_mul_div]
    ring
  have od (n : ℕ) : shifted s (3 / 4) n = 4 ^ s * f (2 * n + 1) := by
    simp only [shifted, f, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_two]
    rw [show (n : ℂ) + 3 / 4 = (2 * (2 * n + 1) + 1) / 4 by ring, div_pow, div_div_eq_mul_div]
    ring
  have hq : (∑' n, shifted s (1 / 4) n) ∈ P := by
    simp_rw [ev, tsum_mul_left]
    exact mul_mem h4 (half (by convert add_mem hsum hdiff using 1; ring))
  refine ⟨hq, ?_, ?_⟩
  · simp_rw [od, tsum_mul_left]
    exact mul_mem h4 (half (by convert sub_mem hsum hdiff using 1; ring))
  · have h : Summable (shifted s (1 / 4)) := by
      rw [funext ev]
      exact (hf.comp_injective (i := fun n => 2 * n) (by intro i j h; dsimp at h; omega)).mul_left _
    have ht (n : ℕ) : shifted s (1 / 4) (n + 1) = shifted s (5 / 4) n := by
      simp only [shifted, Nat.cast_add, Nat.cast_one, add_assoc,
        show (1 : ℂ) + 1 / 4 = 5 / 4 by norm_num]
    rw [h.tsum_eq_zero_add] at hq
    simp_rw [ht] at hq
    have h0 : shifted s (1 / 4) 0 ∈ P := by simpa [shifted, one_div, ← inv_pow] using h4
    simpa using sub_mem hq h0

-- Subtract the same constant from every digamma value. It cancels in the beta derivatives.
private noncomputable def psi (j : ℕ) (x : ℝ) : ℂ :=
  iteratedDeriv j Complex.digamma x - if j = 0 then Complex.digamma (1 / 2) else 0

private lemma psi_deriv (j : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (psi j) (psi (j + 1) x) x := by
  have h := (Complex.analyticAt_digamma x (by
    intro m hm
    have he := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) m])).iterated_deriv j
  rw [← iteratedDeriv_eq_iterate] at h
  unfold psi
  simpa only [iteratedDeriv_succ, Nat.succ_ne_zero, ↓reduceIte, sub_zero] using
    h.differentiableAt.hasDerivAt.comp_ofReal.sub_const
      (if j = 0 then Complex.digamma (1 / 2) else 0)

private lemma psi_zero_quarter : psi 0 (1 / 4) ∈ P ∧ psi 0 (3 / 4) ∈ P ∧ psi 0 (5 / 4) ∈ P := by
  obtain ⟨hl, hp, _⟩ := generators_mem_eulerSumBetaPeriodAlgebra
  rw [Complex.ofReal_log (by norm_num), Complex.ofReal_ofNat] at hl
  have hn (m : ℕ) : (1 / 4 : ℂ) ≠ -m := by
    intro he
    have h := congrArg Complex.re he
    norm_num at h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd := Complex.digamma_two_mul (s := 1 / 4) (by
    intro m he
    have h := congrArg Complex.re he
    norm_num at h
    linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num,
    show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by norm_num] at hd
  have hr := Complex.digamma_quarter_difference
  have hπ : (π : ℂ) / 2 ∈ P := by
    rw [div_eq_mul_inv]
    exact mul_mem hp (by simpa using inv_nat_mem 2)
  simp only [psi, iteratedDeriv_zero, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  have hq : Complex.digamma (1 / 4) - Complex.digamma (1 / 2) =
      -Complex.log 2 - (π : ℂ) / 2 := by linear_combination -hd - hr / 2
  refine ⟨hq.symm ▸ sub_mem (neg_mem hl) hπ, ?_, ?_⟩
  · convert sub_mem hπ hl using 1
    linear_combination -hd + hr / 2
  · rw [show (5 / 4 : ℂ) = 1 / 4 + 1 by norm_num, Complex.digamma_apply_add_one _ hn]
    convert add_mem (sub_mem (neg_mem hl) hπ) (show (4 : ℂ) ∈ P by simp) using 1
    linear_combination hq

private lemma psi_mem (j : ℕ) : psi j (1 / 2) ∈ P ∧ psi j (1 / 4) ∈ P ∧
    psi j (3 / 4) ∈ P ∧ psi j (5 / 4) ∈ P := by
  by_cases hj : j = 0
  · subst j
    exact ⟨by simp [psi], psi_zero_quarter⟩
  have h (x : ℝ) (hx : 0 < x) (hs : (∑' n, shifted (j + 1) x n) ∈ P) : psi j x ∈ P := by
    simp only [psi, hj, ↓reduceIte, sub_zero]
    rw [Complex.iteratedDeriv_digamma (by omega) hx]
    exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem P)) _) (natCast_mem P _)) hs
  obtain ⟨hq, ht, hu⟩ := quarter_sums (j + 1) (by omega)
  refine ⟨h _ (by norm_num) ?_, h _ (by norm_num) ?_, h _ (by norm_num) ?_, h _ (by norm_num) ?_⟩
  · simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, shifted]
    rw [(hasSum_one_div_nat_add_half_pow _ (by omega : 1 < j + 1)).tsum_eq]
    exact mul_mem (sub_mem (pow_mem (by simp) _) (one_mem P)) (zeta_mem _ (by omega))
  · simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hq
  · simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using ht
  · simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using hu

-- The differential ring needed after removing the beta factor.
private inductive PeriodFactor : (ℝ → ℝ → ℂ) → Prop where
  | const {c : ℂ} (hc : c ∈ P) : PeriodFactor (fun _ _ => c)
  | left (j : ℕ) : PeriodFactor (fun a _ => psi j a)
  | right (j : ℕ) : PeriodFactor (fun _ b => psi j b)
  | both (j : ℕ) : PeriodFactor (fun a b => psi j (a + b))
  | add {f g} (hf : PeriodFactor f) (hg : PeriodFactor g) :
      PeriodFactor (fun a b => f a b + g a b)
  | sub {f g} (hf : PeriodFactor f) (hg : PeriodFactor g) :
      PeriodFactor (fun a b => f a b - g a b)
  | mul {f g} (hf : PeriodFactor f) (hg : PeriodFactor g) :
      PeriodFactor (fun a b => f a b * g a b)

private lemma PeriodFactor.mem {f} (hf : PeriodFactor f) {a : ℝ}
    (ha : a = 1 / 4 ∨ a = 3 / 4) : f a (1 / 2) ∈ P := by
  induction hf with
  | const hc => exact hc
  | left j =>
    rcases ha with rfl | rfl
    · exact (psi_mem j).2.1
    · exact (psi_mem j).2.2.1
  | right j => exact (psi_mem j).1
  | both j =>
    dsimp only
    rcases ha with rfl | rfl
    · rw [show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num]; exact (psi_mem j).2.2.1
    · rw [show (3 / 4 : ℝ) + 1 / 2 = 5 / 4 by norm_num]; exact (psi_mem j).2.2.2
  | add _ _ ih ik => exact add_mem ih ik
  | sub _ _ ih ik => exact sub_mem ih ik
  | mul _ _ ih ik => exact mul_mem ih ik

private def Partials (f g h : ℝ → ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    HasDerivAt (fun x => f x b) (g a b) a ∧ HasDerivAt (f a) (h a b) b

private lemma PeriodFactor.partials {f} (hf : PeriodFactor f) :
    ∃ g h, PeriodFactor g ∧ PeriodFactor h ∧ Partials f g h := by
  have hz : PeriodFactor (fun _ _ => 0) := .const (zero_mem P)
  induction hf with
  | const hc => exact ⟨_, _, hz, hz, fun _ _ _ _ => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩⟩
  | left j => exact ⟨_, _, .left (j + 1), hz, fun a b ha _ =>
      ⟨psi_deriv j a ha, hasDerivAt_const b _⟩⟩
  | right j => exact ⟨_, _, hz, .right (j + 1), fun a b _ hb =>
      ⟨hasDerivAt_const a _, psi_deriv j b hb⟩⟩
  | both j =>
    refine ⟨_, _, .both (j + 1), .both (j + 1), ?_⟩
    intro a b ha hb
    have hd := psi_deriv j (a + b) (add_pos ha hb)
    constructor
    · simpa only [Function.comp_def, one_smul] using hd.scomp a ((hasDerivAt_id' a).add_const b)
    · simpa only [Function.comp_def, one_smul] using hd.scomp b ((hasDerivAt_id' b).const_add a)
  | add _ _ ih ik =>
    obtain ⟨_, _, hg, hh, hd⟩ := ih
    obtain ⟨_, _, hu, hv, he⟩ := ik
    exact ⟨_, _, hg.add hu, hh.add hv, fun a b ha hb =>
      ⟨(hd a b ha hb).1.add (he a b ha hb).1, (hd a b ha hb).2.add (he a b ha hb).2⟩⟩
  | sub _ _ ih ik =>
    obtain ⟨_, _, hg, hh, hd⟩ := ih
    obtain ⟨_, _, hu, hv, he⟩ := ik
    exact ⟨_, _, hg.sub hu, hh.sub hv, fun a b ha hb =>
      ⟨(hd a b ha hb).1.sub (he a b ha hb).1, (hd a b ha hb).2.sub (he a b ha hb).2⟩⟩
  | mul hf hk ih ik =>
    obtain ⟨_, _, hg, hh, hd⟩ := ih
    obtain ⟨_, _, hu, hv, he⟩ := ik
    exact ⟨_, _, (hg.mul hk).add (hf.mul hu), (hh.mul hk).add (hf.mul hv), fun a b ha hb =>
      ⟨(hd a b ha hb).1.mul (he a b ha hb).1, (hd a b ha hb).2.mul (he a b ha hb).2⟩⟩

private noncomputable def weighted (f : ℝ → ℝ → ℂ) (a b : ℝ) := (realBeta a b : ℂ) * f a b

private lemma PeriodFactor.weighted_partials {f} (hf : PeriodFactor f) :
    ∃ g h, PeriodFactor g ∧ PeriodFactor h ∧ Partials (weighted f) (weighted g) (weighted h) := by
  obtain ⟨g, h, hg, hh, hd⟩ := hf.partials
  refine ⟨_, _, (((PeriodFactor.left 0).sub (.both 0)).mul hf).add hg,
    (((PeriodFactor.right 0).sub (.both 0)).mul hf).add hh, ?_⟩
  intro a b ha hb
  obtain ⟨hu, hv⟩ := hd a b ha hb
  constructor
  · convert (hasDerivAt_realBeta_ofReal a b ha hb).mul hu using 1
    · rfl
    simp only [weighted, psi, iteratedDeriv_zero, ↓reduceIte, sub_sub_sub_cancel_right]
    ring
  · have swap (t : ℝ) : realBeta t a = realBeta a t := by
      unfold realBeta
      rw [mul_comm, add_comm]
    have db := hasDerivAt_realBeta_ofReal b a hb ha
    simp_rw [swap, add_comm b a] at db
    convert db.mul hv using 1
    · rfl
    simp only [weighted, psi, iteratedDeriv_zero, ↓reduceIte, sub_sub_sub_cancel_right]
    ring

open hyperharmonicEulerSum_duality

-- Translating the polynomial turns the coefficient into a Hasse derivative.
open Polynomial in
private lemma harmonic_deriv (n k : ℕ) (z : ℂ) :
    HasDerivAt (generalizedHyperharmonic n k)
      ((k + 1 : ℂ) * generalizedHyperharmonic n (k + 1) z) z := by
  have ht (w : ℂ) : rising w n = taylor w (rising 0 n) := by
    simp only [rising, taylor_apply, Polynomial.prod_comp, add_comp, X_comp, C_comp, zero_add,
      map_add, add_assoc]
  have eq (d : ℕ) (w : ℂ) : generalizedHyperharmonic n d w =
      (hasseDeriv d (rising 0 n)).eval w / n.factorial := by
    rw [harmonic_eq_coeff, ht, taylor_coeff]
  have hd := DFunLike.congr_fun (hasseDeriv_comp (R := ℂ) 1 k) (rising 0 n)
  simp only [LinearMap.comp_apply, hasseDeriv_one, LinearMap.smul_apply, Nat.choose_one_right,
    add_comm 1 k] at hd
  rw [funext (eq k), eq]
  have h := ((hasseDeriv k (rising 0 n)).hasDerivAt z).div_const (n.factorial : ℂ)
  rw [hd, eval_smul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_div_assoc] at h
  exact h

-- Work on an open rectangle containing both evaluation points. The same summable
-- multichoose series dominates every fixed depth and denominator power there.
private noncomputable def U := Ioi (1 / 8 : ℝ)
private noncomputable def V := Ioo (1 / 4 : ℝ) (3 / 4)

private lemma pos_a {a : ℝ} (ha : a ∈ U) : 0 < a := lt_trans (by norm_num : (0 : ℝ) < 1 / 8) ha

private lemma pos_b {b : ℝ} (hb : b ∈ V) : 0 < b := lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hb.1

private lemma harmonic_bound (n k : ℕ) {b : ℝ} (hb : b ∈ V) :
    ‖generalizedHyperharmonic n k ((1 - b : ℝ) : ℂ)‖ ≤
      Ring.multichoose (7 / 8 : ℝ) n / (1 / 8) ^ k := by
  have hh := boundary_bound ((1 - b : ℝ) : ℂ) 0 (by norm_num : (0 : ℝ) < 1 / 8) n k
  simp only [boundary, Nat.factorial_zero, Nat.cast_one, mul_one,
    ← harmonic_eq_coeff, majorant, Nat.cast_zero, add_zero, Finset.prod_div_distrib] at hh
  apply (le_div_iff₀ (by positivity : 0 < (1 / 8 : ℝ) ^ k)).mpr
  apply hh.trans
  rw [multichoose_product, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  apply div_le_div_of_nonneg_right _ (prod_nonneg fun _ _ => by positivity)
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  have he : ((1 - b : ℝ) : ℂ) + (i : ℂ) = ((1 - b + i : ℝ) : ℂ) := by push_cast; rfl
  rw [he, Complex.norm_real, Real.norm_of_nonneg]
  · linarith [hb.1]
  · linarith [hb.2, Nat.cast_nonneg (α := ℝ) i]

private noncomputable def term (k p n : ℕ) (a b : ℝ) : ℂ :=
  generalizedHyperharmonic n k ((1 - b : ℝ) : ℂ) / ((n + a : ℝ) : ℂ) ^ (p + 1)

private lemma term_bound (k p : ℕ) : ∃ u : ℕ → ℝ, Summable u ∧
    ∀ n a b, a ∈ U → b ∈ V → ‖term k p n a b‖ ≤ u n := by
  have h := (multichoose_beta_hasSum (7 / 8) (1 / 8) (by norm_num) (by norm_num)
    (by norm_num)).summable
  refine ⟨_, (h.div_const ((1 / 8 : ℝ) ^ k)).div_const ((1 / 8 : ℝ) ^ p), ?_⟩
  intro n a b ha hb
  have ha' : 1 / 8 < a := ha
  have han : 0 < (n : ℝ) + a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (pos_a ha)
  rw [term, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg han.le, pow_succ',
    ← div_div, div_right_comm (Ring.multichoose _ _)]
  have hc := harmonic_bound n k hb
  have hn := (norm_nonneg _).trans hc
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma term_deriv_a (k p n : ℕ) {a : ℝ} (ha : a ∈ U) (b : ℝ) :
    HasDerivAt (fun x => term k p n x b) (-(p + 1 : ℂ) * term k (p + 1) n a b) a := by
  have hn : ((n + a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (pos_a ha)).ne'
  have hd := ((hasDerivAt_id' a).const_add (n : ℝ)).ofReal_comp.pow (p + 1)
  convert (hasDerivAt_const a (generalizedHyperharmonic n k ((1 - b : ℝ) : ℂ))).div hd
    (pow_ne_zero _ hn) using 1
  · rfl
  · simp only [term, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      Complex.ofReal_one]
    field_simp
    ring

private lemma term_deriv_b (k p n : ℕ) (a b : ℝ) :
    HasDerivAt (term k p n a) (-(k + 1 : ℂ) * term (k + 1) p n a b) b := by
  have hd := (harmonic_deriv n k ((1 - b : ℝ) : ℂ)).scomp b
    ((hasDerivAt_id' b).const_sub 1).ofReal_comp
  convert hd.div_const (((n + a : ℝ) : ℂ) ^ (p + 1)) using 1
  · rfl
  · simp only [term, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one]
    ring

-- If the derivative of each term is a fixed multiple of the next term, identify the
-- next sum from the derivative of the original sum, retaining absolute convergence.
private lemma next_sum {s : Set ℝ} (ho : IsOpen s) (hc : IsPreconnected s)
    {F G : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {x : ℝ} {v c : ℂ} (hx : x ∈ s) (hn : c ≠ 0)
    (hs : ∀ y ∈ s, HasSum (fun n => F n y) (f y)) (hd : HasDerivAt f v x)
    (ht : ∀ n y, y ∈ s → HasDerivAt (F n) (c * G n y) y)
    {u : ℕ → ℝ} (hu : Summable u) (hb : ∀ n y, y ∈ s → ‖G n y‖ ≤ u n) :
    HasSum (fun n => G n x) (c⁻¹ * v) := by
  have h := hasDerivAt_tsum_of_isPreconnected (g := F) (g' := fun n y => c * G n y)
    (hu.mul_left ‖c‖) ho hc ht (fun n y hy => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb n y hy) (norm_nonneg _))
    hx (hs x hx).summable hx
  have he : (fun y => ∑' n, F n y) =ᶠ[𝓝 x] f := by
    filter_upwards [ho.mem_nhds hx] with y hy using (hs y hy).tsum_eq
  have hv := hd.unique (h.congr_of_eventuallyEq he.symm)
  rw [hv, tsum_mul_left, inv_mul_cancel_left₀ hn]
  exact (Summable.of_norm_bounded hu (fun n => hb n x hx)).hasSum

private def Evaluated (k p : ℕ) : Prop :=
  ∃ f, PeriodFactor f ∧ ∀ a b, a ∈ U → b ∈ V →
    HasSum (fun n => term k p n a b) (weighted f a b)

private lemma start : Evaluated 0 0 := by
  refine ⟨_, .const (one_mem P), ?_⟩
  intro a b ha hb
  have hs := hasSum_generalizedHyperharmonic_zero_beta b a
    ⟨pos_b hb, by linarith [hb.2]⟩ (pos_a ha)
  rw [weighted, mul_one, show realBeta a b = realBeta b a by
    unfold realBeta; rw [mul_comm, add_comm]]
  simpa only [term, Nat.zero_add, pow_one, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_natCast] using hs

private lemma Evaluated.step_a {k p : ℕ} (h : Evaluated k p) : Evaluated k (p + 1) := by
  obtain ⟨f, hf, hs⟩ := h
  obtain ⟨g, _, hg, _, hd⟩ := hf.weighted_partials
  have hm : (-(p + 1 : ℂ))⁻¹ ∈ P := by
    simpa only [inv_neg, Nat.cast_add, Nat.cast_one] using neg_mem (inv_nat_mem (p + 1))
  refine ⟨_, (PeriodFactor.const hm).mul hg, ?_⟩
  intro a b ha hb
  obtain ⟨u, hu, hbound⟩ := term_bound k (p + 1)
  have hn : -(p + 1 : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast p.succ_ne_zero)
  rw [weighted, mul_left_comm]
  exact next_sum (F := fun n x => term k p n x b) (G := fun n x => term k (p + 1) n x b)
    isOpen_Ioi isPreconnected_Ioi ha hn (fun x hx => hs x b hx hb)
    (hd a b (pos_a ha) (pos_b hb)).1 (fun n _ hx => term_deriv_a k p n hx b) hu
    (fun n x hx => hbound n x b hx hb)

private lemma Evaluated.step_b {k p : ℕ} (h : Evaluated k p) : Evaluated (k + 1) p := by
  obtain ⟨f, hf, hs⟩ := h
  obtain ⟨_, g, _, hg, hd⟩ := hf.weighted_partials
  have hm : (-(k + 1 : ℂ))⁻¹ ∈ P := by
    simpa only [inv_neg, Nat.cast_add, Nat.cast_one] using neg_mem (inv_nat_mem (k + 1))
  refine ⟨_, (PeriodFactor.const hm).mul hg, ?_⟩
  intro a b ha hb
  obtain ⟨u, hu, hbound⟩ := term_bound (k + 1) p
  have hn : -(k + 1 : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast k.succ_ne_zero)
  rw [weighted, mul_left_comm]
  exact next_sum (F := fun n => term k p n a) (G := fun n => term (k + 1) p n a)
    isOpen_Ioo isPreconnected_Ioo hb hn (fun y hy => hs a y ha hy)
    (hd a b (pos_a ha) (pos_b hb)).2 (fun n y _ => term_deriv_b k p n a y) hu
    (fun n y hy => hbound n a y ha hy)

private lemma evaluated (k p : ℕ) : Evaluated k p := by
  induction k with
  | zero =>
    induction p with
    | zero => exact start
    | succ p ih => exact ih.step_a
  | succ k ih => exact ih.step_b

private lemma quarter_sum (k p : ℕ) (hp : 0 < p) {a : ℝ} (ha : a = 1 / 4 ∨ a = 3 / 4) :
    Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
      (4 ^ n * ((n : ℝ) + a) ^ p)) ∧
    ∃ x ∈ P, ((∑' n : ℕ, ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
      (4 ^ n * ((n : ℝ) + a) ^ p) : ℝ) : ℂ) = (realBeta a (1 / 2) : ℂ) * x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨f, hf, hs⟩ := evaluated k d
  have h : HasSum (fun n : ℕ => ((((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
      (4 ^ n * ((n : ℝ) + a) ^ (d + 1)) : ℝ) : ℂ)) (weighted f a (1 / 2)) := by
    refine (hs a (1 / 2) (by rcases ha with rfl | rfl <;> norm_num [U])
      (by norm_num [V])).congr_fun fun n => ?_
    simp only [term, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, generalizedHyperharmonic_half_eq,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  refine ⟨Complex.summable_ofReal.mp h.summable, f a (1 / 2), hf.mem ha, ?_⟩
  rw [Complex.ofReal_tsum]
  exact h.tsum_eq

private lemma beta_product : realBeta (1 / 4) (1 / 2) * realBeta (3 / 4) (1 / 2) = 4 * π := by
  have h₁ := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).ne'
  have h₃ := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).ne'
  rw [realBeta, realBeta, show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num,
    show (3 / 4 : ℝ) + 1 / 2 = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

end QuarterEulerSum

open QuarterEulerSum Real

/-- **Products of quarter-shift central binomial odd harmonic sums.** Let $O_n(k)$ denote the
depth-$k$ odd harmonic number, let $\beta(s) = \sum_{n \ge 0} (-1)^n / (2n+1)^s$ be the Dirichlet
beta function, and let
$B = \mathbb{Q}[\log 2, \pi, \zeta(3), \zeta(5), \ldots, \beta(2), \beta(4), \ldots] \subseteq
\mathbb{C}$. For integers $k_1, k_2 \ge 0$ and $p_1, p_2 \ge 1$, the series
$$S_1 = \sum_{n \ge 0} \frac{\binom{2n}{n} O_n(k_1)}{4^n (n + 1/4)^{p_1}}, \qquad
S_2 = \sum_{n \ge 0} \frac{\binom{2n}{n} O_n(k_2)}{4^n (n + 3/4)^{p_2}}$$
both converge, and $S_1 S_2 = \pi x$ for some $x \in B$.

The terms with $n < k_i$ vanish, since $O_n(k_i) = 0$ for $n < k_i$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 11, second part (`integers-2026-A81-cor-11`). -/
public theorem centralBinom_oddMultipleHarmonic_quarter_mul_mem_pi_mul
    (k₁ k₂ p₁ p₂ : ℕ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic k₁ n /
        (4 ^ n * ((n : ℝ) + 1 / 4) ^ p₁)) ∧
      Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic k₂ n /
        (4 ^ n * ((n : ℝ) + 3 / 4) ^ p₂)) ∧
      ∃ x ∈ eulerSumBetaPeriodAlgebra,
        ((∑' n : ℕ, ((2 * n).choose n : ℝ) * oddMultipleHarmonic k₁ n /
            (4 ^ n * ((n : ℝ) + 1 / 4) ^ p₁) : ℝ) : ℂ) *
          ((∑' n : ℕ, ((2 * n).choose n : ℝ) * oddMultipleHarmonic k₂ n /
            (4 ^ n * ((n : ℝ) + 3 / 4) ^ p₂) : ℝ) : ℂ) = π * x := by
  obtain ⟨hs, x, hx, h₁⟩ := quarter_sum k₁ p₁ hp₁ (a := 1 / 4) (Or.inl rfl)
  obtain ⟨ht, y, hy, h₂⟩ := quarter_sum k₂ p₂ hp₂ (a := 3 / 4) (Or.inr rfl)
  refine ⟨hs, ht, 4 * (x * y), mul_mem (by simp) (mul_mem hx hy), ?_⟩
  rw [h₁, h₂, mul_mul_mul_comm, ← Complex.ofReal_mul, beta_product, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

end MetaMathlibExt
