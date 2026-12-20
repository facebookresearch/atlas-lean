/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
import MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty
import MathlibExt.Analysis.SpecialFunctions.TsumInvSqShiftEqPiSqDivSinSq
import all MathlibExt.NumberTheory.PrimeCounting.WeightedHilbert
import all MathlibExt.NumberTheory.PrimeCounting.WeightedLargeSieve
import all MathlibExt.NumberTheory.PrimeCounting.ArithmeticLargeSieve
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# The large sieve for omitted prime-power residues

The partial fraction expansion of the squared cosecant bounds each uniformly separated
row by `1 / (3 * d ^ 2)`. The Montgomery–Vaughan eigenvector identity then gives the
constant one in Hilbert's inequality and `N + 1 / d` in the dual large sieve.

A nontrivial character of a prime-power modulus need not be primitive. Its order still
has that prime as its only prime factor: this distinguishes the character blocks before
we sum the omitted-residue energy over the reduced frequencies.
-/

namespace MetaMathlibExt

open Finset
open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted
open MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty


open MathlibExt.NumberTheory.PrimeCounting

namespace SieveAnalysis

open MathlibExt.Analysis.SpecialFunctions.TsumInvSqShiftEqPiSqDivSinSqWanted

-- Put positive separated points into distinct bins [jδ,(j+1)δ), j ≥ 1.
private theorem oneSide {ι : Type*} (T : Finset ι) (v : ι → ℝ) {d : ℝ} (hd : 0 < d)
    (hv : ∀ i ∈ T, d ≤ v i) (hs : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → d ≤ |v i - v j|) :
    ∑ i ∈ T, 1 / v i ^ 2 ≤ (Real.pi ^ 2 / 6) / d ^ 2 := by
  classical
  let b (i : ι) := ⌊v i / d⌋₊
  have hb i (hi : i ∈ T) : 1 ≤ b i := Nat.le_floor (by simpa using (one_le_div hd).mpr (hv i hi))
  have hlo i (hi : i ∈ T) : (b i : ℝ) * d ≤ v i :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (hd.le.trans (hv i hi)) hd.le))
  have hup i : v i < ((b i : ℝ) + 1) * d :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (v i / d))
  have hinj : Set.InjOn b (T : Set ι) := by
    intro i hi j hj hij
    by_contra hne
    have h := hs i hi j hj hne
    have hl := hlo i hi
    have hu := hup i
    rw [hij] at hl hu
    exact (not_lt_of_ge h) (abs_lt.mpr ⟨by linarith [hup j], by linarith [hlo j hj]⟩)
  rw [le_div_iff₀ (sq_pos_of_pos hd), sum_mul]
  calc
    _ ≤ ∑ i ∈ T, 1 / (b i : ℝ) ^ 2 := by
      apply sum_le_sum
      intro i hi
      have hbp : 0 < (b i : ℝ) := by exact_mod_cast (hb i hi)
      have hvp := hd.trans_le (hv i hi)
      have hsq := pow_le_pow_left₀ (mul_nonneg hbp.le hd.le) (hlo i hi) 2
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (sq_pos_of_pos hvp) (sq_pos_of_pos hbp)]
      nlinarith only [hsq]
    _ = ∑ k ∈ T.image b, 1 / (k : ℝ) ^ 2 := by rw [sum_image hinj]
    _ ≤ _ := by
      have H : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
        simpa [one_div, inv_pow] using hasSum_zeta_two
      exact (H.summable.sum_le_tsum _ (fun n _ => by positivity)).trans_eq H.tsum_eq

-- Lift the row to the real line. Distinct translates are still separated; discard the
-- center's entire lift, so every remaining point is at least d from the origin.
private theorem cscRow {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hs : ∀ r t, r ≠ t → d ≤ ‖((x r - x t : ℝ) : AddCircle (1 : ℝ))‖) (s : ι) :
    ∑ r ∈ univ.erase s, 1 / Real.sin (Real.pi * (x r - x s)) ^ 2 ≤ 1 / (3 * d ^ 2) := by
  classical
  let α := {r : ι // r ≠ s}
  let v (i : α × ℤ) : ℝ := x i.1.val - x s + i.2
  have hshift (r t : ι) (hrt : r ≠ t) (k : ℤ) : d ≤ |x r - x t + k| := by
    calc d ≤ ‖((x r - x t : ℝ) : AddCircle (1 : ℝ))‖ := hs r t hrt
         _ = ‖((x r - x t + k : ℝ) : AddCircle (1 : ℝ))‖ := by simp
         _ ≤ _ := QuotientAddGroup.norm_mk_le_norm
  have hv (i : α × ℤ) : d ≤ |v i| := hshift _ _ i.1.property i.2
  have hsep (i j : α × ℤ) (hne : i ≠ j) : d ≤ |v i - v j| := by
    by_cases h : i.1 = j.1
    · have hn : i.2 ≠ j.2 := fun h' => hne (Prod.ext h h')
      have hab : (1 : ℝ) ≤ |((i.2 - j.2 : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
      simpa [v, h, Int.cast_sub] using hd1.trans hab
    · have h' : i.1.val ≠ j.1.val := fun he => h (Subtype.ext he)
      convert hshift _ _ h' (i.2 - j.2) using 2
      push_cast
      dsimp [v]
      ring
  let F (i : α × ℤ) := 1 / (v i) ^ 2
  have hF i : 0 ≤ F i := by dsimp [F]; positivity
  have hfin (T : Finset (α × ℤ)) : ∑ i ∈ T, F i ≤ 2 * (Real.pi ^ 2 / 6 / d ^ 2) := by
    rw [← sum_filter_add_sum_filter_not T (fun i => 0 ≤ v i)]
    have hpos := oneSide (T.filter fun i => 0 ≤ v i) v hd
      (fun i hi => by simpa only [abs_of_nonneg (mem_filter.mp hi).2] using hv i)
      (fun i _ j _ => hsep i j)
    have hneg := oneSide (T.filter fun i => ¬ 0 ≤ v i) (fun i => -v i) hd
      (fun i hi => by simpa only [abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)] using hv i)
      (fun i _ j _ hne => by simpa only [neg_sub_neg, abs_sub_comm (v j) (v i)] using hsep i j hne)
    simp only [even_two.neg_pow] at hneg
    dsimp only [F]
    linarith
  have hsm := summable_of_sum_le hF hfin
  have hall := Real.tsum_le_of_sum_le hF hfin
  have hr (r : α) : ∑' n : ℤ, F (r,n) = Real.pi ^ 2 / Real.sin (Real.pi * (x r.val - x s)) ^ 2 := by
    change (∑' n : ℤ, 1 / ((x r.val - x s) + n) ^ 2) = _
    apply tsum_one_div_add_int_sq_eq_pi_sq_div_sin_sq
    rintro ⟨k, hk⟩
    have hz := hshift r.val s r.property (-k)
    rw [← hk, Int.cast_neg, add_neg_cancel, abs_zero] at hz
    linarith
  rw [hsm.tsum_prod] at hall
  simp only [hr, tsum_fintype] at hall
  have hm : Real.pi ^ 2 * (∑ r : α, 1 / Real.sin (Real.pi * (x r.val - x s)) ^ 2) ≤
      Real.pi ^ 2 * (1 / (3 * d ^ 2)) := by
    simpa only [mul_sum, mul_one_div] using hall.trans_eq (by ring)
  rw [sum_subtype (p := fun r => r ≠ s) (univ.erase s) (by simp)
    (fun r => 1 / Real.sin (Real.pi * (x r - x s)) ^ 2)]
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos Real.pi_pos)).mp hm

open scoped ComplexConjugate Matrix.Norms.L2Operator

open Matrix

private theorem constantKernel_eigenvalue_sq_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] (δ : ι → ℝ) (K L : ι → ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hδ : ∀ r, 0 < δ r)
    (hK : ∀ r s, K s r = -K r s)
    (hKL : ∀ r s t,
      K r s * K r t = K s t * (L r s - L r t) +
        (if r = s then K s t * L s t else 0) +
        (if r = t then K s t * L s t else 0) +
        (if s = t then K r s ^ 2 else 0))
    (hLK : ∀ r s, |L r s| ≤ |K r s|)
    (hflat : ∀ r s, δ r = δ s)
    (hA : ∀ s, ∑ r, δ r * K r s ^ 2 ≤ (1 / 3 : ℝ) / δ s)
    (hnorm : ∑ r, ‖u r‖ ^ 2 / δ r = 1)
    (heig : ∀ r, ∑ s, (K r s : ℂ) * u s =
      -Complex.I * μ * u r / δ r) :
    μ ^ 2 ≤ 1 := by
  have hδne : ∀ r, δ r ≠ 0 := fun r ↦ (hδ r).ne'
  have hμ : μ ^ 2 =
      ∑ r, δ r * ‖∑ s, (K r s : ℂ) * u s‖ ^ 2 := by
    calc
      μ ^ 2 = μ ^ 2 * (∑ r, ‖u r‖ ^ 2 / δ r) := by rw [hnorm, mul_one]
      _ = ∑ r, δ r * ‖-Complex.I * μ * u r / δ r‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [norm_div, norm_mul, norm_mul]
        simp only [norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (hδ r)]
        field_simp
        rw [sq_abs]
        ring
      _ = ∑ r, δ r * ‖∑ s, (K r s : ℂ) * u s‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro r _
        rw [heig]
  let T₁ : ℝ := ∑ s, ∑ r, δ r * K r s ^ 2 * ‖u s‖ ^ 2
  let T₂ : ℂ := ∑ s, ∑ t,
    ((δ s + δ t) * K s t * L s t : ℝ) * u s * conj (u t)
  let T₆ : ℝ := ∑ s, ∑ t,
    (δ s + δ t) * K s t ^ 2 * ‖u s‖ * ‖u t‖
  have hdecomp : μ ^ 2 = T₁ + T₂.re := by
    have hc : ((μ ^ 2 : ℝ) : ℂ) = (T₁ : ℂ) + T₂ := by
      calc
        ((μ ^ 2 : ℝ) : ℂ) =
            ((∑ r, δ r * ‖∑ s, (K r s : ℂ) * u s‖ ^ 2 : ℝ) : ℂ) := by
          rw [hμ]
        _ = ∑ r, ∑ t, ∑ s,
            (δ r * (K r s * K r t) : ℝ) * u s * conj (u t) :=
          weightedKernel_norm_sum_expand δ K u
        _ = ∑ r, ∑ s, ∑ t,
            (δ r * (K r s * K r t) : ℝ) * u s * conj (u t) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_comm]
        _ = (T₁ : ℂ) + T₂ := by
          simpa only [T₁, T₂] using
            weightedKernel_triple_reduce δ K L u μ hK hKL heig
    have hr := congrArg Complex.re hc
    simpa only [Complex.add_re, Complex.ofReal_re] using hr
  have hT₁ : T₁ ≤ 1 / 3 := by
    calc
      T₁ = ∑ s, ‖u s‖ ^ 2 * ∑ r, δ r * K r s ^ 2 := by
        simp only [T₁]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ ≤ ∑ s, ‖u s‖ ^ 2 * ((1 / 3 : ℝ) / δ s) := by
        gcongr with s
        exact hA s
      _ = 1 / 3 := by
        calc
          (∑ s, ‖u s‖ ^ 2 * ((1 / 3 : ℝ) / δ s)) =
              (1 / 3 : ℝ) * ∑ s, ‖u s‖ ^ 2 / δ s := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s _
            ring
          _ = 1 / 3 := by rw [hnorm, mul_one]
  have hT₂ : T₂.re ≤ T₆ := by
    calc
      T₂.re ≤ ‖T₂‖ := Complex.re_le_norm _
      _ ≤ ∑ s, ∑ t, ‖((δ s + δ t) * K s t * L s t : ℝ) *
          u s * conj (u t)‖ := by
        simp only [T₂]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ norm_sum_le _ _)
      _ ≤ T₆ := by
        simp only [T₆]
        gcongr with s t
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          RCLike.norm_conj]
        rw [abs_of_pos (add_pos (hδ s) (hδ t)), ← sq_abs (K s t)]
        have hc : 0 ≤ (δ s + δ t) * |K s t| :=
          mul_nonneg (add_pos (hδ s) (hδ t)).le (abs_nonneg _)
        have h := mul_le_mul_of_nonneg_left (hLK s t) hc
        have h' := mul_le_mul_of_nonneg_right h (norm_nonneg (u s))
        have h'' := mul_le_mul_of_nonneg_right h' (norm_nonneg (u t))
        simpa only [mul_assoc, pow_two] using h''
  have hKsq (s t : ι) : K s t ^ 2 = K t s ^ 2 := by
    rw [hK s t]
    ring
  have hswap : (∑ s, ∑ t, δ s * K s t ^ 2 * ‖u s‖ ^ 2) = T₁ := by
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rw [hKsq s t, hflat s t]
  have hswap' : (∑ s, ∑ t, δ s * K s t ^ 2 * ‖u t‖ ^ 2) = T₁ := Finset.sum_comm
  have hT₆ : T₆ ≤ T₁ + T₁ := by
    calc
      T₆ ≤ ∑ s, ∑ t, (δ s * K s t ^ 2 * ‖u s‖ ^ 2 + δ s * K s t ^ 2 * ‖u t‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro s _
        apply Finset.sum_le_sum
        intro t _
        rw [← hflat s t]
        nlinarith only [mul_nonneg (mul_nonneg (hδ s).le (sq_nonneg (K s t)))
          (sq_nonneg (‖u s‖ - ‖u t‖))]
      _ = T₁ + T₁ := by simp only [Finset.sum_add_distrib, hswap, hswap']
  linarith only [hdecomp, hT₁, hT₂, hT₆]

private theorem constantMatrix_norm_le_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (δ : ι → ℝ) (K L : ι → ι → ℝ)
    (hδ : ∀ r, 0 < δ r)
    (hK : ∀ r s, K s r = -K r s)
    (hKL : ∀ r s t,
      K r s * K r t = K s t * (L r s - L r t) +
        (if r = s then K s t * L s t else 0) +
        (if r = t then K s t * L s t else 0) +
        (if s = t then K r s ^ 2 else 0))
    (hLK : ∀ r s, |L r s| ≤ |K r s|)
    (hflat : ∀ r s, δ r = δ s)
    (hA : ∀ s, ∑ r, δ r * K r s ^ 2 ≤ (1 / 3 : ℝ) / δ s) :
    ‖weightedMatrix δ K‖ ≤ 1 := by
  let hHerm : (weightedMatrix δ K).IsHermitian := weightedMatrix_isHermitian δ K hK
  apply hermitian_norm_le_of_eigenvalues_le (weightedMatrix δ K) hHerm (1)
  intro i
  let v : EuclideanSpace ℂ ι := hHerm.eigenvectorBasis i
  let u : ι → ℂ := fun r ↦ Real.sqrt (δ r) * v.ofLp r
  have hnorm : ∑ r, ‖u r‖ ^ 2 / δ r = 1 := by
    calc
      (∑ r, ‖u r‖ ^ 2 / δ r) = ∑ r, ‖v.ofLp r‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro r _
        simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.2 (hδ r)), mul_pow]
        rw [Real.sq_sqrt (hδ r).le]
        field_simp [(hδ r).ne']
      _ = ‖v‖ ^ 2 := (EuclideanSpace.norm_sq_eq v).symm
      _ = 1 := by
        rw [hHerm.eigenvectorBasis.orthonormal.norm_eq_one i]
        norm_num
  have heig : ∀ r, ∑ s, (K r s : ℂ) * u s =
      -Complex.I * hHerm.eigenvalues i * u r / δ r := by
    intro r
    have he := congrFun (hHerm.mulVec_eigenvectorBasis i) r
    simp only [Matrix.mulVec, weightedMatrix, dotProduct, Pi.smul_apply] at he
    change (∑ s, Complex.I * Real.sqrt (δ r) * Real.sqrt (δ s) * K r s *
      v.ofLp s) = (hHerm.eigenvalues i : ℂ) * v.ofLp r at he
    simp only [u]
    have hr : (Real.sqrt (δ r) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (hδ r)).ne'
    have he' : Complex.I * Real.sqrt (δ r) *
        (∑ s, (K r s : ℂ) * (Real.sqrt (δ s) * v.ofLp s)) =
        (hHerm.eigenvalues i : ℂ) * v.ofLp r := by
      rw [Finset.mul_sum]
      calc
        (∑ s, Complex.I * Real.sqrt (δ r) *
            ((K r s : ℂ) * (Real.sqrt (δ s) * v.ofLp s))) =
            ∑ s, Complex.I * Real.sqrt (δ r) * Real.sqrt (δ s) *
              K r s * v.ofLp s := by
          apply Finset.sum_congr rfl
          intro s _
          ring
        _ = (hHerm.eigenvalues i : ℂ) * v.ofLp r := he
    calc
      (∑ s, (K r s : ℂ) * (Real.sqrt (δ s) * v.ofLp s)) =
          (-Complex.I / Real.sqrt (δ r)) *
            (Complex.I * Real.sqrt (δ r) *
              ∑ s, (K r s : ℂ) * (Real.sqrt (δ s) * v.ofLp s)) := by
        field_simp [hr]
        rw [Complex.I_sq]
        ring
      _ = (-Complex.I / Real.sqrt (δ r)) *
          ((hHerm.eigenvalues i : ℂ) * v.ofLp r) := by rw [he']
      _ = -Complex.I * hHerm.eigenvalues i *
          (Real.sqrt (δ r) * v.ofLp r) / δ r := by
        rw [show ((δ r : ℝ) : ℂ) = (Real.sqrt (δ r) : ℂ) ^ 2 by
          exact_mod_cast (Real.sq_sqrt (hδ r).le).symm]
        field_simp [hr]
  have hsquare : hHerm.eigenvalues i ^ 2 ≤ 1 :=
    constantKernel_eigenvalue_sq_le δ K L u (hHerm.eigenvalues i)
      hδ hK hKL hLK hflat hA hnorm heig
  rw [← sq_abs] at hsquare
  nlinarith [abs_nonneg (hHerm.eigenvalues i)]

private theorem sharpHilbert {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x δ : ι → ℝ) (z : ι → ℂ) (hδ : ∀ r, 0 < δ r)
    (hflat : ∀ r s, δ r = δ s) (hsmall : ∀ r, δ r ≤ 1)
    (hsep : ∀ r s, r ≠ s →
      δ r ≤ ‖((x r - x s : ℝ) : AddCircle (1 : ℝ))‖) :
    ‖∑ r, ∑ s ∈ Finset.univ.erase r,
        z r * conj (z s) / Real.sin (Real.pi * (x r - x s))‖ ≤
      1 * ∑ r, ‖z r‖ ^ 2 / δ r := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hsin : ∀ r s, r ≠ s → Real.sin (Real.pi * (x r - x s)) ≠ 0 :=
      sine_ne_zero_of_circle_separated x δ hδ hsep
    have hA (s : ι) : ∑ r, δ r * cosecantKernel x r s ^ 2 ≤ (1 / 3 : ℝ) / δ s := by
      have hR := cscRow x (hδ s) (hsmall s) (fun r t hrt => hflat s r ▸ hsep r t hrt) s
      calc
        _ = (δ s) * ∑ r ∈ Finset.univ.erase s, 1 / Real.sin (Real.pi * (x r - x s)) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
          simp only [cosecantKernel, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
          apply Finset.sum_congr rfl
          intro r hr
          rw [ite_eq_right (Finset.mem_erase.mp hr).1, hflat r s, div_pow, one_pow]
        _ ≤ δ s * (1 / (3 * δ s ^ 2)) := mul_le_mul_of_nonneg_left hR (hδ s).le
        _ = _ := by field_simp [(hδ s).ne']
    have hmatrix : ‖weightedMatrix δ (cosecantKernel x)‖ ≤ 1 :=
      constantMatrix_norm_le_one δ (cosecantKernel x) (cotangentKernel x)
        hδ (cosecantKernel_skew x) (cosecantKernel_mul_identity x hsin)
        (cotangentKernel_abs_le_cosecantKernel_abs x) hflat hA
    have hsum :
        (∑ r, ∑ s ∈ Finset.univ.erase r,
            z r * conj (z s) / Real.sin (Real.pi * (x r - x s))) =
          ∑ r, ∑ s, z r * conj (z s) * cosecantKernel x r s := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
      simp only [cosecantKernel, ↓reduceIte, Complex.ofReal_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro s hs
      have hrs : s ≠ r := (Finset.mem_erase.mp hs).1
      have hrs' : r ≠ s := Ne.symm hrs
      simp only [hrs', ite_false]
      push_cast
      ring
    rw [hsum]
    exact bilinear_le_of_weightedMatrix_norm δ (cosecantKernel x) (1)
      hδ z hmatrix

private theorem sharpCrossSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (x δ : ι → ℝ) (v : ι → ℂ) (hδ : ∀ r, 0 < δ r)
    (hflat : ∀ r s, δ r = δ s) (hsmall : ∀ r, δ r ≤ 1)
    (hsep : ∀ r s, r ≠ s →
      δ r ≤ ‖((x r - x s : ℝ) : AddCircle (1 : ℝ))‖) :
    ‖∑ r, ∑ s ∈ Finset.univ.erase r,
        v r * conj (v s) *
          ∑ n ∈ Finset.range N, btAddChar (n * (x r - x s))‖ ≤
      1 * ∑ r, ‖v r‖ ^ 2 / δ r := by
  let c₀ : ℝ := -1 / 2
  let c₁ : ℝ := N - 1 / 2
  let z₀ : ι → ℂ := fun r => v r * btAddChar (c₀ * x r)
  let z₁ : ι → ℂ := fun r => v r * btAddChar (c₁ * x r)
  let H₀ : ℂ := ∑ r, ∑ s ∈ Finset.univ.erase r,
    z₀ r * conj (z₀ s) / Real.sin (Real.pi * (x r - x s))
  let H₁ : ℂ := ∑ r, ∑ s ∈ Finset.univ.erase r,
    z₁ r * conj (z₁ s) / Real.sin (Real.pi * (x r - x s))
  have norm_twist (c : ℝ) (r : ι) : ‖v r * btAddChar (c * x r)‖ = ‖v r‖ := by
    simp only [norm_mul, btAddChar_norm, mul_one]
  have hH₀ : ‖H₀‖ ≤ 1 * ∑ r, ‖v r‖ ^ 2 / δ r := by
    simpa only [H₀, z₀, norm_twist] using sharpHilbert x δ z₀ hδ hflat hsmall hsep
  have hH₁ : ‖H₁‖ ≤ 1 * ∑ r, ‖v r‖ ^ 2 / δ r := by
    simpa only [H₁, z₁, norm_twist] using sharpHilbert x δ z₁ hδ hflat hsmall hsep
  have hcross :
      (∑ r, ∑ s ∈ Finset.univ.erase r,
          v r * conj (v s) *
            ∑ n ∈ Finset.range N, btAddChar (n * (x r - x s))) =
        Complex.I / 2 * (H₀ - H₁) := by
    have hterm (r s : ι) (hrs : s ∈ Finset.univ.erase r) :
        v r * conj (v s) *
            (∑ n ∈ Finset.range N, btAddChar (n * (x r - x s))) =
          Complex.I / 2 *
            (z₀ r * conj (z₀ s) / Real.sin (Real.pi * (x r - x s)) -
              z₁ r * conj (z₁ s) / Real.sin (Real.pi * (x r - x s))) := by
      have hrs' : r ≠ s := Ne.symm (Finset.mem_erase.mp hrs).1
      rw [btGeomSum N (btSine_ne_zero_of_circle_separated x δ hδ hsep r s hrs')]
      rw [show -(x r - x s) / 2 = c₀ * (x r - x s) by simp only [c₀]; ring]
      rw [show (N : ℝ) * (x r - x s) - (x r - x s) / 2 =
        c₁ * (x r - x s) by simp only [c₁]; ring]
      simp only [z₀, z₁]
      rw [btPhase_pair x v c₀ r s, btPhase_pair x v c₁ r s]
      push_cast
      ring
    rw [show (∑ r, ∑ s ∈ Finset.univ.erase r,
        v r * conj (v s) *
          ∑ n ∈ Finset.range N, btAddChar (n * (x r - x s))) =
        ∑ r, ∑ s ∈ Finset.univ.erase r, Complex.I / 2 *
          (z₀ r * conj (z₀ s) / Real.sin (Real.pi * (x r - x s)) -
            z₁ r * conj (z₁ s) / Real.sin (Real.pi * (x r - x s))) by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s hs
      exact hterm r s hs]
    simp only [H₀, H₁]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
  rw [hcross]
  calc
    ‖Complex.I / 2 * (H₀ - H₁)‖ = 1 / 2 * ‖H₀ - H₁‖ := by
      rw [norm_mul, norm_div, Complex.norm_I]
      norm_num
    _ ≤ 1 / 2 * (‖H₀‖ + ‖H₁‖) := by
      gcongr
      exact norm_sub_le H₀ H₁
    _ ≤ 1 / 2 * ((1 * ∑ r, ‖v r‖ ^ 2 / δ r) +
        1 * ∑ r, ‖v r‖ ^ 2 / δ r) := by gcongr
    _ = 1 * ∑ r, ‖v r‖ ^ 2 / δ r := by ring

private theorem sharpSynthesis {ι : Type*} [Fintype ι]
    (N : ℕ) (x δ : ι → ℝ) (v : ι → ℂ) (hδ : ∀ r, 0 < δ r)
    (hflat : ∀ r s, δ r = δ s) (hsmall : ∀ r, δ r ≤ 1)
    (hsep : ∀ r s, r ≠ s →
      δ r ≤ ‖((x r - x s : ℝ) : AddCircle (1 : ℝ))‖) :
    ∑ n ∈ Finset.range N, ‖∑ r, v r * btAddChar (n * x r)‖ ^ 2 ≤
      ∑ r, (N + 1 / δ r) * ‖v r‖ ^ 2 := by
  classical
  let C : ℂ := ∑ r, ∑ s ∈ Finset.univ.erase r,
    v r * conj (v s) *
      ∑ n ∈ Finset.range N, btAddChar (n * (x r - x s))
  have hC : ‖C‖ ≤ 1 * ∑ r, ‖v r‖ ^ 2 / δ r := by
    simpa only [C] using sharpCrossSum N x δ v hδ hflat hsmall hsep
  have hdiag (r : ι) :
      v r * conj (v r) *
          (∑ n ∈ Finset.range N, btAddChar (n * (x r - x r))) =
        ((N : ℝ) * ‖v r‖ ^ 2 : ℝ) := by
    rw [sub_self]
    simp only [mul_zero, btAddChar_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    rw [← Complex.mul_conj']
    ring
  have hfull :
      ((∑ n ∈ Finset.range N,
          ‖∑ r, v r * btAddChar (n * x r)‖ ^ 2 : ℝ) : ℂ) =
        ((N : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) + C := by
    rw [btSynthesis_expand]
    simp only [C]
    calc
      (∑ r, ∑ s, v r * conj (v s) *
          ∑ n ∈ Finset.range N, btAddChar (n * (x r - x s))) =
          ∑ r, ((∑ s ∈ Finset.univ.erase r,
            v r * conj (v s) *
              ∑ n ∈ Finset.range N, btAddChar (n * (x r - x s))) +
                v r * conj (v r) *
                  ∑ n ∈ Finset.range N, btAddChar (n * (x r - x r))) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ r)]
      _ = ∑ r, ((∑ s ∈ Finset.univ.erase r,
            v r * conj (v s) *
              ∑ n ∈ Finset.range N, btAddChar (n * (x r - x s))) +
                ((N : ℝ) * ‖v r‖ ^ 2 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [hdiag]
      _ = ((N : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) +
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            v r * conj (v s) *
              ∑ n ∈ Finset.range N, btAddChar (n * (x r - x s)) := by
        push_cast
        simp_rw [Finset.sum_add_distrib]
        rw [Finset.mul_sum]
        ring
  have hdecomp :
      (∑ n ∈ Finset.range N, ‖∑ r, v r * btAddChar (n * x r)‖ ^ 2) =
        (N : ℝ) * ∑ r, ‖v r‖ ^ 2 + C.re := by
    have hre := congrArg Complex.re hfull
    simpa only [Complex.ofReal_re, Complex.add_re] using hre
  rw [hdecomp]
  calc
    (N : ℝ) * ∑ r, ‖v r‖ ^ 2 + C.re ≤
        (N : ℝ) * ∑ r, ‖v r‖ ^ 2 + ‖C‖ := by
      gcongr
      exact Complex.re_le_norm C
    _ ≤ (N : ℝ) * ∑ r, ‖v r‖ ^ 2 +
        1 * ∑ r, ‖v r‖ ^ 2 / δ r := by gcongr
    _ = ∑ r, (N + 1 / δ r) * ‖v r‖ ^ 2 := by
      rw [Finset.mul_sum]
      simp_rw [add_mul, Finset.sum_add_distrib]
      apply congrArg₂ (· + ·) rfl
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      field_simp [(hδ r).ne']


private theorem sharpLargeSieve {ι : Type*} [Fintype ι]
    (N : ℕ) (x δ : ι → ℝ) (a : ℕ → ℂ) (hδ : ∀ r, 0 < δ r)
    (hflat : ∀ r s, δ r = δ s) (hsmall : ∀ r, δ r ≤ 1)
    (hsep : ∀ r s, r ≠ s →
      δ r ≤ ‖((x r - x s : ℝ) : AddCircle (1 : ℝ))‖) :
    ∑ r, (N + 1 / δ r)⁻¹ *
        ‖∑ n ∈ Finset.range N, a n *
          Complex.exp (((2 * Real.pi * (n * x r) : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  classical
  change ∑ r, (N + 1 / δ r)⁻¹ *
      ‖∑ n ∈ Finset.range N, a n * btAddChar (n * x r)‖ ^ 2 ≤ _
  let D : ι → ℝ := fun r => N + 1 / δ r
  let S : ι → ℂ := fun r => ∑ n ∈ Finset.range N, a n * btAddChar (n * x r)
  let w : ι → ℝ := fun r => (D r)⁻¹
  let v : ι → ℂ := fun r => w r * S r
  let T : ℕ → ℂ := fun n => ∑ r, v r * btAddChar (n * (-x r))
  let L : ℝ := ∑ r, w r * ‖S r‖ ^ 2
  let A : ℝ := ∑ n ∈ Finset.range N, ‖a n‖ ^ 2
  let B : ℝ := ∑ n ∈ Finset.range N, ‖T n‖ ^ 2
  have hD (r : ι) : 0 < D r := by
    simp only [D]
    have hthree : 0 < 1 / δ r :=
      one_div_pos.mpr (hδ r)
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) hthree
  have hw (r : ι) : 0 < w r := by
    exact inv_pos.mpr (hD r)
  have hL0 : 0 ≤ L := by
    simp only [L]
    apply Finset.sum_nonneg
    intro r _
    exact mul_nonneg (hw r).le (sq_nonneg _)
  have hA0 : 0 ≤ A := by
    simp only [A]
    exact Finset.sum_nonneg fun n _ => sq_nonneg ‖a n‖
  have hsepNeg : ∀ r s, r ≠ s →
      δ r ≤ ‖(((-x r) - (-x s) : ℝ) : AddCircle (1 : ℝ))‖ := by
    intro r s hrs
    have h := hsep r s hrs
    have heq : ((-x r - -x s : ℝ) : AddCircle (1 : ℝ)) =
        -((x r - x s : ℝ) : AddCircle (1 : ℝ)) := by
      congr 1
      ring
    rw [heq, norm_neg]
    exact h
  have hSynth : B ≤ ∑ r, D r * ‖v r‖ ^ 2 := by
    simpa only [B, T, D] using sharpSynthesis N (fun r => -x r) δ v hδ hflat hsmall hsepNeg
  have hDv : ∑ r, D r * ‖v r‖ ^ 2 = L := by
    apply Finset.sum_congr rfl
    intro r _
    simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hw r)]
    have hDne := (hD r).ne'
    simp only [w]
    field_simp
  have hB : B ≤ L := hSynth.trans_eq hDv
  have hconjS (r : ι) :
      (∑ n ∈ Finset.range N, conj (a n) * btAddChar (n * (-x r))) =
        conj (S r) := by
    simp only [S, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [btAddChar_conj]
    rw [show -(n * x r) = n * (-x r) by ring]
  have hdual : (L : ℂ) = ∑ n ∈ Finset.range N, conj (a n) * T n := by
    calc
      (L : ℂ) = ∑ r, (w r : ℂ) * (S r * conj (S r)) := by
        simp only [L]
        push_cast
        apply Finset.sum_congr rfl
        intro r _
        rw [Complex.mul_conj']
      _ = ∑ r, v r * conj (S r) := by
        apply Finset.sum_congr rfl
        intro r _
        simp only [v]
        ring
      _ = ∑ r, ∑ n ∈ Finset.range N,
          conj (a n) * (v r * btAddChar (n * (-x r))) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [← hconjS r, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ = ∑ n ∈ Finset.range N, conj (a n) * T n := by
        simp only [T]
        calc
          (∑ r, ∑ n ∈ Finset.range N,
              conj (a n) * (v r * btAddChar (n * -x r))) =
              ∑ n ∈ Finset.range N, ∑ r,
                conj (a n) * (v r * btAddChar (n * -x r)) := by
            rw [Finset.sum_comm]
          _ = ∑ n ∈ Finset.range N, conj (a n) *
              ∑ r, v r * btAddChar (n * -x r) := by
            apply Finset.sum_congr rfl
            intro n _
            rw [Finset.mul_sum]
  have htriangle : L ≤ ∑ n ∈ Finset.range N, ‖a n‖ * ‖T n‖ := by
    calc
      L = ‖(L : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
      _ = ‖∑ n ∈ Finset.range N, conj (a n) * T n‖ := by rw [← hdual]
      _ ≤ ∑ n ∈ Finset.range N, ‖conj (a n) * T n‖ :=
        norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, ‖a n‖ * ‖T n‖ := by
        apply Finset.sum_congr rfl
        intro n _
        rw [norm_mul, RCLike.norm_conj]
  have htriangle0 : 0 ≤ ∑ n ∈ Finset.range N, ‖a n‖ * ‖T n‖ := by
    positivity
  have hsq : L ^ 2 ≤ A * B := by
    calc
      L ^ 2 ≤ (∑ n ∈ Finset.range N, ‖a n‖ * ‖T n‖) ^ 2 :=
        pow_le_pow_left₀ hL0 htriangle 2
      _ ≤ (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) *
          ∑ n ∈ Finset.range N, ‖T n‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) _ _
      _ = A * B := by rfl
  have hsq' : L ^ 2 ≤ A * L := hsq.trans (mul_le_mul_of_nonneg_left hB hA0)
  have hLA : L ≤ A := by
    by_cases hLzero : L = 0
    · rw [hLzero]
      exact hA0
    · have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLzero)
      nlinarith
  simpa only [L, w, D, S, A] using hLA

end SieveAnalysis

-- Keep the trivial coefficient separate: this is the step that can be iterated after twisting.
open Classical in
private theorem omittedEnergy {G : Type*} [AddCommGroup G] [Fintype G]
    (R : Finset G) (f : G → ℂ) (hR : R.card < Fintype.card G) (hf : ∀ x ∈ R, f x = 0) :
    (R.card : ℝ) / (Fintype.card G - (R.card : ℝ)) * ‖∑ x, f x‖ ^ 2 ≤
      ∑ ψ ∈ univ.erase (1 : AddChar G ℂ), ‖dftFun f ψ‖ ^ 2 := by
  classical
  have h := sum_norm_sq_dftFun_le_of_eq_zero_of_notMem (f := f) (A := Rᶜ)
    (B := {(1 : AddChar G ℂ)}) (fun x hx => hf x (by simpa using hx))
  have htriv : dftFun f (1 : AddChar G ℂ) = ∑ x, f x := by simp [dftFun]
  rw [sum_singleton, card_singleton, Nat.cast_one, mul_one, card_compl,
    Nat.cast_sub hR.le, htriv, ← sum_erase_add _ _ (mem_univ (1 : AddChar G ℂ)), htriv] at h
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 0 < (Fintype.card G : ℝ) - R.card := sub_pos.mpr (by exact_mod_cast hR)
  rw [div_mul_eq_mul_div, le_div_iff₀ hn] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  linarith only [h]

open Classical in
private theorem omittedTwist {k : ℕ} [NeZero k] (R : Finset (ZMod k))
    (hR : R.card < k) (M : Finset ℤ) (c : ℤ → ℂ) (ha : ∀ m ∈ M, (m : ZMod k) ∉ R) :
    (R.card : ℝ) / ((k : ℝ) - R.card) * ‖∑ m ∈ M, c m‖ ^ 2 ≤
      ∑ ψ ∈ univ.erase (1 : AddChar (ZMod k) ℂ), ‖∑ m ∈ M, ψ (m : ZMod k) * c m‖ ^ 2 := by
  classical
  let f (x : ZMod k) : ℂ := ∑ m ∈ M, if (m : ZMod k) = x then c m else 0
  have hf (x : ZMod k) (hx : x ∈ R) : f x = 0 := by
    refine sum_eq_zero fun m hm => ite_eq_right ?_
    exact fun he => ha m hm (he ▸ hx)
  have herr := omittedEnergy R f (by simpa only [ZMod.card] using hR) hf
  have hF (ψ : AddChar (ZMod k) ℂ) : dftFun f ψ = ∑ m ∈ M, ψ (m : ZMod k) * c m := by
    simp only [dftFun, f, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp
  have hsum : ∑ x, f x = ∑ m ∈ M, c m := by
    simp only [f]
    rw [sum_comm]
    simp
  simpa only [ZMod.card, hsum, hF] using herr

-- A block records a prime-power modulus and its omitted residues.  The local energy estimate
-- does not require coprimality; this only enters in identifying distinct global frequencies.
private structure ResidueBlock where
  size : ℕ
  pos : 0 < size
  excluded : Finset (ZMod size)
  proper : excluded.card < size

private noncomputable def ResidueBlock.odds (B : ResidueBlock) : ℝ :=
  B.excluded.card / ((B.size : ℝ) - B.excluded.card)

private noncomputable def blockEnergy (M : Finset ℤ) : List ResidueBlock → (ℤ → ℂ) → ℝ
  | [], c => ‖∑ m ∈ M, c m‖ ^ 2
  | B :: Bs, c => by
    classical
    let _ : NeZero B.size := ⟨B.pos.ne'⟩
    exact ∑ ψ ∈ univ.erase (1 : AddChar (ZMod B.size) ℂ),
      blockEnergy M Bs (fun m => ψ (m : ZMod B.size) * c m)

private theorem blockLower (M : Finset ℤ) (Bs : List ResidueBlock)
    (ha : ∀ B ∈ Bs, ∀ m ∈ M, (m : ZMod B.size) ∉ B.excluded) (c : ℤ → ℂ) :
    (Bs.map ResidueBlock.odds).prod * ‖∑ m ∈ M, c m‖ ^ 2 ≤ blockEnergy M Bs c := by
  classical
  induction Bs generalizing c with
  | nil => simp [blockEnergy]
  | cons B Bs ih =>
    let _ : NeZero B.size := ⟨B.pos.ne'⟩
    have ht := omittedTwist B.excluded B.proper M c (ha B (by simp))
    have hn : 0 ≤ (Bs.map ResidueBlock.odds).prod := by
      apply List.prod_nonneg
      intro t ht
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ht
      exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast b.proper.le))
    simp only [List.map_cons, List.prod_cons, blockEnergy]
    rw [mul_right_comm, mul_comm _ (Bs.map ResidueBlock.odds).prod]
    calc
      _ ≤ (Bs.map ResidueBlock.odds).prod *
          ∑ ψ ∈ univ.erase (1 : AddChar (ZMod B.size) ℂ),
            ‖∑ m ∈ M, ψ (m : ZMod B.size) * c m‖ ^ 2 := mul_le_mul_of_nonneg_left ht hn
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun ψ _ => ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)) _

-- Passing from integer representatives to residues loses neither omitted classes nor avoidance.
private theorem residueImage {k : ℕ} (O : Finset ℤ)
    (hO : ∀ r ∈ O, 0 ≤ r ∧ r < (k : ℤ)) :
    (O.image (fun r : ℤ => (r : ZMod k))).card = O.card := by
  apply card_image_of_injOn
  intro x hx y hy hxy
  have h := (ZMod.intCast_eq_intCast_iff x y k).mp hxy
  change x % (k : ℤ) = y % (k : ℤ) at h
  simpa only [Int.emod_eq_of_lt (hO x hx).1 (hO x hx).2,
    Int.emod_eq_of_lt (hO y hy).1 (hO y hy).2] using h

private theorem residueAvoid {k : ℕ} (O : Finset ℤ)
    (hO : ∀ r ∈ O, 0 ≤ r ∧ r < (k : ℤ)) (m : ℤ) (hm : m % (k : ℤ) ∉ O) :
    (m : ZMod k) ∉ O.image (fun r : ℤ => (r : ZMod k)) := by
  rintro h
  obtain ⟨x, hx, hxm⟩ := mem_image.mp h
  have h := (ZMod.intCast_eq_intCast_iff x m k).mp hxm
  change x % (k : ℤ) = m % (k : ℤ) at h
  rw [Int.emod_eq_of_lt (hO x hx).1 (hO x hx).2] at h
  exact hm (h ▸ hx)

private theorem denominator_ge_one (S : Finset ℕ) (β : ℕ → ℕ) (Ω : ℕ → Finset ℤ)
    (hΩcard : ∀ p ∈ S, (Ω p).card < p ^ β p) {Q : ℝ} (hQ : 1 ≤ Q) :
    1 ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∏ p ∈ q.primeFactors,
      (if p ∈ S ∧ q.factorization p = β p then
        ((Ω p).card : ℝ) / ((p : ℝ) ^ β p - (Ω p).card) else 0) := by
  let w (q : ℕ) := ∏ p ∈ q.primeFactors, if p ∈ S ∧ q.factorization p = β p then
    ((Ω p).card : ℝ) / ((p : ℝ) ^ β p - (Ω p).card) else 0
  have h1 : 1 ∈ Finset.Icc 1 ⌊Q⌋₊ := mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hQ)⟩
  have hw (q : ℕ) : 0 ≤ w q := by
    refine prod_nonneg fun p _ => ?_
    split_ifs with hp
    · exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (hΩcard p hp.1).le))
    · exact le_rfl
  calc
    1 = w 1 := by simp [w]
    _ ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, w q := single_le_sum (fun q _ => hw q) h1

open Classical in
private noncomputable def mkBlock (k : ℕ) (hk : 0 < k) (O : Finset ℤ)
    (hO : ∀ r ∈ O, 0 ≤ r ∧ r < (k : ℤ)) (hc : O.card < k) : ResidueBlock where
  size := k
  pos := hk
  excluded := O.image (fun r : ℤ => (r : ZMod k))
  proper := (residueImage O hO).trans_lt hc

private noncomputable def blocksFor (q : ℕ) (B : ℕ → ResidueBlock) : List ResidueBlock :=
  q.primeFactors.toList.map B

private theorem blockOdds_eq (q : ℕ) (B : ℕ → ResidueBlock) :
    ((blocksFor q B).map ResidueBlock.odds).prod = ∏ p ∈ q.primeFactors, (B p).odds := by
  simp [blocksFor, List.map_map, Function.comp_def]

-- The arithmetic part needs an unweighted sum of disjoint nontrivial character blocks.
open Classical in
private theorem card_le_from_energy (M : Finset ℤ) (N : ℕ) (S : Finset ℕ)
    (β : ℕ → ℕ) (Ω : ℕ → Finset ℤ) (hc : ∀ p ∈ S, (Ω p).card < p ^ β p)
    (Q : ℝ) (hQ : 1 ≤ Q) (B : ℕ → ResidueBlock)
    (hw : ∀ p ∈ S, (B p).odds = ((Ω p).card : ℝ) / ((p : ℝ) ^ β p - (Ω p).card))
    (ha : ∀ p ∈ S, ∀ m ∈ M, (m : ZMod (B p).size) ∉ (B p).excluded)
    (hu : (∑ q ∈ Icc 1 ⌊Q⌋₊, if ∀ p ∈ q.primeFactors, p ∈ S ∧ q.factorization p = β p then
        blockEnergy M (blocksFor q B) (fun _ => 1) else 0) ≤ (N + Q ^ 2) * M.card) :
    (M.card : ℝ) ≤ (N + Q ^ 2) / ∑ q ∈ Icc 1 ⌊Q⌋₊, ∏ p ∈ q.primeFactors,
      (if p ∈ S ∧ q.factorization p = β p then
        ((Ω p).card : ℝ) / ((p : ℝ) ^ β p - (Ω p).card) else 0) := by
  let w (q : ℕ) := ∏ p ∈ q.primeFactors,
    (if p ∈ S ∧ q.factorization p = β p then
      ((Ω p).card : ℝ) / ((p : ℝ) ^ β p - (Ω p).card) else 0)
  change _ ≤ _ / ∑ q ∈ Icc 1 ⌊Q⌋₊, w q
  have hpos : 0 < ∑ q ∈ Icc 1 ⌊Q⌋₊, w q := zero_lt_one.trans_le (denominator_ge_one S β Ω hc hQ)
  rw [le_div_iff₀ hpos]
  by_cases hm : M.card = 0
  · rw [hm, Nat.cast_zero, zero_mul]
    positivity
  have hsq : (∑ q ∈ Icc 1 ⌊Q⌋₊, w q) * (M.card : ℝ) ^ 2 ≤ (N + Q ^ 2) * M.card := by
    refine le_trans ?_ hu
    rw [sum_mul]
    refine sum_le_sum fun q _ => ?_
    split_ifs with hq
    · have hwise : ∀ b ∈ blocksFor q B, ∀ m ∈ M, (m : ZMod b.size) ∉ b.excluded := by
        intro b hb
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
        exact ha p (hq p (by simpa using hp)).1
      have h := blockLower M (blocksFor q B) hwise (fun _ => 1)
      have hweight : w q = ∏ p ∈ q.primeFactors, (B p).odds := by
        refine prod_congr rfl fun p hp => ?_
        rw [ite_eq_left (hq p hp), hw p (hq p hp).1]
      simpa only [blockOdds_eq, sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast,
        hweight] using h
    · push Not at hq
      obtain ⟨p, hp, hbad⟩ := hq
      have hzero : w q = 0 := by
        refine prod_eq_zero hp ?_
        exact ite_eq_right (by tauto)
      simp [hzero]
  have hmc : 0 < (M.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  apply (mul_le_mul_iff_left₀ hmc).mp
  convert hsq using 1
  ring


private theorem charNat {k : ℕ} (ψ : AddChar (ZMod k) ℂ) (n : ℕ) :
    ψ (n : ZMod k) = ψ 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, AddChar.map_add_eq_mul, ih, pow_succ]

private theorem charInt {k : ℕ} (ψ : AddChar (ZMod k) ℂ) (m : ℤ) :
    ψ (m : ZMod k) = ψ 1 ^ m := by
  cases m with
  | ofNat n => simpa using charNat ψ n
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, Int.cast_neg,
      Int.cast_natCast, zpow_neg, zpow_natCast, ← charNat]
    apply eq_inv_of_mul_eq_one_left
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

private theorem charInj {k : ℕ} [NeZero k] :
    Function.Injective (fun ψ : AddChar (ZMod k) ℂ => ψ 1) := by
  intro ψ φ h
  change ψ 1 = φ 1 at h
  ext x
  rw [← ZMod.natCast_zmod_val x, charNat, charNat, h]

private theorem charTorsion {k : ℕ} (ψ : AddChar (ZMod k) ℂ) : ψ 1 ^ k = 1 := by
  rw [← charNat]
  simp

private noncomputable def spectrum : List ResidueBlock → Finset ℂ
  | [] => {1}
  | B :: Bs => by
    classical
    let _ : NeZero B.size := ⟨B.pos.ne'⟩
    exact (((univ.erase (1 : AddChar (ZMod B.size) ℂ)) ×ˢ spectrum Bs).image
      (fun t => t.1 1 * t.2))

private def period (Bs : List ResidueBlock) : ℕ := (Bs.map ResidueBlock.size).prod

private theorem period_pos (Bs : List ResidueBlock) : 0 < period Bs := by
  induction Bs with
  | nil => decide
  | cons B Bs ih => exact Nat.mul_pos B.pos ih

private theorem specTorsion (Bs : List ResidueBlock) (z : ℂ) (hz : z ∈ spectrum Bs) :
    z ^ period Bs = 1 := by
  classical
  induction Bs generalizing z with
  | nil => simpa [spectrum, period] using hz
  | cons B Bs ih =>
    let _ : NeZero B.size := ⟨B.pos.ne'⟩
    obtain ⟨⟨ψ,w⟩, h, rfl⟩ := mem_image.mp hz
    change (ψ 1 * w) ^ (B.size * period Bs) = 1
    rw [mul_pow, pow_mul, charTorsion, one_pow, one_mul, Nat.mul_comm, pow_mul,
      ih _ (mem_product.mp h).2, one_pow]

private theorem torsion_ne_zero {x : ℂ} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) : x ≠ 0 := by
  rintro rfl
  simp [hn.ne'] at hx

-- Raising to k is injective on the n-th roots when k and n are coprime.
private theorem eq_of_coprime_pow {n k : ℕ} (hn : 0 < n) (hc : Nat.Coprime n k)
    {x y : ℂ} (hx : x ^ n = 1) (hy : y ^ n = 1) (he : x ^ k = y ^ k) : x = y := by
  have hz := torsion_ne_zero hn hy
  have h₁ : (x / y) ^ n = 1 := by rw [div_pow, hx, hy, div_one]
  have h₂ : (x / y) ^ k = 1 := by rw [div_pow, he, div_self (pow_ne_zero _ hz)]
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₁) (orderOf_dvd_of_pow_eq_one h₂)
  rw [hc.gcd_eq_one, Nat.dvd_one] at ho
  exact (div_eq_one_iff_eq hz).mp (orderOf_eq_one_iff.mp ho)

private theorem coprimePeriod (p : ℕ) (hp : p.Prime) (β : ℕ → ℕ) (B : ℕ → ResidueBlock)
    (l : List ℕ) (hn : p ∉ l) (hl : ∀ t ∈ l, t.Prime ∧ (B t).size = t ^ β t) :
    Nat.Coprime p (period (l.map B)) := by
  induction l with
  | nil => simp [period]
  | cons t ts ih =>
    have ht := hl t (by simp)
    change Nat.Coprime p ((B t).size * period (ts.map B))
    rw [ht.2, Nat.coprime_mul_iff_right]
    exact ⟨((Nat.coprime_primes hp ht.1).mpr (by rintro rfl; simp at hn)).pow_right _,
      ih (fun h => hn (List.mem_cons_of_mem _ h)) (fun u hu => hl u (List.mem_cons_of_mem _ hu))⟩

private theorem spectrumProductInj (B : ResidueBlock) (Bs : List ResidueBlock)
    [NeZero B.size] (hcop : Nat.Coprime B.size (period Bs)) :
    Set.InjOn (fun t : AddChar (ZMod B.size) ℂ × ℂ => t.1 1 * t.2)
      (((univ.erase (1 : AddChar (ZMod B.size) ℂ)) ×ˢ spectrum Bs : Finset _) : Set _) := by
  rintro ⟨ψ,x⟩ hx ⟨φ,y⟩ hy h
  change ψ 1 * x = φ 1 * y at h
  have hx' := specTorsion Bs x (mem_product.mp hx).2
  have hy' := specTorsion Bs y (mem_product.mp hy).2
  have he := congrArg (· ^ B.size) h
  simp only [mul_pow, charTorsion, one_mul] at he
  have hxy := eq_of_coprime_pow (period_pos _) hcop.symm hx' hy' he
  subst y
  exact Prod.ext (charInj (mul_right_cancel₀ (torsion_ne_zero (period_pos _) hx') h)) rfl

-- A nontrivial local character may be imprimitive, but its order still has prime support {p}.
private theorem localSupport (p b : ℕ) (hp : p.Prime) {k : ℕ} [NeZero k] (hk : k = p ^ b)
    (ψ : AddChar (ZMod k) ℂ) (hψ : ψ ≠ 1) : (orderOf (ψ 1)).primeFactors = {p} := by
  have hd := orderOf_dvd_of_pow_eq_one (charTorsion ψ)
  have hn := ne_zero_of_dvd_ne_zero (NeZero.ne k) hd
  have hne : orderOf (ψ 1) ≠ 1 := by
    intro h
    exact hψ (charInj (by simpa using orderOf_eq_one_iff.mp h))
  have onlyp (t : ℕ) (ht : t.Prime) (htd : t ∣ orderOf (ψ 1)) : t = p := by
    have hpow := htd.trans hd
    rw [hk] at hpow
    exact (Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow hpow)
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
  have hpd : p ∣ orderOf (ψ 1) := onlyp r hr hrd ▸ hrd
  ext t
  simp only [Nat.mem_primeFactors, mem_singleton]
  exact ⟨fun h => onlyp t h.1 h.2.1, fun h => h ▸ ⟨hp, hpd, hn⟩⟩

-- Extract the order of each component by raising to the other component's order.
private theorem coprimeOrderProduct {x y : ℂ} (ha : 0 < orderOf x) (hb : 0 < orderOf y)
    (hc : Nat.Coprime (orderOf x) (orderOf y)) : orderOf (x * y) = orderOf x * orderOf y := by
  let n := orderOf (x * y)
  have he : (x * y) ^ n = 1 := pow_orderOf_eq_one _
  have swap (v : ℂ) (a b : ℕ) : (v ^ a) ^ b = (v ^ b) ^ a := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have part {v w : ℂ} (hv : 0 < orderOf v) (hvw : Nat.Coprime (orderOf v) (orderOf w))
      (h : (v * w) ^ n = 1) : orderOf v ∣ n := by
    apply orderOf_dvd_of_pow_eq_one
    apply eq_of_coprime_pow hv hvw (y := 1)
    · rw [swap v, pow_orderOf_eq_one, one_pow]
    · exact one_pow _
    · have h' := congrArg (fun t : ℂ => t ^ orderOf w) h
      simpa only [mul_pow, swap w n, pow_orderOf_eq_one, one_pow, mul_one] using h'
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul, Nat.mul_comm,
      pow_mul, pow_orderOf_eq_one, one_pow]
  · exact hc.mul_dvd_of_dvd_of_dvd (part ha hc he) (part hb hc.symm (mul_comm x y ▸ he))

private theorem specSupport (β : ℕ → ℕ) (B : ℕ → ResidueBlock) (l : List ℕ) (hnd : l.Nodup)
    (hl : ∀ p ∈ l, p.Prime ∧ (B p).size = p ^ β p) (z : ℂ) (hz : z ∈ spectrum (l.map B)) :
    (orderOf z).primeFactors = l.toFinset := by
  classical
  induction l generalizing z with
  | nil =>
    have he : z = 1 := mem_singleton.mp hz
    simp [he]
  | cons p ps ih =>
    let _ : NeZero (B p).size := ⟨(B p).pos.ne'⟩
    obtain ⟨⟨ψ,w⟩, h, rfl⟩ := mem_image.mp hz
    obtain ⟨hψ,hw⟩ := mem_product.mp h
    have hps := List.nodup_cons.mp hnd
    have ha := hl p (by simp)
    have ht := fun t (ht : t ∈ ps) => hl t (List.mem_cons_of_mem p ht)
    have hcop : Nat.Coprime (B p).size (period (ps.map B)) := by
      rw [ha.2]
      exact (coprimePeriod p ha.1 β B ps hps.1 ht).pow_left _
    have hd := orderOf_dvd_of_pow_eq_one (charTorsion ψ)
    have he := orderOf_dvd_of_pow_eq_one (specTorsion _ w hw)
    have hc := (hcop.of_dvd_left hd).of_dvd_right he
    change (orderOf (ψ 1 * w)).primeFactors = _
    have ho := coprimeOrderProduct
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (B p).pos.ne' hd))
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (period_pos _).ne' he)) hc
    rw [ho, Nat.primeFactors_mul (ne_zero_of_dvd_ne_zero (B p).pos.ne' hd)
      (ne_zero_of_dvd_ne_zero (period_pos _).ne' he),
      localSupport p (β p) ha.1 ha.2 ψ (mem_erase.mp hψ).1, ih hps.2 ht w hw]
    simp

private theorem blockSpectrum (M : Finset ℤ) (β : ℕ → ℕ) (B : ℕ → ResidueBlock)
    (l : List ℕ) (hnd : l.Nodup) (hl : ∀ p ∈ l, p.Prime ∧ (B p).size = p ^ β p) (c : ℤ → ℂ) :
    blockEnergy M (l.map B) c = ∑ z ∈ spectrum (l.map B), ‖∑ m ∈ M, z ^ m * c m‖ ^ 2 := by
  classical
  induction l generalizing c with
  | nil => simp [blockEnergy, spectrum]
  | cons p ps ih =>
    let _ : NeZero (B p).size := ⟨(B p).pos.ne'⟩
    have hps := List.nodup_cons.mp hnd
    have ha := hl p (by simp)
    have ht := fun t (ht : t ∈ ps) => hl t (List.mem_cons_of_mem p ht)
    have hcop : Nat.Coprime (B p).size (period (ps.map B)) := by
      rw [ha.2]
      exact (coprimePeriod p ha.1 β B ps hps.1 ht).pow_left _
    simp only [List.map_cons, blockEnergy, spectrum, sum_image (spectrumProductInj _ _ hcop),
      sum_product, ih hps.2 ht]
    apply sum_congr rfl
    intro ψ _
    apply sum_congr rfl
    intro w _
    congr 2
    apply sum_congr rfl
    intro m _
    rw [mul_zpow, charInt]
    ring

private theorem goodPeriod {q : ℕ} (hq : q ≠ 0) (β : ℕ → ℕ) (B : ℕ → ResidueBlock)
    (hg : ∀ p ∈ q.primeFactors, (B p).size = p ^ β p ∧ q.factorization p = β p) :
    period (blocksFor q B) = q := by
  calc period (blocksFor q B) = ∏ p ∈ q.primeFactors, (B p).size := by
         simp [period, blocksFor, List.map_map, Function.comp_def]
       _ = ∏ p ∈ q.primeFactors, p ^ q.factorization p := prod_congr rfl fun p hp => by
         rw [(hg p hp).1, (hg p hp).2]
       _ = q := (Nat.prod_primeFactors_pow_factorization hq).symm

private theorem rootPhase {z : ℂ} {q : ℕ} (hq : 0 < q) (hz : z ^ q = 1) :
    ∃ b : ℕ, b < q ∧ z = btAddChar ((b : ℝ) / q) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  obtain ⟨b, hb, he⟩ := hζ.eq_pow_of_pow_eq_one hz
  refine ⟨b, hb, ?_⟩
  have h : ζ ^ b = btAddChar (b / (q : ℝ)) := by
    rw [btAddChar, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  exact he.symm.trans h

private theorem shiftSum {K : Type*} [AddCommMonoid K] (f : ℤ → K) (M : Finset ℤ)
    (N : ℕ) (a : ℤ) (hM : ∀ m ∈ M, a ≤ m ∧ m < a + N) :
    ∑ m ∈ M, f m = ∑ n ∈ range N, if a + (n : ℤ) ∈ M then f (a + n) else 0 := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun (n : ℕ) _ => a + (n : ℤ))
  · exact fun n hn => (mem_filter.mp hn).2
  · intro n _ m _ h
    exact_mod_cast add_left_cancel h
  · intro m hm
    obtain ⟨h₁, h₂⟩ := hM m hm
    have he : a + ((m - a).toNat : ℤ) = m := by rw [Int.toNat_of_nonneg (by omega)]; omega
    refine ⟨(m - a).toNat, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [he]⟩, he⟩
  · intro _ _
    rfl

private theorem torsionLargeSieve (M : Finset ℤ) (N : ℕ) (a : ℤ)
    (hM : ∀ m ∈ M, a ≤ m ∧ m < a + N) (hN : 0 < (N : ℝ)) (Q : ℝ) (hQ : 1 ≤ Q)
    (U : Finset ℂ)
    (ht : ∀ z ∈ U, ∃ q : ℕ, 0 < q ∧ q ≤ ⌊Q⌋₊ ∧ z ^ q = 1) :
    ∑ z ∈ U, ‖∑ m ∈ M, z ^ m‖ ^ 2 ≤ (N + Q ^ 2) * M.card := by
  classical
  choose q hq hqQ hzp using fun z : U => ht z.val z.property
  choose b hb hz using fun z : U => rootPhase (hq z) (hzp z)
  let x (z : U) : ℝ := b z / (q z : ℝ)
  have hx (z : U) : z.val = btAddChar (x z) := hz z
  let d : ℝ := 1 / Q ^ 2
  have hQp : 0 < Q := zero_lt_one.trans_le hQ
  have hd : 0 < d := one_div_pos.mpr (sq_pos_of_pos hQp)
  have hd1 : d ≤ 1 := (div_le_one (sq_pos_of_pos hQp)).mpr (by nlinarith)
  have hsep (r s : U) (hne : r ≠ s) : d ≤ ‖((x r - x s : ℝ) : AddCircle (1 : ℝ))‖ := by
    have hcross : b r * q s ≠ b s * q r := by
      intro he
      have heR : (b r : ℝ) * q s = (b s : ℝ) * q r := by exact_mod_cast he
      have hxr : x r = x s :=
        (div_eq_div_iff (by exact_mod_cast (hq r).ne') (by exact_mod_cast (hq s).ne')).mpr heR
      exact hne (Subtype.ext ((hx r).trans (hxr ▸ (hx s).symm)))
    refine le_trans ?_ (btFareySpacing _ _ _ _ ⌊Q⌋₊ (hq r) (hq s) (hb r) (hb s) (hqQ s) hcross)
    have hqfr : (q r : ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast hqQ r
    have hfloor : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQp.le
    apply one_div_le_one_div_of_le (mul_pos (by exact_mod_cast hq r)
      (by exact_mod_cast (hq r).trans_le (hqQ r)))
    rw [sq]
    exact mul_le_mul (hqfr.trans hfloor) hfloor (Nat.cast_nonneg _) hQp.le
  let c (n : ℕ) : ℂ := if a + (n : ℤ) ∈ M then 1 else 0
  have HL := SieveAnalysis.sharpLargeSieve N x (fun _ => d) c (fun _ => hd)
    (fun _ _ => rfl) (fun _ => hd1) hsep
  have hpower (z : U) (n : ℕ) : z.val ^ n = btAddChar (n * x z) := by
    rw [hx z, btAddChar_nat_mul]
  have hnorm (z : U) : ‖z.val‖ = 1 := by rw [hx, btAddChar_norm]
  have hzero (z : U) : z.val ≠ 0 := torsion_ne_zero (hq z) (hzp z)
  have hshift (z : U) : ‖∑ m ∈ M, z.val ^ m‖ =
      ‖∑ n ∈ range N, c n * btAddChar (n * x z)‖ := by
    have he : (∑ m ∈ M, z.val ^ m) = z.val ^ a * ∑ n ∈ range N, c n *
        btAddChar (n * x z) := by
      rw [shiftSum (fun m => z.val ^ m) M N a hM, mul_sum]
      apply sum_congr rfl
      intro n _
      by_cases h : a + (n : ℤ) ∈ M <;> simp [h, c, zpow_add₀ (hzero z), hpower]
    rw [he, norm_mul, norm_zpow, hnorm, one_zpow, one_mul]
  have hmass : ∑ n ∈ range N, ‖c n‖ ^ 2 = (M.card : ℝ) := by
    have H := shiftSum (fun _ => (1 : ℝ)) M N a hM
    simpa [c, apply_ite] using H.symm
  change ∑ r : U, ((N : ℝ) + 1 / d)⁻¹ * ‖∑ n ∈ range N,
    c n * btAddChar (n * x r)‖ ^ 2 ≤ _ at HL
  rw [hmass, ← mul_sum] at HL
  simp only [d, one_div_div, div_one] at HL
  have hsU : (∑ z ∈ U, ‖∑ m ∈ M, z ^ m‖ ^ 2) = ∑ z : U, ‖∑ m ∈ M, z.val ^ m‖ ^ 2 :=
    sum_subtype (p := fun z => z ∈ U) U (fun _ => Iff.rfl) _
  rw [hsU]
  simp_rw [hshift]
  exact (inv_mul_le_iff₀ (add_pos_of_pos_of_nonneg hN (sq_nonneg Q))).mp HL

private theorem globalBlockBound (M : Finset ℤ) (N : ℕ) (a : ℤ)
    (hM : ∀ m ∈ M, a ≤ m ∧ m < a + N) (hN : 0 < (N : ℝ))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (β : ℕ → ℕ) (B : ℕ → ResidueBlock) (hb : ∀ p ∈ S, (B p).size = p ^ β p)
    (Q : ℝ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Icc 1 ⌊Q⌋₊, if ∀ p ∈ q.primeFactors, p ∈ S ∧ q.factorization p = β p then
      blockEnergy M (blocksFor q B) (fun _ => 1) else 0) ≤ (N + Q ^ 2) * M.card := by
  classical
  let D := (Icc 1 ⌊Q⌋₊).filter fun q => ∀ p ∈ q.primeFactors, p ∈ S ∧ q.factorization p = β p
  let U q := spectrum (blocksFor q B)
  have good {q : ℕ} (hq : q ∈ D) := (mem_filter.mp hq).2
  have inRange {q : ℕ} (hq : q ∈ D) := mem_Icc.mp (mem_filter.mp hq).1
  have data {q : ℕ} (hq : q ∈ D) (p : ℕ) (hp : p ∈ q.primeFactors.toList) :
      p.Prime ∧ (B p).size = p ^ β p := by
    have h := (good hq p (by simpa using hp)).1
    exact ⟨hS p h, hb p h⟩
  have periodEq {q : ℕ} (hq : q ∈ D) : period (blocksFor q B) = q :=
    goodPeriod (by have h := (inRange hq).1; omega) β B
      (fun p hp => ⟨hb p (good hq p hp).1, (good hq p hp).2⟩)
  have supp {q : ℕ} (hq : q ∈ D) {z : ℂ} (hz : z ∈ U q) :
      (orderOf z).primeFactors = q.primeFactors := by
    simpa using specSupport β B _ q.primeFactors.nodup_toList (data hq) z hz
  have hd : (D : Set ℕ).PairwiseDisjoint U := by
    intro q hq r hr hne
    rw [Function.onFun, disjoint_left]
    intro z hzq hzr
    have he := (supp hq hzq).symm.trans (supp hr hzr)
    apply hne
    rw [← periodEq hq, ← periodEq hr]
    simp only [blocksFor, he]
  rw [← sum_filter]
  change (∑ q ∈ D, _) ≤ _
  calc
    _ = ∑ q ∈ D, ∑ z ∈ U q, ‖∑ m ∈ M, z ^ m‖ ^ 2 := by
      apply sum_congr rfl
      intro q hq
      simpa only [mul_one, U, blocksFor] using blockSpectrum M β B _ q.primeFactors.nodup_toList
        (data hq) (fun _ => 1)
    _ = ∑ z ∈ D.biUnion U, ‖∑ m ∈ M, z ^ m‖ ^ 2 := (sum_biUnion hd).symm
    _ ≤ _ := by
      apply torsionLargeSieve M N a hM hN Q hQ
      intro z hz
      obtain ⟨q,hq,hzq⟩ := mem_biUnion.mp hz
      refine ⟨q,(inRange hq).1,(inRange hq).2, ?_⟩
      rw [← periodEq hq]
      exact specTorsion _ _ hzq

private def Avoids (m : ℤ) (b : ResidueBlock) : Prop := (m : ZMod b.size) ∉ b.excluded

/-- **Arithmetic large sieve with prime-power moduli.** Let $N \ge 1$ be an integer and let $M$
be a finite set of integers contained in $[a, a + N)$ for some integer $a$. Let $S$ be a finite
set of primes and, for each $p \in S$, let $\beta_p \ge 1$ be an integer and let $\Omega_p$ be a
set of fewer than $p^{\beta_p}$ integers in $[0, p^{\beta_p})$ such that no $m \in M$ has its
remainder modulo $p^{\beta_p}$ in $\Omega_p$. Then for every real $Q \ge 1$,
$$|M| \le \frac{N + Q^2}{\sum_{1 \le q \le Q} h(q)},$$
where $q$ runs over the integers in $[1, Q]$ and $h(q) = \prod_{p \mid q} h_p(q)$, the product
over the prime factors $p$ of $q$ of $h_p(q) = |\Omega_p| / (p^{\beta_p} - |\Omega_p|)$ if
$p \in S$ and $p^{\beta_p}$ exactly divides $q$, and $h_p(q) = 0$ otherwise (so $h(1) = 1$).

Source: Patrick Letendre, *Divisors of an Integer in a Short Interval*, INTEGERS 26 (2026),
Article A115, Lemma 3 (`integers-2026-A115-lem-3`). -/
public theorem card_le_of_avoids_residues_primePow (M : Finset ℤ) (N : ℕ) (hN : 1 ≤ N)
    (a : ℤ) (hM : ∀ m ∈ M, a ≤ m ∧ m < a + N) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (β : ℕ → ℕ) (hβ : ∀ p ∈ S, 1 ≤ β p) (Ω : ℕ → Finset ℤ)
    (hΩ : ∀ p ∈ S, ∀ c ∈ Ω p, 0 ≤ c ∧ c < (p : ℤ) ^ β p)
    (hΩcard : ∀ p ∈ S, (Ω p).card < p ^ β p)
    (havoid : ∀ p ∈ S, ∀ m ∈ M, m % (p : ℤ) ^ β p ∉ Ω p) (Q : ℝ) (hQ : 1 ≤ Q) :
    (M.card : ℝ) ≤ (N + Q ^ 2) /
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∏ p ∈ q.primeFactors,
        (if p ∈ S ∧ q.factorization p = β p then
          ((Ω p).card : ℝ) / ((p : ℝ) ^ β p - (Ω p).card) else 0) := by
  classical
  have hmod (p : ℕ) (hp : p ∈ S) : 1 < p ^ β p :=
    one_lt_pow₀ (hS p hp).one_lt (by have h := hβ p hp; omega)
  let B (p : ℕ) : ResidueBlock := if hp : p ∈ S then
    mkBlock (p ^ β p) (Nat.zero_lt_one.trans (hmod p hp)) (Ω p)
      (by simpa only [Nat.cast_pow] using hΩ p hp) (hΩcard p hp)
    else ⟨1, by decide, ∅, by decide⟩
  have hO (p : ℕ) (hp : p ∈ S) : ∀ r ∈ Ω p, 0 ≤ r ∧ r < ((p ^ β p : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow] using hΩ p hp
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hB (p : ℕ) (hp : p ∈ S) : B p =
      mkBlock (p ^ β p) (Nat.zero_lt_one.trans (hmod p hp)) (Ω p) (hO p hp) (hΩcard p hp) := by
    simp only [B, dite_eq_left hp]
  apply card_le_from_energy M N S β Ω hΩcard Q hQ B
  · intro p hp
    rw [hB p hp]
    change (((Ω p).image (fun r : ℤ => (r : ZMod (p ^ β p)))).card : ℝ) /
      (((p ^ β p : ℕ) : ℝ) - _) = _
    simp only [residueImage (Ω p) (hO p hp), mkBlock, Nat.cast_pow]
  · intro p hp m hm
    change Avoids m (B p)
    rw [hB p hp]
    exact residueAvoid (k := p ^ β p) (Ω p) (hO p hp) m
      (by simpa only [Nat.cast_pow] using havoid p hp m hm)
  · exact globalBlockBound M N a hM hNpos S hS β B (fun p hp => by rw [hB p hp]; rfl) Q hQ

end MetaMathlibExt
