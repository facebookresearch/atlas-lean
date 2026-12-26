/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Matrix.Order
import MathlibExt.Analysis.CStarAlgebra.KadisonSinger.MSS
import MathlibExt.QuantumInformation.Finite.QuantumFourierTransform

/-!
# Exponential frames for open dense sets of finite measure

Restrict the normalized Fourier matrix to the chosen rows. Its columns form an equal-norm
Parseval frame. Subtracting the upper bound for the complementary color gives a lower bound;
normalizing by the inverse square root of the frame operator allows the split to be iterated.
Parseval on one interval transfers the resulting bounds to a periodic family of frequencies.

For the limiting argument, frequencies with bounded local counts can be recorded in a compact
space, retaining multiplicities when points collide at interval endpoints. Fourier decay gives
convergence of the sampled energies on smooth compactly supported tests. Density extends both
inequalities to the full space, and bounded multiplicities allow the repetitions to be dropped.
-/

@[expose] public section

namespace MathlibExt.Analysis.ExponentialFrameOpenDenseOWR720Problem012Wanted

/-!
Source: H. Führ, A reproducing kernel without (?) discretization, in Mini-Workshop: Wavelets and
Frames, Oberwolfach Reports 1 (2004), no. 1 (Report 10/2004), p. 532, Question, DOI
10.4171/OWR/2004/10. UnsolvedMath record UM-30000044 (`OWR-720-012`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

The source asks whether, for `H = H_A`, some `Γ ⊂ ℝ` and `η ∈ H` give a frame of `Γ`-shifts (a tight
frame even?), and notes that the problem 'can also be phrased as follows: Does there exist a frame
of exponentials for `L²(A)`?' The second phrasing is formalized: `{e^{iλt} : λ ∈ Λ}` is a frame in
`L²(A)` when `a ‖f‖² ≤ ∑_λ |∫_A f(t) e^{-iλt} dt|² ≤ b ‖f‖²` for all `f ∈ L²(A)`, with `0 < a ≤ b`
(sums in `[0, ∞]`). The parenthetical tight-frame question is not formalized.
-/

open MeasureTheory

/-- The exponentials `t ↦ e^{iλt}`, `λ ∈ Λ`, form a frame in `L²(A)`: there are `0 < a ≤ b` with
`a ‖f‖² ≤ ∑_{λ ∈ Λ} |∫_A f(t) e^{-iλt} dt|² ≤ b ‖f‖²` for every `f ∈ L²(A)` (the sum is taken in
`[0, ∞]`). The inner integral is a Bochner integral, `0` when `f(t) e^{-iλt}` is not integrable on
`A`. When `A` has finite measure it is the `L²(A)` inner product `⟨f, e_λ⟩` with `e_λ(t) = e^{iλt}`,
and these are the usual frame inequalities; for an arbitrary `A` they need not be inner products (on
`A = ℝ` no exponential lies in `L²(ℝ)`). -/
def IsExponentialFrame (A Λ : Set ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ f : ℝ → ℂ, MemLp f 2 (volume.restrict A) →
    ENNReal.ofReal a * ∫⁻ t in A, (‖f t‖₊ : ENNReal) ^ 2 ≤
        ∑' l : Λ, (‖∫ t in A, f t * Complex.exp (-((l : ℝ) * t * Complex.I))‖₊ : ENNReal) ^ 2 ∧
      ∑' l : Λ, (‖∫ t in A, f t * Complex.exp (-((l : ℝ) * t * Complex.I))‖₊ : ENNReal) ^ 2 ≤
        ENNReal.ofReal b * ∫⁻ t in A, (‖f t‖₊ : ENNReal) ^ 2

/-- Führ's question (Oberwolfach Report 10/2004, p. 532), in its exponential-frame form: for every
open dense set `A ⊆ ℝ` of finite measure, `L²(A)` admits a frame of exponentials. -/
def openDenseExponentialFrame : Prop :=
  ∀ A : Set ℝ, IsOpen A → Dense A → volume A < ⊤ → ∃ Λ : Set ℝ, IsExponentialFrame A Λ

open MathlibExt.Analysis.CStarAlgebra.KadisonSinger
open MathlibExt.QuantumInformation.Finite.QuantumFourierTransform
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

private noncomputable def fourierColumn {m N : ℕ} (e : Fin m ↪ Fin N) (j : Fin N) : Fin m → ℂ :=
  fun k ↦ qftMatrix N (e k) j

private noncomputable def outer {m : ℕ} (u : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.vecMulVec u (star u)

private lemma fourier_parseval {m N : ℕ} (e : Fin m ↪ Fin N) :
    ∑ j, outer (fourierColumn e j) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp (qftMatrix_mem_unitaryGroup N)
  ext a b
  simpa only [Matrix.sum_apply, outer, Matrix.vecMulVec_apply, Pi.star_apply, fourierColumn,
    Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using
    congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M (e a) (e b)) h

private lemma fourier_column_energy {m N : ℕ} (e : Fin m ↪ Fin N) (j : Fin N) :
    ∑ k, ‖fourierColumn e j k‖ ^ 2 = (m : ℝ) / N := by
  have hterm (k : Fin m) : ‖fourierColumn e j k‖ ^ 2 = (N : ℝ)⁻¹ := by
    have he : 2 * (Real.pi : ℂ) * Complex.I * (e k).val * j.val / N =
        ((2 * Real.pi * (e k).val * j.val / N : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [fourierColumn, qftMatrix_apply, he, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simp [hterm, div_eq_mul_inv]

private noncomputable def partGram {ι : Type*} [Fintype ι] {m : ℕ} (u : ι → Fin m → ℂ)
    (c : ι → Fin 2) (j : Fin 2) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ c i = j), outer (u i)

private noncomputable def upperFactor (δ : ℝ) : ℝ := (1 / Real.sqrt 2 + Real.sqrt δ) ^ 2

private lemma split_parseval {ι : Type*} [Fintype ι] {m : ℕ} (u : ι → Fin m → ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hs : ∑ i, outer (u i) = 1) (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ δ) :
    ∃ c : ι → Fin 2, ∀ j, (1 - upperFactor δ) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
      partGram u c j ∧ partGram u c j ≤ upperFactor δ • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  obtain ⟨c, hc⟩ := exists_frame_partition_of_finiteMSS finiteMSSBound (r := 2) (by decide)
    u δ hδ hs hu
  have hup (j : Fin 2) : partGram u c j ≤ upperFactor δ • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    have hpos : 0 ≤ partGram u c j :=
      Finset.sum_nonneg fun i _ ↦ (Matrix.posSemidef_vecMulVec_self_star (u i)).nonneg
    have hn : ‖partGram u c j‖ ≤ upperFactor δ := hc j
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (IsSelfAdjoint.le_algebraMap_norm_self _ (IsSelfAdjoint.of_nonneg hpos)).trans
        (algebraMap_mono (Matrix (Fin m) (Fin m) ℂ) hn)
  have hsum : partGram u c 0 + partGram u c 1 = 1 := by
    rw [← hs, partGram, partGram, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcases : c i = 0 ∨ c i = 1 := by omega
    rcases hcases with h | h <;> simp [h]
  refine ⟨c, fun j ↦ ⟨?_, hup j⟩⟩
  rw [sub_smul, one_smul, sub_le_iff_le_add]
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · calc
      (1 : Matrix (Fin m) (Fin m) ℂ) = partGram u c 0 + partGram u c 1 := hsum.symm
      _ ≤ _ := add_le_add (le_refl (partGram u c 0)) (hup 1)
  · calc
      (1 : Matrix (Fin m) (Fin m) ℂ) = partGram u c 1 + partGram u c 0 := by rw [add_comm, hsum]
      _ ≤ _ := add_le_add (le_refl (partGram u c 1)) (hup 0)

open Matrix

private lemma energy_dot {m : ℕ} (v : Fin m → ℂ) :
    star v ⬝ᵥ v = ((∑ k, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, RCLike.star_def, RCLike.conj_mul]

private lemma outer_conjugate {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (u : Fin m → ℂ) :
    outer (P *ᵥ u) = P * outer u * Pᴴ := by
  simp only [outer, mul_vecMulVec, vecMulVec_mul, star_mulVec]

private lemma gram_conjugate {ι : Type*} {m : ℕ} (u : ι → Fin m → ℂ) (s : Finset ι)
    (P : Matrix (Fin m) (Fin m) ℂ) :
    (∑ i ∈ s, outer (P *ᵥ u i)) = P * (∑ i ∈ s, outer (u i)) * Pᴴ := by
  simp only [outer_conjugate, Finset.mul_sum, Finset.sum_mul]

private lemma split_positive {ι : Type*} [Fintype ι] {m : ℕ} (u : ι → Fin m → ℂ)
    (G : Matrix (Fin m) (Fin m) ℂ) (a δ : ℝ) (ha : 0 < a) (hδ : 0 ≤ δ)
    (hs : ∑ i, outer (u i) = G) (hlo : a • (1 : Matrix (Fin m) (Fin m) ℂ) ≤ G)
    (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ δ) :
    ∃ c : ι → Fin 2, ∀ j, (1 - upperFactor (δ / a)) • G ≤ partGram u c j ∧
      partGram u c j ≤ upperFactor (δ / a) • G := by
  have hG : G.PosDef := by
    have hdiff := Matrix.le_iff.mp hlo
    have h := (Matrix.PosDef.one.smul ha).add_posSemidef hdiff
    simpa only [add_sub_cancel] using h
  let P := CFC.sqrt G
  have hP : P.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp hG.isStrictlyPositive.sqrt
  have hsq : P * P = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hdet := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hleft := P.nonsing_inv_mul hdet
  have hright := P.mul_nonsing_inv hdet
  let v (i : ι) := P⁻¹ *ᵥ u i
  have hback (i : ι) : P *ᵥ v i = u i := by
    change P *ᵥ (P⁻¹ *ᵥ u i) = u i
    rw [mulVec_mulVec, hright, one_mulVec]
  have hv : ∑ i, outer (v i) = 1 := by
    rw [show (∑ i, outer (v i)) = P⁻¹ * (∑ i, outer (u i)) * (P⁻¹)ᴴ from
      gram_conjugate u Finset.univ P⁻¹, hs, hP.inv.isHermitian.eq, ← hsq,
      ← Matrix.mul_assoc P⁻¹ P P, hleft, one_mul, hright]
  have hvbound (i : ι) : ∑ k, ‖v i k‖ ^ 2 ≤ δ / a := by
    have hquad : star (v i) ⬝ᵥ (G *ᵥ v i) = star (u i) ⬝ᵥ (u i) := by
      have hd (X : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
          star (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = star v ⬝ᵥ ((Xᴴ * X) *ᵥ v) := by
        rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
      simpa only [hback, hP.isHermitian.eq, hsq] using (hd P (v i)).symm
    have h := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg (v i)
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      hquad, energy_dot, energy_dot] at h
    have hle := (Complex.le_def.mp (sub_nonneg.mp h)).1
    rw [le_div_iff₀ ha, mul_comm]
    exact (show a * ∑ k, ‖v i k‖ ^ 2 ≤ ∑ k, ‖u i k‖ ^ 2 by
      simpa only [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re] using
        hle).trans (hu i)
  obtain ⟨c, hc⟩ := split_parseval v (δ / a) (div_nonneg hδ ha.le) hv hvbound
  have hpart (j : Fin 2) : P * partGram v c j * P = partGram u c j := by
    calc
      _ = P * partGram v c j * Pᴴ := by rw [hP.isHermitian.eq]
      _ = ∑ i ∈ Finset.univ.filter (fun i ↦ c i = j), outer (P *ᵥ v i) :=
        (gram_conjugate v _ P).symm
      _ = _ := by simp only [hback, partGram]
  have hscalar (b : ℝ) : P * (b • (1 : Matrix (Fin m) (Fin m) ℂ)) * P = b • G := by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, hsq]
  refine ⟨c, fun j ↦ ?_⟩
  constructor
  · simpa only [hscalar, hpart] using
      hP.isHermitian.isSelfAdjoint.conjugate_le_conjugate (hc j).1
  · simpa only [hscalar, hpart] using
      hP.isHermitian.isSelfAdjoint.conjugate_le_conjugate (hc j).2

private lemma one_step_constants {t : ℝ} (ht : 0 ≤ t) (hsmall : t ≤ 1 / 128) :
    let U := upperFactor (t ^ 2 / (1 - 64 * t))
    0 ≤ 1 - U ∧ 1 - 64 * (Real.sqrt 2 * t) ≤ 2 * (1 - U) * (1 - 64 * t) ∧
      2 * U * (1 + 64 * t) ≤ 1 + 64 * (Real.sqrt 2 * t) := by
  let p := 1 / Real.sqrt 2
  have hp : 0 ≤ p := by positivity
  have hp2 : p ^ 2 = 1 / 2 := by norm_num [p, div_pow]
  have hp1 : p ≤ 1 := by nlinarith
  have h5 : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hl : 0 < 1 - 64 * t := by linarith
  have hroot : Real.sqrt (t ^ 2 / (1 - 64 * t)) ≤ 2 * t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hl).mpr ?_⟩
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 3 - 256 * t by linarith)]
  let U := upperFactor (t ^ 2 / (1 - 64 * t))
  have hU : U ≤ 1 / 2 + 5 * t := by
    change (p + Real.sqrt _) ^ 2 ≤ _
    calc
      _ ≤ (p + 2 * t) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hp1),
                    mul_nonneg ht (show 0 ≤ 1 - 4 * t by linarith)]
  change 0 ≤ 1 - U ∧ _ ∧ _
  refine ⟨by linarith, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right (sub_le_sub_left hU 1) hl.le
    nlinarith [mul_le_mul_of_nonneg_right h5 ht, sq_nonneg t]
  · have h := mul_le_mul_of_nonneg_right hU (show 0 ≤ 1 + 64 * t by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h5 ht,
      mul_nonneg ht (show 0 ≤ 1 - 128 * t by linarith)]

private lemma select_terminal {ι : Type*} [Fintype ι] {m : ℕ} (u : ι → Fin m → ℂ)
    (s t δ : ℝ) (hs : 0 < s) (ht : 0 < t) (hsmall : t ≤ 1 / 128)
    (hterminal : 1 / 256 ≤ t) (hδ : δ = s * t ^ 2)
    (hlo : (s * (1 - 64 * t)) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤ ∑ i, outer (u i))
    (hhi : (∑ i, outer (u i)) ≤ (s * (1 + 64 * t)) • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    ∃ J : Finset ι, (δ / 2) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤ ∑ i ∈ J, outer (u i) ∧
      (∑ i ∈ J, outer (u i)) ≤ (131072 * δ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  have hl' : t ^ 2 / 2 ≤ 1 - 64 * t := by
    nlinarith [mul_nonneg ht.le (show 0 ≤ 1 - t by linarith)]
  have hu' : 1 + 64 * t ≤ 131072 * t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hterminal) (show 0 ≤ t + 1 / 256 by linarith)]
  have hl'' : δ / 2 ≤ s * (1 - 64 * t) := by
    simpa only [hδ, mul_div_assoc] using mul_le_mul_of_nonneg_left hl' hs.le
  have hu'' : s * (1 + 64 * t) ≤ 131072 * δ := by
    rw [hδ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu' hs.le
  exact ⟨Finset.univ, (smul_le_smul_of_nonneg_right hl'' zero_le_one).trans hlo,
    hhi.trans (smul_le_smul_of_nonneg_right hu'' zero_le_one)⟩

private lemma select_aux {ι : Type*} [Fintype ι] {m : ℕ} (n : ℕ) (u : ι → Fin m → ℂ)
    (s t δ : ℝ) (hs : 0 < s) (ht : 0 < t) (hsmall : t ≤ 1 / 128)
    (hstop : 1 / 256 ≤ Real.sqrt 2 ^ n * t) (hδ : δ = s * t ^ 2)
    (hlo : (s * (1 - 64 * t)) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤ ∑ i, outer (u i))
    (hhi : (∑ i, outer (u i)) ≤ (s * (1 + 64 * t)) • (1 : Matrix (Fin m) (Fin m) ℂ))
    (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ δ) :
    ∃ J : Finset ι, (δ / 2) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤ ∑ i ∈ J, outer (u i) ∧
      (∑ i ∈ J, outer (u i)) ≤ (131072 * δ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  classical
  induction n generalizing u s t with
  | zero => exact select_terminal u s t δ hs ht hsmall (by simpa using hstop) hδ hlo hhi
  | succ n ih =>
    by_cases hd : 1 / 256 ≤ t
    · exact select_terminal u s t δ hs ht hsmall hd hδ hlo hhi
    let G := ∑ i, outer (u i)
    let a := s * (1 - 64 * t)
    have ha : 0 < a := mul_pos hs (by linarith)
    have heq : δ / a = t ^ 2 / (1 - 64 * t) := by
      rw [hδ, show a = s * (1 - 64 * t) from rfl, mul_div_mul_left _ _ hs.ne']
    let U := upperFactor (δ / a)
    have hconst : 0 ≤ 1 - U ∧ 1 - 64 * (Real.sqrt 2 * t) ≤ 2 * (1 - U) * (1 - 64 * t) ∧
        2 * U * (1 + 64 * t) ≤ 1 + 64 * (Real.sqrt 2 * t) := by
      simpa only [U, heq] using one_step_constants ht.le hsmall
    have hsplit := split_positive u G a δ ha (by rw [hδ]; positivity) rfl hlo hu
    obtain ⟨c, hc⟩ := hsplit
    let w (i : ι) := if c i = 0 then u i else 0
    have hmask (S : Finset ι) : (∑ i ∈ S, outer (w i)) =
        ∑ i ∈ S.filter (fun i ↦ c i = 0), outer (u i) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : c i = 0 <;> simp [w, h, outer]
    have hw : (∑ i, outer (w i)) = partGram u c 0 := hmask _
    have hU0 : 0 ≤ U := sq_nonneg _
    have hl' : s / 2 * (1 - 64 * (Real.sqrt 2 * t)) ≤ (1 - U) * a := by
      dsimp only [a]
      linarith only [mul_le_mul_of_nonneg_left hconst.2.1 hs.le]
    have hu' : U * (s * (1 + 64 * t)) ≤ s / 2 * (1 + 64 * (Real.sqrt 2 * t)) := by
      linarith only [mul_le_mul_of_nonneg_left hconst.2.2 hs.le]
    have hwlo : (s / 2 * (1 - 64 * (Real.sqrt 2 * t))) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
        ∑ i, outer (w i) := by
      rw [hw]
      apply le_trans (smul_le_smul_of_nonneg_right hl' zero_le_one)
      rw [← smul_smul]
      exact (smul_le_smul_of_nonneg_left hlo hconst.1).trans (hc 0).1
    have hwhi : (∑ i, outer (w i)) ≤
        (s / 2 * (1 + 64 * (Real.sqrt 2 * t))) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      rw [hw]
      apply le_trans _ (smul_le_smul_of_nonneg_right hu' zero_le_one)
      rw [← smul_smul]
      exact ((hc 0).2).trans (smul_le_smul_of_nonneg_left hhi hU0)
    have hsqrt : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
    have hsmall' : Real.sqrt 2 * t ≤ 1 / 128 := by
      linarith [mul_le_mul_of_nonneg_right hsqrt ht.le]
    have hstop' : 1 / 256 ≤ Real.sqrt 2 ^ n * (Real.sqrt 2 * t) := by
      simpa only [pow_succ, mul_assoc] using hstop
    have hδ' : δ = (s / 2) * (Real.sqrt 2 * t) ^ 2 := by
      rw [hδ, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hwenergy (i : ι) : ∑ k, ‖w i k‖ ^ 2 ≤ δ := by
      by_cases h : c i = 0
      · simpa [w, h] using hu i
      · simpa [w, h, hδ] using (mul_nonneg hs.le (sq_nonneg t))
    obtain ⟨J, hJl, hJu⟩ := ih w (s / 2) (Real.sqrt 2 * t) (by positivity) (by positivity)
      hsmall' hstop' hδ' hwlo hwhi hwenergy
    exact ⟨_, hmask J ▸ hJl, hmask J ▸ hJu⟩

private lemma select_fourier {m N : ℕ} (hm : 0 < m) (e : Fin m ↪ Fin N) :
    let δ := (m : ℝ) / N
    ∃ J : Finset (Fin N), (δ / 2) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
      ∑ j ∈ J, outer (fourierColumn e j) ∧ (∑ j ∈ J, outer (fourierColumn e j)) ≤
        (131072 * δ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  let δ := (m : ℝ) / N
  have hmn : m ≤ N := by simpa using Fintype.card_le_of_injective e e.injective
  have hN : 0 < N := hm.trans_le hmn
  have hδ : 0 < δ := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hN)
  have hδ1 : δ ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast hmn)
  have hss := Real.sq_sqrt hδ.le
  let t := Real.sqrt δ
  have ht : 0 < t := Real.sqrt_pos.mpr hδ
  change t ^ 2 = δ at hss
  by_cases h : 1 / 256 ≤ t
  · refine ⟨Finset.univ, ?_, ?_⟩ <;> rw [fourier_parseval]
    · simpa only [one_smul] using smul_le_smul_of_nonneg_right
        (show δ / 2 ≤ 1 by linarith) (zero_le_one (α := Matrix (Fin m) (Fin m) ℂ))
    · have hbig : 1 ≤ 131072 * δ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ t + 1 / 256 by linarith)]
      simpa only [one_smul] using smul_le_smul_of_nonneg_right hbig
        (zero_le_one (α := Matrix (Fin m) (Fin m) ℂ))
  · have hroot : 1 < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hroot).eventually_gt_atTop
      ((1 / 256) / t) |>.exists
    apply select_aux k (fourierColumn e) 1 t δ zero_lt_one ht (by linarith)
      ((div_lt_iff₀ ht).1 hk).le
      (by simpa only [one_mul] using hss.symm)
    · rw [one_mul, fourier_parseval]
      simpa only [one_smul] using smul_le_smul_of_nonneg_right
        (show 1 - 64 * t ≤ 1 by linarith) (zero_le_one (α := Matrix (Fin m) (Fin m) ℂ))
    · rw [one_mul, fourier_parseval]
      simpa only [one_smul] using smul_le_smul_of_nonneg_right
        (show 1 ≤ 1 + 64 * t by linarith) (zero_le_one (α := Matrix (Fin m) (Fin m) ℂ))
    · exact fun i ↦ (fourier_column_energy e i).le

open MeasureTheory Set

private noncomputable def wave (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private lemma wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]

private lemma norm_wave (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

private lemma wave_period (z : ℤ) : wave (2 * Real.pi * z) = 1 := by
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨z, ?_⟩
  push_cast
  ring

private noncomputable def poly {m N : ℕ} (e : Fin m ↪ Fin N) (j : Fin N) (x : Fin m → ℂ) : ℂ :=
  ∑ k, wave (-(2 * Real.pi * (e k).val * j.val / N)) * x k

private lemma quad_sum {ι : Type*} {m : ℕ} (s : Finset ι) (u : ι → Fin m → ℂ) (x : Fin m → ℂ) :
    star x ⬝ᵥ ((∑ i ∈ s, outer (u i)) *ᵥ x) = ((∑ i ∈ s, ‖star (u i) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [sum_mulVec, dotProduct_sum, outer, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_smul, smul_eq_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : star (star (u i) ⬝ᵥ x) = star x ⬝ᵥ u i := by
    simp [dotProduct, star_sum, star_mul]
  rw [← hc]
  change _ * (starRingEnd ℂ) _ = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma poly_eq {m N : ℕ} (e : Fin m ↪ Fin N) (j : Fin N) (x : Fin m → ℂ) :
    poly e j x = (Real.sqrt N : ℂ) * (star (fourierColumn e j) ⬝ᵥ x) := by
  have hN : 0 < N := Fin.pos j
  have hne : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  simp only [poly, dotProduct, Finset.mul_sum, Pi.star_apply, fourierColumn, qftMatrix_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc]
  congr 1
  change _ = _ * (starRingEnd ℂ) (_ * _)
  rw [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, ← mul_assoc,
    mul_inv_cancel₀ hne, one_mul]
  unfold wave
  congr 1
  push_cast
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

private lemma select_polynomials {m N : ℕ} (hm : 0 < m) (e : Fin m ↪ Fin N) :
    ∃ J : Finset (Fin N), ∀ x : Fin m → ℂ,
      (m / 2 : ℝ) * ∑ k, ‖x k‖ ^ 2 ≤ ∑ j ∈ J, ‖poly e j x‖ ^ 2 ∧
      (∑ j ∈ J, ‖poly e j x‖ ^ 2) ≤ (131072 * m : ℝ) * ∑ k, ‖x k‖ ^ 2 := by
  obtain ⟨J, hl, hr⟩ := select_fourier hm e
  refine ⟨J, fun x ↦ ?_⟩
  have hl' := (Matrix.le_iff.mp hl).dotProduct_mulVec_nonneg x
  have hr' := (Matrix.le_iff.mp hr).dotProduct_mulVec_nonneg x
  simp only [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    quad_sum, energy_dot, sub_nonneg, Complex.real_smul, ← Complex.ofReal_mul] at hl' hr'
  have hLo := (Complex.le_def.mp hl').1
  have hHi := (Complex.le_def.mp hr').1
  simp only [Complex.ofReal_re] at hLo hHi
  have hscale : (∑ j ∈ J, ‖poly e j x‖ ^ 2) = N * ∑ j ∈ J, ‖star (fourierColumn e j) ⬝ᵥ x‖ ^ 2 := by
    simp only [poly_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Finset.mul_sum]
  rw [hscale]
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos (e ⟨0, hm⟩))
  constructor
  · have h := mul_le_mul_of_nonneg_left hLo hn.le
    convert h using 1
    field_simp [hn.ne']
  · have h := mul_le_mul_of_nonneg_left hHi hn.le
    convert h using 1
    field_simp [hn.ne']

private noncomputable def freq {N : ℕ} (h : ℝ) (j : Fin N) (q : ℤ) : ℝ :=
  2 * Real.pi * (q + j.val / (N : ℝ)) / h

private noncomputable def fiber {m N : ℕ} (e : Fin m ↪ Fin N) (h a : ℝ) (f : ℝ → ℂ)
    (j : Fin N) (t : ℝ) : ℂ :=
  wave (-(freq h j 0 * t)) * poly e j (fun k ↦ f (t + (a + (e k).val * h)))

private lemma fiber_continuous {m N : ℕ} (e : Fin m ↪ Fin N) (h a : ℝ) (f : ℝ → ℂ)
    (hf : Continuous f) (j : Fin N) : Continuous (fiber e h a f j) := by
  unfold fiber poly wave
  fun_prop

private lemma fiber_parseval {m N : ℕ} (e : Fin m ↪ Fin N) {h : ℝ} (hh : 0 < h) (a : ℝ)
    (f : ℝ → ℂ) (hf : Continuous f) (j : Fin N) :
    HasSum (fun q : ℤ ↦ ‖AddCircle.fourierCoeffOn hh (fiber e h a f j) q‖ ^ 2)
      (h⁻¹ * ∫ t in (0 : ℝ)..h, ‖poly e j (fun k ↦ f (t + (a + (e k).val * h)))‖ ^ 2) := by
  have hc := fiber_continuous e h a f hf j
  have hg : MemLp (fiber e h a f j) 2 (volume.restrict (Ioc 0 h)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := h)).exists_bound_of_continuousOn
      hc.continuousOn
    apply MemLp.of_bound hc.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t (Ioc_subset_Icc_self ht)
  simpa only [sub_zero, one_div, smul_eq_mul, fiber, norm_mul, norm_wave, one_mul] using
    AddCircle.hasSum_sq_fourierCoeffOn hh hg

private noncomputable def cellIntegral {m N : ℕ} (e : Fin m ↪ Fin N) (a h : ℝ)
    (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∑ k, ∫ t in (0 : ℝ)..h,
    f (t + (a + (e k).val * h)) * wave (-(ξ * (t + (a + (e k).val * h))))

private lemma cell_phase {N : ℕ} {h : ℝ} (hh : 0 < h) (a t : ℝ) (k j : Fin N) (q : ℤ) :
    wave (-(freq h j q * (t + (a + k.val * h)))) =
      wave (-(freq h j q * a)) * (AddCircle.fourier (-q) (t : AddCircle h) : ℂ) *
      wave (-(freq h j 0 * t)) * wave (-(2 * Real.pi * k.val * j.val / N)) := by
  have hfourier : (AddCircle.fourier (-q) (t : AddCircle h) : ℂ) = wave (-(2 * Real.pi * q * t / h)) := by
    rw [AddCircle.fourier_coe_apply, wave]
    congr 1
    push_cast
    ring
  rw [hfourier, ← wave_add, ← wave_add, ← wave_add]
  rw [← mul_one (wave (_ + _)), ← wave_period (-(q * k.val)), ← wave_add]
  congr 1
  simp only [freq, Int.cast_zero, zero_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  field_simp [hh.ne', (show (N : ℝ) ≠ 0 by exact_mod_cast (Fin.pos j).ne')]
  ring

private lemma cell_coeff {m N : ℕ} (e : Fin m ↪ Fin N) {h : ℝ} (hh : 0 < h) (a : ℝ)
    (f : ℝ → ℂ) (hf : Continuous f) (j : Fin N) (q : ℤ) :
    cellIntegral e a h f (freq h j q) = wave (-(freq h j q * a)) *
      ((h : ℂ) * AddCircle.fourierCoeffOn hh (fiber e h a f j) q) := by
  have hscale : (h : ℂ) * AddCircle.fourierCoeffOn hh (fiber e h a f j) q =
      ∫ t in (0 : ℝ)..h, (AddCircle.fourier (-q) (t : AddCircle h) : ℂ) * fiber e h a f j t := by
    rw [AddCircle.fourierCoeffOn_eq_integral]
    simp only [AddCircle.fourier_coe_apply, sub_zero, ← Complex.real_smul, smul_smul,
      mul_one_div_cancel hh.ne', one_smul, smul_eq_mul]
  rw [hscale, cellIntegral, ← intervalIntegral.integral_const_mul]
  have hc (k : Fin m) : Continuous (fun t : ℝ ↦ f (t + (a + (e k).val * h)) *
      wave (-(freq h j q * (t + (a + (e k).val * h))))) := by unfold wave; fun_prop
  rw [← intervalIntegral.integral_finsetSum (fun k _ ↦ (hc k).intervalIntegrable 0 h)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [fiber, poly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cell_phase hh]
  ring

private lemma grid_bounds {m N : ℕ} (hm : 0 < m) (e : Fin m ↪ Fin N) {h : ℝ} (hh : 0 < h)
    (a : ℝ) : ∃ J : Finset (Fin N), ∀ f : ℝ → ℂ, Continuous f →
    let E := ∫ t in (0 : ℝ)..h, ∑ k, ‖f (t + (a + (e k).val * h))‖ ^ 2
    let D := ∑ j ∈ J, ∑' q : ℤ, ‖cellIntegral e a h f (freq h j q)‖ ^ 2
    (m * h / 2 : ℝ) * E ≤ D ∧ D ≤ (131072 * m * h : ℝ) * E := by
  obtain ⟨J, hJ⟩ := select_polynomials hm e
  refine ⟨J, fun f hf ↦ ?_⟩
  let x (t : ℝ) (k : Fin m) := f (t + (a + (e k).val * h))
  let P (j : Fin N) (t : ℝ) := ‖poly e j (x t)‖ ^ 2
  let E (t : ℝ) := ∑ k, ‖x t k‖ ^ 2
  have hP (j : Fin N) : Continuous (P j) := by unfold P poly x; fun_prop
  have hE : Continuous E := by unfold E x; fun_prop
  have hD (j : Fin N) : (∑' q : ℤ, ‖cellIntegral e a h f (freq h j q)‖ ^ 2) =
      h * ∫ t in (0 : ℝ)..h, P j t := by
    simp only [cell_coeff e hh a f hf, norm_mul, norm_wave, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hh.le, mul_pow, tsum_mul_left]
    rw [(fiber_parseval e hh a f hf j).tsum_eq]
    change h ^ 2 * (h⁻¹ * ∫ t in (0 : ℝ)..h, P j t) = h * _
    rw [← mul_assoc, sq, mul_assoc h, mul_inv_cancel₀ hh.ne', mul_one]
  let Z (t : ℝ) := ∑ j ∈ J, P j t
  have hZ : Continuous Z := continuous_finsetSum J fun j _ ↦ hP j
  have hDZ : (∑ j ∈ J, ∑' q : ℤ, ‖cellIntegral e a h f (freq h j q)‖ ^ 2) =
      h * ∫ t in (0 : ℝ)..h, Z t := by
    simp only [hD, Z, intervalIntegral.integral_finsetSum (fun j _ ↦ (hP j).intervalIntegrable 0 h),
      Finset.mul_sum]
  have hL : (∫ t in (0 : ℝ)..h, (m / 2 : ℝ) * E t) ≤ ∫ t in (0 : ℝ)..h, Z t :=
    intervalIntegral.integral_mono_on hh.le ((continuous_const.mul hE).intervalIntegrable 0 h)
      (hZ.intervalIntegrable 0 h) (fun t _ ↦ (hJ (x t)).1)
  have hU : (∫ t in (0 : ℝ)..h, Z t) ≤ ∫ t in (0 : ℝ)..h, (131072 * m : ℝ) * E t :=
    intervalIntegral.integral_mono_on hh.le (hZ.intervalIntegrable 0 h)
      ((continuous_const.mul hE).intervalIntegrable 0 h) (fun t _ ↦ (hJ (x t)).2)
  rw [intervalIntegral.integral_const_mul] at hL hU
  change _ * (∫ t in (0 : ℝ)..h, E t) ≤ _ ∧ _ ≤ _ * (∫ t in (0 : ℝ)..h, E t)
  rw [hDZ]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hL hh.le]
  · linarith only [mul_le_mul_of_nonneg_left hU hh.le]

private def gridCell {m N : ℕ} (e : Fin m ↪ Fin N) (a h : ℝ) (k : Fin m) : Set ℝ :=
  Ioc (a + (e k).val * h) (a + (e k).val * h + h)

private lemma disjoint_cells {m N : ℕ} (e : Fin m ↪ Fin N) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    Pairwise (fun i j ↦ Disjoint (gridCell e a h i) (gridCell e a h j)) := by
  have hlt {i j : Fin m} (hij : (e i).val < (e j).val) :
      Disjoint (gridCell e a h i) (gridCell e a h j) := by
    have hg : ((e i).val : ℝ) + 1 ≤ (e j).val := by exact_mod_cast hij
    refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
    have hi := hti.2
    have hj := htj.1
    linarith [mul_le_mul_of_nonneg_right hg hh.le]
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_injective.ne (e.injective.ne hij)) with H | H
  · exact hlt H
  · exact (hlt H).symm

private lemma integral_grid {m N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Fin m ↪ Fin N) (a : ℝ) {h : ℝ} (hh : 0 < h) (g : ℝ → E) (hg : Continuous g) :
    (∫ t in ⋃ k, gridCell e a h k, g t) = ∑ k, ∫ t in (0 : ℝ)..h, g (t + (a + (e k).val * h)) := by
  rw [integral_iUnion_fintype
    (fun k ↦ (show MeasurableSet (gridCell e a h k) from measurableSet_Ioc))
    (disjoint_cells e a hh)
    (fun k ↦ (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_comp_add_right]
  simp only [zero_add, intervalIntegral.integral_of_le (by linarith :
    a + (e k).val * h ≤ h + (a + (e k).val * h)), gridCell]
  rw [add_comm h]

private lemma bounds_on_grid {m N : ℕ} (hm : 0 < m) (e : Fin m ↪ Fin N) (a : ℝ)
    {h : ℝ} (hh : 0 < h) :
    ∃ J : Finset (Fin N), ∀ f : ℝ → ℂ, Continuous f →
      let S := ⋃ k, gridCell e a h k
      let E := ∫ t in S, ‖f t‖ ^ 2
      let D := ∑ j ∈ J, ∑' q : ℤ, ‖∫ t in S, f t * wave (-(freq h j q * t))‖ ^ 2
      (m * h / 2 : ℝ) * E ≤ D ∧ D ≤ (131072 * m * h : ℝ) * E := by
  obtain ⟨J, hJ⟩ := grid_bounds hm e hh a
  refine ⟨J, fun f hf ↦ ?_⟩
  have hE := integral_grid e a hh (fun t ↦ ‖f t‖ ^ 2) (by fun_prop)
  rw [← intervalIntegral.integral_finsetSum (fun k _ ↦
    (show Continuous (fun t : ℝ ↦ ‖f (t + (a + (e k).val * h))‖ ^ 2) by
      fun_prop).intervalIntegrable 0 h)] at hE
  have hD (ξ : ℝ) : (∫ t in ⋃ k, gridCell e a h k, f t * wave (-(ξ * t))) =
      cellIntegral e a h f ξ := integral_grid e a hh _ (by unfold wave; fun_prop)
  simpa only [hE, hD] using hJ f hf

open Filter Topology

private abbrev Config (K : ℕ) := (ℤ × Fin K) → Bool × Set.Icc (0 : ℝ) 1

private def flag (b : Bool) : ℝ := if b then 1 else 0

private noncomputable def sample {K : ℕ} (z : Config K) (F : ℝ → ℝ) : ℝ :=
  ∑' k : ℤ, ∑ r : Fin K, flag (z (k, r)).1 * F (k + ((z (k, r)).2 : ℝ))

private lemma continuous_sample {K : ℕ} {F : ℝ → ℝ} (hF : Continuous F)
    (B : ℤ → ℝ) (hB : Summable B) (hbound : ∀ k : ℤ, ∀ t ∈ Icc (k : ℝ) (k + 1), ‖F t‖ ≤ B k) :
    Continuous (fun z : Config K ↦ sample z F) := by
  have hflag : Continuous flag := continuous_of_discreteTopology
  refine continuous_tsum (fun k ↦ continuous_finsetSum _ fun r _ ↦ ?_) (hB.mul_left (K : ℝ)) ?_
  · apply Continuous.mul
    · exact hflag.comp ((continuous_apply _).fst)
    · exact hF.comp (continuous_const.add (continuous_subtype_val.comp (continuous_apply _).snd))
  · intro k z
    calc
      _ ≤ ∑ r : Fin K, ‖flag (z (k, r)).1 * F (k + ((z (k, r)).2 : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin K, B k := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have ht := (z (k, r)).2.2
        have hb := hbound k (k + ((z (k, r)).2 : ℝ)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        cases hf : (z (k, r)).1
        · simpa only [flag, Bool.false_eq_true, ↓reduceIte, zero_mul, norm_zero] using
            (norm_nonneg _).trans hb
        · simpa only [flag, ↓reduceIte, one_mul] using hb
      _ = _ := by simp

private lemma extract_config {K : ℕ} (z : ℕ → Config K) :
    ∃ w : Config K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ F : ℝ → ℝ, Continuous F → ∀ B : ℤ → ℝ, Summable B →
        (∀ k : ℤ, ∀ t ∈ Icc (k : ℝ) (k + 1), ‖F t‖ ≤ B k) →
        Tendsto (fun n ↦ sample (z (φ n)) F) atTop (𝓝 (sample w F)) := by
  obtain ⟨w, _, φ, hm, hl⟩ := isCompact_univ.tendsto_subseq (fun n ↦ Set.mem_univ (z n))
  exact ⟨w, φ, hm, fun F hF B hB hb ↦ (continuous_sample hF B hB hb).continuousAt.tendsto.comp hl⟩

private abbrev Active {K : ℕ} (z : Config K) := {p : ℤ × Fin K // (z p).1 = true}

private def location {K : ℕ} (z : Config K) (p : Active z) : ℝ :=
  p.val.1 + ((z p.val).2 : ℝ)

private lemma deweight {K : ℕ} (z : Config K) (F : ℝ → ENNReal) :
    let Λ := Set.range (location z)
    (∑' l : Λ, F l.val) ≤ ∑' p : Active z, F (location z p) ∧
      (∑' p : Active z, F (location z p)) ≤ (2 * K : ENNReal) * ∑' l : Λ, F l.val := by
  classical
  let Λ := Set.range (location z)
  let f (p : Active z) : Λ := ⟨location z p, Set.mem_range_self p⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨l, p, rfl⟩
    exact ⟨p, rfl⟩
  let g := Function.surjInv hsurj
  have hfg : Function.RightInverse g f := Function.rightInverse_surjInv hsurj
  have hbounds (p : Active z) : p.val.1 ≤ ⌊location z p⌋ ∧ ⌊location z p⌋ ≤ p.val.1 + 1 := by
    obtain ⟨hl, hu⟩ := (z p.val).2.2
    constructor
    · exact Int.le_floor.mpr (by dsimp only [location]; linarith)
    · have h := Int.floor_le (location z p)
      have h' : (⌊location z p⌋ : ℝ) ≤ ((p.val.1 + 1 : ℤ) : ℝ) := by
        dsimp only [location] at h ⊢
        push_cast
        linarith
      exact_mod_cast h'
  let parity (k : ℤ) : Fin 2 := ⟨(k % 2).toNat, by omega⟩
  let pack (p : Active z) : (Fin 2 × Fin K) × Λ := ((parity p.val.1, p.val.2), f p)
  have hp : Function.Injective pack := by
    intro p q hw
    have hm := congrArg (fun w : (Fin 2 × Fin K) × Λ ↦ w.1.1.val) hw
    have hr := congrArg (fun w : (Fin 2 × Fin K) × Λ ↦ w.1.2) hw
    have hloc := congrArg (fun w : (Fin 2 × Fin K) × Λ ↦ w.2.val) hw
    change location z p = location z q at hloc
    change (p.val.1 % 2).toNat = (q.val.1 % 2).toNat at hm
    have h1 := hbounds p
    have h2 := hbounds q
    rw [hloc] at h1
    exact Subtype.ext (Prod.ext (by omega) hr)
  constructor
  · have h := tsum_comp_le_tsum_of_injective hfg.injective (fun p : Active z ↦ F (f p).val)
    have hr (l : Λ) : f (g l) = l := hfg l
    simp only [hr] at h
    exact h
  · calc
      _ ≤ ∑' w : (Fin 2 × Fin K) × Λ, F w.2.val :=
        tsum_comp_le_tsum_of_injective hp (fun w : (Fin 2 × Fin K) × Λ ↦ F w.2.val)
      _ = _ := by
        rw [tsum_prod (f := fun (_ : Fin 2 × Fin K) (l : Λ) ↦ F l.val)]
        simp [tsum_fintype, Λ]

private structure Grid where
  m : ℕ
  N : ℕ
  rows : Fin m ↪ Fin N
  origin : ℤ
  level : ℕ
  nonempty : 0 < m

private noncomputable def Grid.width (G : Grid) : ℝ := (2 ^ G.level : ℝ)⁻¹

private lemma Grid.width_pos (G : Grid) : 0 < G.width := by unfold Grid.width; positivity

private noncomputable def Grid.cells (G : Grid) : Set ℝ := ⋃ k, gridCell G.rows G.origin G.width k

private noncomputable def Grid.envelope (G : Grid) : Set ℝ :=
  ⋃ k, Icc (G.origin + (G.rows k).val * G.width) (G.origin + (G.rows k).val * G.width + G.width)

private lemma Grid.cells_subset (G : Grid) : G.cells ⊆ G.envelope :=
  iUnion_mono fun _ ↦ Ioc_subset_Icc_self

private lemma Grid.compact_envelope (G : Grid) : IsCompact G.envelope :=
  isCompact_iUnion fun _ ↦ isCompact_Icc

private lemma Grid.volume_cells (G : Grid) : volume.real G.cells = G.m * G.width := by
  have h := integral_grid G.rows G.origin G.width_pos (fun _ ↦ (1 : ℝ)) continuous_const
  simpa [Grid.cells, Measure.real, intervalIntegral.integral_const, sub_zero] using h

private lemma cover_compact {K A : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (ho : IsOpen A)
    (hKA : K ⊆ A) : ∃ G : Grid, K ⊆ G.cells ∧ G.envelope ⊆ A := by
  classical
  obtain ⟨δ, hδ, hinc⟩ := hK.exists_thickening_subset_open ho hKA
  obtain ⟨L, hL⟩ := hK.bddBelow
  obtain ⟨R, hR⟩ := hK.bddAbove
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨d, hd⟩ := (ht.eventually_gt_atTop δ⁻¹).exists
  let h := (2 ^ d : ℝ)⁻¹
  let z : ℤ := ⌊L⌋ - 1
  let a : ℝ := z
  have hh : 0 < h := by dsimp [h]; positivity
  have hδ' : h < δ := by
    simpa only [h, inv_inv] using
      (inv_lt_inv₀ (by positivity : 0 < (2 : ℝ) ^ d) (inv_pos.mpr hδ)).mpr hd
  have ha : a < L := by dsimp [a, z]; push_cast; linarith [Int.floor_le L]
  obtain ⟨N, hN⟩ := exists_nat_gt ((R - a) / h)
  let C (j : Fin N) := Ioc (a + j.val * h) (a + j.val * h + h)
  let J := Finset.univ.filter fun j ↦ (K ∩ C j).Nonempty
  let E : Fin (Fintype.card (↥J)) ≃ ↥J := (Fintype.equivFin ↥J).symm
  let e := E.toEmbedding.trans (Function.Embedding.subtype (· ∈ J))
  have hjC (j : Fin N) : j ∈ J ↔ (K ∩ C j).Nonempty := by simp only [J, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hc (x : ℝ) (hx : x ∈ K) : ∃ j : Fin N, j ∈ J ∧ x ∈ C j := by
    let y := (x - a) / h
    have hy : 0 < y := div_pos (sub_pos.mpr (ha.trans_le (hL hx))) hh
    have hyN : y ≤ N :=
      (div_le_div_of_nonneg_right (sub_le_sub_right (hR hx) a) hh.le).trans hN.le
    let b := ⌈y⌉₊
    have hb : 0 < b := Nat.ceil_pos.mpr hy
    have hbN : b ≤ N := Nat.ceil_le.mpr hyN
    let j : Fin N := ⟨b - 1, by omega⟩
    have hj : (j.val : ℝ) = (b : ℝ) - 1 := by
      dsimp only [j]
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    have hbelow : (b : ℝ) < y + 1 := Nat.ceil_lt_add_one hy.le
    have habove : y ≤ (b : ℝ) := Nat.le_ceil y
    have hlower := (lt_div_iff₀ hh).mp (show (j.val : ℝ) < y by linarith)
    have hupper := (div_le_iff₀ hh).mp habove
    have hxc : x ∈ C j := by
      constructor
      · linarith only [hlower]
      · rw [hj]
        linarith only [hupper]
    exact ⟨j, (hjC j).mpr ⟨x, hx, hxc⟩, hxc⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj, _⟩ := hc x hx
  have : Nonempty ↥J := ⟨⟨j, hj⟩⟩
  let G : Grid := ⟨_, N, e, z, d, Fintype.card_pos⟩
  refine ⟨G, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, hi, hti⟩ := hc t ht
    apply Set.mem_iUnion.mpr
    refine ⟨E.symm ⟨i, hi⟩, ?_⟩
    simpa only [G, Grid.width, gridCell, e, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      E.apply_symm_apply, Function.Embedding.subtype_apply] using hti
  · intro t ht
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ht
    have hmem : e k ∈ J := (E k).property
    obtain ⟨v, hv, hvC⟩ := (hjC (e k)).mp hmem
    apply hinc
    apply Metric.mem_thickening_iff.mpr
    refine ⟨v, hv, ?_⟩
    rw [Real.dist_eq, abs_lt]
    change a + (e k).val * h ≤ t ∧ t ≤ a + (e k).val * h + h at hk
    change a + (e k).val * h < v ∧ v ≤ a + (e k).val * h + h at hvC
    constructor <;> linarith [hk.1, hk.2, hvC.1, hvC.2]

private lemma grid_summable {m N : ℕ} (e : Fin m ↪ Fin N) (a : ℝ) {h : ℝ} (hh : 0 < h)
    (f : ℝ → ℂ) (hf : Continuous f) (j : Fin N) :
    Summable (fun q : ℤ ↦ ‖∫ t in ⋃ k, gridCell e a h k, f t * wave (-(freq h j q * t))‖ ^ 2) := by
  have he (ξ : ℝ) : (∫ t in ⋃ k, gridCell e a h k, f t * wave (-(ξ * t))) =
      cellIntegral e a h f ξ := integral_grid e a hh _ (by unfold wave; fun_prop)
  simpa only [he, cell_coeff e hh a f hf, norm_mul, norm_wave, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hh.le, mul_pow] using
    (fiber_parseval e hh a f hf j).summable.mul_left (h ^ 2)

private lemma finite_samples_le {N : ℕ} (J : Finset (Fin N)) (u : Fin N → ℤ → ℝ)
    (hn : ∀ j q, 0 ≤ u j q) (hu : ∀ j, Summable (u j)) (T : Finset (Fin N × ℤ))
    (hT : ∀ p ∈ T, p.1 ∈ J) : (∑ p ∈ T, u p.1 p.2) ≤ ∑ j ∈ J, ∑' q, u j q := by
  classical
  let Q := T.image Prod.snd
  have hsub : T ⊆ J.product Q := fun p hp ↦ Finset.mem_product.mpr
    ⟨hT p hp, Finset.mem_image_of_mem _ hp⟩
  calc
    _ ≤ ∑ p ∈ J.product Q, u p.1 p.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ hn p.1 p.2)
    _ = ∑ j ∈ J, ∑ q ∈ Q, u j q := Finset.sum_product _ _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ (hu j).sum_le_tsum Q (fun q _ ↦ hn j q)

private lemma window_bound {m N : ℕ} (hm : 0 < m) (e : Fin m ↪ Fin N) (a : ℝ)
    {h : ℝ} (hh : 0 < h) : ∃ J : Finset (Fin N),
      let S := ⋃ k, gridCell e a h k
      (∀ f : ℝ → ℂ, Continuous f →
        let D := ∑ j ∈ J, ∑' q : ℤ, ‖∫ t in S, f t * wave (-(freq h j q * t))‖ ^ 2
        (m * h / 2 : ℝ) * (∫ t in S, ‖f t‖ ^ 2) ≤ D ∧
          D ≤ (131072 * m * h : ℝ) * ∫ t in S, ‖f t‖ ^ 2) ∧
      ∀ g : ℝ → ℂ, Continuous g → ∀ c : ℝ, 0 < c →
        (∀ η ∈ Icc (0 : ℝ) 1, c ≤ ‖∫ t in S, g t * wave (-(η * t))‖) →
        ∀ x : ℝ, ∀ T : Finset (Fin N × ℤ),
          (∀ p ∈ T, p.1 ∈ J ∧ freq h p.1 p.2 ∈ Icc x (x + 1)) →
          T.card * c ^ 2 ≤ (131072 * m * h : ℝ) * ∫ t in S, ‖g t‖ ^ 2 := by
  obtain ⟨J, hJ⟩ := bounds_on_grid hm e a hh
  refine ⟨J, hJ, ?_⟩
  intro g hg c hc hb x T hT
  let S := ⋃ k, gridCell e a h k
  let f (t : ℝ) := g t * wave (x * t)
  have hf : Continuous f := by unfold f wave; fun_prop
  let u (j : Fin N) (q : ℤ) := ‖∫ t in S, f t * wave (-(freq h j q * t))‖ ^ 2
  have hmod (ξ : ℝ) : (∫ t in S, f t * wave (-(ξ * t))) =
      ∫ t in S, g t * wave (-((ξ - x) * t)) := by
    apply integral_congr_ae
    filter_upwards with t
    rw [show -((ξ - x) * t) = x * t + -(ξ * t) by ring, wave_add]
    exact mul_assoc ..
  have hlow (p : Fin N × ℤ) (hp : p ∈ T) : c ^ 2 ≤ u p.1 p.2 := by
    change c ^ 2 ≤ ‖∫ t in S, f t * wave (-(freq h p.1 p.2 * t))‖ ^ 2
    rw [hmod]
    exact pow_le_pow_left₀ hc.le (hb _ ⟨sub_nonneg.mpr (hT p hp).2.1,
      by linarith [(hT p hp).2.2]⟩) 2
  calc
    _ = ∑ _p ∈ T, c ^ 2 := by simp
    _ ≤ ∑ p ∈ T, u p.1 p.2 := Finset.sum_le_sum hlow
    _ ≤ ∑ j ∈ J, ∑' q, u j q := finite_samples_le J u (fun _ _ ↦ sq_nonneg _)
      (grid_summable e a hh f hf) T (fun p hp ↦ (hT p hp).1)
    _ ≤ _ := by simpa only [u, f, norm_mul, norm_wave, mul_one, S] using (hJ f hf).2

private noncomputable def coeff (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ t, f t * wave (-(ξ * t))

private noncomputable def energy (f : ℝ → ℂ) : ℝ := ∫ t, ‖f t‖ ^ 2

private lemma coeff_on {f : ℝ → ℂ} {S : Set ℝ} (hs : Function.support f ⊆ S) (ξ : ℝ) :
    (∫ t in S, f t * wave (-(ξ * t))) = coeff f ξ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
    rw [Function.notMem_support.mp (mt (@hs t) ht), zero_mul]

private lemma energy_on {f : ℝ → ℂ} {S : Set ℝ} (hs : Function.support f ⊆ S) :
    (∫ t in S, ‖f t‖ ^ 2) = energy f :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
    simp [Function.notMem_support.mp (mt (@hs t) ht)]

-- Density lets us choose the bump inside (−1, 1), where its Fourier phases have positive real part.
private lemma time_bump {A : Set ℝ} (ho : IsOpen A) (hd : Dense A) :
    ∃ (g : ℝ → ℂ) (x : ℝ) (r c : ℝ), 0 < r ∧ 0 < c ∧ Continuous g ∧
      Metric.closedBall x r ⊆ A ∧ Function.support g ⊆ Metric.closedBall x r ∧
      ∀ η ∈ Icc (0 : ℝ) 1, c ≤ ‖coeff g η‖ := by
  obtain ⟨x, hx, hxA⟩ := hd.inter_open_nonempty (Ioo (-1 : ℝ) 1) isOpen_Ioo
    (Set.nonempty_Ioo.mpr (by norm_num))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_Ioo.inter ho).mem_nhds (show x ∈ Ioo (-1 : ℝ) 1 ∩ A from ⟨hx, hxA⟩))
  let b : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let g (t : ℝ) : ℂ := (b t : ℂ)
  have hcb : Metric.closedBall x (r / 2) ⊆ Ioo (-1 : ℝ) 1 ∩ A :=
    (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hsub
  have hs : Function.support g ⊆ Metric.closedBall x (r / 2) := by
    intro t ht
    apply Metric.ball_subset_closedBall
    have : t ∈ Function.support ⇑b := fun h ↦ ht (by simp [g, h])
    rwa [b.support_eq] at this
  have hg : Continuous g := Complex.continuous_ofReal.comp b.continuous
  have hI : 0 < ∫ t, b t := b.integral_pos
  refine ⟨g, x, r / 2, (∫ t, b t) / 2, by linarith, half_pos hI, hg,
    hcb.trans inter_subset_right, hs, ?_⟩
  intro η hη
  let u (t : ℝ) := g t * wave (-(η * t))
  have hu : Integrable u := by
    apply Continuous.integrable_of_hasCompactSupport
    · dsimp only [u, wave]; fun_prop
    · apply HasCompactSupport.mul_right
      exact b.hasCompactSupport.comp_left (g := Complex.ofReal) rfl
  have hpoint (t : ℝ) : (1 / 2 : ℝ) * b t ≤ (u t).re := by
    by_cases h : b t = 0
    · simp [u, g, h]
    have hin : t ∈ Function.support g := fun he ↦ h (Complex.ofReal_eq_zero.mp he)
    have ht := (hcb (hs hin)).1
    have habs : |η * t| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hη.1]
      exact (mul_le_mul hη.2 (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    have hc := Real.one_sub_sq_div_two_le_cos (x := -(η * t))
    have hcos : 1 / 2 ≤ Real.cos (-(η * t)) := by
      nlinarith [sq_abs (η * t), mul_self_le_mul_self (abs_nonneg _) habs]
    simp only [u, g, wave, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    linarith only [mul_le_mul_of_nonneg_left hcos (show 0 ≤ b t from b.nonneg)]
  calc
    _ = ∫ t, (1 / 2 : ℝ) * b t := by rw [integral_const_mul]; ring
    _ ≤ ∫ t, (u t).re := integral_mono (b.continuous.integrable_of_hasCompactSupport
      b.hasCompactSupport |>.const_mul _) hu.re hpoint
    _ = (coeff g η).re := integral_re hu
    _ ≤ _ := Complex.re_le_norm _

-- At each step cover both the next compact set and the closed cells of the preceding grid.
private lemma grid_exhaustion {A T : Set ℝ} (ho : IsOpen A) (hT : IsCompact T)
    (hne : T.Nonempty) (hTA : T ⊆ A) :
    ∃ G : ℕ → Grid, T ⊆ (G 0).cells ∧ Monotone (fun n ↦ (G n).cells) ∧
      (∀ n, (G n).cells ⊆ A) ∧ (⋃ n, (G n).cells) = A ∧
      (∀ C : Set ℝ, IsCompact C → C ⊆ A → ∀ᶠ n in atTop, C ⊆ (G n).cells) ∧
      Tendsto (fun n ↦ volume (G n).cells) atTop (𝓝 (volume A)) := by
  let : LocallyCompactSpace A := ho.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let E := CompactExhaustion.choice A
  let C (n : ℕ) : Set ℝ := Subtype.val '' E n
  have hC (n : ℕ) : IsCompact (C n) := (E.isCompact n).image continuous_subtype_val
  have hcA (n : ℕ) : C n ⊆ A := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.property
  let Good := {G : Grid // G.envelope ⊆ A}
  have make (n : ℕ) (D : Set ℝ) (hD : IsCompact D) (hDA : D ⊆ A) :
      ∃ G : Good, T ∪ C n ∪ D ⊆ G.val.cells := by
    obtain ⟨G, hcov, hin⟩ := cover_compact ((hT.union (hC n)).union hD)
      ((hne.inl).inl) ho (union_subset (union_subset hTA (hcA n)) hDA)
    exact ⟨⟨G, hin⟩, hcov⟩
  let first := make 0 ∅ isCompact_empty (empty_subset A)
  let next (n : ℕ) (G : Good) := make (n+1) G.val.envelope G.val.compact_envelope G.property
  let seq : ℕ → Good := Nat.rec first.choose (fun n G ↦ (next n G).choose)
  have h0 : T ∪ C 0 ∪ ∅ ⊆ (seq 0).val.cells := first.choose_spec
  have hn (n : ℕ) : T ∪ C (n+1) ∪ (seq n).val.envelope ⊆ (seq (n+1)).val.cells :=
    (next n (seq n)).choose_spec
  have hmono : Monotone (fun n ↦ (seq n).val.cells) := monotone_nat_of_le_succ fun n ↦
    (seq n).val.cells_subset.trans (subset_union_right.trans (hn n))
  have hCsub (n : ℕ) : C n ⊆ (seq n).val.cells := by
    cases n with
    | zero => exact subset_union_right.trans (subset_union_left.trans h0)
    | succ n => exact subset_union_right.trans (subset_union_left.trans (hn n))
  have hsub (n : ℕ) := (seq n).val.cells_subset.trans (seq n).property
  have hun : (⋃ n, (seq n).val.cells) = A := by
    refine Subset.antisymm (iUnion_subset hsub) ?_
    intro x hx
    let y : A := ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨E.find y, hCsub _ ⟨y, E.mem_find y, rfl⟩⟩
  refine ⟨fun n ↦ (seq n).val, subset_union_left.trans (subset_union_left.trans h0),
    hmono, hsub, hun, ?_, ?_⟩
  · intro D hD hDA
    have hc : IsCompact (Subtype.val ⁻¹' D : Set A) := by
      apply ho.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.2
      rwa [image_preimage_eq_of_subset (by simpa using hDA)]
    obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hc
    filter_upwards [eventually_ge_atTop n] with k hk
    intro x hx
    exact hmono hk (hCsub n ⟨⟨x, hDA hx⟩, hn hx, rfl⟩)
  · simpa only [Function.comp_def, hun] using (tendsto_measure_iUnion_atTop (μ := volume) hmono)

-- The integer part selects a window; the fractional part is the compact coordinate in that window.
private lemma encode {ι : Type*} (u : ι → ℝ) {K : ℕ}
    (hcap : ∀ k : ℤ, ∀ T : Finset ι, (∀ i ∈ T, ⌊u i⌋ = k) → T.card ≤ K) :
    ∃ z : Config K, ∃ e : ι ≃ Active z, ∀ i, location z (e i) = u i := by
  classical
  let V (k : ℤ) := {i : ι // ⌊u i⌋ = k}
  have cap (k : ℤ) (T : Finset (V k)) : T.card ≤ K := by
    let inc : V k ↪ ι := Function.Embedding.subtype _
    have h := hcap k (T.map inc) (by
      intro i hi
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hi
      exact v.property)
    simpa only [Finset.card_map] using h
  have emb (k : ℤ) : Nonempty (V k ↪ Fin K) := by
    cases finite_or_infinite (V k) with
    | inl h =>
      let _ := Fintype.ofFinite (V k)
      exact Function.Embedding.nonempty_of_card_le (by simpa using cap k Finset.univ)
    | inr h =>
      let j := (Fin.valEmbedding (n := K+1)).trans (Infinite.natEmbedding (V k))
      have := cap k (Finset.univ.map j)
      simp at this
  let f : ι ↪ ℤ × Fin K := (Equiv.sigmaFiberEquiv (fun i ↦ ⌊u i⌋)).symm.toEmbedding.trans
    (((Function.Embedding.refl ℤ).sigmaMap (β' := fun _ ↦ Fin K) fun k ↦ (emb k).some).trans
      (Equiv.sigmaEquivProd ℤ (Fin K)).toEmbedding)
  let off (i : ι) : Icc (0 : ℝ) 1 := ⟨u i - ⌊u i⌋, sub_nonneg.mpr (Int.floor_le _),
    by linarith [Int.lt_floor_add_one (u i)]⟩
  let z (p : ℤ × Fin K) : Bool × Icc (0 : ℝ) 1 := if h : ∃ i, f i = p then
    (true, off h.choose) else (false, ⟨0, by simp⟩)
  have hz (i : ι) : z (f i) = (true, off i) := by
    have h : ∃ i', f i' = f i := ⟨i, rfl⟩
    simp only [z, dite_eq_left h, f.injective h.choose_spec]
  let e (i : ι) : Active z := ⟨f i, congrArg Prod.fst (hz i)⟩
  have hsur : Function.Surjective e := by
    rintro ⟨p, hp⟩
    by_cases h : ∃ i, f i = p
    · exact ⟨h.choose, Subtype.ext h.choose_spec⟩
    · simp [z, h] at hp
  refine ⟨z, Equiv.ofBijective e ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), hsur⟩, ?_⟩
  intro i
  change (⌊u i⌋ : ℝ) + ((z (f i)).2 : ℝ) = u i
  rw [hz]
  change (⌊u i⌋ : ℝ) + (u i - ⌊u i⌋) = u i
  ring

private lemma sample_active {K : ℕ} (z : Config K) (F : ℝ → ℝ) (hn : ∀ t, 0 ≤ F t)
    (B : ℤ → ℝ) (hB : Summable B)
    (hb : ∀ k : ℤ, ∀ t ∈ Icc (k : ℝ) (k+1), ‖F t‖ ≤ B k) :
    Summable (fun p : Active z ↦ F (location z p)) ∧
      sample z F = ∑' p : Active z, F (location z p) := by
  classical
  let v (p : ℤ × Fin K) := flag (z p).1 * F (p.1 + ((z p).2 : ℝ))
  have hv0 (p) : 0 ≤ v p := by cases h : (z p).1 <;> simp [v, flag, h, hn]
  have hsum : Summable v := by
    apply summable_prod_of_nonneg (fun p ↦ hv0 p) |>.mpr
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    apply Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ hv0 _) _ (hB.mul_left (K : ℝ))
    intro k
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _r : Fin K, B k := by
        apply Finset.sum_le_sum
        intro r _
        obtain ⟨hl, hr⟩ := (z (k,r)).2.2
        have H := hb k (k + ((z (k,r)).2 : ℝ)) ⟨by linarith, by linarith⟩
        cases h : (z (k,r)).1 <;> simp only [v, flag, h, Bool.false_eq_true, ↓reduceIte,
          one_mul, zero_mul]
        · exact (norm_nonneg _).trans H
        · exact (le_abs_self _).trans H
      _ = _ := by simp
  have hactive (p : Active z) : v p.val = F (location z p) := by
    simp [v, flag, p.property, location]
  refine ⟨(hsum.subtype _).congr hactive, ?_⟩
  calc
    sample z F = ∑' p, v p := by
      simp only [sample, hsum.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable), tsum_fintype, v]
    _ = ∑' p : Active z, v p.val := (tsum_subtype_eq_of_support_subset
      (f := v) (s := {p | (z p).1 = true}) (by
      intro p hp
      cases h : (z p).1
      · exact False.elim (hp (by simp [v, flag, h]))
      · exact h)).symm
    _ = _ := tsum_congr hactive

open scoped FourierTransform ContDiff

private lemma coeff_fourier (f : ℝ → ℂ) (ξ : ℝ) :
    coeff f ξ = (𝓕 f) (ξ / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold coeff
  congr 1
  funext t
  have he : -2 * Real.pi * t * (ξ / (2 * Real.pi)) = -(ξ * t) := by
    field_simp [Real.pi_ne_zero]
  rw [he, smul_eq_mul, mul_comm]
  rfl

-- Two derivatives give a fourth-power summable majorant for the squared Fourier coefficients.
private lemma coeff_test {f : ℝ → ℂ} (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    Continuous (fun ξ ↦ ‖coeff f ξ‖ ^ 2) ∧ ∃ B : ℤ → ℝ, Summable B ∧
      ∀ k : ℤ, ∀ t ∈ Icc (k : ℝ) (k+1), ‖‖coeff f t‖ ^ 2‖ ≤ B k := by
  have hcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ))
    (hf.continuous.integrable_of_hasCompactSupport hc)
  simp only [coeff_fourier]
  refine ⟨((hcont.comp (continuous_id.div_const _)).norm.pow 2), ?_⟩
  let M := ∫ t, ‖f t‖
  let D := ∫ t, ‖iteratedDeriv 2 f t‖
  let H := 2 * (D + M)
  let B (k : ℤ) := (if k = 0 then M ^ 2 else 0) + H ^ 2 * (1 / (k : ℝ) ^ 4)
  refine ⟨B, (summable_of_ne_finset_zero (s := {0}) (by simp_all)).add
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 4)).mul_left (H ^ 2)), ?_⟩
  intro k t ht
  let q := t / (2 * Real.pi)
  let w := ‖𝓕 f q‖
  have hw : 0 ≤ w := norm_nonneg _
  have hwM : w ≤ M := Real.norm_fourier_le_integral_norm f q
  have hcs (j : ℕ) : HasCompactSupport (iteratedDeriv j f) := by
    induction j with
    | zero => simpa using hc
    | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv
  have hInt (j : ℕ) (hj : j ≤ (2 : ℕ∞)) : Integrable (iteratedDeriv j f) :=
    (hf.continuous_iteratedDeriv j (mod_cast hj)).integrable_of_hasCompactSupport (hcs j)
  have hscale : 2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) = (t : ℂ) * Complex.I := by
    dsimp only [q]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hwD : |t| ^ 2 * w ≤ D := by
    have h := Real.norm_fourier_le_integral_norm (iteratedDeriv 2 f) q
    rw [Real.fourier_iteratedDeriv (N := 2) hf hInt (by norm_num)] at h
    change ‖(2 * (Real.pi : ℂ) * Complex.I * (q : ℂ)) ^ 2 • 𝓕 f q‖ ≤ D at h
    rw [hscale, norm_smul, norm_pow,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  change ‖w ^ 2‖ ≤ B k
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hk : k = 0
  · simpa [B, hk] using pow_le_pow_left₀ hw hwM 2
  have hkt : |(k : ℝ)| ≤ |t| + 1 := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, le_abs_self t, neg_abs_le t]
  have hk2 : (k : ℝ) ^ 2 ≤ 2 * (|t| ^ 2 + 1) := by
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hkt 2, sq_abs (k : ℝ), sq_nonneg (|t| - 1)]
  have hkw : (k : ℝ) ^ 2 * w ≤ H := by
    dsimp only [H]
    nlinarith only [mul_le_mul_of_nonneg_right hk2 hw, hwD, hwM]
  simp only [B, ite_eq_right hk, zero_add, mul_one_div]
  have hk4 : 0 < (k : ℝ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact sq_pos_of_pos (sq_pos_of_ne_zero (by exact_mod_cast hk))
  apply (le_div_iff₀ hk4).mpr
  have hh := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hw) hkw 2
  convert hh using 1
  ring

private lemma grid_config (G : Grid) (g : ℝ → ℂ) (hg : Continuous g)
    (hgs : Function.support g ⊆ G.cells)
    (c : ℝ) (hc : 0 < c) (hcg : ∀ η ∈ Icc (0 : ℝ) 1, c ≤ ‖coeff g η‖)
    (K : ℕ) (hK : 131072 * volume.real G.cells * energy g ≤ K * c ^ 2) :
    ∃ z : Config K, ∀ f : ℝ → ℂ, ContDiff ℝ 2 f → HasCompactSupport f →
      Function.support f ⊆ G.cells →
      volume.real G.cells / 2 * energy f ≤ sample z (fun ξ ↦ ‖coeff f ξ‖ ^ 2) ∧
        sample z (fun ξ ↦ ‖coeff f ξ‖ ^ 2) ≤ 131072 * volume.real G.cells * energy f := by
  classical
  obtain ⟨J, hJ, hW⟩ := window_bound G.nonempty G.rows G.origin G.width_pos
  let u (p : ↥J × ℤ) := freq G.width p.1.val p.2
  let inc : (↥J × ℤ) ↪ Fin G.N × ℤ := ⟨fun p ↦ (p.1.val, p.2),
    fun p q h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (congrArg (fun v : Fin G.N × ℤ ↦ v.2) h)⟩
  have hb (η : ℝ) (hη : η ∈ Icc (0 : ℝ) 1) := (coeff_on hgs η).symm ▸ hcg η hη
  have hcap (k : ℤ) (T : Finset (↥J × ℤ)) (ht : ∀ i ∈ T, ⌊u i⌋ = k) : T.card ≤ K := by
    have h := hW g hg c hc hb k (T.map inc) (by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
      refine ⟨i.1.property, ?_⟩
      change u i ∈ Icc (k : ℝ) (k + 1)
      rw [← ht i hi]
      exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩)
    change ((T.map inc).card : ℝ) * c ^ 2 ≤ 131072 * _ * G.width * ∫ t in G.cells, ‖g t‖ ^ 2 at h
    rw [Finset.card_map, energy_on hgs, mul_assoc 131072, ← G.volume_cells] at h
    exact_mod_cast (le_of_mul_le_mul_right (h.trans hK) (sq_pos_of_pos hc))
  obtain ⟨z, e, he⟩ := encode u hcap
  refine ⟨z, fun f hf hfc hs ↦ ?_⟩
  let F (ξ : ℝ) := ‖coeff f ξ‖ ^ 2
  obtain ⟨_, B, hB, hb⟩ := coeff_test hfc hf
  obtain ⟨hsa, hsum⟩ := sample_active z F (fun _ ↦ sq_nonneg _) B hB hb
  have hv : Summable (fun i : ↥J × ℤ ↦ F (u i)) := by
    exact (hsa.comp_injective e.injective).congr (fun i ↦ congrArg F (he i))
  have heq : sample z F = ∑ j ∈ J, ∑' q : ℤ, F (freq G.width j q) := by
    rw [hsum, ← e.tsum_eq (fun p : Active z ↦ F (location z p))]
    simp only [he]
    have hrow (j : ↥J) := hv.comp_injective (i := fun q : ℤ ↦ (j,q))
      (fun _ _ h ↦ congrArg (fun v : ↥J × ℤ ↦ v.2) h)
    rw [hv.tsum_prod' hrow]
    exact J.tsum_subtype (fun j ↦ ∑' q : ℤ, F (freq G.width j q))
  change _ ≤ sample z F ∧ sample z F ≤ _
  rw [heq, G.volume_cells, ← energy_on hs]
  dsimp only [F]
  simp_rw [← coeff_on hs]
  simpa only [Grid.cells, mul_assoc] using hJ f hf.continuous

private lemma compact_frame {A : Set ℝ} (ho : IsOpen A) (hd : Dense A) (hm : volume A < ⊤) :
    ∃ (K : ℕ) (z : Config K) (a b : ℝ), 0 < K ∧ 0 < a ∧ a ≤ b ∧
      ∀ f : ℝ → ℂ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ A →
        Summable (fun p : Active z ↦ ‖coeff f (location z p)‖ ^ 2) ∧
        a * energy f ≤ ∑' p : Active z, ‖coeff f (location z p)‖ ^ 2 ∧
        (∑' p : Active z, ‖coeff f (location z p)‖ ^ 2) ≤ b * energy f := by
  obtain ⟨g, x, r, c, hr, hc, hg, hin, hs, hcg⟩ := time_bump ho hd
  obtain ⟨G, h0, hmon, hGA, _, hexh, _⟩ := grid_exhaustion ho (isCompact_closedBall x r)
    ⟨x, Metric.mem_closedBall_self hr.le⟩ hin
  let V := volume.real A
  have hV (n : ℕ) : volume.real (G n).cells ≤ V := measureReal_mono (hGA n) hm.ne
  have hE : 0 ≤ energy g := integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨k, hk⟩ := exists_nat_gt (131072 * V * energy g / c ^ 2)
  let K := k+1
  have hK : 131072 * V * energy g ≤ K * c ^ 2 := by
    exact ((div_lt_iff₀ (sq_pos_of_pos hc)).mp hk).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (sq_nonneg _))
  choose z hz using fun n ↦ grid_config (G n) g hg (hs.trans (h0.trans (hmon (Nat.zero_le n))))
    c hc hcg K (le_trans (by gcongr; exact hV n) hK)
  obtain ⟨w, φ, hφ, hlim⟩ := extract_config z
  -- All the grids contain the first one, so its positive lower bound suffices.
  let a := volume.real (G 0).cells / 2
  let b := 131072 * V
  have ha : 0 < a := by
    dsimp [a]
    rw [(G 0).volume_cells]
    exact half_pos (mul_pos (Nat.cast_pos.mpr (G 0).nonempty) (G 0).width_pos)
  have hab : a ≤ b := by dsimp only [a, b] at *; linarith [hV 0]
  refine ⟨K, w, a, b, Nat.zero_lt_succ _, ha, hab, fun f hf hfc hs ↦ ?_⟩
  let F (ξ : ℝ) := ‖coeff f ξ‖ ^ 2
  obtain ⟨hF, B, hB, hbound⟩ := coeff_test hfc hf
  obtain ⟨hsum, hwa⟩ := sample_active w F (fun _ ↦ sq_nonneg _) B hB hbound
  have hl := hlim F hF B hB hbound
  refine ⟨hsum, ?_⟩
  change a * energy f ≤ ∑' p : Active w, F (location w p) ∧ _ ≤ b * energy f
  rw [← hwa]
  have henergy : 0 ≤ energy f := integral_nonneg fun _ ↦ sq_nonneg _
  have hevent : ∀ᶠ n in atTop, sample (z (φ n)) F ∈ Icc (a * energy f) (b * energy f) := by
    filter_upwards [hφ.tendsto_atTop.eventually (hexh _ hfc hs)] with n hn
    obtain ⟨hl, hu⟩ := hz (φ n) f hf hfc ((subset_tsupport f).trans hn)
    have hmono := measureReal_mono (hmon (Nat.zero_le (φ n)))
      (ne_top_of_le_ne_top hm.ne (measure_mono (hGA _)))
    have hlow := div_le_div_of_nonneg_right hmono (by norm_num : (0 : ℝ) ≤ 2)
    exact ⟨(mul_le_mul_of_nonneg_right hlow henergy).trans hl,
      hu.trans (by dsimp only [b]; gcongr; exact hV _)⟩
  exact isClosed_Icc.mem_of_tendsto hl hevent

-- Extend the upper bound on each finite set first. The analysis map is then continuous into ℓ².
private lemma extend_frame {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (L : ι → H →L[ℂ] ℂ) {D : Set H} (hd : Dense D) (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ x ∈ D, Summable (fun i ↦ ‖L i x‖ ^ 2) ∧
      a * ‖x‖ ^ 2 ≤ ∑' i, ‖L i x‖ ^ 2 ∧ (∑' i, ‖L i x‖ ^ 2) ≤ b * ‖x‖ ^ 2) :
    ∀ x : H, Summable (fun i ↦ ‖L i x‖ ^ 2) ∧
      a * ‖x‖ ^ 2 ≤ ∑' i, ‖L i x‖ ^ 2 ∧ (∑' i, ‖L i x‖ ^ 2) ≤ b * ‖x‖ ^ 2 := by
  have all_closed {s : Set H} (hs : IsClosed s) (hD : D ⊆ s) (x : H) : x ∈ s :=
    closure_minimal hD hs (hd x)
  have hfin (x : H) (s : Finset ι) : (∑ i ∈ s, ‖L i x‖ ^ 2) ≤ b * ‖x‖ ^ 2 := by
    apply all_closed (s := {y | (∑ i ∈ s, ‖L i y‖ ^ 2) ≤ b * ‖y‖ ^ 2})
      (isClosed_le (continuous_finsetSum s fun i _ ↦ (L i).continuous.norm.pow 2) (by fun_prop))
    intro y hy
    obtain ⟨hs, _, hu⟩ := h y hy
    exact (hs.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)).trans hu
  have hmem (x : H) : Memℓp (fun i ↦ L i x) 2 :=
    memℓp_gen' (fun s ↦ by simpa using hfin x s)
  let U : H →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨_, hmem x⟩
      map_add' := fun x y ↦ lp.ext (funext fun i ↦ (L i).map_add x y)
      map_smul' := fun c x ↦ lp.ext (funext fun i ↦ (L i).map_smul c x) }
  have hU (x : H) : ‖U x‖ ^ 2 = ∑' i, ‖L i x‖ ^ 2 := by
    simpa [U] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (U x)
  have hup (x : H) := Real.tsum_le_of_sum_le (fun i ↦ sq_nonneg ‖L i x‖) (hfin x)
  have hnorm (x : H) : ‖U x‖ ≤ Real.sqrt b * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hU, mul_pow, Real.sq_sqrt hb]
    exact hup x
  let V := U.mkContinuous (Real.sqrt b) hnorm
  intro x
  refine ⟨summable_of_sum_le (fun i ↦ sq_nonneg ‖L i x‖) (hfin x), ?_, hup x⟩
  rw [← hU]
  exact all_closed (s := {y | a * ‖y‖ ^ 2 ≤ ‖V y‖ ^ 2})
    (isClosed_le (by fun_prop) (V.continuous.norm.pow 2))
    (fun y hy ↦ (h y hy).2.1.trans_eq (hU y).symm) x

open scoped Distributions ComplexConjugate
open TopologicalSpace

private noncomputable def testLift (Ω : Opens ℝ) :
    𝓓(Ω, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) where
  toFun g := (g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport).toLp g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma testLift_coe (Ω : Opens ℝ) (g : 𝓓(Ω, ℂ)) :
    ⇑(testLift Ω g) =ᵐ[volume.restrict (Ω : Set ℝ)] g :=
  (g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport).coeFn_toLp

-- A vector orthogonal to every smooth compactly supported test vanishes as a distribution on Ω.
private lemma dense_tests (Ω : Opens ℝ) [IsFiniteMeasure (volume.restrict (Ω : Set ℝ))] :
    Dense (Set.range (testLift Ω)) := by
  apply (Submodule.dense_iff_topologicalClosure_eq_top (s := (testLift Ω).range)).mpr
  rw [Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  have hi : IntegrableOn (⇑f) (Ω : Set ℝ) :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num : (1 : ENNReal) ≤ 2))
  have hzero : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ (Ω : Set ℝ) → f t = 0 := by
    apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
    intro g hg hc hs
    let v : 𝓓(Ω, ℂ) := ⟨Complex.ofRealCLM ∘ g, (by fun_prop), hc.comp_left rfl,
      (tsupport_comp_subset rfl g).trans hs⟩
    have hv : inner ℂ (testLift Ω v) f = 0 :=
      ((testLift Ω).range.mem_orthogonal f).1 hf _ ⟨v, rfl⟩
    rw [L2.inner_def] at hv
    have hsupp := (subset_tsupport g).trans hs
    have hout (t : ℝ) (ht : t ∉ (Ω : Set ℝ)) : g t • f t = 0 := by
      rw [Function.notMem_support.mp (mt (@hsupp t) ht), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    refine Eq.trans (integral_congr_ae ?_) hv
    filter_upwards [testLift_coe Ω v] with t h
    rw [RCLike.inner_apply', h]
    simp [v, Complex.real_smul]
  apply Lp.ext
  have he : ∀ᵐ t ∂volume.restrict (Ω : Set ℝ), f t = 0 :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).mpr hzero
  filter_upwards [he, Lp.coeFn_zero ℂ 2 (volume.restrict (Ω : Set ℝ))] with t ht ht'
  exact ht.trans ht'.symm

private lemma normSq_toLp {μ : Measure ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp),
    ENNReal.toReal_ofReal (by positivity)]
  norm_num [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma wave_mem (μ : Measure ℝ) [IsFiniteMeasure μ] (ξ : ℝ) :
    MemLp (fun t : ℝ ↦ wave (ξ*t)) 2 μ :=
  MemLp.of_bound (by unfold wave; fun_prop) 1 (ae_of_all μ fun t ↦ (norm_wave _).le)

private noncomputable def coord (μ : Measure ℝ) [IsFiniteMeasure μ] (ξ : ℝ) :
    Lp ℂ 2 μ →L[ℂ] ℂ :=
  let g (t : ℝ) := wave (ξ*t)
  let hg : MemLp g 2 μ := wave_mem μ ξ
  innerSL ℂ (hg.toLp g)

private lemma coord_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (ξ : ℝ) {f : ℝ → ℂ}
    (hf : MemLp f 2 μ) : coord μ ξ (hf.toLp f) = ∫ t, f t * wave (-(ξ * t)) ∂μ := by
  unfold coord
  rw [innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(wave_mem μ ξ).coeFn_toLp,
    hf.coeFn_toLp] with t h1 h2
  rw [RCLike.inner_apply, h1, h2]
  simp [wave, ← Complex.exp_conj]

private lemma ofReal_energy {μ : Measure ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (‖hf.toLp f‖ ^ 2) = ∫⁻ t, (‖f t‖₊ : ENNReal) ^ 2 ∂μ := by
  rw [normSq_toLp hf, ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
    (ae_of_all μ fun _ ↦ sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, eNorm_eq_nnNorm]

private lemma full_frame {A : Set ℝ} (ho : IsOpen A) (hd : Dense A) (hm : volume A < ⊤) :
    ∃ Λ : Set ℝ, IsExponentialFrame A Λ := by
  obtain ⟨K, z, a, b, hK, ha, hab, htest⟩ := compact_frame ho hd hm
  let Ω : Opens ℝ := ⟨A, ho⟩
  let μ := volume.restrict A
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hm⟩
  let L (p : Active z) := coord μ (location z p)
  have htest' (f : Lp ℂ 2 μ) (hf : f ∈ Set.range (testLift Ω)) :
      Summable (fun p ↦ ‖L p f‖ ^ 2) ∧
      a * ‖f‖ ^ 2 ≤ ∑' p, ‖L p f‖ ^ 2 ∧ (∑' p, ‖L p f‖ ^ 2) ≤ b * ‖f‖ ^ 2 := by
    obtain ⟨g, rfl⟩ := hf
    have hmem : MemLp (⇑g) 2 μ := g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
    have hs : Function.support ⇑g ⊆ A := (subset_tsupport _).trans g.tsupport_subset
    have he : ‖testLift Ω g‖ ^ 2 = energy g := (normSq_toLp hmem).trans (energy_on hs)
    have hL (p) : L p (testLift Ω g) = coeff g (location z p) :=
      (coord_eq μ _ hmem).trans (coeff_on hs _)
    simp only [hL, he]
    exact htest g (g.contDiff.of_le (by norm_num)) g.hasCompactSupport g.tsupport_subset
  have hall := extend_frame L (dense_tests Ω) a b (ha.le.trans hab) htest'
  let m : ℝ := 2 * K
  have hmpos : 0 < m := mul_pos (by norm_num) (Nat.cast_pos.mpr hK)
  have hm1 : 1 ≤ m := by
    dsimp only [m]
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  refine ⟨Set.range (location z), m⁻¹ * a, b, mul_pos (inv_pos.mpr hmpos) ha,
    (mul_le_of_le_one_left ha.le (inv_le_one_of_one_le₀ hm1)).trans hab, fun f hf ↦ ?_⟩
  let x : Lp ℂ 2 μ := hf.toLp f
  obtain ⟨hsum, hlo, hhi⟩ := hall x
  let F (ξ : ℝ) := (‖∫ t in A, f t * Complex.exp (-((ξ : ℂ) * t * Complex.I))‖₊ : ENNReal) ^ 2
  have hh (p : Active z) : ENNReal.ofReal (‖L p x‖ ^ 2) = F (location z p) := by
    rw [show L p x = _ from coord_eq μ _ hf, ENNReal.ofReal_pow (norm_nonneg _)];
    simp [F, wave, μ, ofReal_norm, eNorm_eq_nnNorm]
  have hreal : ENNReal.ofReal (∑' p, ‖L p x‖ ^ 2) = ∑' p : Active z, F (location z p) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]; simp only [hh]
  obtain ⟨hleft, hright⟩ := deweight z F
  have hmul : ENNReal.ofReal m = (2 * K : ENNReal) := by simp [m, ENNReal.ofReal_mul]
  have hLo := (ENNReal.ofReal_le_ofReal hlo).trans (hreal.le.trans hright)
  have hHi := hleft.trans (hreal.ge.trans (ENNReal.ofReal_le_ofReal hhi))
  change ENNReal.ofReal (m⁻¹ * a) * _ ≤ (∑' l : Set.range (location z), F l.val) ∧ _ ≤ _
  constructor
  · rw [ENNReal.ofReal_mul (inv_pos.mpr hmpos).le, mul_assoc, ← ofReal_energy hf,
      ← ENNReal.ofReal_mul ha.le]
    calc
      _ ≤ ENNReal.ofReal m⁻¹ * ((2 * K : ENNReal) * ∑' l : Set.range (location z), F l.val) :=
        mul_le_mul_right hLo _
      _ = _ := by rw [← mul_assoc, ← hmul, ← ENNReal.ofReal_mul (inv_pos.mpr hmpos).le,
                       inv_mul_cancel₀ hmpos.ne', ENNReal.ofReal_one, one_mul]
  · simpa only [x, ENNReal.ofReal_mul (ha.le.trans hab), ofReal_energy hf] using hHi

/--
Resolved true: Nitzan, Olevskii and Ulanovskii (Theorem 1) prove that `L²(S)` has a frame of
exponentials `{e^{iλt} : λ ∈ Λ}`, `Λ` discrete, for every set `S ⊆ ℝ` of finite measure, in
particular for every open dense `A` of finite measure. Source: H. Führ, A reproducing kernel without
(?) discretization, in Mini-Workshop: Wavelets and Frames, Oberwolfach Reports 1 (2004),
no. 1 (Report 10/2004), p. 532, Question, DOI 10.4171/OWR/2004/10; resolution: S. Nitzan, A.
Olevskii and A. Ulanovskii, Exponential frames on unbounded sets, Proc. Amer. Math. Soc. 144 (2016),
no. 1, 109-118, DOI 10.1090/proc/12868, arXiv:1410.5693, Theorem 1: there are positive constants c,
C such that for every set S ⊂ ℝ of finite measure there is a discrete set Λ ⊂ ℝ such that {exp(iλt),
λ ∈ Λ} is a frame in L²(S) with frame bounds c|S| and C|S|, https://arxiv.org/abs/1410.5693.
-/
public theorem openDenseExponentialFrame_holds : openDenseExponentialFrame :=
  fun _ ho hd hm ↦ full_frame ho hd hm

end MathlibExt.Analysis.ExponentialFrameOpenDenseOWR720Problem012Wanted
