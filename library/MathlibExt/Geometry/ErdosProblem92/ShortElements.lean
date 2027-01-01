/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ErdosProblem92.Orientations
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Short elements of the oriented ideals

A constant radius at all infinite places avoids choosing one complex embedding
until the final projection. In particular the same bound holds after precomposing
an embedding with any field automorphism.
-/

open NumberField Module MeasureTheory
open scoped nonZeroDivisors NNReal ENNReal ComplexConjugate

namespace NumberField.RadicalTower

variable {K : Type} [Field K] [NumberField K]

private theorem abs_norm_le {x : 𝓞 K} {R : ℝ} (h : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ R) :
    ((Algebra.norm ℤ x).natAbs : ℝ) ≤ R ^ finrank ℚ K := by
  have hl : Algebra.norm ℚ (x : K) = algebraMap ℤ ℚ (Algebra.norm ℤ x) :=
    Algebra.norm_localization ℤ ℤ⁰ x
  have he : (Algebra.norm ℤ x : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ x := by
    rw [← Algebra.norm_eq_prod_embeddings, hl]
    simp
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← Complex.norm_intCast, he,
    norm_prod, ← AlgHom.card ℚ K ℂ, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun σ _ ↦ h σ.toRingHom)

private theorem sqrt_norm {a M N : ℕ} (ha : a ^ 2 = M ^ N) :
    (a : ℝ) = Real.sqrt M ^ N := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [← pow_mul, mul_comm N, pow_mul, Real.sq_sqrt (by positivity)]
  exact_mod_cast ha

open Classical in
private theorem volume_bound (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (R : ℝ≥0)
    (h : (FractionalIdeal.absNorm I.val : ℝ) * Real.sqrt |(discr K : ℝ)| *
      2 ^ finrank ℚ K < (R : ℝ) ^ finrank ℚ K) :
    mixedEmbedding.minkowskiBound K I <
      volume (mixedEmbedding.convexBodyLT K (fun _ ↦ R)) := by
  rw [mixedEmbedding.convexBodyLT_volume, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, ← ENNReal.coe_mul,
    ← ENNReal.toReal_lt_toReal (mixedEmbedding.minkowskiBound_lt_top K I).ne
      ENNReal.coe_ne_top, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_pow]
  have hf : (1 : ℝ) ≤ mixedEmbedding.convexBodyLTFactor K := by
    exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor K
  apply lt_of_lt_of_le _ (le_mul_of_one_le_left (by positivity) hf)
  have hn : 0 ≤ (FractionalIdeal.absNorm I.val : ℝ) :=
    Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)
  apply lt_of_le_of_lt _ h
  rw [mixedEmbedding.minkowskiBound, mixedEmbedding.finrank,
    mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
    mixedEmbedding.volume_fundamentalDomain_latticeBasis, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnNorm,
    Int.norm_eq_abs, ENNReal.toReal_ofReal hn]
  have hi : (2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) hi) hn) (by positivity)

private theorem short_vector (A : Ideal (𝓞 K)) (ha : A ≠ ⊥) {R : ℝ} (hr : 0 ≤ R)
    (h : (A.absNorm : ℝ) * Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K < R ^ finrank ℚ K) :
    ∃ x ∈ A, x ≠ 0 ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ R := by
  classical
  let I := Units.mk0 (A : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr ha)
  have he : (FractionalIdeal.absNorm I.val : ℝ) = A.absNorm := by
    change ((FractionalIdeal.absNorm (A : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) = _
    rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
  obtain ⟨x, hx, hn, hb⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt K I
    (volume_bound I ⟨R, hr⟩ (by rw [he]; exact h))
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰ (I := A)).mp hx
  exact ⟨y, hy, RingOfIntegers.coe_ne_zero_iff.mp hn, fun σ ↦ (hb (InfinitePlace.mk σ)).le⟩

private theorem threshold {A : Ideal (𝓞 K)} {M B : ℕ} (hm : 0 < M) (hb : 0 < B)
    (hd : (discr K).natAbs ≤ B ^ finrank ℚ K) (ha : A.absNorm ^ 2 = M ^ finrank ℚ K) :
    (A.absNorm : ℝ) * Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K <
      (4 * B * Real.sqrt M) ^ finrank ℚ K := by
  have hdisc : Real.sqrt |(discr K : ℝ)| ≤ (B : ℝ) ^ finrank ℚ K := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hb' : 1 ≤ (B : ℝ) ^ finrank ℚ K := one_le_pow₀ (by exact_mod_cast hb)
    apply le_trans _ (le_self_pow₀ hb' (by decide : 2 ≠ 0))
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hd
  rw [sqrt_norm ha]
  calc
    _ ≤ Real.sqrt M ^ finrank ℚ K * (B : ℝ) ^ finrank ℚ K * 2 ^ finrank ℚ K := by gcongr
    _ = (2 * B * Real.sqrt M) ^ finrank ℚ K := by rw [mul_pow, mul_pow]; ring
    _ < _ := by
      have hn : 0 < finrank ℚ K := Module.finrank_pos
      exact pow_lt_pow_left₀ (by gcongr; norm_num) (by positivity) hn.ne'

private theorem choose_short {M B : ℕ} (hm : 0 < M) (hb : 0 < B)
    (hd : (discr K).natAbs ≤ B ^ finrank ℚ K)
    (A : Ideal (𝓞 K)) (ha : A.absNorm ^ 2 = M ^ finrank ℚ K) :
    ∃ x ∈ A, x ≠ 0 ∧ (∀ σ : K →+* ℂ, ‖σ x‖ ≤ 4 * B * Real.sqrt M) ∧
      (Algebra.norm ℤ x).natAbs ≤ (4 * B) ^ finrank ℚ K * A.absNorm := by
  have hn : A ≠ ⊥ := by
    intro he
    rw [Ideal.absNorm_eq_zero_iff.mpr he, zero_pow (by decide : 2 ≠ 0)] at ha
    exact (pow_ne_zero _ hm.ne') ha.symm
  obtain ⟨x, hx, hx', hle⟩ := short_vector A hn (by positivity) (threshold hm hb hd ha)
  refine ⟨x, hx, hx', hle, ?_⟩
  have he := abs_norm_le hle
  rw [mul_pow, ← sqrt_norm ha] at he
  exact_mod_cast he

/-- Suppose the absolute discriminant of the number field `K` of degree `N` is at most
`B ^ N`, with `B` positive. Suppose also that an involutive ring automorphism of the integers
pairs distinct maximal ideals of norm at least two with product the ideal of a positive
integer `M`, and that `S` lists one member per pair. There are at least `2 ^ #S / (4B) ^ N`
distinct nonzero integers bounded by `4B√M` in all embeddings whose products with their images
are divisible by `M`. -/
public theorem many_short {M B : ℕ} (hm : 0 < M) (hb : 0 < B)
    (hd : (discr K).natAbs ≤ B ^ finrank ℚ K) (c : 𝓞 K ≃+* 𝓞 K)
    (hc : Function.Involutive c) (S : Finset (Ideal (𝓞 K)))
    (hs : ∀ P ∈ S, P.IsMaximal ∧ 2 ≤ P.absNorm ∧ Ideal.comap c P ∉ S)
    (he : (∏ P ∈ S, P * Ideal.comap c P) = Ideal.span {(M : 𝓞 K)}) :
    ∃ W : Finset (𝓞 K), 2 ^ S.card ≤ W.card * (4 * B) ^ finrank ℚ K ∧
      ∀ x ∈ W, x ≠ 0 ∧ (∀ σ : K →+* ℂ, ‖σ x‖ ≤ 4 * B * Real.sqrt M) ∧
        (M : 𝓞 K) ∣ x * c x := by
  exact oriented_elements c hc hs he _ (choose_short hm hb hd)

end NumberField.RadicalTower
