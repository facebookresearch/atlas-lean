/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.LinearAlgebra.Matrix.WeakErgodicityHilbertMetricForwardProductLe

/-!
# Weak ergodicity under changing projection matrices

This module defines population normalization `normalize` and proves that normalized projections
of nonzero nonnegative populations converge to each other when `n > 0` and the projection
sequence belongs to an ergodic set with `q > 0` and `R > 0`. Forward products, ergodic sets, the
Hilbert projective metric and its uniform geometric contraction along forward products,
`hilbertMetric_forwardProduct_le`, come from the imported
`MathlibExt.LinearAlgebra.Matrix.WeakErgodicityHilbertMetricForwardProductLe`; the distance of the
normalizations of two positive vectors is at most `exp d - 1` for their Hilbert distance `d`.

Sources: A. López, *Problems in Stable Population Theory*, Office of Population Research,
Princeton (1961), chs. III–IV; J. E. Cohen, "Ergodicity of age structure in populations with
Markovian vital rates, II", Adv. Appl. Probab. 9 (1977) 18–37, p. 19; J. E. Cohen,
"Multiregional age-structured populations with changing rates: weak and stochastic ergodic
theorems" (1982), §3, pp. 481–484, citing J. Hajnal (1976) for ergodic sets and
Golubitsky, Keeler and Rothschild (1975) for the uniform contraction.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.WeakErgodicityWanted

open Matrix Filter Topology

variable {n : ℕ}

/-- The `ℓ¹` normalization `y / ∑_i |y_i|` of a population vector (the age structure). -/
noncomputable def normalize (y : Fin n → ℝ) : Fin n → ℝ :=
  (∑ i, |y i|)⁻¹ • y

private theorem normalize_sub_le {n : ℕ} (hn : 0 < n) {y z : Fin n → ℝ}
    (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i) {a b : ℝ} (ha : 0 < a)
    (hlo : ∀ i, a * z i ≤ y i) (hhi : ∀ i, y i ≤ b * z i) :
    ‖normalize y - normalize z‖ ≤ (b - a) / a := by
  let S := ∑ i, z i
  let T := ∑ i, y i
  have hS : 0 < S := Finset.sum_pos (fun i _ => hz i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hT : 0 < T := Finset.sum_pos (fun i _ => hy i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlow : a * S ≤ T := by
    simpa only [S, T, Finset.mul_sum] using Finset.sum_le_sum (fun i _ => hlo i)
  have hhigh : T ≤ b * S := by
    simpa only [S, T, Finset.mul_sum] using Finset.sum_le_sum (fun i _ => hhi i)
  have hab : a ≤ b := by nlinarith
  have hD : 0 ≤ b - a := sub_nonneg.2 hab
  apply (pi_norm_le_iff_of_nonneg (div_nonneg hD ha.le)).2
  intro i
  have hiS : z i ≤ S := Finset.single_le_sum (fun j _ => (hz j).le) (Finset.mem_univ i)
  have hid : normalize y i - normalize z i = (y i * S - z i * T) / (T * S) := by
    simp only [normalize, Pi.smul_apply, smul_eq_mul]
    simp_rw [abs_of_pos (hy _), abs_of_pos (hz _)]
    change T⁻¹ * y i - S⁻¹ * z i = _
    field_simp [hS.ne', hT.ne']
  have hnum : |y i * S - z i * T| ≤ (b - a) * z i * S := by
    have h₁ := mul_le_mul_of_nonneg_right (hlo i) hS.le
    have h₂ := mul_le_mul_of_nonneg_right (hhi i) hS.le
    have h₃ := mul_le_mul_of_nonneg_left hlow (hz i).le
    have h₄ := mul_le_mul_of_nonneg_left hhigh (hz i).le
    rw [abs_le]
    constructor <;> nlinarith
  change |normalize y i - normalize z i| ≤ _
  rw [hid, abs_div, abs_of_pos (mul_pos hT hS)]
  apply (div_le_iff₀ (mul_pos hT hS)).2
  calc
    |y i * S - z i * T| ≤ (b - a) * z i * S := hnum
    _ ≤ (b - a) * S * S := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hiS hD) hS.le
    _ ≤ (b - a) / a * (T * S) := by
      have h := mul_le_mul_of_nonneg_left hlow (div_nonneg hD ha.le)
      have h' := mul_le_mul_of_nonneg_right h hS.le
      have he : (b - a) / a * (a * S) * S = (b - a) * S * S := by
        field_simp
      simpa only [he, mul_assoc] using h'

private theorem normalize_sub_le_hilbertMetric {n : ℕ} (hn : 0 < n) {y z : Fin n → ℝ}
    (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i) :
    ‖normalize y - normalize z‖ ≤ Real.exp (hilbertMetric y z) - 1 := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨lo, _, hlo⟩ := Finset.univ.exists_min_image (fun i => y i / z i) hne
  obtain ⟨hi, _, hhi⟩ := Finset.univ.exists_max_image (fun i => y i / z i) hne
  have ha : 0 < y lo / z lo := div_pos (hy lo) (hz lo)
  have hb : 0 < y hi / z hi := div_pos (hy hi) (hz hi)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsup₁ : (⨆ i, y i / z i) = y hi / z hi :=
    le_antisymm (ciSup_le fun i => hhi i (Finset.mem_univ _))
      (le_ciSup (f := fun i => y i / z i) (Set.finite_range _).bddAbove hi)
  have hsup₂ : (⨆ i, z i / y i) = z lo / y lo := by
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      have h := hlo i (Finset.mem_univ _)
      rw [div_le_div_iff₀ (hz lo) (hz i)] at h
      rw [div_le_div_iff₀ (hy i) (hy lo)]
      linarith
    · exact le_ciSup (f := fun i => z i / y i) (Set.finite_range _).bddAbove lo
  have hexp : Real.exp (hilbertMetric y z) = y hi / z hi * (z lo / y lo) := by
    rw [hilbertMetric, hsup₁, hsup₂, Real.exp_add, Real.exp_log hb,
      Real.exp_log (div_pos (hz lo) (hy lo))]
  calc
    ‖normalize y - normalize z‖ ≤ (y hi / z hi - y lo / z lo) / (y lo / z lo) :=
      normalize_sub_le hn hy hz ha
        (fun i => (le_div_iff₀ (hz i)).1 (hlo i (Finset.mem_univ _)))
        (fun i => (div_le_iff₀ (hz i)).1 (hhi i (Finset.mem_univ _)))
    _ = Real.exp (hilbertMetric y z) - 1 := by
      rw [hexp]
      field_simp [(hy lo).ne', (hz lo).ne', (hz hi).ne']

/-- **Weak ergodicity** (López 1961; Cohen 1977, p. 19; Cohen 1982, §3). For any sequence
`A_0, A_1, …` of matrices from an ergodic set and any two nonzero nonnegative initial vectors
`u, v`, the normalized population structures of `A_{t-1} ⋯ A_0 u` and `A_{t-1} ⋯ A_0 v`
converge to each other.

Sources: López (1961), chs. III–IV; Cohen (1977), p. 19; Cohen (1982), §3. -/
public theorem tendsto_normalize_sub (hn : 0 < n) {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {q : ℕ} {R : ℝ} (hX : IsErgodicSet X q R) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ t, A t ∈ X) {u v : Fin n → ℝ} (hu : 0 ≤ u) (hu0 : u ≠ 0) (hv : 0 ≤ v)
    (hv0 : v ≠ 0) :
    Tendsto (fun t => ‖normalize (forwardProduct A t *ᵥ u) - normalize (forwardProduct A t *ᵥ v)‖)
      atTop (𝓝 0)
    := by
  obtain ⟨D, K, _, hK, hK1, hc⟩ := hilbertMetric_forwardProduct_le hn hX
  have hDK : Tendsto (fun t : ℕ => D * K ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hK.le hK1).const_mul D
  have hlim : Tendsto (fun t : ℕ => Real.exp (D * K ^ t) - 1) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℕ => Real.exp (D * K ^ t) - 1) atTop (𝓝 (Real.exp 0 - 1)) :=
      ((Real.continuous_exp.tendsto 0).comp hDK).sub_const 1
    rwa [Real.exp_zero, sub_self] at h
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) _ hlim
  refine eventually_atTop.2 ⟨q, fun t ht => ?_⟩
  obtain ⟨hpu, hpv, hd⟩ := hc A hA u v hu hu0 hv hv0 t ht
  exact (normalize_sub_le_hilbertMetric hn hpu hpv).trans
    (sub_le_sub_right (Real.exp_le_exp.2 hd) 1)

end WantedExt.Biology.Ecology.WeakErgodicityWanted
