/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.PrimeEstimate
import Mathlib.Tactic

/-!
# Cancellation at real minor frequencies

When `N` tends to infinity and `Minor l N θ` holds along the same filter, the normalized
logarithmically weighted prime sum tends to zero. First choose the truncation order, then the
width of the geometric cover.
-/

open Real Filter
open scoped Topology

namespace MathlibExt.NumberTheory.PrimeClosure

private theorem tolerances (C D : ℝ) (U : ℕ → ℝ)
    (hu : Tendsto (fun k => (scalePower k : ℝ) * U k) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (k : ℕ) (η δ : ℝ), 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧
    let A : ℝ := scalePower k
    log 4 * δ + δ +
      2 * ((2 * δ + U k) * C * A + (2 + 2 * π) * δ) + 2 * D * η * A +
      (1 / log (1 + η) + 1) * (16 * δ + (2 * δ + 4 * π * δ) * (4 * D ^ 2 * A ^ 2)) < ε := by
  have hk := hu.const_mul (2 * C)
  rw [mul_zero] at hk
  obtain ⟨k, hk⟩ := (hk.eventually (gt_mem_nhds he)).exists
  let A : ℝ := scalePower k
  let f (η : ℝ) := 2 * C * (A * U k) + 2 * D * η * A
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < ε := by simpa [f, A] using hk
  have h₁ : ∀ᶠ η in 𝓝[>] (0 : ℝ), f η < ε := (hf.continuousWithinAt.tendsto.eventually
    (gt_mem_nhds h₀))
  obtain ⟨η, hη, hη₁, hη₂⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_le_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and
      h₁)).exists
  let g (δ : ℝ) := log 4 * δ + δ + 2 * ((2 * δ + U k) * C * A + (2 + 2 * π) * δ) +
    2 * D * η * A + (1 / log (1 + η) + 1) *
      (16 * δ + (2 * δ + 4 * π * δ) * (4 * D ^ 2 * A ^ 2))
  have hg : Continuous g := by unfold g; fun_prop
  have heq : g 0 = f η := by unfold g f; ring
  have h₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), g δ < ε :=
    hg.continuousWithinAt.tendsto.eventually (gt_mem_nhds (heq.trans_lt hη₂))
  obtain ⟨δ, hδ, hδ'⟩ := (eventually_mem_nhdsWithin.and h₂).exists
  exact ⟨k, η, δ, hη, hη₁, hδ, hδ'⟩

private theorem growing_scale (k : ℕ) {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ 1 ≤ log N ∧
    ∃ X : ℝ, 2 ≤ X ∧ (N : ℝ) = X ^ scalePower k ∧ X ^ 9 ≤ η * N ∧
      1 / X ≤ δ ∧ log N / X ≤ δ ∧ log N ^ 2 / √X ≤ δ ∧
      Chebyshev.psi N - Chebyshev.theta N ≤ δ * N := by
  let A := scalePower k
  have ha : 10 ≤ A := by unfold A scalePower; ring_nf; omega
  have ha₀ : 0 < A := by omega
  let X (N : ℕ) := (N : ℝ) ^ (A : ℝ)⁻¹
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hx : Tendsto X atTop atTop := (tendsto_rpow_atTop (by positivity :
    0 < (A : ℝ)⁻¹)).comp hn
  have hl (n : ℕ) : Tendsto (fun x : ℝ => log x ^ n / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  have ht := ((hl 1).comp hx).const_mul (A : ℝ)
  have hs := ((hl 2).comp (tendsto_sqrt_atTop.comp hx)).const_mul ((2 * (A : ℝ)) ^ 2)
  have hi := tendsto_inv_atTop_zero.comp hx
  have hp := Chebyshev.isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero.comp hn
  rw [mul_zero] at ht hs
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 1),
    hx.eventually (eventually_ge_atTop 2), ht.eventually (ge_mem_nhds hd),
    hs.eventually (ge_mem_nhds hd), hi.eventually (ge_mem_nhds hd),
    hi.eventually (ge_mem_nhds hη), hp.eventually (ge_mem_nhds hd)]
    with N hn hl hx ht hs hi hi' hp
  change 2 ≤ X N at hx
  have hx₀ : 0 < X N := by linarith
  have he : (N : ℝ) = X N ^ A := (rpow_inv_natCast_pow (by positivity) ha₀.ne').symm
  have hlog : log N = A * log (X N) := by rw [he, log_pow]
  refine ⟨hn, hl, X N, hx, he, ?_, by rw [one_div]; exact hi, ?_, ?_, ?_⟩
  · rw [he]
    change (X N)⁻¹ ≤ η at hi'
    calc
      _ = (X N)⁻¹ * X N ^ 10 := by field_simp
      _ ≤ _ := by gcongr; linarith
  · change A * (log (X N) ^ 1 / X N) ≤ δ at ht
    rwa [hlog, mul_div_assoc, ← pow_one (log (X N))]
  · change (2 * (A : ℝ)) ^ 2 * (log √(X N) ^ 2 / √(X N)) ≤ δ at hs
    rw [log_sqrt hx₀.le] at hs
    rw [hlog]
    convert hs using 1
    ring
  · exact (div_le_iff₀ (by positivity : (0 : ℝ) < N)).mp hp

/-- For lengths tending to infinity and real frequencies satisfying
`Minor` along the same filter, the logarithmically weighted prime sum
divided by the length tends to zero. -/
public theorem Minor.prime {ι : Type*} {l : Filter ι} {N : ι → ℕ} {θ : ι → ℝ}
    (h : Minor l N θ) (hn : Tendsto N l atTop) :
    Tendsto (fun i => primeSum (N i) (θ i) / N i) l (𝓝 0) := by
  obtain ⟨C, D, U, _, _, _, hu, hf⟩ := prime_estimate
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨k, η, δ, hη, hη₁, hd, he'⟩ := tolerances C D U hu he
  filter_upwards [hn.eventually (growing_scale k hη hd), h.eventually_loss hd] with i hi hloss
  obtain ⟨hn, hl, X, hx, heq, hη₂, h₁, h₂, h₃, h₄⟩ := hi
  rw [dist_zero_right, norm_div, Complex.norm_natCast]
  exact (hf k (N i) X (θ i) η δ hn hl hx heq hη hη₁ hη₂ hd h₁ h₂ h₃ h₄ hloss).trans_lt he'

end MathlibExt.NumberTheory.PrimeClosure
