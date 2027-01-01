/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionBump
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smoothly weighted exponential sums by Poisson summation

For the symmetric bump $\beta$, a real $L \ge 1$ and real $\alpha$, Poisson summation gives
$$\sum_{m \in \mathbb{Z}} \beta(m/L)\, e(m\alpha) = L \sum_{\ell \in \mathbb{Z}}
\hat\beta\bigl(L(\ell - \alpha)\bigr),$$
and the rapid decay of $\hat\beta$ yields, for every $k \ge 0$,
$$\Bigl|\sum_{m} \beta(m/L)\, e(m\alpha)\Bigr| \le C_k L\, (1 + L\|\alpha\|)^{-k},$$
where $\|\alpha\|$ is the distance from $\alpha$ to the nearest integer. This is the first key
point of the proof of Lemma 9.2 of [Guth and Maynard, *New large value estimates for Dirichlet
polynomials*][guth2024largevalues], used there for the sums over $m_3$ and over $\ell$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology Asymptotics
open scoped ContDiff FourierTransform Real

private theorem fourier_bumpExp {L : ℝ} (hL : 0 < L) (α x : ℝ) :
    𝓕 (fun y : ℝ => (𝐞 (y * α) : ℂ) * (symBump (y / L) : ℂ)) x =
      (L : ℂ) * 𝓕 (fun s : ℝ => (symBump s : ℂ)) (L * (x - α)) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ,
      G = fun s : ℝ => 𝐞 (-(s * (L * (x - α)))) • (symBump s : ℂ) := ⟨_, rfl⟩
  have e : (fun y : ℝ => 𝐞 (-(y * x)) • ((𝐞 (y * α) : ℂ) * (symBump (y / L) : ℂ))) =
      fun y => G (y / L) := by
    funext y
    rw [hG]
    simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    push_cast
    field_simp
    ring
  rw [e, Measure.integral_comp_div G L, abs_of_pos hL, hG, Complex.real_smul]

private theorem norm_fourier_bumpExp {L : ℝ} (hL : 0 < L) (α x : ℝ) :
    ‖𝓕 (fun y : ℝ => (𝐞 (y * α) : ℂ) * (symBump (y / L) : ℂ)) x‖ =
      L * ‖𝓕 (fun s : ℝ => (symBump s : ℂ)) (L * (x - α))‖ := by
  rw [fourier_bumpExp hL, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]

private theorem summable_inv_one_add_abs_sq :
    Summable fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ 2 := by
  refine ((Real.summable_one_div_int_add_rpow (1 / 2) 2).mpr one_lt_two).of_nonneg_of_le
    (fun n => by positivity) fun n => ?_
  rw [Real.rpow_two]
  refine one_div_le_one_div_of_le ?_ ?_
  · have : (n : ℝ) + 1 / 2 ≠ 0 := by
      intro h
      have : (2 * n + 1 : ℤ) = 0 := by
        have : (2 * (n : ℝ) + 1) = 0 := by linarith
        exact_mod_cast this
      omega
    positivity
  · have : |(n : ℝ) + 1 / 2| ≤ 1 + |(n : ℝ)| := by
      calc |(n : ℝ) + 1 / 2| ≤ |(n : ℝ)| + |1 / 2| := abs_add_le _ _
        _ ≤ 1 + |(n : ℝ)| := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- **Smoothly weighted sums of additive characters.** For every $k \ge 0$ there is $C \ge 0$
such that for
all reals $L \ge 1$ and $\alpha$, and every finite set $s$ of integers outside of which
$\beta(m/L)$ vanishes,
$(1 + L\|\alpha\|)^k \bigl|\sum_{m \in s} e(m\alpha) \beta(m/L)\bigr| \le C L$, where $\beta$ is
the symmetric bump, $e(x) = e^{2\pi i x}$ and $\|\alpha\| = |\alpha - \mathrm{round}(\alpha)|$. -/
public theorem exists_norm_sum_exp_symBump_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L α : ℝ) (s : Finset ℤ), 1 ≤ L →
      (∀ m : ℤ, m ∉ s → symBump (m / L) = 0) →
      (1 + L * |α - round α|) ^ k *
        ‖∑ m ∈ s, (𝐞 (m * α) : ℂ) * (symBump (m / L) : ℂ)‖ ≤ C * L := by
  obtain ⟨B, hB0, hB⟩ := exists_fourier_symBump_decay (k + 2)
  set Z₀ := ∑' n : ℤ, 1 / (1 + |(n : ℝ)|) ^ 2 with hZ₀
  have hZ₀0 : 0 ≤ Z₀ := tsum_nonneg fun n => by positivity
  refine ⟨4 * B * Z₀, by positivity, fun L α s hL hs => ?_⟩
  have hL0 : 0 < L := by linarith
  set h : ℝ → ℂ := fun y => (𝐞 (y * α) : ℂ) * (symBump (y / L) : ℂ) with hh
  have hcont : Continuous h := by
    refine (continuous_induced_rng.mp ?_).mul ?_
    · exact Real.continuous_fourierChar.comp (continuous_id.mul continuous_const)
    · exact continuous_ofReal.comp (continuous_symBump.comp (continuous_id.div_const _))
  have hvan : ∀ y : ℝ, 2 * L < |y| → h y = 0 := by
    intro y hy
    have : 2 ≤ |y / L| := by
      rw [abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
      linarith
    simp [hh, symBump_eq_zero this]
  -- decay of `h` and of its Fourier transform
  have hO1 : h =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [(isCompact_Icc (a := -(2 * L)) (b := 2 * L)).compl_mem_cocompact] with y hy
    have : 2 * L < |y| := by
      by_contra hc
      push Not at hc
      exact hy (abs_le.mp hc)
    rw [hvan y this, norm_zero, zero_mul]
  have hO2 : 𝓕 h =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    obtain ⟨B₂, hB₂0, hB₂⟩ := exists_fourier_symBump_decay 2
    refine IsBigO.of_bound (4 * L * B₂) ?_
    filter_upwards [(isCompact_Icc (a := -(2 * |α| + 1)) (b := 2 * |α| + 1)).compl_mem_cocompact]
      with x hx
    have hx' : 2 * |α| + 1 < |x| := by
      by_contra hc
      push Not at hc
      exact hx (abs_le.mp hc)
    have hx0 : 0 < |x| := by linarith [abs_nonneg α]
    have hxa : |x| / 2 ≤ |x - α| := by
      have := abs_sub_abs_le_abs_sub x α
      linarith [abs_nonneg α]
    rw [norm_fourier_bumpExp hL0, Real.norm_of_nonneg (by positivity), Real.rpow_neg
      (abs_nonneg x), Real.rpow_two]
    have h1 := hB₂ (L * (x - α))
    rw [abs_mul, abs_of_pos hL0] at h1
    have h2 : |x| ^ 2 / 4 ≤ (1 + L * |x - α|) ^ 2 := by
      have : |x| / 2 ≤ 1 + L * |x - α| := by
        have : |x - α| ≤ L * |x - α| := le_mul_of_one_le_left (abs_nonneg _) hL
        linarith
      calc |x| ^ 2 / 4 = (|x| / 2) ^ 2 := by ring
        _ ≤ (1 + L * |x - α|) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    have h3 : ‖𝓕 (fun s : ℝ => (symBump s : ℂ)) (L * (x - α))‖ ≤ 4 * B₂ * (|x| ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hn := norm_nonneg (𝓕 (fun s : ℝ => (symBump s : ℂ)) (L * (x - α)))
      nlinarith [mul_le_mul_of_nonneg_left h2 hn]
    calc L * ‖𝓕 (fun s : ℝ => (symBump s : ℂ)) (L * (x - α))‖
        ≤ L * (4 * B₂ * (|x| ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h3 hL0.le
      _ = 4 * L * B₂ * (|x| ^ 2)⁻¹ := by ring
  -- Poisson summation
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont one_lt_two hO1 hO2 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at hP
  have hfin : ∑ m ∈ s, h m = ∑' n : ℤ, h n := by
    refine (tsum_eq_sum fun m hm => ?_).symm
    simp [hh, hs m hm]
  -- pointwise bound for the Fourier side
  set r := round α with hr
  set δ := |α - r| with hδ
  have hδ1 : δ ≤ 1 / 2 := abs_sub_round α
  have hpt : ∀ n : ℤ, (1 + L * δ) ^ k * ‖𝓕 h n‖ ≤
      4 * L * B * (1 / (1 + |((n - r : ℤ) : ℝ)|) ^ 2) := by
    intro n
    rw [norm_fourier_bumpExp hL0]
    have h1 := hB (L * (n - α))
    rw [abs_mul, abs_of_pos hL0] at h1
    have hd : δ ≤ |(n : ℝ) - α| := by
      rw [hδ, abs_sub_comm (n : ℝ)]
      exact round_le α n
    have hnr : 1 + |((n - r : ℤ) : ℝ)| ≤ 2 * (1 + L * |(n : ℝ) - α|) := by
      push_cast
      have : |(n : ℝ) - r| ≤ |(n : ℝ) - α| + δ := by
        calc |(n : ℝ) - r| = |((n : ℝ) - α) + (α - r)| := by ring_nf
          _ ≤ |(n : ℝ) - α| + |α - r| := abs_add_le _ _
      have : |(n : ℝ) - α| ≤ L * |(n : ℝ) - α| := le_mul_of_one_le_left (abs_nonneg _) hL
      linarith
    set F := ‖𝓕 (fun s : ℝ => (symBump s : ℂ)) (L * (↑n - α))‖
    have hF : 0 ≤ F := norm_nonneg _
    have hk1 : (1 + L * δ) ^ k ≤ (1 + L * |(n : ℝ) - α|) ^ k :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) k
    have hk2 : (1 + |((n - r : ℤ) : ℝ)|) ^ 2 ≤ 4 * (1 + L * |(n : ℝ) - α|) ^ 2 := by
      calc (1 + |((n - r : ℤ) : ℝ)|) ^ 2 ≤ (2 * (1 + L * |(n : ℝ) - α|)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hnr 2
        _ = 4 * (1 + L * |(n : ℝ) - α|) ^ 2 := by ring
    have hprod : (1 + L * δ) ^ k * (1 + |((n - r : ℤ) : ℝ)|) ^ 2 ≤
        4 * (1 + L * |(n : ℝ) - α|) ^ (k + 2) := by
      rw [pow_add]
      calc (1 + L * δ) ^ k * (1 + |((n - r : ℤ) : ℝ)|) ^ 2
          ≤ (1 + L * |(n : ℝ) - α|) ^ k * (4 * (1 + L * |(n : ℝ) - α|) ^ 2) :=
            mul_le_mul hk1 hk2 (by positivity) (by positivity)
        _ = 4 * ((1 + L * |(n : ℝ) - α|) ^ k * (1 + L * |(n : ℝ) - α|) ^ 2) := by ring
    have hpos : 0 < (1 + |((n - r : ℤ) : ℝ)|) ^ 2 := by positivity
    rw [mul_one_div, le_div_iff₀ hpos]
    calc (1 + L * δ) ^ k * (L * F) * (1 + |((n - r : ℤ) : ℝ)|) ^ 2
        = L * F * ((1 + L * δ) ^ k * (1 + |((n - r : ℤ) : ℝ)|) ^ 2) := by ring
      _ ≤ L * F * (4 * (1 + L * |(n : ℝ) - α|) ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 4 * L * ((1 + L * |(n : ℝ) - α|) ^ (k + 2) * F) := by ring
      _ ≤ 4 * L * B := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsumm : Summable fun n : ℤ => 4 * L * B * (1 / (1 + |((n - r : ℤ) : ℝ)|) ^ 2) :=
    ((Equiv.subRight r).summable_iff.mpr summable_inv_one_add_abs_sq).mul_left _
  have hnorm : Summable fun n : ℤ => ‖𝓕 h n‖ := by
    refine hsumm.of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
    have h1 : 1 ≤ (1 + L * δ) ^ k :=
      one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hL0.le (abs_nonneg _)))
    exact le_trans (le_mul_of_one_le_left (norm_nonneg _) h1) (hpt n)
  have htsum : ∑' n : ℤ, 4 * L * B * (1 / (1 + |((n - r : ℤ) : ℝ)|) ^ 2) = 4 * L * B * Z₀ := by
    rw [tsum_mul_left]
    congr 1
    exact (Equiv.subRight r).tsum_eq (fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ 2)
  rw [hfin, hP]
  calc (1 + L * δ) ^ k * ‖∑' n : ℤ, 𝓕 h n‖ ≤ (1 + L * δ) ^ k * ∑' n : ℤ, ‖𝓕 h n‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm) (by positivity)
    _ = ∑' n : ℤ, (1 + L * δ) ^ k * ‖𝓕 h n‖ := (tsum_mul_left).symm
    _ ≤ ∑' n : ℤ, 4 * L * B * (1 / (1 + |((n - r : ℤ) : ℝ)|) ^ 2) :=
        Summable.tsum_le_tsum hpt (hnorm.mul_left _) hsumm
    _ = 4 * B * Z₀ * L := by rw [htsum]; ring

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
