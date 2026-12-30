/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionSums

/-!
# Sums of affine images for very large ranges

Under the hypotheses on $f$ of Section 9 of [Guth and Maynard, *New large value estimates for
Dirichlet polynomials*][guth2024largevalues], $f$ is Lipschitz with constant
$\Lambda = 2\pi^2 (|A_1| + |A_3|) T^{\theta} T^2 S$, so a sum of $f$ over a progression of step
$1/m_2$ is a Riemann sum: $\sum_{m_3} f\bigl(\frac{x + m_3}{m_2}\bigr) \le m_2 \int f + 2c\Lambda$.
Consequently, for $M_1, M_2, M_3 \le M$,
$$\int \Bigl(\sum_{m_1, m_2, m_3} f\Bigl(\frac{m_1 u + m_3}{m_2}\Bigr)\Bigr)^2 du
\le 240 M^5 \int f \cdot \Bigl(M \int f + c\Lambda\Bigr),$$
which is the bound used in the proof of Lemma 9.2 when $M$ is a large power of $T$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

private theorem card_Icc_ceil_floor_le {a b : ℝ} (hab : a ≤ b + 1) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  rw [Int.card_Icc]
  rcases le_or_gt 0 (⌊b⌋ + 1 - ⌈a⌉) with h | h
  · have e : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h]
    have e2 : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) = (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) := by
      norm_cast
    rw [← e2, e]
    push_cast
    linarith [Int.floor_le b, Int.le_ceil a]
  · rw [Int.toNat_of_nonpos h.le]
    push_cast
    linarith

private theorem disjoint_Ico_int :
    (Set.univ : Set ℤ).PairwiseDisjoint fun m : ℤ => Set.Ico (m : ℝ) (m + 1) := by
  intro m _ n _ hmn
  refine Set.disjoint_left.mpr fun y hm hn => hmn ?_
  have h1 : ⌊y⌋ = m := Int.floor_eq_iff.mpr ⟨hm.1, hm.2⟩
  have h2 : ⌊y⌋ = n := Int.floor_eq_iff.mpr ⟨hn.1, hn.2⟩
  rw [← h1, ← h2]

namespace AffineHyp

variable {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

/-- **Riemann sums of $f$.** For real $x$, a natural number $m_2 \ge 1$ and a finite set $s$ of
integers, $\sum_{m_3 \in s} f\bigl(\frac{x + m_3}{m_2}\bigr) \le m_2 \int f + 2c\Lambda$ with
$\Lambda = 2\pi^2 (|A_1| + |A_3|) T^{\theta} T^2 S$ the Lipschitz constant of $f$. -/
public theorem sum_le_riemann (h : AffineHyp c θ A T S f) (hc : 1 ≤ c) (x : ℝ) {m₂ : ℕ}
    (hm₂ : 1 ≤ m₂) (s : Finset ℤ) :
    ∑ m₃ ∈ s, f ((x + m₃) / m₂) ≤
      m₂ * (∫ u, f u) + 2 * c * (2 * π ^ 2 * (|A 1| + |A 3|) * T ^ θ * T ^ 2 * S) := by
  classical
  have hT : 0 < T := by linarith [h.one_le]
  set Λ := 2 * π ^ 2 * (|A 1| + |A 3|) * T ^ θ * T ^ 2 * S with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have := h.sup_nonneg
    have := Real.rpow_pos_of_pos hT θ
    positivity
  have hm : (0 : ℝ) < m₂ := by exact_mod_cast hm₂
  have hm1 : (1 : ℝ) ≤ m₂ := by exact_mod_cast hm₂
  set g : ℝ → ℝ := fun y => f ((x + y) / m₂) with hg
  have hgi : Integrable g := by
    have := (h.integrable.comp_div hm.ne').comp_add_right x
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [hg]
    congr 1
    ring
  have hgint : ∫ y, g y = m₂ * ∫ u, f u := by
    have e : g = fun y => (fun z => f (z / m₂)) (y + x) := by
      funext y
      simp only [hg]
      congr 1
      ring
    rw [e, integral_add_right_eq_self (fun z => f (z / m₂)) x,
      Measure.integral_comp_div (fun z => f z) (m₂ : ℝ), abs_of_pos hm, smul_eq_mul]
  set F := s.filter (fun m₃ : ℤ => f ((x + m₃) / m₂) ≠ 0) with hF
  have hsF : ∑ m₃ ∈ s, f ((x + m₃) / m₂) = ∑ m₃ ∈ F, f ((x + m₃) / m₂) :=
    (Finset.sum_filter_ne_zero s).symm
  -- each term is at most the integral over a unit interval plus `Λ / m₂`
  have hterm : ∀ m₃ ∈ F, f ((x + m₃) / m₂) ≤
      (∫ y in Set.Ico (m₃ : ℝ) (m₃ + 1), g y) + Λ / m₂ := by
    intro m₃ _
    have hlow : ∀ y ∈ Set.Ico (m₃ : ℝ) (m₃ + 1), f ((x + m₃) / m₂) - Λ / m₂ ≤ g y := by
      intro y hy
      have hl := h.lipschitz ((x + y) / m₂) ((x + m₃) / m₂)
      have hd : |(x + y) / m₂ - (x + m₃) / m₂| ≤ 1 / m₂ := by
        rw [show (x + y) / m₂ - (x + m₃) / m₂ = (y - m₃) / m₂ by ring, abs_div,
          abs_of_pos hm]
        gcongr
        rw [abs_le]
        constructor <;> linarith [hy.1, hy.2]
      have : Λ * |(x + y) / m₂ - (x + m₃) / m₂| ≤ Λ / m₂ := by
        calc Λ * |(x + y) / m₂ - (x + m₃) / m₂| ≤ Λ * (1 / m₂) :=
              mul_le_mul_of_nonneg_left hd hΛ0
          _ = Λ / m₂ := by ring
      simp only [hg]
      have := (abs_le.mp hl).1
      linarith
    have hset := setIntegral_ge_of_const_le (μ := volume) measurableSet_Ico (by simp) hlow
      hgi.integrableOn
    rw [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      at hset
    linarith
  -- the unit intervals are disjoint
  have hunion : ∑ m₃ ∈ F, ∫ y in Set.Ico (m₃ : ℝ) (m₃ + 1), g y ≤ ∫ y, g y := by
    rw [← integral_biUnion_finset F (fun _ _ => measurableSet_Ico)
      (disjoint_Ico_int.subset (Set.subset_univ _)) (fun _ _ => hgi.integrableOn)]
    exact setIntegral_le_integral hgi (Eventually.of_forall fun y => h.nonneg _)
  -- the number of terms
  have hcard : (F.card : ℝ) ≤ 2 * c * m₂ := by
    have hsub : F ⊆ Finset.Icc ⌈m₂ / c - x⌉ ⌊m₂ * c - x⌋ := by
      intro m₃ hm₃
      rw [hF, Finset.mem_filter] at hm₃
      have hmem := h.supp _ hm₃.2
      rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      have hc0 : 0 < c := by linarith
      have h1 := hmem.1
      have h2 := hmem.2
      rw [le_div_iff₀ hm] at h1
      rw [div_le_iff₀ hm] at h2
      constructor
      · rw [div_eq_mul_inv]
        linarith [mul_comm (m₂ : ℝ) c⁻¹]
      · linarith [mul_comm (m₂ : ℝ) c]
    have hc0 : 0 < c := by linarith
    have hci : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
    have hab : (m₂ : ℝ) / c - x ≤ m₂ * c - x + 1 := by
      have : (m₂ : ℝ) / c ≤ m₂ * c := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hci.trans hc) hm.le
      linarith
    calc (F.card : ℝ) ≤ (Finset.Icc ⌈m₂ / c - x⌉ ⌊m₂ * c - x⌋).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ m₂ * c - x - (m₂ / c - x) + 1 := card_Icc_ceil_floor_le hab
      _ ≤ 2 * c * m₂ := by
          have : 0 ≤ (m₂ : ℝ) / c := by positivity
          nlinarith
  rw [hsF]
  calc ∑ m₃ ∈ F, f ((x + m₃) / m₂)
      ≤ ∑ m₃ ∈ F, ((∫ y in Set.Ico (m₃ : ℝ) (m₃ + 1), g y) + Λ / m₂) := Finset.sum_le_sum hterm
    _ = ∑ m₃ ∈ F, (∫ y in Set.Ico (m₃ : ℝ) (m₃ + 1), g y) + F.card * (Λ / m₂) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ m₂ * (∫ u, f u) + 2 * c * m₂ * (Λ / m₂) := by
        have h1 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ Λ / m₂)
        refine (add_le_add hunion h1).trans (le_of_eq ?_)
        rw [hgint]
    _ = m₂ * (∫ u, f u) + 2 * c * Λ := by field_simp


/-- **Sums of affine images for large ranges.** For $c \ge 1$, natural $M \ge 1$ and
$M_1, M_2, M_3 \le M$, the integral of the squared sums of affine images of $f$ is at most
$400 M^5 \int f \cdot (M \int f + c\Lambda)$, with $\Lambda = 2\pi^2 (|A_1| + |A_3|)
T^{\theta} T^2 S$. -/
public theorem affineIntegral_le_large (h : AffineHyp c θ A T S f) (hc : 1 ≤ c) {M : ℕ}
    (hM : 1 ≤ M) {M₁ M₂ M₃ : ℕ} (h₁ : M₁ ≤ M) (h₂ : M₂ ≤ M) (h₃ : M₃ ≤ M) :
    affineIntegral f M₁ M₂ M₃ ≤ 400 * (M : ℝ) ^ 5 * (∫ u, f u) *
      (M * (∫ u, f u) + c * (2 * π ^ 2 * (|A 1| + |A 3|) * T ^ θ * T ^ 2 * S)) := by
  have hT : 0 < T := by linarith [h.one_le]
  set Λ := 2 * π ^ 2 * (|A 1| + |A 3|) * T ^ θ * T ^ 2 * S with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have := h.sup_nonneg
    have := Real.rpow_pos_of_pos hT θ
    positivity
  set I₁ := (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|) with hI₁
  set I₂ := Finset.Ioc M₂ (2 * M₂) with hI₂
  set I₃ := Finset.Icc (-(M₃ : ℤ)) M₃ with hI₃
  have hI := h.integral_nonneg
  have hc0 : 0 ≤ c := by linarith
  set B₀ := 2 * M₂ * (∫ u, f u) + 2 * c * Λ with hB₀
  have hB₀0 : 0 ≤ B₀ := by positivity
  have hc2 : (I₂.card : ℝ) = M₂ := by
    rw [hI₂, Nat.card_Ioc]
    push_cast [show 2 * M₂ - M₂ = M₂ by omega]
    rfl
  set Smax := (I₁.card : ℝ) * M₂ * B₀ with hSmax
  have hSmax0 : 0 ≤ Smax := by positivity
  have hm₁ : ∀ m₁ ∈ I₁, m₁ ≠ 0 ∧ (M₁ : ℝ) + 1 ≤ |(m₁ : ℝ)| := by
    intro m₁ hm
    have := (Finset.mem_filter.mp hm).2
    refine ⟨by rintro rfl; simp at this; omega, ?_⟩
    have : (M₁ : ℤ) + 1 ≤ |m₁| := by omega
    exact_mod_cast this
  have hm₂ : ∀ m₂ ∈ I₂, 1 ≤ m₂ ∧ (m₂ : ℝ) ≤ 2 * M₂ := by
    intro m₂ hm
    rw [Finset.mem_Ioc] at hm
    exact ⟨by omega, by exact_mod_cast hm.2⟩
  -- pointwise bound by Riemann sums
  have hpt : ∀ u, affineSum f M₁ M₂ M₃ u ≤ Smax := by
    intro u
    unfold affineSum
    calc ∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃, f ((m₁ * u + m₃) / m₂)
        ≤ ∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, B₀ := by
          refine Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ hm => ?_
          have := h.sum_le_riemann hc (m₁ * u) (hm₂ m₂ hm).1 I₃
          have h2 : (m₂ : ℝ) * (∫ u, f u) ≤ 2 * M₂ * (∫ u, f u) :=
            mul_le_mul_of_nonneg_right (hm₂ m₂ hm).2 hI
          rw [hB₀]
          linarith
      _ = Smax := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hc2, hSmax]
          ring
  have hint3 : ∀ m₁ ∈ I₁, ∀ m₂ ∈ I₂, ∀ m₃ ∈ I₃,
      Integrable fun u : ℝ => f ((m₁ * u + m₃) / m₂) := fun m₁ h1 m₂ h2 m₃ _ =>
    integrable_comp_affine h.integrable (hm₁ m₁ h1).1 (by have := (hm₂ m₂ h2).1; omega)
  have hsumint : Integrable (affineSum f M₁ M₂ M₃) := by
    unfold affineSum
    exact integrable_finsetSum _ fun m₁ h1 => integrable_finsetSum _ fun m₂ h2 =>
      integrable_finsetSum _ fun m₃ h3 => hint3 m₁ h1 m₂ h2 m₃ h3
  have hintS : ∫ u, affineSum f M₁ M₂ M₃ u ≤
      (I₁.card : ℝ) * I₂.card * I₃.card * (2 * M₂ / (M₁ + 1)) * ∫ u, f u := by
    have e : ∫ u, affineSum f M₁ M₂ M₃ u =
        ∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃, (m₂ : ℝ) / |(m₁ : ℝ)| * ∫ u, f u := by
      unfold affineSum
      rw [integral_finsetSum _ fun m₁ h1 => integrable_finsetSum _
        fun m₂ h2 => integrable_finsetSum _ fun m₃ h3 => hint3 m₁ h1 m₂ h2 m₃ h3]
      refine Finset.sum_congr rfl fun m₁ h1 => ?_
      rw [integral_finsetSum _ fun m₂ h2 => integrable_finsetSum _ fun m₃ h3 =>
        hint3 m₁ h1 m₂ h2 m₃ h3]
      refine Finset.sum_congr rfl fun m₂ h2 => ?_
      rw [integral_finsetSum _ fun m₃ h3 => hint3 m₁ h1 m₂ h2 m₃ h3]
      refine Finset.sum_congr rfl fun m₃ _ => ?_
      exact integral_comp_affine f (hm₁ m₁ h1).1 (by have := (hm₂ m₂ h2).1; omega)
    rw [e]
    have hb : ∀ m₁ ∈ I₁, ∀ m₂ ∈ I₂, (m₂ : ℝ) / |(m₁ : ℝ)| * ∫ u, f u ≤
        2 * M₂ / (M₁ + 1) * ∫ u, f u := by
      intro m₁ h1 m₂ h2
      refine mul_le_mul_of_nonneg_right ?_ hI
      have := (hm₁ m₁ h1).2
      have := (hm₂ m₂ h2).2
      gcongr
    calc ∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃, (m₂ : ℝ) / |(m₁ : ℝ)| * ∫ u, f u
        ≤ ∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃, 2 * M₂ / (M₁ + 1) * ∫ u, f u :=
          Finset.sum_le_sum fun m₁ h1 => Finset.sum_le_sum fun m₂ h2 =>
            Finset.sum_le_sum fun m₃ _ => hb m₁ h1 m₂ h2
      _ = (I₁.card : ℝ) * I₂.card * I₃.card * (2 * M₂ / (M₁ + 1)) * ∫ u, f u := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  have hJ : affineIntegral f M₁ M₂ M₃ ≤ Smax * ∫ u, affineSum f M₁ M₂ M₃ u := by
    rw [affineIntegral_eq, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun u => sq_nonneg _)
      (hsumint.const_mul _) (Eventually.of_forall fun u => ?_)
    have h0 := affineSum_nonneg h.nonneg M₁ M₂ M₃ u
    change affineSum f M₁ M₂ M₃ u ^ 2 ≤ Smax * affineSum f M₁ M₂ M₃ u
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hpt u) h0
  -- numerics
  have hc1 : (I₁.card : ℝ) ≤ 4 * (M₁ + 1) := by
    have := card_dyadicShell_le M₁
    linarith
  have hc3 : (I₃.card : ℝ) ≤ 3 * M := by
    rw [hI₃, card_Icc_int_le]
    have : (M₃ : ℝ) ≤ M := by exact_mod_cast h₃
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hM1 : (M₁ : ℝ) + 1 ≤ 2 * M := by
    have : (M₁ : ℝ) ≤ M := by exact_mod_cast h₁
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hM2 : (M₂ : ℝ) ≤ M := by exact_mod_cast h₂
  have hpos : (0 : ℝ) < M₁ + 1 := by positivity
  have hI1 : (I₁.card : ℝ) ^ 2 / (M₁ + 1) ≤ 32 * M := by
    rw [div_le_iff₀ hpos]
    have h0 : (0 : ℝ) ≤ I₁.card := Nat.cast_nonneg _
    nlinarith
  calc affineIntegral f M₁ M₂ M₃ ≤ Smax * ∫ u, affineSum f M₁ M₂ M₃ u := hJ
    _ ≤ Smax * ((I₁.card : ℝ) * I₂.card * I₃.card * (2 * M₂ / (M₁ + 1)) * ∫ u, f u) :=
        mul_le_mul_of_nonneg_left hintS hSmax0
    _ = 2 * ((I₁.card : ℝ) ^ 2 / (M₁ + 1)) * (M₂ : ℝ) ^ 3 * I₃.card * B₀ * ∫ u, f u := by
        rw [hSmax, hc2]
        field_simp
    _ ≤ 2 * (32 * M) * (M : ℝ) ^ 3 * (3 * M) * B₀ * ∫ u, f u := by
        gcongr
    _ ≤ 400 * (M : ℝ) ^ 5 * (∫ u, f u) * (M * (∫ u, f u) + c * Λ) := by
        rw [hB₀]
        have hB : 2 * M₂ * (∫ u, f u) + 2 * c * Λ ≤ 2 * (M * (∫ u, f u) + c * Λ) := by
          nlinarith
        have h5 : (0 : ℝ) ≤ (M : ℝ) ^ 5 * ∫ u, f u := by positivity
        nlinarith

end AffineHyp

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
