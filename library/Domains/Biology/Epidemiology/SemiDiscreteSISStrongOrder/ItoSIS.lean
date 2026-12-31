/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.ItoCompact

/-!
# Itô's formula for an SIS solution

`ito_sis`: for a solution `I` of the stochastic SIS equation driven by `B` (`BM`, `Params`) and `f`
twice continuously differentiable on `(0, K)`, Itô's formula holds for `f(I)` if the integrand
`f'(I) σ(K - I)I` has a progressive version of finite energy and, for `0 < c ≤ K / 3` and
`2K / 3 ≤ d < K`, its truncations
`f'(projIcc c d x) σ(K - x)x` are at most a constant times `1 + |f'(x) σ(K - x)x|` in absolute
value, uniformly in `c` and `d`. The compact intervals of `ito_on_compact` increase to `(0, K)`,
and the Itô integrals converge by the isometry.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B I : ℝ≥0 → Ω → ℝ} {K β b γ σ I₀ : ℝ}

omit [IsProbabilityMeasure P] in
/-- A Borel function of a progressive process is progressive. -/
theorem isProgressive_comp {X : ℝ≥0 → Ω → ℝ} (hX : IsProgressive F X) {φ : ℝ → ℝ}
    (hφ : Measurable φ) : IsProgressive F fun u ω ↦ φ (X u ω) :=
  fun i ↦ hφ.comp (hX i)

/-- **Itô's formula for an SIS solution.** Let `I` solve the SIS equation driven by `B` as in `BM`,
with parameters as in `Params`, and let `f` have derivatives `f1` and `f2` on `(0, K)`, with `f2`
continuous there. Let `H` be a progressive process of finite energy on `(0, t]` that almost surely
equals `f1(I) σ(K - I)I` at all times, and suppose that, for some `L ≥ 0`,
`|f1(projIcc c d x) σ(K - x)x| ≤ L (1 + |f1(x) σ(K - x)x|)` for `0 < c ≤ K / 3`,
`2K / 3 ≤ d < K` and `x ∈ (0, K)`. Then almost surely `f(I_t) - f(I₀)` is the time integral of
`f1(I) a(I) + f2(I) σ²(K - I)²I² / 2`, where `a = sisDrift`, plus the Itô integral of `H`. -/
theorem ito_sis (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) {f f1 f2 : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo 0 K, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x ∈ Set.Ioo 0 K, HasDerivAt f1 (f2 x) x) (hf2 : ContinuousOn f2 (Set.Ioo 0 K))
    {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H)
    (hHeq : ∀ᵐ ω ∂P, ∀ u, H u ω = f1 (I u ω) * sisDiff K σ (I u ω)) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ c d (hcd : c ≤ d) x, 0 < c → c ≤ K / 3 → 2 * K / 3 ≤ d → d < K → x ∈ Set.Ioo 0 K →
      |f1 (Set.projIcc c d hcd x) * sisDiff K σ x| ≤ L * (1 + |f1 x * sisDiff K σ x|)) (t : ℝ≥0)
    (hHE : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, f (I t ω) - f I₀ =
      (∫ s in (0 : ℝ)..t, (f1 (I s.toNNReal ω) * sisDrift K β b γ (I s.toNNReal ω) +
        1 / 2 * f2 (I s.toNNReal ω) * sisDiff K σ (I s.toNNReal ω) ^ 2)) +
      itoIntegral P F B H t ω := by
  have hK := hp.K_pos
  have hpre := hB.brownian.toIsPreBrownianReal
  set c : ℕ → ℝ := fun m ↦ K / (m + 3) with hc
  set d : ℕ → ℝ := fun m ↦ K - K / (m + 3) with hd
  have hm3 (m : ℕ) : (3 : ℝ) ≤ m + 3 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hc0 (m : ℕ) : 0 < c m := div_pos hK (by linarith [hm3 m])
  have hc3 (m : ℕ) : c m ≤ K / 3 := div_le_div_of_nonneg_left hK.le (by norm_num) (hm3 m)
  have hdK (m : ℕ) : d m < K := by
    have := hc0 m
    simp only [hc, hd] at this ⊢
    linarith
  have hd3 (m : ℕ) : 2 * K / 3 ≤ d m := by
    have := hc3 m
    simp only [hc, hd] at this ⊢
    linarith
  have hcd (m : ℕ) : c m ≤ d m := by linarith [hc3 m, hd3 m]
  have hsub (m : ℕ) : Set.Icc (c m) (d m) ⊆ Set.Ioo 0 K := fun x hx ↦
    ⟨(hc0 m).trans_le hx.1, hx.2.trans_lt (hdK m)⟩
  have hclim : Tendsto c atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat K).comp (tendsto_add_atTop_nat 3)
    refine h.congr fun m ↦ ?_
    simp [hc]
  -- the truncated integrands
  set Y : ℕ → ℝ≥0 → Ω → ℝ := fun m u ω ↦
    f1 (Set.projIcc (c m) (d m) (hcd m) (I u ω)) * diffC K σ (I u ω) with hY
  have hf1c (m : ℕ) : ContinuousOn f1 (Set.Icc (c m) (d m)) := fun x hx ↦
    (hf1 x (hsub m hx)).continuousAt.continuousWithinAt
  have hYφ (m : ℕ) : Continuous fun x ↦ f1 (Set.projIcc (c m) (d m) (hcd m) x) * diffC K σ x :=
    ((hf1c m).domRestrict.comp continuous_projIcc).mul (continuous_diffC K σ)
  have hYp (m : ℕ) : IsProgressive F (Y m) :=
    isProgressive_of_continuous (adapted_comp hI.adapted (hYφ m))
      fun ω ↦ (hYφ m).comp (hI.continuous ω)
  obtain ⟨Cb, hCb0, hCb⟩ := exists_abs_diffC_le hK.le σ
  have hYE (m : ℕ) : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖Y m u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
    obtain ⟨L1, hL1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf1c m)
    refine energy_ne_top_of_bounded (C := L1 * Cb) (fun u ω ↦ ?_) t
    have h1 := hL1 _ (Set.projIcc (c m) (d m) (hcd m) (I u ω)).2
    rw [hY, abs_mul]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using h1) (hCb _) (abs_nonneg _)
      ((norm_nonneg _).trans h1)
  -- eventually the path stays in the `m`-th interval
  have hev : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ∀ s ≤ t, I s ω ∈ Set.Icc (c m) (d m) := by
    filter_upwards [hI.mem_Ioo] with ω hω
    have hcomp : IsCompact (Set.Icc 0 t) := isCompact_Icc
    have hne : (Set.Icc 0 t).Nonempty := ⟨0, le_rfl, bot_le⟩
    obtain ⟨s1, -, hs1⟩ := hcomp.exists_isMinOn hne (hI.continuous ω).continuousOn
    obtain ⟨s2, -, hs2⟩ := hcomp.exists_isMaxOn hne (hI.continuous ω).continuousOn
    have hpos : 0 < min (I s1 ω) (K - I s2 ω) :=
      lt_min (hω s1).1 (sub_pos.2 (hω s2).2)
    filter_upwards [hclim.eventually (gt_mem_nhds hpos)] with m hm s hs
    have hs' : s ∈ Set.Icc 0 t := ⟨bot_le, hs⟩
    have h1 : I s1 ω ≤ I s ω := hs1 hs'
    have h2 : I s ω ≤ I s2 ω := hs2 hs'
    have h3 := hm.trans_le (min_le_left _ _)
    have h4 := hm.trans_le (min_le_right _ _)
    refine ⟨h3.le.trans h1, ?_⟩
    simp only [hc, hd] at h4 ⊢
    linarith
  -- the Itô integrals of the truncated integrands converge
  have hconv := tendsto_energy_sub_of_dominated (P := P) (Y := Y) (H := H) (t := t) (L := L)
    (fun m ↦ ProbabilityTheory.IsProgressive.measurable_toNNReal (hYp m))
    (ProbabilityTheory.IsProgressive.measurable_toNNReal hH) hL0
    (by
      filter_upwards [hI.mem_Ioo, hHeq] with ω hω hHω m u
      rw [hHω u]
      simp only [hY, diffC_of_mem ⟨(hω u).1.le, (hω u).2.le⟩]
      exact hL _ _ (hcd m) _ (hc0 m) (hc3 m) (hd3 m) (hdK m) (hω u)) hHE
    (by
      filter_upwards [hI.mem_Ioo, hHeq, hev] with ω hω hHω hevω u hu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hevω] with m hm
      rw [hHω u]
      simp only [hY, diffC_of_mem ⟨(hω u).1.le, (hω u).2.le⟩,
        Set.projIcc_of_mem (hcd m) (hm u hu.2)])
  have hiso (m : ℕ) := itoIntegral_isometry_sub_of_isPreBrownianReal hpre hB.adapted hB.indep
    (hYp m) hH t (hYE m) hHE
  simp_rw [← fun m ↦ (hiso m).2] at hconv
  have hL2 : Tendsto (fun m ↦ eLpNorm (itoIntegral P F B (Y m) t - itoIntegral P F B H t) 2 P)
      atTop (𝓝 0) := by
    have h := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp hconv
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
    refine h.congr fun m ↦ ((eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
      ENNReal.ofNat_ne_top (hiso m).1.aestronglyMeasurable).trans ?_).symm
    simp only [Function.comp_apply, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  obtain ⟨ms, hms, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL2).exists_seq_tendsto_ae
  have hform : ∀ᵐ ω ∂P, ∀ m, (∀ s ≤ t, I s ω ∈ Set.Icc (c m) (d m)) → f (I t ω) - f (I 0 ω) =
      (∫ s in (0 : ℝ)..t, (f1 (I s.toNNReal ω) * sisDrift K β b γ (I s.toNNReal ω) +
        1 / 2 * f2 (I s.toNNReal ω) * diffC K σ (I s.toNNReal ω) ^ 2)) +
      itoIntegral P F B (Y m) t ω :=
    ae_all_iff.2 fun m ↦ ito_on_compact hB hp hI (hcd m) (fun x hx ↦ hf x (hsub m hx))
      (fun x hx ↦ hf1 x (hsub m hx)) (hf2.mono (hsub m)) t
  filter_upwards [hform, hev, hae, hI.mem_Ioo, hI.init] with ω h1 h2 h3 h4 h5
  have hintegral : ∫ s in (0 : ℝ)..t, (f1 (I s.toNNReal ω) * sisDrift K β b γ (I s.toNNReal ω) +
      1 / 2 * f2 (I s.toNNReal ω) * diffC K σ (I s.toNNReal ω) ^ 2) =
      ∫ s in (0 : ℝ)..t, (f1 (I s.toNNReal ω) * sisDrift K β b γ (I s.toNNReal ω) +
      1 / 2 * f2 (I s.toNNReal ω) * sisDiff K σ (I s.toNNReal ω) ^ 2) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [diffC_of_mem ⟨(h4 s.toNNReal).1.le, (h4 s.toNNReal).2.le⟩]
  have h7 : Tendsto (fun j ↦ itoIntegral P F B (Y (ms j)) t ω) atTop
      (𝓝 (f (I t ω) - f (I 0 ω) -
        ∫ s in (0 : ℝ)..t, (f1 (I s.toNNReal ω) * sisDrift K β b γ (I s.toNNReal ω) +
          1 / 2 * f2 (I s.toNNReal ω) * diffC K σ (I s.toNNReal ω) ^ 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hms.tendsto_atTop.eventually h2] with j hj
    linarith [h1 (ms j) hj]
  have h8 := tendsto_nhds_unique h3 h7
  rw [← hintegral, h8, h5]
  ring

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
