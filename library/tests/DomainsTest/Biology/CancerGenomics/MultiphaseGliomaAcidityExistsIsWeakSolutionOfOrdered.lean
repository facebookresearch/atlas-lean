/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MultiphaseGliomaAcidityExistsIsWeakSolutionOfOrdered
public import DomainsTest.Biology.CancerGenomics.MultiphaseGliomaAcidity

/-!
# Tests for the existence of weak solutions with ordered drag

`WantedExt.Biology.CancerGenomics.MultiphaseGliomaAcidityWanted.exists_isWeakSolution_of_ordered`
is applied on the interval `(-1, 1)` with strictly ordered drag coefficients
`K_cm = 1 < K_cn = 2 < K_mn = 3` and a strong acidity pressure (`χ = h_max = 100`), with acid
production by glioma cells and with initial data that jump across the origin; and with equal drag
coefficients `K_cn = K_cm` on a general domain. Two corollaries for the first solution read off the
balance of the total glioma mass and the attainment of the discontinuous datum.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.MultiphaseGliomaAcidityExistsIsWeakSolutionOfOrdered

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn IsTestFunctionOn)
open Domains.Biology.CancerGenomics.MultiphaseGliomaAcidity
open WantedExt.Biology.CancerGenomics.MultiphaseGliomaAcidityWanted
open DomainsTest.Biology.CancerGenomics.MultiphaseGliomaAcidity
  (unitBall_lipschitzDomain totalFluxAdmissible_zero isWeakPartialDerivOn_const)

/-- Strictly ordered drag coefficients `1 < 2 < 3` and a strong acidity pressure. -/
noncomputable def strictDrag : Params where
  Kcm := 1
  Kcn := 2
  Kmn := 3
  αc := 1
  αm := 1
  θ := 1
  hmax := 100
  χ := 100
  Dh := 1
  Kcm_pos := one_pos
  Kcn_pos := two_pos
  Kmn_pos := three_pos
  αc_pos := one_pos
  αm_pos := one_pos
  θ_pos := one_pos
  hmax_pos := by norm_num
  χ_pos := by norm_num
  Dh_pos := one_pos

theorem strictDrag_ordered : strictDrag.Ordered := by
  constructor
  · change (1 : ℝ) ≤ 2
    norm_num
  · change (2 : ℝ) ≤ 3
    norm_num

theorem strictDrag_eps : strictDrag.epsC = 1 ∧ strictDrag.epsM = 2 := by
  constructor <;> simp only [Params.epsC, Params.epsM, strictDrag] <;> norm_num

/-- With `ε_c = 1`, `ε_m = 2` and unit pressure parameters,
`q₁(y) = 4 (2 - y)(12 - 4 y²) - y² (2 + y)²` and
`q₂(y) = 4 (1 + y)² (12 - 8 y - 4 (1 - y)²) - (2 y + 3 (1 - y²))²`. -/
theorem strictDrag_positivity : strictDrag.PositivityConditions := by
  obtain ⟨h1, h2⟩ := strictDrag_eps
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · simp only [Params.posPoly1, h1, h2]
    simp only [strictDrag]
    obtain ⟨hy0, hy1⟩ := hy
    have hq : y ^ 2 ≤ 1 := by nlinarith
    have ha : 32 ≤ 4 * (2 - y) * (12 - 4 * y ^ 2) := by nlinarith
    have hb : y ^ 2 * (2 + y) ^ 2 ≤ 9 := by
      have : (2 + y) ^ 2 ≤ 9 := by nlinarith
      nlinarith [sq_nonneg y, sq_nonneg (2 + y)]
    nlinarith
  · simp only [Params.posPoly2, h1, h2]
    simp only [strictDrag]
    obtain ⟨hy0, hy1⟩ := hy
    have hs : 0 ≤ 2 * y + 3 * (1 - y ^ 2) := by nlinarith
    have hs' : 2 * y + 3 * (1 - y ^ 2) ≤ 10 / 3 := by nlinarith [sq_nonneg (y - 1 / 3)]
    have hb : (2 * y + 3 * (1 - y ^ 2)) ^ 2 ≤ 100 / 9 := by nlinarith
    have ha : 16 ≤ 4 * (1 + y) ^ 2 * (12 - 8 * y - 4 * (1 - y) ^ 2) := by
      have h3 : 4 ≤ 12 - 8 * y - 4 * (1 - y) ^ 2 := by nlinarith
      nlinarith [sq_nonneg y]
    nlinarith

/-- Decay of cells and tissue, with protons produced by glioma cells: `f_c = -u_c`, `f_m = -u_m`
and `f_h = u_c - h`. -/
theorem reactionHypotheses_production :
    ReactionHypotheses (fun v => -v.1) (fun v => -v.2.1) (fun v => v.1 - v.2.2) where
  lipschitz_c := ⟨1, LipschitzWith.prod_fst.neg.lipschitzOnWith⟩
  lipschitz_m := ⟨1 * 1, (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).neg.lipschitzOnWith⟩
  lipschitz_h := ⟨1 + 1 * 1, (LipschitzWith.prod_fst.sub
    (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd)).lipschitzOnWith⟩
  fc_nonneg := fun _ _ h => by simp [h]
  fm_nonneg := fun _ _ h => by simp [h]
  add_nonpos := fun v hv _ => by have := hv.1; have := hv.2.1; linarith
  fh_nonneg := fun v hv h => by have := hv.1; simp only [h]; linarith

/-- Glioma cells fill the right half of the interval completely and are absent on the left. -/
noncomputable def jumpC (x : E 1) : ℝ := {x : E 1 | 0 < x 0}.indicator (fun _ => 1) x

/-- Tissue has density `1 / 2` on the left half and is absent on the right half. -/
noncomputable def jumpM (x : E 1) : ℝ := {x : E 1 | 0 < x 0}ᶜ.indicator (fun _ => 1 / 2) x

theorem jump_isInitialDatum :
    IsInitialDatum (Metric.ball (0 : E 1) 1) jumpC jumpM (fun x => |x 0|) := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 1) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hc : Continuous fun x : E 1 => x 0 := by fun_prop
  have hm : MeasurableSet {x : E 1 | 0 < x 0} := measurableSet_lt measurable_const hc.measurable
  refine ⟨(memLp_top_const (1 : ℝ)).indicator hm.nullMeasurableSet,
    (memLp_top_const (1 / 2 : ℝ)).indicator
      hm.compl.nullMeasurableSet,
    ?_, ae_of_all _ fun x => ?_⟩
  · refine MemLp.of_bound hc.abs.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have h1 : ‖x‖ < 1 := by simpa using hx
    have h2 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    simp only [Real.norm_eq_abs, abs_abs] at h2 ⊢
    linarith
  · by_cases hx : 0 < x 0
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [jumpC, jumpM, hx]
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [jumpC, jumpM, hx]
      norm_num

/-- **Strictly ordered drag.** The theorem applies with `1 < 2 < 3`, `χ = h_max = 100`, acid
production and discontinuous initial data on the boundary of the state set. -/
theorem exists_solution_strictDrag :
    ∃ (uc um h : ℝ → E 1 → ℝ) (Duc Dum Dh : ℝ → Fin 1 → E 1 → ℝ),
      IsDualWeakSolution strictDrag (Metric.ball (0 : E 1) 1) (fun v => -v.1) (fun v => -v.2.1)
        (fun v => v.1 - v.2.2) (fun _ _ _ => 0) jumpC jumpM (fun x => |x 0|)
        uc um h Duc Dum Dh :=
  exists_isWeakSolution_of_ordered strictDrag strictDrag_ordered strictDrag_positivity
    Metric.isOpen_ball ((convex_ball (0 : E 1) 1).isConnected (Metric.nonempty_ball.2 one_pos))
    Metric.isBounded_ball unitBall_lipschitzDomain.2.2.2 reactionHypotheses_production
    (totalFluxAdmissible_zero _) jump_isInitialDatum

/-- **Equal drag of glioma cells.** For `K_cn = K_cm ≤ K_mn` the theorem gives a global weak
solution in the sense of `IsWeakSolution`. -/
example {N : ℕ} (p : Params) (hmn : p.Kcm ≤ p.Kmn) (hcn : p.Kcn = p.Kcm)
    (hpos : p.PositivityConditions) {Ω : Set (E N)} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hΩL : ∀ x ∈ frontier Ω, ∃ r > 0, ∃ e : E N, ‖e‖ = 1 ∧ ∃ (L : NNReal) (γ : E N → ℝ),
      LipschitzWith L γ ∧
        Ω ∩ Metric.ball x r = {y ∈ Metric.ball x r | inner ℝ y e < γ (y - inner ℝ y e • e)})
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : TotalFluxAdmissible Ω J)
    {uc0 um0 h0 : E N → ℝ} (hdata : IsInitialDatum Ω uc0 um0 h0) :
    ∃ (uc um h : ℝ → E N → ℝ) (Duc Dum Dh : ℝ → Fin N → E N → ℝ),
      IsWeakSolution p Ω fc fm fh J uc0 um0 h0 uc um h Duc Dum Dh := by
  obtain ⟨uc, um, h, Duc, Dum, Dh, hs⟩ := exists_isWeakSolution_of_ordered p
    ⟨hcn.ge, hcn.le.trans hmn⟩ hpos hΩo hΩc hΩb hΩL hf hJ hdata
  exact ⟨uc, um, h, Duc, Dum, Dh, hs.1⟩

/-- **Balance of the total glioma mass.** Testing the first equation with the constant `1` removes
the flux: with `f_c = -u_c` the total mass `∫ u_c(t)` solves `m' = -m`, `m(0) = ∫ u_c0` weakly. -/
example : ∃ (uc um h : ℝ → E 1 → ℝ) (Duc Dum Dh : ℝ → Fin 1 → E 1 → ℝ),
    IsDualWeakSolution strictDrag (Metric.ball (0 : E 1) 1) (fun v => -v.1) (fun v => -v.2.1)
        (fun v => v.1 - v.2.2) (fun _ _ _ => 0) jumpC jumpM (fun x => |x 0|)
        uc um h Duc Dum Dh ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      -(∫ t in Ioi (0 : ℝ), deriv ψ t * ∫ x in Metric.ball (0 : E 1) 1, uc t x) -
          ψ 0 * ∫ x in Metric.ball (0 : E 1) 1, jumpC x =
        ∫ t in Ioi (0 : ℝ), ψ t * ∫ x in Metric.ball (0 : E 1) 1, -uc t x := by
  obtain ⟨uc, um, h, Duc, Dum, Dh, hs⟩ := exists_solution_strictDrag
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 1) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine ⟨uc, um, h, Duc, Dum, Dh, hs, fun ψ hψ hc => ?_⟩
  have hw := (hs.1.2.2.2 (fun _ => 1) (fun _ _ => 0) (memLp_const 1)
    (fun i => ⟨memLp_const 0, isWeakPartialDerivOn_const _ i 1⟩) ψ hψ hc).1
  simpa using hw

/-- **Attainment of the discontinuous datum.** The PDE solution of `exists_solution_strictDrag`
stays in the closed state set and attains all three initial data (`jumpC`, `jumpM`, `|x₀|`) in
`L²` as `t → 0⁺` outside a null set of times. -/
example : ∃ (uc um h : ℝ → E 1 → ℝ) (Duc Dum Dh : ℝ → Fin 1 → E 1 → ℝ),
    IsDualWeakSolution strictDrag (Metric.ball (0 : E 1) 1) (fun v => -v.1) (fun v => -v.2.1)
        (fun v => v.1 - v.2.2) (fun _ _ _ => 0) jumpC jumpM (fun x => |x 0|)
        uc um h Duc Dum Dh ∧
    (∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Metric.ball (0 : E 1) 1))),
      0 ≤ uc q.1 q.2 ∧ 0 ≤ um q.1 q.2 ∧ uc q.1 q.2 + um q.1 q.2 ≤ 1 ∧ 0 ≤ h q.1 q.2) ∧
    Tendsto (fun t => ∫ x in Metric.ball (0 : E 1) 1, (uc t x - jumpC x) ^ 2)
      (ae (volume.restrict (Ioi (0 : ℝ))) ⊓ 𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => ∫ x in Metric.ball (0 : E 1) 1, (um t x - jumpM x) ^ 2)
      (ae (volume.restrict (Ioi (0 : ℝ))) ⊓ 𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => ∫ x in Metric.ball (0 : E 1) 1, (h t x - |x 0|) ^ 2)
      (ae (volume.restrict (Ioi (0 : ℝ))) ⊓ 𝓝[>] 0) (𝓝 0) := by
  obtain ⟨uc, um, h, Duc, Dum, Dh, hs⟩ := exists_solution_strictDrag
  exact ⟨uc, um, h, Duc, Dum, Dh, hs, hs.1.1, by simpa using (hs.2 0).2,
    by simpa using (hs.2 1).2, by simpa using (hs.2 2).2⟩

end DomainsTest.Biology.CancerGenomics.MultiphaseGliomaAcidityExistsIsWeakSolutionOfOrdered

end
