/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.State
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First variation of the treatment cost

Compare the perturbed state with the original state by an exponential barrier.
The exact cost identity then bounds the error in the switching integral by a
constant times the square of the variation parameter.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Set Filter Function Topology
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

variable {d : ℕ} {Ω : Set (E d)} {D u₀ : E d → ℝ} {d₀ T ρ M Γ U ε : ℝ}
    {u v Φ R S : ℝ → E d → ℝ}

private def mix (R S : ℝ → E d → ℝ) (ε : ℝ) (t : ℝ) (r : E d) :=
  (1 - ε) * R t r + ε * S t r

private lemma mix_admissible (hΩ : IsSmoothBoundedDomain Ω)
    (hr : IsAdmissibleDose Ω T M Γ R) (hs : IsAdmissibleDose Ω T M Γ S) (he : ε ∈ Ioc 0 1) :
    IsAdmissibleDose Ω T M Γ (mix R S ε) := by
  exact convex_setOf_isAdmissibleDose hΩ.isBounded.measure_lt_top.ne T M Γ hr hs
    (sub_nonneg.mpr he.2) he.1.le (sub_add_cancel _ _)

private lemma mix_difference (hr : IsAdmissibleDose Ω T M Γ R)
    (hs : IsAdmissibleDose Ω T M Γ S) (he : ε ∈ Ioc 0 1) :
    ∀ᵐ p ∂cylinder Ω T, |mix R S ε p.1 p.2 - R p.1 p.2| ≤ M * ε := by
  filter_upwards [(dose_iff.mp hr).2.1, (dose_iff.mp hs).2.1] with p h1 h2
  rw [show mix R S ε p.1 p.2 - R p.1 p.2 = (S p.1 p.2 - R p.1 p.2) * ε by unfold mix; ring,
    abs_mul, abs_of_pos he.1]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr
    ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩) he.1.le

private lemma state_change (h : Treatment Ω D d₀ ρ u₀ T M Γ U)
    (hr : IsAdmissibleDose Ω T M Γ R) (hs : IsAdmissibleDose Ω T M Γ S)
    (hu : IsFisherKPPWeakSolution Ω D (fun t r => ρ - R t r) u₀ T u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc 0 1, ∀ v,
      IsFisherKPPWeakSolution Ω D (fun t r => ρ - mix R S ε t r) u₀ T v →
      ∀ᵐ p ∂cylinder Ω T, |v p.1 p.2 - u p.1 p.2| ≤ C * ε := by
  obtain ⟨A, hA, hdif⟩ := diffusion_exists h.diffusion
  let B := (ρ + M) * (1 + U + U)
  let L := M * U * (U + 1)
  have hρ := h.rate
  have hM := h.cap
  have hU := h.bound
  have hB : 0 ≤ B := by unfold B; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨L * Real.exp ((B + 1) * T), by positivity, fun ε he v hv => ?_⟩
  have hε := mix_admissible h.domain hr hs he
  have hu' := h.difference hA hr hε hu hv
  have hm := mul_nonneg hL he.1.le
  have ht := hu'.absolute h.domain h.dim h.time h.diffusion.memLp_top hA hdif hB hm
    EventuallyEq.rfl
  have hq : ∀ᵐ p ∂cylinder Ω T, |secantRate ρ (mix R S ε) u v p.1 p.2 * (v p.1 p.2 - u p.1 p.2)
      + (mix R S ε p.1 p.2 - R p.1 p.2) * u p.1 p.2 * (u p.1 p.2 - 1)| ≤
      B * |v p.1 p.2 - u p.1 p.2| + L * ε := by
    filter_upwards [(h.secant hr hε hu hv).2, mix_difference hr hs he, h.bounded _ _ hr hu]
      with p hp h1 h2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h2.1]
    refine add_le_add (mul_le_mul_of_nonneg_right hp (abs_nonneg _)) ?_
    have hh : |u p.1 p.2 - 1| ≤ U + 1 := abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have h3 := mul_le_mul h1 h2.2 h2.1 (mul_nonneg hM.le he.1.le)
    refine (mul_le_mul h3 hh (abs_nonneg _) (mul_nonneg (mul_nonneg hM.le he.1.le) hU)).trans ?_
    unfold L; exact le_of_eq (by ring)
  have hmem := (fisher_mem hv).aestronglyMeasurable.sub (fisher_mem hu).aestronglyMeasurable
  refine ae_cylinder (u := v - u) (p := fun x => |x| ≤ _) (continuous_abs.measurable
    measurableSet_Iic) hmem ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
  filter_upwards [ht hq t (Ioo_subset_Icc_self ht')] with r hr'
  exact hr'.trans_eq (by ring)

private lemma rate_change (h : Treatment Ω D d₀ ρ u₀ T M Γ U)
    (hr : IsAdmissibleDose Ω T M Γ R) (hs : IsAdmissibleDose Ω T M Γ S)
    (hu : IsFisherKPPWeakSolution Ω D (fun t r => ρ - R t r) u₀ T u)
    (he : ε ∈ Ioc 0 1)
    {C : ℝ} (hc : ∀ᵐ p ∂cylinder Ω T, |v p.1 p.2 - u p.1 p.2| ≤ C * ε) :
    ∀ᵐ p ∂cylinder Ω T,
      |secantRate ρ (mix R S ε) u v p.1 p.2 - secantRate ρ R u u p.1 p.2| ≤
        ((ρ + M) * C + M * (1 + U + U)) * ε := by
  have hm := mix_admissible h.domain hr hs he
  have hρ := h.rate
  have hM := h.cap
  have hU := h.bound
  filter_upwards [(dose_rate h.domain h.rate hm).2, mix_difference hr hs he,
    h.bounded _ _ hr hu, hc] with p hb hm' h1 h2
  have hh : |1 - u p.1 p.2 - u p.1 p.2| ≤ 1 + U + U := by
    exact abs_le.mpr ⟨by linarith [h1.2], by linarith [h1.1]⟩
  rw [show secantRate ρ (mix R S ε) u v p.1 p.2 - secantRate ρ R u u p.1 p.2 =
    -(ρ - mix R S ε p.1 p.2) * (v p.1 p.2 - u p.1 p.2) +
    (mix R S ε p.1 p.2 - R p.1 p.2) * -(1 - u p.1 p.2 - u p.1 p.2) by unfold secantRate; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_mul, abs_neg]
  refine (add_le_add (mul_le_mul hb h2 (abs_nonneg _) (by positivity))
    (mul_le_mul hm' hh (abs_nonneg _) (mul_nonneg hM.le he.1.le))).trans ?_
  exact le_of_eq (by ring)

private lemma remainder (h : Treatment Ω D d₀ ρ u₀ T M Γ U)
    (hr : IsAdmissibleDose Ω T M Γ R) (hs : IsAdmissibleDose Ω T M Γ S)
    (hu : IsFisherKPPWeakSolution Ω D (fun t r => ρ - R t r) u₀ T u)
    (hp : MemLp (uncurry Φ) ⊤ (cylinder Ω T)) (hΦ : Backward Ω D T (secantRate ρ R u u) Φ)
    (hg : MemLp (uncurry (switchingFunction Φ u)) ⊤ (cylinder Ω T)) :
    ∃ K : ℝ, ∀ ε ∈ Ioc 0 1, ∀ v,
      IsFisherKPPWeakSolution Ω D (fun t r => ρ - mix R S ε t r) u₀ T v →
      tumourBurden Ω T v - tumourBurden Ω T u ≤ ε *
        ((∫ p, S p.1 p.2 * switchingFunction Φ u p.1 p.2 ∂cylinder Ω T) -
          (∫ p, R p.1 p.2 * switchingFunction Φ u p.1 p.2 ∂cylinder Ω T) + K * ε) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr h.domain.isBounded.measure_lt_top.ne
  obtain ⟨C, hc, H⟩ := state_change h hr hs hu
  let L := (ρ + M) * C + M * (1 + U + U)
  let P := lpNorm (uncurry Φ) ⊤ (cylinder Ω T)
  have hP : 0 ≤ P := lpNorm_nonneg
  have hρ := h.rate
  have hM := h.cap
  have hU := h.bound
  have hL : 0 ≤ L := by unfold L; positivity
  let μ := cylinder Ω T
  let g := switchingFunction Φ u
  refine ⟨P * L * C * μ.real univ, fun ε he v hv => ?_⟩
  have hm := mix_admissible h.domain hr hs he
  have h1 := H ε he v hv
  have h2 := rate_change h hr hs hu he h1
  have hε := he.1
  let q := fun p : ℝ × E d => Φ p.1 p.2 *
    (secantRate ρ (mix R S ε) u v p.1 p.2 - secantRate ρ R u u p.1 p.2) *
    (v p.1 p.2 - u p.1 p.2)
  have hq : MemLp q ⊤ μ := (hp.mul (r := ⊤) ((h.secant hr hm hu hv).1.sub
    (h.secant hr hr hu hu).1)).mul (r := ⊤) ((h.mem hm hv).sub (h.mem hr hu))
  have hb : ∀ᵐ p ∂μ, ‖q p‖ ≤ (P * (L * ε)) * (C * ε) := by
    filter_upwards [h1, h2, ae_le_lpNorm_exponent_top hp] with p hv' hr' hp'
    unfold q
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hp' hr' (abs_nonneg _) hP) hv' (abs_nonneg _)
      (by positivity)
  have hle := (le_abs_self _).trans (norm_integral_le_of_norm_le_const hb)
  let r := fun p : ℝ × E d => R p.1 p.2 * g p.1 p.2
  let s := fun p : ℝ × E d => S p.1 p.2 * g p.1 p.2
  have hi : Integrable r μ := ((dose_iff.mp hr).1.mul (r := ⊤) hg).integrable le_top
  have hi' : Integrable s μ := ((dose_iff.mp hs).1.mul (r := ⊤) hg).integrable le_top
  have hj : Integrable (fun p => ε * (s p - r p)) μ := (hi'.sub hi).const_mul ε
  have hcost : tumourBurden Ω T v - tumourBurden Ω T u = ∫ p, ε * (s p - r p) + q p ∂μ := by
    refine (h.cost hr hm hu hv (h.secant hr hr hu hu).1 hΦ).trans (integral_congr_ae ?_)
    filter_upwards with p
    unfold s r g q mix
    ring
  rw [hcost, integral_add hj (hq.integrable le_top), integral_const_mul, integral_sub hi' hi]
  refine (add_le_add le_rfl hle).trans ?_
  change ε * ((∫ p, s p ∂μ) - ∫ p, r p ∂μ) + _ ≤
    ε * ((∫ p, s p ∂μ) - (∫ p, r p ∂μ) + P * L * C * μ.real univ * ε)
  exact le_of_eq (by ring)

private lemma error_nonneg {c K : ℝ} (h : ∀ ε ∈ Ioc 0 1, 0 ≤ ε * (c + K * ε)) : 0 ≤ c := by
  have ht : Tendsto (fun ε => c + K * ε) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h0.const_mul K).const_add c
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with ε hε hlt
  exact nonneg_of_mul_nonneg_right (h ε ⟨hε, le_of_lt hlt⟩) hε

private lemma adjoint_iff :
    IsAdjointState Ω D ρ R u T Φ ↔ Backward Ω D T (secantRate ρ R u u) Φ := by
  simp only [IsAdjointState, Backward, secantRate, two_mul, ← sub_sub, Pi.zero_def]

/-- Every admissible state in a treatment problem has an adjoint that is nonnegative
and bounded almost everywhere on the treatment cylinder. -/
public theorem Treatment.adjoint (h : Treatment Ω D d₀ ρ u₀ T M Γ U)
    (hr : IsAdmissibleDose Ω T M Γ R)
    (hu : IsFisherKPPWeakSolution Ω D (fun t r => ρ - R t r) u₀ T u) :
    ∃ Φ, IsAdjointState Ω D ρ R u T Φ ∧ 0 ≤ᵐ[cylinder Ω T] uncurry Φ ∧
      ∃ C : ℝ, ∀ᵐ p ∂cylinder Ω T, |Φ p.1 p.2| ≤ C := by
  obtain ⟨A, hA, hdif⟩ := diffusion_exists h.diffusion
  obtain ⟨ha, hb⟩ := h.secant hr hr hu hu
  obtain ⟨Φ, hp⟩ := exists_backward h.domain h.dim h.time h.diffusion.memLp_top hA hdif ha
  have hB := mul_nonneg (add_pos h.rate h.cap).le
    (add_nonneg (add_nonneg zero_le_one h.bound) h.bound)
  obtain ⟨-, -, H⟩ := hp.bounds h.domain h.dim h.time h.diffusion.memLp_top hA hdif ha hB hb
  exact ⟨Φ, adjoint_iff.mpr hp, H.mono fun _ h => h.1, _, H.mono fun _ h => h.2⟩

/-- At an optimal dose in a treatment problem, every adjoint gives an essentially
bounded switching function. The optimal dose minimizes its integral pairing with
that switching function among all admissible doses. -/
public theorem Treatment.necessary (h : Treatment Ω D d₀ ρ u₀ T M Γ U)
    (ho : IsOptimalDose Ω D ρ u₀ T M Γ R u) (hΦ : IsAdjointState Ω D ρ R u T Φ) :
    MemLp (uncurry (switchingFunction Φ u)) ⊤ (cylinder Ω T) ∧
    ∀ S, IsAdmissibleDose Ω T M Γ S →
      (∫ p, R p.1 p.2 * switchingFunction Φ u p.1 p.2 ∂cylinder Ω T) ≤
        ∫ p, S p.1 p.2 * switchingFunction Φ u p.1 p.2 ∂cylinder Ω T := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr h.domain.isBounded.measure_lt_top.ne
  obtain ⟨hr, hu, hmin⟩ := ho
  obtain ⟨A, hA, hdif⟩ := diffusion_exists h.diffusion
  obtain ⟨ha, hb⟩ := h.secant hr hr hu hu
  have hB := mul_nonneg (add_pos h.rate h.cap).le
    (add_nonneg (add_nonneg zero_le_one h.bound) h.bound)
  have hΦ' := adjoint_iff.mp hΦ
  obtain ⟨-, hm, H⟩ := hΦ'.bounds h.domain h.dim h.time h.diffusion.memLp_top hA hdif ha hB hb
  have hp : MemLp (uncurry Φ) ⊤ (cylinder Ω T) := memLp_top_of_bound hm.aestronglyMeasurable _
    (H.mono fun _ ht => ht.2)
  have hmu := h.mem hr hu
  have hg : MemLp (uncurry (switchingFunction Φ u)) ⊤ (cylinder Ω T) :=
    (hp.mul (r := ⊤) hmu).mul (r := ⊤) (hmu.sub (memLp_const (1 : ℝ)))
  refine ⟨hg, fun S hs => sub_nonneg.mp ?_⟩
  obtain ⟨K, hk⟩ := remainder h hr hs hu hp hΦ' hg
  apply error_nonneg (K := K)
  intro ε he
  have hε := mix_admissible h.domain hr hs he
  obtain ⟨v, hv⟩ := h.solve _ hε
  exact (sub_nonneg.mpr (hmin _ _ hε hv)).trans (hk ε he v hv)

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution
