/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Inward directions for spatial averaging

Each point of the closed domain has a neighborhood with a common ball of directions pointing
into the open domain. These balls also give uniqueness of differentiation on the closure.
-/

open Filter Metric Set Topology MeasureTheory
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

variable {n : ℕ} {Ω : Set (E n)} {ρ : E n → ℝ}

private lemma decreasing_directions (hΩ : IsSmoothBoundedDomain Ω ρ) {x : E n}
    (hx : x ∈ closure Ω) : ∃ a : E n, ∃ U ∈ 𝓝 (x, a, (0 : ℝ)),
      (∀ p ∈ U, ρ (p.1 + p.2.2 • p.2.1) < 0) ∨
      (∀ p ∈ U, fderiv ℝ ρ (p.1 + p.2.2 • p.2.1) p.2.1 < 0) := by
  have hcl : closure Ω ⊆ {y | ρ y ≤ 0} := by
    apply closure_minimal _ (isClosed_le hΩ.1.continuous continuous_const)
    rw [hΩ.2.1]
    exact fun _ h => le_of_lt h
  let f : E n × E n × ℝ → E n := fun p => p.1 + p.2.2 • p.2.1
  have hf : Continuous f := by unfold f; fun_prop
  rcases (show ρ x ≤ 0 from hcl hx).lt_or_eq with h | h
  · refine ⟨0, {p | ρ (f p) < 0}, ?_, Or.inl fun _ hp => hp⟩
    exact (isOpen_lt (hΩ.1.continuous.comp hf) continuous_const).mem_nhds
      (by simpa [f] using h)
  obtain ⟨b, hb⟩ := ContinuousLinearMap.exists_ne_zero (hΩ.2.2.1 x h)
  have hneg : ∃ a, fderiv ℝ ρ x a < 0 := by
    rcases hb.lt_or_gt with h' | h'
    · exact ⟨b, h'⟩
    · exact ⟨-b, by rw [map_neg]; exact neg_lt_zero.mpr h'⟩
  obtain ⟨a, ha⟩ := hneg
  have hder : Continuous (fun p => fderiv ℝ ρ (f p) p.2.1) :=
    ((hΩ.1.continuous_fderiv (by simp)).comp hf).clm_apply continuous_snd.fst
  refine ⟨a, {p | fderiv ℝ ρ (f p) p.2.1 < 0}, ?_, Or.inr fun _ hp => hp⟩
  exact (isOpen_lt hder continuous_const).mem_nhds (by simpa [f] using ha)

private lemma inward (hΩ : IsSmoothBoundedDomain Ω ρ) {x : E n} (hx : x ∈ closure Ω) :
    ∃ r > 0, ∃ a : E n, ∃ d > 0, ∀ y ∈ closure Ω ∩ closedBall x r,
      ∀ w ∈ closedBall a d, ∀ t ∈ Ioc (0 : ℝ) 1, y + t • w ∈ Ω := by
  obtain ⟨a, U, hU, hsign⟩ := decreasing_directions hΩ hx
  obtain ⟨S, hS, V, hV, hSV⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨W, hW, T, hT, hWT⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hS
  obtain ⟨ε, hε, htball⟩ := nhds_basis_closedBall.mem_iff.mp hT
  have hv : Tendsto (fun w : E n => ε⁻¹ • w) (𝓝 (ε • a)) (𝓝 a) := by
    have hmul : Continuous (fun w : E n => ε⁻¹ • w) := by fun_prop
    simpa [hε.ne'] using hmul.tendsto (ε • a)
  obtain ⟨d, hd, hd'⟩ := nhds_basis_closedBall.mem_iff.mp (hv hW)
  refine ⟨r, hr, ε • a, d, hd, ?_⟩
  intro y hy w hw t ht
  let b := ε⁻¹ • w
  have hu (s : ℝ) (hs : s ∈ Icc 0 ε) : (y, b, s) ∈ U := by
    apply hSV
    refine ⟨hball hy.2, hWT ⟨hd' hw, htball ?_⟩⟩
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2
  have he : (t * ε) • b = t • w := by simp [b, mul_smul, hε.ne']
  have ht' : t * ε ∈ Icc 0 ε :=
    ⟨mul_nonneg ht.1.le hε.le, mul_le_of_le_one_left hε.le ht.2⟩
  rw [hΩ.2.1, mem_ofPred, ← he]
  rcases hsign with h | h
  · exact h _ (hu _ ht')
  have hy' : ρ y ≤ 0 := by
    have hcl : closure Ω ⊆ {q | ρ q ≤ 0} := by
      apply closure_minimal _ (isClosed_le hΩ.1.continuous continuous_const)
      rw [hΩ.2.1]
      exact fun _ hq => le_of_lt hq
    exact hcl hy.1
  have hanti : StrictAntiOn (fun s : ℝ => ρ (y + s • b)) (Icc 0 ε) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · have hf : Continuous (fun s : ℝ => y + s • b) := by fun_prop
      exact (hΩ.1.continuous.comp hf).continuousOn
    intro s hs
    have hline : HasDerivAt (fun s : ℝ => y + s • b) b s := by
      simpa using ((hasDerivAt_id' s).smul_const b).const_add y
    have hdρ := (hΩ.1.differentiable (by simp) (y + s • b)).hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => ρ (y + s • b)) (fderiv ℝ ρ (y + s • b) b) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => y + s • b) s hdρ hline
    rw [hcomp.deriv]
    exact h _ (hu s (interior_subset hs))
  have hlt := hanti (left_mem_Icc.mpr hε.le) ht' (mul_pos ht.1 hε)
  simpa using hlt.trans_le (show ρ (y + (0 : ℝ) • b) ≤ 0 by simpa using hy')

/-- A smooth bounded domain has a unique derivative within its closure at each point of the
closure, whenever that derivative exists. -/
public theorem IsSmoothBoundedDomain.uniqueDiffOn_closure (hΩ : IsSmoothBoundedDomain Ω ρ) :
    UniqueDiffOn ℝ (closure Ω) := by
  intro x hx
  obtain ⟨r, hr, a, d, hd, hc⟩ := inward hΩ hx
  have hsub : closedBall a d ⊆ tangentConeAt ℝ (closure Ω) x := by
    intro w hw
    refine mem_tangentConeAt_of_add_smul_mem (tendsto_id'.mpr (nhdsGT_le_nhdsNE (0 : ℝ))) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact subset_closure (hc x ⟨hx, mem_closedBall_self hr.le⟩ w hw t ⟨ht.1, ht.2.le⟩)
  have htop : Submodule.span ℝ (tangentConeAt ℝ (closure Ω) x) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    exact ⟨a, mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds a hd)
      (hsub.trans Submodule.subset_span))⟩
  rw [uniqueDiffWithinAt_iff, htop]
  exact ⟨by simp, subset_closure hx⟩

/-- The closure of a smooth bounded domain has a finite cover by compact subsets `S i` of
that closure. For each member there is a closed ball of positive radius of directions `w`
for which `x + t • w` belongs to the domain when `x ∈ S i` and `0 < t ≤ 1`. -/
public theorem IsSmoothBoundedDomain.inward_cover (hΩ : IsSmoothBoundedDomain Ω ρ) :
    ∃ (I : Finset (closure Ω)) (S : closure Ω → Set (E n)),
      closure Ω ⊆ ⋃ i ∈ I, S i ∧ ∀ i ∈ I, IsCompact (S i) ∧ S i ⊆ closure Ω ∧
        ∃ a : E n, ∃ d > 0, ∀ x ∈ S i, ∀ w ∈ closedBall a d,
          ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω := by
  choose r hr a d hd hin using fun x : closure Ω => inward hΩ x.property
  have hc := hΩ.2.2.2.1.isCompact_closure
  obtain ⟨I, hI⟩ := hc.elim_finite_subcover (fun x : closure Ω => ball (x : E n) (r x))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr _)⟩)
  refine ⟨I, fun x => closure Ω ∩ closedBall (x : E n) (r x), ?_, fun i _ =>
    ⟨hc.inter_right isClosed_closedBall, inter_subset_left, a i, d i, hd i, hin i⟩⟩
  intro y hy
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (hI hy)
  exact mem_iUnion₂.mpr ⟨i, hi, hy, ball_subset_closedBall h⟩

section Averaging

open scoped Pointwise

private lemma continuous_integral {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {S : Set X} {W : Set Y} (hS : IsCompact S) (hW : IsCompact W) {f : X → Y → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ W)) :
    ContinuousOn (fun x => ∫ w in W, f x w ∂μ) S := by
  obtain ⟨B, hB⟩ := (hS.prod hW).exists_bound_of_continuousOn hf
  apply continuousOn_of_dominated (bound := fun _ => B)
  · intro x hx
    have hc : ContinuousOn (f x) W :=
      hf.comp (s := W) (f := fun w : Y => (x, w)) (by fun_prop) (fun _ hw => ⟨hx, hw⟩)
    exact hc.aestronglyMeasurable hW.measurableSet
  · exact fun x hx => ae_restrict_of_forall_mem hW.measurableSet fun w hw => hB (x, w) ⟨hx, hw⟩
  · exact integrableOn_const hW.measure_lt_top.ne
  · exact ae_restrict_of_forall_mem hW.measurableSet fun w hw =>
      hf.comp (s := S) (f := fun x : X => (x, w)) (by fun_prop) (fun _ hx => ⟨hx, hw⟩)

-- Jensen's inequality for the unnormalized integral over the directions.
private lemma square_integral {W : Set (E n)} (hW : IsCompact W) (hvol : 0 < volume.real W)
    {f : E n → ℝ} (hf : ContinuousOn f W) :
    (∫ w in W, f w) ^ 2 ≤ volume.real W * ∫ w in W, f w ^ 2 := by
  let : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hW.measure_lt_top.ne
  let : NeZero (volume.restrict W) := ⟨by
    intro he
    have h := measureReal_restrict_apply_univ (μ := volume) W
    rw [he] at h
    exact hvol.ne' (by simpa using h.symm)⟩
  have h := (even_two.convexOn_pow (𝕜 := ℝ)).map_average_le (by fun_prop) isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) (hf.integrableOn_compact (μ := volume) hW)
    ((hf.pow 2).integrableOn_compact hW)
  simp only [average_eq, measureReal_restrict_apply_univ, smul_eq_mul] at h
  field_simp at h
  linarith only [h]

private lemma scaled_integral {W : Set (E n)} (x : E n) {r : ℝ} (hr : 0 < r)
    (f : E n → ℝ) :
    (∫ w in W, f (x + r • w)) = (r ^ n)⁻¹ * ∫ y in (x + ·) '' (r • W), f y := by
  rw [(measurePreserving_add_left volume x).setIntegral_image_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding f (r • W)]
  simpa only [E, finrank_euclideanSpace_fin, smul_eq_mul] using
    Measure.setIntegral_comp_smul_of_pos volume (fun y => f (x + y)) W hr

private lemma scaled_mass {S W : Set (E n)} (hS : IsCompact S) (hW : IsCompact W)
    {g : E n → ℝ} (hg : ContinuousOn g (closure Ω)) (hi : IntegrableOn g Ω)
    (hg₀ : ∀ x, 0 ≤ g x) {r : ℝ} (hin : ∀ x ∈ S, ∀ w ∈ W, x + r • w ∈ Ω) :
    (∫ x in S, ∫ w in W, g (x + r • w)) ≤ volume.real W * ∫ y in Ω, g y := by
  have hc : ContinuousOn (fun p : E n × E n => g (p.1 + r • p.2)) (S ×ˢ W) :=
    hg.comp (s := S ×ˢ W) (f := fun p : E n × E n => p.1 + r • p.2) (by fun_prop)
      (fun _ hp => subset_closure (hin _ hp.1 _ hp.2))
  have hint : Integrable (Function.uncurry (fun x w : E n => g (x + r • w)))
      ((volume.restrict S).prod (volume.restrict W)) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (hS.prod hW)
  rw [integral_integral_swap hint, ← smul_eq_mul, ← setIntegral_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => hg₀ _)
    (integrableOn_const hW.measure_lt_top.ne) (ae_restrict_of_forall_mem hW.measurableSet ?_)
  intro w hw
  change (∫ x in S, g (x + r • w)) ≤ ∫ y in Ω, g y
  rw [← (measurePreserving_add_right volume (r • w)).setIntegral_image_emb
    (MeasurableEquiv.addRight _).measurableEmbedding g S]
  apply setIntegral_mono_set hi (ae_of_all _ hg₀)
  exact ae_of_all _ (by rintro _ ⟨x, hx, rfl⟩; exact hin _ hx _ hw)

private lemma scaled_fourth {S W : Set (E n)} (hS : IsCompact S) (hW : IsCompact W)
    (hvol : 0 < volume.real W) {r : ℝ} (hr : 0 < r)
    (hin : ∀ x ∈ S, ∀ w ∈ W, x + r • w ∈ Ω)
    {g : E n → ℝ} (hg : ContinuousOn g (closure Ω)) (hi : IntegrableOn (fun y => g y ^ 2) Ω)
    {f : E n → E n → ℝ} (hf : ContinuousOn (Function.uncurry f) (S ×ˢ W))
    {B : ℝ} (hb : ∀ x ∈ S, ∀ w ∈ W, |f x w| ≤ B * g (x + r • w)) :
    (∫ x in S, (∫ w in W, f x w) ^ 4) ≤
      B ^ 4 * (r ^ n)⁻¹ * volume.real W ^ 3 * (∫ y in Ω, g y ^ 2) ^ 2 := by
  let M := ∫ y in Ω, g y ^ 2
  let H (x : E n) := ∫ w in W, g (x + r • w) ^ 2
  have hm : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hh (x : E n) : 0 ≤ H x := integral_nonneg fun _ => sq_nonneg _
  have hcont : ContinuousOn (fun p : E n × E n => g (p.1 + r • p.2) ^ 2) (S ×ˢ W) :=
    (hg.pow 2).comp (s := S ×ˢ W) (f := fun p : E n × E n => p.1 + r • p.2) (by fun_prop)
      (fun _ hp => subset_closure (hin _ hp.1 _ hp.2))
  have hH : ContinuousOn H S := continuous_integral hS hW
    (f := fun x w => g (x + r • w) ^ 2) hcont
  have hmax (x : E n) (hx : x ∈ S) : H x ≤ (r ^ n)⁻¹ * M := by
    rw [show H x = _ from scaled_integral (W := W) x hr (fun y => g y ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _)
    refine ae_of_all _ ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_smul_set.mp hv
    exact hin x hx w hw
  let A := (volume.real W * B ^ 2) ^ 2 * ((r ^ n)⁻¹ * M)
  have hA : 0 ≤ A := by unfold A; positivity
  have hp (x : E n) (hx : x ∈ S) : (∫ w in W, f x w) ^ 4 ≤ A * H x := by
    have hfx : ContinuousOn (f x) W :=
      hf.comp (s := W) (f := fun w : E n => (x, w)) (by fun_prop) (fun _ hw => ⟨hx, hw⟩)
    have hgx : ContinuousOn (fun w => g (x + r • w) ^ 2) W :=
      hcont.comp (s := W) (f := fun w : E n => (x, w)) (by fun_prop) (fun _ hw => ⟨hx, hw⟩)
    have hsq : (∫ w in W, f x w ^ 2) ≤ B ^ 2 * H x := by
      unfold H
      rw [← integral_const_mul]
      apply setIntegral_mono_on ((hfx.pow 2).integrableOn_compact hW)
        ((continuousOn_const.mul hgx).integrableOn_compact hW) hW.measurableSet
      intro w hw
      simpa only [sq_abs, mul_pow, Pi.pow_apply, Pi.mul_apply] using
        pow_le_pow_left₀ (abs_nonneg _) (hb x hx w hw) 2
    have h₂ := (square_integral hW hvol hfx).trans (mul_le_mul_of_nonneg_left hsq hvol.le)
    calc
      _ = ((∫ w in W, f x w) ^ 2) ^ 2 := by ring
      _ ≤ (volume.real W * (B ^ 2 * H x)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₂ _
      _ = (volume.real W * B ^ 2) ^ 2 * H x * H x := by ring
      _ ≤ A * H x := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hmax x hx) (sq_nonneg _)) (hh x)
  have hint := scaled_mass hS hW (hg.pow 2) hi (fun _ => sq_nonneg _) hin
  calc
    _ ≤ ∫ x in S, A * H x := integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
      ((continuousOn_const.mul hH).integrableOn_compact hS)
      (ae_restrict_of_forall_mem hS.measurableSet hp)
    _ = A * ∫ x in S, H x := integral_const_mul _ _
    _ ≤ A * (volume.real W * M) := mul_le_mul_of_nonneg_left hint hA
    _ = _ := by unfold A M; ring

private lemma fourth_average {S : Set (E n)} (hS : IsCompact S) {s : ℝ} (hs : 0 < s)
    {f : E n → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (S ×ˢ Icc 0 s))
    {B : ℝ} (hb : ∀ t ∈ Ioc 0 s, (∫ x in S, f x t ^ 4) ≤ B) :
    (∫ x in S, (∫ t in Icc 0 s, f x t) ^ 4) ≤ s ^ 4 * B := by
  let T := Icc 0 s
  have hT : IsCompact T := isCompact_Icc
  have ht : volume.real T = s := by simp [T, Real.volume_real_Icc, hs.le]
  let : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.mpr hT.measure_lt_top.ne
  let : NeZero (volume.restrict T) := ⟨by
    intro he
    have h := (measureReal_restrict_apply_univ (μ := volume) T).trans ht
    rw [he] at h
    exact hs.ne' (by simpa using h.symm)⟩
  have hj (x : E n) (hx : x ∈ S) : (∫ t in T, f x t) ^ 4 ≤ s ^ 3 * ∫ t in T, f x t ^ 4 := by
    have hfx : ContinuousOn (f x) T :=
      hf.comp (s := T) (f := fun t : ℝ => (x, t)) (by fun_prop) (fun _ hu => ⟨hx, hu⟩)
    have h := (show Even 4 by decide).convexOn_pow (𝕜 := ℝ) |>.map_average_le (by fun_prop)
      isClosed_univ (ae_of_all _ fun _ => mem_univ _) (hfx.integrableOn_compact (μ := volume) hT)
      ((hfx.pow 4).integrableOn_compact hT)
    simp only [average_eq, measureReal_restrict_apply_univ, ht, smul_eq_mul] at h
    field_simp at h
    linarith only [h]
  have hi : Integrable (Function.uncurry (fun x t => f x t ^ 4))
      ((volume.restrict S).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    exact (hf.pow 4).integrableOn_compact (hS.prod hT)
  have hc := continuous_integral (μ := volume) hS hT (f := fun x t => f x t ^ 4)
    (by simpa only [Pi.pow_def, Function.uncurry_def] using hf.pow 4)
  have ht' : (∫ t in T, ∫ x in S, f x t ^ 4) ≤ s * B := by
    rw [← ht, ← smul_eq_mul, ← setIntegral_const]
    unfold T
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc (f := fun _ => B)]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => by positivity)
      (integrableOn_const measure_Ioc_lt_top.ne) (ae_restrict_of_forall_mem measurableSet_Ioc hb)
  calc
    _ ≤ ∫ x in S, s ^ 3 * ∫ t in T, f x t ^ 4 :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
        ((continuousOn_const.mul hc).integrableOn_compact hS)
        (ae_restrict_of_forall_mem hS.measurableSet hj)
    _ = s ^ 3 * ∫ t in T, ∫ x in S, f x t ^ 4 := by
      rw [integral_const_mul, integral_integral_swap hi]
    _ ≤ s ^ 3 * (s * B) := mul_le_mul_of_nonneg_left ht' (by positivity)
    _ = _ := by ring

private lemma ray_identity {x w : E n} (hx : x ∈ closure Ω) {s : ℝ} (hs : 0 < s)
    (hin : ∀ t ∈ Ioc 0 s, x + t ^ 4 • w ∈ Ω) {u : E n → ℝ}
    {G : E n → E n →L[ℝ] ℝ} (hu : ContinuousOn u (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hd : ∀ y ∈ Ω, HasFDerivAt u (G y) y) :
    u (x + s ^ 4 • w) - u x = ∫ t in Icc 0 s, 4 * t ^ 3 * G (x + t ^ 4 • w) w := by
  let q : ℝ → E n := fun t => x + t ^ 4 • w
  have hq : Continuous q := by unfold q; fun_prop
  have hmaps : MapsTo q (Icc 0 s) (closure Ω) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t; simpa [q] using hx
    exact subset_closure (hin t ⟨h, ht.2⟩)
  have hc : ContinuousOn (fun t : ℝ => 4 * t ^ 3 * G (q t) w) (Icc 0 s) :=
    (show Continuous (fun t : ℝ => 4 * t ^ 3) by fun_prop).continuousOn.mul
      ((hG.comp hq.continuousOn hmaps).clm_apply continuousOn_const)
  have hline (t : ℝ) (ht : t ∈ Ioo 0 s) :
      HasDerivAt (u ∘ q) (4 * t ^ 3 * G (q t) w) t := by
    have hq' : HasDerivAt q ((4 * t ^ 3) • w) t := by
      simpa [q] using (((hasDerivAt_id' t).pow 4).smul_const w).const_add x
    have h := HasFDerivAt.comp_hasDerivAt (f := q) t (hd (q t) (hin t ⟨ht.1, ht.2.le⟩)) hq'
    simpa only [map_smul, smul_eq_mul] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le
    (hu.comp hq.continuousOn hmaps) hline
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.le).mpr
      (hc.integrableOn_compact isCompact_Icc))
  rw [intervalIntegral.integral_of_le hs.le, ← integral_Icc_eq_integral_Ioc] at h
  simpa [q] using h.symm

set_option maxHeartbeats 600000 in
-- Elaborating the two orders of integration over the patch, times, and directions is costly.
/-- On a compact patch `S` of the closed smooth domain in dimension at most three, let a compact
set `W` of positive volume consist of directions of norm at most `R` carrying the patch inside
at all scales in `(0, 1]`. If `u` is continuous on the closure with interior derivative `G`
continuous up to the boundary, the fourth moment on `S` of the error of replacing `|W| u` by
the integral over directions at scale `s⁴`, `0 < s ≤ 1`, is bounded by `s⁴ (4R)⁴ |W|³` times
the square of the integral of `‖G‖²` on the domain. -/
public theorem IsSmoothBoundedDomain.inward_error (hΩ : IsSmoothBoundedDomain Ω ρ) (hn : n ≤ 3)
    {S W : Set (E n)} (hS : IsCompact S) (hsub : S ⊆ closure Ω) (hW : IsCompact W)
    (hvol : 0 < volume.real W) {R : ℝ} (hR : ∀ w ∈ W, ‖w‖ ≤ R)
    (hin : ∀ x ∈ S, ∀ w ∈ W, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω)
    {u : E n → ℝ} {G : E n → E n →L[ℝ] ℝ}
    (hu : ContinuousOn u (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hd : ∀ y ∈ Ω, HasFDerivAt u (G y) y) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (∫ x in S, ((∫ w in W, u (x + s ^ 4 • w)) - volume.real W * u x) ^ 4) ≤
      s ^ 4 * ((4 * R) ^ 4 * volume.real W ^ 3 * (∫ y in Ω, ‖G y‖ ^ 2) ^ 2) := by
  let F (x : E n) (t : ℝ) (w : E n) := 4 * t ^ 3 * G (x + t ^ 4 • w) w
  have hpos (t : ℝ) (ht : t ∈ Ioc 0 s) : t ^ 4 ∈ Ioc (0 : ℝ) 1 :=
    ⟨pow_pos ht.1 _, pow_le_one₀ ht.1.le (ht.2.trans hs.2)⟩
  have hmap (x : E n) (hx : x ∈ S) (t : ℝ) (ht : t ∈ Icc 0 s) (w : E n) (hw : w ∈ W) :
      x + t ^ 4 • w ∈ closure Ω := by
    rcases ht.1.eq_or_lt with h | h
    · subst t; simpa using hsub hx
    exact subset_closure (hin x hx w hw _ (hpos t ⟨h, ht.2⟩))
  have hc : ContinuousOn (fun p : (E n × ℝ) × E n => F p.1.1 p.1.2 p.2)
      ((S ×ˢ Icc 0 s) ×ˢ W) := by
    have hpt : Continuous (fun p : (E n × ℝ) × E n => p.1.1 + p.1.2 ^ 4 • p.2) := by fun_prop
    have hg := hG.comp (s := (S ×ˢ Icc 0 s) ×ˢ W) hpt.continuousOn
      (fun _ hp => hmap _ hp.1.1 _ hp.1.2 _ hp.2)
    have hfac : Continuous (fun p : (E n × ℝ) × E n => 4 * p.1.2 ^ 3) := by fun_prop
    exact hfac.continuousOn.mul (hg.clm_apply continuous_snd.continuousOn)
  have hf : ContinuousOn (fun p : E n × ℝ => ∫ w in W, F p.1 p.2 w) (S ×ˢ Icc 0 s) :=
    continuous_integral (hS.prod isCompact_Icc) hW (f := fun p : E n × ℝ => F p.1 p.2) hc
  have heq (x : E n) (hx : x ∈ S) :
      (∫ w in W, u (x + s ^ 4 • w)) - volume.real W * u x =
        ∫ t in Icc 0 s, ∫ w in W, F x t w := by
    have hc' : ContinuousOn (fun p : ℝ × E n => F x p.1 p.2) (Icc 0 s ×ˢ W) :=
      hc.comp (s := Icc 0 s ×ˢ W) (f := fun p : ℝ × E n => ((x, p.1), p.2)) (by fun_prop)
        (fun _ hp => ⟨⟨hx, hp.1⟩, hp.2⟩)
    have hi : Integrable (Function.uncurry (F x))
        ((volume.restrict (Icc 0 s)).prod (volume.restrict W)) := by
      rw [Measure.prod_restrict]
      exact hc'.integrableOn_compact (isCompact_Icc.prod hW)
    have huc : ContinuousOn (fun w => u (x + s ^ 4 • w)) W :=
      hu.comp (f := fun w => x + s ^ 4 • w) (by fun_prop)
        (fun w hw => hmap x hx s (right_mem_Icc.mpr hs.1.le) w hw)
    rw [integral_integral_swap hi, ← smul_eq_mul, ← setIntegral_const,
      ← integral_sub (huc.integrableOn_compact hW) (integrableOn_const hW.measure_lt_top.ne)]
    exact setIntegral_congr_fun hW.measurableSet fun w hw => ray_identity (hsub hx) hs.1
      (fun t ht => hin x hx w hw _ (hpos t ht)) hu hG hd
  rw [setIntegral_congr_fun hS.measurableSet (fun x hx => congrArg (· ^ 4) (heq x hx))]
  apply fourth_average hS hs.1 (f := fun x t => ∫ w in W, F x t w) hf
  intro t ht
  have hc' : ContinuousOn (fun p : E n × E n => F p.1 t p.2) (S ×ˢ W) :=
    hc.comp (s := S ×ˢ W) (f := fun p : E n × E n => ((p.1, t), p.2)) (by fun_prop)
      (fun _ hp => ⟨⟨hp.1, ht.1.le, ht.2⟩, hp.2⟩)
  have hi := ((hG.norm.pow 2).integrableOn_compact (μ := volume)
    hΩ.2.2.2.1.isCompact_closure).mono_set subset_closure
  have ht₀ := ht.1
  refine (scaled_fourth hS hW hvol (hpos t ht).1 (fun x hx w hw => hin x hx w hw _ (hpos t ht))
    hG.norm hi (f := fun x => F x t) hc' (B := 4 * t ^ 3 * R) ?_).trans ?_
  · intro x _ w hw
    unfold F
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * t ^ 3), ← Real.norm_eq_abs]
    have h := (G (x + t ^ 4 • w)).le_opNorm w
    exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (hR w hw)
      (norm_nonneg _))) (by positivity : 0 ≤ 4 * t ^ 3)).trans_eq (by ring)
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg measureReal_nonneg _)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hp := pow_le_pow_of_le_one ht₀.le (ht.2.trans hs.2) (show 4 * n ≤ 12 by omega)
    rw [pow_mul] at hp
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (4 * R) ^ 4 by positivity)]

private lemma cover_integral {I : Finset (closure Ω)} {S : closure Ω → Set (E n)}
    (hΩ : IsSmoothBoundedDomain Ω ρ) (hcov : closure Ω ⊆ ⋃ i ∈ I, S i)
    (hS : ∀ i ∈ I, IsCompact (S i) ∧ S i ⊆ closure Ω) {u : E n → ℝ}
    (hu : ContinuousOn u (closure Ω)) :
    (∫ x in Ω, u x ^ 4) ≤ ∑ i ∈ I, ∫ x in S i, u x ^ 4 := by
  classical
  let f := fun x => u x ^ 4
  have hcont : ContinuousOn f (closure Ω) := hu.pow 4
  have hi (i) (hi : i ∈ I) : Integrable ((S i).indicator f) volume :=
    ((hcont.mono (hS i hi).2).integrableOn_compact (hS i hi).1).integrable_indicator
      (hS i hi).1.measurableSet
  have ho : IsOpen Ω := by rw [hΩ.2.1]; exact isOpen_lt hΩ.1.continuous continuous_const
  have hle (x : E n) : Ω.indicator f x ≤ ∑ i ∈ I, (S i).indicator f x := by
    have hn (i) (_ : i ∈ I) : 0 ≤ (S i).indicator f x :=
      indicator_nonneg (fun _ _ => by unfold f; positivity) _
    by_cases hx : x ∈ Ω
    · obtain ⟨i, hi', hx'⟩ := mem_iUnion₂.mp (hcov (subset_closure hx))
      rw [indicator_of_mem hx]
      exact (indicator_of_mem hx' f).symm.le.trans (Finset.single_le_sum hn hi')
    rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg hn
  rw [← integral_indicator ho.measurableSet]
  apply (integral_mono_of_nonneg (ae_of_all _ (indicator_nonneg fun _ _ => by positivity))
    (integrable_finsetSum _ hi) (ae_of_all _ hle)).trans
  rw [integral_finsetSum _ hi]
  exact le_of_eq (Finset.sum_congr rfl fun i hi' => integral_indicator (hS i hi').1.measurableSet)

private noncomputable def avgFourth (S W : Set (E n)) (s : ℝ) (u : E n → ℝ) : ℝ :=
  ∫ x in S, (∫ w in W, u (x + s ^ 4 • w)) ^ 4

private lemma compare_average (hΩ : IsSmoothBoundedDomain Ω ρ) (hn : n ≤ 3)
    {S W : Set (E n)} (hS : IsCompact S) (hsub : S ⊆ closure Ω) (hW : IsCompact W)
    (hvol : 0 < volume.real W) {R : ℝ} (hR : ∀ w ∈ W, ‖w‖ ≤ R)
    (hin : ∀ x ∈ S, ∀ w ∈ W, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω)
    {u : E n → ℝ} {G : E n → E n →L[ℝ] ℝ} (hu : ContinuousOn u (closure Ω))
    (hG : ContinuousOn G (closure Ω)) (hd : ∀ y ∈ Ω, HasFDerivAt u (G y) y)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (∫ x in S, u x ^ 4) ≤ 8 / volume.real W ^ 4 * (avgFourth S W s u +
      s ^ 4 * ((4 * R) ^ 4 * volume.real W ^ 3 * (∫ y in Ω, ‖G y‖ ^ 2) ^ 2)) := by
  let V := volume.real W
  let J := fun x => ∫ w in W, u (x + s ^ 4 • w)
  have hc : ContinuousOn J S := by
    apply continuous_integral hS hW (f := fun x w => u (x + s ^ 4 • w))
    exact hu.comp (s := S ×ˢ W) (f := fun p : E n × E n => p.1 + s ^ 4 • p.2) (by fun_prop)
      (fun _ hp => subset_closure (hin _ hp.1 _ hp.2 _
        ⟨pow_pos hs.1 _, pow_le_one₀ hs.1.le hs.2⟩))
  have hi : IntegrableOn (fun x => J x ^ 4) S := (hc.pow 4).integrableOn_compact hS
  have he : IntegrableOn (fun x => (J x - V * u x) ^ 4) S :=
    ((hc.sub (continuousOn_const.mul (hu.mono hsub))).pow 4).integrableOn_compact hS
  have hpt (x : E n) : V ^ 4 * u x ^ 4 ≤ 8 * (J x ^ 4 + (J x - V * u x) ^ 4) := by
    have h := (show Even 4 by decide).add_pow_le (a := J x) (b := -(J x - V * u x))
    norm_num at h
    linarith only [h]
  have h := integral_mono_of_nonneg (μ := volume.restrict S)
    (ae_of_all _ fun x => show 0 ≤ V ^ 4 * u x ^ 4 by positivity)
    ((hi.add he).const_mul 8) (ae_of_all _ hpt)
  change (∫ x in S, V ^ 4 * u x ^ 4) ≤ ∫ x in S, 8 * (J x ^ 4 + (J x - V * u x) ^ 4) at h
  rw [integral_const_mul, integral_const_mul, integral_add hi he] at h
  have herr := hΩ.inward_error hn hS hsub hW hvol hR hin hu hG hd hs
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hvol 4), mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl herr) (by norm_num))

private lemma patch_estimate (hΩ : IsSmoothBoundedDomain Ω ρ) (hn : n ≤ 3)
    {S : Set (E n)} (hS : IsCompact S) (hsub : S ⊆ closure Ω) {a : E n} {d : ℝ} (hd : 0 < d)
    (hin : ∀ x ∈ S, ∀ w ∈ closedBall a d, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω) :
    ∃ C > 0, ∀ {u : E n → ℝ} {G : E n → E n →L[ℝ] ℝ}, ContinuousOn u (closure Ω) →
      ContinuousOn G (closure Ω) → (∀ y ∈ Ω, HasFDerivAt u (G y) y) →
      (∫ x in S, u x ^ 4) ≤ C * ((∫ x in Ω, u x ^ 2) ^ 2 + (∫ x in Ω, ‖G x‖ ^ 2) ^ 2) := by
  let W := closedBall a d
  have hW : IsCompact W := isCompact_closedBall a d
  have hv : 0 < volume.real W := ENNReal.toReal_pos (measure_closedBall_pos volume a hd).ne'
    hW.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hW.exists_bound_of_continuousOn (continuousOn_id (s := W))
  refine ⟨8 / volume.real W ^ 4 * (volume.real W ^ 3 + (4 * R) ^ 4 * volume.real W ^ 3),
    by positivity, ?_⟩
  intro u G hu hG hder
  have h := compare_average hΩ hn hS hsub hW hv hR hin hu hG hder
    (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩)
  have h1 (x) (hx : x ∈ S) (w) (hw : w ∈ W) := hin x hx w hw 1 ⟨one_pos, le_rfl⟩
  have hc : ContinuousOn (fun p : E n × E n => u (p.1 + (1 : ℝ) • p.2)) (S ×ˢ W) :=
    hu.comp (s := S ×ˢ W) (f := fun p : E n × E n => p.1 + (1 : ℝ) • p.2) (by fun_prop)
      (fun _ hp => subset_closure (h1 _ hp.1 _ hp.2))
  have hi := ((hu.norm.pow 2).integrableOn_compact (μ := volume)
    hΩ.2.2.2.1.isCompact_closure).mono_set subset_closure
  have hj : avgFourth S W 1 u ≤ volume.real W ^ 3 * (∫ x in Ω, u x ^ 2) ^ 2 := by
    simpa only [avgFourth, one_pow, inv_one, one_mul, Real.norm_eq_abs, sq_abs] using
      scaled_fourth hS hW hv one_pos h1 hu.norm hi (f := fun x w => u (x + (1 : ℝ) • w)) hc
        (B := 1) (fun _ _ _ _ => by simp [Real.norm_eq_abs])
  apply h.trans
  rw [mul_assoc (8 / _), one_pow, one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hj, show 0 ≤ volume.real W ^ 3 * (∫ y in Ω, ‖G y‖ ^ 2) ^ 2 by positivity,
    show 0 ≤ (4 * R) ^ 4 * volume.real W ^ 3 * (∫ y in Ω, u y ^ 2) ^ 2 by positivity]

/-- On a smooth bounded domain of dimension at most three, the fourth moment of a continuous
function on the closure with interior derivative continuous up to the boundary is at most a
domain constant times the sum of the squares of the second moments of the function and the
operator norm of its derivative. All moments are unnormalized volume integrals on the domain. -/
public theorem IsSmoothBoundedDomain.fourth_estimate (hΩ : IsSmoothBoundedDomain Ω ρ) (hn : n ≤ 3) :
    ∃ C > 0, ∀ {u : E n → ℝ} {G : E n → E n →L[ℝ] ℝ}, ContinuousOn u (closure Ω) →
      ContinuousOn G (closure Ω) → (∀ y ∈ Ω, HasFDerivAt u (G y) y) →
      (∫ x in Ω, u x ^ 4) ≤ C * ((∫ x in Ω, u x ^ 2) ^ 2 + (∫ x in Ω, ‖G x‖ ^ 2) ^ 2) := by
  classical
  obtain ⟨I, S, hcov, hS⟩ := hΩ.inward_cover
  choose! a d hd hin using fun i hi => (hS i hi).2.2
  choose! C hC hbound using fun i hi => patch_estimate hΩ hn (hS i hi).1 (hS i hi).2.1
    (hd i hi) (hin i hi)
  refine ⟨1 + ∑ i ∈ I, C i, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i hi => (hC i hi).le), ?_⟩
  intro u G hu hG hd
  apply (cover_integral hΩ hcov (fun i hi => ⟨(hS i hi).1, (hS i hi).2.1⟩) hu).trans
  rw [add_mul, one_mul, Finset.sum_mul]
  exact (Finset.sum_le_sum fun i hi => hbound i hi hu hG hd).trans
    (le_add_of_nonneg_left (by positivity))

private lemma avgFourth_tendsto {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    (hΩ : IsSmoothBoundedDomain Ω ρ) {S W : Set (E n)} (hS : IsCompact S) (hW : IsCompact W)
    (hvol : 0 < volume.real W) {s : ℝ} (hs : 0 < s)
    (hin : ∀ x ∈ S, ∀ w ∈ W, x + s ^ 4 • w ∈ Ω) {u : ι → E n → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (closure Ω)) {M : ℝ}
    (hm : ∀ i, (∫ x in Ω, u i x ^ 2) ≤ M)
    (ht : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun i => ∫ x in K, u i x) l (𝓝 0)) :
    Tendsto (fun i => avgFourth S W s (u i)) l (𝓝 0) := by
  let r := s ^ 4
  have hr : 0 < r := pow_pos hs _
  let K := fun x : E n => (x + ·) '' (r • W)
  have hK (x) : IsCompact (K x) := (hW.smul r).image (continuous_const.add continuous_id)
  have hsub (x) (hx : x ∈ S) : K x ⊆ Ω := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨w', hw', rfl⟩ := mem_smul_set.mp hw
    exact hin x hx w' hw'
  have hc (i : ι) : ContinuousOn (fun x => ∫ w in W, u i (x + r • w)) S := by
    apply continuous_integral hS hW (f := fun x w => u i (x + r • w))
    exact (hu i).comp (s := S ×ˢ W) (f := fun p : E n × E n => p.1 + r • p.2) (by fun_prop)
      (fun _ hp => subset_closure (hin _ hp.1 _ hp.2))
  have hb (i : ι) (x : E n) (hx : x ∈ S) :
      (∫ w in W, u i (x + r • w)) ^ 2 ≤ volume.real W * ((r ^ n)⁻¹ * M) := by
    have hc' : ContinuousOn (fun w => u i (x + r • w)) W :=
      (hu i).comp (f := fun w => x + r • w) (by fun_prop)
        (fun w hw => subset_closure (hin x hx w hw))
    have hi : IntegrableOn (fun y => u i y ^ 2) Ω :=
      (((hu i).pow 2).integrableOn_compact hΩ.2.2.2.1.isCompact_closure).mono_set subset_closure
    apply (square_integral hW hvol hc').trans
    apply mul_le_mul_of_nonneg_left _ hvol.le
    rw [scaled_integral (W := W) x hr (fun y => u i y ^ 2)]
    exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ (hsub x hx))).trans (hm i)) (by positivity)
  have ht' (x : E n) (hx : x ∈ S) : Tendsto (fun i => (∫ w in W, u i (x + r • w)) ^ 4) l
      (𝓝 (0 : ℝ)) := by
    simpa only [scaled_integral (W := W) x hr, K, mul_zero, zero_pow (by decide : 4 ≠ 0)] using
      ((ht (K x) (hsub x hx) (hK x)).const_mul ((r ^ n)⁻¹)).pow 4
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict S)
    (F := fun i x => (∫ w in W, u i (x + r • w)) ^ 4) (f := fun _ => (0 : ℝ))
    (fun _ => (volume.real W * ((r ^ n)⁻¹ * M)) ^ 2)
    (Eventually.of_forall fun i => ((hc i).pow 4).aestronglyMeasurable hS.measurableSet)
    (Eventually.of_forall fun i => ae_restrict_of_forall_mem hS.measurableSet fun x hx => by
      rw [Real.norm_of_nonneg (by positivity), show 4 = 2 * 2 by rfl, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (hb i x hx) 2)
    (integrableOn_const hS.measure_lt_top.ne) (ae_restrict_of_forall_mem hS.measurableSet ht')
  simpa only [integral_zero, avgFourth, r] using h

private lemma patch_tendsto {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    (hΩ : IsSmoothBoundedDomain Ω ρ) (hn : n ≤ 3) {S : Set (E n)} (hS : IsCompact S)
    (hsub : S ⊆ closure Ω) {a : E n} {d : ℝ} (hd : 0 < d)
    (hin : ∀ x ∈ S, ∀ w ∈ closedBall a d, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω)
    {u : ι → E n → ℝ} {G : ι → E n → E n →L[ℝ] ℝ} (hu : ∀ i, ContinuousOn (u i) (closure Ω))
    (hG : ∀ i, ContinuousOn (G i) (closure Ω)) (hder : ∀ i y, y ∈ Ω → HasFDerivAt (u i) (G i y) y)
    {M : ℝ} (hm : ∀ i, (∫ x in Ω, u i x ^ 2) ≤ M) (hg : ∀ i, (∫ x in Ω, ‖G i x‖ ^ 2) ≤ M)
    (ht : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun i => ∫ x in K, u i x) l (𝓝 0)) :
    Tendsto (fun i => ∫ x in S, u i x ^ 4) l (𝓝 0) := by
  let W := closedBall a d
  have hW : IsCompact W := isCompact_closedBall a d
  have hv : 0 < volume.real W := ENNReal.toReal_pos (measure_closedBall_pos volume a hd).ne'
    hW.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hW.exists_bound_of_continuousOn (continuousOn_id (s := W))
  let A := 8 / volume.real W ^ 4
  let B := (4 * R) ^ 4 * volume.real W ^ 3
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hl : Tendsto (fun s : ℝ => A * (0 + s ^ 4 * (B * M ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => A * (0 + s ^ 4 * (B * M ^ 2))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
    hb.trans_le (integral_nonneg fun _ => by positivity), ?_⟩
  intro b hb
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨s, hs, hsb⟩ := (hsmall.and (hl.eventually (gt_mem_nhds hb))).exists
  have hmean := avgFourth_tendsto hΩ hS hW hv hs.1
    (fun x hx w hw => hin x hx w hw _ ⟨pow_pos hs.1 _, pow_le_one₀ hs.1.le hs.2.le⟩) hu hm ht
  filter_upwards [((hmean.add_const (s ^ 4 * (B * M ^ 2))).const_mul A).eventually
    (gt_mem_nhds hsb)] with i hi
  apply lt_of_le_of_lt _ hi
  apply (compare_average hΩ hn hS hsub hW hv hR hin (hu i) (hG i) (hder i)
    ⟨hs.1, hs.2.le⟩).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _)
      (hg i) 2) hB) (by positivity))) hA

/-- On a smooth bounded domain of dimension at most three, let real functions be continuous on
the closure with interior derivatives continuous up to the boundary. If both second moments are
uniformly bounded and the integrals of the functions over every compact subset of the domain
tend to zero along a countably generated filter, their fourth moments tend to zero too. -/
public theorem IsSmoothBoundedDomain.fourth_tendsto {ι : Type} {l : Filter ι}
    [l.IsCountablyGenerated]
    (hΩ : IsSmoothBoundedDomain Ω ρ) (hn : n ≤ 3) {u : ι → E n → ℝ} {G : ι → E n → E n →L[ℝ] ℝ}
    (hu : ∀ i, ContinuousOn (u i) (closure Ω)) (hG : ∀ i, ContinuousOn (G i) (closure Ω))
    (hder : ∀ i y, y ∈ Ω → HasFDerivAt (u i) (G i y) y) {M : ℝ}
    (hm : ∀ i, (∫ x in Ω, u i x ^ 2) ≤ M) (hg : ∀ i, (∫ x in Ω, ‖G i x‖ ^ 2) ≤ M)
    (ht : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun i => ∫ x in K, u i x) l (𝓝 0)) :
    Tendsto (fun i => ∫ x in Ω, u i x ^ 4) l (𝓝 0) := by
  obtain ⟨I, S, hcov, hS⟩ := hΩ.inward_cover
  have hp (j) (hj : j ∈ I) : Tendsto (fun i => ∫ x in S j, u i x ^ 4) l (𝓝 0) := by
    obtain ⟨hc, hs, a, d, hd, h⟩ := hS j hj
    exact patch_tendsto hΩ hn hc hs hd h hu hG hder hm hg ht
  have hsum : Tendsto (fun i => ∑ j ∈ I, ∫ x in S j, u i x ^ 4) l (𝓝 0) := by
    simpa using tendsto_finsetSum I hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun i => integral_nonneg fun _ => by positivity) ?_
  exact fun i => cover_integral hΩ hcov (fun j hj => ⟨(hS j hj).1, (hS j hj).2.1⟩) (hu i)

end Averaging

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
