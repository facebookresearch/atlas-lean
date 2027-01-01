/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.State
public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.Compactness
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of an optimal dose

We extract a weak limit of controls and solve the state equation at that control.
In the cost difference formula the secant coefficient removes the error term. The
corresponding adjoints have a strongly convergent subsequence, which suffices to
identify the limiting cost without passing the nonlinear state equation to the limit.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Set Filter Function Topology ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

variable {d : ℕ} {Ω : Set (E d)} {D u₀ : E d → ℝ} {d₀ T ρ M Γ U B : ℝ}

private lemma weak_strong {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {x z : ℕ → X} {a b : X} {C : ℝ} (hx : ∀ n, ‖x n‖ ≤ C)
    (h : ∀ w, Tendsto (fun n => ⟪x n, w⟫) atTop (𝓝 ⟪a, w⟫))
    (hz : Tendsto z atTop (𝓝 b)) : Tendsto (fun n => ⟪x n - a, z n⟫) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ⟪x n - a, b⟫) atTop (𝓝 0) := by
    simpa only [inner_sub_left, sub_self] using (h b).sub_const ⟪a, b⟫
  have h2 : Tendsto (fun n => ⟪x n - a, z n - b⟫) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add (hx n) le_rfl)) (norm_nonneg _))) ?_
    simpa only [sub_self, norm_zero, mul_zero] using ((hz.sub_const b).norm.const_mul (C + ‖a‖))
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using h2.add h1

private lemma closed_box {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {x : ℕ → Lp ℝ 2 μ} {a : Lp ℝ 2 μ}
    (h : ∀ w, Tendsto (fun n => ⟪x n, w⟫) atTop (𝓝 ⟪a, w⟫))
    (hb : ∀ n, ∀ᵐ r ∂μ, 0 ≤ x n r ∧ x n r ≤ M) (hi : ∀ n, ∫ r, x n r ∂μ = Γ) :
    (∀ᵐ r ∂μ, 0 ≤ a r ∧ a r ≤ M) ∧ (∫ r, a r ∂μ) = Γ := by
  have hs (s : Set α) (hm : MeasurableSet s) :
      Tendsto (fun n => ∫ r in s, x n r ∂μ) atTop (𝓝 (∫ r in s, a r ∂μ)) := by
    have hl := h (indicatorConstLp 2 hm (measure_ne_top μ s) (1 : ℝ))
    simp_rw [real_inner_comm (indicatorConstLp _ _ _ _), L2.inner_indicatorConstLp_one] at hl
    exact hl
  have hm := (Lp.memLp a).integrable one_le_two
  have hn : 0 ≤ᵐ[μ] a := by
    apply ae_nonneg_of_forall_setIntegral_nonneg hm
    intro s hsm _
    refine ge_of_tendsto (hs s hsm) (Eventually.of_forall fun n => integral_nonneg_of_ae ?_)
    exact ae_restrict_of_ae ((hb n).mono fun _ hr => hr.1)
  have hu : ∀ᵐ r ∂μ, a r ≤ M := by
    refine ae_le_of_forall_setIntegral_le hm (integrable_const M) ?_
    intro s hsm _
    refine le_of_tendsto (hs s hsm) (Eventually.of_forall fun n => ?_)
    exact integral_mono_ae ((Lp.memLp (x n)).integrable one_le_two).integrableOn
      (integrable_const _) (ae_restrict_of_ae ((hb n).mono fun _ hr => hr.2))
  have hl := hs univ MeasurableSet.univ
  simp only [setIntegral_univ, hi] at hl
  exact ⟨hn.and hu, tendsto_nhds_unique hl tendsto_const_nhds⟩

private lemma dose_subsequence (hΩ : IsSmoothBoundedDomain Ω) (R : ℕ → ℝ → E d → ℝ)
    (hR : ∀ n, IsAdmissibleDose Ω T M Γ (R n)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ S, IsAdmissibleDose Ω T M Γ S ∧
      ∀ k : ℕ → ℕ, StrictMono k → ∀ (z : ℕ → Lp ℝ 2 (cylinder Ω T)) w,
      Tendsto z atTop (𝓝 w) → Tendsto (fun n => ∫ p,
        (R (m (k n)) p.1 p.2 - S p.1 p.2) * z n p ∂cylinder Ω T) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let μ := cylinder Ω T
  have hm (n) : MemLp (uncurry (R n)) 2 μ := (dose_iff.mp (hR n)).1.mono_exponent le_top
  let x := fun n => (hm n).toLp _
  have hb (n) : ∀ᵐ p ∂μ, 0 ≤ x n p ∧ x n p ≤ M := by
    filter_upwards [(dose_iff.mp (hR n)).2.1, (hm n).coeFn_toLp] with p hp hp'
    unfold x
    rw [hp']; exact hp
  have hi (n) : (∫ p, x n p ∂μ) = Γ :=
    (integral_congr_ae (hm n).coeFn_toLp).trans (dose_iff.mp (hR n)).2.2
  have hn (n) : ‖x n‖ ≤ ‖Lp.const 2 μ M‖ := norm_of_bound (by
    filter_upwards [hb n] with p hp
    rw [abs_of_nonneg hp.1]; exact hp.2)
  obtain ⟨m, hmono, a, hw⟩ := weak_extraction (X := ↥(Lp ℝ 2 μ)) (v := x) hn
  obtain ⟨ha, ha'⟩ := closed_box (x := x ∘ m) (a := a) hw (fun n => hb (m n)) (fun n => hi (m n))
  have hat : MemLp a ⊤ μ := memLp_top_of_bound (Lp.aestronglyMeasurable a) M
    (ha.mono fun _ hp => (abs_of_nonneg hp.1).le.trans hp.2)
  refine ⟨m, hmono, fun t r => a (t, r), dose_iff.mpr ⟨hat, ha, ha'⟩, fun k hk z b hz => ?_⟩
  have h := weak_strong (X := ↥(Lp ℝ 2 μ)) (x := fun n => x (m (k n))) (a := a)
    (z := z) (b := b) (fun n => hn _) (fun w => (hw w).comp hk.tendsto_atTop) hz
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (x (m (k n))) a, (hm (m (k n))).coeFn_toLp] with p he hp
  change x (m (k n)) p = R (m (k n)) p.1 p.2 at hp
  simp only [RCLike.inner_apply, conj_trivial, he, Pi.sub_apply, hp, mul_comm]

private lemma backward_subsequence (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : IsAdmissibleDiffusivity Ω D d₀) (hB : 0 ≤ B) (a : ℕ → ℝ → E d → ℝ)
    (ha : ∀ n, MemLp (uncurry (a n)) ⊤ (cylinder Ω T))
    (hb : ∀ n, ∀ᵐ p ∂cylinder Ω T, |a n p.1 p.2| ≤ B) :
    ∃ (Φ : ℕ → ℝ → E d → ℝ) (h : ∀ n, MemLp (uncurry (Φ n)) 2 (cylinder Ω T)),
      (∀ n, Backward Ω D T (a n) (Φ n)) ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
        ∃ z, Tendsto (fun n => (h (k n)).toLp _) atTop (𝓝 z) := by
  obtain ⟨A, hA, hdif⟩ := diffusion_exists hD
  choose Φ hΦ using fun n => exists_backward hΩ hd hT hD.memLp_top hA hdif (ha n)
  have H (n) := (hΦ n).bounds hΩ hd hT hD.memLp_top hA hdif (ha n) hB (hb n)
  let F := fun n t => Φ n (T - t)
  let Q := fun n t r => a n (T - t) r * F n t r + 1
  let E := Real.exp ((B + 1) * T)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  let C := E + (B * E + 1)
  have hbound (n) : ∀ᵐ p ∂cylinder Ω T, |F n p.1 p.2| ≤ C ∧ |Q n p.1 p.2| ≤ C := by
    filter_upwards [(reverse_cylinder Ω T).quasiMeasurePreserving.ae (H n).2.2,
      (reverse_cylinder Ω T).quasiMeasurePreserving.ae (hb n)] with p hp hp'
    have h1 : |F n p.1 p.2| ≤ E := hp.2
    have h2 : |a n (T - p.1) p.2| ≤ B := hp'
    refine ⟨h1.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
    refine (abs_add_le _ _).trans (le_trans ?_ (le_add_of_nonneg_left hE))
    rw [abs_mul, abs_one]
    exact add_le_add (mul_le_mul h2 h1 (abs_nonneg _) hB) le_rfl
  have hm (n) : MemLp (uncurry (F n)) 2 (cylinder Ω T) :=
    (H n).2.1.comp_measurePreserving (reverse_cylinder Ω T)
  obtain ⟨k, hk, z, hz⟩ := compact_cylinder hΩ hd hT hdif F Q (fun n => (H n).1) hbound hm
  let J : Lp ℝ 2 (cylinder Ω T) → Lp ℝ 2 (cylinder Ω T) :=
    Lp.compMeasurePreserving _ (reverse_cylinder Ω T)
  have hc : Isometry J := Lp.isometry_compMeasurePreserving (reverse_cylinder Ω T)
  refine ⟨Φ, fun n => (H n).2.1, hΦ, k, hk, J z, ?_⟩
  refine ((hc.continuous.tendsto _).comp hz).congr' (Eventually.of_forall fun n => ?_)
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving ((hm (k n)).toLp _) (reverse_cylinder Ω T)).trans ?_
  refine EventuallyEq.trans ?_ (H (k n)).2.1.coeFn_toLp.symm
  filter_upwards [(reverse_cylinder Ω T).quasiMeasurePreserving.ae
    (hm (k n)).coeFn_toLp] with p hp
  simp only [Function.comp_apply, hp, uncurry, F, sub_sub_cancel]

private lemma switching_limit {u : ℝ → E d → ℝ} (hΩ : IsSmoothBoundedDomain Ω)
    (hu : MemLp (uncurry u) ⊤ (cylinder Ω T)) (Φ : ℕ → ℝ → E d → ℝ)
    (h : ∀ n, MemLp (uncurry (Φ n)) 2 (cylinder Ω T)) {w : Lp ℝ 2 (cylinder Ω T)}
    (hw : Tendsto (fun n => (h n).toLp _) atTop (𝓝 w)) :
    ∃ (z : ℕ → Lp ℝ 2 (cylinder Ω T)) (b : Lp ℝ 2 (cylinder Ω T)), Tendsto z atTop (𝓝 b) ∧
      ∀ n, z n =ᵐ[cylinder Ω T] uncurry (switchingFunction (Φ n) u) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let μ := cylinder Ω T
  have hg : MemLp (fun p => u p.1 p.2 * (u p.1 p.2 - 1)) ⊤ μ :=
    hu.mul (r := ⊤) (hu.sub (memLp_const (1 : ℝ)))
  let g := hg.toLp _
  let m := ContinuousLinearMap.mul ℝ ℝ
  let L := m.holderL μ ⊤ 2 2 g
  refine ⟨fun n => L ((h n).toLp _), L w, (L.continuous.tendsto _).comp hw, fun n => ?_⟩
  refine (m.coeFn_holder (r := 2) g ((h n).toLp _)).trans ?_
  filter_upwards [hg.coeFn_toLp, (h n).coeFn_toLp] with p hp hp'
  change g p = _ at hp
  change g p * (h n).toLp _ p = _
  rw [hp, hp']
  simp only [uncurry, switchingFunction]
  ring

private lemma cost_subsequence (h : Treatment Ω D d₀ ρ u₀ T M Γ U)
    (R u : ℕ → ℝ → E d → ℝ) (hR : ∀ n, IsAdmissibleDose Ω T M Γ (R n))
    (hu : ∀ n, IsFisherKPPWeakSolution Ω D (fun t r => ρ - R n t r) u₀ T (u n)) :
    ∃ S v, IsAdmissibleDose Ω T M Γ S ∧
      IsFisherKPPWeakSolution Ω D (fun t r => ρ - S t r) u₀ T v ∧
      ∃ m : ℕ → ℕ, StrictMono m ∧
        Tendsto (fun n => tumourBurden Ω T (u (m n))) atTop (𝓝 (tumourBurden Ω T v)) := by
  obtain ⟨m, hm, S, hs, hweak⟩ := dose_subsequence h.domain R hR
  obtain ⟨v, hv⟩ := h.solve S hs
  let a := fun n => secantRate ρ (R (m n)) v (u (m n))
  have ha (n) := h.secant hs (hR (m n)) hv (hu (m n))
  have hB : 0 ≤ (ρ + M) * (1 + U + U) := by
    have hρ := h.rate
    have hM := h.cap
    have hU := h.bound
    positivity
  obtain ⟨Φ, hp, hΦ, k, hk, w, hw⟩ := backward_subsequence h.domain h.dim h.time h.diffusion hB
    a (fun n => (ha n).1) (fun n => (ha n).2)
  obtain ⟨z, b, hz, he⟩ := switching_limit h.domain (h.mem hs hv) (Φ ∘ k) (fun n => hp (k n)) hw
  refine ⟨S, v, hs, hv, m ∘ k, hm.comp hk, ?_⟩
  have H := (hweak k hk z b hz).add_const (tumourBurden Ω T v)
  rw [zero_add] at H
  refine H.congr' (Eventually.of_forall fun n => ?_)
  apply eq_sub_iff_add_eq.mp
  have hdif := h.cost hs (hR (m (k n))) hv (hu (m (k n))) (ha (k n)).1 (hΦ (k n))
  refine Eq.trans (integral_congr_ae ?_) hdif.symm
  filter_upwards [he n] with p hh
  simp only [hh, uncurry, Function.comp_apply, sub_self, mul_zero, zero_mul, add_zero]

/-- A treatment problem with a common state bound and at least one admissible dose
has a dose and associated state minimizing cumulative burden over all admissible
dose and state pairs. -/
public theorem Treatment.optimal (h : Treatment Ω D d₀ ρ u₀ T M Γ U)
    (hne : ∃ S, IsAdmissibleDose Ω T M Γ S) : ∃ R u, IsOptimalDose Ω D ρ u₀ T M Γ R u := by
  let P := fun c => ∃ R u, IsAdmissibleDose Ω T M Γ R ∧
    IsFisherKPPWeakSolution Ω D (fun t r => ρ - R t r) u₀ T u ∧ tumourBurden Ω T u = c
  let costs := {c | P c}
  obtain ⟨R₀, hR₀⟩ := hne
  obtain ⟨u₀', hu₀⟩ := h.solve R₀ hR₀
  have hc : costs.Nonempty := ⟨_, R₀, u₀', hR₀, hu₀, rfl⟩
  have hl : BddBelow costs := by
    refine ⟨0, ?_⟩
    rintro _ ⟨R, u, hr, hu, rfl⟩
    rw [tumourBurden, ← cylinder_eq]
    exact integral_nonneg_of_ae ((h.bounded _ _ hr hu).mono fun _ ht => ht.1)
  obtain ⟨c, -, ht, hp⟩ := exists_seq_tendsto_sInf hc hl
  change ∀ n, P (c n) at hp
  unfold P at hp
  choose R u hr hu he using hp
  obtain ⟨S, v, hs, hv, m, hm, hlim⟩ := cost_subsequence h R u hr hu
  have hcs : tumourBurden Ω T v = sInf costs := tendsto_nhds_unique hlim
    ((ht.comp hm.tendsto_atTop).congr' (Eventually.of_forall fun n => (he (m n)).symm))
  refine ⟨S, v, hs, hv, fun R' u' hR' hu' => ?_⟩
  rw [hcs]
  exact csInf_le hl ⟨R', u', hR', hu', rfl⟩

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution
