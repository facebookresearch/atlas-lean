/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Pointwise
import MathlibExt.Analysis.BackwardUniqueness
import Mathlib.Tactic.Abel

/-! # Comparison of regular paths with matching final values -/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

open MeasureTheory L2Slices Set Filter WithLp
open scoped RealInnerProductSpace

variable {n : ℕ} {d : Data n} {M P H₀ F G : ℝ} {p q : ℝ → Slice d}
local notation "τ" => volume.restrict (Ioo 0 d.T)

private lemma principal_mem (hp : Regular M p) (hq : Regular M q) :
    MemLp (fun t => principal d.χ ((p t).Z - (q t).Z) ((p t).U - (q t).U)
      ((p t).S - (q t).S) ((p t).G - (q t).G)) 2 τ := by
  have hz := hp.z.sub hq.z
  have hs := hp.s.sub hq.s
  have hj {u : ℝ → V d.Ω} (hu : MemLp u 2 τ) :
      MemLp (fun t => J d.Ω (u t).fst) 2 τ :=
    (hu.continuousLinearMap_comp (fstL 2 ℝ _ _)).continuousLinearMap_comp (J d.Ω)
  exact pair_mem ((((hp.u.sub hq.u).add hz).sub (hp.g.sub hq.g)).add
    ((hj hz).const_smul (shift d.χ))) ((hs.sub (hz.const_smul d.χ)).add
    ((hj hs).const_smul (shift d.χ)))

private lemma projected_mem (hp : Regular M p) (hq : Regular M q) :
    MemLp (fun t => project ((p t).Y - (q t).Y) ((p t).W - (q t).W)) 2 τ := by
  exact pair_mem ((hp.y.sub hq.y).continuousLinearMap_comp (J d.Ω))
    ((hp.w.sub hq.w).continuousLinearMap_comp (J d.Ω))

private lemma sub_interval {X : Type*} [NormedAddCommGroup X] {f : ℝ → X} (h : MemLp f 2 τ)
    {s t : ℝ} (hs : s ∈ Icc 0 d.T) (ht : t ∈ Icc 0 d.T) : IntervalIntegrable f volume s t := by
  have hT := hs.1.trans hs.2
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr (h.integrable (by norm_num))
  exact hi.mono_set (by rw [uIcc_of_le hT]; exact uIcc_subset_Icc hs ht)

private lemma projected_increment (hp : Regular M p) (hq : Regular M q)
    (s : ℝ) (hs : s ∈ Icc 0 d.T) (t : ℝ) (ht : t ∈ Icc 0 d.T) :
    project ((p t).Z - (q t).Z).fst ((p t).S - (q t).S).fst -
      project ((p s).Z - (q s).Z).fst ((p s).S - (q s).S).fst =
      ∫ r in s..t, project ((p r).Y - (q r).Y) ((p r).W - (q r).W) := by
  have hi := sub_interval (projected_mem hp hq) hs ht
  have hj {u v : ℝ → H d.Ω} (hu : MemLp u 2 τ) (hv : MemLp v 2 τ) :
      (∫ r in s..t, J d.Ω (u r - v r)) =
        J d.Ω ((∫ r in s..t, u r) - ∫ r in s..t, v r) := by
    rw [← intervalIntegral.integral_sub (sub_interval hu hs ht) (sub_interval hv hs ht)]
    exact (J d.Ω).intervalIntegral_comp_comm (sub_interval (hu.sub hv) hs ht)
  apply ofLp_injective 2
  apply Prod.ext
  · refine Eq.trans ?_ ((fstL 2 ℝ (V d.Ω) (V d.Ω)).intervalIntegral_comp_comm hi)
    change J d.Ω ((p t).Z - (q t).Z).fst - J d.Ω ((p s).Z - (q s).Z).fst =
      ∫ r in s..t, J d.Ω ((p r).Y - (q r).Y)
    rw [hj hp.y hq.y, ← hp.phase s hs t ht, ← hq.phase s hs t ht, ← map_sub,
      sub_fst, sub_fst, sub_sub_sub_comm]
  · refine Eq.trans ?_ ((sndL 2 ℝ (V d.Ω) (V d.Ω)).intervalIntegral_comp_comm hi)
    change J d.Ω ((p t).S - (q t).S).fst - J d.Ω ((p s).S - (q s).S).fst =
      ∫ r in s..t, J d.Ω ((p r).W - (q r).W)
    rw [hj hp.w hq.w, ← hp.nutrient s hs t ht, ← hq.nutrient s hs t ht, ← map_sub,
      sub_fst, sub_fst, sub_sub_sub_comm]

private lemma values_eq {Z S : ℝ → V d.Ω}
    (hz : ContinuousOn (fun t => (Z t).fst) (Icc 0 d.T))
    (hs : ContinuousOn (fun t => (S t).fst) (Icc 0 d.T)) (ht : 0 < d.T)
    (hg : ∀ᵐ t ∂τ, Z t ∈ graph d.Ω ∧ S t ∈ graph d.Ω)
    (he : ∀ t ∈ Icc 0 d.T, project (Z t).fst (S t).fst = 0) :
    ∀ t ∈ Icc 0 d.T, (Z t).fst = 0 ∧ (S t).fst = 0 := by
  have hz' {w : V d.Ω} (hw : w ∈ graph d.Ω) (h : J d.Ω w.fst = 0) : w.fst = 0 := by
    have hi := interpolation hw
    rw [h, norm_zero, zero_mul] at hi
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
  have ha : (fun t => ((Z t).fst, (S t).fst)) =ᵐ[τ] fun _ => (0, 0) := by
    filter_upwards [hg, ae_restrict_mem measurableSet_Ioo] with t hw h
    have hv := he t (Ioo_subset_Icc_self h)
    exact Prod.ext (hz' hw.1 (congrArg WithLp.fst hv)) (hz' hw.2 (congrArg WithLp.snd hv))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at ha
  have hp := Measure.eqOn_Icc_of_ae_eq (μ := volume) ht.ne ha (hz.prodMk hs) continuousOn_const
  exact fun _ hx => Prod.mk.inj (hp hx)

/-- Under the standing assumptions, let two regular paths with common phase bound `M ≥ 0`
have continuous differences of their phase and nutrient values on `[0,T]`. Assume `C¹`
controls for `P`, `h`, `F'` and `F''` on `[-M,M]`. Equality of the phase and nutrient
at `T` in `L²` implies equality of both value coordinates in `L²` at every time in `[0,T]`. -/
public theorem compare_paths (h : StandingAssumptions d) (hM : 0 ≤ M)
    (hP : Control d.P M P) (hh : Control d.h M H₀) (hf : Control (deriv d.F) M F)
    (hg : Control (deriv (deriv d.F)) M G) (hp : Regular M p) (hq : Regular M q)
    (hz : ContinuousOn (fun t => ((p t).Z - (q t).Z).fst) (Icc 0 d.T))
    (hs : ContinuousOn (fun t => ((p t).S - (q t).S).fst) (Icc 0 d.T))
    (hTz : (p d.T).Z.fst = (q d.T).Z.fst) (hTs : (p d.T).S.fst = (q d.T).S.fst) :
    ∀ t ∈ Icc 0 d.T, (p t).Z.fst = (q t).Z.fst ∧ (p t).S.fst = (q t).S.fst := by
  let Z t := (p t).Z - (q t).Z
  let S t := (p t).S - (q t).S
  let X t := project (Z t).fst (S t).fst
  let v t := project ((p t).Y - (q t).Y) ((p t).W - (q t).W)
  let a t := principal d.χ (Z t) ((p t).U - (q t).U) (S t) ((p t).G - (q t).G)
  have hc : ContinuousOn X (Icc 0 d.T) := (WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn
    (((J d.Ω).continuous.comp_continuousOn hz).prodMk ((J d.Ω).continuous.comp_continuousOn hs))
  let good := {t | (p t).Good M t ∧ (q t).Good M t}
  have he (t : ℝ) (ht : t ∈ good) := ht.1.difference ht.2 h.isOpen h.isBounded hf
  have hm : ∀ᵐ t ∂τ, t ∈ good := hp.good.and hq.good
  have hsym : ∀ t ∈ good, ∀ r ∈ good, ⟪a t, X r⟫ = ⟪a r, X t⟫ :=
    fun t ht r hr => (he t ht).symmetric (he r hr)
  obtain ⟨C, hC, hc'⟩ := intensity_bound h
  let b t := rate M P H₀ F G C (p t) (q t)
  have hn (t : ℝ) : 0 ≤ b t := by unfold b rate; positivity
  have hr : ∀ᵐ t ∂τ, ‖X t‖ ^ 2 ≤ ⟪a t, X t⟫ ∧ ‖v t + a t‖ ^ 2 ≤ b t * ⟪a t, X t⟫ := by
    filter_upwards [hm, hc'] with t ht ht'
    exact ⟨(le_add_of_nonneg_left (by positivity)).trans (he t ht).coercive,
      ht.1.estimate ht.2 h hM hP hh hf hg hC ht'⟩
  have hzero : X d.T = 0 := by simp [X, project, Z, S, hTz, hTs]
  have hv := MathlibExt.Analysis.SymmetricEnergy.backward_uniqueness h.T_pos hc
    (projected_mem hp hq) (principal_mem hp hq) (projected_increment hp hq) hm hsym
    (rate_integrable hp hq P H₀ F G C) hn hr hzero
  have hval := values_eq (d := d) (Z := Z) (S := S) hz hs h.T_pos
    (hm.mono fun t ht => ⟨(he t ht).phase, (he t ht).nutrient⟩) hv
  exact fun t ht => ⟨sub_eq_zero.mp (hval t ht).1, sub_eq_zero.mp (hval t ht).2⟩

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
