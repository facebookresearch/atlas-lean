/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.InputToStateStability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-!
# An explicit input-to-state estimate for Carathéodory trajectories

Integrate the almost-everywhere dissipation inequality from the last time below a fixed
energy level, or from zero if there was no such time. This avoids any differentiability
assumption at a crossing. For an upper bound `a₂` and decay rate `a₃`, the inverse of
`min a₂ a₃` at `a₂ ‖x₀‖ / (1 + t)` supplies the decaying part of the estimate.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory InnerProductSpace Metric WantedExt.Physics
open scoped ContDiff Interval NNReal

namespace InputToStateStability

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {V : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The vector integral equation gives absolute continuity on bounded intervals. -/
lemma trajectory_ac {x₀ : EuclideanSpace ℝ (Fin n)} {d : ℝ → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsCaratheodorySolution f x₀ d x)
    {T : ℝ} (hT : 0 ≤ T) : AbsolutelyContinuousOnInterval x 0 T := by
  let F := fun s => f (x s, d s)
  have hi : IntervalIntegrable F volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hx.2.2.1 T hT)
  have hsub {t : ℝ} (ht : t ∈ uIcc 0 T) : IntervalIntegrable F volume 0 t :=
    hi.mono_set (uIcc_subset_Icc left_mem_uIcc ht)
  have heq {t : ℝ} (ht : t ∈ uIcc 0 T) : x t = x₀ + ∫ s in (0 : ℝ)..t, F s :=
    hx.2.2.2.1 t ((uIcc_of_le hT) ▸ ht : t ∈ Icc 0 T).1
  have hn := hi.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at hn ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hn ε hε
  refine ⟨δ, hδ, fun Q hQ hlen => lt_of_le_of_lt (Finset.sum_le_sum ?_) (h Q hQ hlen)⟩
  intro i hi
  obtain ⟨hs, ht⟩ := hQ.1 i hi
  let s := (Q.2 i).1
  let t := (Q.2 i).2
  calc
    dist (x s) (x t) = ‖∫ r in t..s, F r‖ := by
      rw [heq hs, heq ht, dist_add_left, dist_eq_norm,
        intervalIntegral.integral_interval_sub_left (hsub hs) (hsub ht)]
    _ ≤ |∫ r in t..s, ‖F r‖| := intervalIntegral.norm_integral_le_abs_integral_norm
    _ = dist (∫ r in (0 : ℝ)..s, ‖F r‖) (∫ r in (0 : ℝ)..t, ‖F r‖) := by
      rw [Real.dist_eq, intervalIntegral.integral_interval_sub_left (hsub hs).norm (hsub ht).norm]

private lemma energy_ac {x : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hv : ContDiff ℝ ∞ V) (hx : AbsolutelyContinuousOnInterval x 0 T) :
    AbsolutelyContinuousOnInterval (V ∘ x) 0 T := by
  obtain ⟨R, hR⟩ :=
    (isCompact_uIcc.image_of_continuousOn hx.continuousOn).isBounded.subset_closedBall 0
  obtain ⟨K, hK⟩ := hv.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) (isCompact_closedBall _ _)
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_iff_image_subset.mpr hR) hx

/-- The essential norm controls almost every nonnegative time. -/
lemma norm_input_ae {d : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd : MemLp d ⊤ (volume.restrict (Ici 0))) :
    ∀ᵐ t ∂volume, 0 ≤ t → ‖d t‖ ≤ (eLpNorm d ⊤ (volume.restrict (Ici 0))).toReal := by
  apply (ae_restrict_iff' measurableSet_Ici).mp
  filter_upwards [eNorm_ae_le_eLpNormEssSup d (volume.restrict (Ici 0))] with t ht
  rw [← eLpNorm_exponent_top hd.aestronglyMeasurable] at ht
  simpa using ENNReal.toReal_mono hd.eLpNorm_lt_top.ne ht

private lemma integral_drop {u : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval u a b)
    (h : ∀ᵐ t ∂volume, t ∈ Ioc a b → deriv u t ≤ C) :
    u b - u a ≤ (b - a) * C := by
  rw [← hac.integral_deriv_eq_sub, ← smul_eq_mul, ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_ae_restrict hab hac.intervalIntegrable_deriv
    intervalIntegrable_const
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [h, volume.ae_ne a] with t ht hne hI
  exact ht ⟨lt_of_le_of_ne hI.1 hne.symm, hI.2⟩

/-- Integrate from the last point at or below the barrier if there is one.
No derivative at a crossing time is assumed. -/
private theorem final_barrier {u : ℝ → ℝ} {T L A : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hac : AbsolutelyContinuousOnInterval u 0 T)
    (h : ∀ᵐ t ∂volume, t ∈ Ioc 0 T → L < u t → deriv u t ≤ -A) :
    u T ≤ max L (u 0 - T * A) := by
  let S := {t ∈ Icc 0 T | u t ≤ L}
  have drop {a : ℝ} (ha : a ∈ Icc 0 T) (hs : ∀ t ∈ Ioc a T, L < u t) :
      u T - u a ≤ (T - a) * (-A) := by
    apply integral_drop ha.2 (hac.mono ?_)
    · filter_upwards [h] with t ht ht'
      exact ht ⟨ha.1.trans_lt ht'.1, ht'.2⟩ (hs t ht')
    · rw [uIcc_of_le hT, uIcc_of_le ha.2]
      exact Icc_subset_Icc_left ha.1
  by_cases hS : S.Nonempty
  · have hc := hac.continuousOn
    rw [uIcc_of_le hT] at hc
    have hs : IsClosed S := isClosed_Icc.isClosed_le hc continuousOn_const
    obtain ⟨a, ha, hlast⟩ :=
      (isCompact_Icc.of_isClosed_subset hs (fun _ ht => ht.1)).exists_isGreatest hS
    have hseg : ∀ t ∈ Ioc a T, L < u t := by
      intro t ht
      exact lt_of_not_ge fun hle => ht.1.not_ge (hlast ⟨⟨ha.1.1.trans ht.1.le, ht.2⟩, hle⟩)
    have hneg := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.1.2) (neg_nonpos.mpr hA)
    exact le_max_of_le_left ((sub_nonpos.mp ((drop ha.1 hseg).trans hneg)).trans ha.2)
  · have hseg : ∀ t ∈ Ioc 0 T, L < u t :=
      fun t ht => lt_of_not_ge fun hle => hS ⟨t, ⟨ht.1.le, ht.2⟩, hle⟩
    apply le_max_of_le_right
    linarith only [drop ⟨le_rfl, hT⟩ hseg]

private lemma classKInf_min {a b : ℝ → ℝ} (ha : IsClassKInf a) (hb : IsClassKInf b) :
    IsClassKInf (fun r => min (a r) (b r)) := by
  refine ⟨⟨ha.1.1.inf hb.1.1, ?_, by simp [ha.1.2.2.1, hb.1.2.2.1], ?_⟩,
    tendsto_atTop.2 ?_⟩
  · intro r hr s hs hrs
    exact lt_min ((min_le_left _ _).trans_lt (ha.1.2.1 hr hs hrs))
      ((min_le_right _ _).trans_lt (hb.1.2.1 hr hs hrs))
  · exact fun r hr => le_min (ha.1.2.2.2 r hr) (hb.1.2.2.2 r hr)
  · intro y
    filter_upwards [ha.2.eventually (eventually_ge_atTop y),
      hb.2.eventually (eventually_ge_atTop y)] with r hr hs
    exact le_min hr hs

private lemma decay_classKL {a b : ℝ → ℝ} (ha : IsClassK a) (hb : IsClassK b) :
    IsClassKL (fun r t => b (a r / (1 + t))) := by
  have hpos {t : ℝ} (ht : t ∈ Ici 0) : 0 < 1 + t := add_pos_of_pos_of_nonneg one_pos ht
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simpa only [div_eq_inv_mul] using classK_comp hb (classK_scale ha (inv_pos.mpr (hpos ht)))
  · intro r hr
    have hden : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
    have hlim : Tendsto (fun t => a r / (1 + t)) atTop (𝓝[Ici 0] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hden.const_div_atTop _, ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact div_nonneg (ha.2.2.2 r hr) (hpos ht).le
    have hh := (hb.1 0 self_mem_Ici).tendsto.comp hlim
    rw [hb.2.2.1] at hh
    exact hh
  · intro r hr s hs t ht hst
    have hn := ha.2.2.2 r hr
    exact hb.2.1.monotoneOn (div_nonneg hn (hpos ht).le) (div_nonneg hn (hpos hs).le)
      (div_le_div_of_nonneg_left hn (hpos hs) (add_le_add_right hst 1))

/-- Energy on the terminal superlevel interval decreases at a uniform rate. -/
lemma energy_bound {a₂ a₃ χ : ℝ → ℝ} (hv : ContDiff ℝ ∞ V)
    (ha₂ : IsClassK a₂) (ha₃ : MonotoneOn a₃ (Ici 0)) (hχ : IsClassK χ)
    (hub : ∀ x, V x ≤ a₂ ‖x‖)
    (hdecay : ∀ x d, χ ‖d‖ ≤ ‖x‖ → ⟪gradient V x, f (x, d)⟫_ℝ ≤ -a₃ ‖x‖)
    {d : ℝ → EuclideanSpace ℝ (Fin m)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {T D r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (ha₃r : 0 ≤ a₃ r) (hx : AbsolutelyContinuousOnInterval x 0 T)
    (hode : ∀ᵐ t ∂volume, t ∈ Ioc 0 T → HasDerivAt x (f (x t, d t)) t)
    (hd : ∀ᵐ t ∂volume, 0 ≤ t → ‖d t‖ ≤ D) (hχr : χ D ≤ r) :
    V (x T) ≤ max (a₂ r) (V (x 0) - T * a₃ r) := by
  apply final_barrier hT ha₃r (energy_ac hv hx)
  filter_upwards [hode, hd] with t ht hdt htI htL
  have hxr : r ≤ ‖x t‖ := by
    by_contra! h
    exact htL.not_ge ((hub _).trans (ha₂.2.1.monotoneOn (norm_nonneg _) hr h.le))
  have hdn := hdt htI.1.le
  have hχx := (hχ.2.1.monotoneOn (norm_nonneg _) ((norm_nonneg _).trans hdn) hdn).trans
    (hχr.trans hxr)
  have hchain := ((hv.differentiable (by simp) (x t)).hasFDerivAt.comp_hasDerivAt t
    (ht htI)).deriv
  rw [hchain, ← inner_gradient_left]
  exact (hdecay _ _ hχx).trans (neg_le_neg (ha₃ hr (norm_nonneg _) hxr))

/-- A direct KL estimate for every trajectory. The estimate uses no assumption on the
vector field besides the Lyapunov inequalities. It is separate from global existence. -/
theorem iss_estimate (h : IsISSLyapunov f V) :
    ∃ β γ, IsClassKL β ∧ IsClassK γ ∧
    ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ d : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp d ⊤ (volume.restrict (Ici 0)) →
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodorySolution f x₀ d x →
        ∀ t ∈ Ici 0,
          ‖x t‖ ≤ β ‖x₀‖ t + γ (eLpNorm d ⊤ (volume.restrict (Ici 0))).toReal := by
  obtain ⟨hv, _, a₁, a₂, a₃, χ, ha₁, ha₂, ha₃, hχ, hbnd, hdecay⟩ := h
  let w := fun r => min (a₂ r) (a₃ r)
  have hw : IsClassKInf w := classKInf_min ha₂ ha₃
  obtain ⟨b, hb, hright⟩ := classKInf_inverse hw
  obtain ⟨g, hg, hg₁⟩ := classKInf_inverse ha₁
  let G := fun r => g (a₂ r)
  have hG : IsClassK G := classK_comp hg ha₂.1
  refine ⟨_, _, decay_classKL ha₂.1 (classK_comp hG hb), classK_comp hG hχ, ?_⟩
  intro x₀ d hd x hx T hT
  let D := (eLpNorm d ⊤ (volume.restrict (Ici 0))).toReal
  let q := a₂ ‖x₀‖ / (1 + T)
  let r := max (b q) (χ D)
  have hpos : 0 < 1 + T := add_pos_of_pos_of_nonneg one_pos hT
  have hq : 0 ≤ q := div_nonneg (ha₂.1.2.2.2 _ (norm_nonneg _)) hpos.le
  have hbq := hb.2.2.2 q hq
  have hχD := hχ.2.2.2 D ENNReal.toReal_nonneg
  have hr : 0 ≤ r := hbq.trans (le_max_left _ _)
  have hwq : q ≤ w r := (hright q hq).symm.le.trans
    (hw.1.2.1.monotoneOn hbq hr (le_max_left _ _))
  have hinit : V (x 0) ≤ a₂ r + T * a₃ r := by
    rw [hx.1]
    have hm := (div_le_iff₀ hpos).mp hwq
    apply (hbnd _).2.trans
    apply hm.trans
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (a₂ r) (a₃ r)) hT
    unfold w at *
    linarith only [hmul, min_le_left (a₂ r) (a₃ r)]
  have hode : ∀ᵐ t ∂volume, t ∈ Ioc 0 T → HasDerivAt x (f (x t, d t)) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hx.2.2.2.2] with t ht hI
    exact ht hI.1.le
  have hE := energy_bound hv ha₂.1 ha₃.1.2.1.monotoneOn hχ (fun x => (hbnd x).2) hdecay hT hr
    (ha₃.1.2.2.2 _ hr)
    (trajectory_ac hx hT) hode (norm_input_ae hd) (le_max_right (b q) (χ D))
  have ht : V (x T) ≤ a₂ r := hE.trans (max_le le_rfl (sub_le_iff_le_add.mpr hinit))
  have hnorm : ‖x T‖ ≤ G r := by
    by_contra! h
    have hlt := ha₁.1.2.1 (hG.2.2.2 r hr) (norm_nonneg _) h
    have heq : a₁ (G r) = a₂ r := hg₁ _ (ha₂.1.2.2.2 _ hr)
    exact hlt.not_ge (((hbnd _).1.trans ht).trans heq.symm.le)
  apply hnorm.trans
  change G (max (b q) (χ D)) ≤ G (b q) + G (χ D)
  rcases le_total (b q) (χ D) with hle | hle
  · rw [max_eq_right hle]
    exact le_add_of_nonneg_left (hG.2.2.2 _ hbq)
  · rw [max_eq_left hle]
    exact le_add_of_nonneg_right (hG.2.2.2 _ hχD)

theorem lyapunov_to_iss_of_global_existence (h : IsISSLyapunov f V)
    (hex : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ d : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp d ⊤ (volume.restrict (Ici 0)) →
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodorySolution f x₀ d x) :
    IsInputToStateStable f := by
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := iss_estimate h
  exact ⟨β, γ, hβ, hγ, fun x₀ d hd => ⟨hex x₀ d hd, hbound x₀ d hd⟩⟩

end InputToStateStability
