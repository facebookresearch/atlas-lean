/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AgeStructuredSIRD
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import MathlibExt.Analysis.ODE.BoundedFlow
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import MathlibExt.Analysis.ODE.ScalarAutonomous
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Feedback vaccination drives the age-structured SIRD model to a disease-free equilibrium

This module proves one theorem about the closed loop of the age-structured SIRD model. The
vaccination rate is a locally Lipschitz function of the state, nonnegative on the population
box. From every state of the box there is a solution on `[0, ∞)`, and every such solution
converges to a point of the box with no infected individuals and no effective vaccination.

## Main results

* `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_feedback_attraction`

## Proof

The population box is a polyhedron, and the closed-loop field points into it on every active
face, so each solution that starts in the box stays there. For existence, the field is composed
with the coordinatewise projection of the states onto the box `[0, N]` of all four counts. The
result is bounded and locally Lipschitz, hence has global solutions, and these stay in the
population box, where the projection is the identity.

Along a solution in the box, `S` and `S + I` decrease while `R` and `D` increase, in each class.
All of them are bounded, so the state converges. The limit is a zero of the closed-loop field by
continuity. Adding the first two components there gives `e θ S + γ I = 0` for the efficacy `e`
and the removal rate `γ`, both positive. The two terms are nonnegative, so both vanish.

## References

* The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
  locates attractivity in Section 3 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
  arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer].
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open Filter MeasureTheory Set Topology

variable {n : ℕ} (m : Parameters n)

/-! ### The population box is a polyhedron -/

/-- The four counts of class `k`, followed by their sum, as continuous linear functionals. -/
private def count (k : Fin n) : Fin 5 → State n →L[ℝ] ℝ :=
  let p : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let f := ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)
  let g := ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)
  let F := ContinuousLinearMap.fst ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℝ) × (Fin n → ℝ))
  let G := ContinuousLinearMap.snd ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℝ) × (Fin n → ℝ))
  ![p ∘L f ∘L F, p ∘L g ∘L F, p ∘L f ∘L G, p ∘L g ∘L G,
    p ∘L f ∘L F + p ∘L g ∘L F + p ∘L f ∘L G + p ∘L g ∘L G]

/-- The functionals cutting out the box: each count and the total from below (`Sum.inl`), and
the total from above (`Sum.inr`). -/
private def boxForm : (Fin n × Fin 5) ⊕ Fin n → State n →L[ℝ] ℝ :=
  Sum.elim (fun p => -count p.1 p.2) fun k => count k 4

/-- The bounds that go with `boxForm`. -/
private def boxBound : (Fin n × Fin 5) ⊕ Fin n → ℝ :=
  Sum.elim (fun p => ![0, 0, 0, 0, -m.size p.1] p.2) m.size

private lemma box_eq_polyhedron :
    m.box = MathlibExt.Analysis.ODE.polyhedron boxForm (boxBound m) := by
  ext x
  constructor
  · rintro h (⟨k, i⟩ | k)
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h k
      fin_cases i
      · exact neg_nonpos.2 h₁
      · exact neg_nonpos.2 h₂
      · exact neg_nonpos.2 h₃
      · exact neg_nonpos.2 h₄
      · exact neg_le_neg h₅.ge
    · exact (h k).2.2.2.2.le
  · intro h k
    exact ⟨neg_nonpos.1 (h (Sum.inl (k, 0))), neg_nonpos.1 (h (Sum.inl (k, 1))),
      neg_nonpos.1 (h (Sum.inl (k, 2))), neg_nonpos.1 (h (Sum.inl (k, 3))),
      le_antisymm (h (Sum.inr k)) (neg_le_neg_iff.1 (h (Sum.inl (k, 4))))⟩

private lemma force_nonneg {i : Fin n → ℝ} (hi : ∀ k, 0 ≤ i k) (k : Fin n) : 0 ≤ m.force i k :=
  mul_nonneg m.transmission_mem.1.le <| Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (m.contact_nonneg k j) (hi j)) (m.size_pos j).le

/-- The new infections, effective vaccinations and removals of a class are nonnegative at a
state of the box with nonnegative vaccination rates. -/
private lemma flows_nonneg {y : State n} (hy : y ∈ m.box) {u : Fin n → ℝ} (hu : ∀ k, 0 ≤ u k)
    (k : Fin n) : 0 ≤ y.1.1 k * m.force y.1.2 k ∧ 0 ≤ m.efficacy k * u k * y.1.1 k ∧
      0 ≤ m.removal k * y.1.2 k :=
  ⟨mul_nonneg (hy k).1 (force_nonneg m (fun j => (hy j).2.1) k),
    mul_nonneg (mul_nonneg (m.efficacy_mem k).1.le (hu k)) (hy k).1,
    mul_nonneg (m.removal_pos k).le (hy k).2.1⟩

/-- A field that is a controlled SIRD field with nonnegative rates at each point of the box
keeps solutions in the box. -/
private lemma mapsTo_box {G : State n → State n} (hG : LocallyLipschitz G)
    (hGf : ∀ y ∈ m.box, ∃ u : Fin n → ℝ, (∀ k, 0 ≤ u k) ∧ G y = m.field y u) {T : ℝ}
    {x : ℝ → State n} (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (G (x t)) (Icc 0 T) t)
    (h₀ : x 0 ∈ m.box) : MapsTo x (Icc 0 T) m.box := by
  rw [box_eq_polyhedron] at hGf h₀ ⊢
  refine MathlibExt.Analysis.ODE.mapsTo_polyhedron hG (fun y hy => ?_) hx h₀
  obtain ⟨u, hu, hGu⟩ := hGf y hy
  rw [← box_eq_polyhedron] at hy
  have htot (k : Fin n) : count k 4 (m.field y u) = 0 := by
    change -(y.1.1 k * m.force y.1.2 k) - m.efficacy k * u k * y.1.1 k +
      (y.1.1 k * m.force y.1.2 k - (m.recovery k + m.mortality k) * y.1.2 k) +
      (m.recovery k * y.1.2 k + m.efficacy k * u k * y.1.1 k) + m.mortality k * y.1.2 k = 0
    ring
  rintro (⟨k, i⟩ | k) hface
  · obtain ⟨hinf, hvac, -⟩ := flows_nonneg m hy hu k
    rw [hGu]
    fin_cases i
    · have h : y.1.1 k = 0 := neg_eq_zero.1 hface
      change -(-(y.1.1 k * m.force y.1.2 k) - m.efficacy k * u k * y.1.1 k) ≤ 0
      simp [h]
    · have h : y.1.2 k = 0 := neg_eq_zero.1 hface
      change -(y.1.1 k * m.force y.1.2 k - m.removal k * y.1.2 k) ≤ 0
      simpa [h] using hinf
    · exact neg_nonpos.2 (add_nonneg (mul_nonneg (m.recovery_nonneg k) (hy k).2.1) hvac)
    · exact neg_nonpos.2 (mul_nonneg (m.mortality_nonneg k) (hy k).2.1)
    · exact (neg_eq_zero.2 (htot k)).le
  · rw [hGu]
    exact (htot k).le

/-! ### The closed loop as an ordinary differential equation -/

private lemma contDiff_field :
    ContDiff ℝ 1 fun p : State n × (Fin n → ℝ) => m.field p.1 p.2 := by
  simp only [Parameters.field, Parameters.force]
  refine ((contDiff_pi.2 fun k => ?_).prodMk (contDiff_pi.2 fun k => ?_)).prodMk
    ((contDiff_pi.2 fun k => ?_).prodMk (contDiff_pi.2 fun k => ?_))
  · fun_prop
  · simp only [Parameters.slope, Parameters.force]
    fun_prop
  · fun_prop
  · fun_prop

/-- Closing a `C¹` controlled field with a locally Lipschitz feedback gives a locally Lipschitz
field. -/
private lemma locallyLipschitz_feedback {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} (hf : ContDiff ℝ 1 f) {θ : E → F} (hθ : LocallyLipschitz θ) :
    LocallyLipschitz fun y => f (y, θ y) :=
  (hf.locallyLipschitz (𝕂 := ℝ)).comp (LocallyLipschitz.id.prodMk hθ)

private lemma locallyLipschitz_closedLoop {θ : State n → Fin n → ℝ} (hθ : LocallyLipschitz θ) :
    LocallyLipschitz fun y => m.field y (θ y) :=
  locallyLipschitz_feedback (contDiff_field m) hθ

/-- An integral solution of a continuous closed loop is an integral curve on `[0, ∞)`. -/
private lemma isIntegralCurveOn_of_isSolutionOn {θ : State n → Fin n → ℝ}
    (hF : Continuous fun y => m.field y (θ y)) {x : ℝ → State n}
    (hx : m.IsSolutionOn (θ ∘ x) x (Ici 0)) :
    IsIntegralCurveOn x (fun _ y => m.field y (θ y)) (Ici 0) := by
  have hc : ContinuousOn x (Ici 0) := by
    intro t ht
    have ht' : (0 : ℝ) ≤ t + 1 := add_nonneg ht zero_le_one
    have h := (continuousOn_const (c := x 0)).add
      (intervalIntegral.continuousOn_primitive_interval' (hx (t + 1) ht').1 left_mem_uIcc)
    rw [uIcc_of_le ht'] at h
    have h' : ContinuousOn x (Icc 0 (t + 1)) := h.congr fun s hs => (hx s hs.1).2
    refine (h' t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s hs => ⟨hs.2, hs.1.le⟩⟩
  have hg : Continuous fun s => m.field (x (max s 0)) (θ (x (max s 0))) :=
    hF.comp (hc.comp_continuous (by fun_prop) fun s => le_max_right s 0)
  intro t ht
  have hd := ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (x 0)).hasDerivWithinAt
    (s := Ici 0)
  rw [max_eq_left (mem_Ici.1 ht)] at hd
  have he (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      x s = x 0 + ∫ r in (0 : ℝ)..s, m.field (x (max r 0)) (θ (x (max r 0))) := by
    rw [(hx s hs).2]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs] at hr
    simp only [Function.comp_apply, max_eq_left hr.1]
  exact hd.congr he (he t ht)

/-- The projection of the counts of one compartment onto `[0, N]`. -/
private def clip (v : Fin n → ℝ) (k : Fin n) : ℝ := max 0 (min (v k) (m.size k))

private lemma lipschitzWith_clip : LipschitzWith 1 (clip m) :=
  LipschitzWith.of_dist_le_mul fun v w => (dist_pi_le_iff (by positivity)).2 fun k => by
    exact (((LipschitzWith.eval k).min_const _).const_max 0).dist_le_mul v w

private lemma norm_clip_le (v : Fin n → ℝ) : ‖clip m v‖ ≤ ‖m.size‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
    rw [clip, Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (norm_nonneg _)
      ((min_le_right _ _).trans ((Real.le_norm_self _).trans (norm_le_pi_norm m.size k)))

private lemma clip_eq_self {v : Fin n → ℝ} (h : ∀ k, 0 ≤ v k ∧ v k ≤ m.size k) :
    clip m v = v :=
  funext fun k => by rw [clip, min_eq_left (h k).2, max_eq_right (h k).1]

/-- The projection of a state onto the box of all four counts between zero and the class size. -/
private def clipState (x : State n) : State n :=
  ((clip m x.1.1, clip m x.1.2), (clip m x.2.1, clip m x.2.2))

private lemma clipState_eq_self {x : State n} (hx : x ∈ m.box) : clipState m x = x := by
  have h k := hx k
  rw [clipState, clip_eq_self, clip_eq_self, clip_eq_self, clip_eq_self]
  all_goals
    intro k
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h k
    constructor <;> linarith

private lemma exists_solution {θ : State n → Fin n → ℝ} (hθ : LocallyLipschitz θ)
    (hpos : ∀ y ∈ m.box, ∀ k, 0 ≤ θ y k) {x₀ : State n} (h₀ : x₀ ∈ m.box) :
    ∃ x : ℝ → State n, x 0 = x₀ ∧ m.IsSolutionOn (θ ∘ x) x (Ici 0) := by
  have hF := locallyLipschitz_closedLoop m hθ
  have hq := (lipschitzWith_clip m).locallyLipschitz
  have hfst := (LipschitzWith.prod_fst (α := (Fin n → ℝ) × (Fin n → ℝ))
    (β := (Fin n → ℝ) × (Fin n → ℝ))).locallyLipschitz
  have hsnd := (LipschitzWith.prod_snd (α := (Fin n → ℝ) × (Fin n → ℝ))
    (β := (Fin n → ℝ) × (Fin n → ℝ))).locallyLipschitz
  have hfst' := (LipschitzWith.prod_fst (α := Fin n → ℝ) (β := Fin n → ℝ)).locallyLipschitz
  have hsnd' := (LipschitzWith.prod_snd (α := Fin n → ℝ) (β := Fin n → ℝ)).locallyLipschitz
  have hclip : LocallyLipschitz (clipState m) :=
    ((hq.comp (hfst'.comp hfst)).prodMk (hq.comp (hsnd'.comp hfst))).prodMk
      ((hq.comp (hfst'.comp hsnd)).prodMk (hq.comp (hsnd'.comp hsnd)))
  have hG : LocallyLipschitz fun y => m.field (clipState m y) (θ (clipState m y)) := hF.comp hclip
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : State n) ‖m.size‖).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hmem (y : State n) : clipState m y ∈ Metric.closedBall (0 : State n) ‖m.size‖ := by
    rw [mem_closedBall_zero_iff]
    exact norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨norm_clip_le m _, norm_clip_le m _⟩,
      norm_prod_le_iff.2 ⟨norm_clip_le m _, norm_clip_le m _⟩⟩
  obtain ⟨φ, hφ₀, hφ, -⟩ := ODE.exists_global_flow_of_bounded hG fun y => hB _ (hmem y)
  have hbox (t : ℝ) (ht : 0 ≤ t) : φ t x₀ ∈ m.box := by
    refine mapsTo_box m hG (fun y hy => ⟨θ y, hpos y hy, by simp only [clipState_eq_self m hy]⟩)
      (x := fun s => φ s x₀) (fun s _ => (hφ x₀ s).hasDerivWithinAt) ?_ ⟨ht, le_rfl⟩
    simpa only [hφ₀] using h₀
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s => φ s x₀) (m.field (φ t x₀) (θ (φ t x₀))) t := by
    simpa only [clipState_eq_self m (hbox t ht)] using hφ x₀ t
  have hc : Continuous fun s => φ s x₀ :=
    continuous_iff_continuousAt.2 fun t => (hφ x₀ t).continuousAt
  refine ⟨fun s => φ s x₀, hφ₀ x₀, fun t ht => ?_⟩
  have hi : IntervalIntegrable (fun s => m.field (φ s x₀) (θ (φ s x₀))) volume 0 t :=
    (hF.continuous.comp hc).intervalIntegrable 0 t
  refine ⟨hi, ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hd s ((uIcc_of_le (mem_Ici.1 ht) ▸ hs).1)) hi
  exact (add_eq_of_eq_sub' h).symm

/-! ### Convergence -/

private lemma exists_tendsto_of_hasDerivWithinAt {f f' : ℝ → ℝ} {B : ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' t) (Ici 0) t)
    (hf' : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f' t) (hB : ∀ t ∈ Ici (0 : ℝ), f t ≤ B) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hf t ht).continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).mono interior_subset)
      fun t ht => hf' t (interior_subset ht)
  have hm' : Monotone fun t => f (max t 0) := fun s t hst =>
    hm (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
  refine ⟨_, (tendsto_atTop_ciSup hm' ⟨B, ?_⟩).congr' ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hB _ (le_max_right t 0)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [max_eq_left ht]

/-- Sonveaux, Prieur, Besançon and Winkin state that locally Lipschitz feedback nonnegative
on the population box makes the disease-free equilibria pointwise attractive. From each state
in the box there is a global forward trajectory. Every such trajectory converges to a single
point of the box at which all infected counts and all products of vaccination rate and
susceptible count vanish. The point may depend on the trajectory.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates attractivity in Section 3 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem sird_feedback_attraction (θ : State n → Fin n → ℝ) (hθ : LocallyLipschitz θ)
    (hpos : ∀ y ∈ m.box, ∀ k, 0 ≤ θ y k) (x₀ : State n) (h₀ : x₀ ∈ m.box) :
    (∃ x : ℝ → State n, x 0 = x₀ ∧ m.IsSolutionOn (θ ∘ x) x (Ici 0)) ∧
    ∀ x : ℝ → State n, x 0 = x₀ → m.IsSolutionOn (θ ∘ x) x (Ici 0) → m.TendsToDiseaseFree θ x := by
  refine ⟨exists_solution m hθ hpos h₀, fun x hx₀ hx => ?_⟩
  have hF := locallyLipschitz_closedLoop m hθ
  have hcurve := isIntegralCurveOn_of_isSolutionOn m hF.continuous hx
  have hbox (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : x t ∈ m.box :=
    mapsTo_box m hF (fun y hy => ⟨θ y, hpos y hy, rfl⟩)
      (fun s hs => (hcurve s hs.1).mono Icc_subset_Ici_self) (hx₀ ▸ h₀) ⟨ht, le_rfl⟩
  -- a functional that is bounded and increases along the flow in the box has a limit
  have hlim (ℓ : State n →L[ℝ] ℝ) (B : ℝ) (h₁ : ∀ y ∈ m.box, 0 ≤ ℓ (m.field y (θ y)))
      (h₂ : ∀ y ∈ m.box, ℓ y ≤ B) : ∃ L, Tendsto (fun t => ℓ (x t)) atTop (𝓝 L) :=
    exists_tendsto_of_hasDerivWithinAt
      (fun t ht => ℓ.hasFDerivAt.comp_hasDerivWithinAt t (hcurve t ht))
      (fun t ht => h₁ _ (hbox t ht)) fun t ht => h₂ _ (hbox t ht)
  have hflow {y : State n} (hy : y ∈ m.box) := flows_nonneg m hy (hpos y hy)
  have hS (k : Fin n) : ∃ L, Tendsto (fun t => (x t).1.1 k) atTop (𝓝 L) := by
    obtain ⟨L, hL⟩ := hlim (-count k 0) 0
      (fun y hy => by
        change 0 ≤ -(-(y.1.1 k * m.force y.1.2 k) - m.efficacy k * θ y k * y.1.1 k)
        linarith [hflow hy k]) fun y hy => neg_nonpos.2 (hy k).1
    exact ⟨-L, by simpa using! hL.neg⟩
  have hI (k : Fin n) : ∃ L, Tendsto (fun t => (x t).1.2 k) atTop (𝓝 L) := by
    obtain ⟨L, hL⟩ := hlim (-(count k 0 + count k 1)) 0
      (fun y hy => by
        change 0 ≤ -(-(y.1.1 k * m.force y.1.2 k) - m.efficacy k * θ y k * y.1.1 k +
          (y.1.1 k * m.force y.1.2 k - m.removal k * y.1.2 k))
        linarith [hflow hy k]) fun y hy => neg_nonpos.2 (add_nonneg (hy k).1 (hy k).2.1)
    obtain ⟨M, hM⟩ := hS k
    refine ⟨-L - M, (hL.neg.sub hM).congr fun t => ?_⟩
    change - -((x t).1.1 k + (x t).1.2 k) - (x t).1.1 k = (x t).1.2 k
    ring
  have hR (k : Fin n) : ∃ L, Tendsto (fun t => (x t).2.1 k) atTop (𝓝 L) :=
    hlim (count k 2) (m.size k)
      (fun y hy => add_nonneg (mul_nonneg (m.recovery_nonneg k) (hy k).2.1) (hflow hy k).2.1)
      fun y hy => by
        change y.2.1 k ≤ m.size k
        linarith [hy k]
  have hD (k : Fin n) : ∃ L, Tendsto (fun t => (x t).2.2 k) atTop (𝓝 L) :=
    hlim (count k 3) (m.size k)
      (fun y hy => mul_nonneg (m.mortality_nonneg k) (hy k).2.1) fun y hy => by
        change y.2.2 k ≤ m.size k
        linarith [hy k]
  choose s hs using hS
  choose i hi using hI
  choose r hr using hR
  choose d hd using hD
  have hy : Tendsto x atTop (𝓝 ((s, i), (r, d))) :=
    ((tendsto_pi_nhds.2 hs).prodMk_nhds (tendsto_pi_nhds.2 hi)).prodMk_nhds
      ((tendsto_pi_nhds.2 hr).prodMk_nhds (tendsto_pi_nhds.2 hd))
  have hclosed : IsClosed m.box := by
    rw [box_eq_polyhedron]
    exact MathlibExt.Analysis.ODE.isClosed_polyhedron _ _
  have hymem := hclosed.mem_of_tendsto hy ((eventually_ge_atTop (0 : ℝ)).mono hbox)
  -- the limit is a zero of the closed-loop field
  have hzero := MathlibExt.Analysis.ODE.apply_eq_zero_of_tendsto hcurve
    hF.continuous.continuousAt hy
  refine ⟨_, hymem, fun k => ?_, hy⟩
  have h₁ : -(s k * m.force i k) - m.efficacy k * θ ((s, i), (r, d)) k * s k = 0 :=
    congrFun (congrArg (fun z : State n => z.1.1) hzero) k
  have h₂ : s k * m.force i k - m.removal k * i k = 0 :=
    congrFun (congrArg (fun z : State n => z.1.2) hzero) k
  obtain ⟨-, hvac, hrem⟩ := hflow hymem k
  constructor
  · exact (mul_eq_zero.1 (by linarith : m.removal k * i k = 0)).resolve_left (m.removal_pos k).ne'
  · have h : m.efficacy k * (θ ((s, i), (r, d)) k * s k) = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_left (m.efficacy_mem k).1.ne'

end WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
