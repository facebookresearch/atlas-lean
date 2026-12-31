/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Input-to-state stability and the two ISS-Lyapunov inequalities

Comparison functions are controlled only on the nonnegative ray. A compact-ball maximum
bounds the defect in the dissipation inequality. Conversely, the decay rate is unbounded,
so its inverse gives a threshold for the implication form.

See Sontag and Wang, [*On characterizations of the input-to-state stability property*](
https://doi.org/10.1016/0167-6911(94)00050-6), Definitions 2.1–2.2 and Remark 2.4.
Here the decay rate belongs to class K∞ in both forms. This strengthens the class K
condition in Definition 2.2 and permits the inverse used in the remark.
-/

@[expose] public section

open Set Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff Interval

namespace WantedExt.Physics

noncomputable section

/-- Comparison function of class `K`: continuous and strictly increasing on `[0, ∞)` with
`α 0 = 0`, mapping `[0, ∞)` into itself. -/
public def IsClassK (α : ℝ → ℝ) : Prop :=
  ContinuousOn α (Ici 0) ∧ StrictMonoOn α (Ici 0) ∧ α 0 = 0 ∧ ∀ r ∈ Ici 0, 0 ≤ α r

/-- Comparison function of class `K∞`: class `K` with `α r → ∞` as `r → ∞`. -/
public def IsClassKInf (α : ℝ → ℝ) : Prop :=
  IsClassK α ∧ Tendsto α atTop atTop

/-- Comparison function of class `KL`: `β (·, t)` is class `K` for each fixed `t ≥ 0`, and for
each fixed `r ≥ 0`, `β r t` is nonincreasing in `t` and tends to `0` as `t → ∞`. -/
public def IsClassKL (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ici 0, IsClassK (fun r => β r t)) ∧
  (∀ r ∈ Ici 0, Tendsto (fun t => β r t) atTop (nhds 0)) ∧
  (∀ r ∈ Ici 0, AntitoneOn (fun t => β r t) (Ici 0))

/-- Carathéodory solution of `ẋ = f (x, d)` on `[0, ∞)` from `x0`: `x` is continuous on
`[0, ∞)` with `x 0 = x0`, the map `s ↦ f (x s, d s)` is integrable on every `(0, T]`, `x`
satisfies the integral equation `x t = x0 + ∫ s in 0..t, f (x s, d s)` for all `t ≥ 0`, and
the ODE holds almost everywhere. The integral equation rules out singular (Cantor-type)
fake solutions that satisfy the ODE only almost everywhere. -/
public def IsCaratheodorySolution {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x0 : EuclideanSpace ℝ (Fin n)) (d : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 = x0 ∧ ContinuousOn x (Ici 0) ∧
  (∀ T ∈ Ici (0 : ℝ), IntegrableOn (fun s => f (x s, d s)) (Ioc 0 T) volume) ∧
  (∀ t ∈ Ici (0 : ℝ), x t = x0 + ∫ s in (0 : ℝ)..t, f (x s, d s)) ∧
  (∀ᵐ t ∂(volume.restrict (Ici 0)), HasDerivAt x (f (x t, d t)) t)

/-- Input-to-state stability of `ẋ = f (x, d)` with `L∞` disturbances on `[0, ∞)`: there are
`β ∈ KL` and `γ ∈ K` such that for every initial state and every essentially bounded
measurable disturbance, a global Carathéodory solution exists and every such solution
satisfies `‖x t‖ ≤ β ‖x0‖ t + γ ‖d‖∞` for all `t ≥ 0`, where `‖d‖∞` is the essential
supremum on `[0, ∞)`. -/
public def IsInputToStateStable {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ β γ, IsClassKL β ∧ IsClassK γ ∧
    ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ d : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp d ⊤ (volume.restrict (Ici 0)) →
      (∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodorySolution f x0 d x) ∧
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodorySolution f x0 d x →
        ∀ t ∈ Ici 0,
          ‖x t‖ ≤ β ‖x0‖ t + γ (eLpNorm d ⊤ (volume.restrict (Ici 0))).toReal

/-- Smooth ISS-Lyapunov function (implication form): `V` is `C^∞` and nonnegative, sandwiched
between two `K∞` functions of `‖x‖`, with `⟪∇V x, f (x, d)⟫ ≤ -α3 ‖x‖` whenever
`‖x‖ ≥ χ ‖d‖`. -/
public def IsISSLyapunov {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧ (∀ x, 0 ≤ V x) ∧
  ∃ α1 α2 α3 χ : ℝ → ℝ,
    IsClassKInf α1 ∧ IsClassKInf α2 ∧ IsClassKInf α3 ∧ IsClassK χ ∧
    (∀ x, α1 ‖x‖ ≤ V x ∧ V x ≤ α2 ‖x‖) ∧
    ∀ x d, χ ‖d‖ ≤ ‖x‖ → ⟪gradient V x, f (x, d)⟫_ℝ ≤ -α3 ‖x‖

/-- Smooth ISS-Lyapunov function (dissipation form): as in `IsISSLyapunov`, but with
`⟪∇V x, f (x, d)⟫ ≤ -α3 ‖x‖ + σ ‖d‖` for all `x` and `d`. -/
public def IsISSLyapunovDiss {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧ (∀ x, 0 ≤ V x) ∧
  ∃ α1 α2 α3 σ : ℝ → ℝ,
    IsClassKInf α1 ∧ IsClassKInf α2 ∧ IsClassKInf α3 ∧ IsClassK σ ∧
    (∀ x, α1 ‖x‖ ≤ V x ∧ V x ≤ α2 ‖x‖) ∧
    ∀ x d, ⟪gradient V x, f (x, d)⟫_ℝ ≤ -α3 ‖x‖ + σ ‖d‖

end

end WantedExt.Physics

open WantedExt.Physics

namespace InputToStateStability

open Metric
open scoped Pointwise

lemma classK_comp {a b : ℝ → ℝ} (ha : IsClassK a) (hb : IsClassK b) :
    IsClassK (fun r => a (b r)) := by
  have hm : MapsTo b (Ici 0) (Ici 0) := fun _ hr => hb.2.2.2 _ hr
  exact ⟨ha.1.comp hb.1 hm, ha.2.1.comp hb.2.1 hm,
    by simp [hb.2.2.1, ha.2.2.1], fun r hr => ha.2.2.2 _ (hm hr)⟩

lemma classK_add_id {a : ℝ → ℝ} (ha : IsClassK a) :
    IsClassK (fun r => a r + r) := by
  refine ⟨ha.1.add continuousOn_id, ?_, by simp [ha.2.2.1], ?_⟩
  · intro r hr s hs hrs
    exact add_lt_add (ha.2.1 hr hs hrs) hrs
  · exact fun r hr => add_nonneg (ha.2.2.2 r hr) hr

lemma classK_scale {a : ℝ → ℝ} (ha : IsClassK a) {c : ℝ} (hc : 0 < c) :
    IsClassK (fun r => c * a r) := by
  refine ⟨continuousOn_const.mul ha.1, ?_, by simp [ha.2.2.1], ?_⟩
  · intro r hr s hs hrs
    exact mul_lt_mul_of_pos_left (ha.2.1 hr hs hrs) hc
  · exact fun r hr => mul_nonneg hc.le (ha.2.2.2 r hr)

/-- The inverse on the nonnegative ray extends to a class K function. -/
lemma classKInf_inverse {a : ℝ → ℝ} (ha : IsClassKInf a) :
    ∃ b, IsClassK b ∧ ∀ r ∈ Ici 0, a (b r) = r := by
  let A : Ici (0 : ℝ) → Ici (0 : ℝ) := fun z => ⟨a z, ha.1.2.2.2 _ z.2⟩
  have hA : StrictMono A := fun x y h => ha.1.2.1 x.2 y.2 h
  have hsurj : Function.Surjective A := by
    intro y
    have hy : (y : ℝ) ∈ Ici (a 0) := by rw [ha.1.2.2.1]; exact y.2
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Ici ha.1.1 ha.2 hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e := hA.orderIsoOfSurjective A hsurj
  let P : ℝ → Ici (0 : ℝ) := fun r => ⟨max r 0, le_max_right _ _⟩
  let b : ℝ → ℝ := fun r => (e.symm (P r) : ℝ)
  have hright (r : ℝ) (hr : r ∈ Ici 0) : a (b r) = r := by
    have h := congrArg Subtype.val (e.apply_symm_apply (P r))
    exact h.trans (max_eq_left hr)
  refine ⟨b, ⟨?_, ?_, ?_, fun r _ => (e.symm (P r)).2⟩, hright⟩
  · have hp : Continuous P := (continuous_id.max continuous_const).subtype_mk _
    exact (continuous_subtype_val.comp (e.symm.continuous.comp hp)).continuousOn
  · intro r hr s hs hrs
    apply e.symm.strictMono
    change max r 0 < max s 0
    rwa [max_eq_left hr, max_eq_left hs]
  · exact ha.1.2.1.injOn (e.symm (P 0)).2 self_mem_Ici
      ((hright 0 self_mem_Ici).trans ha.1.2.2.1.symm)

/-- The maximum over a closed ball plus its radius is a class K∞ majorant. -/
lemma radial_majorant {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] (F : X → ℝ) (hF : Continuous F) (h0 : F 0 = 0) :
    ∃ b, IsClassKInf b ∧ ∀ x, F x ≤ b ‖x‖ := by
  let G : ℝ → ℝ := fun r => sSup (F '' closedBall (0 : X) r)
  have hc : ContinuousOn G (Ici 0) := by
    have h := (isCompact_closedBall (0 : X) 1).continuous_sSup
      (f := fun (r : ℝ) x => F (r • x)) (hF.comp (continuous_fst.smul continuous_snd))
    apply h.continuousOn.congr
    intro r hr
    dsimp only [G]
    rw [← smul_unitClosedBall_of_nonneg (E := X) hr, ← Set.image_smul, Set.image_image]
  have hm : MonotoneOn G (Ici 0) := by
    intro r hr s _ hrs
    exact csSup_le_csSup ((isCompact_closedBall _ _).image hF).bddAbove
      ⟨F 0, mem_image_of_mem F (mem_closedBall_self hr)⟩
      (image_mono (closedBall_subset_closedBall hrs))
  have hz : G 0 = 0 := by simp [G, h0]
  refine ⟨fun r => G r + r, ⟨⟨hc.add continuousOn_id, ?_, by simp [hz], ?_⟩, ?_⟩, ?_⟩
  · intro r hr s hs hrs
    exact add_lt_add_of_le_of_lt (hm hr hs hrs.le) hrs
  · intro r hr
    exact add_nonneg (hz ▸ hm self_mem_Ici hr hr) hr
  · apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (0 : ℝ)] with r hbr hr
    exact le_add_of_nonneg_of_le (hz ▸ hm self_mem_Ici hr hr) hbr
  · intro x
    refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
    exact le_csSup ((isCompact_closedBall _ _).image hF).bddAbove
      (mem_image_of_mem F (mem_closedBall_zero_iff.mpr le_rfl))

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {V : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Bound the defect on the region where the input dominates. -/
theorem iss_implication_to_dissipation (hf : Continuous f) (h0 : f (0, 0) = 0)
    (h : IsISSLyapunov f V) : IsISSLyapunovDiss f V := by
  obtain ⟨hv, hpos, a₁, a₂, a₃, χ, ha₁, ha₂, ha₃, hχ, hbnd, hdecay⟩ := h
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun p => ⟪gradient V p.1, f p⟫_ℝ + a₃ ‖p.1‖
  have hc : Continuous F := by
    unfold F
    simp_rw [inner_gradient_left]
    exact ((hv.continuous_fderiv_apply (by simp)).comp (continuous_fst.prodMk hf)).add
      (ha₃.1.1.comp_continuous continuous_fst.norm fun _ => norm_nonneg _)
  have hz : F 0 = 0 := by
    change ⟪gradient V 0, f (0, 0)⟫_ℝ + a₃ ‖(0 : EuclideanSpace ℝ (Fin n))‖ = 0
    simp [h0, ha₃.1.2.2.1]
  obtain ⟨B, hB, hmajor⟩ := radial_majorant F hc hz
  let σ : ℝ → ℝ := fun r => B (χ r + r)
  have hσ : IsClassK σ := classK_comp hB.1 (classK_add_id hχ)
  refine ⟨hv, hpos, a₁, a₂, a₃, σ, ha₁, ha₂, ha₃, hσ, hbnd, ?_⟩
  intro x d
  rcases le_total (χ ‖d‖) ‖x‖ with hlarge | hsmall
  · exact le_add_of_le_of_nonneg (hdecay x d hlarge) (hσ.2.2.2 _ (norm_nonneg _))
  · have hχd := hχ.2.2.2 _ (norm_nonneg d)
    have hnorm : ‖(x, d)‖ ≤ χ ‖d‖ + ‖d‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_le_of_nonneg hsmall (norm_nonneg _))
        (le_add_of_nonneg_left hχd)
    have hle : F (x, d) ≤ σ ‖d‖ := (hmajor _).trans
      (hB.1.2.1.monotoneOn (norm_nonneg _) (add_nonneg hχd (norm_nonneg _)) hnorm)
    dsimp [F] at hle
    linarith only [hle]

/-- Above the inverse threshold, half the state decay remains. -/
theorem iss_dissipation_to_implication (h : IsISSLyapunovDiss f V) :
    IsISSLyapunov f V := by
  obtain ⟨hv, hpos, a₁, a₂, a₃, σ, ha₁, ha₂, ha₃, hσ, hbnd, hdecay⟩ := h
  obtain ⟨b, hb, hright⟩ := classKInf_inverse ha₃
  have hhalf : IsClassKInf (fun r => (1 / 2 : ℝ) * a₃ r) := by
    refine ⟨classK_scale ha₃.1 (by norm_num), tendsto_atTop.2 ?_⟩
    intro y
    filter_upwards [ha₃.2.eventually (eventually_ge_atTop (2 * y))] with r hr
    linarith only [hr]
  have hχ := classK_comp hb (classK_scale hσ (show (0 : ℝ) < 2 by norm_num))
  refine ⟨hv, hpos, a₁, a₂, _, _, ha₁, ha₂, hhalf, hχ, hbnd, ?_⟩
  intro x d hxd
  have hposσ := hσ.2.2.2 _ (norm_nonneg d)
  have hle := ha₃.1.2.1.monotoneOn (hχ.2.2.2 _ (norm_nonneg d)) (norm_nonneg x) hxd
  rw [hright _ (mul_nonneg zero_le_two hposσ)] at hle
  linarith only [hle, hdecay x d]

/-- Equivalence of the two decay inequalities for a fixed energy. -/
theorem same_function_equivalence (hf : ContDiff ℝ 1 f) (h0 : f (0, 0) = 0) :
    ∀ V, IsISSLyapunov f V ↔ IsISSLyapunovDiss f V :=
  fun _ => ⟨iss_implication_to_dissipation hf.continuous h0, iss_dissipation_to_implication⟩

end InputToStateStability
