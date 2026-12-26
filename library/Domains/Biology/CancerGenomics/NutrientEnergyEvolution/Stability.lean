/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Chain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stability in the dual graph norm

We compare arbitrary weak solutions under the assumptions of the continuous dependence
statement. The argument does not use existence or any extra energy regularity of the data.
The coefficient in the integral inequality need not be bounded pointwise. Only its time
integral enters the comparison constant.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Stability

open MeasureTheory Set Filter Topology Neumann Kernel Step Compactness LowerBound Chain
open Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Uniform
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

variable {Ω : Set (E 3)} {p : Params} {m : Model p} {r T R : ℝ}

private theorem comparison_factor (M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (g u : ℝ → ℝ) (a : ℝ), 0 ≤ a → Integrable g (time T) →
      (∀ t, 0 ≤ g t) → (∫ t in Ioc 0 T, g t) ≤ M → Integrable (fun t => g t * u t) (time T) →
      (∀ t ∈ Icc 0 T, 0 ≤ u t) → (∀ t ∈ Icc 0 T, u t ≤ a + ∫ s in Ioc 0 t, g s * u s) →
      ∀ t ∈ Icc 0 T, a + (∫ s in Ioc 0 t, g s * u s) ≤ K * a := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * M)
  refine ⟨2 ^ (N+1), by positivity, fun g u a ha hg hp hM hi hu h t ht => ?_⟩
  let G (r) := ∫ s in Ioc 0 r, g s
  let H (r) := a + ∫ s in Ioc 0 r, g s * u s
  have hc : ContinuousOn G (Icc 0 T) := by
    apply intervalIntegral.continuousOn_primitive
    rw [IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]; exact hg
  have mono : MonotoneOn H (Icc 0 T) := by
    intro s hs r hr hsr
    have h₁ : 0 ≤ ∫ x in Ioc s r, g x * u x := integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact mul_nonneg (hp x) (hu x ⟨hs.1.trans hx.1.le, hx.2.trans hr.2⟩))
    rw [difference hi hs.1 hsr hr.2] at h₁
    exact add_le_add le_rfl (sub_nonneg.1 h₁)
  have aux {r s} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T) (hd : G r - G s ≤ 1 / 2) :
      H r ≤ 2 * H s := by
    have hm : volume.restrict (Ioc s r) ≤ time T :=
      Measure.restrict_mono_set _ (Ioc_subset_Ioc hs hr)
    have h₁ : (∫ x in Ioc s r, g x * u x) ≤ ∫ x in Ioc s r, g x * H r := by
      refine integral_mono_ae (hi.mono_measure hm) ((hg.mono_measure hm).mul_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have h₀ : x ∈ Icc 0 T := ⟨hs.trans hx.1.le, hx.2.trans hr⟩
      exact mul_le_mul_of_nonneg_left ((h x h₀).trans
        (mono h₀ ⟨hs.trans hsr, hr⟩ hx.2)) (hp x)
    rw [integral_mul_const, difference hi hs hsr hr, difference hg hs hsr hr] at h₁
    have hpos : 0 ≤ H r := (hu r ⟨hs.trans hsr, hr⟩).trans (h _ ⟨hs.trans hsr, hr⟩)
    have h₂ := mul_le_mul_of_nonneg_right hd hpos
    unfold H G at *
    linarith only [h₁, h₂]
  have hz : G 0 = 0 := by simp [G]
  have ha' : H 0 = a := by simp [H]
  have hb (n : ℕ) (r) (hr : r ∈ Icc 0 T) (hl : G r ≤ n / (2 : ℝ)) : H r ≤ 2 ^ (n+1) * a := by
    induction n generalizing r with
    | zero =>
      have h₁ := aux le_rfl hr.1 hr.2 (by rw [hz]; norm_num at hl ⊢; linarith)
      simpa only [ha', zero_add, pow_one] using h₁
    | succ n ih =>
      rcases le_total (G r) (n / (2 : ℝ)) with h' | h'
      · exact (ih r hr h').trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega)) ha)
      obtain ⟨s, hs, he⟩ := intermediate_value_Icc hr.1
        (hc.mono (Icc_subset_Icc_right hr.2)) (show (n : ℝ) / 2 ∈ Icc (G 0) (G r) from
          ⟨by rw [hz]; positivity, h'⟩)
      have h₁ := aux hs.1 hs.2 hr.2 (by rw [he]; push_cast at hl; linarith)
      have h₂ := ih s ⟨hs.1, hs.2.trans hr.2⟩ he.le
      rw [pow_succ (2 : ℝ) (n+1)]
      linarith only [h₁, h₂]
  have hm : G t ≤ M := (setIntegral_mono_set hg (ae_of_all _ fun x => hp x)
    (Eventually.of_forall (Ioc_subset_Ioc_right ht.2))).trans hM
  exact hb N t ht (by linarith)

variable {u : ℝ → X Ω} {A : ℝ → Fields Ω → ℝ} {k : ℝ → ℝ}

set_option maxHeartbeats 670000 in
-- Compare the negative pivot energy by the integrated law with a moving graph test.
private theorem pivot_step (l : Law Ω T u A k) {g : ℝ → ℝ} {c : ℝ}
    (hg : Integrable g (time T)) (hi : Integrable (fun t => ‖u t‖ ^ 2) (time T))
    (hb : ∀ᵐ t ∂time T, c * ‖u t‖ ^ 2 ≤ A t (pivot Ω (u t)) + g t * ‖pivot Ω (u t)‖ ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖pivot Ω (u t)‖ ^ 2 + 2 * c * (∫ s in Ioc 0 t, ‖u s‖ ^ 2) ≤ ‖pivot Ω (u 0)‖ ^ 2 +
      ∫ s in Ioc 0 t, 2 * g s * ‖pivot Ω (u s)‖ ^ 2 := by
  let v r := pivot Ω (u r)
  have hc : ContinuousOn v (Icc 0 T) := l.pivot_continuous
  let V r := ‖v r‖ ^ 2
  have hV : ContinuousOn V (Icc 0 T) := hc.norm.pow 2
  have h₁ : Integrable (fun r => g r * V r) (time T) := by
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
    refine hg.mul_bdd (c := D) ((hV.mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hD s (Ioc_subset_Icc_self hs)
  rcases ht.1.eq_or_lt with hz | hp
  · simp [← hz]
  let b (t) := g t * V t - c * ‖u t‖ ^ 2
  let R (s) := -(V s) / 2
  let Y (s) := -v s
  have hsub : time t ≤ time T := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
  have hy : MemLp Y 2 (time t) := by
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.neg
    have aux {G : Type} [NormedAddCommGroup G] {y : ℝ → G} (h : ContinuousOn y (Icc 0 T)) :
        AEStronglyMeasurable y (time t) :=
      (h.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
        measurableSet_Ioc
    refine MemLp.of_bound (aux hc.neg) D ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hD s ⟨hs.1.le, hs.2.trans ht.2⟩
  have hle : ∀ᵐ s ∂time t, A s (Y s) ≤ b s := by
    filter_upwards [hb.filter_mono (ae_mono hsub), l.linear.filter_mono (ae_mono hsub)]
      with s hs hl
    have h₀ : A s 0 = 0 := by simpa using hl.2 0 0
    have hh := hl.2 0 (v s)
    rw [h₀, zero_sub] at hh
    unfold Y b V v at *
    linarith only [hs, hh]
  have hs : ∀ᵐ s ∂time t, ∀ r ∈ Icc s t,
      R s ≤ R r + ⟪u s - u r, inclusion Ω (Y s)⟫ + (1 / 2) * ‖pivot Ω (u s - u r)‖ ^ 2 := by
    filter_upwards with s r _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    change R s ≤ R r + ⟪pivot Ω (u s - u r), -v s⟫ + _
    rw [map_sub]
    change -‖v s‖ ^ 2 / 2 ≤ -‖v r‖ ^ 2 / 2 + ⟪v s - v r, -v s⟫ + (1 / 2) * ‖v s - v r‖ ^ 2
    rw [inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      real_inner_comm (v s) (v r)]
    linarith
  have hR : ContinuousOn R (Icc 0 T) := hV.neg.div_const _
  have hi' := hi.mono_measure hsub
  have hg' := h₁.mono_measure hsub
  have hh := reverse_energy hp (l.shorten ht.2) R b Y hy (hg'.sub (hi'.const_mul c))
    hle (by norm_num : (0 : ℝ) < 1/2) hs (by
      intro s hst h₀ a K hK h
      have hn := tendsto_nhdsWithin_iff.2 ⟨h₀, Eventually.of_forall fun n =>
        show s n ∈ Icc 0 T from ⟨(hst n).1, (hst n).2.trans ht.2⟩⟩
      exact le_of_tendsto_of_tendsto ((hR 0 ⟨le_rfl, ht.1.trans ht.2⟩).tendsto.comp hn) hK
        (Eventually.of_forall h))
  unfold b at hh
  rw [integral_sub hg' (hi'.const_mul c), integral_const_mul] at hh
  change V t + _ ≤ V 0 + (∫ s in Ioc 0 t, 2 * g s * V s)
  simp only [mul_assoc (2 : ℝ), integral_const_mul]
  unfold R at hh
  unfold time at hh
  linarith only [hh]

/-- For a path satisfying the graph law with integrable squared spatial norm, assume that
almost everywhere the action against its pivot bounds a positive multiple of the squared norm
from below up to `g` times the squared pivot norm. For nonnegative integrable `g` with integral
at most `M`, the squared pivot norm plus the accumulated squared state norm at every time in
`[0,T]` is bounded by a uniform positive constant times the initial squared pivot norm. -/
theorem pivot_bound (Ω : Set (E 3)) (T M : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∀ (u : ℝ → X Ω) (A : ℝ → Fields Ω → ℝ) (k g : ℝ → ℝ), Law Ω T u A k →
      Integrable g (time T) → (∀ t, 0 ≤ g t) → (∫ t in Ioc 0 T, g t) ≤ M →
      Integrable (fun t => ‖u t‖ ^ 2) (time T) →
      (∀ᵐ t ∂time T, c * ‖u t‖ ^ 2 ≤ A t (pivot Ω (u t)) + g t * ‖pivot Ω (u t)‖ ^ 2) →
      ∀ t ∈ Icc 0 T, ‖pivot Ω (u t)‖ ^ 2 + (∫ s in Ioc 0 t, ‖u s‖ ^ 2) ≤
        C * ‖pivot Ω (u 0)‖ ^ 2 := by
  obtain ⟨K, hK, h⟩ := comparison_factor (T := T) (2 * M)
  refine ⟨K + K / (2 * c), by positivity, fun u A k g l hg hp hM hi hb t ht => ?_⟩
  let V r := ‖pivot Ω (u r)‖ ^ 2
  have hV : ContinuousOn V (Icc 0 T) := l.pivot_continuous.norm.pow 2
  have hG := hg.const_mul 2
  have him : Integrable (fun r => 2 * g r * V r) (time T) := by
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
    refine hG.mul_bdd (c := D) ((hV.mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hD s (Ioc_subset_Icc_self hs)
  have h₁ := h (fun t => 2 * g t) V (V 0) (sq_nonneg _) hG
    (fun r => mul_nonneg (by norm_num) (hp r)) (by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hM (by norm_num)) him
    (fun _ _ => sq_nonneg _) (fun r hr => (le_add_of_nonneg_right
      (mul_nonneg (by positivity : 0 ≤ 2 * c) (integral_nonneg fun _ => sq_nonneg _))).trans
        (pivot_step l hg hi hb hr)) t ht
  have h₂ := (pivot_step l hg hi hb ht).trans h₁
  have he : 0 ≤ ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [add_mul, div_mul_eq_mul_div]
  exact add_le_add ((le_add_of_nonneg_right (mul_nonneg (by positivity) he)).trans h₂)
    ((le_div_iff₀ (by positivity)).2 (by
      rw [mul_comm]
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans h₂))

/-! ## Representatives of arbitrary weak solutions -/

/-- A weak solution with its initial data and all three named spatial gradients. -/
structure Trace (p : Params) (T : ℝ) where
  /-- Initial phase. -/
  f : E 3 → ℝ
  /-- Initial nutrient. -/
  g : E 3 → ℝ
  /-- Phase. -/
  φ : ℝ → E 3 → ℝ
  /-- Nutrient. -/
  σ : ℝ → E 3 → ℝ
  /-- Weak phase gradient. -/
  dφ : Fin 3 → ℝ → E 3 → ℝ
  /-- Weak nutrient gradient. -/
  dσ : Fin 3 → ℝ → E 3 → ℝ
  /-- Weak chemical potential gradient. -/
  dμ : Fin 3 → ℝ → E 3 → ℝ
  /-- The model's weak solution conditions. -/
  weak : p.IsWeakSolution T f g φ σ dφ dσ dμ

/-- The spatial class of a scalar representative, using zero off the `L²` domain. -/
def scalar (Ω : Set (E 3)) (f : E 3 → ℝ) : H Ω := by
  classical
  exact if h : MemLp f 2 (volume.restrict Ω) then h.toLp _ else 0

/-- The spatial class agrees almost everywhere with its representative for `L²` data. -/
theorem scalar_ae {f : E 3 → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    ⇑(scalar Ω f) =ᵐ[volume.restrict Ω] f := by
  classical
  simpa only [scalar, hf, ↓reduceDIte] using hf.coeFn_toLp

/-- On a bounded connected regular `C²` domain the dual norm of any representative of a spatial
`L²` class equals the norm of its image under the adjoint value map, by `Neumann.dual_eq` and
`Neumann.dense`. -/
theorem dual_norm (hΩ : IsBoundedC2Domain Ω) {x : H Ω} {f : E 3 → ℝ}
    (hx : ⇑x =ᵐ[volume.restrict Ω] f) : h1DualNorm Ω f = ‖(value Ω).adjoint x‖ := by
  have hm := (Lp.memLp x).ae_eq hx
  have he : hm.toLp f = x := Lp.ext (hm.coeFn_toLp.trans hx.symm)
  exact (dual_eq (domain hΩ).1 hΩ.2.1 (Neumann.dense hΩ) hm).trans
    (congrArg (fun y => ‖(value Ω).adjoint y‖) he)

private theorem pivot_coord (x : X Ω) (i : Fin 2) :
    pivot Ω x i = (value Ω).adjoint (coord Ω i x) := by
  apply ext_inner_right ℝ
  intro v
  have e (w : Fields Ω) : ⟪w, test i v⟫ = ⟪w i, v⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [test]
  exact (e (pivot Ω x)).symm.trans (((inclusion Ω).adjoint_inner_left (test i v) x).trans
    ((test_inner i v x).trans ((value Ω).adjoint_inner_left v (coord Ω i x)).symm))

/-- On a bounded connected regular `C²` domain the squared pivot norm equals the sum of the
squared scalar dual norms of representatives of the two components. -/
theorem pivot_formula (hΩ : IsBoundedC2Domain Ω) {x : X Ω} {f g : E 3 → ℝ}
    (hf : ⇑(coord Ω 0 x) =ᵐ[volume.restrict Ω] f) (hg : ⇑(coord Ω 1 x) =ᵐ[volume.restrict Ω] g) :
    h1DualNorm Ω f ^ 2 + h1DualNorm Ω g ^ 2 = ‖pivot Ω x‖ ^ 2 := by
  have h : ‖pivot Ω x‖ ^ 2 = ∑ i, ‖pivot Ω x i‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => V Ω) _
  simpa only [Fin.sum_univ_two, pivot_coord, dual_norm hΩ hf, dual_norm hΩ hg] using h.symm

/-- The pivot is injective on the spatial state space of the regular domain. -/
theorem pivot_injective (hΩ : IsBoundedC2Domain Ω) : Function.Injective (pivot Ω) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h (i : Fin 2) : coord Ω i x = 0 := by
    apply separate (domain hΩ).1
    intro ζ hζ
    let v := smooth hΩ.2.1 ⟨ζ, hζ.1⟩
    have he : value Ω v = (test_l2 hζ).toLp _ := Lp.ext
      ((smooth_weak hΩ.2.1 hζ.1).1.coeFn_toLp.trans (test_l2 hζ).coeFn_toLp.symm)
    have h₁ := ((value Ω).adjoint_inner_left v (coord Ω i x)).symm
    simpa only [he, ← pivot_coord, hx, PiLp.zero_apply, inner_zero_left] using h₁
  apply norm_eq_zero.1
  have he := norm_pair x
  rw [h, h, norm_zero] at he
  nlinarith

namespace Trace

variable (w : Trace p T)

/-- Spatial state path. -/
def state (t : ℝ) := pair (scalar p.Ω (w.φ t)) (scalar p.Ω (w.σ t))

/-- Associated chemical potential. -/
def mu (t : ℝ) := p.chemicalPotential (w.φ t) (w.σ t)

/-- The seven flux components. -/
def flux := data p w.φ w.σ w.dφ w.dσ w.dμ

/-- Norm bounds used in continuous dependence. -/
def Bounded (R : ℝ) := p.NormsLE T R w.φ w.σ w.dφ w.dσ w.dμ

/-- At every time in the closed interval the two state components agree almost everywhere in
space with the prescribed fields. -/
theorem state_ae {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⇑(coord p.Ω 0 (w.state t)) =ᵐ[volume.restrict p.Ω] w.φ t ∧
    ⇑(coord p.Ω 1 (w.state t)) =ᵐ[volume.restrict p.Ω] w.σ t := by
  let u := scalar p.Ω (w.φ t)
  let v := scalar p.Ω (w.σ t)
  have e₀ : ⇑(u) =ᵐ[volume.restrict p.Ω] w.φ t := scalar_ae (w.weak.phi_weaklyContinuous.1 t ht)
  have e₁ : ⇑(v) =ᵐ[volume.restrict p.Ω] w.σ t := scalar_ae (w.weak.sigma_weaklyContinuous.1 t ht)
  constructor
  · filter_upwards [coord_ae 0 (w.state t), pair_ae u v, e₀] with a ha hp hc
    exact ha.trans (hp.1.trans hc)
  · filter_upwards [coord_ae 1 (w.state t), pair_ae u v, e₁] with a ha hp hc
    exact ha.trans (hp.2.trans hc)

/-- For positive final time the state at zero agrees almost everywhere in space with the
initial data. -/
theorem initial (hT : 0 < T) :
    ⇑(coord p.Ω 0 (w.state 0)) =ᵐ[volume.restrict p.Ω] w.f ∧
    ⇑(coord p.Ω 1 (w.state 0)) =ᵐ[volume.restrict p.Ω] w.g := by
  obtain ⟨hf, hg⟩ := w.state_ae ⟨le_rfl, hT.le⟩
  exact ⟨hf.trans w.weak.phi_initial, hg.trans w.weak.sigma_initial⟩

/-- The squared spatial norm of the state difference is integrable in time. For every `t ≤ T`
its integral over `(0,t]` equals the cylinder integral of the sum of the two squared field
differences. -/
theorem distance (v : Trace p T) :
    Integrable (fun t => ‖w.state t - v.state t‖ ^ 2) (time T) ∧
    ∀ t ≤ T, (∫ s in Ioc 0 t, ‖w.state s - v.state s‖ ^ 2) =
      ∫ a in Ioo 0 t ×ˢ p.Ω, (w.φ a.1 a.2 - v.φ a.1 a.2) ^ 2 +
        (w.σ a.1 a.2 - v.σ a.1 a.2) ^ 2 := by
  let F (a : ℝ × E 3) := (w.φ a.1 a.2 - v.φ a.1 a.2) ^ 2 + (w.σ a.1 a.2 - v.σ a.1 a.2) ^ 2
  have hi : Integrable F (cylinder p.Ω T) := by
    rw [cylinder_eq]
    exact ((w.weak.phi_mem.1.sub v.weak.phi_mem.1).integrable_sq).add
      (w.weak.sigma_mem.1.sub v.weak.sigma_mem.1).integrable_sq
  have eq : (fun s => ‖w.state s - v.state s‖ ^ 2) =ᵐ[time T]
      fun s => ∫ a in p.Ω, F (s, a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨h₀, h₁⟩ := w.state_ae (Ioc_subset_Icc_self hs)
    obtain ⟨h₂, h₃⟩ := v.state_ae (Ioc_subset_Icc_self hs)
    have he {a b : H p.Ω} {f g : E 3 → ℝ} (ha : ⇑a =ᵐ[volume.restrict p.Ω] f)
        (hb : ⇑b =ᵐ[volume.restrict p.Ω] g) :
        ‖a - b‖ ^ 2 = ∫ x in p.Ω, (f x - g x) ^ 2 := by
      have h := (Lp.coeFn_sub a b).trans (ha.sub hb)
      rw [← real_inner_self_eq_norm_sq, pairing h h]; simp only [Pi.sub_apply, sq]
    rw [norm_pair, map_sub, map_sub, he h₀ h₂, he h₁ h₃]
    exact (integral_add (((Lp.memLp _).ae_eq h₀).sub ((Lp.memLp _).ae_eq h₂)).integrable_sq
      (((Lp.memLp _).ae_eq h₁).sub ((Lp.memLp _).ae_eq h₃)).integrable_sq).symm
  refine ⟨hi.integral_prod_left.congr eq.symm, fun t ht => ?_⟩
  have hsub : cylinder p.Ω t ≤ cylinder p.Ω T := by
    rw [← restrict_slab ht]; exact Measure.restrict_le_self
  rw [← cylinder_eq]
  exact (integral_congr_ae (eq.filter_mono (ae_mono
    (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht))))).trans
    (integral_prod F (hi.mono_measure hsub)).symm

end Trace

/-! ## Graph data at a regular time -/

/-- Graph elements representing the phase, nutrient and chemical potential with their
prescribed weak derivatives almost everywhere in space at one time in the closed interval. -/
structure Slice (w : Trace p T) (t : ℝ) where
  /-- Phase in the graph space. -/
  a : V p.Ω
  /-- Nutrient in the graph space. -/
  b : V p.Ω
  /-- Chemical potential in the graph space. -/
  c : V p.Ω
  /-- Phase value. -/
  phase : ⇑(value p.Ω a) =ᵐ[volume.restrict p.Ω] w.φ t
  /-- Nutrient value. -/
  nutrient : ⇑(value p.Ω b) =ᵐ[volume.restrict p.Ω] w.σ t
  /-- Chemical potential value. -/
  chemical : ⇑(value p.Ω c) =ᵐ[volume.restrict p.Ω] w.mu t
  /-- Phase derivatives. -/
  da : ∀ i, ⇑(grad p.Ω i a) =ᵐ[volume.restrict p.Ω] w.dφ i t
  /-- Nutrient derivatives. -/
  db : ∀ i, ⇑(grad p.Ω i b) =ᵐ[volume.restrict p.Ω] w.dσ i t
  /-- Chemical potential derivatives. -/
  dc : ∀ i, ⇑(grad p.Ω i c) =ᵐ[volume.restrict p.Ω] w.dμ i t
  /-- Time within the closed interval. -/
  time_mem : t ∈ Icc 0 T

/-- Scalar graph norm squared, computed from the named spatial representatives. -/
def graph_sq (Ω : Set (E 3)) (f : ℝ → E 3 → ℝ) (d : Fin 3 → ℝ → E 3 → ℝ) (t : ℝ) :=
  ∫ a in Ω, f t a ^ 2 + ∑ i, d i t a ^ 2

private theorem graph_time {f : ℝ → E 3 → ℝ} {d : Fin 3 → ℝ → E 3 → ℝ}
    (h : IsL2H1 Ω T f d) : Integrable (graph_sq Ω f d) (time T) ∧
    (∫ t in Ioc 0 T, graph_sq Ω f d t) = ∫ w in Ioo 0 T ×ˢ Ω,
      f w.1 w.2 ^ 2 + ∑ i, d i w.1 w.2 ^ 2 := by
  let F (w : ℝ × E 3) := f w.1 w.2 ^ 2 + ∑ i, d i w.1 w.2 ^ 2
  have hi : Integrable F ((time T).prod (volume.restrict Ω)) := by
    change Integrable F (cylinder Ω T)
    rw [cylinder_eq]
    exact h.1.integrable_sq.add (integrable_finsetSum _ fun i _ => (h.2.1 i).integrable_sq)
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← cylinder_eq]
  exact (integral_prod _ hi).symm

namespace Trace

variable (w : Trace p T)

/-- A nonnegative time coefficient containing all three squared graph norms and one. -/
def size (t : ℝ) := 1 + graph_sq p.Ω w.φ w.dφ t + graph_sq p.Ω w.σ w.dσ t +
  graph_sq p.Ω w.mu w.dμ t

/-- The time coefficient is at least one at every time and integrable. -/
theorem size_bound : (∀ t, 1 ≤ w.size t) ∧ Integrable w.size (time T) := by
  constructor
  · have hp (f : ℝ → E 3 → ℝ) (d : Fin 3 → ℝ → E 3 → ℝ) t : 0 ≤ graph_sq p.Ω f d t :=
      integral_nonneg fun _ => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    intro t
    exact ((le_add_of_nonneg_right (hp _ _ _)).trans (le_add_of_nonneg_right
      (hp _ _ _))).trans (le_add_of_nonneg_right (hp _ _ _))
  · exact (((integrable_const (1 : ℝ)).add (graph_time w.weak.phi_mem).1).add
      (graph_time w.weak.sigma_mem).1).add (graph_time w.weak.mu_mem).1

/-- For `T > 0` and a weak solution with norm bound `R`, the time coefficient has integral at
most `T + 3 R`. -/
theorem size_integral (hT : 0 < T) (hb : w.Bounded R) :
    (∫ t in Ioc 0 T, w.size t) ≤ T + 3 * R := by
  obtain ⟨ha, ea⟩ := graph_time w.weak.phi_mem
  obtain ⟨hb', eb⟩ := graph_time w.weak.sigma_mem
  obtain ⟨hc, ec⟩ := graph_time w.weak.mu_mem
  have h₀ : Integrable (fun t => 1 + graph_sq p.Ω w.φ w.dφ t) (time T) :=
    (integrable_const _).add ha
  have h₁ : Integrable (fun t => 1 + graph_sq p.Ω w.φ w.dφ t + graph_sq p.Ω w.σ w.dσ t)
      (time T) := h₀.add hb'
  change Integrable (graph_sq p.Ω w.mu w.dμ) (time T) at hc
  unfold time at h₀ h₁ ha hb' hc
  unfold size
  rw [integral_add h₁ hc, integral_add h₀ hb', integral_add (integrable_const _) ha,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc, sub_zero, max_eq_left hT.le]
  have h2 := ea.trans_le hb.2.1
  have h3 := eb.trans_le hb.2.2.1
  have h4 : (∫ t in Ioc 0 T, graph_sq p.Ω w.mu w.dμ t) ≤ R := ec.trans_le hb.2.2.2
  linarith only [h2, h3, h4]

/-- Almost every time admits graph data with the exact prescribed time coefficient. -/
theorem slices : ∀ᵐ t ∂time T, ∃ s : Slice w t,
    w.size t = 1 + ‖s.a‖ ^ 2 + ‖s.b‖ ^ 2 + ‖s.c‖ ^ 2 := by
  unfold time
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [w.weak.phi_mem.2.2, w.weak.sigma_mem.2.2, w.weak.mu_mem.2.2,
    ae_restrict_mem measurableSet_Ioo] with t ha hb hc ht
  refine ⟨⟨bundle ha, bundle hb, bundle hc, ha.1.coeFn_toLp, hb.1.coeFn_toLp, hc.1.coeFn_toLp,
    fun i => (ha.2 i).1.coeFn_toLp, fun i => (hb.2 i).1.coeFn_toLp,
    fun i => (hc.2 i).1.coeFn_toLp, Ioo_subset_Icc_self ht⟩, ?_⟩
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (1 + ·) (bundle_norm_sq ha).symm)
    (bundle_norm_sq hb).symm) (bundle_norm_sq hc).symm

/-- Each weak solution has a finite common bound for all the stated norms. -/
theorem bounded : ∃ R, w.Bounded R := by
  obtain ⟨a, ha⟩ := w.weak.phi_weaklyContinuous.2.1
  let b := ∫ t in Ioc 0 T, graph_sq p.Ω w.φ w.dφ t
  let c := ∫ t in Ioc 0 T, graph_sq p.Ω w.σ w.dσ t
  let d := ∫ t in Ioc 0 T, graph_sq p.Ω w.mu w.dμ t
  refine ⟨max (max a b) (max c d), fun t ht => (ha ⟨t, ht, rfl⟩).trans
    ((le_max_left a b).trans (le_max_left _ _)), ?_, ?_, ?_⟩
  · exact (graph_time w.weak.phi_mem).2.symm.trans_le ((le_max_right a b).trans (le_max_left _ _))
  · exact (graph_time w.weak.sigma_mem).2.symm.trans_le ((le_max_left c d).trans (le_max_right _ _))
  · exact (graph_time w.weak.mu_mem).2.symm.trans_le ((le_max_right c d).trans (le_max_right _ _))

end Trace

namespace Slice

variable {w : Trace p T} {t : ℝ} (s : Slice w t)

/-- The two potentials of the solution as a pair of graph elements. -/
def potentials (m : Model p) : Fields p.Ω :=
  WithLp.toLp 2 ![s.c, s.b + p.χ • (bundle (isL2WeakGradientOn_const
    m.dom.2.1.measure_lt_top.ne 1) - s.a)]

/-- At a regular slice the two potential values agree almost everywhere in space with the
chemical potential and shifted nutrient. -/
theorem values (m : Model p) :
    ⇑(field p.Ω 0 (s.potentials m)) =ᵐ[volume.restrict p.Ω] w.mu t ∧
    ⇑(field p.Ω 1 (s.potentials m)) =ᵐ[volume.restrict p.Ω]
      fun x => w.σ t x + p.χ * (1 - w.φ t x) := by
  refine ⟨s.chemical, ?_⟩
  let hc := isL2WeakGradientOn_const m.dom.2.1.measure_lt_top.ne 1
  let b := bundle hc
  have h : ⇑(value p.Ω b) =ᵐ[volume.restrict p.Ω] fun _ => 1 := hc.1.coeFn_toLp
  change ⇑(value p.Ω (s.b + p.χ • (b - s.a))) =ᵐ[volume.restrict p.Ω] _
  simp only [map_add, map_smul, map_sub]
  filter_upwards [Lp.coeFn_add (value p.Ω s.b) (p.χ • (value p.Ω b - value p.Ω s.a)),
    Lp.coeFn_smul p.χ (value p.Ω b - value p.Ω s.a), Lp.coeFn_sub (value p.Ω b) (value p.Ω s.a),
    s.phase, s.nutrient, h] with x h₁ h₂ h₃ ha hb hc'
  simp only [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, Pi.sub_apply, ha, hb, hc', smul_eq_mul]

/-- At a regular slice the two gradients agree almost everywhere in space with the diffusion
gradients in the weak formulation. -/
theorem gradients (m : Model p) (i : Fin 3) :
    ⇑(derivative p.Ω 0 i (s.potentials m)) =ᵐ[volume.restrict p.Ω] w.dμ i t ∧
    ⇑(derivative p.Ω 1 i (s.potentials m)) =ᵐ[volume.restrict p.Ω]
      fun x => w.dσ i t x - p.χ * w.dφ i t x := by
  refine ⟨s.dc i, ?_⟩
  let hc := isL2WeakGradientOn_const m.dom.2.1.measure_lt_top.ne 1
  let b := bundle hc
  have h : grad p.Ω i b = 0 := Lp.ext
    ((hc.2 i).1.coeFn_toLp.trans (Lp.coeFn_zero ℝ 2 _).symm)
  change ⇑(grad p.Ω i (s.b + p.χ • (b - s.a))) =ᵐ[volume.restrict p.Ω] _
  simp only [map_add, map_smul, map_sub, h, zero_sub, smul_neg, ← sub_eq_add_neg]
  filter_upwards [Lp.coeFn_sub (grad p.Ω i s.b) (p.χ • grad p.Ω i s.a),
    Lp.coeFn_smul p.χ (grad p.Ω i s.a), s.da i, s.db i] with x hx hy ha hb
  simp only [hx, Pi.sub_apply, hy, Pi.smul_apply, smul_eq_mul, ha, hb]

/-- At a regular slice the local supporting field agrees almost everywhere with the sum of the
interaction and the graph potential pair. -/
theorem represents (m : Model p) : Split.Represents m.D (coeff p) (w.state t)
    (m.L (w.state t) + inclusion p.Ω (s.potentials m)) := by
  obtain ⟨hφ, hσ⟩ := w.state_ae s.time_mem
  obtain ⟨h₀, h₁⟩ := s.values m
  let u := w.state t
  let v := s.potentials m
  filter_upwards [m.local_eq, (coord_ae 0 u).symm.trans hφ, (coord_ae 1 u).symm.trans hσ,
    m.L_ae u hφ, Lp.coeFn_add (m.L u) (inclusion p.Ω v), inclusion_ae v, h₀, h₁]
    with a ha h₀' h₁' he hsum hv hb hc
  change u a 0 = w.φ t a at h₀'
  change u a 1 = w.σ t a at h₁'
  change value p.Ω (v 0) a = w.mu t a at hb
  change value p.Ω (v 1) a = _ at hc
  change m.D.g (coeff p a) (u a) = (m.L u + inclusion p.Ω v) a
  rw [coeff, (ha _).2, hsum, Pi.add_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Split.potentials, he.1, he.2, hv, hb, hc, h₀', h₁',
    Trace.mu, Params.chemicalPotential]
  ring

end Slice

/-! ## The law for weak solutions with constant mobilities -/

namespace Trace

variable (w : Trace p T)

/-- Under the stability assumptions, all seven fluxes are square-integrable. -/
theorem flux_mem (m : Model p) (hr : p.ContinuousDependenceHypotheses r) (i : Term) :
    MemLp (w.flux i) 2 (cylinder p.Ω T) := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  have hφ := w.weak.phi_mem.1
  have hσ := w.weak.sigma_mem.1
  have hμ := w.weak.mu_mem.1
  rw [← cylinder_eq] at hφ hσ hμ
  rcases i with _ | (i | i)
  · obtain ⟨M, hM⟩ := hr.source_bounded
    obtain ⟨L, hl⟩ := hr.source_lipschitz
    have hP : MemLp (fun a => p.P (w.φ a.1 a.2)) ⊤ (cylinder p.Ω T) :=
      memLp_top_of_bound (hl.continuous.comp_aestronglyMeasurable hφ.aestronglyMeasurable)
        M (ae_of_all _ fun _ => hM _)
    exact (hP.mul ((hσ.add (((memLp_const (1 : ℝ)).sub hφ).const_mul p.χ)).sub hμ)
      (r := 2)).neg
  · have h := w.weak.mu_mem.2.1 i
    rw [← cylinder_eq] at h
    simp only [flux, data, hr.mobility_m, one_mul]
    exact h
  · have h := w.weak.sigma_mem.2.1 i
    have h' := w.weak.phi_mem.2.1 i
    rw [← cylinder_eq] at h h'
    simp only [flux, data, hr.mobility_n, one_mul]
    exact h.sub (h'.const_mul p.χ)

/-- Under the continuous dependence hypotheses and for positive final time, every weak solution
satisfies the integrated graph law with its own flux action. -/
theorem law (m : Model p) (hr : p.ContinuousDependenceHypotheses r) (hT : 0 < T) :
    ∃ k, Law p.Ω T w.state (action w.flux) k := by
  have aux (i : Term) : ∃ k : ℝ → ℝ, MemLp k 2 (time T) ∧ ∀ᵐ t ∂time T, ∀ v : Fields p.Ω,
      IntegrableOn (fun a => w.flux i (t, a) * component p.Ω i v a) p.Ω ∧
      |∫ a in p.Ω, w.flux i (t, a) * component p.Ω i v a| ≤ k t * ‖v‖ := by
    obtain ⟨hk, hf⟩ := slice_size (w.flux_mem m hr i)
    refine ⟨_, hk.mul_const ‖component p.Ω i‖, ?_⟩
    filter_upwards [hf] with t ht v
    let y := component p.Ω i v
    have eq : (∫ a in p.Ω, y a ^ 2) = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp only [Real.inner_apply, sq]
    have h := pair_bound ht (Lp.memLp y)
    rw [eq, Real.sqrt_sq (norm_nonneg _)] at h
    refine ⟨ht.integrable_mul (Lp.memLp y), h.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((component p.Ω i).le_opNorm _) (Real.sqrt_nonneg _)
  obtain ⟨k, hk, hl⟩ := action_bound w.flux aux
  exact ⟨k, law_of_balances m.dom (data_mem w.weak)
    (data_balances w.weak hT (fun _ ht => (w.state_ae ht).1) (fun _ ht => (w.state_ae ht).2)) hk hl⟩

/-- State difference at each time. -/
def diff (v : Trace p T) (t : ℝ) := w.state t - v.state t

/-- The difference of the two flux actions. -/
def force (v : Trace p T) (t : ℝ) (y : Fields p.Ω) :=
  action w.flux t y - action v.flux t y

/-- Under the continuous dependence hypotheses and for positive final time the difference of
any two weak solutions satisfies the graph law with the difference of their flux actions. -/
theorem difference_law (v : Trace p T) (m : Model p) (hr : p.ContinuousDependenceHypotheses r)
    (hT : 0 < T) : ∃ k, Law p.Ω T (w.diff v) (w.force v) k := by
  obtain ⟨k, hk⟩ := w.law m hr hT
  obtain ⟨l, hl⟩ := v.law m hr hT
  refine ⟨k+l, hk.mem.add hl.mem, fun y => (hk.fixed y).sub (hl.fixed y), ?_, ?_⟩
  · filter_upwards [hk.linear, hl.linear] with t h₁ h₂
    refine ⟨fun y => ?_, fun y z => ?_⟩
    · rw [Pi.add_apply, add_mul]
      exact (abs_sub _ _).trans (add_le_add (h₁.1 y) (h₂.1 y))
    · simp only [force, h₁.2, h₂.2]; ring
  · intro y t ht
    have hm : time t ≤ time T := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
    have hx := (hk.fixed y).mono_measure hm
    have hy := (hl.fixed y).mono_measure hm
    unfold time at hx hy
    simp only [diff, force, inner_sub_left, hk.balance y t ht, hl.balance y t ht,
      integral_sub hx hy]
    ring

end Trace

set_option maxHeartbeats 550000 in
-- The two inner products expand into the four spatial graph slots of each component.
private theorem field_inner (u v : Fields Ω) : ⟪u, v⟫ = ⟪inclusion Ω u, inclusion Ω v⟫ +
    ((∑ i, ⟪grad Ω i (u 0), grad Ω i (v 0)⟫) +
      ∑ i, ⟪grad Ω i (u 1), grad Ω i (v 1)⟫) := by
  have aux (a b : V Ω) : ⟪a, b⟫ = ⟪value Ω a, value Ω b⟫ + ∑ i, ⟪grad Ω i a, grad Ω i b⟫ := by
    change ⟪a.val, b.val⟫ = _
    rw [PiLp.inner_apply, Fintype.sum_option]; rfl
  have eq (a : Fields Ω) (i) : coord Ω i (inclusion Ω a) = value Ω (a i) :=
    Lp.ext ((coord_ae i _).trans ((inclusion_ae a).mono fun _ h => h i))
  rw [PiLp.inner_apply, Fin.sum_univ_two, inner_pair]
  simp only [aux, eq]
  ring

namespace Slice

variable {w v : Trace p T} {t : ℝ} (s : Slice w t) (u : Slice v t)

/-- The exchange flux as a function of space at this time. -/
def rate (w : Trace p T) (t : ℝ) (a : E 3) := -p.source (w.φ t) (w.σ t) a

/-- At a regular slice the exchange flux equals the proliferation coefficient times the
potential gap almost everywhere in space. -/
theorem rate_eq (m : Model p) : rate w t =ᵐ[volume.restrict p.Ω] fun a =>
    p.P (w.φ t a) * gap p.Ω (s.potentials m) a := by
  obtain ⟨h₀, h₁⟩ := s.values m
  let y := s.potentials m
  have eq : gap p.Ω y = field p.Ω 0 y - field p.Ω 1 y := map_sub (value p.Ω) _ _
  filter_upwards [h₀, h₁, Lp.coeFn_sub (field p.Ω 0 y) (field p.Ω 1 y)] with a ha hb hc
  change rate w t a = p.P (w.φ t a) * gap p.Ω y a
  simp only [rate, Params.source, eq, hc, Pi.sub_apply, y, ha, hb, Trace.mu]
  ring

set_option maxHeartbeats 600000 in
-- The two groups of derivatives and the exchange term use distinct scalar projections.
/-- Under the continuous dependence hypotheses the action at a regular slice is the difference
of the graph and value inner products plus the exchange term. -/
theorem action_eq (m : Model p) (hr : p.ContinuousDependenceHypotheses r) (y : Fields p.Ω) :
    action w.flux t y = ⟪s.potentials m, y⟫ - ⟪inclusion p.Ω (s.potentials m), inclusion p.Ω y⟫ +
      ∫ a in p.Ω, rate w t a * gap p.Ω y a := by
  have h₁ (i) : (∫ a in p.Ω, w.flux (some (.inl i)) (t, a) *
      component p.Ω (some (.inl i)) y a) =
      ⟪grad p.Ω i (s.potentials m 0), grad p.Ω i (y 0)⟫ := by
    have e : ⇑(grad p.Ω i (s.potentials m 0)) =ᵐ[volume.restrict p.Ω] w.dμ i t :=
      (s.gradients m i).1
    rw [pairing e EventuallyEq.rfl]
    simp only [Trace.flux, data, hr.mobility_m, one_mul]; rfl
  have h₂ (i) : (∫ a in p.Ω, w.flux (some (.inr i)) (t, a) *
      component p.Ω (some (.inr i)) y a) =
      ⟪grad p.Ω i (s.potentials m 1), grad p.Ω i (y 1)⟫ := by
    have e : ⇑(grad p.Ω i (s.potentials m 1)) =ᵐ[volume.restrict p.Ω]
        fun a => w.dσ i t a - p.χ * w.dφ i t a := (s.gradients m i).2
    rw [pairing e EventuallyEq.rfl]
    simp only [Trace.flux, data, hr.mobility_n, one_mul]; rfl
  rw [field_inner]
  simp only [action, Fintype.sum_option, Fintype.sum_sum_type, h₁, h₂]
  rw [add_sub_cancel_left, add_comm]
  rfl

/-- The potential pairing contains the full convexity margin up to the smoothing error. -/
theorem pairing_lower (m : Model p) :
    m.D.δ * ‖w.diff v t‖ ^ 2 ≤ ⟪w.diff v t, m.L (w.diff v t)⟫ +
      ⟪w.diff v t, inclusion p.Ω (s.potentials m - u.potentials m)⟫ := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  have h := Split.monotone m.D m.coeff_meas (s.represents m) (u.represents m)
  rw [real_inner_comm, add_sub_add_comm, inner_add_right, ← map_sub, ← map_sub] at h
  exact h

end Slice

/-! ## Third moments of the coefficients -/

private theorem third_from_sixth (hΩ : IsBoundedC2Domain Ω) :
    ∃ C > (0 : ℝ), ∀ v : V Ω, IntegrableOn (fun a => |value Ω v a| ^ 3) Ω ∧
      (∫ a in Ω, |value Ω v a| ^ 3) ≤ C * ‖v‖ ^ 3 := by
  have : IsFiniteMeasure (volume.restrict Ω) := (domain hΩ).2.1
  obtain ⟨C, hc, h⟩ := sixth hΩ
  refine ⟨1 + √(volume.real Ω) * √C, by positivity, fun v => ?_⟩
  let f (a) := |value Ω v a| ^ 3
  have h₆ (a) : f a ^ 2 = value Ω v a ^ 6 := by
    unfold f
    rw [← pow_mul, show 3 * 2 = 6 by decide, (show Even 6 by decide).pow_abs]
  have hi : MemLp f 2 (volume.restrict Ω) := by
    have hm : Measurable f := (continuous_abs.measurable.comp
      (Lp.stronglyMeasurable (value Ω v)).measurable).pow_const 3
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
      ((h v).1.congr (ae_of_all _ fun a => (h₆ a).symm))
  have h₁ := pair_bound (memLp_const (1 : ℝ)) hi
  simp only [one_mul, h₆, one_pow, setIntegral_const, smul_eq_mul, mul_one] at h₁
  refine ⟨hi.integrable (by norm_num), ((le_abs_self _).trans h₁).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h v).2) (Real.sqrt_nonneg _)).trans ?_
  rw [Real.sqrt_mul hc.le, show ‖v‖ ^ 6 = (‖v‖ ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  linarith only [show 0 ≤ ‖v‖ ^ 3 by positivity]

private theorem phase_moment (hΩ : IsBoundedC2Domain Ω) (R : ℝ) (hr : r ∈ Icc (0 : ℝ) (4 / 3)) :
    ∃ C > (0 : ℝ), ∀ (v : V Ω) (B : ℝ), 1 ≤ B → ‖value Ω v‖ ^ 2 ≤ R →
      (r ≤ 2 / 3 ∨ ‖v‖ ≤ B) →
      IntegrableOn (fun a => (|value Ω v a| ^ r) ^ 3) Ω ∧
      (∫ a in Ω, (|value Ω v a| ^ r) ^ 3) ≤ C * B ^ 3 := by
  have : IsFiniteMeasure (volume.restrict Ω) := (domain hΩ).2.1
  obtain ⟨C, hc, h⟩ := sixth hΩ
  let K := volume.real Ω + |R| + √R * √C + 1
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K, hk, fun v B hB hR hb => ?_⟩
  let f (a) := value Ω v a
  let g (a) := (|f a| ^ r) ^ 3
  have h₁ : Measurable f := (Lp.stronglyMeasurable _).measurable
  have hm : AEStronglyMeasurable g (volume.restrict Ω) :=
    (((continuous_abs.measurable.comp h₁).pow_const r).pow_const 3).aestronglyMeasurable
  have hn (a) : 0 ≤ g a := by unfold g; positivity
  have hi := Lp.memLp (value Ω v)
  have h₂ : (∫ a in Ω, f a ^ 2) = ‖value Ω v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp only [sq, f, Real.inner_apply]
  have hB₃ := one_le_pow₀ (n := 3) hB
  have aux (n : ℕ) (hr' : r * 3 ≤ n) (he : Even n) (hi : IntegrableOn (fun a => f a ^ n) Ω)
      (hb : volume.real Ω + (∫ a in Ω, f a ^ n) ≤ K * B ^ 3) :
      IntegrableOn g Ω ∧ (∫ a in Ω, g a) ≤ K * B ^ 3 := by
    have hle (a) : g a ≤ 1 + f a ^ n := by
      unfold g
      rw [← Real.rpow_mul_natCast (abs_nonneg _)]
      push_cast
      rcases le_total |f a| 1 with ha | ha
      · exact (Real.rpow_le_one (abs_nonneg _) ha (mul_nonneg hr.1 (by norm_num))).trans
          (le_add_of_nonneg_right (he.pow_nonneg _))
      · have hl := Real.rpow_le_rpow_of_exponent_le ha hr'
        rw [Real.rpow_natCast, he.pow_abs] at hl
        exact hl.trans (le_add_of_nonneg_left zero_le_one)
    have hj : IntegrableOn (fun a => 1 + f a ^ n) Ω := (integrable_const _).add hi
    have hg := hj.mono' hm (ae_of_all _ fun a => (Real.norm_of_nonneg (hn a)).trans_le (hle a))
    refine ⟨hg, (integral_mono hg hj hle).trans ?_⟩
    rwa [integral_add (integrable_const _) hi, setIntegral_const, smul_eq_mul, mul_one]
  rcases hb with hl | hl
  · refine aux 2 (by push_cast; linarith) (by decide) hi.integrable_sq ?_
    rw [h₂]
    refine le_trans ?_ (le_mul_of_one_le_right hk.le hB₃)
    unfold K
    linarith only [hR, le_abs_self R, mul_nonneg (Real.sqrt_nonneg R) (Real.sqrt_nonneg C)]
  · have h₃ : MemLp (fun a => f a ^ 3) 2 (volume.restrict Ω) := by
      refine (memLp_two_iff_integrable_sq (h₁.pow_const 3).aestronglyMeasurable).2 ?_
      simp only [← pow_mul, Nat.reduceMul]; exact (h v).1
    have he (a) : f a ^ 4 = f a * f a ^ 3 := by ring
    refine aux 4 (by push_cast; linarith [hr.2]) (by decide)
      ((hi.integrable_mul h₃).congr (ae_of_all _ fun a => (he a).symm)) ?_
    have hh : |∫ a in Ω, f a ^ 4| ≤ √R * √(C * B ^ 6) := by
      have hpair := pair_bound (show MemLp f 2 (volume.restrict Ω) from hi) h₃
      simp only [← he, ← pow_mul, Nat.reduceMul, h₂] at hpair
      exact hpair.trans (mul_le_mul (Real.sqrt_le_sqrt hR) (Real.sqrt_le_sqrt
        ((h v).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hl 6) hc.le)))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [Real.sqrt_mul hc.le, show B ^ 6 = (B ^ 3) ^ 2 by ring, Real.sqrt_sq (by linarith)] at hh
    unfold K
    linarith only [(le_abs_self _).trans hh, le_mul_of_one_le_right
      (measureReal_nonneg (μ := volume) (s := Ω)) hB₃, mul_nonneg (abs_nonneg R)
      (show 0 ≤ B ^ 3 from zero_le_one.trans hB₃), hB₃]

/-- One plus the absolute phase values raised to `r` and the absolute value of an extra graph
field. -/
def scale (r : ℝ) (u v w : V Ω) (a : E 3) :=
  1 + |value Ω u a| ^ r + |value Ω v a| ^ r + |value Ω w a|

set_option maxHeartbeats 650000 in
-- Combine the four integrable terms in the scaled cubic estimate.
private theorem scale_bound (hΩ : IsBoundedC2Domain Ω) (R : ℝ) (hr : r ∈ Icc (0 : ℝ) (4 / 3)) :
    ∃ C > (0 : ℝ), ∀ (u v w : V Ω) (B : ℝ), 1 ≤ B → ‖value Ω u‖ ^ 2 ≤ R →
      ‖value Ω v‖ ^ 2 ≤ R → (r ≤ 2 / 3 ∨ ‖u‖ ≤ B ∧ ‖v‖ ≤ B) → ‖w‖ ≤ B →
      AEStronglyMeasurable (scale r u v w) (volume.restrict Ω) ∧
      IntegrableOn (fun a => |scale r u v w a| ^ 3) Ω ∧
      (∫ a in Ω, |scale r u v w a| ^ 3) ≤ (C * B) ^ 3 := by
  have : IsFiniteMeasure (volume.restrict Ω) := (domain hΩ).2.1
  obtain ⟨P, hp, hP⟩ := phase_moment hΩ R hr
  obtain ⟨D, hd, hD⟩ := third_from_sixth hΩ
  let K := 16 * (volume.real Ω + P + P + D) + 1
  have hk : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨K, zero_lt_one.trans_le hk, fun u v w B hb hu hv h₁ hw => ?_⟩
  obtain ⟨hu', h₂⟩ := hP u B hb hu (h₁.imp_right And.left)
  obtain ⟨hv', h₃⟩ := hP v B hb hv (h₁.imp_right And.right)
  obtain ⟨hw', h₄⟩ := hD w
  let g (a) := 1 + (|value Ω u a| ^ r) ^ 3 + (|value Ω v a| ^ r) ^ 3 + |value Ω w a| ^ 3
  have hm (z : V Ω) : Measurable fun a => |value Ω z a| :=
    continuous_abs.measurable.comp (Lp.stronglyMeasurable (value Ω z)).measurable
  have hmeas : Measurable (scale r u v w) :=
    ((measurable_const.add ((hm u).pow_const r)).add ((hm v).pow_const r)).add (hm w)
  have hle {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      |1 + x + y + z| ^ 3 ≤ 16 * (1 + x ^ 3 + y ^ 3 + z ^ 3) := by
    rw [abs_of_nonneg (by positivity), add_assoc (1+x) y z]
    have h := add_pow_le (show 0 ≤ 1 + x by positivity) (add_nonneg hy hz) 3
    have h₁ := add_pow_le (a := (1 : ℝ)) zero_le_one hx 3
    have h₂ := add_pow_le hy hz 3
    norm_num at h h₁ h₂
    linarith only [h, h₁, h₂]
  have hi : IntegrableOn (fun a => 1 + (|value Ω u a| ^ r) ^ 3 + (|value Ω v a| ^ r) ^ 3) Ω :=
    ((integrable_const (μ := volume.restrict Ω) (1 : ℝ)).add hu').add hv'
  have hj : IntegrableOn g Ω := hi.add hw'
  have ha (a) : |scale r u v w a| ^ 3 ≤ 16 * g a := hle (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)
  have hf : IntegrableOn (fun a => |scale r u v w a| ^ 3) Ω := by
    refine (hj.const_mul 16).mono' ((continuous_abs.measurable.comp hmeas).pow_const 3
      ).aestronglyMeasurable ?_
    filter_upwards with a
    exact (Real.norm_of_nonneg (by positivity : 0 ≤ |scale r u v w a| ^ 3)).trans_le (ha a)
  refine ⟨hmeas.aestronglyMeasurable, hf, (integral_mono hf (hj.const_mul _) ha).trans ?_⟩
  have hg : (∫ a in Ω, g a) ≤ (volume.real Ω + P + P + D) * B ^ 3 := by
    have h₅ : IntegrableOn (fun a => 1 + (|value Ω u a| ^ r) ^ 3) Ω := (integrable_const _).add hu'
    unfold g
    rw [integral_add hi hw', integral_add h₅ hv', integral_add (integrable_const _) hu',
      setIntegral_const, smul_eq_mul, mul_one, add_mul, add_mul, add_mul]
    exact add_le_add (add_le_add (add_le_add
      (le_mul_of_one_le_right measureReal_nonneg (one_le_pow₀ hb)) h₂) h₃)
      (h₄.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 3) hd.le))
  rw [integral_const_mul, mul_pow]
  refine (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 16)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ hk (by decide))) (zero_le_one.trans (one_le_pow₀ hb))

/-- Pointwise sum of the magnitudes of the state and its nonlocal image. -/
def envelope (m : Model p) (x : X p.Ω) (a : E 3) := ‖x a‖ + ‖m.L x a‖

private theorem envelope_bound (m : Model p) (x : X p.Ω) :
    MemLp (envelope m x) 2 (volume.restrict p.Ω) ∧
    √(∫ a in p.Ω, envelope m x a ^ 2) ≤ (1 + ‖m.L‖) * ‖x‖ := by
  have hm : MemLp (envelope m x) 2 (volume.restrict p.Ω) :=
    (Lp.memLp x).norm.add (Lp.memLp (m.L x)).norm
  have h₂ (v : X p.Ω) : (∫ a in p.Ω, ‖v a‖ ^ 2) = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp only [real_inner_self_eq_norm_sq]
  have h₁ (v : X p.Ω) : ‖(Lp.memLp v).norm.toLp _‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [← real_inner_self_eq_norm_sq, pairing (Lp.memLp v).norm.coeFn_toLp
      (Lp.memLp v).norm.coeFn_toLp, ← h₂ v]; simp only [sq]
  have he : (∫ a in p.Ω, envelope m x a ^ 2) = ‖hm.toLp _‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, pairing hm.coeFn_toLp hm.coeFn_toLp]; simp only [sq]
  refine ⟨hm, ?_⟩
  rw [he, Real.sqrt_sq (norm_nonneg _), add_mul, one_mul]
  have h := norm_add_le ((Lp.memLp x).norm.toLp _) ((Lp.memLp (m.L x)).norm.toLp _)
  rw [h₁, h₁] at h
  exact h.trans (add_le_add le_rfl (m.L.le_opNorm _))

set_option maxHeartbeats 540000 in
-- The multiplier and the two spatial classes in the envelope use different norms.
private theorem test_product (m : Model p) (R : ℝ) (hr : r ∈ Icc (0 : ℝ) (4 / 3))
    {K : ℝ} (hk : 0 < K) : ∃ C > (0 : ℝ), ∀ (u v w : V p.Ω) (B : ℝ), 1 ≤ B →
      ‖value p.Ω u‖ ^ 2 ≤ R → ‖value p.Ω v‖ ^ 2 ≤ R →
      (r ≤ 2 / 3 ∨ ‖u‖ ≤ B ∧ ‖v‖ ≤ B) → ‖w‖ ≤ B → ∀ (x : X p.Ω) (y : H p.Ω),
      (∀ᵐ a ∂volume.restrict p.Ω, |y a| ≤ K * scale r u v w a * envelope m x a) →
      ∀ z : V p.Ω, |⟪y, value p.Ω z⟫| ≤ C * B * ‖x‖ * ‖z‖ := by
  obtain ⟨D, hd, hD⟩ := scale_bound m.dom R hr
  obtain ⟨L, hl, hL⟩ := multiplier m.dom
  refine ⟨K * (1 + ‖m.L‖) * √L * D, by positivity,
    fun u v w B hb hu hv h₁ hw x y hy z => ?_⟩
  have hB := zero_lt_one.trans_le hb
  obtain ⟨hm, hi, h₃⟩ := hD u v w B hb hu hv h₁ hw
  obtain ⟨ht, h₄⟩ := hL (mul_pos hd hB) hm hi h₃ z
  obtain ⟨he, h₂⟩ := envelope_bound m x
  let f (a) := |scale r u v w a * value p.Ω z a|
  have hf : MemLp f 2 (volume.restrict p.Ω) := by
    simpa only [Real.norm_eq_abs] using ht.norm
  have h₅ : √(∫ a in p.Ω, f a ^ 2) ≤ √L * (D * B) * ‖z‖ := by
    simp only [f, sq_abs]
    refine (Real.sqrt_le_sqrt h₄).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hl.le, Real.sqrt_sq (by positivity),
      Real.sqrt_sq (norm_nonneg _)]
  rw [pairing (a := y) (b := value p.Ω z) EventuallyEq.rfl EventuallyEq.rfl]
  refine (show |∫ a in p.Ω, y a * value p.Ω z a| ≤
      ∫ a in p.Ω, K * (envelope m x a * f a) by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      ((Lp.memLp y).integrable_mul (Lp.memLp (value p.Ω z))).norm
      ((he.integrable_mul hf).const_mul K) ?_)
    filter_upwards [hy] with a ha
    simp only [f, Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans ?_
    have hp : 0 ≤ scale r u v w a := by unfold scale; positivity
    rw [abs_of_nonneg hp]; exact le_of_eq (by ring)).trans ?_
  rw [integral_const_mul]
  have hh := ((le_abs_self _).trans (pair_bound he hf)).trans (mul_le_mul h₂ h₅
    (Real.sqrt_nonneg _) (by positivity))
  exact (mul_le_mul_of_nonneg_left hh hk.le).trans_eq (by ring)

/-! ## Differences of the potentials and exchange terms -/

private theorem pointwise (m : Model p) (hr : p.ContinuousDependenceHypotheses r) :
    ∃ K > (0 : ℝ), ∀ a b c x y z j k d M : ℝ, 0 ≤ M → |a - x| ≤ M → |b - y| ≤ M →
      |j - k| ≤ M → |d| ≤ p.kernelAbsSup →
      c = p.A * deriv p.Ψ a + p.B * d * a - j - p.χ * b →
      z = p.A * deriv p.Ψ x + p.B * d * x - k - p.χ * y →
      let g := b + p.χ * (1 - a)
      let h := y + p.χ * (1 - x)
      let W := 1 + |a| ^ r + |x| ^ r
      |c - z| ≤ K * W * M ∧ |g - h| ≤ K * W * M ∧
      |p.P a * (c - g) - p.P x * (z - h)| ≤ K * (W + |z - h|) * M := by
  obtain ⟨D, hd, hD⟩ := hr.derivative_lipschitz
  obtain ⟨P, hP⟩ := hr.source_bounded
  obtain ⟨L, hL⟩ := hr.source_lipschitz
  have hp := (abs_nonneg _).trans (hP 0)
  let H := |p.A| * D + |p.B| * p.kernelAbsSup + |p.χ| + 2
  have hM' := (mass m.dom m.ker).1
  have hH : 0 < H := by unfold H; positivity
  let K := H + 2 * P * H + (L : ℝ)
  have hK : H ≤ K := (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * P * H)).trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ (L : ℝ)))
  refine ⟨K, hH.trans_le hK, ?_⟩
  intro a b c x y z j k d M hM hax hby hjk hdd h₁ h₂ g h W
  have hw : 1 ≤ W := by
    unfold W
    exact (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg a) r)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg x) r))
  have hw' := zero_le_one.trans hw
  have hmw := le_mul_of_one_le_left hM hw
  have h₀ : |c-z| ≤ H * W * M := by
    have he : c-z = p.A * (deriv p.Ψ a - deriv p.Ψ x) + p.B * d * (a-x) - (j-k) -
        p.χ * (b-y) := by rw [h₁, h₂]; ring
    have hl : |p.A * (deriv p.Ψ a - deriv p.Ψ x)| ≤ |p.A| * (D * W * M) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hD a x).trans
        (mul_le_mul_of_nonneg_left hax (mul_nonneg hd.le hw'))) (abs_nonneg _)
    have hr : |p.B * d * (a - x)| ≤ |p.B| * p.kernelAbsSup * (W*M) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdd (abs_nonneg _)) (hax.trans hmw)
        (abs_nonneg _) (by positivity)
    have hχ : |p.χ * (b-y)| ≤ |p.χ| * (W*M) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hby.trans hmw) (abs_nonneg _)
    rw [he]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hl hr)) hjk)) hχ).trans ?_)
    unfold H
    linarith only [hmw, hM]
  have h₃ : |g-h| ≤ H * W * M := by
    have he : g-h = b-y - p.χ * (a-x) := by unfold g h; ring
    rw [he]
    refine (abs_sub _ _).trans ((add_le_add hby (show |p.χ * (a-x)| ≤ |p.χ| * (W*M) by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hax.trans hmw) (abs_nonneg _))).trans ?_)
    unfold H
    linarith only [hmw, hM, mul_nonneg (mul_nonneg (abs_nonneg p.A) hd.le) (mul_nonneg hw' hM),
      mul_nonneg (mul_nonneg (abs_nonneg p.B) hM') (mul_nonneg hw' hM)]
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hw') hM
  refine ⟨h₀.trans ht, h₃.trans ht, ?_⟩
  have he : p.P a * (c - g) - p.P x * (z - h) =
      p.P a * ((c-z) - (g-h)) + (p.P a - p.P x) * (z-h) := by ring
  have hL' : |p.P a - p.P x| ≤ (L : ℝ) * M := by
    have h := hL.dist_le_mul a x
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hax (by positivity))
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul (hP _) ((abs_sub _ _).trans (add_le_add h₀ h₃))
    (abs_nonneg _) hp) (mul_le_mul_of_nonneg_right hL' (abs_nonneg _))).trans ?_
  have hc : 2 * P * H ≤ K := (le_add_of_nonneg_left hH.le).trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ (L : ℝ)))
  have hl : (L : ℝ) ≤ K := le_add_of_nonneg_left (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hw' hM),
    mul_le_mul_of_nonneg_right hl (mul_nonneg (abs_nonneg (z-h)) hM)]

namespace Slice

variable {w v : Trace p T} {t : ℝ} (s : Slice w t) (u : Slice v t)

/-- Difference of the chemical and nutrient potentials in the graph. -/
def jump (m : Model p) := s.potentials m 0 - s.potentials m 1

/-- At a regular slice the jump represents the potential gap almost everywhere in space. -/
theorem jump_ae (m : Model p) : ⇑(value p.Ω (s.jump m)) =ᵐ[volume.restrict p.Ω]
    fun a => w.mu t a - (w.σ t a + p.χ * (1 - w.φ t a)) := by
  obtain ⟨ha, hb⟩ := s.values m
  let v := s.potentials m
  rw [jump, map_sub]
  exact (Lp.coeFn_sub _ _).trans (ha.sub hb)

include s in
/-- Under the continuous dependence hypotheses the exchange field at a regular slice is
square-integrable. -/
theorem rate_mem (m : Model p) (hr : p.ContinuousDependenceHypotheses r) :
    MemLp (rate w t) 2 (volume.restrict p.Ω) := by
  obtain ⟨M, hM⟩ := hr.source_bounded
  obtain ⟨L, hL⟩ := hr.source_lipschitz
  have hm : MemLp (fun a => p.P (w.φ t a)) ⊤ (volume.restrict p.Ω) :=
    memLp_top_of_bound (hL.continuous.comp_aestronglyMeasurable
      (w.weak.phi_weaklyContinuous.1 _ s.time_mem).aestronglyMeasurable) M
      (ae_of_all _ fun _ => hM _)
  exact (hm.mul (Lp.memLp (gap p.Ω (s.potentials m))) (r := 2)).ae_eq (s.rate_eq m).symm

set_option maxHeartbeats 800000 in
-- Combine the three scalar differences on a common full-measure set of representatives.
private theorem diff_values (m : Model p) (hr : p.ContinuousDependenceHypotheses r) :
    ∃ K > (0 : ℝ), ∀ {w v : Trace p T} {t : ℝ} (s : Slice w t) (u : Slice v t),
    ∀ᵐ a ∂volume.restrict p.Ω,
      (∀ j, |field p.Ω j (s.potentials m - u.potentials m) a| ≤
        K * scale r s.a u.a 0 a * envelope m (w.diff v t) a) ∧
      |(scalar p.Ω (rate w t) - scalar p.Ω (rate v t)) a| ≤
        K * scale r s.a u.a (u.jump m) a * envelope m (w.diff v t) a := by
  obtain ⟨K, hk, h⟩ := pointwise m hr
  refine ⟨K, hk, ?_⟩
  intro w v t s u
  let d := w.diff v t
  let Y := s.potentials m - u.potentials m
  let G (w : Trace p T) (x : E 3) := w.σ t x + p.χ * (1 - w.φ t x)
  have coord_rep (i : Fin 2) (f g : E 3 → ℝ)
      (hf : ⇑(coord p.Ω i (w.state t)) =ᵐ[volume.restrict p.Ω] f)
      (hg : ⇑(coord p.Ω i (v.state t)) =ᵐ[volume.restrict p.Ω] g) :
      ∀ᵐ a ∂volume.restrict p.Ω, |f a - g a| ≤ envelope m d a := by
    filter_upwards [(coord_ae i _).symm.trans hf, (coord_ae i _).symm.trans hg,
      Lp.coeFn_sub (w.state t) (v.state t)] with a ha hb he
    have eq : d a i = f a - g a := by
      change (w.state t - v.state t) a i = _
      rw [he, Pi.sub_apply, PiLp.sub_apply, ha, hb]
    rw [← eq]
    exact (PiLp.norm_apply_le (d a) i).trans (le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨h₁, h₂⟩ := w.state_ae s.time_mem
  obtain ⟨h₃, h₄⟩ := v.state_ae u.time_mem
  have hL : ∀ᵐ a ∂volume.restrict p.Ω,
      |p.B * p.kernelConv (w.φ t) a - p.B * p.kernelConv (v.φ t) a| ≤ envelope m d a := by
    have eq : m.L d = m.L (w.state t) - m.L (v.state t) := map_sub _ _ _
    filter_upwards [m.L_ae _ h₁, m.L_ae _ h₃, Lp.coeFn_sub (m.L (w.state t)) (m.L (v.state t))]
      with a ha hb he
    have e : m.L d a 0 = p.B * p.kernelConv (w.φ t) a - p.B * p.kernelConv (v.φ t) a := by
      rw [eq, he, Pi.sub_apply, PiLp.sub_apply, ha.1, hb.1]
    rw [← e]
    exact (PiLp.norm_apply_le (m.L d a) 0).trans (le_add_of_nonneg_left (norm_nonneg (d a)))
  have hY (j : Fin 2) : ⇑(field p.Ω j Y) =ᵐ[volume.restrict p.Ω]
      fun a => field p.Ω j (s.potentials m) a - field p.Ω j (u.potentials m) a := by
    unfold Y; rw [map_sub]; exact Lp.coeFn_sub _ _
  have h₀ : ⇑(value p.Ω 0) =ᵐ[volume.restrict p.Ω] fun _ => 0 := by
    rw [map_zero]; exact Lp.coeFn_zero _ _ _
  have hs := (Lp.coeFn_sub _ _).trans
    ((scalar_ae (s.rate_mem m hr)).sub (scalar_ae (u.rate_mem m hr)))
  filter_upwards [coord_rep 0 _ _ h₁ h₃, coord_rep 1 _ _ h₂ h₄, hL,
    ae_restrict_mem (domain m.dom).1.measurableSet, s.phase, u.phase, h₀,
    (s.values m).1, (s.values m).2, (u.values m).1, (u.values m).2,
    ae_all_iff.2 hY, hs, u.jump_ae m] with a hf hg hl ha hx hy hz hc hd hc' hd' he hR hJ
  have hmass := ((mass m.dom m.ker).2 a ha).2
  have eq := h (w.φ t a) (w.σ t a) (w.mu t a) (v.φ t a) (v.σ t a) (v.mu t a)
    _ _ (p.kernelMass a) (envelope m d a) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    hf hg hl (hmass.1.trans hmass.2) rfl rfl
  constructor
  · intro j
    change |field p.Ω j Y a| ≤ K * scale r s.a u.a 0 a * envelope m d a
    rw [he j]
    simp only [scale, hx, hy, hz, abs_zero, add_zero]
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · rw [hc, hc']; exact eq.1
    · rw [hd, hd']; exact eq.2.1
  · have hr' (w : Trace p T) : rate w t a = p.P (w.φ t a) * (w.mu t a - G w a) := by
      unfold rate Params.source Trace.mu G; ring
    simp only [hR, Pi.sub_apply, hr', scale, hx, hy, hJ]
    exact eq.2.2

end Slice

namespace Slice

variable {w v : Trace p T} {t : ℝ} (s : Slice w t) (u : Slice v t)

/-- The bound on phase second moments gives the same bound for the graph value. -/
theorem phase_sq (hb : w.Bounded R) : ‖value p.Ω s.a‖ ^ 2 ≤ R := by
  have h := pairing s.phase s.phase
  simp only [real_inner_self_eq_norm_sq, ← sq] at h
  exact h.trans_le (hb.1 t s.time_mem)

/-- Under the continuous dependence hypotheses, take two solutions with norm bound `R` and
regular slices at the same time. For `B ≥ 1`, require both phase graph norms to be at most `B`
unless `r ≤ 2/3`. Each potential difference paired with a scalar graph test is bounded in
absolute value by `C B` times the state difference norm and the test norm. The same bound holds
for the exchange difference if the second potential gap has graph norm at most `B`. -/
theorem test_estimates (m : Model p) (hr : p.ContinuousDependenceHypotheses r) (R : ℝ) :
    ∃ C > (0 : ℝ), ∀ {w v : Trace p T} {t : ℝ} (s : Slice w t) (u : Slice v t),
      w.Bounded R → v.Bounded R → ∀ B ≥ (1 : ℝ),
      (r ≤ 2 / 3 ∨ ‖s.a‖ ≤ B ∧ ‖u.a‖ ≤ B) →
      (∀ j z, |⟪field p.Ω j (s.potentials m - u.potentials m), value p.Ω z⟫| ≤
        C * B * ‖w.diff v t‖ * ‖z‖) ∧
      (‖u.jump m‖ ≤ B → ∀ z, |⟪scalar p.Ω (rate w t) - scalar p.Ω (rate v t), value p.Ω z⟫| ≤
        C * B * ‖w.diff v t‖ * ‖z‖) := by
  obtain ⟨K, hk, hK⟩ := diff_values (T := T) m hr
  obtain ⟨C, hc, hC⟩ := test_product m R hr.exponent hk
  refine ⟨C, hc, ?_⟩
  intro w v t s u hw hv B hb h
  have hm := hC s.a u.a
  have hf := hK s u
  constructor
  · intro j
    exact hm 0 B hb (s.phase_sq hw) (u.phase_sq hv) h
      (by rw [norm_zero]; exact zero_le_one.trans hb) (w.diff v t) _ (hf.mono fun a ha => ha.1 j)
  · intro hj
    exact hm (u.jump m) B hb (s.phase_sq hw) (u.phase_sq hv) h hj
      (w.diff v t) _ (hf.mono fun _ ha => ha.2)

set_option maxHeartbeats 1200000 in
-- Identify both scalar projections of the pivot and the graph potential difference.
private theorem force_eq (m : Model p) (hr : p.ContinuousDependenceHypotheses r) :
    let y := pivot p.Ω (w.diff v t)
    let Y := s.potentials m - u.potentials m
    w.force v t y = ⟪w.diff v t, inclusion p.Ω Y⟫ -
      (⟪field p.Ω 0 Y, value p.Ω (y 0)⟫ + ⟪field p.Ω 1 Y, value p.Ω (y 1)⟫) +
      ⟪scalar p.Ω (rate w t) - scalar p.Ω (rate v t), value p.Ω (y 0 - y 1)⟫ := by
  let x := w.diff v t
  let y := pivot p.Ω x
  let Y := s.potentials m - u.potentials m
  have hp : ⟪Y, y⟫ = ⟪x, inclusion p.Ω Y⟫ := (real_inner_comm y Y).trans
    ((inclusion p.Ω).adjoint_inner_left Y x)
  have hv : ⟪inclusion p.Ω Y, inclusion p.Ω y⟫ =
      ⟪field p.Ω 0 Y, value p.Ω (y 0)⟫ + ⟪field p.Ω 1 Y, value p.Ω (y 1)⟫ := by
    have he (a : Fields p.Ω) i : coord p.Ω i (inclusion p.Ω a) = value p.Ω (a i) :=
      Lp.ext ((coord_ae i _).trans ((inclusion_ae a).mono fun _ h => h i))
    rw [inner_pair]; simp only [he]; rfl
  have hg (f : E 3 → ℝ) (hf : MemLp f 2 (volume.restrict p.Ω)) :
      ⟪scalar p.Ω f, value p.Ω (y 0 - y 1)⟫ = ∫ a in p.Ω, f a * gap p.Ω y a :=
    pairing (scalar_ae hf) (b := gap p.Ω y) EventuallyEq.rfl
  have hg' := hg _ (s.rate_mem m hr)
  have hg'' := hg _ (u.rate_mem m hr)
  have he : ⟪Y, y⟫ - ⟪inclusion p.Ω Y, inclusion p.Ω y⟫ +
      ⟪scalar p.Ω (rate w t) - scalar p.Ω (rate v t), value p.Ω (y 0 - y 1)⟫ =
      w.force v t y := by
    simp only [Trace.force, Y, s.action_eq m hr, u.action_eq m hr, map_sub (inclusion p.Ω),
      inner_sub_left, hg', hg'']
    ring
  exact he.symm.trans (congrArg (· + _) (congrArg₂ (· - ·) hp hv))

private theorem jump_norm (m : Model p) : ∃ D ≥ (1 : ℝ), ∀ {w : Trace p T} {t : ℝ} (s : Slice w t)
    (B : ℝ), 1 ≤ B → ‖s.a‖ ≤ B → ‖s.b‖ ≤ B → ‖s.c‖ ≤ B → ‖s.jump m‖ ≤ D * B := by
  let b := bundle (isL2WeakGradientOn_const m.dom.2.1.measure_lt_top.ne 1)
  have he : 0 ≤ |p.χ| * (‖b‖ + 1) := by positivity
  refine ⟨2 + |p.χ| * (‖b‖ + 1), by linarith only [he], ?_⟩
  intro w t s B hB ha hb hc
  change ‖s.c - (s.b + p.χ • (b - s.a))‖ ≤ _
  have h₁ := (norm_sub_le b s.a).trans (add_le_add
    (le_mul_of_one_le_right (norm_nonneg b) hB) ha)
  have h₂ := (norm_add_le s.b (p.χ • (b - s.a))).trans (add_le_add hb
    ((norm_smul p.χ (b - s.a)).trans_le (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))))
  refine ((norm_sub_le _ _).trans (add_le_add hc h₂)).trans_eq ?_
  rw [Real.norm_eq_abs]; ring

set_option maxHeartbeats 950000 in
-- The adjoint acts on the difference of the chemical-potential graph projections.
/-- Under the continuous dependence hypotheses with `r ≤ 2/3`, for solutions with a common norm
bound `R`, the squared dual norm of the chemical potential difference is bounded at almost
every time by a uniform positive constant times the squared state difference norm. -/
theorem chemical_bound (m : Model p) (hr : p.ContinuousDependenceHypotheses r) (R : ℝ) :
    ∃ K > (0 : ℝ), ∀ w v : Trace p T, w.Bounded R → v.Bounded R → r ≤ 2 / 3 →
      ∀ᵐ t ∂time T, h1DualNorm p.Ω (w.mu t - v.mu t) ^ 2 ≤ K * ‖w.diff v t‖ ^ 2 := by
  obtain ⟨C, hc, hC⟩ := test_estimates (T := T) m hr R
  refine ⟨C ^ 2, sq_pos_of_pos hc, fun w v hw hv hlow => ?_⟩
  filter_upwards [w.slices, v.slices] with t ht ht'
  obtain ⟨s, -⟩ := ht
  obtain ⟨u, -⟩ := ht'
  let f := field p.Ω 0 (s.potentials m - u.potentials m)
  have he : ⇑f =ᵐ[volume.restrict p.Ω] w.mu t - v.mu t := by
    unfold f; rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans ((s.values m).1.sub (u.values m).1)
  let y := (value p.Ω).adjoint f
  have h : ‖y‖ ^ 2 ≤ C * ‖w.diff v t‖ * ‖y‖ := by
    have ht := (hC s u hw hv 1 le_rfl (Or.inl hlow)).1 0 y
    rw [mul_one] at ht
    rw [← real_inner_self_eq_norm_sq]
    exact ((value p.Ω).adjoint_inner_left y f).trans_le ((le_abs_self _).trans ht)
  rw [dual_norm m.dom he, ← mul_pow]
  change ‖y‖ ^ 2 ≤ _
  rcases eq_or_ne y 0 with hy | hy
  · rw [hy, norm_zero, zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
  · exact pow_le_pow_left₀ (norm_nonneg _)
      (le_of_mul_le_mul_right (by rwa [← sq]) (norm_pos_iff.2 hy)) 2

set_option maxHeartbeats 800000 in
-- The graph projections and the squared time coefficient occur together in the estimate.
/-- Under the continuous dependence hypotheses, for two solutions with norm bound `R`, the
action against the pivot of the difference controls one quarter of the convexity margin times
the squared state difference norm at almost every time. The error is bounded by a uniform
constant times the sum of the two size functions times the squared pivot norm. -/
theorem force_lower (m : Model p) (hr : p.ContinuousDependenceHypotheses r) (R : ℝ) :
    ∃ K > (0 : ℝ), ∀ w v : Trace p T, w.Bounded R → v.Bounded R → ∀ᵐ t ∂time T,
      m.D.δ / 4 * ‖w.diff v t‖ ^ 2 ≤ w.force v t (pivot p.Ω (w.diff v t)) +
        K * (w.size t + v.size t) * ‖pivot p.Ω (w.diff v t)‖ ^ 2 := by
  obtain ⟨C, hc, hC⟩ := test_estimates (T := T) m hr R
  obtain ⟨D, hd, hD⟩ := jump_norm (T := T) m
  obtain ⟨E, hE, h⟩ := interaction_error m
  have hδ := m.D.pos
  refine ⟨E + (4*C*D) ^ 2 / m.D.δ, by positivity, fun w v hw hv => ?_⟩
  filter_upwards [w.slices, v.slices] with t ht ht'
  obtain ⟨s, hs⟩ := ht
  obtain ⟨u, hu⟩ := ht'
  let d := w.diff v t
  let y := pivot p.Ω d
  let S := w.size t + v.size t
  let B := D * √S
  have hw' := w.size_bound.1 t
  have hv' := v.size_bound.1 t
  have hs₁ : 1 ≤ S := by unfold S; linarith
  have hs₀ := zero_le_one.trans hs₁
  have hB : 1 ≤ √S := Real.le_sqrt_of_sq_le (by simpa using hs₁)
  have hB' : √S ≤ B := le_mul_of_one_le_left (Real.sqrt_nonneg _) hd
  have ha : ‖s.a‖ ≤ √S := Real.le_sqrt_of_sq_le (by
    unfold S; linarith only [hs, hv', sq_nonneg ‖s.b‖, sq_nonneg ‖s.c‖])
  have ha' : ‖u.a‖ ≤ √S := Real.le_sqrt_of_sq_le (by
    unfold S; linarith only [hu, hw', sq_nonneg ‖u.b‖, sq_nonneg ‖u.c‖])
  have hb' : ‖u.b‖ ≤ √S := Real.le_sqrt_of_sq_le (by
    unfold S; linarith only [hu, hw', sq_nonneg ‖u.a‖, sq_nonneg ‖u.c‖])
  have hc' : ‖u.c‖ ≤ √S := Real.le_sqrt_of_sq_le (by
    unfold S; linarith only [hu, hw', sq_nonneg ‖u.a‖, sq_nonneg ‖u.b‖])
  obtain ⟨ha₁, ha₂⟩ := hC s u hw hv B (hB.trans hB')
    (Or.inr ⟨ha.trans hB', ha'.trans hB'⟩)
  have hp : 0 ≤ C * B * ‖d‖ := mul_nonneg (mul_nonneg hc.le
    (zero_le_one.trans (hB.trans hB'))) (norm_nonneg _)
  have he₀ := (le_abs_self _).trans ((ha₁ 0 (y 0)).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y 0) hp))
  have he₁ := (le_abs_self _).trans ((ha₁ 1 (y 1)).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y 1) hp))
  have he₂ := (neg_le_abs _).trans ((ha₂ (hD u _ hB ha' hb' hc') (y 0 - y 1)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (PiLp.norm_apply_le y 0) (PiLp.norm_apply_le y 1))) hp))
  have hforce : m.D.δ / 2 * ‖d‖ ^ 2 ≤ w.force v t y + E * ‖y‖ ^ 2 + 4 * C * B * ‖d‖ * ‖y‖ := by
    have h₁ := s.pairing_lower u m
    have h₂ := h d
    have h₃ := s.force_eq u m hr
    dsimp only at h₃
    unfold y d at *
    linarith only [he₀, he₁, he₂, h₁, h₂, h₃]
  have hy : 4 * C * B * ‖d‖ * ‖y‖ ≤ m.D.δ / 4 * ‖d‖ ^ 2 +
      (4*C*D) ^ 2 / m.D.δ * S * ‖y‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ hδ
    rw [mul_add, ← mul_assoc m.D.δ _ (‖y‖ ^ 2), ← mul_assoc m.D.δ _ S,
      mul_div_cancel₀ _ hδ.ne']
    have hh := sq_nonneg (m.D.δ / 2 * ‖d‖ - 4 * C * D * √S * ‖y‖)
    have e : m.D.δ * (4 * C * B * ‖d‖ * ‖y‖) ≤ m.D.δ * (m.D.δ / 4 * ‖d‖ ^ 2) +
        (4 * C * D) ^ 2 * (√S) ^ 2 * ‖y‖ ^ 2 := by
      unfold B; linarith only [hh]
    rwa [Real.sq_sqrt hs₀] at e
  change m.D.δ / 4 * ‖d‖ ^ 2 ≤ w.force v t y + (E + (4*C*D)^2 / m.D.δ) * S * ‖y‖ ^ 2
  linarith only [hforce, hy, mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hE.le hs₁) (sq_nonneg ‖y‖)]

end Slice

/-! ## Integrated continuous dependence and uniqueness -/

namespace Trace

variable (w v : Trace p T)

/-- On the bounded connected regular `C²` domain and for `T > 0`, the initial squared pivot
norm of the difference equals the sum of the squared dual norms of the initial field
differences. -/
theorem initial_norm (hΩ : IsBoundedC2Domain p.Ω) (hT : 0 < T) :
    ‖pivot p.Ω (w.diff v 0)‖ ^ 2 =
      h1DualNorm p.Ω (w.f - v.f) ^ 2 + h1DualNorm p.Ω (w.g - v.g) ^ 2 := by
  obtain ⟨ha, hb⟩ := w.initial hT
  obtain ⟨hc, hd⟩ := v.initial hT
  symm
  refine pivot_formula hΩ ?_ ?_
  · rw [diff, map_sub]; exact (Lp.coeFn_sub _ _).trans (ha.sub hc)
  · rw [diff, map_sub]; exact (Lp.coeFn_sub _ _).trans (hb.sub hd)

/-- On the bounded connected regular `C²` domain, at each time in `[0,T]` the squared pivot
norm of the difference equals the sum of the squared scalar dual norms of the two field
differences. -/
theorem time_norm (hΩ : IsBoundedC2Domain p.Ω) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖pivot p.Ω (w.diff v t)‖ ^ 2 =
      h1DualNorm p.Ω (w.φ t - v.φ t) ^ 2 + h1DualNorm p.Ω (w.σ t - v.σ t) ^ 2 := by
  obtain ⟨ha, hb⟩ := w.state_ae ht
  obtain ⟨hc, hd⟩ := v.state_ae ht
  symm
  refine pivot_formula hΩ ?_ ?_
  · rw [diff, map_sub]; exact (Lp.coeFn_sub _ _).trans (ha.sub hc)
  · rw [diff, map_sub]; exact (Lp.coeFn_sub _ _).trans (hb.sub hd)

/-- On the bounded connected regular `C²` domain, the squared dual norm of the chemical
potential difference of two weak solutions is integrable in time. -/
theorem chemical_integrable (hΩ : IsBoundedC2Domain p.Ω) :
    Integrable (fun t => h1DualNorm p.Ω (w.mu t - v.mu t) ^ 2) (time T) := by
  let f (a : ℝ × E 3) := w.mu a.1 a.2 - v.mu a.1 a.2
  have h : MemLp f 2 (cylinder p.Ω T) := by
    rw [cylinder_eq]; exact w.weak.mu_mem.1.sub v.weak.mu_mem.1
  obtain ⟨L, hL⟩ := fubini p.Ω T
  let b := L (h.toLp _)
  have hm := ((Lp.memLp b).continuousLinearMap_comp (value p.Ω).adjoint).norm.integrable_sq
  apply hm.congr
  filter_upwards [hL (h.toLp _), Measure.ae_ae_of_ae_prod h.coeFn_toLp] with t ht ht'
  have he : ⇑(b t) =ᵐ[volume.restrict p.Ω] w.mu t - v.mu t := ht.trans ht'
  exact congrArg (fun r : ℝ => r ^ 2) (dual_norm hΩ he).symm

end Trace

/-- Under the continuous dependence hypotheses for the common model with `T > 0` and norm bound
`R`, at each time in `[0,T]` the squared pivot norm plus the accumulated squared state norm of
the difference is bounded by a uniform constant times the initial squared pivot norm.
For `r ≤ 2/3` the same bound controls the time integral of the squared dual norm of the
chemical potential difference. -/
theorem dependence (m : Model p) (hr : p.ContinuousDependenceHypotheses r) (hT : 0 < T)
    (R : ℝ) : ∃ C > (0 : ℝ), ∀ w v : Trace p T, w.Bounded R → v.Bounded R → ∀ t ∈ Icc 0 T,
      ‖pivot p.Ω (w.diff v t)‖ ^ 2 + (∫ s in Ioc 0 t, ‖w.diff v s‖ ^ 2) ≤
        C * ‖pivot p.Ω (w.diff v 0)‖ ^ 2 ∧
      (r ≤ 2 / 3 → (∫ s in Ioo 0 t, h1DualNorm p.Ω (w.mu s - v.mu s) ^ 2) ≤
        C * ‖pivot p.Ω (w.diff v 0)‖ ^ 2) := by
  obtain ⟨K, hk, h⟩ := Slice.force_lower (T := T) m hr R
  obtain ⟨M, hM, hm⟩ := Slice.chemical_bound (T := T) m hr R
  have hc : 0 < m.D.δ / 4 := div_pos m.D.pos (by norm_num)
  obtain ⟨B, hb, hB⟩ := pivot_bound p.Ω T (K * ((T + 3 * R) + (T + 3 * R))) hc
  refine ⟨max B (M * B), hb.trans_le (le_max_left _ _), fun w v hw hv t ht => ?_⟩
  obtain ⟨l, hl⟩ := w.difference_law v m hr hT
  let g s := K * (w.size s + v.size s)
  have hi : Integrable g (time T) := (w.size_bound.2.add v.size_bound.2).const_mul K
  have hp (s) : 0 ≤ g s := mul_nonneg hk.le (add_nonneg (zero_le_one.trans (w.size_bound.1 s))
    (zero_le_one.trans (v.size_bound.1 s)))
  have hg : (∫ s in Ioc 0 T, g s) ≤ K * ((T + 3 * R) + (T + 3 * R)) := by
    unfold g
    rw [integral_const_mul]
    have hw' : IntegrableOn w.size (Ioc 0 T) := w.size_bound.2
    have hv' : IntegrableOn v.size (Ioc 0 T) := v.size_bound.2
    rw [integral_add hw' hv']
    exact mul_le_mul_of_nonneg_left
      (add_le_add (w.size_integral hT hw) (v.size_integral hT hv)) hk.le
  have hd : Integrable (fun s => ‖w.diff v s‖ ^ 2) (time T) := (w.distance v).1
  have hu := hB _ _ l g hl hi hp hg hd (h w v hw hv) t ht
  refine ⟨hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)), fun hlow => ?_⟩
  have ht' : time t ≤ time T := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
  rw [restrict_Ioo_eq_restrict_Ioc]
  have h₁ := integral_mono_ae ((w.chemical_integrable v m.dom).mono_measure ht')
    ((hd.mono_measure ht').const_mul M) ((hm w v hw hv hlow).filter_mono (ae_mono ht'))
  rw [integral_const_mul] at h₁
  refine h₁.trans ((mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left
    (sq_nonneg _)).trans hu) hM.le).trans ?_)
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Under the continuous dependence hypotheses for the common model with `T > 0`, equal initial
data force equality of both fields almost everywhere in space at every time in `[0,T]` without
a prescribed common bound. -/
theorem unique (m : Model p) (hr : p.ContinuousDependenceHypotheses r) (hT : 0 < T)
    (w v : Trace p T) (hf : w.f = v.f) (hg : w.g = v.g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    w.φ t =ᵐ[volume.restrict p.Ω] v.φ t ∧ w.σ t =ᵐ[volume.restrict p.Ω] v.σ t := by
  obtain ⟨R₁, h₁⟩ := w.bounded
  obtain ⟨R₂, h₂⟩ := v.bounded
  have mono (y : Trace p T) {a b : ℝ} (h : y.Bounded a) (hle : a ≤ b) : y.Bounded b :=
    ⟨fun t ht => (h.1 t ht).trans hle, h.2.1.trans hle, h.2.2.1.trans hle, h.2.2.2.trans hle⟩
  obtain ⟨C, _, h⟩ := dependence m hr hT (max R₁ R₂)
  have h₃ := (h w v (mono _ h₁ (le_max_left _ _)) (mono _ h₂ (le_max_right _ _)) t ht).1
  have hi : w.state 0 = v.state 0 := by
    obtain ⟨h₀, h₁⟩ := w.initial hT
    obtain ⟨h₂, h₃⟩ := v.initial hT
    rw [hf] at h₀
    rw [hg] at h₁
    have he : coord p.Ω 0 (w.state 0) = coord p.Ω 0 (v.state 0) := Lp.ext (h₀.trans h₂.symm)
    have he' : coord p.Ω 1 (w.state 0) = coord p.Ω 1 (v.state 0) := Lp.ext (h₁.trans h₃.symm)
    apply sub_eq_zero.1
    have h := norm_pair (w.state 0 - v.state 0)
    simp only [map_sub, he, he', sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
    exact norm_eq_zero.1 (by nlinarith only [h])
  have he : w.diff v 0 = 0 := sub_eq_zero.2 hi
  rw [he, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h₃
  have hn : ‖pivot p.Ω (w.diff v t)‖ ^ 2 ≤ 0 := (le_add_of_nonneg_right
    (integral_nonneg fun _ => sq_nonneg _)).trans h₃
  have hp : pivot p.Ω (w.diff v t) = 0 := norm_eq_zero.1 (by nlinarith only [hn])
  have he' : w.state t = v.state t := sub_eq_zero.1 (pivot_injective m.dom
    (hp.trans (map_zero _).symm))
  obtain ⟨ha, hb⟩ := w.state_ae ht
  obtain ⟨hc, hd⟩ := v.state_ae ht
  rw [he'] at ha hb
  exact ⟨ha.symm.trans hc, hb.symm.trans hd⟩

end Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Stability
