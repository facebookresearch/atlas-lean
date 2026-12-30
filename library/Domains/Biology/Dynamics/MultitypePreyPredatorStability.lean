/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MultitypePreyPredator

import Domains.Biology.Dynamics.GeneralizedLotkaVolterra
import Domains.Biology.Epidemiology.VolterraFunction
import MathlibExt.Analysis.Control.Barbalat
import MathlibExt.Probability.Statistics.Survival.CoxAsymptoticsVector
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Global stability in multitype Lotka–Volterra prey–predator systems

## Main results

* If $C + C^{T}$ is positive definite and two equilibria at which the same types are present are
  equal, an equilibrium at which every absent type has negative invasion fitness is globally
  asymptotically stable for positive initial conditions, and it is the only such equilibrium.
-/

public section

open Matrix Filter Topology Set

namespace Domains.Biology.Dynamics.MultitypePreyPredator

open Domains.Biology.Dynamics.LotkaVolterraCommunities MathlibExt.Biology.Epidemiology.SEIRVital

variable {d m : ℕ}

/-! ### The terms of Goh's function -/

-- The terms of Goh's function are Volterra functions `volterra a z = z - a - a log (z / a)`,
-- centred at the coordinates `a ≥ 0` of the equilibrium; for `a = 0` the term is `z`.
private theorem volterra_zero : volterra 0 = fun z => z := by
  funext z
  simp [volterra]

namespace Parameters

variable (p : Parameters d m)

-- Goh's function `∑ₖ wₖ (zₖ - z₀ₖ - z₀ₖ log (zₖ / z₀ₖ))`, centred at `z₀`.
private noncomputable def goh (z₀ z : Fin d ⊕ Fin m → ℝ) : ℝ :=
  ∑ k, p.weight k * volterra (z₀ k) (z k)

-- Its derivative `∑ₖ wₖ (zₖ - z₀ₖ) Fₖ(z)` along the flow.
private noncomputable def gohDeriv (z₀ z : Fin d ⊕ Fin m → ℝ) : ℝ :=
  ∑ k, p.weight k * ((z k - z₀ k) * p.invasionFitness z k)

private theorem continuous_invasionFitness : Continuous p.invasionFitness := by
  have : p.invasionFitness = fun z => p.growth - p.interaction *ᵥ z := by
    funext z
    rw [invasionFitness_def]
  rw [this]
  exact continuous_const.sub (continuous_const.matrix_mulVec continuous_id)

private theorem continuous_gohDeriv (z₀ : Fin d ⊕ Fin m → ℝ) : Continuous (p.gohDeriv z₀) := by
  have hF := p.continuous_invasionFitness
  have e : p.gohDeriv z₀ = fun z => ∑ k, p.weight k * ((z k - z₀ k) * p.invasionFitness z k) := by
    funext z
    rfl
  rw [e]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    (((continuous_apply k).sub continuous_const).mul ((continuous_apply k).comp hF))

/-! ### Solutions -/

variable {p}

private theorem hasDerivWithinAt_of_isSolution {x : ℝ → Fin d ⊕ Fin m → ℝ}
    (hx : IsSolution p.growth p.interaction x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (fun k => x t k * p.invasionFitness (x t) k) (Ici 0) t := by
  have h := isSolution_iff.1 hx t ht
  convert h using 1
  funext k
  simp only [MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra.lvField, invasionFitness_def,
    Pi.sub_apply, mulVec, dotProduct, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

private theorem hasDerivWithinAt_goh {x : ℝ → Fin d ⊕ Fin m → ℝ}
    (hx : IsSolution p.growth p.interaction x) (h0 : ∀ k, 0 < x 0 k) (z₀ : Fin d ⊕ Fin m → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => p.goh z₀ (x s)) (p.gohDeriv z₀ (x t)) (Ici 0) t := by
  have hpos : ∀ k, 0 < x t k := fun k => GeneralizedLotkaVolterra.mem_positiveOrthant ht
    (fun s hs => (isSolution_iff.1 hx s hs.1).mono Icc_subset_Ici_self) h0 k
  have hd := hasDerivWithinAt_pi.1 (hasDerivWithinAt_of_isSolution hx ht)
  simp only [goh, gohDeriv]
  refine HasDerivWithinAt.fun_sum fun k _ => ?_
  have hv : HasDerivAt (volterra (z₀ k)) (1 - z₀ k / x t k) (x t k) := by
    rcases eq_or_ne (z₀ k) 0 with h | h
    · rw [h, volterra_zero, zero_div, sub_zero]
      exact hasDerivAt_id' _
    · exact hasDerivAt_volterra h (hpos k).ne'
  have h2 : HasDerivWithinAt (volterra (z₀ k) ∘ fun s => x s k)
      ((1 - z₀ k / x t k) * (x t k * p.invasionFitness (x t) k)) (Ici 0) t :=
    HasDerivAt.comp_hasDerivWithinAt (h₂ := volterra (z₀ k)) t hv (hd k)
  have e : (1 - z₀ k / x t k) * (x t k * p.invasionFitness (x t) k) =
      (x t k - z₀ k) * p.invasionFitness (x t) k := by
    have := (hpos k).ne'
    field_simp
  rw [e] at h2
  exact h2.const_mul (p.weight k)

/-! ### Goh's derivative -/

variable (p)

private theorem gohDeriv_eq {z₀ : Fin d ⊕ Fin m → ℝ} (hz : p.IsUninvadableEquilibrium z₀)
    (z : Fin d ⊕ Fin m → ℝ) :
    p.gohDeriv z₀ z = -(((z - z₀) ∘ Sum.inl) ⬝ᵥ (p.C *ᵥ ((z - z₀) ∘ Sum.inl))) +
      ∑ k, p.weight k * (z k * p.invasionFitness z₀ k) := by
  rw [← p.sum_weight_mul_sub_mul_sub_invasionFitness z z₀, ← Finset.sum_add_distrib]
  simp only [gohDeriv]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hz.mul_invasionFitness k
  linear_combination (-p.weight k) * this

private theorem gohDeriv_nonpos (hC : (p.C + p.Cᵀ).PosDef) {z₀ : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z₀) {z : Fin d ⊕ Fin m → ℝ} (hz0 : ∀ k, 0 ≤ z k) :
    p.gohDeriv z₀ z ≤ 0 := by
  rw [p.gohDeriv_eq hz]
  have h1 := p.dotProduct_mulVec_C_nonneg hC ((z - z₀) ∘ Sum.inl)
  have h2 : ∑ k, p.weight k * (z k * p.invasionFitness z₀ k) ≤ 0 :=
    Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (p.weight_pos k).le
      (mul_nonpos_of_nonneg_of_nonpos (hz0 k) (hz.invasionFitness_nonpos k))
  linarith

-- At a state with positive coordinates every term of Goh's function is nonnegative: for a present
-- type by `volterra_nonneg`, and for an absent one the term is `wₖ zₖ`.
private theorem weight_mul_volterra_nonneg {z₀ : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z₀) {z : Fin d ⊕ Fin m → ℝ} (hz0 : ∀ k, 0 < z k)
    (k : Fin d ⊕ Fin m) : 0 ≤ p.weight k * volterra (z₀ k) (z k) := by
  refine mul_nonneg (p.weight_pos k).le ?_
  rcases (hz.nonneg k).eq_or_lt with h | h
  · rw [← h, volterra_zero]
    exact (hz0 k).le
  · exact volterra_nonneg h (hz0 k)

private theorem goh_nonneg {z₀ : Fin d ⊕ Fin m → ℝ} (hz : p.IsUninvadableEquilibrium z₀)
    {z : Fin d ⊕ Fin m → ℝ} (hz0 : ∀ k, 0 < z k) : 0 ≤ p.goh z₀ z :=
  Finset.sum_nonneg fun k _ => p.weight_mul_volterra_nonneg hz hz0 k

private theorem weight_mul_volterra_le {z₀ : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z₀) {z : Fin d ⊕ Fin m → ℝ} (hz0 : ∀ k, 0 < z k)
    (k : Fin d ⊕ Fin m) : p.weight k * volterra (z₀ k) (z k) ≤ p.goh z₀ z :=
  Finset.single_le_sum (f := fun k => p.weight k * volterra (z₀ k) (z k))
    (fun j _ => p.weight_mul_volterra_nonneg hz hz0 j) (Finset.mem_univ k)

/-! ### Along a solution -/

variable {p}

private theorem antitoneOn_goh (hC : (p.C + p.Cᵀ).PosDef) {z₀ : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z₀) {x : ℝ → Fin d ⊕ Fin m → ℝ}
    (hx : IsSolution p.growth p.interaction x) (h0 : ∀ k, 0 < x 0 k) :
    AntitoneOn (fun t => p.goh z₀ (x t)) (Ici 0) := by
  have hd := fun t (ht : 0 ≤ t) => hasDerivWithinAt_goh hx h0 z₀ ht
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => p.gohDeriv z₀ (x t)) (convex_Ici 0)
    (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Ici] at ht ⊢
    exact (hd t (le_of_lt ht)).mono Ioi_subset_Ici_self
  · rw [interior_Ici] at ht
    exact p.gohDeriv_nonpos hC hz fun k => (GeneralizedLotkaVolterra.mem_positiveOrthant ht.le
      (fun s hs => (isSolution_iff.1 hx s hs.1).mono Icc_subset_Ici_self) h0 k).le

-- Barbălat's lemma on `[0, ∞)`, with a one-sided derivative at `0`.
private theorem tendsto_zero_of_barbalat {Φ Ψ : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt Φ (Ψ t) (Ici 0) t) (hlim : ∃ c, Tendsto Φ atTop (𝓝 c))
    (huc : UniformContinuousOn Ψ (Ici 0)) : Tendsto Ψ atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := hlim
  have hshift : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by linarith⟩
  have hd' : ∀ t, 0 ≤ t → HasDerivAt (fun s => Φ (s + 1)) (Ψ (t + 1)) t := fun t ht =>
    HasDerivAt.comp_add_const t 1 ((hd (t + 1) (by linarith)).hasDerivAt
      (Ici_mem_nhds (by linarith)))
  have huc' : UniformContinuousOn (fun t => Ψ (t + 1)) (Ici 0) :=
    huc.comp ((uniformContinuous_id.add uniformContinuous_const).uniformContinuousOn)
      fun t ht => by simp only [mem_Ici] at ht ⊢; linarith
  have h := MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_uniformContinuousOn (hc.comp hshift) hd'
    huc'
  have hback : Tendsto (fun t : ℝ => t - 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b + 1, fun a ha => by linarith⟩
  simpa only [Function.comp_def, sub_add_cancel] using h.comp hback

-- The values of a solution with positive initial state stay in a box `[0, R]^(d + m)`.
private theorem exists_bound (hC : (p.C + p.Cᵀ).PosDef) {z₀ : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z₀) {x : ℝ → Fin d ⊕ Fin m → ℝ}
    (hx : IsSolution p.growth p.interaction x) (h0 : ∀ k, 0 < x 0 k) :
    ∃ R, ∀ t, 0 ≤ t → ∀ k, x t k ∈ Icc 0 R := by
  set G0 := p.goh z₀ (x 0)
  have hpos0 : ∀ t, 0 ≤ t → ∀ k, 0 < x t k := fun t ht k =>
    GeneralizedLotkaVolterra.mem_positiveOrthant ht
      (fun s hs => (isSolution_iff.1 hx s hs.1).mono Icc_subset_Ici_self) h0 k
  refine ⟨∑ k, 2 * (G0 / p.weight k + z₀ k), fun t ht k => ⟨(hpos0 t ht k).le, ?_⟩⟩
  have hpos := hpos0 t ht
  have hle : p.goh z₀ (x t) ≤ G0 := antitoneOn_goh hC hz hx h0 (mem_Ici.2 le_rfl) ht ht
  have hterm := p.weight_mul_volterra_le hz hpos k
  have hw := p.weight_pos k
  have hk : volterra (z₀ k) (x t k) ≤ G0 / p.weight k := by
    rw [le_div_iff₀ hw]
    linarith
  have hnn : ∀ j, 0 ≤ 2 * (G0 / p.weight j + z₀ j) := fun j =>
    mul_nonneg zero_le_two (add_nonneg (div_nonneg (p.goh_nonneg hz h0) (p.weight_pos j).le)
      (hz.nonneg j))
  have hxk : x t k ≤ 2 * (G0 / p.weight k + z₀ k) := by
    rcases (hz.nonneg k).eq_or_lt with h | h
    · rw [← h] at hk ⊢
      simp only [volterra_zero] at hk
      linarith [div_nonneg (p.goh_nonneg hz h0) hw.le]
    · exact le_two_mul_of_volterra_le h (hpos k) hk
  calc x t k ≤ 2 * (G0 / p.weight k + z₀ k) := hxk
    _ ≤ _ := Finset.single_le_sum (f := fun j => 2 * (G0 / p.weight j + z₀ j))
        (fun j _ => hnn j) (Finset.mem_univ k)

-- A solution with positive initial state is uniformly continuous on `[0, ∞)`.
private theorem uniformContinuousOn_of_isSolution {x : ℝ → Fin d ⊕ Fin m → ℝ}
    (hx : IsSolution p.growth p.interaction x) {R : ℝ}
    (hR : ∀ t, 0 ≤ t → ∀ k, x t k ∈ Icc 0 R) : UniformContinuousOn x (Ici 0) := by
  set K : Set (Fin d ⊕ Fin m → ℝ) := Set.pi univ fun _ => Icc 0 R
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous fun z : Fin d ⊕ Fin m → ℝ => fun k => z k * p.invasionFitness z k := by
    have := p.continuous_invasionFitness
    fun_prop
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  set C' : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine (Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := C') (convex_Ici 0)
    (fun t ht => hasDerivWithinAt_of_isSolution hx ht) fun t ht => ?_).uniformContinuousOn
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hC (x t) fun k _ => hR t ht k).trans (le_max_left _ _)

-- `f ∘ x` is uniformly continuous on `[0, ∞)` for every continuous `f`.
private theorem uniformContinuousOn_comp {x : ℝ → Fin d ⊕ Fin m → ℝ}
    (hx : IsSolution p.growth p.interaction x) {R : ℝ}
    (hR : ∀ t, 0 ≤ t → ∀ k, x t k ∈ Icc 0 R) {f : (Fin d ⊕ Fin m → ℝ) → ℝ} (hf : Continuous f) :
    UniformContinuousOn (fun t => f (x t)) (Ici 0) := by
  have hK : IsCompact (Set.pi univ fun _ : Fin d ⊕ Fin m => Icc (0 : ℝ) R) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact (hK.uniformContinuousOn_of_continuous hf.continuousOn).comp
    (uniformContinuousOn_of_isSolution hx hR) fun t ht k _ => hR t ht k

/-! ### Convergence -/

private theorem tendsto_of_isUninvadableEquilibrium (hC : (p.C + p.Cᵀ).PosDef)
    (hnd : p.HasNondegenerateSubsystems) {z₀ : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z₀) {x : ℝ → Fin d ⊕ Fin m → ℝ}
    (hx : IsSolution p.growth p.interaction x) (h0 : ∀ k, 0 < x 0 k) :
    Tendsto x atTop (𝓝 z₀) := by
  obtain ⟨R, hR⟩ := exists_bound hC hz hx h0
  have hpos : ∀ t, 0 ≤ t → ∀ k, 0 < x t k := fun t ht k =>
    GeneralizedLotkaVolterra.mem_positiveOrthant ht
      (fun s hs => (isSolution_iff.1 hx s hs.1).mono Icc_subset_Ici_self) h0 k
  -- Goh's function converges along the solution: on the times `t ≥ 0` it is antitone and
  -- bounded below by `0`.
  have hlim : ∃ c, Tendsto (fun t => p.goh z₀ (x t)) atTop (𝓝 c) := by
    have hanti : Antitone fun t : Ici (0 : ℝ) => p.goh z₀ (x t) :=
      fun s t hst => antitoneOn_goh hC hz hx h0 s.2 t.2 hst
    have hbdd : BddBelow (range fun t : Ici (0 : ℝ) => p.goh z₀ (x t)) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact p.goh_nonneg hz (hpos t t.2)⟩
    exact ⟨_, tendsto_comp_val_Ici_atTop.1 (tendsto_atTop_ciInf hanti hbdd)⟩
  -- Barbălat for Goh's function: its derivative tends to `0`.
  have hD : Tendsto (fun t => p.gohDeriv z₀ (x t)) atTop (𝓝 0) :=
    tendsto_zero_of_barbalat (fun t ht => hasDerivWithinAt_goh hx h0 z₀ ht) hlim
      (uniformContinuousOn_comp hx hR (p.continuous_gohDeriv z₀))
  set Q : ℝ → ℝ := fun t => ((x t - z₀) ∘ Sum.inl) ⬝ᵥ (p.C *ᵥ ((x t - z₀) ∘ Sum.inl))
  have hQ0 : ∀ t, 0 ≤ Q t := fun t => p.dotProduct_mulVec_C_nonneg hC _
  have hterm0 : ∀ t, 0 ≤ t → ∀ k,
      0 ≤ -(p.weight k * (x t k * p.invasionFitness z₀ k)) := fun t ht k =>
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (p.weight_pos k).le
      (mul_nonpos_of_nonneg_of_nonpos (hpos t ht k).le (hz.invasionFitness_nonpos k)))
  have hsplit : ∀ t, 0 ≤ t → Q t + ∑ k, -(p.weight k * (x t k * p.invasionFitness z₀ k)) =
      -p.gohDeriv z₀ (x t) := fun t _ => by
    rw [p.gohDeriv_eq hz, Finset.sum_neg_distrib]
    ring
  have hnegD : Tendsto (fun t => -p.gohDeriv z₀ (x t)) atTop (𝓝 0) := by
    simpa using hD.neg
  -- The prey densities converge.
  have hQ : Tendsto Q atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall hQ0) ?_ hnegD
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [← hsplit t ht]
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hterm0 t ht k
    linarith
  obtain ⟨lam, hlam, hlamS⟩ :=
    MathlibExt.Probability.Statistics.CoxAsymptoticsVector.exists_pos_mul_sq_le_dotProduct_mulVec hC
  obtain ⟨c, hc, hcQ⟩ : ∃ c > 0, ∀ v : Fin d → ℝ, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ (p.C *ᵥ v) := by
    refine ⟨lam / 2, by positivity, fun v => ?_⟩
    have h := hlamS v
    rw [add_mulVec, dotProduct_add, dotProduct_transpose_mulVec] at h
    linarith
  have hprey : Tendsto (fun t => (x t - z₀) ∘ Sum.inl) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_)
      (show Tendsto (fun t => Real.sqrt (Q t / c)) atTop (𝓝 0) by
        simpa using (hQ.div_const c).sqrt)
    rw [Real.le_sqrt (norm_nonneg _) (div_nonneg (hQ0 t) hc.le), le_div_iff₀ hc]
    linarith [hcQ ((x t - z₀) ∘ Sum.inl)]
  have hpreyk : ∀ i, Tendsto (fun t => x t (Sum.inl i)) atTop (𝓝 (z₀ (Sum.inl i))) := by
    intro i
    have h := ((continuous_apply i).tendsto 0).comp hprey
    simp only [Function.comp_def, Pi.zero_apply, Pi.sub_apply] at h
    simpa using h.add_const (z₀ (Sum.inl i))
  -- The absent types vanish.
  have habsent : ∀ k, z₀ k = 0 → Tendsto (fun t => x t k) atTop (𝓝 0) := by
    intro k hk
    have hneg := hz.invasionFitness_neg hk
    have h : Tendsto (fun t => -(p.weight k * (x t k * p.invasionFitness z₀ k))) atTop
        (𝓝 0) := by
      refine squeeze_zero' (eventually_ge_atTop 0 |>.mono fun t ht => hterm0 t ht k) ?_ hnegD
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [← hsplit t ht]
      have := Finset.single_le_sum (f := fun j => -(p.weight j * (x t j * p.invasionFitness z₀ j)))
        (fun j _ => hterm0 t ht j) (Finset.mem_univ k)
      linarith [hQ0 t]
    have h' := h.div_const (-(p.weight k * p.invasionFitness z₀ k))
    have hne : -(p.weight k * p.invasionFitness z₀ k) ≠ 0 :=
      neg_ne_zero.2 (mul_ne_zero (p.weight_pos k).ne' hneg.ne)
    simp only [zero_div] at h'
    have hw := (p.weight_pos k).ne'
    have hF := hneg.ne
    refine h'.congr fun t => ?_
    field_simp
  -- The fitness of every present type tends to `0`.
  have hfit : ∀ k, 0 < z₀ k → Tendsto (fun t => p.invasionFitness (x t) k) atTop (𝓝 0) := by
    rintro (i | l) hk
    · have hlog : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Real.log (x s (Sum.inl i)))
          (p.invasionFitness (x t) (Sum.inl i)) (Ici 0) t := fun t ht => by
        have h := ((hasDerivWithinAt_pi.1 (hasDerivWithinAt_of_isSolution hx ht))
          (Sum.inl i)).log (hpos t ht _).ne'
        convert h using 1
        field_simp [(hpos t ht (Sum.inl i)).ne']
      refine tendsto_zero_of_barbalat hlog ⟨_, (hpreyk i).log hk.ne'⟩ ?_
      exact uniformContinuousOn_comp hx hR
        ((continuous_apply (Sum.inl i)).comp p.continuous_invasionFitness)
    · have hn : Tendsto (fun t => x t ∘ Sum.inl) atTop (𝓝 (z₀ ∘ Sum.inl)) :=
        tendsto_pi_nhds.2 hpreyk
      have hc : Continuous fun v : Fin d → ℝ => p.r * (p.Bᵀ *ᵥ v) l - p.D l :=
        (continuous_const.mul ((continuous_apply l).comp
          (continuous_const.matrix_mulVec continuous_id))).sub continuous_const
      have h := (hc.tendsto (z₀ ∘ Sum.inl)).comp hn
      have h0' : p.r * (p.Bᵀ *ᵥ (z₀ ∘ Sum.inl)) l - p.D l = 0 := by
        rw [← p.invasionFitness_inr]
        exact hz.invasionFitness_eq_zero hk
      rw [h0'] at h
      refine h.congr fun t => ?_
      simp only [Function.comp_def, p.invasionFitness_inr]
  -- Non-degeneracy of the subsystem of the present types gives convergence of all types.
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin d ⊕ Fin m), S = Finset.univ.filter fun k => 0 < z₀ k :=
    ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix S S ℝ,
      M = p.interaction.submatrix ((↑) : S → Fin d ⊕ Fin m) (↑) := ⟨_, rfl⟩
  have hM : IsUnit M.det :=
    isUnit_iff_ne_zero.2 (hMdef ▸ p.det_submatrix_ne_zero hnd hz.isEquilibrium hS)
  have hout : ∀ k ∉ S, Tendsto (fun t => (x t - z₀) k) atTop (𝓝 0) := by
    intro k hk
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    have hk0 : z₀ k = 0 := le_antisymm hk (hz.nonneg k)
    simpa [hk0] using habsent k hk0
  have hAu : ∀ k ∈ S, Tendsto (fun t => (p.interaction *ᵥ (x t - z₀)) k) atTop (𝓝 0) := by
    intro k hk
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have h := (hfit k hk).neg
    rw [neg_zero] at h
    refine h.congr fun t => ?_
    have e := p.invasionFitness_sub (x t) z₀ k
    rw [hz.invasionFitness_eq_zero hk, sub_zero] at e
    linarith
  have hy : Tendsto (fun t => M *ᵥ fun s : S => (x t - z₀) s) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun s => ?_
    have hsum : ∀ t, (M *ᵥ fun s : S => (x t - z₀) s) s = (p.interaction *ᵥ (x t - z₀)) s -
        ∑ k ∈ Sᶜ, p.interaction s k * (x t - z₀) k := fun t => by
      simp only [hMdef, mulVec, dotProduct, submatrix_apply]
      rw [Finset.sum_coe_sort S (fun k => p.interaction s k * (x t - z₀) k), eq_sub_iff_add_eq,
        Finset.sum_add_sum_compl]
    simp only [hsum]
    have := (hAu s s.2).sub (tendsto_finsetSum Sᶜ fun k hk =>
      (hout k (Finset.mem_compl.1 hk)).const_mul (p.interaction s k))
    simpa using this
  have hinS : Tendsto (fun t => fun s : S => (x t - z₀) s) atTop (𝓝 0) := by
    have hcM : Continuous fun v : S → ℝ => M⁻¹ *ᵥ v :=
      continuous_const.matrix_mulVec continuous_id
    have h := (hcM.tendsto 0).comp hy
    rw [mulVec_zero] at h
    refine h.congr fun t => ?_
    simp only [Function.comp_def, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  have hsub : Tendsto (fun t => x t - z₀) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun k => ?_
    by_cases hk : k ∈ S
    · exact (tendsto_pi_nhds.1 hinS) ⟨k, hk⟩
    · exact hout k hk
  simpa using hsub.add_const z₀

/-! ### Lyapunov stability -/

-- For every `ε > 0` there is a level `η > 0` of Goh's function below which every positive state
-- is within `ε` of the equilibrium.
private theorem exists_level {z₀ : Fin d ⊕ Fin m → ℝ} (hz : p.IsUninvadableEquilibrium z₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η > 0, ∀ z : Fin d ⊕ Fin m → ℝ, (∀ k, 0 < z k) → p.goh z₀ z < η → dist z z₀ < ε := by
  have hk : ∀ k, ∃ η > 0, ∀ y, 0 < y → p.weight k * volterra (z₀ k) y < η → |y - z₀ k| < ε := by
    intro k
    have hw := p.weight_pos k
    rcases (hz.nonneg k).eq_or_lt with h | h
    · refine ⟨p.weight k * ε, mul_pos hw hε, fun y hy hlt => ?_⟩
      rw [← h] at hlt ⊢
      simp only [volterra_zero] at hlt
      rw [sub_zero, abs_of_pos hy]
      exact lt_of_mul_lt_mul_left hlt hw.le
    · -- Below the level `c`, `y ≤ 2 (1 + a)` and `(y - a)² ≤ 4 (1 + a) volterra a y < ε²`.
      set a := z₀ k
      set c := min 1 (ε ^ 2 / (4 * (1 + a)))
      have hc : 0 < c := lt_min one_pos (by positivity)
      refine ⟨p.weight k * c, mul_pos hw hc, fun y hy hlt => ?_⟩
      have hv : volterra a y < c := lt_of_mul_lt_mul_left hlt hw.le
      have hyM : y ≤ 2 * (1 + a) := by
        have := le_two_mul_of_volterra_le h hy hv.le
        linarith [min_le_left 1 (ε ^ 2 / (4 * (1 + a)))]
      have hsq := sq_le_volterra h hy (by linarith) hyM
      have h1 : 2 * (2 * (1 + a)) * volterra a y < 2 * (2 * (1 + a)) * c :=
        mul_lt_mul_of_pos_left hv (by positivity)
      have h2 : 2 * (2 * (1 + a)) * c ≤ ε ^ 2 := by
        calc 2 * (2 * (1 + a)) * c ≤ 2 * (2 * (1 + a)) * (ε ^ 2 / (4 * (1 + a))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = ε ^ 2 := by
              rw [← mul_div_assoc, div_eq_iff (by positivity)]
              ring
      exact abs_lt_of_sq_lt_sq (by linarith) hε.le
  choose η hη hηk using hk
  rcases isEmpty_or_nonempty (Fin d ⊕ Fin m) with hι | hι
  · exact ⟨1, one_pos, fun z _ _ => (dist_pi_lt_iff hε).2 fun k => (IsEmpty.false k).elim⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min η
  refine ⟨η k₀, hη k₀, fun z hz0 hlt => (dist_pi_lt_iff hε).2 fun k => ?_⟩
  rw [Real.dist_eq]
  exact hηk k (z k) (hz0 k) ((p.weight_mul_volterra_le hz hz0 k).trans_lt (hlt.trans_le (hk₀ k)))

private theorem continuousAt_goh (z₀ : Fin d ⊕ Fin m → ℝ) (hz0 : ∀ k, 0 ≤ z₀ k) :
    ContinuousAt (p.goh z₀) z₀ := by
  refine tendsto_finsetSum _ fun k _ => ?_
  change ContinuousAt (fun z : Fin d ⊕ Fin m → ℝ => p.weight k * volterra (z₀ k) (z k)) z₀
  have hv : ContinuousAt (volterra (z₀ k)) (z₀ k) := by
    rcases (hz0 k).eq_or_lt with h | h
    · rw [← h, volterra_zero]
      exact continuousAt_id
    · exact (hasDerivAt_volterra h.ne' h.ne').continuousAt
  exact continuousAt_const.mul (ContinuousAt.comp (x := z₀) (f := fun z : Fin d ⊕ Fin m → ℝ => z k)
    hv (continuous_apply k).continuousAt)

private theorem goh_self (z₀ : Fin d ⊕ Fin m → ℝ) : p.goh z₀ z₀ = 0 := by
  simp only [goh]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases eq_or_ne (z₀ k) 0 with h | h
  · simp [volterra, h]
  · simp [volterra, div_self h]

/-! ### Global stability -/

variable (p)

/-- **Global stability of uninvadable equilibria in the multitype Lotka–Volterra prey–predator
system.** For parameters as in the model (prey birth and death rates $b_i$ and $d_i$, competition
matrix $C = (c_{ij})$, predation matrix $B = (B_{il}) \ge 0$, conversion efficiency $r > 0$ and
predator death rates $D_l > 0$), consider the system

$$\dot n_i = n_i\Big(b_i - d_i - \sum_j c_{ij} n_j - \sum_l B_{il} h_l\Big), \qquad
\dot h_l = h_l\Big(r \sum_i B_{il} n_i - D_l\Big).$$

Assume that $C + C^{T}$ is positive definite and that every subsystem is non-degenerate: two
equilibria of the system, with nonnegative coordinates, at which the same types are present are
equal. Let $z^\ast = (n^\ast, h^\ast)$ be an equilibrium with nonnegative coordinates at which every
absent type has negative invasion fitness:

$$b_i - d_i - \sum_j c_{ij} n^\ast_j - \sum_l B_{il} h^\ast_l < 0 \ \ (n^\ast_i = 0), \qquad
r \sum_i B_{il} n^\ast_i - D_l < 0 \ \ (h^\ast_l = 0).$$

Then $z^\ast$ is globally asymptotically stable for positive initial conditions: for every
$\varepsilon > 0$ there is $\delta > 0$ such that every solution starting at a state with positive
coordinates within $\delta$ of $z^\ast$ stays within $\varepsilon$ of $z^\ast$ for $t \ge 0$, and
every solution starting at a state with positive coordinates converges to $z^\ast$. Moreover,
$z^\ast$ is the only equilibrium with nonnegative coordinates at which every absent type has
negative invasion fitness.

Reading the page's non-degeneracy of every subsystem as this uniqueness, and its global asymptotic
stability as stated here for given solutions on $[0, \infty)$ and in the largest coordinate
difference, is introduced here. It does not require $r < 1$.

Source: as stated on the repository page
[Global stability of multitype Lotka–Volterra prey–predator equilibria](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-02/prey-predator-phenotypic-coevolution/global-stability-of-multitype-lotka-volterra-prey-predator-equilibria.md),
which credits [Manon Costa, Céline Hauzy, Nicolas Loeuille and Sylvie Méléard, *Stochastic
eco-evolutionary model of a prey-predator community* (Section 2 (model, Proposition 2.2), Section 3
(Proposition 3.1, Theorems 3.3–3.4), Section 4 (Theorem 4.2, Proposition 4.4))][costa2014stochastic]
(not read; unverified). -/
theorem globalStability (hC : (p.C + p.Cᵀ).PosDef) (hnd : p.HasNondegenerateSubsystems)
    {z₀ : Fin d ⊕ Fin m → ℝ} (hz : p.IsUninvadableEquilibrium z₀) :
    p.IsGloballyAsymptoticallyStable z₀ ∧ ∀ z, p.IsUninvadableEquilibrium z → z = z₀ := by
  refine ⟨(p.isGloballyAsymptoticallyStable_def z₀).2 ⟨fun ε hε => ?_, fun x hx h0 =>
    tendsto_of_isUninvadableEquilibrium hC hnd hz hx h0⟩, fun z hz' =>
      p.eq_of_isUninvadableEquilibrium hC hnd hz hz'⟩
  obtain ⟨η, hη, hlevel⟩ := exists_level hz hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 (continuousAt_goh z₀ hz.nonneg) η hη
  refine ⟨δ, hδ, fun x hx h0 hx0 t ht => hlevel (x t) (fun k =>
    GeneralizedLotkaVolterra.mem_positiveOrthant ht
      (fun s hs => (isSolution_iff.1 hx s hs.1).mono Icc_subset_Ici_self) h0 k) ?_⟩
  have h1 : p.goh z₀ (x 0) < η := by
    have := hcont hx0
    rw [goh_self, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  exact (antitoneOn_goh hC hz hx h0 (mem_Ici.2 le_rfl) ht ht).trans_lt h1

end Parameters

end Domains.Biology.Dynamics.MultitypePreyPredator
