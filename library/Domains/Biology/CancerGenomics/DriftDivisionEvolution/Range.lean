/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.WeightedLimit

/-! # Exact range of the resolvent equation on the closed symmetric subspace -/

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.DriftDivisionThreshold

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section

/-- The positive death rate and weight parameters with strict slack for division. -/
public structure Rates (G : DaughterDensity) (m σ α : ℝ) : Prop where
  /-- Positive death rate. -/
  death : 0 < m
  /-- Positive size coefficient. -/
  size : 0 < σ
  /-- Positive exponential parameter. -/
  exponent : 0 < α
  /-- Strict inequality for the expected contribution of the two daughter traits. -/
  slack : σ + meanOffspring G.cycleLaw α < 1

variable {G : DaughterDensity} {m σ α r : ℝ} {x y : StateSpace} {p q : StateSpace × StateSpace}

/-- Subtraction of resolvent right sides commutes with subtraction of pairs. -/
public theorem rhs_sub (r : ℝ) (p q : StateSpace × StateSpace) :
    rhs r (p - q) = rhs r p - rhs r q := by
  simp only [rhs, Prod.fst_sub, Prod.snd_sub, smul_sub]
  abel

/-- For positive death rate and any real `r`, `r` times the distance between the first
components of two full graph closure pairs is bounded by the distance between their
resolvent right sides. -/
public theorem rhs_estimate (hm : 0 < m) (r : ℝ) (hp : p ∈ closure (generatorGraph G m))
    (hq : q ∈ closure (generatorGraph G m)) : r * ‖p.1 - q.1‖ ≤ ‖rhs r p - rhs r q‖ := by
  rw [← rhs_sub]
  exact closure_estimate hm r hp hq

/-- A positive resolvent parameter uniquely determines the whole pair from its right side
in the full graph closure for positive death rate. -/
public theorem rhs_injective (hm : 0 < m) (hr : 0 < r) (hp : p ∈ closure (generatorGraph G m))
    (hq : q ∈ closure (generatorGraph G m)) (he : rhs r p = rhs r q) : p = q := by
  have h := rhs_estimate hm r hp hq
  rw [he, sub_self, norm_zero] at h
  have h₁ : p.1 = q.1 := sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hr))
  unfold rhs at he
  rw [h₁] at he
  exact Prod.ext h₁ (sub_right_injective he)

private theorem closed_range (hm : 0 < m) (hr : 0 < r) {a : ℕ → StateSpace × StateSpace}
    (ha : ∀ n, a n ∈ coreGraph G m) (ht : Tendsto (fun n => rhs r (a n)) atTop (𝓝 y)) :
    ∃ p ∈ coreGraph G m, rhs r p = y ∧ Tendsto (fun n => (a n).1) atTop (𝓝 p.1) := by
  have hc : CauchySeq (fun n => (a n).1) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (r * ε) (mul_pos hr he)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hd := hN i hi j hj
    rw [dist_eq_norm] at hd ⊢
    exact (mul_lt_mul_iff_right₀ hr).mp ((rhs_estimate hm r (coreGraph_subset hm (ha i))
      (coreGraph_subset hm (ha j))).trans_lt hd)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have hy : Tendsto (fun n => (a n).2) atTop (𝓝 (r • x - y)) := by
    simpa only [rhs, sub_sub_cancel] using (hx.const_smul r).sub ht
  have hp : (x, r • x - y) ∈ coreGraph G m :=
    (coreGraph_closed G m).mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall ha)
  exact ⟨_, hp, sub_sub_cancel _ _, hx⟩

private theorem tendsto_of_approx {f : ℕ → StateSpace}
    (h : ∀ n, ‖y - f n‖ < 1 / (n + 1 : ℝ)) : Tendsto f atTop (𝓝 y) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) ?_
  exact fun n => (norm_sub_rev _ _).le.trans (h n).le

/-- Under `Rates` and `r ≥ α`, every `PositiveData` input admits a solution in the closed
core graph with nonnegative first component. If `α = m`, multiplying that component by `r`
gives positive data of weighted mass no larger than the input. -/
public theorem Rates.weighted_range (h : Rates G m σ α) (hr : α ≤ r) (hy : PositiveData σ α y) :
    ∃ p ∈ coreGraph G m, rhs r p = y ∧ IsPositive p.1 ∧
      (α = m → PositiveData σ α (r • p.1 : StateSpace) ∧
        weightedMass σ α (r • p.1 : StateSpace) ≤ weightedMass σ α y) := by
  have hr' := h.exponent.trans_le hr
  choose a ha hp he hb using fun n : ℕ => approximate_range h.death h.exponent h.size h.slack hr hy
    (show 0 < 1 / (n + 1 : ℝ) by positivity)
  obtain ⟨p, hmem, heq, ht⟩ := closed_range h.death hr' ha (tendsto_of_approx he)
  refine ⟨p, hmem, heq, positive_limit ht (fun n => (hp n).nonneg), fun hα => ?_⟩
  have hlim : Tendsto (fun n : ℕ => weightedMass σ α y + 1 / (n + 1 : ℝ)) atTop
      (𝓝 (weightedMass σ α y)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (weightedMass σ α y)
  exact positiveData_limit h.size.le (ht.const_smul r) (fun n => ((hp n).smul hr'.le).1)
    hlim fun n => ((hp n).smul hr'.le).2.le.trans (hb n hα)

private theorem positive_approximation (h : Rates G m σ α) (hy : y ∈ symmetricSpace)
    (hp : IsPositive y) {ε : ℝ} (he : 0 < ε) :
    ∃ z : StateSpace, PositiveData σ α z ∧ ‖y - z‖ < ε := by
  obtain ⟨u, hu, hu', he'⟩ := approx_unweighted (L1.integrable_coeFn y) hp hy he
  have hi := memLp_one_iff_integrable.mpr hu.integrable
  let z : StateSpace := hi.toLp _
  have hz : (z : LabelledConfig → ℝ) =ᵐ[lebesguePoisson] u := hi.coeFn_toLp
  have hw : PositiveData σ α u := ⟨hu.integrable, hu.integrable_weight σ h.exponent.le,
    ae_of_all _ hu', hu.symm.ae⟩
  refine ⟨z, hw.congr hz.symm, ?_⟩
  rw [L1.norm_eq_integral_norm]
  refine lt_of_eq_of_lt (integral_congr_ae ?_) he'
  filter_upwards [Lp.coeFn_sub y z, hz] with γ hγ hx
  simp only [Real.norm_eq_abs, hγ, Pi.sub_apply, hx]

/-- Under `Rates` and `r ≥ α`, every nonnegative symmetric right side admits a solution in
the closed core graph with nonnegative first component, without a moment assumption. -/
public theorem Rates.positive_range (h : Rates G m σ α) (hr : α ≤ r)
    (hy : y ∈ symmetricSpace) (hp : IsPositive y) :
    ∃ p ∈ coreGraph G m, rhs r p = y ∧ IsPositive p.1 := by
  choose z hz he using fun n : ℕ => positive_approximation h hy hp
    (show 0 < 1 / (n + 1 : ℝ) by positivity)
  choose a ha heq hp' hb using fun n => h.weighted_range hr (hz n)
  have ht : Tendsto (fun n => rhs r (a n)) atTop (𝓝 y) := by
    simp only [heq]
    exact tendsto_of_approx he
  obtain ⟨p, hmem, he', ht'⟩ := closed_range h.death (h.exponent.trans_le hr) ha ht
  exact ⟨p, hmem, he', positive_limit ht' hp'⟩

/-- Under `Rates`, every symmetric state is a resolvent right side on the closed core graph
for `r ≥ α`. -/
public theorem Rates.surjective (h : Rates G m σ α) (hr : α ≤ r) (hy : y ∈ symmetricSpace) :
    ∃ p ∈ coreGraph G m, rhs r p = y := by
  have hs := symmetricSpace_posPart hy
  have hp : IsPositive (Lp.posPart y) := by
    filter_upwards [Lp.coeFn_posPart y] with γ he
    exact (le_max_right _ _).trans_eq he.symm
  have hn : IsPositive (Lp.posPart y - y) := by
    filter_upwards [Lp.coeFn_sub (Lp.posPart y) y, Lp.coeFn_posPart y] with γ he he'
    rw [he, Pi.sub_apply, he']
    exact sub_nonneg.mpr (le_max_left _ _)
  obtain ⟨p, hp', he, -⟩ := h.positive_range hr hs hp
  obtain ⟨q, hq', he', -⟩ := h.positive_range hr (symmetricSpace.sub_mem hs hy) hn
  exact ⟨p - q, (coreGraph G m).sub_mem hp' hq', by rw [rhs_sub, he, he', sub_sub_cancel]⟩

/-- The full graph closure equals the closed linear graph obtained using only core data
under the stated rate conditions. -/
public theorem Rates.graph_eq (h : Rates G m σ α) :
    closure (generatorGraph G m) = (coreGraph G m : Set (StateSpace × StateSpace)) := by
  refine Set.Subset.antisymm ?_ (coreGraph_subset h.death)
  intro p hp
  obtain ⟨hx, hy, -⟩ := closure_properties h.death hp
  have hs : rhs α p ∈ symmetricSpace := symmetricSpace.sub_mem (symmetricSpace.smul_mem α hx) hy
  obtain ⟨q, hq, he⟩ := h.surjective le_rfl hs
  exact rhs_injective h.death h.exponent (coreGraph_subset h.death hq) hp he ▸ hq

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
