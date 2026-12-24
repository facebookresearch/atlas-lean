/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.PanGenomeCurves
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Series.StolzCesaro
import MathlibExt.NumberTheory.Harmonic.HyperharmonicAsymptotic

/-!
# Heaps' law for the expected pan-genome curve

The expected number of gene families seen along an infinite sequence of genomes is bounded
exactly when the exponent of the power-law decay of the increments exceeds one.
-/

namespace Domains.Biology.Omics.PanGenomeCurves

open Asymptotics Filter Finset MeasureTheory MetaMathlibExt
open scoped Topology

private theorem power_growth {P : ℕ → ℝ} {κ α : ℝ} (hκ : 0 < κ) (hα : α < 1)
    (hΔ : ∀ n : ℕ, P (n + 1) - P n = κ * ((n : ℝ) + 1) ^ (-α)) :
    P ~[atTop] fun n : ℕ => κ / (1 - α) * (n : ℝ) ^ (1 - α) := by
  let γ := 1 - α
  have hγ : 0 < γ := sub_pos.mpr hα
  have hscale := div_pos hκ hγ
  apply isEquivalent_of_tendsto_one
  refine stolz_cesaro (b := fun n : ℕ => κ / γ * (n : ℝ) ^ γ) ?_ ?_ ?_
  · intro m n hmn
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hmn) hγ)
      hscale
  · exact ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul_atTop hscale
  -- Evaluate the slope of x ↦ x^γ at 1 along n / (n + 1).
  have hr : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_div_add_atTop 1, .of_forall fun n => ?_⟩
    exact ne_of_lt ((div_lt_one (by positivity : (0 : ℝ) < n + 1)).mpr (lt_add_one _))
  have hd : HasDerivAt (fun x : ℝ => x ^ γ) γ 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := γ) (Or.inl one_ne_zero)
  have hlim := (tendsto_const_nhds (x := γ)).div (hd.tendsto_slope.comp hr) hγ.ne'
  rw [div_self hγ.ne'] at hlim
  refine hlim.congr fun n => ?_
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hp := Real.rpow_pos_of_pos hn γ
  have hdiff := sub_pos.mpr (Real.rpow_lt_rpow (Nat.cast_nonneg n) (lt_add_one _) hγ)
  rw [Pi.div_apply, Function.comp_apply, slope_def_field, Real.one_rpow,
    Real.div_rpow (by positivity) hn.le,
    div_sub_one hp.ne', div_sub_one hn.ne', hΔ, Nat.cast_add_one,
    show -α = γ - 1 by dsimp [γ]; ring, Real.rpow_sub_one hn.ne', ← mul_sub]
  rw [← neg_sub ((n : ℝ) + 1) n, ← neg_sub (((n : ℝ) + 1) ^ γ) ((n : ℝ) ^ γ),
    add_sub_cancel_left]
  field_simp

open Classical in
/-- **Heaps-law criterion for open pan-genomes.** On a probability space, let $P(k)$ be the
expected number of distinct gene families in the first $k$ genomes of an infinite sequence,
with $P(0)=0$. Each genome carries a finite set of families, with no fixed finite universe
required. Suppose the expected increments are $P(k)-P(k-1)=\kappa k^{-\alpha}$ for every
$k\ge 1$, with $\kappa>0$ and $\alpha$ real. The pan-genome is closed (the range of $P$ is
bounded) exactly when $\alpha>1$, in which case $P$ has a finite limit. Otherwise it is open:
for $\alpha<1$ the exponent $\gamma=1-\alpha$ is positive and
$P(k)\sim (\kappa/\gamma) k^\gamma$, while for $\alpha=1$ we have $P(k)\sim\kappa\log k$
with the natural logarithm. These implications of the exact increment law are proved here.

Source: [H. Tettelin, D. Riley, C. Cattuto and D. Medini, *Comparative genomics: the bacterial
pan-genome* (pp. 472–477, Heaps' law model)][tettelin2008comparative] (not read; unverified).

Source: [N. M. Chaudhari, V. K. Gupta and C. Dutta, *BPGA: an ultra-fast pan-genome analysis
pipeline* (Methods, Pan-genome profile analysis)][chaudhari2016bpga] (not read; unverified). -/
public theorem heaps_law {Ω F : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (genome : Ω → ℕ → Finset F) {P : ℕ → ℝ}
    (hP : ∀ k, P k = ∫ ω, ((sizeCurves
      (fun (i : Fin k) (f : ↥((range k).biUnion (genome ω))) => f.val ∈ genome ω i)
      (Equiv.refl _) k).1 : ℝ) ∂(μ : Measure Ω))
    {κ α : ℝ} (hκ : 0 < κ) (hΔ : ∀ n : ℕ, P (n + 1) - P n = κ * ((n : ℝ) + 1) ^ (-α)) :
    (Bornology.IsBounded (Set.range P) ↔ 1 < α) ∧
      (1 < α → ∃ L : ℝ, Tendsto P atTop (𝓝 L)) ∧
      (α < 1 → 0 < 1 - α ∧ (P ~[atTop] fun k : ℕ => κ / (1 - α) * (k : ℝ) ^ (1 - α))) ∧
      (α = 1 → P ~[atTop] fun k : ℕ => κ * Real.log k) := by
  have hzero : P 0 = 0 := by
    rw [hP]
    refine integral_eq_zero_of_ae (.of_forall fun ω => ?_)
    simp [sizeCurves]
  let Δ := fun n : ℕ => κ * ((n : ℝ) + 1) ^ (-α)
  have hsum (k : ℕ) : ∑ n ∈ range k, Δ n = P k := by
    simp only [Δ, ← hΔ, sum_range_sub, hzero, sub_zero]
  have hs : Summable Δ ↔ 1 < α := by
    simp only [Δ, summable_mul_left_iff hκ.ne']
    simpa only [Nat.cast_add_one, neg_lt_neg_iff] using
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-α)) 1).trans Real.summable_nat_rpow
  have hconv (h : 1 < α) : Tendsto P atTop (𝓝 (∑' n, Δ n)) := by
    simpa only [hsum] using (hs.mpr h).hasSum.tendsto_sum_nat
  refine ⟨⟨?_, fun h => Metric.isBounded_range_of_tendsto P (hconv h)⟩,
    fun h => ⟨_, hconv h⟩, fun h => ⟨sub_pos.mpr h, power_growth hκ h hΔ⟩, ?_⟩
  · intro hb
    obtain ⟨C, hC⟩ := hb.bddAbove
    refine hs.mp (summable_of_sum_range_le (c := C) (fun n => by dsimp [Δ]; positivity) ?_)
    exact fun k => (hsum k).le.trans (hC (Set.mem_range_self k))
  · rintro rfl
    have hH : (fun n : ℕ => (harmonic n : ℝ)) ~[atTop] fun n : ℕ => Real.log n := by
      simpa [hyperharmonic_one] using hyperharmonic_isEquivalent 1 le_rfl
    refine ((IsEquivalent.refl (u := fun _ : ℕ => κ)).mul hH).congr_left (.of_forall fun k => ?_)
    rw [← hsum k]
    simp [Δ, harmonic, mul_sum, Real.rpow_neg_one]

end Domains.Biology.Omics.PanGenomeCurves
