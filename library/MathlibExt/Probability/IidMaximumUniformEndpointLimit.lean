/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import MathlibExt.Probability.Distributions.ExponentialMaximum

/-!
# Endpoint scaling of a uniform maximum

For the maximum `M_n` of `n` independent uniform observations on `[0, 1]`, the probability
`P(n (M_n - 1) ≤ x)` tends to `exp x` for every `x ≤ 0`.
-/

public section

universe u

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace MathlibExt.Probability.IidMaximumWanted

/-- **Endpoint scaling of a uniform maximum.** Let `X 0, X 1, …` be mutually independent, each
uniformly distributed on `[0, 1]`, and let `M_n` be the maximum of the first `n` of them. For
every fixed `x ≤ 0`, `P(n (M_n - 1) ≤ x) → e^x` as `n → ∞`. (The term `n = 0` does not affect
the limit.)

Source: R. A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg slides, June
2008, slide 7, example 1 (uniform law, `a_n = 1/n`, `b_n = 1`),
https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf. -/
theorem uniform_maximum_endpoint_limit {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hunif : ∀ i, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P) (x : ℝ) (hx : x ≤ 0) :
    Tendsto (fun n : ℕ => P.real {ω | (n : ℝ) * ((⨆ i : Fin n, X i ω) - 1) ≤ x}) atTop
      (𝓝 (Real.exp x)) := by
  refine (Real.tendsto_one_add_div_pow_exp x).congr' ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (-x)]
    with n hn hnx
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfin : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let t := 1 + x / (n : ℝ)
  have ht₀ : 0 ≤ t := by
    dsimp only [t]
    rw [← neg_le_iff_add_nonneg', le_div_iff₀ hpos, neg_one_mul]
    exact neg_le.mp hnx
  have ht₁ : t ≤ 1 := add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hx hpos.le)
  have hevent : {ω | (n : ℝ) * ((⨆ i : Fin n, X i ω) - 1) ≤ x} =
      {ω | (⨆ i : Fin n, X i ω) ≤ t} := by
    ext ω
    simp only [mem_ofPred_eq, ← le_div_iff₀' hpos, sub_le_iff_le_add, t, add_comm (1 : ℝ)]
  have hcut : Icc (0 : ℝ) 1 ∩ Iic t = Icc 0 t := by
    rw [← Ici_inter_Iic, inter_assoc, Iic_inter_Iic, inf_eq_right.mpr ht₁, Ici_inter_Iic]
  have hsingle (i : ℕ) : P.real {ω | X i ω ≤ t} = t := by
    change P.real (X i ⁻¹' Iic t) = t
    apply (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg ht₀).mp
    rw [ofReal_measureReal, ← Measure.map_apply (hX i) measurableSet_Iic, (hunif i).map_eq,
      cond_apply measurableSet_Icc, hcut]
    simp [Real.volume_Icc]
  rw [hevent, (hind.precomp (Fin.val_injective (n := n))).measureReal_iSup_le]
  simp_rw [hsingle]
  simp [t]

end MathlibExt.Probability.IidMaximumWanted
