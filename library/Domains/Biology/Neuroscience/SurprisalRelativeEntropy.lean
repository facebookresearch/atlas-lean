/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.WordSurprisal
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Surprisal as relative entropy of an update over complete structures

`WantedExt.Biology.SurprisalRelativeEntropyWanted.structurePrefixLaw` conditions the law of
complete structures on a string prefix.

## Main results

`WantedExt.Biology.SurprisalRelativeEntropyWanted.surprisalRelativeEntropy_spec` states that, for
a countable type `T` of complete structures with measurable singletons, a map `y : T → List V`,
`1 < b` and an updated prefix `u ++ [w]` of positive mass, Mathlib's natural-log divergence of
`structurePrefixLaw P y (u ++ [w])` with respect to `structurePrefixLaw P y u`, divided by
`ENNReal.ofReal (Real.log b)`, equals the next word's base-`b` surprisal under `P.map y`, which
also equals `ENNReal.ofReal` of the negative base-`b` logarithm of the ratio of the updated-prefix
mass to the prior-prefix mass.

Source: Roger Levy, "Expectation-based syntactic comprehension", Cognition 106(3) (2008),
1126–1177, Section 2.1, pp. 1130–1131, Equations (3)–(4),
https://doi.org/10.1016/j.cognition.2007.05.006.
-/

@[expose] public section

namespace WantedExt.Biology.SurprisalRelativeEntropyWanted

open MeasureTheory
open WantedExt.Biology.WordSurprisalWanted
open scoped ENNReal

/-- The law over complete structures conditioned on their strings beginning with `u`. -/
noncomputable def structurePrefixLaw {T V : Type*} [MeasurableSpace T]
    (P : PMF T) (y : T → List V) (u : List V) : Measure T :=
  ProbabilityTheory.cond P.toMeasure {t | u <+: y t}

private theorem prefix_mass {T V : Type*} [Countable T] [MeasurableSpace T]
    [MeasurableSingletonClass T] (P : PMF T) (y : T → List V) (u : List V) :
    P.toMeasure {t | u <+: y t} = prefixProbability (P.map y) u := by
  rw [prefixProbability, PMF.toOuterMeasure_map_apply,
    P.toMeasure_apply_eq_toOuterMeasure_apply (Set.to_countable _).measurableSet]
  rfl

private theorem klDiv_cond {T : Type*} [MeasurableSpace T] (μ : Measure T)
    [IsProbabilityMeasure μ] {s : Set T} (hs : MeasurableSet s) (hμs : μ s ≠ 0) :
    InformationTheory.klDiv (ProbabilityTheory.cond μ s) μ =
      ENNReal.ofReal (-Real.log (μ s).toReal) := by
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hμs
  have hac := ProbabilityTheory.cond_absolutelyContinuous (μ := μ) (s := s)
  have hrd := Measure.rnDeriv_smul_left_of_ne_top (μ.restrict s) μ
    (r := (μ s)⁻¹) (by simpa using hμs)
  have hllr : llr (ProbabilityTheory.cond μ s) μ =ᵐ[ProbabilityTheory.cond μ s]
      fun _ => -Real.log (μ s).toReal := by
    filter_upwards [hac.ae_le hrd, hac.ae_le (Measure.rnDeriv_restrict_self μ hs),
      ProbabilityTheory.ae_cond_mem hs] with x hx hy hxs
    simp only [llr_def, ProbabilityTheory.cond, hx, Pi.smul_apply, smul_eq_mul,
      hy, Set.indicator_of_mem hxs, Pi.one_apply, mul_one, ENNReal.toReal_inv,
      Real.log_inv]
  have hint : Integrable (llr (ProbabilityTheory.cond μ s) μ)
      (ProbabilityTheory.cond μ s) := (integrable_const _).congr hllr.symm
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint, integral_congr_ae hllr]
  simp

private theorem surprisal_base {q : ℝ≥0∞} (hq : q ≠ 0) (b : ℝ) (hb : 1 < b) :
    InformationTheory.surprisal q / ENNReal.ofReal (Real.logb 2 b) =
      ENNReal.ofReal (-Real.logb b q.toReal) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : 0 < Real.logb 2 b := div_pos (Real.log_pos hb) h2
  rw [InformationTheory.surprisal_of_ne_zero hq, ← ENNReal.ofReal_div_of_pos hbase]
  congr 1
  unfold Real.logb
  field_simp

/-- For countably many complete structures with an arbitrary map to finite strings, the
base-`b` relative entropy of the updated prefix law with respect to the prior prefix law equals
both the next word's surprisal under the pushforward language model and the negative base-`b`
logarithm of the ratio of prefix masses. The updated prefix has positive mass and `1 < b`.
Singletons are measurable; on a countable type this makes every subset measurable. Lists have
an implicit final end symbol. The map need not be injective, and the same `P` and `y` are used
for both prefixes, keeping extra-sentential context fixed. Divergence takes values in `ℝ≥0∞`;
Mathlib's natural-log divergence is converted to base `b` by division by `log b`.

Source: Roger Levy, "Expectation-based syntactic comprehension", Cognition 106(3) (2008),
1126–1177, Section 2.1, pp. 1130–1131, Equations (3)–(4),
https://doi.org/10.1016/j.cognition.2007.05.006. -/
public theorem surprisalRelativeEntropy_spec {T V : Type*} [Countable T]
    [MeasurableSpace T] [MeasurableSingletonClass T] (P : PMF T) (y : T → List V)
    (b : ℝ) (hb : 1 < b) (u : List V) (w : V)
    (huw : 0 < prefixProbability (P.map y) (u ++ [w])) :
    InformationTheory.klDiv (structurePrefixLaw P y (u ++ [w]))
        (structurePrefixLaw P y u) / ENNReal.ofReal (Real.log b) =
      wordSurprisal (P.map y) b u (some w) ∧
    wordSurprisal (P.map y) b u (some w) =
      ENNReal.ofReal (-Real.logb b
        (prefixProbability (P.map y) (u ++ [w]) /
          prefixProbability (P.map y) u).toReal)
    := by
  let A : Set T := {t | u <+: y t}
  let B : Set T := {t | u ++ [w] <+: y t}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have hBA : B ⊆ A := fun t ht => (List.prefix_append u [w]).trans ht
  have hBpos : 0 < P.toMeasure B := by
    simpa only [B, prefix_mass] using huw
  have hApos : 0 < P.toMeasure A := hBpos.trans_le (measure_mono hBA)
  have : IsProbabilityMeasure (structurePrefixLaw P y u) :=
    ProbabilityTheory.cond_isProbabilityMeasure (μ := P.toMeasure) hApos.ne'
  have hnested : ProbabilityTheory.cond (structurePrefixLaw P y u) B =
      structurePrefixLaw P y (u ++ [w]) := by
    simpa only [structurePrefixLaw, A, Set.inter_eq_right.mpr hBA] using
      ProbabilityTheory.cond_cond_eq_cond_inter hA hB P.toMeasure
  have hmass : structurePrefixLaw P y u B =
      prefixProbability (P.map y) (u ++ [w]) / prefixProbability (P.map y) u := by
    rw [structurePrefixLaw, ProbabilityTheory.cond_apply hA,
      Set.inter_eq_right.mpr hBA, ← ENNReal.div_eq_inv_mul]
    rw [show P.toMeasure B = prefixProbability (P.map y) (u ++ [w]) from prefix_mass P y _,
      show P.toMeasure A = prefixProbability (P.map y) u from prefix_mass P y _]
  have hq : prefixProbability (P.map y) (u ++ [w]) /
      prefixProbability (P.map y) u ≠ 0 := by
    refine ENNReal.div_ne_zero.mpr ⟨huw.ne', ?_⟩
    rw [← prefix_mass P y u]
    exact measure_ne_top _ _
  have hkl := klDiv_cond (structurePrefixLaw P y u) hB (by rwa [hmass])
  rw [hnested, hmass] at hkl
  have hword : wordSurprisal (P.map y) b u (some w) =
      ENNReal.ofReal (-Real.logb b
        (prefixProbability (P.map y) (u ++ [w]) /
          prefixProbability (P.map y) u).toReal) := by
    exact surprisal_base hq b hb
  constructor
  · rw [hkl, ← ENNReal.ofReal_div_of_pos (Real.log_pos hb), hword]
    congr 1
    simp [Real.logb, neg_div]
  · exact hword

end WantedExt.Biology.SurprisalRelativeEntropyWanted
