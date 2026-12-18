/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
public import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Permutation (group-invariance) p-values are valid

Let a finite group `G` act on the sample space `Ω` and let the null law `μ` be invariant under
`G` (`SMulInvariantMeasure G Ω μ`); permutations of exchangeable observations and sign flips of
symmetric ones are the standard examples. For a test statistic `T : Ω → ℝ`, the permutation
p-value is the fraction of the orbit at least as extreme as the observed statistic,
`p(ω) = #{g ∈ G | T(g • ω) ≥ T(ω)} / |G|`.

## Main results

* `card_filter_rankCount_le`: for any `t : G → ℝ`, at most `k` elements `h` have
  `#{g | t h ≤ t g} ≤ k` (a deterministic counting lemma).
* `isValidPValue_permutationPValue`: the permutation p-value is valid,
  `μ {p ≤ α} ≤ α` for every `α ∈ [0, 1]` (Lehmann and Romano 2005, §15.2;
  Hemerik and Goeman 2018).
* `measure_eq_card_div_of_ae_card_filter_smul_mem_eq`: under an invariant law, if almost every
  `ω` is moved into a set `A` by exactly `c` group elements, then `μ A = c / |G|`.

The version with `B` random group elements, `p = (1 + #{b | T(g_b • ω) ≥ T(ω)}) / (B + 1)`
(Phipson and Smyth 2010), is `isValidPValue_monteCarloPermutationPValue` in
`MathlibExt/Probability/Statistics/MultipleTesting/MonteCarloPermutationPValue.lean`.

## References

* J. Hemerik and J. Goeman, *Exact testing with random permutations*, TEST 27 (2018),
  811–825.
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer (2005),
  §15.2.
* B. Phipson and G. K. Smyth, *Permutation p-values should never be zero*, Stat. Appl. Genet.
  Mol. Biol. 9 (2010), Article 39.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.MultipleTesting

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] (G : Type*) [Group G] [Fintype G] [MulAction G Ω]

/-- The permutation (group-invariance) p-value of the statistic `T` at `ω`: the fraction of
group elements `g` with `T (g • ω) ≥ T ω`. -/
noncomputable def permutationPValue (T : Ω → ℝ) (ω : Ω) : ℝ :=
  ((Finset.univ.filter fun g : G => T ω ≤ T (g • ω)).card : ℝ) / Fintype.card G

omit [Group G] in
/-- Counting lemma: for any family of reals `t` indexed by `G` and any `k`, at most `k`
elements `h` have rank count `#{g | t h ≤ t g}` at most `k`. -/
theorem card_filter_rankCount_le (t : G → ℝ) (k : ℕ) :
    (Finset.univ.filter fun h : G =>
        (Finset.univ.filter fun g : G => t h ≤ t g).card ≤ k).card ≤ k := by
  set S := Finset.univ.filter fun h : G =>
    (Finset.univ.filter fun g : G => t h ≤ t g).card ≤ k
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  obtain ⟨h₀, hh₀, hmin⟩ := S.exists_min_image t hS
  refine le_trans (Finset.card_le_card fun h hh => ?_) (Finset.mem_filter.1 hh₀).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hmin h hh

variable {G}

omit [MeasurableSpace Ω] in
/-- Reindexing the orbit: the p-value at `h • ω` counts the orbit of `ω` against `T (h • ω)`. -/
private theorem card_filter_smul (T : Ω → ℝ) (ω : Ω) (h : G) :
    (Finset.univ.filter fun g : G => T (h • ω) ≤ T (g • h • ω)).card =
      (Finset.univ.filter fun g : G => T (h • ω) ≤ T (g • ω)).card := by
  refine Finset.card_bij (fun g _ => g * h) (fun g hg => ?_) (fun a _ b _ hab => ?_)
    (fun g hg => ⟨g * h⁻¹, ?_, by simp⟩)
  · simpa [mul_smul] using hg
  · simpa using hab
  · simpa [mul_smul] using hg

private theorem measurable_permutationPValue (hsmul : ∀ g : G, Measurable fun ω : Ω => g • ω)
    {T : Ω → ℝ} (hT : Measurable T) : Measurable (permutationPValue G T) := by
  have h : ∀ ω, ((Finset.univ.filter fun g : G => T ω ≤ T (g • ω)).card : ℝ) =
      ∑ g : G, Set.indicator {ω | T ω ≤ T (g • ω)} (fun _ => (1 : ℝ)) ω := by
    intro ω
    simp [Set.indicator_apply, Finset.sum_boole]
  unfold permutationPValue
  simp_rw [h]
  refine Measurable.div_const (Finset.measurable_sum _ fun g _ => ?_) _
  exact measurable_const.indicator (measurableSet_le hT (hT.comp (hsmul g)))

/-- Let a finite group `G` act on a measurable space `Ω` by measurable maps `ω ↦ g • ω`, and let
`μ` be a `G`-invariant measure on `Ω`. For a measurable set `A` with decidable membership,
`|G| * μ A` equals the lower integral with respect to `μ` of the number of elements `g : G` such
that `g • ω ∈ A`. -/
private theorem card_mul_measure_eq_lintegral_card_filter (μ : Measure Ω)
    [SMulInvariantMeasure G Ω μ] (hsmul : ∀ g : G, Measurable fun ω : Ω => g • ω)
    {A : Set Ω} (hA : MeasurableSet A) [DecidablePred (· ∈ A)] :
    (Fintype.card G : ENNReal) * μ A =
      ∫⁻ ω, ((Finset.univ.filter fun g : G => g • ω ∈ A).card : ENNReal) ∂μ := by
  have hSh : ∀ g : G, MeasurableSet ((fun ω => g • ω) ⁻¹' A) := fun g => hsmul g hA
  have hpt : ∀ ω, ((Finset.univ.filter fun g : G => g • ω ∈ A).card : ENNReal) =
      ∑ g : G, ((fun ω => g • ω) ⁻¹' A).indicator (fun _ => (1 : ENNReal)) ω := by
    intro ω
    simp [Set.indicator, Finset.sum_boole]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun g _ => (measurable_const.indicator (hSh g))]
  simp_rw [lintegral_indicator_const (hSh _), one_mul,
    SMulInvariantMeasure.measure_preimage_smul _ hA]
  simp

/-- Lehmann and Romano (2005), §15.2; Hemerik and Goeman (2018): if the law `μ` is invariant
under the action of a finite group `G`, the permutation p-value of any measurable statistic is
valid. -/
theorem isValidPValue_permutationPValue (μ : Measure Ω) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G Ω μ] (hsmul : ∀ g : G, Measurable fun ω : Ω => g • ω)
    {T : Ω → ℝ} (hT : Measurable T) :
    IsValidPValue μ (permutationPValue G T) := by
  intro α hα
  set N := Fintype.card G
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  set S := {ω | permutationPValue G T ω ≤ α}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_permutationPValue hsmul hT) measurable_const
  -- pointwise: few group elements move `ω` into the rejection region
  have hpt : ∀ ω,
      ((Finset.univ.filter fun h : G => h • ω ∈ S).card : ENNReal) ≤ ENNReal.ofReal (α * N) := by
    intro ω
    have hcount : (Finset.univ.filter fun h : G => h • ω ∈ S).card ≤ ⌊α * N⌋₊ := by
      refine le_trans (Finset.card_le_card fun h hh => ?_)
        (card_filter_rankCount_le G (fun g => T (g • ω)) ⌊α * N⌋₊)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Set.mem_ofPred_eq,
        permutationPValue, card_filter_smul] at hh ⊢
      rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at hh
      exact Nat.le_floor hh
    calc ((Finset.univ.filter fun h : G => h • ω ∈ S).card : ENNReal)
        ≤ (⌊α * N⌋₊ : ENNReal) := by exact_mod_cast hcount
      _ ≤ ENNReal.ofReal (α * N) := by
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (Nat.floor_le (mul_nonneg hα.1 hN.le))
  have hle : (N : ENNReal) * μ S ≤ (N : ENNReal) * ENNReal.ofReal α := by
    calc (N : ENNReal) * μ S
        = ∫⁻ ω, ((Finset.univ.filter fun h : G => h • ω ∈ S).card : ENNReal) ∂μ :=
          card_mul_measure_eq_lintegral_card_filter μ hsmul hS
      _ ≤ ∫⁻ _, ENNReal.ofReal (α * N) ∂μ := lintegral_mono hpt
      _ = (N : ENNReal) * ENNReal.ofReal α := by
          rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul hα.1,
            ENNReal.ofReal_natCast, mul_comm]
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)).1
    hle

open Classical in
/-- **Averaging over an invariant finite group.** If the law `μ` is invariant under the action of a
finite group `G`, and for `μ`-almost every `ω` exactly `c` group elements `g` move `ω` into the
measurable set `A`, then `μ A = c / |G|`. Summing `μ (g⁻¹ • A) = μ A` over `G` turns `|G| μ A`
into the integral of the number of such `g`. -/
theorem measure_eq_card_div_of_ae_card_filter_smul_mem_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G Ω μ] (hsmul : ∀ g : G, Measurable fun ω : Ω => g • ω)
    {A : Set Ω} (hA : MeasurableSet A) {c : ℕ}
    (hc : ∀ᵐ ω ∂μ, (Finset.univ.filter fun g : G => g • ω ∈ A).card = c) :
    μ A = (c : ENNReal) / Fintype.card G := by
  have hsum := card_mul_measure_eq_lintegral_card_filter μ hsmul hA
  have hpt : (fun ω => ((Finset.univ.filter fun g : G => g • ω ∈ A).card : ENNReal))
      =ᵐ[μ] fun _ => (c : ENNReal) := hc.mono fun _ hω => congrArg Nat.cast hω
  rw [lintegral_congr_ae hpt, lintegral_const, measure_univ, mul_one] at hsum
  have hG : (Fintype.card G : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [ENNReal.eq_div_iff hG (ENNReal.natCast_ne_top _)]
  exact hsum

end MathlibExt.Probability.Statistics.MultipleTesting
