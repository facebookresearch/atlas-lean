/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Stochastic movement of infectives on a travel network

The cities form a finite type `ι`, and `p i j ∈ [0, 1]` is the day's origin-destination
probability, the proportion of the people of city `i` who are in city `j` at the end of the day
(`p i i` is the proportion who stay). After the within-city step, city `i` has `I i` infectives.
Each infective `m` of city `i` is assigned to every destination `j`, `j = i` included, by an
independent Bernoulli trial `B_mj` with success probability `p i j` (`trialLaw`, a law on the
outcomes of the trials `Trial I`). The raw counts `M̃_ij = ∑_m B_mj` (`rawCount`) of city `i`
need not sum to `I i`. Where they do, they are kept; where they do not, they are rescaled to the
patch total, `I_i M̃_ij / ∑_l M̃_il` (`rescaledCount`), and rounded by a supplied map, except that
supplied counts replace them when all raw counts of city `i` vanish (`movedCount`): the source
specifies neither the rounding convention nor that case. The new infective count of city `j` is
`I'_j = ∑_i M_ij` (`newInfectives`), and `movementLaw` is the law of `I'`.

## Main definitions

* `Trial`, `trialLaw`: the Bernoulli trials of one day's movement and their joint law.
* `rawCount`, `rescaledCount`, `movedCount`: the raw, rescaled and moved counts `M̃_ij`,
  `I_i M̃_ij / ∑_l M̃_il` and `M_ij`.
* `newInfectives`, `movementLaw`: the new infective counts `I'_j = ∑_i M_ij` and their law.

## Main results

* `movedCount_eq_rounding_rescaledCount`: for a rounding map that fixes the natural numbers,
  `M_ij` is the rounded rescaled count whenever the raw counts of city `i` do not all vanish.
* `sum_rescaledCount`: before rounding, the rescaled counts of city `i` sum to `I i`.
* `integral_rawCount`: `E[M̃_ij] = I_i p_ij`; `integral_sum_rawCount`: if the probabilities
  `p i j` of city `i` sum to `1`, then `E[∑_j M̃_ij] = I_i`.
* `trialLaw_real_sum_rawCount_eq_zero`: the raw counts of city `i` all vanish with probability
  `∏_j (1 - p_ij) ^ I_i`.

Source: S. Lai, N. W. Ruktanonchai, L. Zhou et al., "Effect of non-pharmaceutical interventions
to contain COVID-19 in China", Nature 585 (2020), Methods, "Data analysis", subsection
"Movement", https://doi.org/10.1038/s41586-020-2293-x.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.TravelNetworkInfectiveMovement

open MeasureTheory ProbabilityTheory

variable {ι : Type*}

/-- The Bernoulli trials of one day's movement, for the infective counts `I i` of the cities:
the trial `⟨i, m, j⟩` decides whether the `m`-th infective of city `i` is counted in city `j`.

Source: S. Lai, N. W. Ruktanonchai, L. Zhou et al., "Effect of non-pharmaceutical interventions
to contain COVID-19 in China", Nature 585 (2020), Methods, "Data analysis", subsection
"Movement", https://doi.org/10.1038/s41586-020-2293-x. -/
abbrev Trial (I : ι → ℕ) : Type _ := (i : ι) × Fin (I i) × ι

/-- The joint law of the trials: the trials `B_mj` of the infectives `m` of every city `i` for
every destination `j` are independent, and `B_mj` is `true` with probability `p i j` and `false`
with probability `1 - p i j`.

Source: S. Lai, N. W. Ruktanonchai, L. Zhou et al., "Effect of non-pharmaceutical interventions
to contain COVID-19 in China", Nature 585 (2020), Methods, "Data analysis", subsection
"Movement", https://doi.org/10.1038/s41586-020-2293-x. -/
noncomputable def trialLaw [Fintype ι] (p : ι → ι → unitInterval) (I : ι → ℕ) :
    Measure (Trial I → Bool) :=
  Measure.pi fun x : Trial I => bernoulliMeasure true false (p x.1 x.2.2)

instance instIsProbabilityMeasureTrialLaw [Fintype ι] (p : ι → ι → unitInterval) (I : ι → ℕ) :
    IsProbabilityMeasure (trialLaw p I) := by
  unfold trialLaw
  infer_instance

/-- The raw count `M̃_ij = ∑_m B_mj` of city `i` for destination `j`: the number of infectives of
city `i` whose trial for `j` succeeds, for the outcomes `B` of the trials.

Source: S. Lai, N. W. Ruktanonchai, L. Zhou et al., "Effect of non-pharmaceutical interventions
to contain COVID-19 in China", Nature 585 (2020), Methods, "Data analysis", subsection
"Movement", https://doi.org/10.1038/s41586-020-2293-x. -/
def rawCount {I : ι → ℕ} (B : Trial I → Bool) (i j : ι) : ℕ :=
  ∑ m : Fin (I i), (B ⟨i, m, j⟩).toNat

/-- The raw count of city `i` for destination `j` rescaled to the patch total,
`I_i M̃_ij / ∑_l M̃_il`, in `ℝ` (it is `0` when all raw counts of city `i` vanish).

Source: S. Lai, N. W. Ruktanonchai, L. Zhou et al., "Effect of non-pharmaceutical interventions
to contain COVID-19 in China", Nature 585 (2020), Methods, "Data analysis", subsection
"Movement", https://doi.org/10.1038/s41586-020-2293-x. -/
noncomputable def rescaledCount [Fintype ι] {I : ι → ℕ} (B : Trial I → Bool) (i j : ι) : ℝ :=
  (I i : ℝ) * rawCount B i j / ((∑ l, rawCount B i l : ℕ) : ℝ)

/-- The number `M_ij` of infectives moved from city `i` to city `j`. If the raw counts of city
`i` sum to `I i`, it is the raw count `M̃_ij`. Otherwise it is the rescaled count
`I_i M̃_ij / ∑_l M̃_il` rounded by the supplied map `rounding`, or the supplied count
`fallback i j` when all raw counts of city `i` vanish (then `I i ≠ 0`). The source specifies
neither the rounding convention nor that case.

Source: S. Lai, N. W. Ruktanonchai, L. Zhou et al., "Effect of non-pharmaceutical interventions
to contain COVID-19 in China", Nature 585 (2020), Methods, "Data analysis", subsection
"Movement", https://doi.org/10.1038/s41586-020-2293-x. -/
noncomputable def movedCount [Fintype ι] (rounding : ℝ → ℕ) (fallback : ι → ι → ℕ)
    {I : ι → ℕ} (B : Trial I → Bool) (i j : ι) : ℕ :=
  if ∑ l, rawCount B i l = I i then rawCount B i j
  else if ∑ l, rawCount B i l = 0 then fallback i j
  else rounding (rescaledCount B i j)

/-- The new infective count `I'_j = ∑_i M_ij` of city `j`, the sum over the cities `i` of the
moved counts `movedCount rounding fallback B i j`.

Source: S. Lai, N. W. Ruktanonchai, L. Zhou et al., "Effect of non-pharmaceutical interventions
to contain COVID-19 in China", Nature 585 (2020), Methods, "Data analysis", subsection
"Movement", https://doi.org/10.1038/s41586-020-2293-x. -/
noncomputable def newInfectives [Fintype ι] (rounding : ℝ → ℕ) (fallback : ι → ι → ℕ)
    {I : ι → ℕ} (B : Trial I → Bool) (j : ι) : ℕ :=
  ∑ i, movedCount rounding fallback B i j

/-- **Stochastic movement of infectives on a travel network.** The law of the new infective
counts `I' = (I'_j)_j` after one day's movement, for the infective counts `I i` of the cities and
the day's origin-destination probabilities `p i j`, the proportion of the people of city `i` who
are in city `j` at the end of the day. Each infective `m` of each city `i` is assigned to every
destination `j`, `j = i` included, by independent Bernoulli trials `B_mj` with success
probability `p i j` (`trialLaw`), giving the raw counts `M̃_ij = ∑_m B_mj`. If the raw counts of
city `i` sum to `I i`, the moved counts are `M_ij = M̃_ij`; otherwise they are the rescaled counts
`I_i M̃_ij / ∑_l M̃_il` rounded by the supplied map `rounding`, or the supplied counts
`fallback i j` when all raw counts of city `i` vanish (`movedCount`). Then `I'_j = ∑_i M_ij`
(`newInfectives`).

The source specifies neither the rounding convention nor the case of vanishing raw counts. No
condition is imposed on `p`: for instance, the probabilities `p i j` of a city need not sum
to `1`.

Source: S. Lai, N. W. Ruktanonchai, L. Zhou et al., "Effect of non-pharmaceutical interventions
to contain COVID-19 in China", Nature 585 (2020), Methods, "Data analysis", subsection
"Movement", https://doi.org/10.1038/s41586-020-2293-x. -/
noncomputable def movementLaw [Fintype ι] (p : ι → ι → unitInterval) (rounding : ℝ → ℕ)
    (fallback : ι → ι → ℕ) (I : ι → ℕ) : Measure (ι → ℕ) :=
  (trialLaw p I).map (newInfectives rounding fallback)

instance instIsProbabilityMeasureMovementLaw [Fintype ι] (p : ι → ι → unitInterval)
    (rounding : ℝ → ℕ) (fallback : ι → ι → ℕ) (I : ι → ℕ) :
    IsProbabilityMeasure (movementLaw p rounding fallback I) := by
  unfold movementLaw
  infer_instance

/-- **Rounded rescaled counts.** For a rounding map that fixes the natural numbers, the moved
count `M_ij` is the rounded rescaled count `rounding (I_i M̃_ij / ∑_l M̃_il)` whenever the raw
counts of city `i` do not all vanish.

Source: derived here, for the movement rule of S. Lai, N. W. Ruktanonchai, L. Zhou et al.,
"Effect of non-pharmaceutical interventions to contain COVID-19 in China", Nature 585 (2020),
Methods, "Data analysis", subsection "Movement", https://doi.org/10.1038/s41586-020-2293-x. -/
theorem movedCount_eq_rounding_rescaledCount [Fintype ι] {rounding : ℝ → ℕ}
    (hrounding : ∀ n : ℕ, rounding n = n) (fallback : ι → ι → ℕ) {I : ι → ℕ}
    (B : Trial I → Bool) (i j : ι) (h : ∑ l, rawCount B i l ≠ 0) :
    movedCount rounding fallback B i j = rounding (rescaledCount B i j) := by
  unfold movedCount
  by_cases hI : ∑ l, rawCount B i l = I i
  · have hI' : ((∑ l, rawCount B i l : ℕ) : ℝ) = I i := by exact_mod_cast hI
    have h0 : (I i : ℝ) ≠ 0 := by
      rw [← hI']
      exact_mod_cast h
    simp only [hI, ↓reduceIte]
    rw [rescaledCount, hI', mul_div_cancel_left₀ _ h0, hrounding]
  · simp only [hI, h, ↓reduceIte]

/-- **Rescaling to the patch total.** If the raw counts of city `i` do not all vanish, the
rescaled counts `I_i M̃_ij / ∑_l M̃_il` of city `i`, before rounding, sum to `I i`.

Source: derived here, for the movement rule of S. Lai, N. W. Ruktanonchai, L. Zhou et al.,
"Effect of non-pharmaceutical interventions to contain COVID-19 in China", Nature 585 (2020),
Methods, "Data analysis", subsection "Movement", https://doi.org/10.1038/s41586-020-2293-x. -/
theorem sum_rescaledCount [Fintype ι] {I : ι → ℕ} (B : Trial I → Bool) (i : ι)
    (h : ∑ l, rawCount B i l ≠ 0) :
    ∑ j, rescaledCount B i j = I i := by
  have h' : ((∑ l, rawCount B i l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [rescaledCount]
  rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum, mul_div_assoc, div_self h', mul_one]

/-- **Mean raw count.** Under the joint law of the trials, the raw count of city `i` for
destination `j` has mean `E[M̃_ij] = I_i p_ij`.

Source: derived here, for the movement rule of S. Lai, N. W. Ruktanonchai, L. Zhou et al.,
"Effect of non-pharmaceutical interventions to contain COVID-19 in China", Nature 585 (2020),
Methods, "Data analysis", subsection "Movement", https://doi.org/10.1038/s41586-020-2293-x. -/
theorem integral_rawCount [Fintype ι] (p : ι → ι → unitInterval) (I : ι → ℕ) (i j : ι) :
    ∫ B, (rawCount B i j : ℝ) ∂trialLaw p I = I i * p i j := by
  have hterm : ∀ m : Fin (I i),
      ∫ B, ((B ⟨i, m, j⟩).toNat : ℝ) ∂trialLaw p I = p i j := by
    intro m
    rw [trialLaw]
    refine (integral_comp_eval (X := fun _ : Trial I => Bool)
      (μ := fun x : Trial I => bernoulliMeasure true false (p x.1 x.2.2)) (i := ⟨i, m, j⟩)
      (f := fun b : Bool => ((b.toNat : ℕ) : ℝ))
      (measurable_of_finite _).aestronglyMeasurable).trans ?_
    rw [integral_bernoulliMeasure]
    simp
  simp only [rawCount, Nat.cast_sum]
  rw [integral_finsetSum _ fun m _ => Integrable.of_finite]
  simp [hterm]

/-- **Mean raw total.** If the probabilities `p i j` of city `i` sum to `1`, the raw counts of
city `i` have total mean `E[∑_j M̃_ij] = I_i`.

Source: derived here, for the movement rule of S. Lai, N. W. Ruktanonchai, L. Zhou et al.,
"Effect of non-pharmaceutical interventions to contain COVID-19 in China", Nature 585 (2020),
Methods, "Data analysis", subsection "Movement", https://doi.org/10.1038/s41586-020-2293-x. -/
theorem integral_sum_rawCount [Fintype ι] (p : ι → ι → unitInterval) (I : ι → ℕ) (i : ι)
    (hp : ∑ j, (p i j : ℝ) = 1) :
    ∫ B, ((∑ j, rawCount B i j : ℕ) : ℝ) ∂trialLaw p I = I i := by
  simp only [Nat.cast_sum]
  rw [integral_finsetSum _ fun j _ => Integrable.of_finite]
  simp only [integral_rawCount, ← Finset.mul_sum, hp, mul_one]

/-- **All raw counts vanish.** Under the joint law of the trials, the raw counts of city `i` all
vanish with probability `∏_j (1 - p_ij) ^ I_i`.

Source: derived here, for the movement rule of S. Lai, N. W. Ruktanonchai, L. Zhou et al.,
"Effect of non-pharmaceutical interventions to contain COVID-19 in China", Nature 585 (2020),
Methods, "Data analysis", subsection "Movement", https://doi.org/10.1038/s41586-020-2293-x. -/
theorem trialLaw_real_sum_rawCount_eq_zero [Fintype ι] (p : ι → ι → unitInterval) (I : ι → ℕ)
    (i : ι) :
    (trialLaw p I).real {B | ∑ j, rawCount B i j = 0} = ∏ j, (1 - (p i j : ℝ)) ^ I i := by
  classical
  have hS : {B : Trial I → Bool | ∑ j, rawCount B i j = 0} =
      Set.univ.pi fun x : Trial I => {b : Bool | x.1 = i → b = false} := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, rawCount,
      Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, Bool.toNat_eq_zero]
    constructor
    · rintro h ⟨a, m, l⟩ rfl
      exact h l m
    · intro h l m
      exact h ⟨i, m, l⟩ rfl
  have hfac : ∀ x : Trial I,
      (bernoulliMeasure true false (p x.1 x.2.2) {b : Bool | x.1 = i → b = false}).toReal =
        if x.1 = i then 1 - (p x.1 x.2.2 : ℝ) else 1 := by
    rintro ⟨a, m, l⟩
    by_cases ha : a = i
    · subst ha
      have hset : {b : Bool | a = a → b = false} = {false} := by ext b; simp
      rw [hset, ← measureReal_def,
        bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp)
          (by simp)]
      simp
    · have hset : {b : Bool | a = i → b = false} = Set.univ := by ext b; simp [ha]
      simp [ha]
  rw [hS, measureReal_def, trialLaw, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [hfac]
  rw [Fintype.prod_sigma]
  have hinner : ∀ a : ι, (∏ y : Fin (I a) × ι, if a = i then 1 - (p a y.2 : ℝ) else 1) =
      if a = i then ∏ l, (1 - (p a l : ℝ)) ^ I a else 1 := by
    intro a
    split_ifs
    · simp [Fintype.prod_prod_type, Finset.prod_pow]
    · simp
  simp only [hinner, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

end Domains.Biology.Epidemiology.TravelNetworkInfectiveMovement
