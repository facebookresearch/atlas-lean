/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CompoundPoisson
public import MathlibExt.Probability.Distributions.PoissonKernel
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi

/-! Tests for compound Poisson sums: a count of zero or two (mean `1`, variance `1`) of
independent `Po(3)` summands has mean `3` and variance `3 + 3² = 12`, so the `m² Var[N]` term
contributes `9` and the sum is strictly overdispersed; and a `Po(λ)` count of `Po(m)` summands has
mean `m λ` and variance `m λ (1 + m)`. -/

public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability
open scoped NNReal

namespace MathlibExtTest.Probability.CompoundPoisson

abbrev Ω := ℕ × (ℕ → ℕ)
noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
noncomputable abbrev counts := bernoulliMeasure (0 : ℕ) 2 half
noncomputable abbrev seqLaw := Measure.infinitePi (fun _ : ℕ ↦ poissonMeasure 3)
noncomputable abbrev P := counts.prod seqLaw
abbrev X (i : ℕ) (ω : Ω) : ℕ := ω.2 i
noncomputable abbrev S (ω : Ω) : ℝ := ((∑ i ∈ Finset.range ω.1, X i ω : ℕ) : ℝ)

-- The hypotheses hold on a product space, and both variance terms matter:
-- `m E[N] = 3` and `m² Var[N] = 9`.
theorem twoPoint_poisson_moments :
    MemLp S 2 P ∧ P[S] = 3 ∧ Var[S; P] = 12 ∧ P[S] < Var[S; P] := by
  have hn : HasLaw (Prod.fst : Ω → ℕ) counts P := measurePreserving_fst.hasLaw
  have hs : HasLaw (Prod.snd : Ω → ℕ → ℕ) seqLaw P := measurePreserving_snd.hasLaw
  have hx (i : ℕ) : HasLaw (X i) (poissonMeasure 3) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ poissonMeasure 3) i).hasLaw.comp hs
  have hi : iIndepFun X P := (iIndepFun_iff_hasLaw_Pi_infinitePi hx hs.aemeasurable).2 hs
  have hnx : IndepFun (Prod.fst : Ω → ℕ) (fun ω i ↦ X i ω) P :=
    indepFun_prod measurable_id measurable_id
  let C (n : ℕ) := (n : ℝ)
  have mC : Measurable C := measurable_of_countable C
  have hn₂ : MemLp (fun ω : Ω ↦ C ω.1) 2 P := hn.memLp_comp <|
    (memLp_two_iff_integrable_sq mC.aestronglyMeasurable).2 (integrable_bernoulliMeasure ..)
  have hen : P[fun ω : Ω ↦ C ω.1] = 1 := by
    change P[C ∘ Prod.fst] = 1
    rw [hn.integral_comp mC.aestronglyMeasurable, integral_bernoulliMeasure]
    norm_num [half, C]
  have hvn : Var[fun ω : Ω ↦ C ω.1; P] = 1 := by
    rw [variance_eq_sub hn₂, hen]
    change P[(fun n ↦ C n ^ 2) ∘ Prod.fst] - 1 ^ 2 = 1
    rw [hn.integral_comp (mC.pow_const 2).aestronglyMeasurable, integral_bernoulliMeasure]
    norm_num [half, C]
  obtain ⟨hmem, hmean, hvar⟩ := compoundPoisson_moments hn.aemeasurable hn₂ hx hi hnx
  obtain ⟨-, hlt⟩ := compoundPoisson_overdispersion hn.aemeasurable hn₂ hx hi hnx
  refine ⟨hmem, hmean.trans ?_, hvar.trans ?_, hlt (by norm_num) (by rw [hvn]; norm_num)⟩
  · rw [hen]
    norm_num
  · rw [hen, hvn]
    norm_num

-- A Poisson number of Poisson summands: `E[S] = m λ` and `Var[S] = m λ + m² λ`.
example {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N : Ω' → ℕ} {Y : ℕ → Ω' → ℕ} {m l : ℝ≥0} (hN : HasLaw N (poissonMeasure l) Q)
    (hY : ∀ i, HasLaw (Y i) (poissonMeasure m) Q) (hiid : iIndepFun Y Q)
    (hNY : IndepFun N (fun ω i ↦ Y i ω) Q) :
    Q[fun ω ↦ ((∑ i ∈ Finset.range (N ω), Y i ω : ℕ) : ℝ)] = (m : ℝ) * l ∧
      Var[fun ω ↦ ((∑ i ∈ Finset.range (N ω), Y i ω : ℕ) : ℝ); Q] = (m : ℝ) * l * (1 + m) := by
  have mC : Measurable fun n : ℕ ↦ (n : ℝ) := measurable_from_nat
  have hN₂ : MemLp (fun ω ↦ (N ω : ℝ)) 2 Q := hN.memLp_comp
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_natCast_sq_poissonMeasure l))
  have hE : Q[fun ω ↦ (N ω : ℝ)] = (l : ℝ) := by
    change Q[(fun n : ℕ ↦ (n : ℝ)) ∘ N] = _
    rw [hN.integral_comp mC.aestronglyMeasurable, integral_natCast_poissonMeasure]
  have hV : Var[fun ω ↦ (N ω : ℝ); Q] = (l : ℝ) := by
    change Var[(fun n : ℕ ↦ (n : ℝ)) ∘ N; Q] = _
    rw [← variance_map mC.aemeasurable hN.aemeasurable, hN.map_eq,
      variance_natCast_poissonMeasure]
  obtain ⟨-, hmean, hvar⟩ := compoundPoisson_moments hN.aemeasurable hN₂ hY hiid hNY
  refine ⟨hmean.trans (by rw [hE]), hvar.trans ?_⟩
  rw [hE, hV]
  ring

end MathlibExtTest.Probability.CompoundPoisson
