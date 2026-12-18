/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation
public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.Probability.Combinatorics.RandomSubset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Real
import MathlibExt.Probability.HoeffdingBounded

/-!
# Tail bounds for heterogeneous Bernoulli products

Independent heterogeneous Bernoulli coordinates under `randomSubsetLaw`: each coordinate `i`
is `1` with probability `p i` and `0` otherwise. The probability that the coordinate sum
reaches a threshold admits an exact finite expansion over outcome strings, and Hoeffding's
inequality gives exponential upper and lower tail bounds.

## Main results

* `integral_coordVar`: the mean of coordinate `i` is `p i`.
* `iIndepFun_coordVar`: the coordinates are independent.
* `measureReal_sum_ge_eq_sum`: exact finite threshold expansion.
* `measureReal_sum_ge_le_exp`: Hoeffding upper tail bound.
* `measureReal_sum_le_le_exp`: Hoeffding lower tail bound.

References: W. Hoeffding, Probability inequalities for sums of bounded random variables,
Journal of the American Statistical Association 58 (1963), 13-30.
-/

@[expose] public section

namespace MathlibExt.Probability.BernoulliProductTail

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped BigOperators NNReal ProbabilityTheory unitInterval

/-- **Coordinate variable.** The indicator that coordinate `i` of the outcome `ω` is `true`:
`1` if `ω i` is `true` and `0` otherwise. -/
noncomputable def coordVar {α : Type*} [Fintype α] (i : α) (ω : α → Bool) : ℝ :=
  if ω i then 1 else 0

/-- **Mean of a coordinate variable.** The expectation of `coordVar i` under
`randomSubsetLaw p` equals the success probability `p i`. -/
theorem integral_coordVar {α : Type*} [Fintype α] (p : α → I) (i : α) :
    (randomSubsetLaw p)[coordVar i] = (p i : ℝ) := by
  have hf : AEStronglyMeasurable (fun b : Bool => if b then (1 : ℝ) else 0)
      (bernoulliMeasure true false (p i)) :=
    Measurable.aestronglyMeasurable Measurable.of_discrete
  have hcomp := integral_comp_eval
    (μ := fun j => bernoulliMeasure true false (p j))
    (f := fun b : Bool => if b then (1 : ℝ) else 0) (i := i) hf
  have hbern := integral_bernoulliMeasure (x := true) (y := false)
    (p := p i) (fun b : Bool => if b then (1 : ℝ) else 0)
  change ∫ ω, coordVar i ω ∂(randomSubsetLaw p) = (p i : ℝ)
  unfold randomSubsetLaw coordVar
  rw [hcomp]
  rw [hbern]
  simp

/-- **Independence of the coordinate variables.** The family `coordVar` of coordinate
indicators is independent under `randomSubsetLaw p`. -/
theorem iIndepFun_coordVar {α : Type*} [Fintype α] (p : α → I) :
    iIndepFun coordVar (randomSubsetLaw p) := by
  unfold randomSubsetLaw
  have hX : ∀ i : α, AEMeasurable
      (fun b : Bool => if b then (1 : ℝ) else 0)
      (bernoulliMeasure true false (p i)) := by
    intro i
    exact Measurable.aemeasurable Measurable.of_discrete
  have h := iIndepFun_pi
    (μ := fun i => bernoulliMeasure true false (p i))
    (X := fun _ b => if b then (1 : ℝ) else 0) hX
  have heq : coordVar (α := α) = fun i ω => (if ω i then (1 : ℝ) else 0) := rfl
  rw [heq]
  exact h

/-- **Exact finite threshold expansion.** The probability under `randomSubsetLaw p` that the
coordinate sum reaches `T` equals the sum, over all outcome strings `b` meeting the threshold,
of the product of the coordinate masses. -/
theorem measureReal_sum_ge_eq_sum {k : ℕ} (p : Fin k → I) (T : ℝ) :
    (randomSubsetLaw p).real {ω | T ≤ ∑ i, coordVar i ω} =
      ∑ b ∈ Finset.univ.filter (fun b => T ≤ ∑ i, coordVar i b),
        ∏ i, if b i then (p i : ℝ) else 1 - (p i : ℝ) := by
  have hset : ({ω : Fin k → Bool | T ≤ ∑ i, coordVar i ω} : Set (Fin k → Bool)) =
      ↑(Finset.univ.filter (fun b : Fin k → Bool => T ≤ ∑ i, coordVar i b)) := by
    ext ω
    simp
  rw [hset, ← sum_measureReal_singleton]
  apply Finset.sum_congr rfl
  intro b _
  rw [randomSubsetLaw_real_singleton]

/-- **Hoeffding upper tail for sums of `[0, 1]`-valued variables.** Let `Z 0, …, Z (k - 1)` be
independent, almost everywhere measurable real random variables on a probability space, with
values almost surely in `[0, 1]`. If `∑ i, E[Z i] ≤ k * s` and `k * s ≤ T`, then the
probability that `∑ i, Z i` reaches `T` is at most `Real.exp (-2 * (T - k * s) ^ 2 / k)`. -/
private theorem measureReal_sum_ge_le_exp_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ} {Z : Fin k → Ω → ℝ}
    (h_indep : iIndepFun Z μ) (hmeas : ∀ i, AEMeasurable (Z i) μ)
    (hZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1) {s T : ℝ}
    (hsum_le : ∑ i, μ[Z i] ≤ (k : ℝ) * s) (hT : (k : ℝ) * s ≤ T) :
    μ.real {ω | T ≤ ∑ i, Z i ω} ≤ Real.exp (-2 * (T - k * s) ^ 2 / k) := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
    set t : ℝ := T / (k : ℝ) - s with htdef
    have hs_le : s ≤ T / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]
      have := hT
      linarith [mul_comm ((k : ℝ)) s]
    have ht : 0 ≤ t := by
      rw [htdef]
      linarith
    have h1k_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have hsub : {ω | T ≤ ∑ i, Z i ω} ⊆
        {ω | t ≤ (1 / (k : ℝ)) * ∑ i, Z i ω - (1 / (k : ℝ)) * ∑ i, μ[Z i]} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [htdef]
      have hST : T / (k : ℝ) ≤ (1 / (k : ℝ)) * ∑ i, Z i ω := by
        have hmul : (1 / (k : ℝ)) * T ≤ (1 / (k : ℝ)) * ∑ i, Z i ω :=
          mul_le_mul_of_nonneg_left hω (le_of_lt h1k_pos)
        have heq : (1 / (k : ℝ)) * T = T / (k : ℝ) := by ring
        linarith
      have hM : (1 / (k : ℝ)) * ∑ i, μ[Z i] ≤ s := by
        have hmul : (1 / (k : ℝ)) * ∑ i, μ[Z i] ≤ (1 / (k : ℝ)) * ((k : ℝ) * s) :=
          mul_le_mul_of_nonneg_left hsum_le (le_of_lt h1k_pos)
        have heq : (1 / (k : ℝ)) * ((k : ℝ) * s) = s := by field_simp
        linarith
      linarith
    have hmono := measureReal_mono hsub (measure_ne_top μ _)
    have hbound :=
      MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le
        (μ := μ) (Z := Z) (n := k) h_indep hmeas (a := (0 : ℝ)) (b := (1 : ℝ)) hZ ht
    have hexp_eq : (-2 * (k : ℝ) * t ^ 2 / (1 - 0) ^ 2 : ℝ) =
        (-2 * (T - (k : ℝ) * s) ^ 2 / (k : ℝ) : ℝ) := by
      rw [htdef]
      field_simp
      ring
    calc μ.real {ω | T ≤ ∑ i, Z i ω}
        ≤ μ.real {ω | t ≤ (1 / (k : ℝ)) * ∑ i, Z i ω - (1 / (k : ℝ)) * ∑ i, μ[Z i]} :=
          hmono
      _ ≤ Real.exp (-2 * (k : ℝ) * t ^ 2 / (1 - 0) ^ 2) := hbound
      _ = Real.exp (-2 * (T - (k : ℝ) * s) ^ 2 / (k : ℝ)) := by rw [hexp_eq]
      _ = Real.exp (-2 * (T - k * s) ^ 2 / k) := by norm_cast

/-- For a finite index type `α`, a coordinate `i : α`, and a Boolean outcome `ω : α → Bool`,
the value of `coordVar i ω` lies in `[0, 1]`. -/
private theorem coordVar_mem_Icc {α : Type*} [Fintype α] (i : α) (ω : α → Bool) :
    coordVar i ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold coordVar
  cases ω i <;> simp

/-- **Hoeffding upper tail bound.** If every success probability `p i` is at most `s` and
`(k : ℝ) * s ≤ T`, the probability that the coordinate sum reaches `T` is at most
`Real.exp (-2 * (T - k * s) ^ 2 / k)`. At `k = 0` the exponent divides by the real cast of
`k`, so the bound is `Real.exp 0 = 1` by real division, and the inequality is the trivial
probability bound. -/
theorem measureReal_sum_ge_le_exp {k : ℕ} (p : Fin k → I) (s T : ℝ)
    (hs : ∀ i, (p i : ℝ) ≤ s) (hT : (k : ℝ) * s ≤ T) :
    (randomSubsetLaw p).real {ω | T ≤ ∑ i, coordVar i ω} ≤
      Real.exp (-2 * (T - k * s) ^ 2 / k) := by
  refine measureReal_sum_ge_le_exp_of_mem_Icc (iIndepFun_coordVar p)
    (fun i => Measurable.of_discrete.aemeasurable)
    (fun i => Filter.Eventually.of_forall (coordVar_mem_Icc i)) ?_ hT
  calc ∑ i, (randomSubsetLaw p)[coordVar i] = ∑ i, (p i : ℝ) :=
        Finset.sum_congr rfl (fun i _ => integral_coordVar p i)
    _ ≤ ∑ _i : Fin k, s := Finset.sum_le_sum (fun i _ => hs i)
    _ = (k : ℝ) * s := by simp [Finset.sum_const, Finset.card_univ]

/-- **Hoeffding lower tail bound.** If every `c ≤ p i` and `T ≤ (k : ℝ) * c`, the probability
that the coordinate sum is at most `T` is at most
`Real.exp (-2 * (k * c - T) ^ 2 / k)`. At `k = 0` the exponent divides by the real cast of
`k`, so the bound is `Real.exp 0 = 1` by real division, and the inequality is the trivial
probability bound. -/
theorem measureReal_sum_le_le_exp {k : ℕ} (p : Fin k → I) (c T : ℝ)
    (hc : ∀ i, c ≤ (p i : ℝ)) (hT : T ≤ (k : ℝ) * c) :
    (randomSubsetLaw p).real {ω | ∑ i, coordVar i ω ≤ T} ≤
      Real.exp (-2 * (k * c - T) ^ 2 / k) := by
  have hsum_id : ∀ ω : Fin k → Bool,
      ∑ i, (1 - coordVar i ω) = (k : ℝ) - ∑ i, coordVar i ω := by
    intro ω
    rw [Finset.sum_sub_distrib]
    congr 1
    simp [Finset.sum_const, Finset.card_univ]
  have hev_eq : {ω : Fin k → Bool | ∑ i, coordVar i ω ≤ T} =
      {ω | (k : ℝ) - T ≤ ∑ i, (1 - coordVar i ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hsum_id]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  have hgap_eq : (k : ℝ) * c - T = ((k : ℝ) - T) - (k : ℝ) * (1 - c) := by ring
  rw [hev_eq, hgap_eq]
  -- Apply the upper tail bound to the complementary indicators `1 - coordVar i`.
  refine measureReal_sum_ge_le_exp_of_mem_Icc (Z := fun i ω => 1 - coordVar i ω) (s := 1 - c)
    ((iIndepFun_coordVar p).comp (fun _ x => 1 - x) (fun _ => measurable_const.sub measurable_id))
    (fun i => Measurable.of_discrete.aemeasurable)
    (fun i => Filter.Eventually.of_forall fun ω => Set.Icc.one_sub_mem (coordVar_mem_Icc i ω))
    ?_ (by linarith)
  calc ∑ i, (randomSubsetLaw p)[fun ω => 1 - coordVar i ω] = ∑ i, (1 - (p i : ℝ)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [integral_sub (integrable_const 1) Integrable.of_finite, integral_coordVar]
        simp
    _ ≤ ∑ _i : Fin k, (1 - c) := Finset.sum_le_sum (fun i _ => by linarith [hc i])
    _ = (k : ℝ) * (1 - c) := by simp [Finset.sum_const, mul_sub]

end MathlibExt.Probability.BernoulliProductTail
