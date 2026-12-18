/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.PhredQuality
public import MathlibExt.Probability.Distributions.PoissonBinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Poisson-binomial null for variant bases

`WantedExt.Biology.VariantBasesNullWanted.callerMass` computes masses recursively;
`WantedExt.Biology.VariantBasesNullWanted.callerPValue` sums their finite upper tail.
`WantedExt.Biology.VariantBasesNullWanted.callsVariant` applies the strict Bonferroni
threshold, and `WantedExt.Biology.VariantBasesNullWanted.adjustedQuality` implements
the variant-base quality policy with default Q20.

## Main results

`WantedExt.Biology.VariantBasesNullWanted.variant_bases_poisson_binomial_null` identifies
the measurable non-reference count with the Poisson-binomial null law when it agrees
almost everywhere with independent measurable Bernoulli error indicators on a probability
space. It verifies the caller recurrence, upper tail, and quality-policy calculation for
nonnegative real qualities and a positive number of tests.

## References

A. Wilm et al., "LoFreq: a sequence-quality aware, ultra-sensitive variant caller
for uncovering cell-population heterogeneity from high-throughput sequencing datasets",
Nucleic Acids Research 40 (2012), 11189–11201, Materials and Methods, "Modeling sequencing
error", Equation (1), and "Sequencing quality", https://doi.org/10.1093/nar/gks918.
-/

@[expose] public section

namespace WantedExt.Biology.VariantBasesNullWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.ComputationalBiology.PhredQuality
open Domains.Biology.StatisticalGenetics.ReadMixtureContamination
open scoped NNReal BigOperators

/-- Masses computed by adding one trial at a time at the front of the vector: the empty
vector has mass `1` at `0` and `0` elsewhere; for `p : Fin (N + 1) → ℝ`, the mass at `0` is
`1 - p 0` times the mass of `Fin.tail p` at `0`, and the mass at `j + 1` is `p 0` times the
mass of `Fin.tail p` at `j` plus `1 - p 0` times its mass at `j + 1`. The recursion is defined
for every real `p`; its values are probabilities only when each `p i` lies in `[0, 1]`. -/
noncomputable def callerMass : {N : ℕ} → (Fin N → ℝ) → ℕ → ℝ
  | 0, _, j => if j = 0 then 1 else 0
  | _ + 1, p, 0 => (1 - p 0) * callerMass (Fin.tail p) 0
  | _ + 1, p, j + 1 =>
      p 0 * callerMass (Fin.tail p) j + (1 - p 0) * callerMass (Fin.tail p) (j + 1)

/-- The sum of the recursively computed masses `callerMass p j` over `K ≤ j ≤ N`, the upper
tail at the count `K`. -/
noncomputable def callerPValue {N : ℕ} (p : Fin N → ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc K N, callerMass p j

/-- A variant is called when `callerPValue p K` is strictly below the Bonferroni threshold
`0.05 / tests`. The number of tests is positive in the null-model statement. -/
def callsVariant {N : ℕ} (p : Fin N → ℝ) (K tests : ℕ) : Prop :=
  callerPValue p K < (0.05 : ℝ) / (tests : ℝ)

/-- Quality after the variant-base policy with threshold `T` (default `20`, that is Q20): a
variant base (`variant = true`) with quality `Q < T` is discarded (`none`), a variant base with
`T ≤ Q` receives quality `T`, and a reference base keeps its quality `Q`. -/
noncomputable def adjustedQuality (Q : ℝ≥0) (variant : Bool) (T : ℝ≥0 := 20) :
    Option ℝ≥0 :=
  if variant then if Q < T then none else some T else some Q

private theorem empty_mass (j : ℕ) :
    poissonBinomialPMF (Fin.elim0 : Fin 0 → ℝ) j = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp [poissonBinomialPMF]
  | succ j =>
      simpa only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] using
        poissonBinomialPMF_eq_zero_of_lt (Fin.elim0 : Fin 0 → ℝ) (Nat.zero_lt_succ j)

private theorem callerMass_eq {N : ℕ} (p : Fin N → ℝ) (j : ℕ) :
    callerMass p j = poissonBinomialPMF p j := by
  induction N generalizing j with
  | zero =>
      have hp : p = Fin.elim0 := by funext i; exact Fin.elim0 i
      rw [hp, empty_mass]
      rfl
  | succ N ih =>
      cases j with
      | zero =>
          change (1 - p 0) * callerMass (Fin.tail p) 0 = _
          rw [ih]
          simpa only [Fin.cons_self_tail] using
            (poissonBinomialPMF_cons_zero (p 0) (Fin.tail p)).symm
      | succ j =>
          change p 0 * callerMass (Fin.tail p) j +
            (1 - p 0) * callerMass (Fin.tail p) (j + 1) = _
          rw [ih, ih]
          simpa only [Fin.cons_self_tail] using
            (poissonBinomialPMF_cons_succ (p 0) (Fin.tail p) j).symm

private theorem callerPValue_eq {N : ℕ} (p : Fin N → ℝ) (K : ℕ) :
    callerPValue p K = poissonBinomialTail p K := by
  unfold callerPValue poissonBinomialTail
  exact Finset.sum_congr rfl fun j _ => callerMass_eq p j

private theorem tail_eq_tsum {N : ℕ} (p : Fin N → ℝ) (K : ℕ) :
    poissonBinomialTail p K = ∑' j : ℕ, if K ≤ j then poissonBinomialPMF p j else 0 := by
  classical
  symm
  calc
    (∑' j : ℕ, if K ≤ j then poissonBinomialPMF p j else 0) =
        ∑ j ∈ Finset.Icc K N, if K ≤ j then poissonBinomialPMF p j else 0 := by
      apply tsum_eq_sum
      intro j hj
      split_ifs with h
      · exact poissonBinomialPMF_eq_zero_of_lt p (by
          simp only [Finset.mem_Icc, not_and] at hj
          exact lt_of_not_ge (hj h))
      · rfl
    _ = poissonBinomialTail p K := by
      unfold poissonBinomialTail
      exact Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_Icc.mp hj).1

/-- **Poisson-binomial null for variant bases from base qualities.** On a probability space,
in a column of `N` base calls, the sequencing-error indicators `E` are measurable and mutually
independent, with Bernoulli probabilities `pᵢ = 10^(-Qᵢ/10)` for nonnegative real Phred
qualities `Qᵢ`; each `pᵢ` lies in `(0, 1]` and has Phred score `Qᵢ`. Under the no-true-variant
null, the non-reference indicators `b` are measurable and agree almost everywhere with `E`.
Their count has the Poisson-binomial mass function, computed by the first-step
recurrence and its zero case, initialized with unit mass at zero for the empty column.
At the observed count from `ω₀`, the computed upper tail is the sum of all masses at or
above that count and the null probability of at least that many errors. For a positive
number `M` of tests, the caller calls a variant precisely when this value is strictly below
the Bonferroni threshold `0.05 / M`, at the source's significance level `0.05`.

The caller discards variant calls with quality below `T`, assigns quality `T` to retained
variants, and preserves reference-call qualities. Its default is Q20. The final clause
computes the tail after this policy, representing a discarded trial by probability zero
and counting only retained variants, and applies the same Bonferroni threshold `0.05 / M`.
This is a calculation on the observed column; no independence of indicators after
data-dependent filtering is assumed.

Source: A. Wilm et al., "LoFreq: a sequence-quality aware, ultra-sensitive variant caller
for uncovering cell-population heterogeneity from high-throughput sequencing datasets",
Nucleic Acids Research 40 (2012), 11189–11201, Materials and Methods, "Modeling sequencing
error", Equation (1), and "Sequencing quality", https://doi.org/10.1093/nar/gks918. -/
public theorem variant_bases_poisson_binomial_null
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (Q : Fin N → ℝ≥0) (E b : Fin N → Ω → Bool) (ω₀ : Ω)
    (hBernoulli : ∀ i,
      IsBernoulliRV (fun ω => if E i ω then 1 else 0) μ (phredErrorProb (Q i)))
    (hIndep : iIndepFun E μ) (hMeas : ∀ i, Measurable (E i))
    (hCallsMeas : ∀ i, Measurable (b i))
    (hNull : ∀ i, b i =ᵐ[μ] E i)
    (M : ℕ) (hTests : 0 < M) :
    let p : Fin N → ℝ := fun i => phredErrorProb (Q i)
    let X : Fin N → Ω → ℕ := fun i ω => if b i ω then 1 else 0
    let K := ∑ i, X i ω₀
    (∀ i, p i = (10 : ℝ) ^ (-(Q i : ℝ) / 10) ∧
      p i ∈ Set.Ioc 0 1 ∧ phredScore (p i) = (Q i : ℝ)) ∧
    (∀ j : ℕ, μ.real {ω | ∑ i, X i ω = j} = poissonBinomialPMF p j ∧
      callerMass p j = poissonBinomialPMF p j) ∧
    (∀ (m : ℕ) (a : ℝ) (q : Fin m → ℝ),
      poissonBinomialPMF (Fin.cons a q) 0 = (1 - a) * poissonBinomialPMF q 0 ∧
      ∀ j : ℕ, poissonBinomialPMF (Fin.cons a q) (j + 1) =
        a * poissonBinomialPMF q j + (1 - a) * poissonBinomialPMF q (j + 1)) ∧
    (∀ j : ℕ, poissonBinomialPMF (Fin.elim0 : Fin 0 → ℝ) j =
      if j = 0 then 1 else 0) ∧
    (callerPValue p K = poissonBinomialTail p K ∧
      poissonBinomialTail p K = (∑' j : ℕ, if K ≤ j then poissonBinomialPMF p j else 0) ∧
      poissonBinomialTail p K = μ.real {ω | K ≤ ∑ i, X i ω} ∧
      poissonBinomialTail p K =
        μ.real {ω | K ≤ ∑ i, if E i ω then (1 : ℕ) else 0} ∧
      (callsVariant p K M ↔
        μ.real {ω | K ≤ ∑ i, X i ω} < (0.05 : ℝ) / (M : ℝ))) ∧
    (∀ i, adjustedQuality (Q i) (b i ω₀) =
      adjustedQuality (Q i) (b i ω₀) 20) ∧
    (∀ T : ℝ≥0,
      (∀ i, adjustedQuality (Q i) (b i ω₀) T = none ↔ b i ω₀ = true ∧ Q i < T) ∧
      (∀ i, b i ω₀ = true → T ≤ Q i →
        adjustedQuality (Q i) (b i ω₀) T = some T) ∧
      (∀ i, b i ω₀ = false → adjustedQuality (Q i) (b i ω₀) T = some (Q i)) ∧
      (let pT : Fin N → ℝ := fun i =>
          (adjustedQuality (Q i) (b i ω₀) T).elim 0 phredErrorProb
       let KT : ℕ := ∑ i, if b i ω₀ = true ∧ T ≤ Q i then 1 else 0
       callerPValue pT KT = poissonBinomialTail pT KT ∧
         (callsVariant pT KT M ↔
           poissonBinomialTail pT KT < (0.05 : ℝ) / (M : ℝ))))
    := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hTests)
  dsimp only
  let Y : Fin N → Ω → ℕ := fun i ω => if E i ω then 1 else 0
  have hYMeas : ∀ i, Measurable (Y i) := fun i =>
    (measurable_of_countable (fun e : Bool => if e then (1 : ℕ) else 0)).comp (hMeas i)
  have hYIndep : iIndepFun Y μ := hIndep.comp
    (fun (_ : Fin N) (e : Bool) => if e then (1 : ℕ) else 0)
    (fun _ => measurable_of_countable _)
  have hCount : (fun ω => ∑ i, if b i ω then (1 : ℕ) else 0) =ᵐ[μ]
      (fun ω => ∑ i, Y i ω) := by
    filter_upwards [ae_all_iff.mpr hNull] with ω hω
    exact Finset.sum_congr rfl fun i _ => by simp only [Y, hω i]
  let X : Fin N → Ω → ℕ := fun i ω => if b i ω then 1 else 0
  have hXMeas : ∀ i, Measurable (X i) := fun i =>
    (measurable_of_countable (fun e : Bool => if e then (1 : ℕ) else 0)).comp (hCallsMeas i)
  have hXBernoulli : ∀ i, IsBernoulliRV (X i) μ (phredErrorProb (Q i)) := by
    intro i
    obtain ⟨hp, hLaw⟩ := hBernoulli i
    exact ⟨hp, hLaw.congr ((hNull i).fun_comp (fun e : Bool => if e then 1 else 0))⟩
  have hXIndep : iIndepFun X μ := iIndepFun.congr
    (fun i => (hNull i).symm.fun_comp (fun e : Bool => if e then (1 : ℕ) else 0)) hYIndep
  have hMass (j : ℕ) :
      μ.real {ω | (∑ i, if b i ω then (1 : ℕ) else 0) = j} =
        poissonBinomialPMF (fun i => phredErrorProb (Q i)) j :=
    bernoulli_sum_pmf hXBernoulli hXIndep hXMeas j
  have hTailE (k : ℕ) : poissonBinomialTail (fun i => phredErrorProb (Q i)) k =
      μ.real {ω | k ≤ ∑ i, Y i ω} :=
    (measure_le_sum_eq_poissonBinomialTail hBernoulli hYIndep hYMeas k).symm
  have hTail (k : ℕ) : poissonBinomialTail (fun i => phredErrorProb (Q i)) k =
      μ.real {ω | k ≤ ∑ i, if b i ω then (1 : ℕ) else 0} := by
    rw [hTailE]
    exact measureReal_congr (by
      filter_upwards [hCount] with ω hω
      simp only [hω])
  refine ⟨?_, ?_, ?_, empty_mass, ?_, fun _ => rfl, ?_⟩
  · intro i
    refine ⟨rfl, ⟨Real.rpow_pos_of_pos (by norm_num) _, phredErrorProb_le_one (Q i)⟩, ?_⟩
    rw [phredScore, phredErrorProb, Real.logb_rpow (by norm_num) (by norm_num)]
    ring
  · exact fun j => ⟨hMass j, callerMass_eq _ j⟩
  · exact fun m a q => ⟨poissonBinomialPMF_cons_zero a q,
      poissonBinomialPMF_cons_succ a q⟩
  · refine ⟨callerPValue_eq _ _, tail_eq_tsum _ _, hTail _, hTailE _, ?_⟩
    change callerPValue _ _ < _ ↔ _
    rw [callerPValue_eq, hTail]
  · intro T
    refine ⟨?_, ?_, ?_, callerPValue_eq _ _, ?_⟩
    · intro i
      cases hb : b i ω₀ <;>
        by_cases hq : Q i < T <;>
        simp only [adjustedQuality, Bool.false_eq_true, ite_false,
          ite_true, hq, Option.some_ne_none, false_and, true_and]
    · intro i hi hq
      simp only [adjustedQuality, hi, ite_true, not_lt.mpr hq, ite_false]
    · intro i hi
      simp only [adjustedQuality, hi, Bool.false_eq_true, ite_false]
    · change callerPValue _ _ < _ ↔ _
      rw [callerPValue_eq]


end WantedExt.Biology.VariantBasesNullWanted
