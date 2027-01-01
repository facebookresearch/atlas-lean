/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SystemsBiology.TimeDelayBoolean
public import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The split counts in the noisy Boolean model

The complete table has true triples in its rows and observed triples in its columns.
`conditional_split` derives the E-step from the joint multinomial distribution, conditioning
on a single column total. `surrogate_eq` connects the count formula to the EM step.

## References

* T.-H. Chueh, H. H.-S. Lu, *Inference of biological pathway from gene expression profiles
  by time delay boolean networks*, PLoS ONE 7(8) (2012) e42095, Identification Algorithm with
  Noisy Array, Equations (1)–(5) and Tables 1–5, <https://doi.org/10.1371/journal.pone.0042095>,
  PMCID PMC3432056 (not read; unverified).
-/

@[expose] public noncomputable section

namespace Domains.Biology.SystemsBiology.TimeDelayBoolean

open Finset ProbabilityTheory MeasureTheory MathlibExt.Probability.FiniteDist
open ProbabilityTheory.FiniteMixtureEM

/-- Histogram of an ordered sequence of cells. -/
def counts {N : ℕ} {ι : Type} [DecidableEq ι] (x : Fin N → ι) (c : ι) := #{i | x i = c}

/-- The number observed in column `j`, irrespective of the latent row. -/
def column (m : Cell × Cell → ℕ) (j : Cell) := ∑ i, m (i, j)

/-- Summing split counts over the true triple gives the observed histogram. -/
theorem column_counts {N : ℕ} (x : Fin N → Cell × Cell) (j : Cell) :
    column (counts x) j = counts (fun k => (x k).2) j := by
  have h := card_eq_sum_card_fiberwise (s := univ.filter fun k => (x k).2 = j)
    (t := univ) (f := fun k => (x k).1) (fun _ _ => mem_univ _)
  simpa only [column, counts, filter_filter, Prod.ext_iff, and_comm] using h.symm

/-- For i.i.d. true/observed pairs with the flip law, the true counts are multinomial
with weights `q` and the complete table is multinomial with the joint weights. -/
theorem histogram_laws {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Cell × Cell)} [IsProbabilityMeasure ν] {N : ℕ} {X : Fin N → Ω → Cell × Cell}
    (a : Parameters) (hp : a.1 ∈ Set.Icc (0 : ℝ) 1) (hq : IsDist a.2)
    (hν : ∀ i j, ν.real {(i, j)} = joint a i j)
    (hX : ∀ k, HasLaw (X k) ν P) (hi : iIndepFun X P) :
    HasLaw (fun ω => counts (fun k => (X k ω).1))
      (multinomial N a.2 hq.1 hq.2).toMeasure P ∧
    HasLaw (fun ω => counts (fun k => X k ω)) (multinomial N (fun c => joint a c.1 c.2)
      (joint_dist a hp hq).1 (joint_dist a hp hq).2).toMeasure P := by
  have marginal : (fun i => (ν.map Prod.fst).real {i}) = a.2 := by
    funext i
    have fiber : Prod.fst ⁻¹' {i} = ⋃ j : Cell, ({(i, j)} : Set (Cell × Cell)) := by
      ext ⟨u, v⟩
      simp [eq_comm]
    rw [Measure.real_def, Measure.map_apply measurable_fst (measurableSet_singleton _), fiber]
    rw [← Measure.real_def, measureReal_iUnion_fintype (fun _ _ h =>
      Set.disjoint_singleton.mpr (by simpa using h)) (fun _ => measurableSet_singleton _)]
    simp only [hν, sum_joint]
  constructor
  · have hf : HasLaw Prod.fst (ν.map Prod.fst) ν := ⟨measurable_fst.aemeasurable, rfl⟩
    have h := iIndepFun.hasLaw_fin_histogram (fun k => hf.comp (hX k))
      (hi.comp (fun _ => Prod.fst) (fun _ => measurable_fst))
    simp only [marginal] at h
    exact h
  · have full : (fun c => ν.real {c}) = (fun c => joint a c.1 c.2) := funext fun c => hν c.1 c.2
    have h := iIndepFun.hasLaw_fin_histogram hX hi
    simp only [full] at h
    exact h

/-- Count-weighted sum of log joint weights. For `p ∈ [0,1]` and `IsDist q` this is the
complete-data log-likelihood when all occupied entries have positive mass. Zero counts
contribute zero, even at zero mass. -/
def completeLog (a : Parameters) (m : Cell × Cell → ℕ) : ℝ :=
  ∑ i, ∑ j, (m (i, j) : ℝ) * Real.log (joint a i j)

/-- For arbitrary parameters with positive joint weights at every sampled pair, the log
of their product equals the sum of the log weights multiplied by their split counts. -/
theorem completeLog_eq {N : ℕ} (a : Parameters) (x : Fin N → Cell × Cell)
    (hs : ∀ k, 0 < joint a (x k).1 (x k).2) :
    Real.log (∏ k, joint a (x k).1 (x k).2) = completeLog a (counts x) := by
  rw [Real.log_prod (fun k _ => (hs k).ne')]
  rw [← sum_fiberwise univ x (fun k => Real.log (joint a (x k).1 (x k).2))]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_congr (s₂ := univ.filter fun k => x k = (i, j)) (g := fun _ => Real.log (joint a i j))
    rfl (by intro k hk; rw [(mem_filter.mp hk).2])]
  simp [counts]

/-- Sum of the multinomial weights over tables with column total `d` at `j`. For `p ∈ [0,1]`
and `IsDist q` it is the probability of this event in `N` independent draws. -/
def columnMass (a : Parameters) (N : ℕ) (j : Cell) (d : ℕ) : ℝ :=
  ∑ m ∈ piAntidiag univ N, (if column m j = d then (1 : ℝ) else 0) *
    multinomialReal N (fun c => joint a c.1 c.2) m

/-- Multinomial sum weighted by the split count at `(i, j)` on tables with column total `d`
at `j`. For `p ∈ [0,1]` and `IsDist q` this is the expectation of the count times the
indicator of that event in `N` independent draws. -/
def splitMoment (a : Parameters) (N : ℕ) (i j : Cell) (d : ℕ) : ℝ :=
  ∑ m ∈ piAntidiag univ N, (m (i, j) : ℝ) * (if column m j = d then (1 : ℝ) else 0) *
    multinomialReal N (fun c => joint a c.1 c.2) m

private lemma common_factor (a : Parameters) (N : ℕ) (j : Cell) (d : ℕ) :
    ∃ c, ∀ i, splitMoment a N i j d = joint a i j * c := by
  cases N with
  | zero => exact ⟨0, fun i => by simp [splitMoment]⟩
  | succ N =>
    let w := fun c : Cell × Cell => joint a c.1 c.2
    let f := fun m => if column m j = d then (1 : ℝ) else 0
    refine ⟨(N + 1 : ℝ) * ∑ m ∈ piAntidiag univ N,
      (if column m j + 1 = d then (1 : ℝ) else 0) * multinomialReal N w m, ?_⟩
    intro i
    have add (m : Cell × Cell → ℕ) : column (m + Pi.single (i, j) 1) j = column m j + 1 := by
      simp [column, sum_add_distrib, Pi.single_apply]
    unfold splitMoment
    rw [sum_mul_multinomialReal_succ N w (i, j) f]
    simp only [f, add, w]
    ring

/-- For `p ∈ [0,1]` and `IsDist q`, if the event that column `j` has size `d` in `N` draws
has positive probability, the conditional mean of the split count at `(i, j)` equals the
E-step imputation. This imputation equals `d` times the joint mass divided by the observed
marginal at `j`, with quotient zero when that marginal is zero. -/
theorem conditional_split (a : Parameters) (hp : a.1 ∈ Set.Icc (0 : ℝ) 1) (hq : IsDist a.2)
    (N : ℕ) (i j : Cell) (d : ℕ) (he : 0 < columnMass a N j d) :
    splitMoment a N i j d / columnMass a N j d = imputed a j d i ∧
      imputed a j d i = d * joint a i j / observed a j := by
  have ratio : imputed a j d i = d * joint a i j / observed a j := by
    rw [imputed, posterior, responsibility_apply, mul_div_assoc, observed]
  refine ⟨?_, ratio⟩
  obtain ⟨c, hc⟩ := common_factor a N j d
  have total : observed a j * c = d * columnMass a N j d := by
    rw [observed, sum_mul]
    simp_rw [← hc]
    unfold splitMoment columnMass
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← sum_mul, ← sum_mul, ← Nat.cast_sum]
    by_cases h : column m j = d
    · simp only [h, ite_true, mul_one, one_mul, show ∑ x, m (x, j) = d from h]
    · simp [h]
  rw [ratio, hc]
  by_cases hz : observed a j = 0
  · have hn (u) : 0 ≤ joint a u j := (joint_dist a hp hq).1 (u,j)
    have hi := (single_le_sum (s := univ) (fun u _ => hn u) (mem_univ i)).trans_eq hz
    rw [le_antisymm hi (hn i), hz]
    simp
  apply (div_eq_div_iff he.ne' hz).mpr
  linear_combination joint a i j * total

/-- For a candidate `b` on the face forbidding `f` and arbitrary `a`, grouping the exponents
in `surrogate y a b` by observed cell gives the imputed counts at `a`. Zero exponents
contribute one, even for a zero candidate mass. -/
theorem surrogate_eq {N : ℕ} {f : Cell} {a b : Parameters} (hb : b ∈ face f)
    (y : Fin N → Cell) :
    surrogate y a b = ∏ j, ∏ i, joint b i j ^ imputed a j (counts y j) i := by
  unfold surrogate
  rw [← prod_fiberwise univ y (fun k => ∏ i, joint b i (y k) ^ posterior a (y k) i)]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_congr (s₂ := univ.filter fun k => y k = j) (g := fun _ => joint b i j ^ posterior a j i)
    rfl (by intro k hk; rw [(mem_filter.mp hk).2])]
  rw [prod_const, imputed, mul_comm, Real.rpow_mul_natCast (joint_nonneg hb i j)]
  rfl

end Domains.Biology.SystemsBiology.TimeDelayBoolean
