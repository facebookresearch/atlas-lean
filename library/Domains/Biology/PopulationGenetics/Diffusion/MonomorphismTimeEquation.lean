/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.WrightFisher
public import Domains.Biology.PopulationGenetics.Diffusion.WrightFisherGenerator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Neutral Wright–Fisher backward equation for the time to monomorphism

The logarithmic terms are smooth locally away from fixation. The differential expression
below agrees with the simplex generator on restrictions of globally `C²` functions. -/

@[expose] public noncomputable section

open Convexity Real Filter
open scoped Topology ContDiff
open WantedExt.Biology.WrightFisherGeneratorWanted

namespace MathlibExt.Biology.PopulationGenetics.Diffusion

variable {K : ℕ}

/-- The neutral Wright–Fisher differential expression on ambient functions of the frequencies.
One time unit is the population size in gene copies. -/
def neutralSimplexGenerator (f : (Fin K → ℝ) → ℝ) (x : Fin K → ℝ) : ℝ :=
  1 / 2 * ∑ i, ∑ j, x i * ((if i = j then 1 else 0) - x j) *
    fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1)

/-- On globally `C²` extensions this is the zero-mutation, zero-selection case of
`wrightFisherGenerator.property` for at least two alleles. -/
theorem neutralSimplexGenerator_eq (hK : 2 ≤ K) {f : (Fin K → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : StdSimplex ℝ (Fin K)) :
    neutralSimplexGenerator f x.weights =
      (wrightFisherGenerator K hK 0 (by constructor <;> simp) 0).val
        ⟨fun y => f y.weights, ⟨f, hf, rfl⟩⟩ x := by
  rw [(wrightFisherGenerator K hK 0 (by constructor <;> simp) 0).property f hf]
  simp [wrightFisherDrift, neutralSimplexGenerator]

/-- The contribution `-2(1 - xᵢ) log(1 - xᵢ)` of allele `i`, with `0 log 0 = 0`. -/
def monomorphismTerm (i : Fin K) (x : Fin K → ℝ) : ℝ :=
  -2 * ((1 - x i) * log (1 - x i))

/-- The sum of the neutral time contributions, in units of the number of gene copies. -/
def monomorphismTime (x : Fin K → ℝ) : ℝ := ∑ i, monomorphismTerm i x

private theorem open_lt_one :
    IsOpen {x : Fin K → ℝ | ∀ i, x i < 1} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const

private theorem weighted_partial (a x : Fin K → ℝ) (hx : ∀ i, x i < 1) (j : Fin K) :
    fderiv ℝ (fun y => ∑ i, a i * monomorphismTerm i y) x (Pi.single j 1) =
      a j * (2 * (log (1 - x j) + 1)) := by
  have hd (i : Fin K) :
      HasDerivAt (fun t => a i * (-2 * ((1 - t) * log (1 - t))))
        (a i * (2 * (log (1 - x i) + 1))) (x i) := by
    have h := (hasDerivAt_mul_log (sub_pos.mpr (hx i)).ne').comp (x i)
      ((hasDerivAt_id' (x i)).const_sub 1)
    convert (h.const_mul (-2)).const_mul (a i) using 1
    · rfl
    ring
  have h (i : Fin K) : HasFDerivAt (fun y => a i * monomorphismTerm i y)
      ((a i * (2 * (log (1 - x i) + 1))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) x := by
    have hi := (hd i).comp_hasFDerivAt (f := fun y : Fin K → ℝ => y i) x
      (hasFDerivAt_apply (𝕜 := ℝ) i x)
    exact hi
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).fderiv]
  simp [Pi.single_apply]

private theorem weighted_generator (a x : Fin K → ℝ) (hx : ∀ i, x i < 1) :
    neutralSimplexGenerator (fun y => ∑ i, a i * monomorphismTerm i y) x =
      -(∑ i, a i * x i) := by
  have hess (i j : Fin K) :
      fderiv ℝ (fun z => fderiv ℝ (fun y => ∑ k, a k * monomorphismTerm k y) z
        (Pi.single j 1)) x (Pi.single i 1) =
        if i = j then -2 * a j / (1 - x j) else 0 := by
    have he : (fun z => fderiv ℝ (fun y => ∑ k, a k * monomorphismTerm k y) z
        (Pi.single j 1)) =ᶠ[𝓝 x] fun z => a j * (2 * (log (1 - z j) + 1)) := by
      filter_upwards [open_lt_one.mem_nhds hx] with z hz
      exact weighted_partial a z hz j
    have hd := (((((hasDerivAt_id' (x j)).const_sub 1).log
      (sub_pos.mpr (hx j)).ne').add_const 1).const_mul 2).const_mul (a j)
    rw [he.fderiv_eq]
    have h := hd.comp_hasFDerivAt (f := fun y => y j) x
      (hasFDerivAt_apply (𝕜 := ℝ) j x)
    simp only [Function.comp_def] at h
    rw [h.fderiv]
    by_cases hij : i = j
    · subst i
      simp
      ring
    · simp [hij, Ne.symm hij]
  unfold neutralSimplexGenerator
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [hess, ite_eq_left rfl, ite_eq_left rfl]
    have hne := (sub_pos.mpr (hx i)).ne'
    field_simp
  · intro j _ hji
    rw [hess, ite_eq_right (Ne.symm hji), ite_eq_right (Ne.symm hji), mul_zero]
  · simp

/-- On the simplex, the open region where each frequency is below one excludes exactly the
vertices. Equivalently at least two alleles have nonzero frequency. -/
theorem simplex_lt_one_iff (x : StdSimplex ℝ (Fin K)) :
    ((∀ i, x.weights i < 1) ↔ ∀ i, x ≠ .single i) ∧
      ((∀ i, x.weights i < 1) ↔ x.weights.support.Nontrivial) := by
  have h : (∀ i, x.weights i < 1) ↔ ∀ i, x ≠ .single i := by
    constructor
    · rintro hx i rfl
      simpa using hx i
    · intro hx i
      refine lt_of_le_of_ne (x.weights_apply_le_one i) fun hi => hx i ?_
      have hz : ∑ j ∈ Finset.univ.erase i, x.weights j = 0 := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), x.total_of_fintype, hi, sub_self]
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => x.weights_nonneg j)).mp hz
      ext j
      by_cases hji : j = i
      · simp [hji, hi]
      · simp [hj j (by simp [hji]), Ne.symm hji]
  refine ⟨h, h.trans ?_⟩
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := x.support_weights_nonempty
    exact (Finset.nontrivial_iff_ne_singleton hi).mpr fun he =>
      hx i (StdSimplex.support_weights_eq_singleton.mp he)
  · rintro hx i rfl
    simp at hx

/-- Each frequency is harmonic for the neutral generator, including at fixation. -/
theorem neutralSimplexGenerator_coordinate (x : Fin K → ℝ) (k : Fin K) :
    neutralSimplexGenerator (fun y => y k) x = 0 := by
  have h (y : Fin K → ℝ) := (hasFDerivAt_apply (𝕜 := ℝ) k y).fderiv
  simp [neutralSimplexGenerator, h]

/-- Each contribution and the total are smooth on the open region below fixation, and
continuous on all of the ambient space. At each vertex the total vanishes. -/
theorem monomorphismTime_regularity (K : ℕ) :
    let U := {x : Fin K → ℝ | ∀ i, x i < 1}
    IsOpen U ∧ (∀ i, ContDiffOn ℝ ∞ (monomorphismTerm i) U) ∧
      ContDiffOn ℝ ∞ monomorphismTime U ∧
      (∀ i : Fin K, Continuous (monomorphismTerm i)) ∧
      Continuous (monomorphismTime (K := K)) ∧
      ∀ i : Fin K, monomorphismTime (StdSimplex.single (R := ℝ) i).weights = 0 := by
  intro U
  have hd (i : Fin K) : ContDiffOn ℝ ∞ (monomorphismTerm i) U := by
    have h : ContDiffOn ℝ ∞ (fun x : Fin K → ℝ => 1 - x i) U :=
      contDiffOn_const.sub (contDiff_apply ℝ (fun _ => ℝ) i).contDiffOn
    exact contDiffOn_const.mul (h.mul (h.log fun _ hx => (sub_pos.mpr (hx i)).ne'))
  have hc (i : Fin K) : Continuous (monomorphismTerm i) :=
    continuous_const.mul (continuous_mul_log.comp (continuous_const.sub (continuous_apply i)))
  refine ⟨open_lt_one, hd, ContDiffOn.sum fun i _ => hd i, hc,
    continuous_finsetSum _ fun i _ => hc i, ?_⟩
  intro i
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : i = j <;> simp [monomorphismTerm, h]

/-- For two frequencies `p` and `1 - p`, the sum equals the Kimura–Ohta mean absorption time. -/
theorem monomorphismTime_two (p : ℝ) :
    monomorphismTime ![p, 1 - p] = meanAbsorptionTime p := by
  simp [monomorphismTime, Fin.sum_univ_two, monomorphismTerm, meanAbsorptionTime]
  ring

private theorem weighted_term (r : ℝ) (x : Fin K → ℝ) (hx : ∀ i, x i < 1) (i : Fin K) :
    neutralSimplexGenerator (fun y => r * monomorphismTerm i y) x = -(r * x i) := by
  simpa [Pi.single_apply] using weighted_generator (Pi.single i r) x hx

private theorem weighted_time (r : ℝ) (x : StdSimplex ℝ (Fin K)) (hx : ∀ i, x.weights i < 1) :
    neutralSimplexGenerator (fun y => r * monomorphismTime y) x.weights = -r := by
  simpa [monomorphismTime, ← Finset.mul_sum] using
    weighted_generator (fun _ => r) x.weights hx

/-- At any nonvertex of the simplex with at least two alleles, the neutral backward generator
takes each time contribution to the negative of that allele's frequency and the sum to `-1`.
The lower bound on the number of alleles records the model's range and also follows from the
nonvertex condition. The time unit is the population size in gene copies.

Source: L. Ferretti and P. Ribeca, "Allelic entropy and times until loss or fixation of neutral
polymorphisms", *Genes* 14 (2023), 1751, <https://doi.org/10.3390/genes14091751>, Section 2.1,
Eqs. (6), (7) and (13) (p. 3) and Eq. (14) (p. 4), two-allele case Eq. (23) (p. 5)
(not read; unverified) -/
theorem monomorphismTime_equation (_hK : 2 ≤ K) (x : StdSimplex ℝ (Fin K))
    (hx : ∀ i, x.weights i < 1) :
    (∀ i, neutralSimplexGenerator (monomorphismTerm i) x.weights = -x.weights i) ∧
      neutralSimplexGenerator monomorphismTime x.weights = -1 := by
  exact ⟨fun i => by simpa using weighted_term 1 x.weights hx i,
    by simpa using weighted_time 1 x hx⟩

private theorem generator_at_vertex (f : (Fin K → ℝ) → ℝ) (k : Fin K) :
    neutralSimplexGenerator f (StdSimplex.single (R := ℝ) k).weights = 0 := by
  unfold neutralSimplexGenerator
  suffices ∀ i j : Fin K, (StdSimplex.single (R := ℝ) k).weights i *
      ((if i = j then 1 else 0) - (StdSimplex.single (R := ℝ) k).weights j) = 0 by
    simp only [this, zero_mul, Finset.sum_const_zero, mul_zero]
  intro i j
  by_cases hi : k = i
  · subst i
    by_cases hj : k = j <;> simp [hj]
  · simp [hi]

/-- For zero drift and covariance entries `xᵢ(δᵢⱼ - xⱼ) / N`, the second-order term per
generation equals the neutral differential expression divided by the number of gene copies. -/
theorem neutralSimplexGenerator_div (f : (Fin K → ℝ) → ℝ) (x : Fin K → ℝ) (N : ℝ) :
    1 / 2 * (∑ i, ∑ j, x i * ((if i = j then 1 else 0) - x j) / N *
      fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1)) =
      neutralSimplexGenerator f x / N := by
  simp only [neutralSimplexGenerator, div_mul_eq_mul_div, ← Finset.sum_div]
  ring

/-- In the second-order expansion with the neutral covariance divided by `N > 0`, the
per-generation changes of the contributions scaled by `N / 2` are `-xᵢ / 2` for segregating
alleles and zero otherwise. Their total change is `-1 / 2` before fixation and zero thereafter.
At a vertex every covariance coefficient vanishes. -/
theorem monomorphismTime_per_generation (x : StdSimplex ℝ (Fin K)) {N : ℝ} (hN : 0 < N) :
    (∀ i, neutralSimplexGenerator (fun y => N / 2 * monomorphismTerm i y) x.weights / N =
      if 0 < x.weights i ∧ x.weights i < 1 then -x.weights i / 2 else 0) ∧
    neutralSimplexGenerator (fun y => N / 2 * monomorphismTime y) x.weights / N =
      if 1 < x.weights.support.card then -1 / 2 else 0 := by
  by_cases hx : ∀ i, x.weights i < 1
  · constructor
    · intro i
      rw [weighted_term _ _ hx]
      rcases (x.weights_nonneg i).eq_or_lt with h | h
      · simp [← h]
      · rw [ite_eq_left ⟨h, hx i⟩]
        field_simp
    · rw [weighted_time _ x hx, ite_eq_left ((simplex_lt_one_iff x).2.mp hx).one_lt_card]
      field_simp
  · obtain ⟨k, rfl⟩ := not_forall_not.mp (mt (simplex_lt_one_iff x).1.mpr hx)
    refine ⟨fun i => ?_, by rw [generator_at_vertex]; simp⟩
    rw [generator_at_vertex]
    by_cases h : k = i <;> simp [h]

end MathlibExt.Biology.PopulationGenetics.Diffusion
