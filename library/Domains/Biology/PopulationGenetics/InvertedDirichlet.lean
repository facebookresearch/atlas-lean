/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Haldane
public import Domains.Biology.PopulationGenetics.Ewens
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Inverted Dirichlet law of adaptive allele-frequency ratios

This module proves
`WantedExt.Biology.InvertedDirichletWanted.invertedDirichlet_limit_and_preservation`. In the Yule
establishment approximation with `L + 1` loci, positive shapes `Θ i = 2 * Nₑ * μ i` and positive
selection strength, the ratios of the lineage counts to the count at the reference locus `0`
converge almost surely, by event number and
at the hitting times of the reference count, to a random vector distributed as the ratios
`G (i + 1) / G 0` of independent `Gamma(Θ i, 1)` variables. This law has the inverted Dirichlet
density. While the reference frequency is nonzero, the deterministic linkage-equilibrium phase
keeps each ratio constant. It retains the limiting law when the initial ratios agree almost
surely with the limiting vector.

## Proof outline

* For positive shapes and positive selection strength, the event probabilities do not depend on
  the selection strength, so the event chain is a Pólya urn with initial weights `Θ`.
* Size-biasing by one coordinate shifts its gamma shape by one. Exponential tilting shows that, for
  positive gamma shapes `b` with total `B > 1`, dividing by `∑ G` multiplies nonnegative
  scale-invariant expectations by `1 / (B - 1)`; after size-biasing, `B = ∑ Θ + 1`. Together they
  give the mixed moments of `G / ∑ G`, which are the cylinder probabilities of the urn.
* Cylinders generate the σ-algebra of sequences, so the law of the chain is the gamma mixture of
  i.i.d. sequences with weights `G / ∑ G`. The strong law of large numbers in each component gives
  the limit `G (i + 1) / G 0` of the ratios.
* The density follows by the substitution `y = G 0 • x` and integrating out `G 0`.
* Along the deterministic phase each ratio has derivative zero while the reference frequency is
  nonzero, so it keeps its initial value.

## References

* I. Höllinger, P. S. Pennings and J. Hermisson, "Polygenic adaptation: From sweeps to subtle
  frequency shifts", PLoS Genetics 15 (2019), e1008035.
-/

@[expose] public section

namespace WantedExt.Biology.InvertedDirichletWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal Topology

/-- The number of the first `n` events of the sequence `a` that fall at locus `i`, starting with no
immortal lineages. -/
def lineageCount {L : ℕ} (a : ℕ → Fin (L + 1)) (n : ℕ) (i : Fin (L + 1)) : ℕ :=
  ((Finset.range n).filter fun m => a m = i).card

/-- For positive shapes and a positive splitting rate, the probability that, in state `k`, the next
event falls at locus `i`: `(k i * s + Θ i * s) / ∑ j, (k j * s + Θ j * s)`, from splitting rate `s`
and immigration rates `Θ i * s`. These are the rates of the Yule establishment approximation. -/
noncomputable def eventProb {L : ℕ} (Θ : Fin (L + 1) → ℝ) (s : ℝ)
    (k : Fin (L + 1) → ℕ) (i : Fin (L + 1)) : ℝ :=
  ((k i : ℝ) * s + Θ i * s) / ∑ j, ((k j : ℝ) * s + Θ j * s)

/-- For positive shapes and a positive splitting rate, the finite-history laws of the Yule event
chain from the empty state: `A` is measurable and the probability that the first `n` loci are
`a 0, …, a (n - 1)` is
`∏ m < n, eventProb Θ s (lineageCount a m) (a m)`. `A ω n` is the locus receiving the next lineage.
The cylinder probabilities specify the process independently of its proposed limiting law. -/
def IsYuleEventProcess {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Θ : Fin (L + 1) → ℝ) (s : ℝ) (P : Measure Ω)
    (A : Ω → ℕ → Fin (L + 1)) : Prop :=
  Measurable A ∧ ∀ (n : ℕ) (a : ℕ → Fin (L + 1)),
    P {ω | ∀ m < n, A ω m = a m} =
      ∏ m ∈ Finset.range n, ENNReal.ofReal (eventProb Θ s (lineageCount a m) (a m))

/-- The joint vector of ratios to locus `0` (locus 1 in the source).
Division is totalized at zero; the limit statement asserts reference-count divergence. -/
noncomputable def lineageRatios {L : ℕ} (a : ℕ → Fin (L + 1)) (n : ℕ) : Fin L → ℝ :=
  fun i => (lineageCount a n i.succ : ℝ) / (lineageCount a n 0 : ℝ)

/-- First event index at which the reference count reaches `m`.
The infimum returns zero if this count is never reached. -/
noncomputable def referenceHit {L : ℕ} (a : ℕ → Fin (L + 1)) (m : ℕ) : ℕ :=
  sInf {n : ℕ | m ≤ lineageCount a n 0}

/-- For strictly positive shapes, the joint law of the ratios `G (i + 1) / G 0` of independent
`Gamma(Θ i, 1)` variables, with shapes `Θ i` and common rate 1. -/
noncomputable def gammaRatioMeasure {L : ℕ} (Θ : Fin (L + 1) → ℝ) :
    Measure (Fin L → ℝ) :=
  Measure.map (fun g : Fin (L + 1) → ℝ => fun i : Fin L => g i.succ / g 0)
    (Measure.pi fun i => gammaMeasure (Θ i) 1)

/-- For strictly positive shapes, the proposed inverted Dirichlet density
`Γ(∑ Θ) / ∏ Γ(Θ i) · ∏ i, x i ^ (Θ (i + 1) - 1) · (1 + ∑ i, x i) ^ (-∑ i, Θ i)` on the positive
orthant, zero elsewhere. Its coefficient is `1 / B(Θ)`, where
`B(Θ) = (∏ i, Γ(Θ i)) / Γ(∑ i, Θ i)`. -/
noncomputable def invertedDirichletDensity {L : ℕ} (Θ : Fin (L + 1) → ℝ)
    (x : Fin L → ℝ) : ℝ≥0∞ :=
  if ∀ i, 0 < x i then
    ENNReal.ofReal (Real.Gamma (∑ i, Θ i) / (∏ i, Real.Gamma (Θ i)) *
      (∏ i, (x i) ^ (Θ i.succ - 1)) *
      (1 + ∑ i, x i) ^ (-(∑ i, Θ i)))
  else 0

/-! ### Counts and event probabilities -/

private theorem eventProb_eq {L : ℕ} (Θ : Fin (L + 1) → ℝ) {s : ℝ} (hs : s ≠ 0)
    (k : Fin (L + 1) → ℕ) (i : Fin (L + 1)) :
    eventProb Θ s k i = ((k i : ℝ) + Θ i) / ∑ j, ((k j : ℝ) + Θ j) := by
  unfold eventProb
  simp_rw [← add_mul, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ hs

private theorem lineageCount_zero {L : ℕ} (a : ℕ → Fin (L + 1)) (i : Fin (L + 1)) :
    lineageCount a 0 i = 0 := by
  simp [lineageCount]

private theorem lineageCount_succ {L : ℕ} (a : ℕ → Fin (L + 1)) (n : ℕ) (i : Fin (L + 1)) :
    lineageCount a (n + 1) i = lineageCount a n i + if a n = i then 1 else 0 := by
  unfold lineageCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_of_notMem (by simp)
  · rfl

private theorem lineageCount_succ' {L : ℕ} (a : ℕ → Fin (L + 1)) (n : ℕ) (i : Fin (L + 1)) :
    lineageCount a (n + 1) i =
      lineageCount (fun m => a (m + 1)) n i + if a 0 = i then 1 else 0 := by
  induction n with
  | zero => rw [lineageCount_succ, lineageCount_zero, lineageCount_zero]
  | succ n ih =>
    rw [lineageCount_succ, ih, lineageCount_succ]
    ring

private theorem lineageCount_le {L : ℕ} (a : ℕ → Fin (L + 1)) (n : ℕ) (i : Fin (L + 1)) :
    lineageCount a n i ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

private theorem lineageCount_mono {L : ℕ} (a : ℕ → Fin (L + 1)) (i : Fin (L + 1)) :
    Monotone fun n => lineageCount a n i :=
  monotone_nat_of_le_succ fun n => by
    rw [lineageCount_succ]
    exact Nat.le_add_right _ _

private theorem lineageCount_eq_sum {L : ℕ} (a : ℕ → Fin (L + 1)) (n : ℕ) (i : Fin (L + 1)) :
    (lineageCount a n i : ℝ) = ∑ m ∈ Finset.range n, if a m = i then (1 : ℝ) else 0 := by
  induction n with
  | zero => simp [lineageCount_zero]
  | succ n ih =>
    rw [lineageCount_succ, Finset.sum_range_succ, ← ih]
    split_ifs <;> simp

/-- The urn probability of the first `n` loci of `a` from shapes `b`. -/
private noncomputable def urnProb {L : ℕ} (b : Fin (L + 1) → ℝ) (n : ℕ)
    (a : ℕ → Fin (L + 1)) : ℝ≥0∞ :=
  ∏ m ∈ Finset.range n, ENNReal.ofReal (eventProb b 1 (lineageCount a m) (a m))

private theorem urnProb_succ {L : ℕ} (b : Fin (L + 1) → ℝ) (n : ℕ) (a : ℕ → Fin (L + 1)) :
    urnProb b (n + 1) a = ENNReal.ofReal (b (a 0) / ∑ j, b j) *
      urnProb (Function.update b (a 0) (b (a 0) + 1)) n (fun m => a (m + 1)) := by
  have key : ∀ m j, (lineageCount a (m + 1) j : ℝ) * 1 + b j * 1 =
      (lineageCount (fun m => a (m + 1)) m j : ℝ) * 1 +
        Function.update b (a 0) (b (a 0) + 1) j * 1 := by
    intro m j
    rw [lineageCount_succ', Function.update_apply]
    by_cases h : j = a 0
    · subst h
      simp only [eq_self, ite_true]
      push_cast
      ring
    · simp [h, Ne.symm h]
  unfold urnProb
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · simp [eventProb, lineageCount_zero]
  · refine Finset.prod_congr rfl fun m _ => ?_
    simp only [eventProb, key]

/-! ### Products of gamma laws -/

private theorem lintegral_pi_prod : ∀ (n : ℕ) (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (g : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (g i)) →
    ∫⁻ x, ∏ i, g i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ t, g i t ∂μ i
  | 0, μ, _, g, _ => by simp
  | n + 1, μ, _, g, hg => by
    rw [← (MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove μ 0)).lintegral_comp
      (f := fun x => ∏ i, g i (x i))
      (Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i))]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ,
      Fin.insertNthEquiv_zero, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [lintegral_prod_mul (f := g 0) (g := fun y : Fin n → ℝ => ∏ i : Fin n, g i.succ (y i))
      (hg 0).aemeasurable
      (Finset.measurable_prod _ fun i _ => (hg i.succ).comp (measurable_pi_apply i)).aemeasurable,
      lintegral_pi_prod n _ _ fun i => hg i.succ]
    simp only [Fin.succAbove_zero]

private theorem measurable_gammaPDF (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

private theorem gamma_isProb {n : ℕ} {b : Fin n → ℝ} (hb : ∀ i, 0 < b i) :
    ∀ i, IsProbabilityMeasure (gammaMeasure (b i) 1) :=
  fun i => isProbabilityMeasure_gammaMeasure (hb i) one_pos

/-- The product of independent `Gamma(b i, 1)` laws. -/
private noncomputable def gammaPi {n : ℕ} (b : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => gammaMeasure (b i) 1

private theorem gammaPi_isProb {n : ℕ} {b : Fin n → ℝ} (hb : ∀ i, 0 < b i) :
    IsProbabilityMeasure (gammaPi b) := by
  have := gamma_isProb hb
  unfold gammaPi
  infer_instance

/-- The joint gamma density. -/
private noncomputable def gammaDens {n : ℕ} (b : Fin n → ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, gammaPDF (b i) 1 (x i)

private theorem measurable_gammaDens {n : ℕ} (b : Fin n → ℝ) : Measurable (gammaDens b) :=
  Finset.measurable_prod _ fun i _ => (measurable_gammaPDF _ _).comp (measurable_pi_apply i)

private theorem gammaPi_eq {n : ℕ} {b : Fin n → ℝ} (hb : ∀ i, 0 < b i) :
    gammaPi b = volume.withDensity (gammaDens b) := by
  have := gamma_isProb hb
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  unfold gammaDens
  rw [lintegral_pi_prod _ _ _ fun i => measurable_gammaPDF _ _]
  simp only [gammaMeasure, withDensity_apply _ (hs _)]

private theorem ae_pos_gamma (a : ℝ) : ∀ᵐ t ∂gammaMeasure a 1, 0 < t := by
  unfold gammaMeasure
  rw [ae_withDensity_iff (measurable_gammaPDF a 1)]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht h
  rcases lt_trichotomy t 0 with h' | h' | h'
  · exact absurd (gammaPDF_of_neg h') h
  · exact absurd h' ht
  · exact h'

private theorem ae_pos_gammaPi {n : ℕ} {b : Fin n → ℝ} (hb : ∀ i, 0 < b i) :
    ∀ᵐ g ∂gammaPi b, ∀ i, 0 < g i := by
  have := gamma_isProb hb
  rw [ae_all_iff]
  intro i
  exact Measure.tendsto_eval_ae_ae.eventually (ae_pos_gamma (b i))

private theorem gammaPDF_mul_self {a : ℝ} (ha : 0 < a) (t : ℝ) :
    gammaPDF a 1 t * ENNReal.ofReal t = ENNReal.ofReal a * gammaPDF (a + 1) 1 t := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [gammaPDF_of_neg ht, gammaPDF_of_neg ht, zero_mul, mul_zero]
  have hG := Real.Gamma_pos_of_pos ha
  rw [gammaPDF_of_nonneg ht, gammaPDF_of_nonneg ht]
  simp only [Real.one_rpow, one_mul]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ha.le]
  congr 1
  rw [Real.Gamma_add_one ha.ne', add_sub_cancel_right]
  rcases ht.eq_or_lt with rfl | ht
  · simp [Real.zero_rpow ha.ne']
  · rw [Real.rpow_sub_one ht.ne']
    field_simp

private theorem update_pos {n : ℕ} {b : Fin n → ℝ} (hb : ∀ i, 0 < b i) (i : Fin n) :
    ∀ j, 0 < Function.update b i (b i + 1) j := by
  intro j
  rcases eq_or_ne j i with rfl | h
  · rw [Function.update_self]
    linarith [hb j]
  · rw [Function.update_of_ne h]
    exact hb j

private theorem sum_update {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    ∑ j, Function.update b i (b i + 1) j = ∑ j, b j + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) b]
  ring

/-- Size-biasing by one coordinate shifts its shape by one. -/
private theorem lintegral_coord_mul {n : ℕ} {b : Fin n → ℝ} (hb : ∀ i, 0 < b i)
    (i : Fin n) {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, ENNReal.ofReal (g i) * F g ∂gammaPi b =
      ENNReal.ofReal (b i) * ∫⁻ g, F g ∂gammaPi (Function.update b i (b i + 1)) := by
  rw [gammaPi_eq hb, gammaPi_eq (update_pos hb i),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaDens _)
      (g := fun g => ENNReal.ofReal (g i) * F g)
      ((ENNReal.measurable_ofReal.comp (measurable_pi_apply i)).mul hF),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaDens _) hF,
    ← lintegral_const_mul _ ((measurable_gammaDens _).mul hF)]
  refine lintegral_congr fun g => ?_
  simp only [Pi.mul_apply, gammaDens]
  have h1 : ∏ j, gammaPDF (Function.update b i (b i + 1) j) 1 (g j) =
      gammaPDF (b i + 1) 1 (g i) * ∏ j ∈ Finset.univ \ {i}, gammaPDF (b j) 1 (g j) := by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (by simpa using hj)]
  rw [h1, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
  calc gammaPDF (b i) 1 (g i) * (∏ j ∈ Finset.univ \ {i}, gammaPDF (b j) 1 (g j)) *
        (ENNReal.ofReal (g i) * F g)
      = (gammaPDF (b i) 1 (g i) * ENNReal.ofReal (g i)) *
          (∏ j ∈ Finset.univ \ {i}, gammaPDF (b j) 1 (g j)) * F g := by ring
    _ = _ := by rw [gammaPDF_mul_self (hb i)]; ring

/-! ### Gamma moments of the normalized vector -/

private theorem lintegral_comp_smul_volume {n : ℕ} {f : (Fin n → ℝ) → ℝ≥0∞}
    (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, f (r • x) = ENNReal.ofReal ((r ^ n)⁻¹) * ∫⁻ x, f x := by
  rw [← lintegral_map hf (measurable_const_smul r), Measure.map_addHaar_smul volume hr.ne',
    lintegral_smul_measure, Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul]

private theorem gammaPDF_tilt {a l : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (t : ℝ) :
    gammaPDF a 1 t * ENNReal.ofReal (Real.exp (-(l * t))) =
      ENNReal.ofReal ((l + 1) ^ (-a) * (l + 1)) * gammaPDF a 1 ((l + 1) * t) := by
  have hr : 0 < l + 1 := by linarith
  rcases lt_or_ge t 0 with ht | ht
  · rw [gammaPDF_of_neg ht, gammaPDF_of_neg (mul_neg_of_pos_of_neg hr ht), zero_mul, mul_zero]
  have hG := Real.Gamma_pos_of_pos ha
  rw [gammaPDF_of_nonneg ht, gammaPDF_of_nonneg (mul_nonneg hr.le ht)]
  simp only [Real.one_rpow, one_mul]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpos : 0 < (l + 1) ^ a := Real.rpow_pos_of_pos hr a
  rw [Real.mul_rpow hr.le ht, Real.rpow_sub_one hr.ne', Real.rpow_neg hr.le,
    show -((l + 1) * t) = -t + -(l * t) by ring, Real.exp_add]
  field_simp

private theorem gammaDens_tilt {n : ℕ} {b : Fin n → ℝ} (hb : ∀ i, 0 < b i) {l : ℝ}
    (hl : 0 ≤ l) (x : Fin n → ℝ) :
    gammaDens b x * ENNReal.ofReal (Real.exp (-(l * ∑ j, x j))) =
      ENNReal.ofReal ((l + 1) ^ (-∑ j, b j) * (l + 1) ^ n) * gammaDens b ((l + 1) • x) := by
  have hr : 0 < l + 1 := by linarith
  have hs : -(l * ∑ j, x j) = ∑ j, -(l * x j) := by
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  have h1 : ENNReal.ofReal (Real.exp (-(l * ∑ j, x j))) =
      ∏ j, ENNReal.ofReal (Real.exp (-(l * x j))) := by
    rw [hs, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le)]
  have h2 : ENNReal.ofReal ((l + 1) ^ (-∑ j, b j) * (l + 1) ^ n) =
      ∏ j, ENNReal.ofReal ((l + 1) ^ (-b j) * (l + 1)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => by positivity), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_sum_of_pos hr,
      Finset.sum_neg_distrib]
  rw [h1, h2, gammaDens, gammaDens, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [gammaPDF_tilt (hb j) hl, Pi.smul_apply, smul_eq_mul]

/-- Exponential tilting of a scale-invariant functional. -/
private theorem lintegral_tilt {n : ℕ} {b : Fin n → ℝ} (hb : ∀ i, 0 < b i)
    {ψ : (Fin n → ℝ) → ℝ≥0∞} (hψ : Measurable ψ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ g, ψ (c • g) = ψ g) {l : ℝ} (hl : 0 ≤ l) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (-(l * ∑ j, g j))) * ψ g ∂gammaPi b =
      ENNReal.ofReal ((l + 1) ^ (-∑ j, b j)) * ∫⁻ g, ψ g ∂gammaPi b := by
  have hr : 0 < l + 1 := by linarith
  have hE : Measurable fun g : Fin n → ℝ => ENNReal.ofReal (Real.exp (-(l * ∑ j, g j))) := by
    fun_prop
  have hD : Measurable (gammaDens b * ψ) := (measurable_gammaDens _).mul hψ
  rw [gammaPi_eq hb, lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaDens _)
      (g := fun g => ENNReal.ofReal (Real.exp (-(l * ∑ j, g j))) * ψ g) (hE.mul hψ),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaDens _) hψ]
  have h1 : ∀ x, (gammaDens b * fun g => ENNReal.ofReal (Real.exp (-(l * ∑ j, g j))) * ψ g) x =
      ENNReal.ofReal ((l + 1) ^ (-∑ j, b j) * (l + 1) ^ n) * (gammaDens b * ψ) ((l + 1) • x) := by
    intro x
    simp only [Pi.mul_apply]
    rw [← mul_assoc, gammaDens_tilt hb hl, ← hhom (l + 1) hr x, mul_assoc]
  rw [lintegral_congr h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_smul_volume hD hr, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel_right₀ (pow_ne_zero _ hr.ne')]

private theorem lintegral_exp_Ioi {S : ℝ} (hS : 0 < S) :
    ∫⁻ l in Ioi 0, ENNReal.ofReal (Real.exp (-(l * S))) = ENNReal.ofReal (1 / S) := by
  have h : ∀ l : ℝ, -(l * S) = (-S) * l := fun l => by ring
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith) 0]
  congr 1
  simp

private theorem lintegral_rpow_Ioi {c : ℝ} (hc : 1 < c) :
    ∫⁻ l in Ioi 0, ENNReal.ofReal ((l + 1) ^ (-c)) = ENNReal.ofReal (1 / (c - 1)) := by
  have hc1 : -c + 1 ≠ 0 := by linarith
  have hc2 : c - 1 ≠ 0 := by linarith
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t => (t + 1) ^ (-c + 1) / (-c + 1)) ((x + 1) ^ (-c)) x := by
    intro x hx
    have hx1 : 0 < x + 1 := by
      have := mem_Ici.mp hx
      linarith
    convert (((hasDerivAt_id' x).add_const 1).rpow_const (p := -c + 1)
      (Or.inl hx1.ne')).div_const (-c + 1) using 1
    rw [show -c + 1 - 1 = -c by ring]
    field_simp
  have h2 : Tendsto (fun t : ℝ => (t + 1) ^ (-(c - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have h3 := h2.div_const (-c + 1)
  rw [zero_div] at h3
  have ht : Tendsto (fun t : ℝ => (t + 1) ^ (-c + 1) / (-c + 1)) atTop (𝓝 0) := by
    refine h3.congr fun t => ?_
    rw [show -(c - 1) = -c + 1 by ring]
  have hint := integrableOn_add_rpow_Ioi_of_lt (a := -c) (c := 0) (m := 1) (by linarith)
    (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hint, integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht]
  · congr 1
    rw [zero_add, Real.one_rpow]
    field_simp
    ring
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x (hx : 0 < x) =>
      Real.rpow_nonneg (by linarith) _)

/-- For positive gamma shapes `b` with total `∑ b > 1`, dividing by the total multiplies the
expectations of nonnegative scale-invariant functionals by `1 / (∑ b - 1)`. -/
private theorem lintegral_inv_sum {L : ℕ} {b : Fin (L + 1) → ℝ} (hb : ∀ i, 0 < b i)
    (hsum : 1 < ∑ j, b j) {ψ : (Fin (L + 1) → ℝ) → ℝ≥0∞} (hψ : Measurable ψ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ g, ψ (c • g) = ψ g) :
    ∫⁻ g, ENNReal.ofReal (1 / ∑ j, g j) * ψ g ∂gammaPi b =
      ENNReal.ofReal (1 / (∑ j, b j - 1)) * ∫⁻ g, ψ g ∂gammaPi b := by
  have := gammaPi_isProb hb
  have hE : Measurable fun p : (Fin (L + 1) → ℝ) × ℝ =>
      ENNReal.ofReal (Real.exp (-(p.2 * ∑ j, p.1 j))) * ψ p.1 :=
    (by fun_prop : Measurable fun p : (Fin (L + 1) → ℝ) × ℝ =>
      ENNReal.ofReal (Real.exp (-(p.2 * ∑ j, p.1 j)))).mul (hψ.comp measurable_fst)
  calc ∫⁻ g, ENNReal.ofReal (1 / ∑ j, g j) * ψ g ∂gammaPi b
      = ∫⁻ g, (∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(l * ∑ j, g j))) * ψ g)
          ∂gammaPi b := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_pos_gammaPi hb] with g hg
        rw [← lintegral_exp_Ioi (Finset.sum_pos (fun j _ => hg j) Finset.univ_nonempty),
          lintegral_mul_const _ (by fun_prop)]
    _ = ∫⁻ l in Ioi (0 : ℝ), ∫⁻ g, ENNReal.ofReal (Real.exp (-(l * ∑ j, g j))) * ψ g
          ∂gammaPi b :=
        lintegral_lintegral_swap hE.aemeasurable
    _ = ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal ((l + 1) ^ (-∑ j, b j)) * ∫⁻ g, ψ g ∂gammaPi b :=
        setLIntegral_congr_fun measurableSet_Ioi fun l hl => lintegral_tilt hb hψ hhom (le_of_lt hl)
    _ = _ := by rw [lintegral_mul_const _ (by fun_prop), lintegral_rpow_Ioi hsum]

private theorem measurable_ratioProd {L : ℕ} (n : ℕ) (a : ℕ → Fin (L + 1)) :
    Measurable fun g : Fin (L + 1) → ℝ =>
      ∏ m ∈ Finset.range n, ENNReal.ofReal (g (a m) / ∑ j, g j) :=
  Finset.measurable_prod _ fun _ _ => ENNReal.measurable_ofReal.comp
    ((measurable_pi_apply _).div (Finset.measurable_sum _ fun j _ => measurable_pi_apply j))

/-- The mixed moments of the normalized gamma vector are the urn probabilities. -/
private theorem moment_eq {L : ℕ} (n : ℕ) : ∀ (b : Fin (L + 1) → ℝ), (∀ i, 0 < b i) →
    ∀ a : ℕ → Fin (L + 1),
    ∫⁻ g, ∏ m ∈ Finset.range n, ENNReal.ofReal (g (a m) / ∑ j, g j) ∂gammaPi b =
      urnProb b n a := by
  induction n with
  | zero =>
    intro b hb a
    have := gammaPi_isProb hb
    simp [urnProb]
  | succ n ih =>
    intro b hb a
    have hψ := measurable_ratioProd n (fun m => a (m + 1))
    have hhom : ∀ c : ℝ, 0 < c → ∀ g : Fin (L + 1) → ℝ,
        (∏ m ∈ Finset.range n, ENNReal.ofReal ((c • g) (a (m + 1)) / ∑ j, (c • g) j)) =
          ∏ m ∈ Finset.range n, ENNReal.ofReal (g (a (m + 1)) / ∑ j, g j) := by
      intro c hc g
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']
    have hsum : 1 < ∑ j, Function.update b (a 0) (b (a 0) + 1) j := by
      rw [sum_update]
      linarith [Finset.sum_pos (fun j _ => hb j) Finset.univ_nonempty]
    have h1 : Measurable fun g : Fin (L + 1) → ℝ => ENNReal.ofReal (1 / ∑ j, g j) := by
      fun_prop
    calc ∫⁻ g, ∏ m ∈ Finset.range (n + 1), ENNReal.ofReal (g (a m) / ∑ j, g j) ∂gammaPi b
        = ∫⁻ g, ENNReal.ofReal (g (a 0)) * (ENNReal.ofReal (1 / ∑ j, g j) *
            ∏ m ∈ Finset.range n, ENNReal.ofReal (g (a (m + 1)) / ∑ j, g j)) ∂gammaPi b := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_pos_gammaPi hb] with g hg
          rw [Finset.prod_range_succ', ← mul_assoc, ← ENNReal.ofReal_mul (hg _).le, mul_one_div]
          exact mul_comm _ _
      _ = ENNReal.ofReal (b (a 0)) * ∫⁻ g, ENNReal.ofReal (1 / ∑ j, g j) *
            ∏ m ∈ Finset.range n, ENNReal.ofReal (g (a (m + 1)) / ∑ j, g j)
            ∂gammaPi (Function.update b (a 0) (b (a 0) + 1)) :=
          lintegral_coord_mul hb (a 0) (h1.mul hψ)
      _ = ENNReal.ofReal (b (a 0)) *
            (ENNReal.ofReal (1 / (∑ j, Function.update b (a 0) (b (a 0) + 1) j - 1)) *
              urnProb (Function.update b (a 0) (b (a 0) + 1)) n (fun m => a (m + 1))) := by
          rw [lintegral_inv_sum (update_pos hb _) hsum hψ hhom, ih _ (update_pos hb _)]
      _ = urnProb b (n + 1) a := by
          rw [urnProb_succ, sum_update, add_sub_cancel_right, ← mul_assoc,
            ← ENNReal.ofReal_mul (hb _).le, mul_one_div]

/-! ### Laws on sequences of loci -/

/-- The sequences that start with `a 0, …, a (n - 1)`. -/
private def cyl {L : ℕ} (n : ℕ) (a : ℕ → Fin (L + 1)) : Set (ℕ → Fin (L + 1)) :=
  {x | ∀ m < n, x m = a m}

private theorem cyl_eq_pi {L : ℕ} (n : ℕ) (a : ℕ → Fin (L + 1)) :
    cyl n a = Set.pi (Finset.range n : Set ℕ) fun m => {a m} := by
  ext x
  simp [cyl, Set.mem_pi]

private theorem measurableSet_cyl {L : ℕ} (n : ℕ) (a : ℕ → Fin (L + 1)) :
    MeasurableSet (cyl n a) := by
  rw [cyl_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _

private def cylSets (L : ℕ) : Set (Set (ℕ → Fin (L + 1))) :=
  {s | ∃ n a, s = cyl n a}

private theorem isPiSystem_cylSets (L : ℕ) : IsPiSystem (cylSets L) := by
  rintro _ ⟨n, a, rfl⟩ _ ⟨n', a', rfl⟩ ⟨x, hx, hx'⟩
  refine ⟨max n n', x, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, cyl, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, h'⟩ m hm
    rcases lt_max_iff.mp hm with hm | hm
    · rw [h m hm, hx m hm]
    · rw [h' m hm, hx' m hm]
  · intro h
    exact ⟨fun m hm => (h m (lt_max_of_lt_left hm)).trans (hx m hm),
      fun m hm => (h m (lt_max_of_lt_right hm)).trans (hx' m hm)⟩

private theorem generateFrom_cylSets (L : ℕ) :
    MeasurableSpace.generateFrom (cylSets L) =
      (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin (L + 1))) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨n, a, rfl⟩
    exact measurableSet_cyl n a
  refine iSup_le fun m => ?_
  rw [MeasurableSpace.comap_le_iff_le_map]
  intro s _
  change MeasurableSet[MeasurableSpace.generateFrom (cylSets L)]
    ((fun b : ℕ → Fin (L + 1) => b m) ⁻¹' s)
  have hsing : ∀ c : Fin (L + 1), MeasurableSet[MeasurableSpace.generateFrom (cylSets L)]
      ((fun b : ℕ → Fin (L + 1) => b m) ⁻¹' {c}) := by
    intro c
    have : (fun b : ℕ → Fin (L + 1) => b m) ⁻¹' {c} =
        ⋃ (e : Fin (m + 1) → Fin (L + 1)) (_ : e (Fin.last m) = c),
          cyl (m + 1) (fun k => if hk : k < m + 1 then e ⟨k, hk⟩ else 0) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion]
      constructor
      · intro hx
        refine ⟨fun k => x k, hx, fun k hk => ?_⟩
        simp [hk]
      · rintro ⟨e, he, hx⟩
        have := hx m (Nat.lt_add_one m)
        simp only [Nat.lt_add_one, ↓reduceDIte] at this
        rw [this]
        exact he
    rw [this]
    exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨_, _, rfl⟩
  have : (fun b : ℕ → Fin (L + 1) => b m) ⁻¹' s =
      ⋃ c ∈ s, (fun b : ℕ → Fin (L + 1) => b m) ⁻¹' {c} := by
    ext x
    simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable s) fun c _ => hsing c

private theorem seq_measure_ext {L : ℕ} {μ ν : Measure (ℕ → Fin (L + 1))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ∀ n a, μ (cyl n a) = ν (cyl n a)) :
    μ = ν :=
  ext_of_generate_finite (cylSets L) (generateFrom_cylSets L).symm (isPiSystem_cylSets L)
    (by
      rintro _ ⟨n, a, rfl⟩
      exact h n a)
    (by simp)

/-- The normalized weights, with a uniform fallback off the positive orthant. -/
private noncomputable def wt {L : ℕ} (g : Fin (L + 1) → ℝ) (j : Fin (L + 1)) : ℝ :=
  if ∀ k, 0 < g k then g j / ∑ k, g k else 1 / (L + 1)

private theorem wt_nonneg {L : ℕ} (g : Fin (L + 1) → ℝ) (j : Fin (L + 1)) : 0 ≤ wt g j := by
  unfold wt
  split_ifs with h
  · exact div_nonneg (h j).le (Finset.sum_nonneg fun k _ => (h k).le)
  · positivity

private theorem wt_of_pos {L : ℕ} {g : Fin (L + 1) → ℝ} (hg : ∀ k, 0 < g k) (j : Fin (L + 1)) :
    wt g j = g j / ∑ k, g k := by
  rw [wt, ite_eq_left hg]

private theorem sum_wt {L : ℕ} (g : Fin (L + 1) → ℝ) : ∑ j, wt g j = 1 := by
  unfold wt
  split_ifs with h
  · rw [← Finset.sum_div, div_self (Finset.sum_pos (fun k _ => h k) Finset.univ_nonempty).ne']
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

private theorem measurable_wt {L : ℕ} (j : Fin (L + 1)) :
    Measurable fun g : Fin (L + 1) → ℝ => wt g j := by
  unfold wt
  refine Measurable.ite ?_ ((measurable_pi_apply j).div
    (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)) measurable_const
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_lt measurable_const (measurable_pi_apply k)

/-- The categorical law with weights `wt g`. -/
private noncomputable def catM {L : ℕ} (g : Fin (L + 1) → ℝ) : Measure (Fin (L + 1)) :=
  ∑ j, ENNReal.ofReal (wt g j) • Measure.dirac j

private theorem catM_singleton {L : ℕ} (g : Fin (L + 1) → ℝ) (j : Fin (L + 1)) :
    catM g {j} = ENNReal.ofReal (wt g j) := by
  simp [catM, Set.indicator_apply]

private instance catM_isProb {L : ℕ} (g : Fin (L + 1) → ℝ) : IsProbabilityMeasure (catM g) := by
  constructor
  have h : ∀ j : Fin (L + 1),
      (ENNReal.ofReal (wt g j) • Measure.dirac j) univ = ENNReal.ofReal (wt g j) := fun j => by
    simp
  calc catM g univ = ∑ j, (ENNReal.ofReal (wt g j) • Measure.dirac j) univ := by simp [catM]
    _ = 1 := by
      rw [Finset.sum_congr rfl fun j _ => h j,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => wt_nonneg g j), sum_wt, ENNReal.ofReal_one]

/-- The law of an i.i.d. sequence of loci with weights `wt g`. -/
private noncomputable def seqLaw {L : ℕ} (g : Fin (L + 1) → ℝ) : Measure (ℕ → Fin (L + 1)) :=
  Measure.infinitePi fun _ : ℕ => catM g

private instance seqLaw_isProb {L : ℕ} (g : Fin (L + 1) → ℝ) :
    IsProbabilityMeasure (seqLaw g) := by
  unfold seqLaw
  infer_instance

private theorem seqLaw_cyl {L : ℕ} (g : Fin (L + 1) → ℝ) (n : ℕ) (a : ℕ → Fin (L + 1)) :
    seqLaw g (cyl n a) = ∏ m ∈ Finset.range n, ENNReal.ofReal (wt g (a m)) := by
  rw [cyl_eq_pi, seqLaw, Measure.infinitePi_pi _ (fun m _ => measurableSet_singleton _)]
  exact Finset.prod_congr rfl fun m _ => catM_singleton g (a m)

private theorem measurable_seqLaw {L : ℕ} : Measurable (seqLaw (L := L)) :=
  Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (generateFrom_cylSets L).symm
    (isPiSystem_cylSets L) (by
      rintro _ ⟨n, a, rfl⟩
      simp_rw [seqLaw_cyl]
      exact Finset.measurable_prod _ fun m _ => ENNReal.measurable_ofReal.comp (measurable_wt _))

/-- The gamma mixture of i.i.d. sequences of loci. -/
private noncomputable def gammaQ {L : ℕ} (b : Fin (L + 1) → ℝ) : Measure (ℕ → Fin (L + 1)) :=
  (gammaPi b).bind seqLaw

private theorem gammaQ_isProb {L : ℕ} {b : Fin (L + 1) → ℝ} (hb : ∀ i, 0 < b i) :
    IsProbabilityMeasure (gammaQ b) := by
  have := gammaPi_isProb hb
  constructor
  rw [gammaQ, Measure.bind_apply MeasurableSet.univ measurable_seqLaw.aemeasurable]
  simp

private theorem gammaQ_cyl {L : ℕ} {b : Fin (L + 1) → ℝ} (hb : ∀ i, 0 < b i) (n : ℕ)
    (a : ℕ → Fin (L + 1)) : gammaQ b (cyl n a) = urnProb b n a := by
  rw [gammaQ, Measure.bind_apply (measurableSet_cyl n a) measurable_seqLaw.aemeasurable,
    ← moment_eq n b hb a]
  simp_rw [seqLaw_cyl]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos_gammaPi hb] with g hg
  exact Finset.prod_congr rfl fun m _ => by rw [wt_of_pos hg]

/-! ### Frequencies and ratios along a sequence -/

/-- The indicator of locus `j`. -/
private def indic {L : ℕ} (j k : Fin (L + 1)) : ℝ :=
  if k = j then 1 else 0

private theorem ae_freq {L : ℕ} (g : Fin (L + 1) → ℝ) :
    ∀ᵐ x ∂seqLaw g, ∀ j, Tendsto (fun n => (lineageCount x n j : ℝ) / n) atTop
      (𝓝 (wt g j)) := by
  rw [ae_all_iff]
  intro j
  have hf : Measurable (indic j) := measurable_of_finite _
  have hind : iIndepFun (fun m (x : ℕ → Fin (L + 1)) => indic j (x m)) (seqLaw g) :=
    iIndepFun_infinitePi (P := fun _ => catM g) (X := fun _ => indic j) (fun _ => hf)
  have hlaw : ∀ m, (seqLaw g).map (fun x => indic j (x m)) = (catM g).map (indic j) := by
    intro m
    rw [← (measurePreserving_eval_infinitePi (fun _ => catM g) m).map_eq,
      Measure.map_map hf (measurable_pi_apply m)]
    rfl
  have hint : Integrable (fun x : ℕ → Fin (L + 1) => indic j (x 0)) (seqLaw g) :=
    Integrable.of_bound (hf.comp (measurable_pi_apply 0)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        unfold indic
        split_ifs <;> simp)
  have hmean : ∫ x, indic j (x 0) ∂seqLaw g = wt g j := by
    have hmap0 : (seqLaw g).map (fun x => x 0) = catM g :=
      (measurePreserving_eval_infinitePi (fun _ => catM g) 0).map_eq
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable, hmap0,
      integral_fintype (.of_finite)]
    simp [indic, measureReal_def, catM_singleton, ENNReal.toReal_ofReal (wt_nonneg g j)]
  have hslln := strong_law_ae (fun m (x : ℕ → Fin (L + 1)) => indic j (x m)) hint
    (fun _ _ hik => hind.indepFun hik)
    (fun m => ⟨(hf.comp (measurable_pi_apply m)).aemeasurable,
      (hf.comp (measurable_pi_apply 0)).aemeasurable, by rw [hlaw, hlaw]⟩)
  filter_upwards [hslln] with x hx
  rw [hmean] at hx
  refine hx.congr fun n => ?_
  rw [lineageCount_eq_sum, smul_eq_mul, inv_mul_eq_div]
  rfl

private theorem tendsto_of_freq {L : ℕ} {x : ℕ → Fin (L + 1)} {p : Fin (L + 1) → ℝ}
    (hp0 : 0 < p 0)
    (h : ∀ j, Tendsto (fun n => (lineageCount x n j : ℝ) / n) atTop (𝓝 (p j))) :
    Tendsto (fun n => lineageCount x n 0) atTop atTop ∧
      Tendsto (lineageRatios x) atTop (𝓝 fun i => p i.succ / p 0) := by
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 :=
    (eventually_ne_atTop 0).mono fun n hn => Nat.cast_ne_zero.mpr hn
  refine ⟨?_, ?_⟩
  · have h1 := Filter.Tendsto.pos_mul_atTop hp0 (h 0) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n => (lineageCount x n 0 : ℝ)) atTop atTop :=
      h1.congr' (hev.mono fun n hn => div_mul_cancel₀ _ hn)
    exact tendsto_natCast_atTop_iff.mp h2
  · refine tendsto_pi_nhds.mpr fun i => ?_
    refine ((h i.succ).div (h 0) hp0.ne').congr' (hev.mono fun n hn => ?_)
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hn]
    rfl

/-- The limit of the ratios, taken as a coordinatewise `liminf`. -/
private noncomputable def limRatio {L : ℕ} (x : ℕ → Fin (L + 1)) : Fin L → ℝ :=
  fun i => liminf (fun n => lineageRatios x n i) atTop

private theorem measurable_count {L : ℕ} (n : ℕ) (j : Fin (L + 1)) :
    Measurable fun x : ℕ → Fin (L + 1) => (lineageCount x n j : ℝ) := by
  simp_rw [lineageCount_eq_sum]
  refine Finset.measurable_sum _ fun m _ => ?_
  have hs : MeasurableSet ((fun x : ℕ → Fin (L + 1) => x m) ⁻¹' {j}) :=
    measurable_pi_apply m (measurableSet_singleton j)
  exact Measurable.ite hs measurable_const measurable_const

private theorem measurable_lineageRatios {L : ℕ} (n : ℕ) :
    Measurable fun x : ℕ → Fin (L + 1) => lineageRatios x n :=
  measurable_pi_iff.mpr fun i => (measurable_count n i.succ).div (measurable_count n 0)

private theorem measurable_limRatio {L : ℕ} : Measurable (limRatio (L := L)) :=
  measurable_pi_iff.mpr fun i =>
    Measurable.liminf fun n => (measurable_pi_apply i).comp (measurable_lineageRatios n)

/-- The sequences whose reference count diverges and whose ratios converge to positive limits. -/
private def goodSet (L : ℕ) : Set (ℕ → Fin (L + 1)) :=
  {x | Tendsto (fun n => lineageCount x n 0) atTop atTop ∧
    Tendsto (lineageRatios x) atTop (𝓝 (limRatio x)) ∧ ∀ i, 0 < limRatio x i}

private theorem measurableSet_goodSet (L : ℕ) : MeasurableSet (goodSet L) := by
  simp only [goodSet, Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · have : {x : ℕ → Fin (L + 1) | Tendsto (fun n => lineageCount x n 0) atTop atTop} =
        ⋂ M : ℕ, ⋃ N : ℕ, ⋂ n ∈ Ici N, {x | (M : ℝ) ≤ lineageCount x n 0} := by
      ext x
      simp [tendsto_atTop_atTop]
    rw [this]
    exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun N =>
      MeasurableSet.biInter (Set.to_countable _) fun n _ =>
        measurableSet_le measurable_const (measurable_count n 0)
  · exact measurableSet_tendsto_fun measurable_lineageRatios measurable_limRatio
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_limRatio)

private theorem ae_goodSet {L : ℕ} {g : Fin (L + 1) → ℝ} (hg : ∀ k, 0 < g k) :
    ∀ᵐ x ∂seqLaw g, x ∈ goodSet L ∧ limRatio x = fun i => g i.succ / g 0 := by
  filter_upwards [ae_freq g] with x hx
  have hS : 0 < ∑ k, g k := Finset.sum_pos (fun k _ => hg k) Finset.univ_nonempty
  have hp0 : 0 < wt g 0 := by
    rw [wt_of_pos hg]
    exact div_pos (hg 0) hS
  obtain ⟨h1, h2⟩ := tendsto_of_freq hp0 hx
  have hw : (fun i : Fin L => wt g i.succ / wt g 0) = fun i => g i.succ / g 0 := by
    funext i
    rw [wt_of_pos hg, wt_of_pos hg, div_div_div_cancel_right₀ hS.ne']
  rw [hw] at h2
  have hlim : limRatio x = fun i => g i.succ / g 0 := by
    funext i
    exact ((tendsto_pi_nhds.mp h2) i).liminf_eq
  refine ⟨⟨h1, ?_, fun i => ?_⟩, hlim⟩
  · rw [hlim]
    exact h2
  · rw [hlim]
    exact div_pos (hg _) (hg 0)

private theorem ae_goodSet_gammaQ {L : ℕ} {b : Fin (L + 1) → ℝ} (hb : ∀ i, 0 < b i) :
    ∀ᵐ x ∂gammaQ b, x ∈ goodSet L := by
  rw [ae_iff, gammaQ, Measure.bind_apply (s := {a | a ∉ goodSet L})
    (measurableSet_goodSet L).compl measurable_seqLaw.aemeasurable]
  have : ∀ᵐ g ∂gammaPi b, seqLaw g {x | ¬x ∈ goodSet L} = 0 := by
    filter_upwards [ae_pos_gammaPi hb] with g hg
    rw [← ae_iff]
    filter_upwards [ae_goodSet hg] with x hx using hx.1
  rw [lintegral_congr_ae this, lintegral_zero]

private theorem measurable_ratio {L : ℕ} :
    Measurable fun g : Fin (L + 1) → ℝ => fun i : Fin L => g i.succ / g 0 :=
  measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).div (measurable_pi_apply _)

private theorem map_limRatio {L : ℕ} {b : Fin (L + 1) → ℝ} (hb : ∀ i, 0 < b i) :
    (gammaQ b).map limRatio = gammaRatioMeasure b := by
  have hG : gammaRatioMeasure b = (gammaPi b).map fun g i => g i.succ / g 0 := rfl
  ext B hB
  rw [Measure.map_apply measurable_limRatio hB, gammaQ,
    Measure.bind_apply (measurable_limRatio hB) measurable_seqLaw.aemeasurable, hG,
    Measure.map_apply measurable_ratio hB, ← lintegral_indicator_one (measurable_ratio hB)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos_gammaPi hb] with g hg
  by_cases hρ : (fun i : Fin L => g i.succ / g 0) ∈ B
  · have h : ∀ᵐ x ∂seqLaw g, x ∈ limRatio ⁻¹' B := by
      filter_upwards [ae_goodSet hg] with x hx
      rw [mem_preimage, hx.2]
      exact hρ
    rw [(prob_compl_eq_zero_iff (measurable_limRatio hB)).mp (ae_iff.mp h)]
    simp [hρ]
  · have h : ∀ᵐ x ∂seqLaw g, x ∉ limRatio ⁻¹' B := by
      filter_upwards [ae_goodSet hg] with x hx
      rw [mem_preimage, hx.2]
      exact hρ
    rw [measure_eq_zero_iff_ae_notMem.mpr h]
    simp [hρ]

/-! ### Hitting times of the reference count -/

private theorem lineageCount_referenceHit {L : ℕ} {x : ℕ → Fin (L + 1)}
    (hx : Tendsto (fun n => lineageCount x n 0) atTop atTop) (m : ℕ) :
    lineageCount x (referenceHit x m) 0 = m := by
  have hne : {n : ℕ | m ≤ lineageCount x n 0}.Nonempty := (hx.eventually_ge_atTop m).exists
  have hmem : m ≤ lineageCount x (referenceHit x m) 0 := Nat.sInf_mem hne
  refine le_antisymm ?_ hmem
  have hlt : ∀ k, k < referenceHit x m → ¬m ≤ lineageCount x k 0 :=
    fun k hk => Nat.notMem_of_lt_sInf hk
  match hk : referenceHit x m with
  | 0 =>
    rw [lineageCount_zero]
    exact Nat.zero_le m
  | k + 1 =>
    have hk' := hlt k (by omega)
    rw [lineageCount_succ]
    split_ifs <;> omega

private theorem tendsto_referenceHit {L : ℕ} {x : ℕ → Fin (L + 1)}
    (hx : Tendsto (fun n => lineageCount x n 0) atTop atTop) :
    Tendsto (referenceHit x) atTop atTop :=
  tendsto_atTop_mono (fun m => (lineageCount_referenceHit hx m).symm.le.trans
    (lineageCount_le x _ 0)) tendsto_id

private theorem measurableSet_count_ge {L : ℕ} (m k : ℕ) (j : Fin (L + 1)) :
    MeasurableSet {x : ℕ → Fin (L + 1) | m ≤ lineageCount x k j} := by
  have : {x : ℕ → Fin (L + 1) | m ≤ lineageCount x k j} =
      {x | (m : ℝ) ≤ lineageCount x k j} := by
    ext
    simp
  rw [this]
  exact measurableSet_le measurable_const (measurable_count k j)

private theorem measurable_referenceHit {L : ℕ} (m : ℕ) :
    Measurable fun x : ℕ → Fin (L + 1) => referenceHit x m := by
  refine measurable_to_countable' fun k => ?_
  have : (fun x : ℕ → Fin (L + 1) => referenceHit x m) ⁻¹' {k} =
      ({x | m ≤ lineageCount x k 0} ∩ ⋂ j ∈ Iio k, {x | m ≤ lineageCount x j 0}ᶜ) ∪
        ((⋂ n, {x | m ≤ lineageCount x n 0}ᶜ) ∩ {_x | k = 0}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter,
      mem_compl_iff, Set.mem_ofPred_eq, mem_Iio]
    unfold referenceHit
    by_cases hS : {n : ℕ | m ≤ lineageCount x n 0}.Nonempty
    · have hmem := Nat.sInf_mem hS
      constructor
      · rintro rfl
        exact Or.inl ⟨hmem, fun j hj => Nat.notMem_of_lt_sInf hj⟩
      · rintro (⟨hk, hlt⟩ | ⟨hall, -⟩)
        · refine le_antisymm (Nat.sInf_le hk) ?_
          by_contra hcon
          exact hlt _ (not_le.mp hcon) hmem
        · obtain ⟨n, hn⟩ := hS
          exact absurd hn (hall n)
    · have hall : ∀ n, ¬m ≤ lineageCount x n 0 := fun n hn => hS ⟨n, hn⟩
      rw [Set.not_nonempty_iff_eq_empty.mp hS, Nat.sInf_empty]
      constructor
      · rintro rfl
        exact Or.inr ⟨hall, rfl⟩
      · rintro (⟨hk, -⟩ | ⟨-, hk⟩)
        · exact absurd hk (hall k)
        · exact hk.symm
  rw [this]
  exact ((measurableSet_count_ge m k 0).inter (MeasurableSet.biInter (Set.to_countable _)
    fun j _ => (measurableSet_count_ge m j 0).compl)).union
    ((MeasurableSet.iInter fun n => (measurableSet_count_ge m n 0).compl).inter
      (MeasurableSet.const _))

private theorem measurable_lineageRatios_prod {L : ℕ} :
    Measurable fun p : (ℕ → Fin (L + 1)) × ℕ => lineageRatios p.1 p.2 := by
  apply measurable_from_prod_countable_left
  intro k
  exact measurable_lineageRatios k

private theorem measurable_pair_hit {L : ℕ} (m : ℕ) :
    Measurable fun x : ℕ → Fin (L + 1) => (x, referenceHit x m) :=
  measurable_id.prodMk (measurable_referenceHit m)

private theorem measurable_ratios_hit {L : ℕ} (m : ℕ) :
    Measurable fun x : ℕ → Fin (L + 1) => lineageRatios x (referenceHit x m) := by
  have h := (measurable_lineageRatios_prod (L := L)).comp (measurable_pair_hit (L := L) m)
  exact h

/-! ### The inverted Dirichlet density -/

private theorem gammaPDFReal_of_nonneg' {a r s : ℝ} (hs : 0 ≤ s) :
    gammaPDFReal a r s = r ^ a / Real.Gamma a * s ^ (a - 1) * Real.exp (-(r * s)) := by
  rw [gammaPDFReal, ite_eq_left hs]

private theorem density_pointwise {L : ℕ} {Θ : Fin (L + 1) → ℝ} (hΘ : ∀ i, 0 < Θ i)
    {x : Fin L → ℝ} (hx : ∀ i, 0 < x i) {t : ℝ} (ht : 0 < t) :
    gammaPDFReal (Θ 0) 1 t * t ^ L * ∏ i, gammaPDFReal (Θ i.succ) 1 (t * x i) =
      (Real.Gamma (∑ i, Θ i) / (∏ i, Real.Gamma (Θ i)) * (∏ i, x i ^ (Θ i.succ - 1)) *
        (1 + ∑ i, x i) ^ (-(∑ i, Θ i))) *
      gammaPDFReal (∑ i, Θ i) (1 + ∑ i, x i) t := by
  have hX : 0 < 1 + ∑ i, x i := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hx i).le
    linarith
  have ha : 0 < ∑ i, Θ i := Finset.sum_pos (fun i _ => hΘ i) Finset.univ_nonempty
  have hsumΘ : ∑ i, Θ i = Θ 0 + ∑ i : Fin L, Θ i.succ := Fin.sum_univ_succ _
  have hΓ0 := Real.Gamma_pos_of_pos (hΘ 0)
  have hΓa := Real.Gamma_pos_of_pos ha
  have hP : 0 < ∏ i : Fin L, Real.Gamma (Θ i.succ) :=
    Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (hΘ _)
  have htL : 0 < t ^ (Θ 0 - 1) * t ^ L := mul_pos (Real.rpow_pos_of_pos ht _) (pow_pos ht L)
  have h1 : ∏ i, gammaPDFReal (Θ i.succ) 1 (t * x i) =
      (∏ i : Fin L, (Real.Gamma (Θ i.succ))⁻¹) * (∏ i : Fin L, t ^ (Θ i.succ - 1)) *
        (∏ i, x i ^ (Θ i.succ - 1)) * ∏ i, Real.exp (-(t * x i)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [gammaPDFReal_of_nonneg' (mul_pos ht (hx i)).le, Real.one_rpow, one_mul,
      Real.mul_rpow ht.le (hx i).le]
    ring
  have h2 : ∏ i : Fin L, t ^ (Θ i.succ - 1) = t ^ (∑ i, Θ i - 1) / (t ^ (Θ 0 - 1) * t ^ L) := by
    rw [eq_div_iff htL.ne', ← Real.rpow_sum_of_pos ht, ← Real.rpow_natCast,
      ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsumΘ]
    ring
  have h3 : ∏ i, Real.exp (-(t * x i)) =
      Real.exp (-((1 + ∑ i, x i) * t)) / Real.exp (-t) := by
    rw [eq_div_iff (Real.exp_pos _).ne', ← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [h1, h2, h3, gammaPDFReal_of_nonneg' ht.le, gammaPDFReal_of_nonneg' ht.le,
    Fin.prod_univ_succ (fun i => Real.Gamma (Θ i)), Real.rpow_neg hX.le, Finset.prod_inv_distrib,
    Real.one_rpow, one_mul]
  have hra : 0 < (1 + ∑ i, x i) ^ (∑ i, Θ i) := Real.rpow_pos_of_pos hX _
  have he := Real.exp_pos (-t)
  field_simp

private theorem lintegral_kernel {L : ℕ} {Θ : Fin (L + 1) → ℝ} (hΘ : ∀ i, 0 < Θ i)
    (x : Fin L → ℝ) (hx0 : ∀ i, x i ≠ 0) :
    ∫⁻ t, gammaPDF (Θ 0) 1 t * ENNReal.ofReal (t ^ L) *
        gammaDens (fun i => Θ i.succ) (t • x) = invertedDirichletDensity Θ x := by
  by_cases hx : ∀ i, 0 < x i
  · rw [invertedDirichletDensity, ite_eq_left hx]
    have hX : 0 < 1 + ∑ i, x i := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hx i).le
      linarith
    have ha : 0 < ∑ i, Θ i := Finset.sum_pos (fun i _ => hΘ i) Finset.univ_nonempty
    have key : ∀ t : ℝ, t ≠ 0 → gammaPDF (Θ 0) 1 t * ENNReal.ofReal (t ^ L) *
        gammaDens (fun i => Θ i.succ) (t • x) =
        ENNReal.ofReal (Real.Gamma (∑ i, Θ i) / (∏ i, Real.Gamma (Θ i)) *
          (∏ i, x i ^ (Θ i.succ - 1)) * (1 + ∑ i, x i) ^ (-(∑ i, Θ i))) *
          gammaPDF (∑ i, Θ i) (1 + ∑ i, x i) t := by
      intro t ht0
      rcases lt_or_gt_of_ne ht0 with ht | ht
      · rw [gammaPDF_of_neg ht, gammaPDF_of_neg ht, zero_mul, zero_mul, mul_zero]
      · simp only [gammaDens, gammaPDF, Pi.smul_apply, smul_eq_mul]
        rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => gammaPDFReal_nonneg (hΘ _) one_pos _,
          ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (hΘ 0) one_pos t),
          ← ENNReal.ofReal_mul (mul_nonneg (gammaPDFReal_nonneg (hΘ 0) one_pos t)
            (pow_pos ht L).le),
          ← ENNReal.ofReal_mul' (gammaPDFReal_nonneg ha hX t), density_pointwise hΘ hx ht]
    have hae : ∀ᵐ t : ℝ, t ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
    rw [lintegral_congr_ae (hae.mono key), lintegral_const_mul _ (measurable_gammaPDF _ _),
      lintegral_gammaPDF_eq_one ha hX, mul_one]
  · rw [invertedDirichletDensity, ite_eq_right hx]
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hneg : x i < 0 := lt_of_le_of_ne hi (hx0 i)
    rw [← lintegral_zero]
    refine lintegral_congr fun t => ?_
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [gammaPDF_of_neg ht, zero_mul, zero_mul]
    · rw [zero_pow (Fin.pos i).ne', ENNReal.ofReal_zero, mul_zero, zero_mul]
    · rw [gammaDens, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      rw [Pi.smul_apply, smul_eq_mul]
      exact gammaPDF_of_neg (mul_neg_of_pos_of_neg ht hneg)

private theorem ae_ne_zero_pi {L : ℕ} : ∀ᵐ x : Fin L → ℝ, ∀ i, x i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
  rw [volume_pi]
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin L => (volume : Measure ℝ))
    (i := i)).eventually h0

private theorem gammaRatioMeasure_eq_density {L : ℕ} {Θ : Fin (L + 1) → ℝ}
    (hΘ : ∀ i, 0 < Θ i) :
    gammaRatioMeasure Θ = volume.withDensity (invertedDirichletDensity Θ) := by
  have hG : gammaRatioMeasure Θ = (gammaPi Θ).map fun g i => g i.succ / g 0 := rfl
  have hD' := measurable_gammaDens (fun i : Fin L => Θ i.succ)
  ext B hB
  have hind : Measurable (B.indicator (1 : (Fin L → ℝ) → ℝ≥0∞)) := measurable_one.indicator hB
  have hρB := measurable_ratio (L := L) hB
  rw [hG, Measure.map_apply measurable_ratio hB, withDensity_apply _ hB, gammaPi_eq hΘ,
    withDensity_apply _ hρB, ← lintegral_indicator hρB, ← lintegral_indicator hB]
  have hF : Measurable ((fun g : Fin (L + 1) → ℝ => fun i : Fin L => g i.succ / g 0) ⁻¹' B
      |>.indicator (gammaDens Θ)) := (measurable_gammaDens Θ).indicator hρB
  rw [← (MeasurePreserving.symm _
    (volume_preserving_piFinSuccAbove (fun _ : Fin (L + 1) => ℝ) 0)).lintegral_comp hF]
  have hsplit : ∀ p : ℝ × (Fin L → ℝ),
      ((fun g : Fin (L + 1) → ℝ => fun i : Fin L => g i.succ / g 0) ⁻¹' B).indicator
        (gammaDens Θ) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => ℝ) 0).symm p) =
      gammaPDF (Θ 0) 1 p.1 * (B.indicator 1 (fun i => p.2 i / p.1) *
        gammaDens (fun i => Θ i.succ) p.2) := by
    intro p
    have e0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => ℝ) 0).symm p 0 = p.1 := by
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
        Fin.consEquiv_apply]
    have es : ∀ i : Fin L,
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => ℝ) 0).symm p i.succ = p.2 i := by
      intro i
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
        Fin.consEquiv_apply]
    have hρ : (fun i : Fin L =>
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => ℝ) 0).symm p i.succ /
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => ℝ) 0).symm p 0) =
        fun i => p.2 i / p.1 := by
      funext i
      rw [es, e0]
    have hdens : gammaDens Θ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => ℝ) 0).symm p)
        = gammaPDF (Θ 0) 1 p.1 * gammaDens (fun i => Θ i.succ) p.2 := by
      rw [gammaDens, Fin.prod_univ_succ, e0, gammaDens]
      simp_rw [es]
    classical
    rw [Set.indicator_apply, mem_preimage, hρ, hdens]
    by_cases h : (fun i => p.2 i / p.1) ∈ B <;> simp [h]
  have hm1 : Measurable fun p : ℝ × (Fin L → ℝ) => gammaPDF (Θ 0) 1 p.1 *
      (B.indicator 1 (fun i => p.2 i / p.1) * gammaDens (fun i => Θ i.succ) p.2) :=
    ((measurable_gammaPDF _ _).comp measurable_fst).mul ((hind.comp (measurable_pi_iff.mpr
      fun i => ((measurable_pi_apply i).comp measurable_snd).div measurable_fst)).mul
        (hD'.comp measurable_snd))
  rw [lintegral_congr hsplit, Measure.volume_eq_prod, lintegral_prod _ hm1.aemeasurable]
  have hm2 : Measurable fun p : ℝ × (Fin L → ℝ) => gammaPDF (Θ 0) 1 p.1 *
      ENNReal.ofReal (p.1 ^ L) * (B.indicator 1 p.2 * gammaDens (fun i => Θ i.succ) (p.1 • p.2)) :=
    (((measurable_gammaPDF _ _).comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const L))).mul
      ((hind.comp measurable_snd).mul (hD'.comp (measurable_fst.smul measurable_snd)))
  dsimp only
  have hinner : ∀ᵐ t : ℝ, ∫⁻ y : Fin L → ℝ, gammaPDF (Θ 0) 1 t *
      (B.indicator 1 (fun i => y i / t) * gammaDens (fun i => Θ i.succ) y) =
      ∫⁻ x, gammaPDF (Θ 0) 1 t * ENNReal.ofReal (t ^ L) *
        (B.indicator 1 x * gammaDens (fun i => Θ i.succ) (t • x)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0
    rcases lt_or_gt_of_ne (show t ≠ 0 from ht0) with ht | ht
    · simp [gammaPDF_of_neg ht]
    have hΦ : Measurable fun y : Fin L → ℝ =>
        B.indicator 1 (fun i => y i / t) * gammaDens (fun i => Θ i.succ) y :=
      Measurable.mul (f := fun y : Fin L → ℝ => B.indicator 1 (fun i => y i / t))
        (g := fun y => gammaDens (fun i => Θ i.succ) y)
        (hind.comp (measurable_pi_iff.mpr fun i =>
          (measurable_pi_apply i).div (measurable_const (a := t)))) hD'
    have hsub := lintegral_comp_smul_volume hΦ ht
    have hcancel : ∀ x : Fin L → ℝ, (fun i => (t • x) i / t) = x := fun x => by
      funext i
      rw [Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ ht.ne']
    simp only [hcancel] at hsub
    have hne : gammaPDF (Θ 0) 1 t * ENNReal.ofReal (t ^ L) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [lintegral_const_mul _ hΦ, lintegral_const_mul' _ _ hne, mul_assoc, hsub,
      ← mul_assoc (ENNReal.ofReal (t ^ L)),
      ← ENNReal.ofReal_mul (pow_pos ht L).le, mul_inv_cancel₀ (pow_pos ht L).ne',
      ENNReal.ofReal_one, one_mul]
  rw [lintegral_congr_ae hinner, lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne_zero_pi] with x hx
  have hfun : ∀ t : ℝ, gammaPDF (Θ 0) 1 t * ENNReal.ofReal (t ^ L) *
      (B.indicator 1 x * gammaDens (fun i => Θ i.succ) (t • x)) =
      B.indicator 1 x * (gammaPDF (Θ 0) 1 t * ENNReal.ofReal (t ^ L) *
        gammaDens (fun i => Θ i.succ) (t • x)) := fun t => by ring
  have hm3 : Measurable fun t : ℝ => gammaPDF (Θ 0) 1 t * ENNReal.ofReal (t ^ L) *
      gammaDens (fun i => Θ i.succ) (t • x) :=
    ((measurable_gammaPDF _ _).mul (ENNReal.measurable_ofReal.comp (measurable_id.pow_const L))).mul
      (hD'.comp (measurable_id.smul_const x))
  rw [lintegral_congr hfun, lintegral_const_mul _ hm3, lintegral_kernel hΘ x hx]
  by_cases hxB : x ∈ B <;> simp [hxB]

/-- **Inverted Dirichlet limit of Yule lineage-count ratios and their preservation.** For finitely
many loci with positive mutation parameters `Θ i = 2 * Nₑ * μ i`, the Yule establishment
approximation, initialized with no immortal lineages, has joint ratio limit given by ratios of
independent gamma variables, all with the reference variable as denominator, and the displayed
inverted Dirichlet density. The reference count tends to infinity
almost surely; convergence holds both by event number and at its successive reference-count hitting
times. The event chain and limit law are independent of positive selection strength. This is an
unbounded approximation, not a limit of counts in a fixed finite population.

The biological interpretation is a panmictic haploid population with forward
mutation only, complete redundancy of derived alleles and fitness `s_b * Z`.
Haldane's small-selection approximation is formalized by
`MathlibExt.Biology.PopulationGenetics.Haldane.tendsto_survivalProb_div`;
`MathlibExt.Biology.PopulationGenetics.Ewens.hoppeLaw` supplies the related
partition-valued urn background. Neither is assumed to provide a finite-colour
Dirichlet limit or an exact finite-selection establishment probability.

On a closed observation interval where the reference frequency is nonzero, the deterministic
linkage-equilibrium ODE keeps the ratios constant. If the initial ratios agree almost surely
with the limiting vector `R`, the ratios therefore have its law throughout the interval.
The conclusion is conditional on this ODE, without an assertion about arbitrary linkage.

Source: I. Höllinger, P. S. Pennings and J. Hermisson, "Polygenic adaptation:
From sweeps to subtle frequency shifts", PLoS Genetics 15 (2019), e1008035,
Methods, Equations (1), (3)–(7), https://doi.org/10.1371/journal.pgen.1008035. -/
public theorem invertedDirichlet_limit_and_preservation
    {Ω : Type*} [MeasurableSpace Ω] (L : ℕ) (Nₑ : ℝ) (μ : Fin (L + 1) → ℝ)
    (hNₑ : 0 < Nₑ) (hμ : ∀ i, 0 < μ i) (s_b : ℝ) (hs_b : 0 < s_b)
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → ℕ → Fin (L + 1))
    (hurn : IsYuleEventProcess (fun i => 2 * Nₑ * μ i) s_b P A) :
    let Θ : Fin (L + 1) → ℝ := fun i => 2 * Nₑ * μ i
    (∀ (k : Fin (L + 1) → ℕ) (i : Fin (L + 1)),
      eventProb Θ s_b k i = ((k i : ℝ) + Θ i) / ∑ j, ((k j : ℝ) + Θ j)) ∧
    (∀ s : ℝ, 0 < s → IsYuleEventProcess Θ s P A) ∧
    IsProbabilityMeasure (gammaRatioMeasure Θ) ∧
    gammaRatioMeasure Θ = volume.withDensity (invertedDirichletDensity Θ) ∧
    ∃ R : Ω → Fin L → ℝ, Measurable R ∧ HasLaw R (gammaRatioMeasure Θ) P ∧
      (∀ᵐ ω ∂P,
        (∀ i, 0 < R ω i) ∧
        Tendsto (fun n => lineageCount (A ω) n 0) atTop atTop ∧
        (∀ m, lineageCount (A ω) (referenceHit (A ω) m) 0 = m) ∧
        Tendsto (lineageRatios (A ω)) atTop (𝓝 (R ω))) ∧
      TendstoInDistribution (fun n ω => lineageRatios (A ω) n) atTop R (fun _ => P) P ∧
      TendstoInDistribution (fun m ω => lineageRatios (A ω) (referenceHit (A ω) m))
        atTop R (fun _ => P) P ∧
      (∀ (a b : ℝ), a ≤ b →
        ∀ (p : ℝ → Ω → Fin (L + 1) → ℝ) (Zbar : ℝ → Ω → ℝ),
        (∀ t ∈ Icc a b, Measurable (p t)) →
        (∀ᵐ ω ∂P,
          (∀ i : Fin L, p a ω i.succ / p a ω 0 = R ω i) ∧
          ∀ t ∈ Icc a b, p t ω 0 ≠ 0 ∧
            ∀ i, HasDerivAt (fun u => p u ω i)
              (s_b * p t ω i * (1 - Zbar t ω)) t) →
        (∀ᵐ ω ∂P, ∀ t ∈ Icc a b, ∀ i : Fin L,
          HasDerivAt (fun u => p u ω i.succ / p u ω 0) 0 t ∧
            p t ω i.succ / p t ω 0 = R ω i) ∧
        (∀ t ∈ Icc a b,
          HasLaw (fun ω => fun i : Fin L => p t ω i.succ / p t ω 0)
            (gammaRatioMeasure Θ) P))
    := by
  intro Θ
  have hΘdef : Θ = fun i => 2 * Nₑ * μ i := rfl
  rw [← hΘdef] at hurn
  have hΘ : ∀ i, 0 < Θ i := fun i => mul_pos (mul_pos two_pos hNₑ) (hμ i)
  have hev : ∀ (k : Fin (L + 1) → ℕ) (i : Fin (L + 1)),
      eventProb Θ s_b k i = ((k i : ℝ) + Θ i) / ∑ j, ((k j : ℝ) + Θ j) :=
    fun k i => eventProb_eq Θ hs_b.ne' k i
  have hurn' : ∀ s : ℝ, 0 < s → IsYuleEventProcess Θ s P A := by
    intro s hs
    refine ⟨hurn.1, fun n a => ?_⟩
    rw [hurn.2 n a]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [hev, eventProb_eq Θ hs.ne']
  have hA : Measurable A := hurn.1
  have := gammaQ_isProb hΘ
  have hlaw : P.map A = gammaQ Θ := by
    refine seq_measure_ext fun n a => ?_
    rw [Measure.map_apply hA (measurableSet_cyl n a), gammaQ_cyl hΘ]
    change P {ω | ∀ m < n, A ω m = a m} = _
    rw [hurn.2 n a]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [hev, eventProb_eq Θ one_ne_zero]
  obtain ⟨R, hRdef⟩ : ∃ R : Ω → Fin L → ℝ, R = fun ω => limRatio (A ω) := ⟨_, rfl⟩
  have hRm : Measurable R := by
    rw [hRdef]
    exact measurable_limRatio.comp hA
  have hgood : ∀ᵐ ω ∂P, A ω ∈ goodSet L :=
    ae_of_ae_map hA.aemeasurable (by
      rw [hlaw]
      exact ae_goodSet_gammaQ hΘ)
  have hRlaw : HasLaw R (gammaRatioMeasure Θ) P := by
    refine ⟨hRm.aemeasurable, ?_⟩
    rw [hRdef, ← map_limRatio hΘ, ← hlaw, Measure.map_map measurable_limRatio hA]
    rfl
  have hae : ∀ᵐ ω ∂P, (∀ i, 0 < R ω i) ∧
      Tendsto (fun n => lineageCount (A ω) n 0) atTop atTop ∧
      (∀ m, lineageCount (A ω) (referenceHit (A ω) m) 0 = m) ∧
      Tendsto (lineageRatios (A ω)) atTop (𝓝 (R ω)) := by
    filter_upwards [hgood] with ω hω
    obtain ⟨h1, h2, h3⟩ := hω
    rw [hRdef]
    exact ⟨h3, h1, lineageCount_referenceHit h1, h2⟩
  have hconv1 : TendstoInDistribution (fun n ω => lineageRatios (A ω) n) atTop R
      (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto
      (fun n => ((measurable_lineageRatios n).comp hA).aemeasurable) hRm.aemeasurable
      (by filter_upwards [hae] with ω hω using hω.2.2.2)
  have hconv2 : TendstoInDistribution
      (fun m ω => lineageRatios (A ω) (referenceHit (A ω) m)) atTop R (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto
      (fun m => ((measurable_ratios_hit m).comp hA).aemeasurable) hRm.aemeasurable
      (by
        filter_upwards [hae] with ω hω
        exact hω.2.2.2.comp (tendsto_referenceHit hω.2.1))
  have hpres : ∀ (a b : ℝ), a ≤ b → ∀ (p : ℝ → Ω → Fin (L + 1) → ℝ) (Zbar : ℝ → Ω → ℝ),
      (∀ t ∈ Icc a b, Measurable (p t)) →
      (∀ᵐ ω ∂P, (∀ i : Fin L, p a ω i.succ / p a ω 0 = R ω i) ∧
        ∀ t ∈ Icc a b, p t ω 0 ≠ 0 ∧
          ∀ i, HasDerivAt (fun u => p u ω i) (s_b * p t ω i * (1 - Zbar t ω)) t) →
      (∀ᵐ ω ∂P, ∀ t ∈ Icc a b, ∀ i : Fin L,
        HasDerivAt (fun u => p u ω i.succ / p u ω 0) 0 t ∧
          p t ω i.succ / p t ω 0 = R ω i) ∧
      (∀ t ∈ Icc a b,
        HasLaw (fun ω => fun i : Fin L => p t ω i.succ / p t ω 0) (gammaRatioMeasure Θ) P) := by
    intro a b _ p Zbar _ hode
    have hderiv : ∀ᵐ ω ∂P, ∀ t ∈ Icc a b, ∀ i : Fin L,
        HasDerivAt (fun u => p u ω i.succ / p u ω 0) 0 t ∧
          p t ω i.succ / p t ω 0 = R ω i := by
      filter_upwards [hode] with ω hω
      obtain ⟨hinit, hdyn⟩ := hω
      have hd : ∀ t ∈ Icc a b, ∀ i : Fin L,
          HasDerivAt (fun u => p u ω i.succ / p u ω 0) 0 t := by
        intro t ht i
        obtain ⟨h0, hp⟩ := hdyn t ht
        convert (hp i.succ).fun_div (hp 0) h0 using 1
        ring
      intro t ht i
      refine ⟨hd t ht i, ?_⟩
      have hconst := constant_of_has_deriv_right_zero
        (f := fun u => p u ω i.succ / p u ω 0)
        (fun u hu => (hd u hu i).continuousAt.continuousWithinAt)
        (fun u hu => (hd u (Ico_subset_Icc_self hu) i).hasDerivWithinAt) t ht
      exact hconst.trans (hinit i)
    refine ⟨hderiv, fun t ht => hRlaw.congr ?_⟩
    filter_upwards [hderiv] with ω hω
    funext i
    exact (hω t ht i).2
  exact ⟨hev, hurn',
    (Measure.isProbabilityMeasure_map_iff measurable_ratio.aemeasurable).mpr (gammaPi_isProb hΘ),
    gammaRatioMeasure_eq_density hΘ, R, hRm, hRlaw, hae, hconv1, hconv2, hpres⟩

end WantedExt.Biology.InvertedDirichletWanted
