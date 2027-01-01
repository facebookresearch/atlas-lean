/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.PSeries
public import MathlibExt.Probability.KolmogorovThreeSeries

import MathlibExt.Probability.PaleyZygmund
import MathlibExt.Probability.ThreeSeriesTailProb

/-!
# Kolmogorov three-series necessity, series (2)–(3)

The necessity direction of Kolmogorov's three-series theorem: if the
partial sums of an independent sequence `Xₙ` of real random variables
converge almost surely, then for every `A > 0` the truncations
`Yₙ = Xₙ · 1_{|Xₙ| ≤ A}` satisfy

* (series 2) the partial sums of the means `∑ₖ E[Yₖ]` converge
  (to some limit), and
* (series 3) the variances are summable: `Summable (fun n => Var[Yₙ])`.

## The mean series

The mean half is stated as convergence of the partial sums of the means,
not as `Summable` of the means. Lean's `Summable` is unconditional
convergence, and `Summable.abs : Summable f → Summable (fun x => |f x|)`
forces absolute convergence. The theorem `summable_mean_necessity_false`
below concerns the deterministic sequence `X k = (-1)^k / (k + 1)` on a
one-point probability space: its partial sums converge (alternating
harmonic series), its truncations at `A = 1` are the sequence itself and
its variances are all `0` (hence summable), but its means
`(-1)^k / (k + 1)` are not `Summable`, since absolute summability would
give summability of the harmonic series. The partial-sum form is the one
the three-series theorem uses.

## Scope

* The variance half is proved by symmetrization: on the product space,
  the symmetrized variables `Zₙ(ω, ω') = Yₙ ω - Yₙ ω'` are centered and
  bounded; if their variances were not summable, Paley–Zygmund plus a
  fourth-moment bound (proved by induction for independent centered
  bounded sums, including the `E[S²Z²] = E[S²]E[Z²]` cross term) would
  give a uniform lower bound on block-tail probabilities, contradicting
  convergence in measure.
* The mean half centers the sequence and bounds its partial sums in `L¹`
  using the total variance. The canonical
  `ProbabilityTheory.ae_tendsto_sum_of_indep_centered_L1bdd` gives a.s.
  convergence; the mean partial sums are then the difference of two
  convergent series at a single sample point.
* Series (1) — summability of the tail probabilities
  `∑'ₙ μ {A < |Xₙ|}` — uses the public theorem
  `ProbabilityTheory.summable_tail_prob_of_ae_tendsto` in
  `MathlibExt/Probability/ThreeSeriesTailProb.lean`.
  The convergence-transfer helpers and the canonical `truncatedRV`
  come from `MathlibExt/Probability/KolmogorovThreeSeries.lean`.
  The truncation properties are added to that canonical API.

## Relation to Mathlib

The variance ingredients (`variance_eq_sub`, `IndepFun.variance_sum`) are
Mathlib. Centered convergence and its square-integral-to-`L¹` bound reuse
the canonical `KolmogorovThreeSeries` API; the symmetrization argument,
the fourth-moment induction, and the assembly are new.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory MeasurableSpace
open scoped ENNReal NNReal

noncomputable section

namespace MathlibExt.Probability.ThreeSeriesNecessity

open ProbabilityTheory.KolmogorovThreeSeries

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The pair of the `n`-th coordinates of two independent copies. -/
def pairRV (Y : ℕ → Ω → ℝ) (n : ℕ) : Ω × Ω → ℝ × ℝ :=
  fun p => (Y n p.1, Y n p.2)

/-- The symmetrized variable `Z n (ω, ω') = Y n ω - Y n ω'`. -/
def symmRV (Y : ℕ → Ω → ℝ) (n : ℕ) : Ω × Ω → ℝ :=
  (fun p : ℝ × ℝ => p.1 - p.2) ∘ pairRV Y n

theorem measurable_symmRV {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) (n : ℕ) :
    Measurable (symmRV Y n) :=
  (measurable_fst.sub measurable_snd).comp
    (Measurable.prodMk ((hY n).comp measurable_fst) ((hY n).comp measurable_snd))

theorem iIndepFun_pairRV {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (hYindep : iIndepFun Y μ) : iIndepFun (pairRV Y) (μ.prod μ) := by
  classical
  let π : ℕ → Set (Set (Ω × Ω)) := fun n =>
    {s | ∃ B C : Set ℝ, MeasurableSet B ∧ MeasurableSet C ∧ s = pairRV Y n ⁻¹' (B ×ˢ C)}
  have hpi : ∀ n, IsPiSystem (π n) := by
    intro n s hs t ht _hne
    obtain ⟨B₁, C₁, hB₁, hC₁, rfl⟩ := hs
    obtain ⟨B₂, C₂, hB₂, hC₂, rfl⟩ := ht
    exact ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, by
      rw [← Set.preimage_inter, ← Set.prod_inter_prod]⟩
  have hgen : ∀ n, MeasurableSpace.comap (pairRV Y n) (inferInstance : MeasurableSpace (ℝ × ℝ)) =
      generateFrom (π n) := by
    intro n
    have hrect : (inferInstance : MeasurableSpace (ℝ × ℝ)) =
        generateFrom (Set.image2 (· ×ˢ ·) {s : Set ℝ | MeasurableSet s} {t : Set ℝ | MeasurableSet t}) :=
      generateFrom_prod.symm
    have h2 : MeasurableSpace.comap (pairRV Y n) (inferInstance : MeasurableSpace (ℝ × ℝ)) =
        MeasurableSpace.comap (pairRV Y n)
          (generateFrom (Set.image2 (· ×ˢ ·) {s : Set ℝ | MeasurableSet s} {t : Set ℝ | MeasurableSet t})) := by
      rw [hrect]
    rw [h2, MeasurableSpace.comap_generateFrom]
    congr 1
    ext s
    simp only [π, Set.mem_image, Set.mem_image2, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨B, hB, C, hC, rfl⟩, rfl⟩
      exact ⟨B, C, hB, hC, rfl⟩
    · rintro ⟨B, C, hB, hC, rfl⟩
      exact ⟨B ×ˢ C, ⟨B, hB, C, hC, rfl⟩, rfl⟩
  have hle : ∀ n, MeasurableSpace.comap (pairRV Y n) (inferInstance : MeasurableSpace (ℝ × ℝ))
      ≤ (inferInstance : MeasurableSpace (Ω × Ω)) := by
    intro n
    exact (measurable_iff_comap_le (f := pairRV Y n)
      (m₁ := (inferInstance : MeasurableSpace (Ω × Ω)))
      (m₂ := (inferInstance : MeasurableSpace (ℝ × ℝ)))).mp
      (Measurable.prodMk ((hY n).comp measurable_fst) ((hY n).comp measurable_snd))
  have hind : iIndepSets π (μ.prod μ) := by
    rw [iIndepSets_iff]
    intro s f hf
    have hchoose : ∀ i, ∃ B C : Set ℝ, MeasurableSet B ∧ MeasurableSet C ∧
        (i ∈ s → f i = pairRV Y i ⁻¹' (B ×ˢ C)) := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨B, C, hB, hC, hEq⟩ := hf i hi
        exact ⟨B, C, hB, hC, fun _ => hEq⟩
      · exact ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty, fun h => (hi h).elim⟩
    choose B C hB hC hfB using hchoose
    have hInter : (⋂ i ∈ s, f i) = (⋂ i ∈ s, Y i ⁻¹' B i) ×ˢ (⋂ i ∈ s, Y i ⁻¹' C i) := by
      ext ⟨a, b⟩
      simp only [Set.mem_iInter, Set.mem_prod, Set.mem_preimage]
      constructor
      · intro h
        constructor
        · intro i hi
          exact (Set.mem_prod.mp (hfB i hi ▸ h i hi)).1
        · intro i hi
          exact (Set.mem_prod.mp (hfB i hi ▸ h i hi)).2
      · rintro ⟨h1, h2⟩ i hi
        rw [hfB i hi]
        exact Set.mem_prod.mpr ⟨h1 i hi, h2 i hi⟩
    rw [hInter, Measure.prod_prod,
      hYindep.measure_inter_preimage_eq_mul s (fun i _ => hB i),
      hYindep.measure_inter_preimage_eq_mul s (fun i _ => hC i),
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hfB i hi]
    rw [show pairRV Y i ⁻¹' (B i ×ˢ C i) = (Y i ⁻¹' B i) ×ˢ (Y i ⁻¹' C i) from by
      ext p; exact Iff.rfl]
    rw [Measure.prod_prod]
  have hIndep : iIndep (fun n => MeasurableSpace.comap (pairRV Y n) (inferInstance : MeasurableSpace (ℝ × ℝ))) (μ.prod μ) :=
    iIndepSets.iIndep hle π hpi (fun n => hgen n) hind
  exact (iIndepFun_iff_iIndep _ _ _).mpr hIndep

theorem iIndepFun_symmRV {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (hYindep : iIndepFun Y μ) : iIndepFun (symmRV Y) (μ.prod μ) := by
  have h := iIndepFun_pairRV hY hYindep
  exact h.comp (fun _ p => p.1 - p.2) (fun _ => measurable_fst.sub measurable_snd)


/-- Paley–Zygmund lower bound for a real random variable: if `E[S²] ≥ v > 1/4`
and `E[S⁴] < ∞`, then `P(|S| > 1/2) ≥ (v - 1/4)² / E[S⁴]`. -/
private theorem paley_zygmund_measure_abs_gt_half {S : Ω → ℝ}
    (hSmeas : Measurable S)
    (hS4 : Integrable (fun ω => (S ω) ^ 4) μ)
    {v : ℝ} (hv : 1 / 4 < v) (hvS : v ≤ ∫ ω, (S ω) ^ 2 ∂μ) :
    (v - 1 / 4) ^ 2 ≤ (∫ ω, (S ω) ^ 4 ∂μ) * (μ {ω | (1:ℝ) / 2 < |S ω|}).toReal := by
  let m := ∫ ω, (S ω) ^ 2 ∂μ
  have hm : 0 < m := by
    dsimp [m]
    linarith [hv, hvS]
  have hZ2 : MemLp (fun ω => (S ω) ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hSmeas.pow_const 2).aestronglyMeasurable).mpr
      (hS4.congr (ae_of_all μ fun ω => by ring))
  have hθ0 : 0 ≤ (1 / 4 : ℝ) / m := div_nonneg (by norm_num) hm.le
  have hθ1 : (1 / 4 : ℝ) / m ≤ 1 := by
    apply (div_le_iff₀ hm).mpr
    simpa only [one_mul] using hv.le.trans hvS
  have hθm : ((1 / 4 : ℝ) / m) * m = 1 / 4 := div_mul_cancel₀ _ hm.ne'
  have hPZ := ProbabilityTheory.paley_zygmund (Z := fun ω => (S ω) ^ 2)
    (θ := (1 / 4 : ℝ) / m) (ae_of_all μ fun ω => sq_nonneg (S ω)) hZ2 hθ0 hθ1
  change (1 - (1 / 4 : ℝ) / m) ^ 2 * m ^ 2 ≤
    (∫ ω, ((S ω) ^ 2) ^ 2 ∂μ) *
      μ.real {ω | ((1 / 4 : ℝ) / m) * m < (S ω) ^ 2} at hPZ
  have hleft : (1 - (1 / 4 : ℝ) / m) ^ 2 * m ^ 2 = (m - 1 / 4) ^ 2 := by
    rw [← mul_pow, sub_mul, one_mul, hθm]
  have hfour : (∫ ω, ((S ω) ^ 2) ^ 2 ∂μ) = ∫ ω, (S ω) ^ 4 ∂μ :=
    integral_congr_ae (ae_of_all μ fun ω => by ring)
  have hevent : {ω | (1 / 4 : ℝ) < (S ω) ^ 2} =
      {ω | (1 / 2 : ℝ) < |S ω|} := by
    ext ω
    change (1 / 4 : ℝ) < (S ω) ^ 2 ↔ (1 / 2 : ℝ) < |S ω|
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sq_lt_sq,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [hleft, hθm, hfour, hevent] at hPZ
  have hmono : (v - 1 / 4) ^ 2 ≤ (m - 1 / 4) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hv.le) (sub_le_sub_right hvS _) 2
  exact hmono.trans hPZ



theorem integrable_of_measurable_abs_le {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable (max C 0) (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact (hC ω).trans (le_max_left _ _))

omit [IsProbabilityMeasure μ] in
/-- If `f` and `g` are independent, the expectation of a product of functions of
`f` and `g` factors. -/
theorem integral_mul_of_indep_comp {f g : Ω → ℝ} (h : IndepFun f g μ)
    {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hf : AEStronglyMeasurable (φ ∘ f) μ) (hg : AEStronglyMeasurable (ψ ∘ g) μ) :
    ∫ ω, φ (f ω) * ψ (g ω) ∂μ = (∫ ω, φ (f ω) ∂μ) * (∫ ω, ψ (g ω) ∂μ) := by
  have h' := (h.comp hφ hψ).integral_fun_mul_eq_mul_integral hf hg
  simpa only [Function.comp_apply] using h'

omit [IsProbabilityMeasure μ] in
private lemma integrable_pow_of_memLp_top [hμ : IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f ∞ μ) (p : ℕ) : Integrable (fun ω => f ω ^ p) μ := by
  induction p with
  | zero => simp
  | succ p ih =>
    simp only [pow_succ]
    exact ih.mul_of_top_left hf

/-- Fourth-moment induction for sums of independent centered bounded random
variables: `E[S⁴] ≤ 3 E[S²]² + B² E[S²]`, together with the variance-of-sum
identity and `E[S] = 0`. -/
theorem integral_pow_four_le {Z : ℕ → Ω → ℝ} (hZmeas : ∀ n, Measurable (Z n))
    (hZindep : iIndepFun Z μ) {B : ℝ} (hB : 0 ≤ B) (hZbdd : ∀ n ω, |Z n ω| ≤ B)
    (hZmean : ∀ n, ∫ ω, Z n ω ∂μ = 0) {m n : ℕ} (hmn : m ≤ n) :
    (∫ ω, (∑ k ∈ Finset.Ico m n, Z k ω) ^ 4 ∂μ ≤
      3 * (∫ ω, (∑ k ∈ Finset.Ico m n, Z k ω) ^ 2 ∂μ) ^ 2 +
        B ^ 2 * (∫ ω, (∑ k ∈ Finset.Ico m n, Z k ω) ^ 2 ∂μ)) ∧
    (∫ ω, (∑ k ∈ Finset.Ico m n, Z k ω) ^ 2 ∂μ =
      ∑ k ∈ Finset.Ico m n, ∫ ω, (Z k ω) ^ 2 ∂μ) ∧
    (∫ ω, (∑ k ∈ Finset.Ico m n, Z k ω) ∂μ = 0) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    simp
  | succ n hmn ih =>
    obtain ⟨h4, h2, h0⟩ := ih
    -- Notation for the partial sum up to `n` and the next increment.
    set S : Ω → ℝ := fun ω => ∑ k ∈ Finset.Ico m n, Z k ω with hSdef
    have hZmem (k : ℕ) : MemLp (Z k) ∞ μ :=
      MemLp.of_bound (hZmeas k).aestronglyMeasurable B (ae_of_all _ (hZbdd k))
    have hSmem : MemLp S ∞ μ := memLp_finsetSum _ (fun k _ => hZmem k)
    have hInd : IndepFun S (Z n) μ := by
      have h := hZindep.indepFun_finsetSum_of_notMem (s := Finset.Ico m n) (i := n) hZmeas
        (by simp [Finset.mem_Ico])
      have hfun : (∑ j ∈ Finset.Ico m n, Z j) = (fun ω => ∑ k ∈ Finset.Ico m n, Z k ω) := by
        funext ω; exact Finset.sum_apply _ _ _
      rw [hfun, ← hSdef] at h
      exact h
    -- Independence gives both integrability and factorization of every mixed moment.
    have hMixed (a b : ℕ) : Integrable (fun ω => S ω ^ a * Z n ω ^ b) μ ∧
        (∫ ω, S ω ^ a * Z n ω ^ b ∂μ) =
          (∫ ω, S ω ^ a ∂μ) * (∫ ω, Z n ω ^ b ∂μ) := by
      have hi : IndepFun (fun ω => S ω ^ a) (fun ω => Z n ω ^ b) μ :=
        hInd.comp (measurable_id'.pow_const a) (measurable_id'.pow_const b)
      have hSa := integrable_pow_of_memLp_top hSmem a
      have hZb := integrable_pow_of_memLp_top (hZmem n) b
      exact ⟨hi.integrable_mul hSa hZb,
        hi.integral_fun_mul_eq_mul_integral hSa.aestronglyMeasurable hZb.aestronglyMeasurable⟩
    obtain ⟨hIntSZ, hSZ⟩ := hMixed 1 1
    obtain ⟨hIntS3Z, hS3Z⟩ := hMixed 3 1
    obtain ⟨hIntS2Z2, hS2Z2⟩ := hMixed 2 2
    obtain ⟨hIntSZ3, hSZ3⟩ := hMixed 1 3
    change ∫ ω, S ω ∂μ = 0 at h0
    simp only [pow_one] at hIntSZ hIntS3Z hIntSZ3
    simp only [pow_one, h0, hZmean n, zero_mul, mul_zero] at hSZ hS3Z hSZ3
    have hIntS := hSmem.integrable le_top
    have hIntZ := (hZmem n).integrable le_top
    have hIntS2 := integrable_pow_of_memLp_top hSmem 2
    have hIntZ2 := integrable_pow_of_memLp_top (hZmem n) 2
    have hIntS4 := integrable_pow_of_memLp_top hSmem 4
    have hIntZ4 := integrable_pow_of_memLp_top (hZmem n) 4
    have hZ4le : ∫ ω, (Z n ω) ^ 4 ∂μ ≤ B ^ 2 * (∫ ω, (Z n ω) ^ 2 ∂μ) := by
      rw [← integral_const_mul]
      apply integral_mono hIntZ4 (hIntZ2.const_mul _)
      intro ω
      have hsq : Z n ω ^ 2 ≤ B ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg hB]
        exact hZbdd n ω
      calc Z n ω ^ 4 = Z n ω ^ 2 * Z n ω ^ 2 := by ring
        _ ≤ B ^ 2 * Z n ω ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    -- Integral of the expanded fourth power.
    have hsum : ∫ ω, (S ω + Z n ω) ^ 4 ∂μ =
        (∫ ω, (S ω) ^ 4 ∂μ) + 4 * (∫ ω, (S ω) ^ 3 * Z n ω ∂μ) +
          6 * (∫ ω, (S ω) ^ 2 * (Z n ω) ^ 2 ∂μ) +
          4 * (∫ ω, S ω * (Z n ω) ^ 3 ∂μ) + (∫ ω, (Z n ω) ^ 4 ∂μ) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun ω => (by ring :
        (S ω + Z n ω) ^ 4 = (S ω) ^ 4 + 4 * ((S ω) ^ 3 * Z n ω) +
          6 * ((S ω) ^ 2 * (Z n ω) ^ 2) + 4 * (S ω * (Z n ω) ^ 3) + (Z n ω) ^ 4))]
      have hA : Integrable (fun ω => (S ω) ^ 4 + 4 * ((S ω) ^ 3 * Z n ω)) μ :=
        hIntS4.add (hIntS3Z.const_mul 4)
      have hB' : Integrable (fun ω => (S ω) ^ 4 + 4 * ((S ω) ^ 3 * Z n ω) +
          6 * ((S ω) ^ 2 * (Z n ω) ^ 2)) μ :=
        hA.add (hIntS2Z2.const_mul 6)
      have hC : Integrable (fun ω => (S ω) ^ 4 + 4 * ((S ω) ^ 3 * Z n ω) +
          6 * ((S ω) ^ 2 * (Z n ω) ^ 2) + 4 * (S ω * (Z n ω) ^ 3)) μ :=
        hB'.add (hIntSZ3.const_mul 4)
      rw [integral_add hC hIntZ4, integral_add hB' (hIntSZ3.const_mul 4),
        integral_add hA (hIntS2Z2.const_mul 6), integral_add hIntS4 (hIntS3Z.const_mul 4)]
      simp only [integral_const_mul]
    -- Second moment of the step.
    have h2step : ∫ ω, (S ω + Z n ω) ^ 2 ∂μ =
        (∫ ω, (S ω) ^ 2 ∂μ) + (∫ ω, (Z n ω) ^ 2 ∂μ) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun ω => (by ring :
        (S ω + Z n ω) ^ 2 = (S ω) ^ 2 + 2 * (S ω * Z n ω) + (Z n ω) ^ 2))]
      have hA2 : Integrable (fun ω => (S ω) ^ 2 + 2 * (S ω * Z n ω)) μ :=
        hIntS2.add (hIntSZ.const_mul 2)
      rw [integral_add hA2 hIntZ2, integral_add hIntS2 (hIntSZ.const_mul 2),
        integral_const_mul, hSZ]
      simp
    -- First moment of the step.
    have h0step : ∫ ω, (S ω + Z n ω) ∂μ = 0 := by
      rw [integral_add hIntS hIntZ, h0, hZmean n, add_zero]
    -- Assemble.
    have hsucc (ω : Ω) : ∑ k ∈ Finset.Ico m (n + 1), Z k ω = S ω + Z n ω :=
      Finset.sum_Ico_succ_top hmn _
    simp only [hsucc]
    refine ⟨?_, ?_, h0step⟩
    · rw [hsum, hS3Z, hSZ3, hS2Z2, h2step]
      have hv : 0 ≤ ∫ ω, (S ω) ^ 2 ∂μ :=
        integral_nonneg fun ω => sq_nonneg _
      have hw : 0 ≤ ∫ ω, (Z n ω) ^ 2 ∂μ :=
        integral_nonneg fun ω => sq_nonneg _
      nlinarith [h4, hZ4le, sq_nonneg (∫ ω, (Z n ω) ^ 2 ∂μ), hv, hw, hB]
    · rw [h2step, h2, Finset.sum_Ico_succ_top hmn]



/-- Interval selection: if the partial sums of a nonnegative sequence with
steps bounded by `D` are unbounded, then past any `m` there is an interval
`[m, n)` whose sum lies in `[1, 1 + D]`. -/
private theorem exists_Ico_sum_mem_Icc {w : ℕ → ℝ} {D : ℝ} (hw : ∀ n, 0 ≤ w n)
    (hwD : ∀ n, w n ≤ D)
    (hunbdd : ∀ C : ℝ, ∃ n, C < ∑ k ∈ Finset.range n, w k) (m : ℕ) :
    ∃ n, m ≤ n ∧ 1 ≤ ∑ k ∈ Finset.Ico m n, w k ∧ ∑ k ∈ Finset.Ico m n, w k ≤ 1 + D := by
  classical
  obtain ⟨N, hN⟩ := hunbdd ((∑ k ∈ Finset.range m, w k) + 1)
  have hNm : m ≤ N := by
    by_contra h
    push Not at h
    have hle : ∑ k ∈ Finset.range N, w k ≤ ∑ k ∈ Finset.range m, w k :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
        rw [Finset.mem_range] at hk ⊢; omega) (fun k _ _ => hw k)
    linarith
  have hex : ∃ j, (∑ k ∈ Finset.range m, w k) + 1 ≤ ∑ k ∈ Finset.range (m + j), w k := by
    refine ⟨N - m, ?_⟩
    have hmn : m + (N - m) = N := by omega
    rw [hmn]
    exact hN.le
  set j := Nat.find hex with hjdef
  have hspec : (∑ k ∈ Finset.range m, w k) + 1 ≤ ∑ k ∈ Finset.range (m + j), w k :=
    Nat.find_spec hex
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h] at hspec
      simp only [Nat.add_zero] at hspec
      linarith
    · exact h
  have hmin : ∑ k ∈ Finset.range (m + (j - 1)), w k < (∑ k ∈ Finset.range m, w k) + 1 := by
    have h := Nat.find_min hex (show j - 1 < j from by omega)
    push Not at h
    exact h
  have hsucc : ∑ k ∈ Finset.range (m + j), w k =
      ∑ k ∈ Finset.range (m + (j - 1)), w k + w (m + (j - 1)) := by
    have hmj : m + j = (m + (j - 1)) + 1 := by omega
    rw [hmj, Finset.sum_range_succ]
  refine ⟨m + j, Nat.le_add_right _ _, ?_⟩
  rw [Finset.sum_Ico_eq_sub w (Nat.le_add_right m j)]
  constructor
  · linarith [hspec]
  · rw [hsucc]
    have hwle := hwD (m + (j - 1))
    linarith

/-- **Three-series necessity, second half of the variance step.** For a
uniformly bounded independent sequence whose partial sums converge almost
surely, the variances are summable. Proved by symmetrization: the
symmetrized sums are centered, so Paley–Zygmund gives a uniform lower
bound on block-tail probabilities, contradicting convergence in
measure unless the variances are summable. -/
theorem summable_variance_of_bounded_ae_tendsto {Y : ℕ → Ω → ℝ}
    (hYmeas : ∀ n, Measurable (Y n)) (hYindep : iIndepFun Y μ)
    {A : ℝ} (hA : 0 < A) (hYbdd : ∀ n ω, |Y n ω| ≤ A)
    (hYtend : ∃ S : Ω → ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n =>
      (Finset.range n).sum (fun i => Y i ω)) atTop (nhds (S ω))) :
    Summable (fun n => variance (Y n) μ) := by
  classical
  -- Symmetrized sequence on the product space.
  have hZmeas : ∀ n, Measurable (symmRV Y n) := fun n => measurable_symmRV hYmeas n
  have hZindep : iIndepFun (symmRV Y) (μ.prod μ) := iIndepFun_symmRV hYmeas hYindep
  have hZbdd : ∀ n p, |symmRV Y n p| ≤ 2 * A := by
    intro n p
    show |Y n p.1 - Y n p.2| ≤ 2 * A
    calc |Y n p.1 - Y n p.2| ≤ |Y n p.1| + |Y n p.2| := abs_sub _ _
      _ ≤ A + A := add_le_add (hYbdd n p.1) (hYbdd n p.2)
      _ = 2 * A := by ring
  have hYmem (n : ℕ) : MemLp (Y n) 2 μ :=
    MemLp.of_bound (hYmeas n).aestronglyMeasurable A (ae_of_all _ (hYbdd n))
  have hZmean : ∀ n, ∫ p, symmRV Y n p ∂(μ.prod μ) = 0 := by
    intro n
    have hi := (hYmem n).integrable (by norm_num)
    change ∫ p, (Y n p.1 - Y n p.2) ∂(μ.prod μ) = 0
    rw [integral_sub (hi.comp_fst μ) (hi.comp_snd μ), integral_fun_fst, integral_fun_snd,
      sub_self]
  -- Lift almost sure convergence along both projections, then take the difference.
  obtain ⟨S, hS⟩ := hYtend
  let T : ℕ → Ω × Ω → ℝ := fun n p => ∑ i ∈ Finset.range n, symmRV Y i p
  let L : Ω × Ω → ℝ := fun p => S p.1 - S p.2
  have hZinM : TendstoInMeasure (μ.prod μ) T atTop L := by
    apply tendstoInMeasure_of_tendsto_ae
    · exact fun n => (Finset.measurable_sum _ (fun i _ => hZmeas i)).aestronglyMeasurable
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hS,
      measurePreserving_snd.quasiMeasurePreserving.ae hS] with p hp hq
    refine (hp.sub hq).congr fun n => ?_
    exact (Finset.sum_sub_distrib (s := Finset.range n) (f := fun i => Y i p.1)
      (g := fun i => Y i p.2)).symm
  have hZinM14 := tendstoInMeasure_iff_dist.mp hZinM (1 / 4) (by norm_num)
  -- Variance of the symmetrized variables: `Var(Z n) = 2 Var(Y n)`.
  have hVarZ : ∀ n, variance (symmRV Y n) (μ.prod μ) = 2 * variance (Y n) μ := by
    intro n
    change variance (fun p => Y n p.1 - Y n p.2) (μ.prod μ) = _
    simpa only [Pi.neg_apply, sub_eq_add_neg, variance_neg, two_mul] using
      variance_add_prod (hYmem n) (hYmem n).neg
  -- Individual variances are bounded by `A ^ 2`.
  have hVarY : ∀ n, variance (Y n) μ ≤ A ^ 2 := by
    intro n
    have hRange : ∀ᵐ ω ∂μ, Y n ω ∈ Set.Icc (-A) A :=
      ae_of_all _ fun ω => abs_le.mp (hYbdd n ω)
    simpa only [show (A - -A) / 2 = A by ring] using
      variance_le_sq_of_bounded hRange (hYmeas n).aemeasurable
  -- Suppose the variances are not summable, and derive a contradiction.
  by_contra hnsum
  have hunbdd : ∀ C : ℝ, ∃ n, C < ∑ k ∈ Finset.range n, variance (symmRV Y k) (μ.prod μ) := by
    intro C
    by_contra hle
    push Not at hle
    have hSumbdd : ∀ n, ∑ k ∈ Finset.range n, variance (Y k) μ ≤ C / 2 := by
      intro n
      have h := hle n
      rw [Finset.sum_congr rfl (fun k _ => hVarZ k), ← Finset.mul_sum] at h
      linarith
    exact hnsum (summable_of_sum_range_le (fun n => variance_nonneg _ _) hSumbdd)
  -- Paley–Zygmund constants: block variance in `[1, 1 + D]`, `D = 2 A ^ 2`.
  set D : ℝ := 2 * A ^ 2 with hDdef
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  have hVarZbdd : ∀ n, variance (symmRV Y n) (μ.prod μ) ≤ D := by
    intro n
    rw [hVarZ n, hDdef]
    have := hVarY n
    linarith
  have hK : (0:ℝ) < 3 * (1 + D) ^ 2 + (2 * A) ^ 2 * (1 + D) := by
    have h1 : (1:ℝ) ≤ (1 + D) ^ 2 := by
      calc (1:ℝ) = (1:ℝ) ^ 2 := by norm_num
        _ ≤ (1 + D) ^ 2 := by
          apply pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h2 : (0:ℝ) ≤ (2 * A) ^ 2 * (1 + D) := by
      apply mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  set K : ℝ := 3 * (1 + D) ^ 2 + (2 * A) ^ 2 * (1 + D) with hKdef
  have hKpos : 0 < K := hK
  set c : ℝ := (9 / 16) / K with hcdef
  have hcpos : 0 < c := div_pos (by norm_num) hKpos
  -- Convergence in measure gives the threshold `N`.
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hZinM14
    (ENNReal.ofReal (c / 4)) (ENNReal.ofReal_pos.mpr (div_pos hcpos (by norm_num)))
  -- An interval `[N, n)` with block variance in `[1, 1 + D]`.
  obtain ⟨n, hNn, h1, h2⟩ := exists_Ico_sum_mem_Icc (fun n => variance_nonneg _ _)
    hVarZbdd hunbdd N
  -- The block sum and its second and fourth moments.
  set Sblk : Ω × Ω → ℝ := fun p => ∑ k ∈ Finset.Ico N n, symmRV Y k p with hSblkdef
  have hSmeas : Measurable Sblk :=
    Finset.measurable_sum _ (fun k _ => hZmeas k)
  have hZmem (k : ℕ) : MemLp (symmRV Y k) ∞ (μ.prod μ) :=
    MemLp.of_bound (hZmeas k).aestronglyMeasurable (2 * A) (ae_of_all _ (hZbdd k))
  have hMom := integral_pow_four_le (Z := symmRV Y) (μ := μ.prod μ) (B := 2 * A)
    hZmeas hZindep (by linarith : (0:ℝ) ≤ 2 * A) hZbdd hZmean hNn
  -- `∫ Sblk ^ 2 = ∑_{Ico} Var(Z)`, hence in `[1, 1 + D]`.
  have hVarBlock : ∫ p, (Sblk p) ^ 2 ∂(μ.prod μ) =
      ∑ k ∈ Finset.Ico N n, variance (symmRV Y k) (μ.prod μ) := by
    show ∫ p, (∑ k ∈ Finset.Ico N n, symmRV Y k p) ^ 2 ∂(μ.prod μ) = _
    rw [hMom.2.1]
    apply Finset.sum_congr rfl
    intro k _
    have hMemZ : MemLp (symmRV Y k) 2 (μ.prod μ) := (hZmem k).mono_exponent le_top
    rw [variance_eq_sub hMemZ, hZmean k]
    simp
  have hv1 : (1:ℝ) ≤ ∫ p, (Sblk p) ^ 2 ∂(μ.prod μ) := by rw [hVarBlock]; exact h1
  have hv2 : ∫ p, (Sblk p) ^ 2 ∂(μ.prod μ) ≤ 1 + D := by rw [hVarBlock]; exact h2
  -- The fourth moment bound.
  have hSInt4 : Integrable (fun p => (Sblk p) ^ 4) (μ.prod μ) :=
    integrable_pow_of_memLp_top (memLp_finsetSum _ (fun k _ => hZmem k)) 4
  have hE4 : ∫ p, (Sblk p) ^ 4 ∂(μ.prod μ) ≤
      3 * (∫ p, (Sblk p) ^ 2 ∂(μ.prod μ)) ^ 2 +
      (2 * A) ^ 2 * (∫ p, (Sblk p) ^ 2 ∂(μ.prod μ)) := hMom.1
  -- Paley–Zygmund: `(v - 1/4) ^ 2 ≤ E[Sblk ^ 4] * P(|Sblk| > 1/2)`.
  have hPZ := paley_zygmund_measure_abs_gt_half (μ := μ.prod μ) (S := Sblk) hSmeas hSInt4
    (v := ∫ p, (Sblk p) ^ 2 ∂(μ.prod μ)) (by linarith) le_rfl
  -- Hence `(ν {1/2 < |Sblk|}).toReal ≥ c`.
  have hPc : ENNReal.ofReal c ≤ (μ.prod μ) {p | (1:ℝ)/2 < |Sblk p|} := by
    have hstep : (9 / 16 : ℝ) ≤ K *
        ((μ.prod μ) {p | (1:ℝ)/2 < |Sblk p|}).toReal := by
      have h914 : (9 / 16 : ℝ) ≤ (∫ p, (Sblk p) ^ 2 ∂(μ.prod μ) - 1 / 4) ^ 2 := by
        have h34 : (0:ℝ) ≤ ∫ p, (Sblk p) ^ 2 ∂(μ.prod μ) - 1 / 4 := by linarith
        calc (9 / 16 : ℝ) = (3 / 4) ^ 2 := by norm_num
          _ ≤ (∫ p, (Sblk p) ^ 2 ∂(μ.prod μ) - 1 / 4) ^ 2 := by
            apply pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have hE4b : ∫ p, (Sblk p) ^ 4 ∂(μ.prod μ) ≤ K := by
        rw [hKdef]
        have hv0 : (0:ℝ) ≤ ∫ p, (Sblk p) ^ 2 ∂(μ.prod μ) := by linarith
        have h3 : 3 * (∫ p, (Sblk p) ^ 2 ∂(μ.prod μ)) ^ 2 ≤ 3 * (1 + D) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
          apply pow_le_pow_left₀ hv0 hv2 2
        have hB : (2 * A) ^ 2 * (∫ p, (Sblk p) ^ 2 ∂(μ.prod μ)) ≤ (2 * A) ^ 2 * (1 + D) :=
          mul_le_mul_of_nonneg_left hv2 (sq_nonneg _)
        linarith [hE4, h3, hB]
      calc (9 / 16 : ℝ) ≤ (∫ p, (Sblk p) ^ 2 ∂(μ.prod μ) - 1 / 4) ^ 2 := h914
        _ ≤ (∫ p, (Sblk p) ^ 4 ∂(μ.prod μ)) *
            ((μ.prod μ) {p | (1:ℝ)/2 < |Sblk p|}).toReal := hPZ
        _ ≤ K * ((μ.prod μ) {p | (1:ℝ)/2 < |Sblk p|}).toReal :=
          mul_le_mul_of_nonneg_right hE4b ENNReal.toReal_nonneg
    have hstep2 : c ≤ ((μ.prod μ) {p | (1:ℝ)/2 < |Sblk p|}).toReal := by
      rw [hcdef]
      rw [div_le_iff₀ hKpos]
      rw [mul_comm]
      exact hstep
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hstep2
  -- A large block forces one of the two partial sums to be far from the limit.
  let bad (k : ℕ) := {p | (1 : ℝ) / 4 ≤ dist (T k p) (L p)}
  have hsub : {p | (1 : ℝ) / 2 < |Sblk p|} ⊆ bad n ∪ bad N := by
    intro p hp
    have hdiff : Sblk p = T n p - T N p := Finset.sum_Ico_eq_sub _ hNn
    change (1 : ℝ) / 2 < |Sblk p| at hp
    rw [hdiff, ← Real.dist_eq] at hp
    change (1 : ℝ) / 4 ≤ dist (T n p) (L p) ∨ (1 : ℝ) / 4 ≤ dist (T N p) (L p)
    by_contra! h
    linarith [dist_triangle_right (T n p) (T N p) (L p), h.1, h.2]
  apply (not_lt_of_ge hPc)
  calc
    _ ≤ (μ.prod μ) (bad n) + (μ.prod μ) (bad N) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (c / 4) + ENNReal.ofReal (c / 4) := add_le_add (hN n hNn) (hN N le_rfl)
    _ < ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff hcpos]
      linarith

/-- **Mean step of three-series necessity.** For a uniformly bounded
independent sequence with summable variances whose partial sums converge
almost surely, the partial sums of the means converge (to some limit).
Proved by centering and applying the canonical centered-sum convergence
theorem with an `L¹` bound from the total variance. The mean partial sums
are the difference of the two convergent series at a single sample point. -/
theorem tendsto_sum_integral_of_bounded_ae_tendsto {Y : ℕ → Ω → ℝ}
    (hYmeas : ∀ n, Measurable (Y n)) (hYindep : iIndepFun Y μ)
    {A : ℝ} (hYbdd : ∀ n ω, |Y n ω| ≤ A)
    (hVar : Summable (fun n => variance (Y n) μ))
    (hYtend : ∃ S : Ω → ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n =>
      (Finset.range n).sum (fun i => Y i ω)) atTop (nhds (S ω))) :
    ∃ L : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, ∫ ω, Y k ω ∂μ) atTop (nhds L) := by
  classical
  have hYmem (n : ℕ) : MemLp (Y n) 2 μ :=
    MemLp.of_bound (hYmeas n).aestronglyMeasurable A (ae_of_all _ (hYbdd n))
  have hYint : ∀ n, Integrable (Y n) μ := fun n => (hYmem n).integrable (by norm_num)
  -- Means, centered variables, and centered partial sums.
  set m : ℕ → ℝ := fun n => ∫ ω, Y n ω ∂μ with hmdef
  set C : ℕ → Ω → ℝ := fun n ω => Y n ω - m n with hCdef
  set f : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Finset.range (n + 1), C k ω with hfdef
  -- Bridge between the pointwise lambda and the Pi-sum form.
  have hPi : ∀ n, f n = ∑ k ∈ Finset.range (n + 1), C k := fun n =>
    funext fun ω => (Finset.sum_apply _ _ _).symm
  have hCmeas : ∀ n, Measurable (C n) := fun n => (hYmeas n).sub measurable_const
  have hCindep : iIndepFun C μ := by
    have h := hYindep.comp (fun n (y : ℝ) => y - m n)
      (fun _ => measurable_id'.sub measurable_const)
    exact h
  have hCint : ∀ n, Integrable (C n) μ := fun n =>
    (hYint n).sub (integrable_const (m n))
  have hCmean : ∀ n, ∫ ω, C n ω ∂μ = 0 := by
    intro n
    have h1 : ∫ ω, C n ω ∂μ = ∫ ω, Y n ω ∂μ - m n := by
      show ∫ ω, (Y n ω - m n) ∂μ = ∫ ω, Y n ω ∂μ - m n
      rw [integral_sub (hYint n) (integrable_const (m n))]
      simp [integral_const, Measure.real]
    rw [h1]
    exact sub_self _
  have hCmemLp : ∀ k, MemLp (C k) 2 μ := fun k => (hYmem k).sub (memLp_const (m k))
  have hfMemLp : ∀ n, MemLp (f n) 2 μ := fun n =>
    memLp_finsetSum _ (fun k _ => hCmemLp k)
  -- The centered sums are `L¹`-bounded by the square root of the total variance.
  have hEfn : ∀ n, ∫ ω, f n ω ∂μ = 0 := by
    intro n
    show ∫ ω, (∑ k ∈ Finset.range (n + 1), C k ω) ∂μ = 0
    rw [integral_finsetSum _ (fun k _ => hCint k)]
    exact Finset.sum_eq_zero (fun k _ => hCmean k)
  have hVarC : ∀ k, variance (C k) μ = variance (Y k) μ := by
    intro k
    show variance (fun ω => Y k ω - m k) μ = variance (Y k) μ
    exact variance_sub_const (hYmeas k).aestronglyMeasurable (m k)
  have hVarSum : ∀ n, variance (f n) μ =
      ∑ k ∈ Finset.range (n + 1), variance (C k) μ := by
    intro n
    rw [hPi n]
    exact IndepFun.variance_sum (fun k _ => hCmemLp k)
      (fun _ _ _ _ hij => hCindep.indepFun hij)
  have hVarfn : ∀ n, ∫ ω, (f n ω) ^ 2 ∂μ =
      ∑ k ∈ Finset.range (n + 1), variance (Y k) μ := by
    intro n
    have hI : ∫ ω, (f n ω) ^ 2 ∂μ = variance (f n) μ := by
      rw [variance_eq_sub (hfMemLp n), hEfn n]
      simp [Pi.pow_apply]
    rw [hI, hVarSum n]
    exact Finset.sum_congr rfl (fun k _ => hVarC k)
  have hV : ∀ n, ∫ ω, ‖f n ω‖ ^ (2 : ℝ) ∂μ ≤
      ∑' k, variance (Y k) μ := by
    intro n
    have hEq : ∫ ω, ‖f n ω‖ ^ (2 : ℝ) ∂μ = ∫ ω, (f n ω) ^ 2 ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun ω => ?_)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
        sq_abs]
    rw [hEq, hVarfn n]
    exact hVar.sum_le_tsum _ (fun i _ => variance_nonneg _ _)
  have hBdd : ∀ n, eLpNorm (f n) 1 μ ≤
      ENNReal.ofReal (Real.sqrt (∑' k, variance (Y k) μ)) := by
    intro n
    exact ProbabilityTheory.eLpNorm_one_le_sqrt_integral_sq (hfMemLp n) (hV n)
  have hCenteredAe : ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n => f n ω) atTop (𝓝 c) :=
    ProbabilityTheory.ae_tendsto_sum_of_indep_centered_L1bdd
      (fun n => (hCmeas n).stronglyMeasurable) hCindep hCmean hCint
      (R := ⟨Real.sqrt (∑' k, variance (Y k) μ), Real.sqrt_nonneg _⟩)
      (fun n => by
        have h := hBdd n
        rwa [ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _)] at h)
  -- Extract a single sample point where both the centered sums and the
  -- original sums converge.
  obtain ⟨S, hS⟩ := hYtend
  have hboth : ∀ᵐ ω ∂μ, (∃ c, Tendsto (fun n => f n ω) atTop (𝓝 c)) ∧
      Tendsto (fun n => ∑ i ∈ Finset.range n, Y i ω) atTop (nhds (S ω)) :=
    (hCenteredAe.and hS)
  obtain ⟨ω₀, hω₀⟩ := hboth.exists
  obtain ⟨c, hc⟩ := hω₀.1
  -- The mean partial sums over `range (n + 1)` converge; shift back by one.
  have hM : ∀ n, (∑ k ∈ Finset.range (n + 1), m k) =
      (∑ i ∈ Finset.range (n + 1), Y i ω₀) - f n ω₀ := by
    intro n
    have hfn : f n ω₀ = ∑ k ∈ Finset.range (n + 1), (Y k ω₀ - m k) := by
      show (∑ k ∈ Finset.range (n + 1), C k ω₀) = _
      apply Finset.sum_congr rfl
      intro k _
      rfl
    rw [hfn, Finset.sum_sub_distrib, eq_sub_iff_add_eq, add_sub_cancel]
  have hM' : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), m k) atTop (nhds (S ω₀ - c)) := by
    have hYshift : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), Y i ω₀) atTop (nhds (S ω₀)) :=
      (tendsto_add_atTop_iff_nat 1).mpr hω₀.2
    exact (hYshift.sub hc).congr (fun n => (hM n).symm)
  have hMfin : Tendsto (fun n => ∑ k ∈ Finset.range n, m k) atTop (nhds (S ω₀ - c)) :=
    (tendsto_add_atTop_iff_nat 1).mp hM'
  exact ⟨S ω₀ - c, hMfin⟩

omit [IsProbabilityMeasure μ] in
/-- **Kolmogorov three-series necessity, series (2)–(3).** If the partial
sums of an independent sequence `Xₙ` converge almost surely, then for
every `A > 0` the truncations `Yₙ = Xₙ · 1_{|Xₙ| ≤ A}` have convergent
mean partial sums and summable variances. The mean series is stated
through its partial sums rather than as `Summable` of the means
(`summable_mean_necessity_false` gives a sequence whose truncated means are
not `Summable`). Series (1) uses the public theorem from
`ThreeSeriesTailProb`. -/
theorem three_series_necessity_mean_variance {X : ℕ → Ω → ℝ}
    (hXmeas : ∀ n, Measurable (X n)) (hXindep : iIndepFun X μ)
    {A : ℝ} (hA : 0 < A)
    (hXtend : ∃ S : Ω → ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n =>
      (Finset.range n).sum (fun i => X i ω)) atTop (nhds (S ω))) :
    (∃ L : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n,
      ∫ ω, truncatedRV X A k ω ∂μ) atTop (nhds L)) ∧
    Summable (fun n => variance (truncatedRV X A n) μ) := by
  -- Independence makes `μ` a probability measure.
  have : IsProbabilityMeasure μ := hXindep.isProbabilityMeasure
  have h1 := ProbabilityTheory.summable_tail_prob_of_ae_tendsto hXmeas hXindep hA hXtend
  have hEv :=
    ProbabilityTheory.KolmogorovThreeSeries.ae_eventually_truncation_eq (X := X) (A := A) h1
  have hYtend :=
    ProbabilityTheory.KolmogorovThreeSeries.ae_tendsto_of_ae_eventually_eq_and_ae_tendsto hEv hXtend
  have hYmeas := measurable_truncatedRV hXmeas A
  have hYindep := iIndepFun_truncatedRV hXindep A
  have hYbdd : ∀ n ω, |truncatedRV X A n ω| ≤ A := fun n ω =>
    abs_truncatedRV_le hA.le n ω
  have hVar := summable_variance_of_bounded_ae_tendsto hYmeas hYindep hA hYbdd hYtend
  exact ⟨tendsto_sum_integral_of_bounded_ae_tendsto hYmeas hYindep hYbdd hVar hYtend, hVar⟩

/-- **Convergent series whose truncated means are not absolutely summable.**
There are a sequence `X : ℕ → Unit → ℝ` and a real `A > 0` such that each
`X n` is measurable, the `X n` are independent under `Measure.dirac ()`, the
partial sums of `X` and those of its truncations `truncatedRV X A` converge
almost surely, and the means `∫ truncatedRV X A n` are not `Summable`.
The proof uses the deterministic sequence `X k ω = (-1)^k / (k + 1)` on the
one-point probability space `(Unit, dirac ())` with `A = 1`: it is constant
(hence measurable and independent), agrees with its truncations and has all
variances `0`, while its means `(-1)^k / (k + 1)` are not `Summable`, since
`Summable.abs` would force summability of the harmonic series. This is why
`three_series_necessity_mean_variance` above states convergence of the mean
partial sums rather than `Summable` of the means; its hypothesis is the
convergence of the original partial sums. -/
theorem summable_mean_necessity_false :
    ∃ (X : ℕ → Unit → ℝ) (A : ℝ), 0 < A ∧
      (∀ n, Measurable (X n)) ∧ iIndepFun X (Measure.dirac ()) ∧
      (∃ S : Unit → ℝ, ∀ᵐ ω ∂(Measure.dirac ()),
        Tendsto (fun n => (Finset.range n).sum (fun i => X i ω))
          atTop (nhds (S ω))) ∧
      (∃ S : Unit → ℝ, ∀ᵐ ω ∂(Measure.dirac ()),
        Tendsto (fun n => (Finset.range n).sum (fun i => truncatedRV X A i ω))
          atTop (nhds (S ω))) ∧
      ¬ Summable (fun n => ∫ ω, truncatedRV X A n ω ∂(Measure.dirac ())) := by
  classical
  let X : ℕ → Unit → ℝ := fun n _ => (-1 : ℝ) ^ n / (n + 1 : ℝ)
  have hAbs (n : ℕ) (ω : Unit) : |X n ω| = 1 / (n + 1 : ℝ) := by
    dsimp only [X]
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hTrunc : truncatedRV X 1 = X := by
    funext n ω
    apply truncatedRV_eq_of_abs_le (n := n) (ω := ω)
    rw [hAbs n ω]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)
  -- One limit works for both series, since truncation fixes every term.
  obtain ⟨l, hl⟩ := Antitone.tendsto_alternating_series_of_tendsto_zero
    (f := fun k : ℕ => 1 / (k + 1 : ℝ)) (by
      intro a b hab
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1))
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hConv : ∃ S : Unit → ℝ, ∀ᵐ ω ∂(Measure.dirac ()),
      Tendsto (fun n => ∑ i ∈ Finset.range n, X i ω) atTop (𝓝 (S ω)) := by
    refine ⟨fun _ => l, ae_of_all _ fun ω => ?_⟩
    exact hl.congr (fun n => Finset.sum_congr rfl (fun i _ => mul_one_div _ _))
  refine ⟨X, 1, one_pos, fun _ => measurable_const, ?_, hConv, ?_⟩
  · -- Under a point mass, an intersection has measure one iff every factor does.
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, Set.mem_iInter,
      Set.mem_preimage, Finset.prod_boole]
  rw [hTrunc]
  refine ⟨hConv, ?_⟩
  simp only [integral_dirac]
  intro h
  have h2 : Summable (fun k : ℕ => 1 / (k + 1 : ℝ)) := h.abs.congr (fun k => hAbs k ())
  have h3 : Summable (fun k : ℕ => 1 / (k : ℝ)) := by
    have hh := (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ)) (k := 1)).mp
    simp only [Nat.cast_add, Nat.cast_one] at hh
    exact hh h2
  exact Real.not_summable_one_div_natCast h3

end MathlibExt.Probability.ThreeSeriesNecessity

end
