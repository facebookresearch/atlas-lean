/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StemCellDivision.Lineage
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Stem-cell division with general fate probabilities

This file proves `stem_cell_division_model_general_rates` for the model of
`Domains.Biology.Dynamics.StemCellDivision.Model`. Stem cells have independent lifetimes of law
`Exp(lam)`, and each division leaves two, one or no stem daughters with probabilities `rPlus`,
`1 - rPlus - rMinus` and `rMinus`, independently of everything else. For `N₀` founders:

* at each time `t ≥ 0` the stem count has the law `p(N₀ → ·, t)` of the linear birth–death
  process with birth rate `rPlus * lam` and death rate `rMinus * lam` per cell, the `N₀`-fold
  convolution of Kendall's law;
* given the count history up to `s ≥ 0`, the count at `s + t` has almost surely the law
  `p(N s → ·, t)` from the current count `N s`;
* the transition probabilities have at `t = 0` the derivatives of the generator with birth rate
  `rPlus * lam * n` and death rate `rMinus * lam * n`;
* the count is integrable with mean `N₀ e^{(rPlus - rMinus) lam t}`;
* homeostatic criticality, `rPlus = rMinus = r` for some `r > 0`, holds exactly when
  `rPlus = rMinus` and `0 < rPlus`, and under it the mean stays `N₀`.

## Main results

* `measureReal_pathEvent_stemCount`: the finite-dimensional laws of the stem count of `N`
  founders are the Markov products `pathProb (rPlus * lam) (rMinus * lam) N`.
* `stem_cell_division_model_general_rates`: the six clauses of these statements.

## Proof outline

The trees `b ↦ ξ (i, b)` of the founders are independent, each with the law of the canonical
tree of `Domains.Biology.Dynamics.StemCellDivision.Lineage`, whose lineage count has the
finite-dimensional laws of the process from one individual. The stem count of `N + 1` founders
is the sum of that of `N` founders and an independent lineage count, so its finite-dimensional
laws follow by induction from `measureReal_pathEvent_add` and `pathProb_add`. From them,
`condExp_ite_eq_transitionProb_of_pathProb` gives the Markov property,
`hasDerivAt_transitionProb_zero_time` the generator, and `hasSum_mul_transitionProb` the mean.

## Sources

The theorem's docstring cites two sources for the balanced case.

* Clayton et al. (2007), Supplementary Information, its Supplementary Discussion file. Eq. (5)
  on p. 6 defines the single-progenitor model, in which a progenitor divides at rate `λ` into two
  progenitors, one progenitor and one post-mitotic cell, or two post-mitotic cells, with
  probabilities `r`, `1 - 2r` and `r`, and pp. 6–7 give the master equation for the joint law of
  the numbers of progenitors and post-mitotic cells of a clone from one labelled cell. On
  pp. 7–8 the progenitors alone divide at rate `2 r λ` into two progenitors or none, with
  probability `1/2` each; eq. (6) gives the law of their number at time `t` from one progenitor,
  with persistence probability `1/(1 + r λ t)` and constant mean `1`. For a clone of `N_A`
  progenitors, pp. 8–9 give the relative size fluctuation `√(2 r λ t / N_A)` and, for
  `N_A ≫ 1`, the approximate extinction probability `e^{-N_A / (r λ t)}`. On pp. 13–14 two
  further channels, `A → A + C` and `A → B + C` at rates `µ` and `ν` (divisions perpendicular to
  the basal layer), are added to the master equation and treated by numerical integration only.
* Klein and Simons (2011): the theorem's docstring also describes its content. That description was
  not verified through permitted access for this formalization; this file otherwise cites the paper
  by its bibliographic data only, and nothing in this file rests on it.

The Supplementary Discussion gives no result for unequal fate probabilities beyond the numerical
study of pp. 13–14, no law at a finite time from more than one progenitor, and no conditional law
given the count history. Every clause of the theorem, and every proof in this file and in the
modules it imports for this purpose, is derived here from the definitions of the model; no clause
is credited to a source.

Of Clayton et al., only the Supplementary Discussion file of the Supplementary Information was
read, not the article; the article's pagination (*Nature* 446, 185–189) comes from the
publisher's bibliographic record.

## References

* [E. Clayton et al., *A single type of progenitor cell maintains normal epidermis*
  (Supplementary Information, Supplementary Discussion, pp. 6–9 and 13–14)][clayton2007progenitor]
* [A. M. Klein, B. D. Simons, *Universal patterns of stem cell fate in cycling adult tissues*
  (bibliographic data only; content not verified through permitted access)][klein2011universal]
-/

@[expose] public section

namespace WantedExt.Biology.StemCellDivisionWanted

open MeasureTheory ProbabilityTheory MathlibExt.Probability.LinearBirthDeath
open scoped ENNReal

section Founders

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam rPlus rMinus : ℝ}
  {ξ : ℕ × ℕ → Ω → ℝ × Fin 3}

lemma measurable_founderTree (hMeas : ∀ a, Measurable (ξ a)) (i : ℕ) :
    Measurable fun ω ↦ fun b ↦ ξ (i, b) ω :=
  measurable_pi_iff.2 fun b ↦ hMeas (i, b)

-- The trees of the founders are independent, each with the law of a tree of independent
-- vertices of law `vertexLaw lam rPlus rMinus`.
lemma map_founderTrees [IsProbabilityMeasure (vertexLaw lam rPlus rMinus)]
    (hMeas : ∀ a, Measurable (ξ a)) (hLaw : ∀ a, HasLaw (ξ a) (vertexLaw lam rPlus rMinus) P)
    (hIndep : iIndepFun ξ P) :
    P.map (fun ω i b ↦ ξ (i, b) ω) =
      Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ vertexLaw lam rPlus rMinus := by
  have h1 : HasLaw (fun ω p ↦ ξ p ω) (Measure.infinitePi fun _ : ℕ × ℕ ↦ vertexLaw lam rPlus rMinus)
      P := hIndep.hasLaw_infinitePi hLaw (measurable_pi_iff.2 hMeas).aemeasurable
  have h2 : (fun ω i b ↦ ξ (i, b) ω) =
      (MeasurableEquiv.curry ℕ ℕ (ℝ × Fin 3)) ∘ (fun ω p ↦ ξ p ω) := rfl
  rw [h2, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_pi_iff.2 hMeas),
    h1.map_eq]
  exact Measure.infinitePi_map_curry (fun _ _ ↦ vertexLaw lam rPlus rMinus)

lemma map_founderTree [IsProbabilityMeasure (vertexLaw lam rPlus rMinus)]
    (hMeas : ∀ a, Measurable (ξ a)) (hLaw : ∀ a, HasLaw (ξ a) (vertexLaw lam rPlus rMinus) P)
    (hIndep : iIndepFun ξ P) (i : ℕ) :
    P.map (fun ω b ↦ ξ (i, b) ω) = Measure.infinitePi fun _ : ℕ ↦ vertexLaw lam rPlus rMinus := by
  have h := congrArg (fun m ↦ m.map (fun f : ℕ → ℕ → ℝ × Fin 3 ↦ f i))
    (map_founderTrees hMeas hLaw hIndep)
  rw [Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.2 fun i ↦
    measurable_founderTree hMeas i), Measure.infinitePi_map_eval] at h
  exact h

lemma iIndepFun_founderTrees [IsProbabilityMeasure P]
    [IsProbabilityMeasure (vertexLaw lam rPlus rMinus)]
    (hMeas : ∀ a, Measurable (ξ a)) (hLaw : ∀ a, HasLaw (ξ a) (vertexLaw lam rPlus rMinus) P)
    (hIndep : iIndepFun ξ P) : iIndepFun (fun i ω ↦ fun b ↦ ξ (i, b) ω) P := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ measurable_founderTree hMeas i),
    map_founderTrees hMeas hLaw hIndep]
  congr 1
  funext i
  exact (map_founderTree hMeas hLaw hIndep i).symm

omit [MeasurableSpace Ω] in
lemma stemCount_eq_sum (N : ℕ) (t : ℝ) (ω : Ω) :
    stemCount ξ N t ω = ∑ i ∈ Finset.range N, treeLineage t (fun b ↦ ξ (i, b) ω) := by
  simp only [stemCount, lineageCount_eq_treeLineage]

lemma measurable_stemCount (hMeas : ∀ a, Measurable (ξ a)) (N : ℕ) (t : ℝ) :
    Measurable (stemCount ξ N t) := by
  simp_rw [funext (stemCount_eq_sum (ξ := ξ) N t)]
  exact Finset.measurable_sum _ fun i _ ↦
    (measurable_treeLineage t).comp (measurable_founderTree hMeas i)

/-- **Finite-dimensional laws of the stem count.** Let `P` be a probability measure, `0 < lam`,
`0 ≤ rPlus`, `0 ≤ rMinus` and `rPlus + rMinus ≤ 1`, and let the vertex data `ξ a` be measurable,
independent, each with law `Exp(lam) ⊗ divisionLaw rPlus rMinus`. Then for every `N`, every
list `hs` of nonnegative increments and every list `ks`, the probability that the stem count of
`N` founders passes through `ks` at the times given by `hs` from `0` is the Markov product
`pathProb (rPlus * lam) (rMinus * lam) N hs ks` of the linear birth–death process with birth
rate `rPlus * lam` and death rate `rMinus * lam` from `N` individuals.

Source: derived here. -/
theorem measureReal_pathEvent_stemCount [IsProbabilityMeasure P] (hRate : 0 < lam)
    (hPlus : 0 ≤ rPlus) (hMinus : 0 ≤ rMinus) (hSum : rPlus + rMinus ≤ 1)
    (hMeas : ∀ a, Measurable (ξ a))
    (hLaw : ∀ a, HasLaw (ξ a) ((expMeasure lam).prod (divisionLaw rPlus rMinus)) P)
    (hIndep : iIndepFun ξ P) (N : ℕ) {hs : List ℝ} (hhs : ∀ h ∈ hs, 0 ≤ h) (ks : List ℕ) :
    P.real {ω | PathEvent (fun t ↦ stemCount ξ N t ω) 0 hs ks} =
      pathProb (rPlus * lam) (rMinus * lam) N hs ks := by
  have := isProbabilityMeasure_expMeasure hRate
  have := isProbabilityMeasure_divisionLaw hPlus hMinus hSum
  have hT := iIndepFun_founderTrees (lam := lam) hMeas hLaw hIndep
  induction N generalizing ks with
  | zero =>
    have h0 : ∀ ω, (fun t ↦ stemCount ξ 0 t ω) = fun _ ↦ 0 := fun ω ↦ by
      funext t
      simp [stemCount]
    simp only [h0, pathEvent_zero_iff, pathProb_zero_left]
    split_ifs with h
    · rw [show {ω : Ω | hs.length = ks.length ∧ ∀ k ∈ ks, k = 0} = Set.univ from
        Set.eq_univ_of_forall fun _ ↦ h]
      simp
    · simp [h]
  | succ N ih =>
    have hsplit : ∀ ω, (fun t ↦ stemCount ξ (N + 1) t ω) =
        (fun t ↦ stemCount ξ N t ω) + (fun t ↦ treeLineage t (fun b ↦ ξ (N, b) ω)) := by
      intro ω
      funext t
      simp [stemCount_eq_sum, Finset.sum_range_succ]
    simp only [hsplit]
    have hX : ∀ u, Measurable fun ω ↦ stemCount ξ N u ω := measurable_stemCount hMeas N
    have hY : ∀ u, Measurable fun ω ↦ treeLineage u (fun b ↦ ξ (N, b) ω) := fun u ↦
      (measurable_treeLineage u).comp (measurable_founderTree hMeas N)
    have hXY : IndepFun (fun ω t ↦ stemCount ξ N t ω)
        (fun ω t ↦ treeLineage t (fun b ↦ ξ (N, b) ω)) P := by
      have h := hT.indepFun_finset (Finset.range N) {N} (by simp)
        (fun i ↦ measurable_founderTree hMeas i)
      have hF : Measurable fun (y : (Finset.range N) → ℕ → ℝ × Fin 3) (t : ℝ) ↦
          ∑ i : Finset.range N, treeLineage t (y i) :=
        measurable_pi_iff.2 fun t ↦ Finset.measurable_sum _ fun i _ ↦
          (measurable_treeLineage t).comp (measurable_pi_apply i)
      have hG : Measurable fun (y : ({N} : Finset ℕ) → ℕ → ℝ × Fin 3) (t : ℝ) ↦
          treeLineage t (y ⟨N, Finset.mem_singleton_self N⟩) :=
        measurable_pi_iff.2 fun t ↦ (measurable_treeLineage t).comp (measurable_pi_apply _)
      convert h.comp hF hG using 1
      · funext ω t
        simp only [Function.comp_apply, stemCount_eq_sum]
        exact (Finset.sum_coe_sort (Finset.range N)
          (fun i ↦ treeLineage t (fun b ↦ ξ (i, b) ω))).symm
      · rfl
    rw [measureReal_pathEvent_add hX hY hXY, pathProb_add]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ih p.1]
    congr 1
    have hS : MeasurableSet {f : ℕ → ℝ × Fin 3 | PathEvent (fun t ↦ treeLineage t f) 0 hs p.2} :=
      measurableSet_pathEvent (fun t ↦ measurable_treeLineage t) 0 hs p.2
    rw [← measureReal_pathEvent_treeLineage hRate hPlus hMinus hSum hhs p.2,
      ← map_founderTree hMeas hLaw hIndep N, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_founderTree hMeas N) hS]
    rfl

end Founders

-- **Mean of a count with the transition law.** If a measurable count `X` has, for `0 ≤ b`,
-- `0 ≤ d` and `0 ≤ t`, the law `p(N₀ → ·, t)` of the linear birth–death process, then `X` is
-- integrable with mean `N₀ e^{(b - d) t}`.
lemma integrable_and_integral_of_transitionProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b d t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) {N₀ : ℕ}
    {X : Ω → ℕ} (hX : Measurable X)
    (hlaw : ∀ k : ℕ, P.real {ω | X ω = k} = transitionProb b d t N₀ k) :
    Integrable (fun ω ↦ (X ω : ℝ)) P ∧ ∫ ω, (X ω : ℝ) ∂P = N₀ * Real.exp ((b - d) * t) := by
  have hmap : ∀ k, (P.map X) {k} = ENNReal.ofReal (transitionProb b d t N₀ k) := fun k ↦ by
    rw [Measure.map_apply hX (measurableSet_singleton k), ← ofReal_measureReal]
    congr 1
    exact hlaw k
  have hsum := hasSum_mul_transitionProb hb hd ht N₀
  have hlin : ∫⁻ ω, ENNReal.ofReal (X ω : ℝ) ∂P = ENNReal.ofReal (N₀ * Real.exp ((b - d) * t)) := by
    rw [← lintegral_map (f := fun k : ℕ ↦ ENNReal.ofReal (k : ℝ)) (measurable_from_nat) hX,
      lintegral_countable']
    simp_rw [hmap, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Nat.cast_nonneg _)
      (transitionProb_nonneg hb hd ht _ _)) hsum.summable, hsum.tsum_eq]
  have hint : Integrable (fun ω ↦ (X ω : ℝ)) P := by
    refine ⟨((measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ))).comp hX).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ Nat.cast_nonneg _), hlin]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ Nat.cast_nonneg _)
    hint.aestronglyMeasurable, hlin, ENNReal.toReal_ofReal (by positivity)]

/-- Stem-cell division model with general fate probabilities. In the division model with
exponential lifetimes of rate `λ > 0` and fate probabilities `rPlus`,
$1-\mathit{rPlus}-\mathit{rMinus}$ and `rMinus`, where the pairs of lifetime and fate are
independent across all vertices of all founders' trees and the fate is independent of the lifetime,
for any finite initial count `N₀` the stem count is a time-homogeneous Markov birth–death process:
its transition probabilities are the convolutions of Kendall's law with birth rate
$\mathit{rPlus} \cdot \lambda$ and death rate $\mathit{rMinus} \cdot \lambda$ per cell, its
generator has birth rate $\mathit{rPlus} \cdot \lambda \cdot n$ and death rate
$\mathit{rMinus} \cdot \lambda \cdot n$, and its integrable count has mean
$N_0 \cdot \exp((\mathit{rPlus}-\mathit{rMinus}) \cdot \lambda \cdot t)$. Homeostatic criticality is
the positive balance $\mathit{rPlus} = \mathit{rMinus} = r > 0$, under which this mean stays `N₀`.

These clauses are derived here: Klein and Simons (Development 138 (2011), Box 2) and Clayton et al.
(Nature 446 (2007), Supplementary Information, eq. (5)) treat only the balanced case. -/
theorem stem_cell_division_model_general_rates
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lam rPlus rMinus : ℝ) (hRate : 0 < lam) (hPlus : 0 ≤ rPlus) (hMinus : 0 ≤ rMinus)
    (hSum : rPlus + rMinus ≤ 1) (N₀ : ℕ)
    (ξ : ℕ × ℕ → Ω → ℝ × Fin 3)
    (hMeas : ∀ a, Measurable (ξ a))
    (hLaw : ∀ a, HasLaw (ξ a) ((expMeasure lam).prod (divisionLaw rPlus rMinus)) P)
    (hIndep : iIndepFun ξ P) :
    (∀ t, 0 ≤ t → ∀ k : ℕ,
      P.real {ω | stemCount ξ N₀ t ω = k} =
        MathlibExt.Probability.LinearBirthDeath.transitionProb
          (rPlus * lam) (rMinus * lam) t N₀ k) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ k : ℕ,
      P[fun ω => if stemCount ξ N₀ (s + t) ω = k then (1 : ℝ) else 0 |
        countHistory (stemCount ξ N₀) s] =ᵐ[P]
          fun ω => MathlibExt.Probability.LinearBirthDeath.transitionProb
            (rPlus * lam) (rMinus * lam) t (stemCount ξ N₀ s ω) k) ∧
    (∀ n k : ℕ,
      HasDerivWithinAt
        (fun t => MathlibExt.Probability.LinearBirthDeath.transitionProb
          (rPlus * lam) (rMinus * lam) t n k)
        (if k = n + 1 then rPlus * lam * n
         else if n = k + 1 then rMinus * lam * n
         else if k = n then -((rPlus + rMinus) * lam * n) else 0) (Set.Ici 0) 0) ∧
    (∀ t, 0 ≤ t →
      Integrable (fun ω => (stemCount ξ N₀ t ω : ℝ)) P ∧
      (∫ ω, (stemCount ξ N₀ t ω : ℝ) ∂P) =
        (N₀ : ℝ) * Real.exp ((rPlus - rMinus) * lam * t)) ∧
    ((∃ r : ℝ, 0 < r ∧ rPlus = r ∧ rMinus = r) ↔ rPlus = rMinus ∧ 0 < rPlus) ∧
    (∀ r : ℝ, 0 < r → rPlus = r → rMinus = r → ∀ t, 0 ≤ t →
      (∫ ω, (stemCount ξ N₀ t ω : ℝ) ∂P) = (N₀ : ℝ)) := by
  have := isProbabilityMeasure_expMeasure hRate
  have := isProbabilityMeasure_divisionLaw hPlus hMinus hSum
  have hb : 0 ≤ rPlus * lam := mul_nonneg hPlus hRate.le
  have hd : 0 ≤ rMinus * lam := mul_nonneg hMinus hRate.le
  have hfdd : ∀ (hs : List ℝ) (ks : List ℕ), (∀ h ∈ hs, 0 ≤ h) →
      P.real {ω | PathEvent (fun u ↦ stemCount ξ N₀ u ω) 0 hs ks} =
        pathProb (rPlus * lam) (rMinus * lam) N₀ hs ks := fun hs ks hhs ↦
    measureReal_pathEvent_stemCount hRate hPlus hMinus hSum hMeas hLaw hIndep N₀ hhs ks
  have hNmeas : ∀ u, Measurable (stemCount ξ N₀ u) := measurable_stemCount hMeas N₀
  have hlaw1 : ∀ t, 0 ≤ t → ∀ k : ℕ, P.real {ω | stemCount ξ N₀ t ω = k} =
      transitionProb (rPlus * lam) (rMinus * lam) t N₀ k := by
    intro t ht k
    have h := hfdd [t] [k] (by simpa using ht)
    simpa using h
  have hmean : ∀ t, 0 ≤ t → Integrable (fun ω ↦ (stemCount ξ N₀ t ω : ℝ)) P ∧
      (∫ ω, (stemCount ξ N₀ t ω : ℝ) ∂P) = (N₀ : ℝ) * Real.exp ((rPlus - rMinus) * lam * t) := by
    intro t ht
    obtain ⟨h1, h2⟩ := integrable_and_integral_of_transitionProb hb hd ht (hNmeas t) (hlaw1 t ht)
    refine ⟨h1, ?_⟩
    rw [h2]
    congr 2
    ring
  refine ⟨hlaw1, ?_, ?_, hmean, ?_, ?_⟩
  · intro s t hs ht k
    exact condExp_ite_eq_transitionProb_of_pathProb hb hd (stemCount ξ N₀) hNmeas N₀ hfdd hs ht k
  · intro n k
    have h := (hasDerivAt_transitionProb_zero_time hb hd n k).hasDerivWithinAt (s := Set.Ici 0)
    convert h using 1
    split_ifs <;> ring
  · constructor
    · rintro ⟨r, hr, rfl, rfl⟩
      exact ⟨rfl, hr⟩
    · rintro ⟨h1, h2⟩
      exact ⟨rPlus, h2, rfl, h1.symm⟩
  · intro r _ hrp hrm t ht
    rw [(hmean t ht).2, hrp, hrm, sub_self, zero_mul, zero_mul, Real.exp_zero, mul_one]

end WantedExt.Biology.StemCellDivisionWanted
