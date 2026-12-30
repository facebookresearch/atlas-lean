/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.ExpectedCrossValue
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Conditional QTL genotype probabilities in a backcross

* `Domains.Biology.StatisticalGenetics.BackcrossQTL.condProb_qtlGenotype`: in a backcross, the
  probabilities that the genotype at a quantitative trait locus between two markers matches or
  differs from the genotype at the left marker, given the genotypes at both markers.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory unitInterval
open Domains.Biology.StatisticalGenetics.ExpectedCrossValue

namespace Domains.Biology.StatisticalGenetics.BackcrossQTL

-- The mass of the genotypes `(a, g, b)` at the left marker, the QTL and the right marker.
private theorem inheritanceDist_three (r₁ r₂ α₀ : I) (a g b : Fin 2) :
    inheritanceDist ![r₁, r₂] α₀ ![a, g, b] = ENNReal.ofReal ((if a = 0 then (α₀ : ℝ) else 1 - α₀) *
      ((if g = a then 1 - (r₁ : ℝ) else r₁) * (if b = g then 1 - (r₂ : ℝ) else r₂))) := by
  rw [inheritanceDist_apply, Fin.prod_univ_two]
  rfl

private theorem weight_nonneg (r₁ r₂ α₀ : I) (a g b : Fin 2) :
    0 ≤ (if a = 0 then (α₀ : ℝ) else 1 - α₀) *
      ((if g = a then 1 - (r₁ : ℝ) else r₁) * (if b = g then 1 - (r₂ : ℝ) else r₂)) := by
  have := nonneg α₀; have := le_one α₀; have := nonneg r₁; have := le_one r₁
  have := nonneg r₂; have := le_one r₂
  refine mul_nonneg ?_ (mul_nonneg ?_ ?_) <;> split_ifs <;> linarith

-- The vectors with given genotypes at the two markers.
private theorem setOf_markers (a b : Fin 2) :
    {j : Fin 3 → Fin 2 | j 0 = a ∧ j 2 = b} =
      ↑({![a, 0, b], ![a, 1, b]} : Finset (Fin 3 → Fin 2)) := by
  ext j
  simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h2⟩
    have hj : ∀ c, j 1 = c → j = ![a, c, b] := fun c hc => by
      funext i
      fin_cases i <;> simp [h0, h2, hc]
    rcases Fin.exists_fin_two.mp ⟨j 1, rfl⟩ with h | h
    · exact Or.inl (hj 0 h)
    · exact Or.inr (hj 1 h)
  · rintro (rfl | rfl) <;> simp

-- The vector with given genotypes at the two markers and the QTL.
private theorem setOf_markers_qtl (a g b : Fin 2) :
    {j : Fin 3 → Fin 2 | j 0 = a ∧ j 2 = b ∧ j 1 = g} = {![a, g, b]} := by
  ext j
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h2, h1⟩
    funext i
    fin_cases i <;> simp [h0, h1, h2]
  · rintro rfl
    simp

-- The conditional probability of an event of `J` given an event of `J`, through the law of `J`.
private theorem cond_real_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {μ : Measure (Fin 3 → Fin 2)} {J : Ω → Fin 3 → Fin 2} (hJ : HasLaw J μ P)
    (p q : (Fin 3 → Fin 2) → Prop) :
    (P[|{ω | p (J ω)}]).real {ω | q (J ω)} =
      (μ.real {j | p j})⁻¹ * μ.real {j | p j ∧ q j} := by
  have hs : NullMeasurableSet {ω | p (J ω)} P :=
    hJ.aemeasurable.nullMeasurableSet_preimage (Set.toFinite _).measurableSet
  rw [measureReal_def, ProbabilityTheory.cond, smul_apply, Measure.restrict_apply₀' hs, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm, ← Set.ofPred_and, ← measureReal_def,
    ← measureReal_def, hJ.measureReal_eq (p := p) (Set.toFinite _).measurableSet,
    hJ.measureReal_eq (p := fun j => p j ∧ q j) (Set.toFinite _).measurableSet]

/-- **Conditional QTL genotype probabilities in a backcross.** In a backcross of an $F_1$ hybrid of
inbred lines $A$ and $B$ to line $A$, write $0$ for the genotype $AA$ and $1$ for $AB$, and let
$M_1$, $G$ and $M_2$ be the genotypes at a left marker, a quantitative trait locus (QTL) and a
right marker, in that order: the coordinates $0$, $1$ and $2$ of a random vector $J$. Assume that
the first state is uniform and the state switches independently in the two intervals with
respective probabilities $r_1, r_2 \in [0, 1/2]$, independently of the first state, that is, $J$
has the inheritance distribution $\mathcal I((r_1, r_2), \alpha_0)$ with $\alpha_0 = 1/2$. Write
$r_{12} = r_1 + r_2 - 2 r_1 r_2$ for the recombination fraction between the markers. For
$a, b \in \{0, 1\}$ with $\Pr(M_1 = a, M_2 = b) > 0$, put
$p_g = \Pr(G = g \mid M_1 = a, M_2 = b)$ for $g \in \{0, 1\}$. Then the probabilities of matching
and differing from the left marker, respectively, are

$$(p_a, p_{1-a}) =
\begin{cases}
\frac{1}{1 - r_{12}} \big((1 - r_1)(1 - r_2),\, r_1 r_2\big) & a = b, \\
\frac{1}{r_{12}} \big((1 - r_1) r_2,\, r_1 (1 - r_2)\big) & a \ne b.
\end{cases}$$

The hypotheses $\alpha_0 = 1/2$ and $r_1, r_2 \le 1/2$ are the page's; the proof does not use them,
since the factor of the first state cancels in the conditional probabilities and the positivity of
$\Pr(M_1 = a, M_2 = b)$ keeps the denominators nonzero.

Source: as stated on the repository page `graph/roadmap/Biology/quantitative-genetics/`
`informative-trait-selection-for-multitrait-qtl-mapping/`
`backcross-qtl-genotype-probabilities.md`, which credits [K. W. Broman and S. Sen, *A Guide to
QTL Mapping with R/qtl* (§4.2.1, pp. 80–81, Table 4.1)][broman2009guide] (not read; unverified),
and K. W. Broman, *Review of statistical methods for QTL mapping in experimental crosses*, Lab
Animal 30(7) (2001), 44–52 (“Experimental Crosses”, pp. 44–45, Fig. 1) (not read; unverified). -/
theorem condProb_qtlGenotype {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r₁ r₂ α₀ : I} (_hα₀ : (α₀ : ℝ) = 1 / 2) (_hr₁ : (r₁ : ℝ) ≤ 1 / 2) (_hr₂ : (r₂ : ℝ) ≤ 1 / 2)
    {J : Ω → Fin 3 → Fin 2}
    (hJ : HasLaw J (inheritanceDist ![r₁, r₂] α₀).toMeasure P) (a b : Fin 2)
    (hab : 0 < P {ω | J ω 0 = a ∧ J ω 2 = b}) :
    let r₁₂ : ℝ := r₁ + r₂ - 2 * r₁ * r₂
    let p : Fin 2 → ℝ := fun g => (P[|{ω | J ω 0 = a ∧ J ω 2 = b}]).real {ω | J ω 1 = g}
    (p a, p (1 - a)) = if a = b then ((1 - r₁) * (1 - r₂) / (1 - r₁₂), r₁ * r₂ / (1 - r₁₂))
      else ((1 - r₁) * r₂ / r₁₂, r₁ * (1 - r₂) / r₁₂) := by
  intro r₁₂ p
  set μ := (inheritanceDist ![r₁, r₂] α₀).toMeasure with hμ
  -- The weight of `(a, g, b)` up to the factor of the first state, and that factor.
  set c : Fin 2 → ℝ := fun g =>
    (if g = a then 1 - (r₁ : ℝ) else r₁) * (if b = g then 1 - (r₂ : ℝ) else r₂) with hc
  set A : ℝ := if a = 0 then (α₀ : ℝ) else 1 - α₀
  have hmass : ∀ g, μ.real {![a, g, b]} = A * c g := fun g => by
    rw [measureReal_def, hμ, PMF.toMeasure_apply_singleton _ _ (Set.toFinite _).measurableSet,
      inheritanceDist_three, ENNReal.toReal_ofReal (weight_nonneg r₁ r₂ α₀ a g b)]
  have hne : (![a, 0, b] : Fin 3 → Fin 2) ≠ ![a, 1, b] := fun h => by
    simpa using congrFun h 1
  have hmarkers : μ.real {j | j 0 = a ∧ j 2 = b} = A * c 0 + A * c 1 := by
    rw [setOf_markers, measureReal_def, hμ, PMF.toMeasure_apply_finset, Finset.sum_pair hne,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    rw [← hmass 0, ← hmass 1, measureReal_def, measureReal_def, hμ,
      PMF.toMeasure_apply_singleton _ _ (Set.toFinite _).measurableSet,
      PMF.toMeasure_apply_singleton _ _ (Set.toFinite _).measurableSet]
  have hP : IsProbabilityMeasure P := hJ.isProbabilityMeasure
  have hpos : 0 < A * c 0 + A * c 1 := by
    rw [← hmarkers, ← hJ.measureReal_eq (p := fun j => j 0 = a ∧ j 2 = b)
      (Set.toFinite _).measurableSet]
    exact ENNReal.toReal_pos hab.ne' (measure_ne_top P _)
  have hA : A ≠ 0 := by
    rintro h
    simp [h] at hpos
  have hsum : c 0 + c 1 ≠ 0 := by
    rintro h
    rw [← mul_add, h, mul_zero] at hpos
    exact lt_irrefl _ hpos
  -- The conditional probability of each QTL genotype.
  have hp : ∀ g, p g = c g / (c 0 + c 1) := fun g => by
    have h := cond_real_eq hJ (fun j => j 0 = a ∧ j 2 = b) (fun j => j 1 = g)
    simp only [p]
    rw [h, show {j : Fin 3 → Fin 2 | (j 0 = a ∧ j 2 = b) ∧ j 1 = g} = {![a, g, b]} by
      rw [← setOf_markers_qtl]; ext j; simp [and_assoc], hmarkers, hmass g]
    field_simp
  rw [hp a, hp (1 - a)]
  -- In each of the four cases the denominator is `1 - r₁₂` or `r₁₂`.
  fin_cases a <;> fin_cases b <;>
    simp only [hc, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one,
      sub_zero, sub_self, Prod.mk.injEq] <;>
    exact ⟨congrArg _ (by simp only [r₁₂]; ring), congrArg _ (by simp only [r₁₂]; ring)⟩

end Domains.Biology.StatisticalGenetics.BackcrossQTL
