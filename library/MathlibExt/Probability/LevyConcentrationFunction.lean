/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lévy's concentration function

Lévy's concentration function of a finite measure `μ` on `ℝ` at length `r` is the largest mass
`Q(μ; r) = ⨆ a, μ [a, a + r]` of a closed interval of length `r` (`concentration`). This file
proves its basic properties (`concentration_properties`):

* `0 ≤ Q(μ; r) ≤ μ ℝ`, every interval of length `r` has mass at most `Q(μ; r)`, and `Q(μ; r)` is
  monotone in `r`;
* adding an independent variable does not increase it: `Q(μ ∗ ν; r) ≤ Q(μ; r)` for a probability
  measure `ν`, and `Q(μ ∗ ν; r) ≤ min (Q(μ; r)) (Q(ν; r))` when `μ` is one too;
* symmetrization with the length doubled: with `μ⁻ = μ.map Neg.neg`, the law of `-X'`, so that
  `μ ∗ μ⁻` is the law of `X - X'`, `Q(μ; r) ^ 2 ≤ (μ ∗ μ⁻) [-r, r] ≤ Q(μ ∗ μ⁻; 2 r)`.

## Implementation notes

`concentration` is an indexed supremum in `ℝ`, a conditionally complete lattice; for finite `μ`
the family is bounded above by `μ.real univ`, so `le_ciSup` and `ciSup_le` apply. The convolution
bound writes the mass of `[a, a + r]` under `μ ∗ ν` as the `ν`-integral of the `μ`-masses of the
sections `[a - y, a - y + r]` (`Measure.prod_apply_symm`). The symmetrization bound uses that the
rectangle `[a, a + r] ×ˢ (-[a, a + r])` lies in the preimage of `[-r, r]` under addition.

## References

* P. Lévy, *Théorie de l'addition des variables aléatoires*, Gauthier-Villars, Paris, 1937
  (not read; unverified). Background for the concentration function.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.LevyConcentrationFunction

open MeasureTheory

/-- **Lévy's concentration function.** For a finite measure $\mu$ on $\mathbb{R}$ and
$r \in \mathbb{R}$, the concentration function of $\mu$ at length $r$ is the largest mass of a
closed interval of length $r$:
$$Q(\mu; r) = \sup_{a \in \mathbb{R}} \mu([a, a + r]).$$
It is at most $\mu(\mathbb{R})$. For a probability measure $\mu$, the law of a random variable
$X$, it is the largest probability that $X$ lies in an interval of length $r$.

Source: introduced here. Background: P. Lévy, *Théorie de l'addition des variables aléatoires*,
Gauthier-Villars, Paris, 1937 (not read; unverified). -/
noncomputable def concentration (μ : Measure ℝ) (r : ℝ) : ℝ :=
  ⨆ a : ℝ, μ.real (Set.Icc a (a + r))

-- For a finite measure, the interval masses are bounded by the total mass.
private theorem bddAbove_range_measureReal_Icc (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    BddAbove (Set.range fun a : ℝ => μ.real (Set.Icc a (a + r))) := by
  refine ⟨μ.real Set.univ, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact measureReal_mono (Set.subset_univ _)

-- Every interval of length `r` has mass at most the concentration function.
private theorem measureReal_Icc_le_concentration (μ : Measure ℝ) [IsFiniteMeasure μ] (r a : ℝ) :
    μ.real (Set.Icc a (a + r)) ≤ concentration μ r :=
  le_ciSup (bddAbove_range_measureReal_Icc μ r) a

-- A uniform bound on the interval masses bounds the concentration function.
private theorem concentration_le_of_forall {μ : Measure ℝ} {r q : ℝ}
    (h : ∀ a, μ.real (Set.Icc a (a + r)) ≤ q) : concentration μ r ≤ q :=
  ciSup_le h

-- A uniform bound on the interval masses of `μ` holds for `μ ∗ ν` when `ν` is a probability
-- measure: the mass of `[a, a + r]` is the `ν`-integral of the masses of `[a - y, a - y + r]`.
private theorem measureReal_conv_Icc_le {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] {r q : ℝ} (h : ∀ b, μ.real (Set.Icc b (b + r)) ≤ q) (a : ℝ) :
    (μ ∗ ν).real (Set.Icc a (a + r)) ≤ q := by
  have hq : 0 ≤ q := measureReal_nonneg.trans (h a)
  have hsec : ∀ y : ℝ, (fun x : ℝ => (x, y)) ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹'
      Set.Icc a (a + r)) = Set.Icc (a - y) (a - y + r) := by
    intro y
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmass : (μ ∗ ν) (Set.Icc a (a + r)) ≤ ENNReal.ofReal q := by
    rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Icc,
      Measure.prod_apply_symm (measurable_add measurableSet_Icc)]
    calc ∫⁻ y, μ ((fun x : ℝ => (x, y)) ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹'
          Set.Icc a (a + r))) ∂ν
        ≤ ∫⁻ _, ENNReal.ofReal q ∂ν := by
          refine lintegral_mono fun y => ?_
          rw [hsec y, ← ofReal_measureReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (h (a - y))
      _ = ENNReal.ofReal q := by simp
  rw [measureReal_def, ← ENNReal.toReal_ofReal hq]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass

-- The square of the mass of `[a, a + r]` is at most the mass of `[-r, r]` under the law of
-- `X - X'`: the rectangle `[a, a + r] ×ˢ (-[a, a + r])` lies in the preimage of `[-r, r]` under
-- addition.
private theorem measureReal_Icc_sq_le_conv_neg (μ : Measure ℝ) [IsFiniteMeasure μ] (r a : ℝ) :
    μ.real (Set.Icc a (a + r)) ^ 2 ≤ (μ ∗ μ.map Neg.neg).real (Set.Icc (-r) r) := by
  have hneg : (μ.map Neg.neg).real (Neg.neg ⁻¹' Set.Icc a (a + r)) =
      μ.real (Set.Icc a (a + r)) := by
    rw [map_measureReal_apply measurable_neg (measurableSet_Icc.preimage measurable_neg),
      Set.preimage_preimage]
    simp only [neg_neg, Set.preimage_id']
  have hprod : μ.real (Set.Icc a (a + r)) ^ 2 = (μ.prod (μ.map Neg.neg)).real
      (Set.Icc a (a + r) ×ˢ (Neg.neg ⁻¹' Set.Icc a (a + r))) := by
    rw [measureReal_prod_prod, hneg, sq]
  rw [hprod, Measure.conv, map_measureReal_apply measurable_add measurableSet_Icc]
  refine measureReal_mono (fun p hp => ?_) (measure_ne_top _ _)
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  change -r ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ r
  constructor <;> linarith

/-- **Basic properties of Lévy's concentration function.** Let $\mu$ be a finite measure on
$\mathbb{R}$, let $r \in \mathbb{R}$, and let $Q(\mu; r) = \sup_{a} \mu([a, a + r])$ be the
concentration function of $\mu$ at length $r$. For measures $\mu$ and $\nu$ on $\mathbb{R}$, let
$\mu * \nu$ be their convolution, the image of $\mu \otimes \nu$ under $(x, y) \mapsto x + y$, and
let $\mu^-$ be the image of $\mu$ under $x \mapsto -x$.

1. $0 \le Q(\mu; r) \le \mu(\mathbb{R})$; $\mu([a, a + r]) \le Q(\mu; r)$ for every
   $a \in \mathbb{R}$; and $Q(\mu; r) \le Q(\mu; r')$ for every $r' \ge r$.
2. For every probability measure $\nu$ on $\mathbb{R}$, $Q(\mu * \nu; r) \le Q(\mu; r)$; if $\mu$
   is also a probability measure, then $Q(\mu * \nu; r) \le \min(Q(\mu; r), Q(\nu; r))$.
3. $Q(\mu; r)^2 \le (\mu * \mu^-)([-r, r]) \le Q(\mu * \mu^-; 2r)$.

For independent random variables $X$ and $X'$ with law $\mu$ and $Y$ with law $\nu$, item 2 says
that adding $Y$ to $X$ does not increase the largest probability of an interval of length $r$,
and in item 3, $\mu * \mu^-$ is the law of $X - X'$.

Source: derived here. -/
theorem concentration_properties (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    (0 ≤ concentration μ r ∧ concentration μ r ≤ μ.real Set.univ ∧
      (∀ a, μ.real (Set.Icc a (a + r)) ≤ concentration μ r) ∧
      ∀ r', r ≤ r' → concentration μ r ≤ concentration μ r') ∧
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], concentration (μ ∗ ν) r ≤ concentration μ r ∧
      (IsProbabilityMeasure μ →
        concentration (μ ∗ ν) r ≤ min (concentration μ r) (concentration ν r))) ∧
    (concentration μ r ^ 2 ≤ (μ ∗ μ.map Neg.neg).real (Set.Icc (-r) r) ∧
      (μ ∗ μ.map Neg.neg).real (Set.Icc (-r) r) ≤ concentration (μ ∗ μ.map Neg.neg) (2 * r)) := by
  have hle := measureReal_Icc_le_concentration μ r
  have h0 : 0 ≤ concentration μ r := measureReal_nonneg.trans (hle 0)
  refine ⟨⟨h0, concentration_le_of_forall fun a => measureReal_mono (Set.subset_univ _), hle,
    fun r' hr => concentration_le_of_forall fun a =>
      (measureReal_mono (Set.Icc_subset_Icc_right (by linarith))).trans
        (measureReal_Icc_le_concentration μ r' a)⟩, fun ν _ => ?_, ?_, ?_⟩
  · have hconv : concentration (μ ∗ ν) r ≤ concentration μ r :=
      concentration_le_of_forall (measureReal_conv_Icc_le hle)
    refine ⟨hconv, fun hμ => le_min hconv ?_⟩
    rw [Measure.conv_comm]
    exact concentration_le_of_forall
      (measureReal_conv_Icc_le (measureReal_Icc_le_concentration ν r))
  · -- `Q(μ; r) ≤ √T` for the mass `T` of `[-r, r]`, then square
    have hsqrt : concentration μ r ≤ √((μ ∗ μ.map Neg.neg).real (Set.Icc (-r) r)) :=
      concentration_le_of_forall fun a =>
        Real.le_sqrt_of_sq_le (measureReal_Icc_sq_le_conv_neg μ r a)
    calc concentration μ r ^ 2
        ≤ √((μ ∗ μ.map Neg.neg).real (Set.Icc (-r) r)) ^ 2 := pow_le_pow_left₀ h0 hsqrt 2
      _ = (μ ∗ μ.map Neg.neg).real (Set.Icc (-r) r) := Real.sq_sqrt measureReal_nonneg
  · have h := measureReal_Icc_le_concentration (μ ∗ μ.map Neg.neg) (2 * r) (-r)
    rwa [show -r + 2 * r = r by ring] at h

end MathlibExt.Probability.LevyConcentrationFunction
