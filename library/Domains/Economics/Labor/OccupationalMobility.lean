/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Occupational mobility with heterogeneous education costs

Mookherjee and Napel's two-occupation economy: in each generation a continuum of adults is
unskilled or skilled, wages depend on the skill ratio, and parents decide whether to pay their
child's education cost. Both parental occupations share one cost law, with a continuous density
and finitely many mass points. The formulas do not impose `x ≤ w`; for a no-borrowing
interpretation assume `costHigh ≤ reservationWage`. `TwoOccupationEconomy` holds the primitives
of the economy, and the
definitions in its namespace give its wages, the benefit and the sacrifice of education, the cost
thresholds, the competitive equilibrium skill ratios, condition (A1), steady states, positive
mobility and the upward and downward mobility flows.

For every current skill ratio a competitive equilibrium skill ratio in the next generation exists;
under (A1) every such ratio is below the skill ratio at which the two wages agree, and it is unique
when the distribution of education costs has no mass points
(`TwoOccupationEconomy.exists_isCompetitiveEquilibrium_and_lt_and_unique`).

## Main definitions

* `TwoOccupationEconomy`: the primitives of the economy.

## Main results

* `TwoOccupationEconomy.exists_isCompetitiveEquilibrium_and_lt_and_unique`: existence of the next
  generation's competitive equilibrium skill ratio, the bound under (A1), and uniqueness for costs
  without mass points.

## Implementation notes

The constant-returns production function `H` enters through its intensive form
`g λ = H (1 - λ, λ)`, from which `H (Lₙ, Lₛ) = (Lₙ + Lₛ) g (Lₛ / (Lₙ + Lₛ))`; strict concavity of
`H` in each labor input for positive inputs is strict concavity of `g`. The marginal products are
`hⁿ λ = g λ - λ g' λ` and `hˢ λ = g λ + (1 - λ) g' λ`. The infinite end-point values of the
marginal products are stated as limits. The cost threshold of a parent with wage `w` facing the
benefit `b ≥ 0` is the unique `x ≥ 0` with `U w - U (w - x) = b`; it exists because a strictly
increasing concave utility on `ℝ` tends to `-∞` at `-∞`.

Existence is proved in one dimension, without Kakutani's theorem: the measure of the households
that strictly prefer to invest is right-continuous and the measure of those willing to invest is
left-continuous in the anticipated skill ratio, both nonincreasing, and the supremum of the
anticipated ratios that do not exceed the second lies between the two.

The source states uniqueness for every cost distribution with finitely many mass points. It fails
in general: when the next skill ratio is at most the one at which the unskilled wage reaches the
reservation wage, both wages, and with them the benefit of education, are constant, and a mass
point at a cost threshold can make a whole interval of skill ratios competitive equilibria
when the interval from the strictly investing share to the willing share intersects
`[0, lamLow]` in positive length.
Uniqueness is proved here for cost laws without mass points, that is, with null singletons.

## References

* D. Mookherjee and S. Napel, "Intergenerational mobility and macroeconomic history dependence",
  *Journal of Economic Theory* 137(1):49–78, 2007, https://doi.org/10.1016/j.jet.2006.03.015
  (the publisher's typeset accepted article, marked "article in press"): Section 2, wages (1)
  and (2) with footnote 5, preferences (3), the net benefit and the thresholds, (4), Definition 1,
  (A1), Lemma 1 with footnote 10, Definition 2 and the flows `u` and `d`, and the proof of Lemma 1
  in the Appendix.
-/

@[expose] public section

namespace MathlibExt.Economics.OccupationalMobility

open MeasureTheory Set Filter Topology

-- The marginal product of unskilled labor at the skill ratio `l`, for the intensive form `g`.
@[nolint docBlame]
noncomputable def marginalUnskilled (g : ℝ → ℝ) (l : ℝ) : ℝ := g l - l * deriv g l

-- The marginal product of skilled labor at the skill ratio `l`, for the intensive form `g`.
@[nolint docBlame]
noncomputable def marginalSkilled (g : ℝ → ℝ) (l : ℝ) : ℝ := g l + (1 - l) * deriv g l

/-- **Two-occupation economy with random education costs.** A continuum of families has one
adult in each generation, unskilled or skilled; the skill ratio $\lambda \in [0, 1]$ is the
fraction of skilled adults.

* Production: a constant-returns production function $H$ with intensive form
  $g(\lambda) = H(1 - \lambda, \lambda)$, twice continuously differentiable and strictly concave on
  $(0, 1)$. Its marginal products are $h^n(\lambda) = g(\lambda) - \lambda g'(\lambda)$ for
  unskilled and $h^s(\lambda) = g(\lambda) + (1 - \lambda) g'(\lambda)$ for skilled labor, with the
  Inada end-point conditions $h^n(\lambda) \to 0$ as $\lambda \to 0^+$, $h^s(\lambda) \to 0$ as
  $\lambda \to 1^-$, $h^n(\lambda) \to \infty$ as $\lambda \to 1^-$ and $h^s(\lambda) \to \infty$
  as $\lambda \to 0^+$.
* Wages: $\bar\lambda \in (0, 1)$ satisfies $h^n(\bar\lambda) = h^s(\bar\lambda)$; the reservation
  wage $\underline w > 0$ and the skill ratio $\underline\lambda \in (0, \bar\lambda)$ satisfy
  $h^n(\underline\lambda) = \underline w$. The unskilled wage $w^n(\lambda)$ is $\underline w$,
  $h^n(\lambda)$ or $h^n(\bar\lambda)$, and the skilled wage $w^s(\lambda)$ is
  $h^s(\underline\lambda)$, $h^s(\lambda)$ or $h^s(\bar\lambda)$, according as
  $\lambda \le \underline\lambda$, $\underline\lambda < \lambda < \bar\lambda$ or
  $\lambda \ge \bar\lambda$.
* Education costs: the law of a child's education cost is a probability measure on $\mathbb R$,
  the sum of a continuous density on $[\underline x, \bar x]$, with
  $0 \le \underline x \le \bar x$, and finitely many mass points of positive mass in
  $[\underline x, \bar x]$. Costs are independent across children, with one common law $F$ in
  both parental occupations. Within each group, $F(x)$ and $F^0(x)$, the
  masses of $(-\infty, x]$ and $(-\infty, x)$, are the fractions of children with cost at most $x$
  and below $x$.
* Preferences: a parent with income $w$ chooses $I \in \{0, 1\}$, whether to pay the child's
  education cost $x$, to maximize $U(w - xI) + V(w')$, where $w'$ is the child's income, $U$ and
  $V$ are strictly increasing and continuously differentiable on $\mathbb R$, and $U$ is strictly
  concave. The formulas do not impose $x \le w$. For a no-borrowing interpretation assume
  `costHigh ≤ reservationWage`. There are no other transfers between generations.

Accompanying definitions complete the model, for skill ratios $\lambda$ now and $\lambda'$ in the
next generation. The benefit of education is $B(\lambda') = V(w^s(\lambda')) - V(w^n(\lambda'))$,
and the sacrifice of a parent in occupation $o$ with cost $x$ is
$C^o(\lambda, x) = U(w^o(\lambda)) - U(w^o(\lambda) - x)$. The threshold $x^o(\lambda, \lambda')$
is the $x \ge 0$ with $C^o(\lambda, x) = B(\lambda')$. The fraction of households that strictly
prefer to educate and the measures of indifferent unskilled and skilled households are
$\sigma = (1 - \lambda) F^0(x^n) + \lambda F^0(x^s)$, $i^n = (1 - \lambda)(F(x^n) - F^0(x^n))$ and
$i^s = \lambda (F(x^s) - F^0(x^s))$, evaluated at $(\lambda, \lambda')$. The skill ratio
$\lambda'$ is a competitive equilibrium skill ratio given $\lambda$ when
$\lambda' = \sigma + \alpha i^n + \beta i^s$ for some $\alpha, \beta \in [0, 1]$. Condition (A1)
is $F(0) < \bar\lambda$. A steady state is a skill ratio that is a competitive equilibrium skill
ratio given itself; it has positive mobility when, in such an equilibrium, a positive measure of
households have children of the other occupation. The upward and downward flows at $\lambda$ are
the sets of the numbers $(1 - \lambda) F^0(x^n) + \alpha i^n$ and
$\lambda (1 - F(x^s)) + \beta i^s$ for $\alpha, \beta \in [0, 1]$, evaluated at
$(\lambda, \lambda)$.

The source does not state the requirement $\underline\lambda < \bar\lambda$. When
$\underline\lambda > \bar\lambda$ the overlapping wage cases can conflict. At equality the
wages agree where the cases meet.

Source: D. Mookherjee and S. Napel, "Intergenerational mobility and macroeconomic history
dependence", *Journal of Economic Theory* 137(1):49–78, 2007,
https://doi.org/10.1016/j.jet.2006.03.015 (the publisher's typeset accepted article, marked
"article in press"), Section 2: wages (1) and (2) with footnote 5, preferences (3), the net
benefit and the thresholds, (4), Definition 1, (A1), Definition 2 and the flows $u$ and $d$. The
intensive form of the production function, the limits for the end-point values and the requirement
$\underline\lambda < \bar\lambda$ are introduced here. -/
structure TwoOccupationEconomy where
  /-- The intensive form `g λ = H (1 - λ, λ)` of the production function. -/
  output : ℝ → ℝ
  output_contDiffOn : ContDiffOn ℝ 2 output (Ioo 0 1)
  output_strictConcaveOn : StrictConcaveOn ℝ (Ioo 0 1) output
  tendsto_marginalUnskilled_zero : Tendsto (marginalUnskilled output) (𝓝[>] 0) (𝓝 0)
  tendsto_marginalSkilled_one : Tendsto (marginalSkilled output) (𝓝[<] 1) (𝓝 0)
  tendsto_marginalUnskilled_one : Tendsto (marginalUnskilled output) (𝓝[<] 1) atTop
  tendsto_marginalSkilled_zero : Tendsto (marginalSkilled output) (𝓝[>] 0) atTop
  /-- The skill ratio `λ̄` at which the two marginal products agree. -/
  lamBar : ℝ
  lamBar_mem : lamBar ∈ Ioo 0 1
  marginalUnskilled_lamBar : marginalUnskilled output lamBar = marginalSkilled output lamBar
  /-- The reservation wage `w̲`. -/
  reservationWage : ℝ
  reservationWage_pos : 0 < reservationWage
  /-- The skill ratio `λ̲` at which the unskilled marginal product is the reservation wage. -/
  lamLow : ℝ
  lamLow_mem : lamLow ∈ Ioo 0 lamBar
  marginalUnskilled_lamLow : marginalUnskilled output lamLow = reservationWage
  /-- The lower end `x̲` of the range of education costs. -/
  costLow : ℝ
  /-- The upper end `x̄` of the range of education costs. -/
  costHigh : ℝ
  costLow_nonneg : 0 ≤ costLow
  costLow_le_costHigh : costLow ≤ costHigh
  /-- The continuous density part of the law of education costs. -/
  density : ℝ → ℝ
  density_nonneg : ∀ x ∈ Icc costLow costHigh, 0 ≤ density x
  density_continuousOn : ContinuousOn density (Icc costLow costHigh)
  /-- The mass points of the law of education costs. -/
  atoms : Finset ℝ
  atoms_subset : ∀ a ∈ atoms, a ∈ Icc costLow costHigh
  /-- The masses of the mass points. -/
  atomMass : ℝ → ℝ
  atomMass_pos : ∀ a ∈ atoms, 0 < atomMass a
  /-- The law of a child's education cost. -/
  costLaw : Measure ℝ
  costLaw_eq : costLaw =
    (volume.restrict (Icc costLow costHigh)).withDensity (fun x => ENNReal.ofReal (density x)) +
      ∑ a ∈ atoms, ENNReal.ofReal (atomMass a) • Measure.dirac a
  costLaw_univ : costLaw univ = 1
  /-- The parent's utility of consumption. -/
  U : ℝ → ℝ
  /-- The parent's utility of the child's income. -/
  V : ℝ → ℝ
  U_strictMono : StrictMono U
  V_strictMono : StrictMono V
  U_contDiff : ContDiff ℝ 1 U
  V_contDiff : ContDiff ℝ 1 V
  U_strictConcaveOn : StrictConcaveOn ℝ univ U

namespace TwoOccupationEconomy

variable (E : TwoOccupationEconomy)

instance : IsProbabilityMeasure E.costLaw := ⟨E.costLaw_univ⟩

-- The marginal product of unskilled labor.
@[nolint docBlame]
noncomputable def hn : ℝ → ℝ := marginalUnskilled E.output

-- The marginal product of skilled labor.
@[nolint docBlame]
noncomputable def hs : ℝ → ℝ := marginalSkilled E.output

-- The unskilled wage at the skill ratio `l`.
@[nolint docBlame]
noncomputable def wageUnskilled (l : ℝ) : ℝ :=
  if l ≤ E.lamLow then E.reservationWage else if l < E.lamBar then E.hn l else E.hn E.lamBar

-- The skilled wage at the skill ratio `l`.
@[nolint docBlame]
noncomputable def wageSkilled (l : ℝ) : ℝ :=
  if l ≤ E.lamLow then E.hs E.lamLow else if l < E.lamBar then E.hs l else E.hs E.lamBar

-- The benefit `B l'` of education when the next generation's skill ratio is `l'`.
@[nolint docBlame]
noncomputable def benefit (l' : ℝ) : ℝ := E.V (E.wageSkilled l') - E.V (E.wageUnskilled l')

-- The utility sacrifice of a parent with wage `w` who pays the education cost `x`.
@[nolint docBlame]
noncomputable def sacrifice (w x : ℝ) : ℝ := E.U w - E.U (w - x)

-- The cost threshold of a parent with wage `w` facing the benefit `b`: the least `x ≥ 0` with
-- `b ≤ U w - U (w - x)`, which for `b ≥ 0` solves `U w - U (w - x) = b`.
@[nolint docBlame]
noncomputable def threshold (w b : ℝ) : ℝ := sInf {x | 0 ≤ x ∧ b ≤ E.sacrifice w x}

-- The threshold `xⁿ (l, l')` of unskilled parents.
@[nolint docBlame]
noncomputable def thresholdUnskilled (l l' : ℝ) : ℝ :=
  E.threshold (E.wageUnskilled l) (E.benefit l')

-- The threshold `xˢ (l, l')` of skilled parents.
@[nolint docBlame]
noncomputable def thresholdSkilled (l l' : ℝ) : ℝ := E.threshold (E.wageSkilled l) (E.benefit l')

-- The fraction `F x` of children with education cost at most `x`.
@[nolint docBlame]
noncomputable def cdf (x : ℝ) : ℝ := (E.costLaw (Iic x)).toReal

-- The fraction `F⁰ x` of children with education cost below `x`.
@[nolint docBlame]
noncomputable def cdfLt (x : ℝ) : ℝ := (E.costLaw (Iio x)).toReal

-- The fraction `σ (l, l')` of households that strictly prefer to educate.
@[nolint docBlame]
noncomputable def strictInvestors (l l' : ℝ) : ℝ :=
  (1 - l) * E.cdfLt (E.thresholdUnskilled l l') + l * E.cdfLt (E.thresholdSkilled l l')

-- The measure `iⁿ (l, l')` of indifferent unskilled households.
@[nolint docBlame]
noncomputable def indifferentUnskilled (l l' : ℝ) : ℝ :=
  (1 - l) * (E.cdf (E.thresholdUnskilled l l') - E.cdfLt (E.thresholdUnskilled l l'))

-- The measure `iˢ (l, l')` of indifferent skilled households.
@[nolint docBlame]
noncomputable def indifferentSkilled (l l' : ℝ) : ℝ :=
  l * (E.cdf (E.thresholdSkilled l l') - E.cdfLt (E.thresholdSkilled l l'))

-- `l'` is a competitive equilibrium skill ratio given the skill ratio `l`.
@[nolint docBlame]
def IsCompetitiveEquilibrium (l l' : ℝ) : Prop :=
  ∃ α ∈ Icc (0 : ℝ) 1, ∃ β ∈ Icc (0 : ℝ) 1,
    l' = E.strictInvestors l l' + α * E.indifferentUnskilled l l' +
      β * E.indifferentSkilled l l'

-- Condition (A1): the fraction of children with zero education cost is below `λ̄`.
@[nolint docBlame]
def A1 : Prop := E.cdf 0 < E.lamBar

-- A steady state: a skill ratio that is a competitive equilibrium skill ratio given itself.
@[nolint docBlame]
def IsSteadyState (l : ℝ) : Prop := l ∈ Icc (0 : ℝ) 1 ∧ E.IsCompetitiveEquilibrium l l

-- A steady state with positive mobility: in some stationary equilibrium a positive measure of
-- households (unskilled ones who educate, skilled ones who do not) change occupation.
@[nolint docBlame]
def HasPositiveMobility (l : ℝ) : Prop :=
  l ∈ Icc (0 : ℝ) 1 ∧ ∃ α ∈ Icc (0 : ℝ) 1, ∃ β ∈ Icc (0 : ℝ) 1,
    l = E.strictInvestors l l + α * E.indifferentUnskilled l l + β * E.indifferentSkilled l l ∧
      0 < (1 - l) * E.cdfLt (E.thresholdUnskilled l l) + α * E.indifferentUnskilled l l +
        (l * (1 - E.cdf (E.thresholdSkilled l l)) + (1 - β) * E.indifferentSkilled l l)

-- The upward mobility flows `u l`.
@[nolint docBlame]
def upwardFlows (l : ℝ) : Set ℝ :=
  {m | ∃ α ∈ Icc (0 : ℝ) 1,
    m = (1 - l) * E.cdfLt (E.thresholdUnskilled l l) + α * E.indifferentUnskilled l l}

-- The downward mobility flows `d l`.
@[nolint docBlame]
def downwardFlows (l : ℝ) : Set ℝ :=
  {m | ∃ β ∈ Icc (0 : ℝ) 1,
    m = l * (1 - E.cdf (E.thresholdSkilled l l)) + β * E.indifferentSkilled l l}

section Lemmas

variable {E}

private theorem differentiableAt_output {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ E.output l :=
  (E.output_contDiffOn.differentiableOn two_ne_zero).differentiableAt (Ioo_mem_nhds hl.1 hl.2)

private theorem continuousOn_hn : ContinuousOn E.hn (Ioo 0 1) := by
  have h1 : ContinuousOn E.output (Ioo 0 1) := E.output_contDiffOn.continuousOn
  have h2 : ContinuousOn (deriv E.output) (Ioo 0 1) :=
    E.output_contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact h1.sub (continuousOn_id.mul h2)

private theorem continuousOn_hs : ContinuousOn E.hs (Ioo 0 1) := by
  have h1 : ContinuousOn E.output (Ioo 0 1) := E.output_contDiffOn.continuousOn
  have h2 : ContinuousOn (deriv E.output) (Ioo 0 1) :=
    E.output_contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact h1.add ((continuousOn_const.sub continuousOn_id).mul h2)

-- The unskilled marginal product is nondecreasing on `(0, 1)`.
private theorem hn_monotoneOn : MonotoneOn E.hn (Ioo 0 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  have hc := E.output_strictConcaveOn.concaveOn
  have h1 := hc.slope_le_deriv ha hb hlt (differentiableAt_output ha)
  have h2 := hc.deriv_le_slope ha hb hlt (differentiableAt_output hb)
  rw [slope_def_field] at h1 h2
  have hba : 0 < b - a := sub_pos.mpr hlt
  set s := (E.output b - E.output a) / (b - a) with hs
  have hsb : E.output b - E.output a = (b - a) * s := by rw [hs]; field_simp
  change E.output a - a * deriv E.output a ≤ E.output b - b * deriv E.output b
  nlinarith [mul_le_mul_of_nonneg_left h2 hba.le, mul_nonneg ha.1.le (sub_nonneg.mpr (h2.trans h1))]

-- The skilled marginal product is nonincreasing on `(0, 1)`.
private theorem hs_antitoneOn : AntitoneOn E.hs (Ioo 0 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  have hc := E.output_strictConcaveOn.concaveOn
  have h1 := hc.slope_le_deriv ha hb hlt (differentiableAt_output ha)
  have h2 := hc.deriv_le_slope ha hb hlt (differentiableAt_output hb)
  rw [slope_def_field] at h1 h2
  have hba : 0 < b - a := sub_pos.mpr hlt
  set s := (E.output b - E.output a) / (b - a) with hs
  have hsb : E.output b - E.output a = (b - a) * s := by rw [hs]; field_simp
  change E.output b + (1 - b) * deriv E.output b ≤ E.output a + (1 - a) * deriv E.output a
  nlinarith [mul_le_mul_of_nonneg_left h1 hba.le,
    mul_nonneg (sub_nonneg.mpr hb.2.le) (sub_nonneg.mpr (h2.trans h1))]

private theorem clamp_mem (l : ℝ) : max E.lamLow (min l E.lamBar) ∈ Icc E.lamLow E.lamBar :=
  ⟨le_max_left _ _, max_le E.lamLow_mem.2.le (min_le_right _ _)⟩

private theorem Icc_lamLow_subset : Icc E.lamLow E.lamBar ⊆ Ioo 0 1 := fun _ hc =>
  ⟨E.lamLow_mem.1.trans_le hc.1, hc.2.trans_lt E.lamBar_mem.2⟩

private theorem clamp_monotone : Monotone fun l : ℝ => max E.lamLow (min l E.lamBar) :=
  fun _ _ hab => max_le_max le_rfl (min_le_min_right _ hab)

private theorem wageUnskilled_eq (l : ℝ) :
    E.wageUnskilled l = E.hn (max E.lamLow (min l E.lamBar)) := by
  have hlow := E.lamLow_mem
  unfold wageUnskilled
  split_ifs with h1 h2
  · rw [min_eq_left (h1.trans hlow.2.le), max_eq_left h1]
    exact E.marginalUnskilled_lamLow.symm
  · rw [min_eq_left h2.le, max_eq_right (not_le.mp h1).le]
  · rw [min_eq_right (not_lt.mp h2), max_eq_right hlow.2.le]

private theorem wageSkilled_eq (l : ℝ) :
    E.wageSkilled l = E.hs (max E.lamLow (min l E.lamBar)) := by
  have hlow := E.lamLow_mem
  unfold wageSkilled
  split_ifs with h1 h2
  · rw [min_eq_left (h1.trans hlow.2.le), max_eq_left h1]
  · rw [min_eq_left h2.le, max_eq_right (not_le.mp h1).le]
  · rw [min_eq_right (not_lt.mp h2), max_eq_right hlow.2.le]

private theorem monotone_wageUnskilled : Monotone E.wageUnskilled := fun a b hab => by
  rw [wageUnskilled_eq, wageUnskilled_eq]
  exact hn_monotoneOn (Icc_lamLow_subset (clamp_mem a)) (Icc_lamLow_subset (clamp_mem b))
    (clamp_monotone hab)

private theorem antitone_wageSkilled : Antitone E.wageSkilled := fun a b hab => by
  rw [wageSkilled_eq, wageSkilled_eq]
  exact hs_antitoneOn (Icc_lamLow_subset (clamp_mem a)) (Icc_lamLow_subset (clamp_mem b))
    (clamp_monotone hab)

private theorem continuous_clamp : Continuous fun l : ℝ => max E.lamLow (min l E.lamBar) := by
  fun_prop

private theorem continuous_wageUnskilled : Continuous E.wageUnskilled := by
  have h : E.wageUnskilled = E.hn ∘ fun l => max E.lamLow (min l E.lamBar) :=
    funext wageUnskilled_eq
  rw [h]
  exact continuousOn_hn.comp_continuous continuous_clamp
    fun l => Icc_lamLow_subset (clamp_mem l)

private theorem continuous_wageSkilled : Continuous E.wageSkilled := by
  have h : E.wageSkilled = E.hs ∘ fun l => max E.lamLow (min l E.lamBar) :=
    funext wageSkilled_eq
  rw [h]
  exact continuousOn_hs.comp_continuous continuous_clamp
    fun l => Icc_lamLow_subset (clamp_mem l)

private theorem continuous_benefit : Continuous E.benefit :=
  (E.V_contDiff.continuous.comp continuous_wageSkilled).sub
    (E.V_contDiff.continuous.comp continuous_wageUnskilled)

private theorem antitone_benefit : Antitone E.benefit := fun a b hab => by
  have h1 := E.V_strictMono.monotone (antitone_wageSkilled (E := E) hab)
  have h2 := E.V_strictMono.monotone (monotone_wageUnskilled (E := E) hab)
  unfold benefit
  linarith

private theorem benefit_nonneg (l : ℝ) : 0 ≤ E.benefit l := by
  have hw : E.wageUnskilled l ≤ E.wageSkilled l := by
    rw [wageUnskilled_eq, wageSkilled_eq]
    have hc := clamp_mem (E := E) l
    have hbar : E.lamBar ∈ Ioo (0 : ℝ) 1 := E.lamBar_mem
    calc E.hn (max E.lamLow (min l E.lamBar)) ≤ E.hn E.lamBar :=
          hn_monotoneOn (Icc_lamLow_subset hc) hbar hc.2
      _ = E.hs E.lamBar := E.marginalUnskilled_lamBar
      _ ≤ E.hs (max E.lamLow (min l E.lamBar)) := hs_antitoneOn (Icc_lamLow_subset hc) hbar hc.2
  have := E.V_strictMono.monotone hw
  unfold benefit
  linarith

-- At skill ratios from `λ̄` on, the two wages agree and education brings no benefit.
theorem benefit_eq_zero_of_le {l : ℝ} (hl : E.lamBar ≤ l) : E.benefit l = 0 := by
  unfold benefit
  rw [wageSkilled_eq, wageUnskilled_eq, min_eq_right hl, max_eq_right E.lamLow_mem.2.le]
  have h : E.hs E.lamBar = E.hn E.lamBar := E.marginalUnskilled_lamBar.symm
  rw [h, sub_self]

private theorem strictMono_sacrifice (w : ℝ) : StrictMono (E.sacrifice w) := fun x y hxy => by
  have := E.U_strictMono (show w - y < w - x by linarith)
  unfold sacrifice
  linarith

private theorem continuous_sacrifice (w : ℝ) : Continuous (E.sacrifice w) :=
  continuous_const.sub (E.U_contDiff.continuous.comp (continuous_const.sub continuous_id))

private theorem sacrifice_zero (w : ℝ) : E.sacrifice w 0 = 0 := by simp [sacrifice]

-- A strictly increasing concave utility makes the sacrifice unbounded in the cost.
private theorem exists_le_sacrifice (w b : ℝ) : ∃ x, 0 ≤ x ∧ b ≤ E.sacrifice w x := by
  set d := E.U w - E.U (w - 1) with hd_def
  have hd : 0 < d := sub_pos.mpr (E.U_strictMono (by linarith))
  set x := max 2 (b / d + 2) with hx_def
  have hx2 : 2 ≤ x := le_max_left _ _
  have hxb : b / d + 2 ≤ x := le_max_right _ _
  refine ⟨x, by linarith, ?_⟩
  have key := E.U_strictConcaveOn.concaveOn.slope_anti_adjacent (mem_univ (w - x)) (mem_univ w)
    (show w - x < w - 1 by linarith) (show w - 1 < w by linarith)
  rw [show w - (w - 1) = 1 by ring, div_one, show w - 1 - (w - x) = x - 1 by ring,
    le_div_iff₀ (by linarith)] at key
  have hbd : b ≤ d * (x - 1) := by
    have : b / d ≤ x - 1 := by linarith
    rwa [div_le_iff₀ hd, mul_comm] at this
  unfold sacrifice
  nlinarith

private theorem threshold_spec (w : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ E.threshold w b ∧ E.sacrifice w (E.threshold w b) = b := by
  obtain ⟨X, hX0, hXb⟩ := exists_le_sacrifice (E := E) w b
  obtain ⟨x0, hx0, hx0b⟩ : b ∈ E.sacrifice w '' Icc 0 X :=
    intermediate_value_Icc hX0 (continuous_sacrifice w).continuousOn
      ⟨by rw [sacrifice_zero]; exact hb, hXb⟩
  have hset : {x | 0 ≤ x ∧ b ≤ E.sacrifice w x} = Ici x0 := by
    ext x
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨-, hx⟩
      rw [← hx0b] at hx
      exact (strictMono_sacrifice w).le_iff_le.mp hx
    · intro hx
      exact ⟨hx0.1.trans hx, hx0b ▸ (strictMono_sacrifice w).monotone hx⟩
  have h : E.threshold w b = x0 := by
    unfold threshold
    rw [hset, csInf_Ici]
  rw [h]
  exact ⟨hx0.1, hx0b⟩

private theorem Iio_threshold (w : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Iio (E.threshold w b) = {x | E.sacrifice w x < b} := by
  ext x
  simp only [mem_Iio, mem_ofPred_eq]
  conv_rhs => rw [← (threshold_spec (E := E) w hb).2]
  exact (strictMono_sacrifice w).lt_iff_lt.symm

private theorem Iic_threshold (w : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Iic (E.threshold w b) = {x | E.sacrifice w x ≤ b} := by
  ext x
  simp only [mem_Iic, mem_ofPred_eq]
  conv_rhs => rw [← (threshold_spec (E := E) w hb).2]
  exact (strictMono_sacrifice w).le_iff_le.symm

private theorem strictInvestors_eq (l l' : ℝ) :
    E.strictInvestors l l' =
      (1 - l) * (E.costLaw {x | E.sacrifice (E.wageUnskilled l) x < E.benefit l'}).toReal +
        l * (E.costLaw {x | E.sacrifice (E.wageSkilled l) x < E.benefit l'}).toReal := by
  unfold strictInvestors cdfLt thresholdUnskilled thresholdSkilled
  rw [Iio_threshold _ (benefit_nonneg l'), Iio_threshold _ (benefit_nonneg l')]

private theorem willingInvestors_eq (l l' : ℝ) :
    E.strictInvestors l l' + E.indifferentUnskilled l l' + E.indifferentSkilled l l' =
      (1 - l) * (E.costLaw {x | E.sacrifice (E.wageUnskilled l) x ≤ E.benefit l'}).toReal +
        l * (E.costLaw {x | E.sacrifice (E.wageSkilled l) x ≤ E.benefit l'}).toReal := by
  unfold strictInvestors indifferentUnskilled indifferentSkilled cdfLt cdf thresholdUnskilled
    thresholdSkilled
  rw [Iic_threshold _ (benefit_nonneg l'), Iic_threshold _ (benefit_nonneg l')]
  ring

private theorem cdfLt_le_cdf (x : ℝ) : E.cdfLt x ≤ E.cdf x :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Iio_subset_Iic_self)

private theorem cdf_le_one (x : ℝ) : E.cdf x ≤ 1 := by
  unfold cdf
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)

private theorem cdfLt_nonneg (x : ℝ) : 0 ≤ E.cdfLt x := ENNReal.toReal_nonneg

end Lemmas

section Continuity

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {C B : ℝ → ℝ}

-- For finite `μ` and continuous nonincreasing `B`, the measure of `{x | C x < B l'}` is
-- nonincreasing and right-continuous in `l'`: for `l'` slightly above `l` it is close to its value
-- at `l`.
private theorem measure_lt_rightCont (hB : Continuous B) (hBa : Antitone B) (l : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ l' ∈ Icc l (l + η),
      (μ {x | C x < B l}).toReal - ε < (μ {x | C x < B l'}).toReal := by
  set s : ℕ → Set ℝ := fun k => {x | C x < B (l + 1 / ((k : ℝ) + 1))} with hs_def
  have hmono : Monotone s := by
    intro i j hij x hx
    simp only [hs_def, mem_ofPred_eq] at hx ⊢
    refine hx.trans_le (hBa ?_)
    gcongr
  have hlim : Tendsto (fun k : ℕ => B (l + 1 / ((k : ℝ) + 1))) atTop (𝓝 (B l)) := by
    have h0 : Tendsto (fun k : ℕ => l + 1 / ((k : ℝ) + 1)) atTop (𝓝 l) := by
      simpa using (tendsto_const_nhds (x := l)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact (hB.tendsto l).comp h0
  have hunion : (⋃ k, s k) = {x | C x < B l} := by
    ext x
    simp only [hs_def, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      exact hk.trans_le (hBa (le_add_of_nonneg_right (by positivity)))
    · intro hx
      exact (hlim.eventually (lt_mem_nhds hx)).exists
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hunion] at ht
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
  obtain ⟨k, hk⟩ := (ht'.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  refine ⟨1 / ((k : ℝ) + 1), by positivity, fun l' hl' => hk.trans_le ?_⟩
  refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun x hx => ?_)
  exact (show C x < B (l + 1 / ((k : ℝ) + 1)) from hx).trans_le (hBa hl'.2)

-- For finite `μ`, continuous `C` and continuous nonincreasing `B`, the measure of
-- `{x | C x ≤ B l'}` is left-continuous in `l'`: for `l'` slightly below `l` it is close to its
-- value at `l`.
private theorem measure_le_leftCont (hC : Continuous C) (hB : Continuous B) (hBa : Antitone B)
    (l : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ l' ∈ Icc (l - η) l,
      (μ {x | C x ≤ B l'}).toReal < (μ {x | C x ≤ B l}).toReal + ε := by
  set s : ℕ → Set ℝ := fun k => {x | C x ≤ B (l - 1 / ((k : ℝ) + 1))} with hs_def
  have hanti : Antitone s := by
    intro i j hij x hx
    simp only [hs_def, mem_ofPred_eq] at hx ⊢
    refine hx.trans (hBa ?_)
    gcongr
  have hlim : Tendsto (fun k : ℕ => B (l - 1 / ((k : ℝ) + 1))) atTop (𝓝 (B l)) := by
    have h0 : Tendsto (fun k : ℕ => l - 1 / ((k : ℝ) + 1)) atTop (𝓝 l) := by
      simpa using (tendsto_const_nhds (x := l)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact (hB.tendsto l).comp h0
  have hinter : (⋂ k, s k) = {x | C x ≤ B l} := by
    ext x
    simp only [hs_def, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hx
      exact ge_of_tendsto' hlim hx
    · intro hx k
      exact hx.trans (hBa (sub_le_self _ (by positivity)))
  have hmeas : ∀ k, NullMeasurableSet (s k) μ := fun k =>
    (measurableSet_le hC.measurable measurable_const).nullMeasurableSet
  have ht := tendsto_measure_iInter_atTop (μ := μ) hmeas hanti ⟨0, measure_ne_top μ _⟩
  rw [hinter] at ht
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
  obtain ⟨k, hk⟩ := (ht'.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  refine ⟨1 / ((k : ℝ) + 1), by positivity, fun l' hl' => lt_of_le_of_lt ?_ hk⟩
  refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun x hx => ?_)
  exact (show C x ≤ B l' from hx).trans (hBa hl'.1)

end Continuity

section Equilibrium

variable {E}

private theorem strictInvestors_antitone {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    Antitone (E.strictInvestors l) := fun a b hab => by
  rw [strictInvestors_eq, strictInvestors_eq]
  have hB := antitone_benefit (E := E) hab
  have h1 : (E.costLaw {x | E.sacrifice (E.wageUnskilled l) x < E.benefit b}).toReal ≤
      (E.costLaw {x | E.sacrifice (E.wageUnskilled l) x < E.benefit a}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => lt_of_lt_of_le hx hB)
  have h2 : (E.costLaw {x | E.sacrifice (E.wageSkilled l) x < E.benefit b}).toReal ≤
      (E.costLaw {x | E.sacrifice (E.wageSkilled l) x < E.benefit a}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => lt_of_lt_of_le hx hB)
  have h1l : 0 ≤ 1 - l := sub_nonneg.mpr hl.2
  nlinarith [mul_le_mul_of_nonneg_left h1 h1l, mul_le_mul_of_nonneg_left h2 hl.1]

private theorem willingInvestors_antitone {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    Antitone fun l' => E.strictInvestors l l' + E.indifferentUnskilled l l' +
      E.indifferentSkilled l l' := fun a b hab => by
  simp only [willingInvestors_eq]
  have hB := antitone_benefit (E := E) hab
  have h1 : (E.costLaw {x | E.sacrifice (E.wageUnskilled l) x ≤ E.benefit b}).toReal ≤
      (E.costLaw {x | E.sacrifice (E.wageUnskilled l) x ≤ E.benefit a}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => le_trans hx hB)
  have h2 : (E.costLaw {x | E.sacrifice (E.wageSkilled l) x ≤ E.benefit b}).toReal ≤
      (E.costLaw {x | E.sacrifice (E.wageSkilled l) x ≤ E.benefit a}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => le_trans hx hB)
  have h1l : 0 ≤ 1 - l := sub_nonneg.mpr hl.2
  nlinarith [mul_le_mul_of_nonneg_left h1 h1l, mul_le_mul_of_nonneg_left h2 hl.1]

private theorem indifferentUnskilled_nonneg {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (l' : ℝ) :
    0 ≤ E.indifferentUnskilled l l' :=
  mul_nonneg (sub_nonneg.mpr hl.2) (sub_nonneg.mpr (cdfLt_le_cdf _))

private theorem indifferentSkilled_nonneg {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (l' : ℝ) :
    0 ≤ E.indifferentSkilled l l' :=
  mul_nonneg hl.1 (sub_nonneg.mpr (cdfLt_le_cdf _))

private theorem strictInvestors_nonneg {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (l' : ℝ) :
    0 ≤ E.strictInvestors l l' :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hl.2) (cdfLt_nonneg _))
    (mul_nonneg hl.1 (cdfLt_nonneg _))

private theorem willingInvestors_le_one {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (l' : ℝ) :
    E.strictInvestors l l' + E.indifferentUnskilled l l' + E.indifferentSkilled l l' ≤ 1 := by
  have h : E.strictInvestors l l' + E.indifferentUnskilled l l' + E.indifferentSkilled l l' =
      (1 - l) * E.cdf (E.thresholdUnskilled l l') + l * E.cdf (E.thresholdSkilled l l') := by
    unfold strictInvestors indifferentUnskilled indifferentSkilled
    ring
  rw [h]
  have h1 := cdf_le_one (E := E) (E.thresholdUnskilled l l')
  have h2 := cdf_le_one (E := E) (E.thresholdSkilled l l')
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hl.2), mul_le_mul_of_nonneg_left h2 hl.1]

-- A skill ratio between the two envelopes is a competitive equilibrium skill ratio.
private theorem isCompetitiveEquilibrium_of_mem {l l' : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (h1 : E.strictInvestors l l' ≤ l')
    (h2 : l' ≤ E.strictInvestors l l' + E.indifferentUnskilled l l' +
      E.indifferentSkilled l l') :
    E.IsCompetitiveEquilibrium l l' := by
  set i := E.indifferentUnskilled l l' + E.indifferentSkilled l l' with hi
  have hi0 : 0 ≤ i :=
    add_nonneg (indifferentUnskilled_nonneg hl l') (indifferentSkilled_nonneg hl l')
  rcases eq_or_lt_of_le hi0 with hi0' | hipos
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [zero_mul, add_zero]
    linarith
  · set t := (l' - E.strictInvestors l l') / i with ht
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h1) hipos.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hipos]; linarith
    refine ⟨t, ⟨ht0, ht1⟩, t, ⟨ht0, ht1⟩, ?_⟩
    have : t * i = l' - E.strictInvestors l l' := by rw [ht]; field_simp
    linarith

-- Existence: the supremum of the anticipated skill ratios that do not exceed the measure of the
-- households willing to invest is a competitive equilibrium skill ratio.
private theorem exists_isCompetitiveEquilibrium' {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ∃ l', E.IsCompetitiveEquilibrium l l' := by
  set lo := E.strictInvestors l with hlo
  set hi := fun l' => E.strictInvestors l l' + E.indifferentUnskilled l l' +
    E.indifferentSkilled l l' with hhi
  set CN := E.sacrifice (E.wageUnskilled l)
  set CS := E.sacrifice (E.wageSkilled l)
  have hBc := continuous_benefit (E := E)
  have hBa := antitone_benefit (E := E)
  -- the right continuity of `lo` and the left continuity of `hi`
  have hloR : ∀ a, ∀ ε > 0, ∃ η > 0, ∀ l' ∈ Icc a (a + η), lo a - ε < lo l' := by
    intro a ε hε
    obtain ⟨η₁, hη₁, h₁⟩ := measure_lt_rightCont (μ := E.costLaw) (C := CN) hBc hBa a hε
    obtain ⟨η₂, hη₂, h₂⟩ := measure_lt_rightCont (μ := E.costLaw) (C := CS) hBc hBa a hε
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun l' hl' => ?_⟩
    have e1 := h₁ l' ⟨hl'.1, hl'.2.trans (by gcongr; exact min_le_left _ _)⟩
    have e2 := h₂ l' ⟨hl'.1, hl'.2.trans (by gcongr; exact min_le_right _ _)⟩
    simp only [hlo, strictInvestors_eq]
    nlinarith [mul_le_mul_of_nonneg_left e1.le (sub_nonneg.mpr hl.2),
      mul_le_mul_of_nonneg_left e2.le hl.1]
  have hhiL : ∀ a, ∀ ε > 0, ∃ η > 0, ∀ l' ∈ Icc (a - η) a, hi l' < hi a + ε := by
    intro a ε hε
    obtain ⟨η₁, hη₁, h₁⟩ := measure_le_leftCont (μ := E.costLaw) (C := CN)
      (continuous_sacrifice _) hBc hBa a hε
    obtain ⟨η₂, hη₂, h₂⟩ := measure_le_leftCont (μ := E.costLaw) (C := CS)
      (continuous_sacrifice _) hBc hBa a hε
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun l' hl' => ?_⟩
    have e1 := h₁ l' ⟨le_trans (by gcongr; exact min_le_left _ _) hl'.1, hl'.2⟩
    have e2 := h₂ l' ⟨le_trans (by gcongr; exact min_le_right _ _) hl'.1, hl'.2⟩
    simp only [hhi, willingInvestors_eq]
    nlinarith [mul_le_mul_of_nonneg_left e1.le (sub_nonneg.mpr hl.2),
      mul_le_mul_of_nonneg_left e2.le hl.1]
  have hlo_hi : ∀ l', lo l' ≤ hi l' := fun l' => by
    simp only [hlo, hhi]
    linarith [indifferentUnskilled_nonneg (E := E) hl l', indifferentSkilled_nonneg (E := E) hl l']
  have hhi_anti : Antitone hi := willingInvestors_antitone hl
  have hlo_anti : Antitone lo := strictInvestors_antitone hl
  set T := {a | a ∈ Icc (0 : ℝ) 1 ∧ a ≤ hi a} with hT
  have hT0 : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩,
    (strictInvestors_nonneg hl 0).trans (hlo_hi 0)⟩
  have hTbdd : BddAbove T := ⟨1, fun a ha => ha.1.2⟩
  set s := sSup T with hs
  have hs0 : 0 ≤ s := le_csSup hTbdd hT0
  have hs1 : s ≤ 1 := csSup_le ⟨0, hT0⟩ fun a ha => ha.1.2
  -- `s ≤ hi s`
  have h1 : s ≤ hi s := by
    by_contra hcon
    rw [not_le] at hcon
    set d := s - hi s with hd
    have hdpos : 0 < d := by linarith
    obtain ⟨η, hη, hη'⟩ := hhiL s (d / 2) (by linarith)
    obtain ⟨a, haT, ha⟩ := exists_lt_of_lt_csSup ⟨0, hT0⟩
      (show s - min η (d / 2) < s by linarith [lt_min hη (half_pos hdpos)])
    have has : a ≤ s := le_csSup hTbdd haT
    have e := hη' a ⟨by linarith [min_le_left η (d / 2)], has⟩
    have : a ≤ hi a := haT.2
    linarith [min_le_right η (d / 2)]
  -- `lo s ≤ s`
  have h2 : lo s ≤ s := by
    by_contra hcon
    rw [not_le] at hcon
    set d := lo s - s with hd
    have hdpos : 0 < d := by linarith
    have hs1' : s < 1 := by
      have : lo s ≤ 1 := (hlo_hi s).trans (willingInvestors_le_one hl s)
      linarith
    obtain ⟨η, hη, hη'⟩ := hloR s (d / 2) (by linarith)
    set δ := min η (min (d / 4) ((1 - s) / 2)) with hδ
    have hδpos : 0 < δ := lt_min hη (lt_min (by linarith) (by linarith))
    have hδη : δ ≤ η := min_le_left _ _
    have hδd : δ ≤ d / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ1 : δ ≤ (1 - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have e := hη' (s + δ) ⟨by linarith, by linarith⟩
    have hmem : s + δ ∈ T := ⟨⟨by linarith, by linarith⟩, by linarith [hlo_hi (s + δ)]⟩
    have := le_csSup hTbdd hmem
    linarith
  exact ⟨s, isCompetitiveEquilibrium_of_mem hl h2 h1⟩

-- Under (A1), every competitive equilibrium skill ratio is below `λ̄`.
private theorem lt_lamBar_of_isCompetitiveEquilibrium (hA1 : E.A1) {l l' : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) (h : E.IsCompetitiveEquilibrium l l') : l' < E.lamBar := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨α, hα, β, hβ, hl'⟩ := h
  have hB : E.benefit l' = 0 := benefit_eq_zero_of_le hcon
  have hup : l' ≤ E.strictInvestors l l' + E.indifferentUnskilled l l' +
      E.indifferentSkilled l l' := by
    linarith [mul_le_mul_of_nonneg_right hα.2 (indifferentUnskilled_nonneg (E := E) hl l'),
      mul_le_mul_of_nonneg_right hβ.2 (indifferentSkilled_nonneg (E := E) hl l')]
  rw [willingInvestors_eq, hB] at hup
  have hset : ∀ w, {x | E.sacrifice w x ≤ 0} = Iic 0 := fun w => by
    ext x
    simp only [mem_ofPred_eq, mem_Iic]
    have h := (strictMono_sacrifice (E := E) w).le_iff_le (a := x) (b := 0)
    rwa [sacrifice_zero] at h
  rw [hset, hset] at hup
  have : (E.costLaw (Iic 0)).toReal = E.cdf 0 := rfl
  have hA : E.cdf 0 < E.lamBar := hA1
  nlinarith

-- Without mass points, the competitive equilibrium skill ratio is unique.
private theorem unique_of_nullSingleton [NullSingletonClass E.costLaw] {l l₁ l₂ : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) (h₁ : E.IsCompetitiveEquilibrium l l₁)
    (h₂ : E.IsCompetitiveEquilibrium l l₂) : l₁ = l₂ := by
  have hcdf : ∀ x, E.cdf x = E.cdfLt x := fun x => by
    unfold cdf cdfLt
    rw [← Iio_union_right, measure_union (by simp) (measurableSet_singleton x),
      measure_singleton x, add_zero]
  have hfix : ∀ l', E.IsCompetitiveEquilibrium l l' → l' = E.strictInvestors l l' := by
    rintro l' ⟨α, -, β, -, h⟩
    simp only [indifferentUnskilled, indifferentSkilled, hcdf, sub_self, mul_zero, add_zero] at h
    exact h
  have e₁ := hfix l₁ h₁
  have e₂ := hfix l₂ h₂
  have hanti := strictInvestors_antitone (E := E) hl
  rcases lt_trichotomy l₁ l₂ with hlt | heq | hgt
  · have := hanti hlt.le
    linarith
  · exact heq
  · have := hanti hgt.le
    linarith

end Equilibrium

/-- **The next generation's competitive equilibrium skill ratio.** In a two-occupation economy
with random education costs, let the current skill ratio $\lambda$ lie in $[0, 1]$. A competitive
equilibrium skill ratio given $\lambda$ exists. Under condition (A1), every competitive equilibrium
skill ratio given $\lambda$ is below $\bar\lambda$, the skill ratio at which the two marginal
products agree. If the law of education costs has no mass points, the competitive equilibrium skill
ratio given $\lambda$ is unique.

Source: derived here, for Lemma 1 of D. Mookherjee and S. Napel, "Intergenerational mobility and
macroeconomic history dependence", *Journal of Economic Theory* 137(1):49–78, 2007,
https://doi.org/10.1016/j.jet.2006.03.015 (the publisher's typeset accepted article, marked
"article in press"), Section 2, with footnote 10, and its proof in the Appendix. Lemma 1 is stated
there under (A1), with existence, the bound and uniqueness for every cost distribution with finitely
many mass points. -/
theorem exists_isCompetitiveEquilibrium_and_lt_and_unique (E : TwoOccupationEconomy) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) :
    (∃ l', E.IsCompetitiveEquilibrium l l') ∧
      (E.A1 → ∀ l', E.IsCompetitiveEquilibrium l l' → l' < E.lamBar) ∧
      (NullSingletonClass E.costLaw → ∃! l', E.IsCompetitiveEquilibrium l l') := by
  refine ⟨exists_isCompetitiveEquilibrium' hl,
    fun hA1 l' h => lt_lamBar_of_isCompetitiveEquilibrium hA1 hl h, fun hna => ?_⟩
  obtain ⟨l', hl'⟩ := exists_isCompetitiveEquilibrium' (E := E) hl
  exact ⟨l', hl', fun l'' hl'' => unique_of_nullSingleton hl hl'' hl'⟩

end TwoOccupationEconomy

end MathlibExt.Economics.OccupationalMobility
