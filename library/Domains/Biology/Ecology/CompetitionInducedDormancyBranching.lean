/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.CompetitionInducedDormancyBranching.GaussianAnalysis
public import Domains.Biology.Ecology.CompetitionInducedDormancyBranching.GaussianWindows
public import Domains.Biology.Ecology.CompetitionInducedDormancyBranching.ScalarEstimates
public import Domains.Biology.Ecology.CompetitionInducedDormancyBranching.TraitCoordinates
public import Domains.Biology.Ecology.CompetitionInducedDormancyBranching.WidthHistory
public import Domains.Biology.Ecology.SingularStrategyClassificationBranchingPoint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Bounded
import MathlibExt.Analysis.ODE.ScalarAutonomous
import MathlibExt.LinearAlgebra.SymmetricQuadraticIncrement
import MathlibExt.Probability.GeometricHittingBlocks
import MathlibExt.Probability.MarkovChainFinitePaths
import MathlibExt.Topology.Semicontinuity.BergeMaximum

/-!
# Competition-induced dormancy and evolutionary branching

For positive Gaussian widths `a`, `b`, `p`, resuscitation rate `σ > 0`, birth-mutation factor
`0 < m ≤ 1`, and mutation scale `ρ > 0`, suppose `1 / p ^ 2 < 1 / b ^ 2`. Then zero is singular,
and canonical trajectories from sufficiently close residents exist and converge to zero.

If also `0 < 1 / a ^ 2 - 1 / b ^ 2 + 1 / p ^ 2`, then for every sufficiently small neighborhood
and sufficiently small mutation step, a polymorphic evolution sequence exists and branches there
with probability one under every such law. Without dormancy the criterion is `a < b`, a strictly
smaller range of competition widths.

## References

* [J. Blath, T. Paul, A. Tóbiás and M. Wilke Berenguer, *The impact of dormancy on evolutionary
  branching* (Theorem 3.2; arXiv v1, §§2.2–2.3 and Theorem 3.1)][blath2024dormancybranching].
* [N. Champagnat and S. Méléard, *Polymorphic evolution sequence and evolutionary branching*
  (Definition 4.9 and Theorem 4.10, read in the preprint)][champagnat2011polymorphic].
  Journal-edition locator: Definition 4.9 and Theorem 4.10 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted
open scoped NNReal ENNReal

attribute [local instance] instTraitListMeasurableSpace

/-- The Gaussian birth rate $\lambda_b(x) = \exp(-x^2/(2b^2))$ with width $b$; natural mortality
is zero. -/
noncomputable def birth (b x : ℝ) : ℝ := Real.exp (-x ^ 2 / (2 * b ^ 2))

/-- The Gaussian competition kernel $\alpha_a(x, y) = \exp(-(x - y)^2/(2a^2))$ with width $a$. -/
noncomputable def competition (a x y : ℝ) : ℝ :=
  Real.exp (-(x - y) ^ 2 / (2 * a ^ 2))

/-- The probability $\exp(-q x^2/2)$ of death rather than dormancy at a competition event, a
probability for $q \ge 0$. For $q = 1/p^2$ dormancy has exponent $r = 2$; $q = 0$ removes
dormancy. -/
noncomputable def competitionDeathProbability (q x : ℝ) : ℝ := Real.exp (-q * x ^ 2 / 2)

/-- The active monomorphic equilibrium density $\bar n(x) = \lambda_b(x)/\exp(-q x^2/2)$, with
dormant death zero. -/
noncomputable def activeMonomorphic (b q x : ℝ) : ℝ := birth b x / competitionDeathProbability q x

/-- The invasion fitness of a mutant $y$ against a resident $x$, resident first:
$f(x, y) = \lambda_b(y) - \alpha_a(y, x)\,\bar n(x)\exp(-q y^2/2)$. -/
noncomputable def invasionFitness (b a q x y : ℝ) : ℝ :=
  birth b y - competition a y x * activeMonomorphic b q x * competitionDeathProbability q y

/-- The ecological equilibrium potential of densities $n$ on a finite list of traits
$x_1, \dots, x_k$:
$\frac12 \sum_{i,j} n_i\,\alpha_a(x_i, x_j)\,n_j - \sum_i \bar n(x_i)\,n_i$. -/
noncomputable def equilibriumPotential (b a q : ℝ) (s : List ℝ)
    (n : Fin s.length → ℝ) : ℝ :=
  (∑ i, ∑ j, n i * competition a (s.get i) (s.get j) * n j) / 2 -
    ∑ i, activeMonomorphic b q (s.get i) * n i

/-- The equilibrium densities: a minimizer of the equilibrium potential over densities $n \ge 0$,
chosen when one exists, and $0$ when none exists. -/
noncomputable def equilibrium (b a q : ℝ) (s : List ℝ) : Fin s.length → ℝ := by
  classical
  exact if h : ∃ n : Fin s.length → ℝ,
      (∀ i, 0 ≤ n i) ∧ IsMinOn (equilibriumPotential b a q s) {n | ∀ i, 0 ≤ n i} n then
    h.choose else fun _ => 0

/-- The settled traits: merge repeated traits, then retain those with positive density in the
equilibrium. -/
noncomputable def settledTraits (b a q : ℝ) (s : List ℝ) : List ℝ := by
  classical
  let t := s.dedup
  exact ((List.ofFn fun i : Fin t.length => (t.get i, equilibrium b a q t i)).filter
    (fun z => 0 < z.2)).map Prod.fst

/-- The mutation-step law $M_x$ at a resident $x$: $N(0, \rho^2)$ conditioned on
$x + h \in [-2, 2]$, as required by the compact-trait mutation-kernel hypothesis. -/
noncomputable def mutationLaw (ρ : ℝ≥0) (x : ℝ) : Measure ℝ :=
  let μ := (gaussianReal 0 (ρ ^ 2)).restrict (Set.Icc (-2 - x) (2 - x))
  (μ Set.univ)⁻¹ • μ

/-- The birth-mutation intensity $m\,\lambda_b(x_i)\,n_i$ of resident $i$, with $n$ the equilibrium
densities of the traits. -/
noncomputable def mutationIntensity (b a q m : ℝ) (s : List ℝ) (i : Fin s.length) : ℝ :=
  m * birth b (s.get i) * equilibrium b a q s i

/-- One mutation attempt of the limiting polymorphic evolution sequence, failed invasions included
as self transitions. When the total intensity is positive, resident $i$ is chosen with
probability proportional to its intensity, a step $h$ is drawn from the mutation law at $x_i$,
and the mutant is $y = x_i + \varepsilon h$. With
$f = \lambda_b(y) - \exp(-q y^2/2) \sum_j \alpha_a(y, x_j)\,n_j$ and survival probability
$u = \min(1, \max(0, f/\lambda_b(y)))$, the new state is the settled traits of the residents
plus $y$ with probability $u$, and the state is kept otherwise. When the total intensity is
not positive, the state is kept. -/
noncomputable def mutationStep (b a q m : ℝ) (ρ : ℝ≥0) (ε : ℝ)
    (s : List ℝ) : Measure (List ℝ) := by
  classical
  let total := ∑ i, mutationIntensity b a q m s i
  exact if 0 < total then
    ∑ i : Fin s.length, ENNReal.ofReal (mutationIntensity b a q m s i / total) •
      (mutationLaw ρ (s.get i)).bind (fun h =>
        let y := s.get i + ε * h
        let f := birth b y - competitionDeathProbability q y *
          ∑ j, competition a y (s.get j) * equilibrium b a q s j
        let u := max 0 (min 1 (f / birth b y))
        ENNReal.ofReal u • Measure.dirac (settledTraits b a q (s ++ [y])) +
          ENNReal.ofReal (1 - u) • Measure.dirac s)
  else Measure.dirac s

/-- The law of the mutation-attempt skeleton of the PES: a probability law on paths of trait
lists that almost surely starts at $[x]$ and has states listing distinct traits in $[-2, 2]$,
and whose next state, given the whole history, has the law of the mutation step (with
$b, a, q, m, \rho, \varepsilon$) at the current state. -/
def IsPolymorphicEvolutionSequence (P : Measure (ℕ → List ℝ)) (b a q m : ℝ)
    (ρ : ℝ≥0) (ε x : ℝ) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ᵐ z ∂P, z 0 = [x] ∧ ∀ n, (z n).Nodup ∧ ∀ y ∈ z n, y ∈ Set.Icc (-2) 2) ∧
  (∀ n : ℕ,
    Measure.map (fun z : ℕ → List ℝ => (fun i : Fin (n + 1) => z i, z (n + 1))) P =
      (Measure.map (fun z : ℕ → List ℝ => fun i : Fin (n + 1) => z i) P).bind
        (fun h => (mutationStep b a q m ρ ε (h ⟨n, Nat.lt_succ_self n⟩)).map
          (fun s => (h, s))))

/-- The velocity of the canonical equation,
$v(x) = \int h\,[h\,m\,\bar n(x)\,\partial_y f(x, x)]_+ \,dM_x(h)$, with $M_x$ the mutation law
at $x$ and $[\cdot]_+$ the positive part, following Blath, Paul, Tóbiás and Wilke Berenguer
(2024), Theorem 2.2 (numbering of arXiv:2209.01792v1). -/
noncomputable def canonicalVelocity (b a q m : ℝ) (ρ : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ h, h * max 0 (h * (m * activeMonomorphic b q x *
    fitnessGradient (invasionFitness b a q) x)) ∂mutationLaw ρ x

/-- A solution $c$ of the canonical equation on nonnegative time, starting at $x$: $c(0) = x$
and, for every $t \ge 0$, $c(t) \in [-2, 2]$ and $c'(t) = v(c(t))$, with $v$ the canonical
velocity. -/
def IsCanonicalTrajectory (b a q m : ℝ) (ρ : ℝ≥0) (x : ℝ) (c : ℝ → ℝ) : Prop :=
  c 0 = x ∧ ∀ t : ℝ, 0 ≤ t → c t ∈ Set.Icc (-2) 2 ∧
    HasDerivAt c (canonicalVelocity b a q m ρ (c t)) t

/-- Binary `η`-branching at zero: a monomorphic population becomes dimorphic with diameter
greater than `η/2`, while its support remains in `[-η,η]`, has at most two traits, and has
nondecreasing diameter. This is the mutation-skeleton form of Champagnat–Méléard,
Definition 4.9; positive holding times permit the initial index to be zero. -/
def Branches (η : ℝ) (z : ℕ → List ℝ) : Prop :=
  ∃ n₁ n₂ : ℕ, n₁ < n₂ ∧ (z n₁).length = 1 ∧ (z n₂).length = 2 ∧
    η / 2 < Metric.diam {x | x ∈ z n₂} ∧
    (∀ n ∈ Set.Icc n₁ n₂, (z n).length ≤ 2 ∧ ∀ x ∈ z n, x ∈ Set.Icc (-η) η) ∧
    MonotoneOn (fun n => Metric.diam {x | x ∈ z n}) (Set.Icc n₁ n₂)

/-- Almost-sure branching at $0$ from the resident $x$: there is $\eta_0 > 0$ such that for every
$0 < \eta < \eta_0$ there is $\varepsilon_0 > 0$, which may depend on $\eta$, such that for every
$0 < \varepsilon < \min(\varepsilon_0, 1)$ a PES law started at the monomorphic resident $x$
exists, and every such law gives $\eta$-branching at zero with probability one. -/
def BranchesLocally (b a q m : ℝ) (ρ : ℝ≥0) (x : ℝ) : Prop :=
  ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < η₀ → ∃ ε₀ > 0, ∀ ε : ℝ,
    0 < ε → ε < min ε₀ 1 →
      (∃ P : Measure (ℕ → List ℝ), IsPolymorphicEvolutionSequence P b a q m ρ ε x) ∧
      (∀ P : Measure (ℕ → List ℝ),
        IsPolymorphicEvolutionSequence P b a q m ρ ε x → P {z | Branches η z} = 1)
end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted
-- Competition depends only on the squared difference of the two traits.
private lemma competition_symm (a x y : ℝ) : competition a x y = competition a y x := by
  unfold competition
  rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring]

private lemma competition_self (a x : ℝ) : competition a x x = 1 := by simp [competition]

namespace Fitness

private theorem birthDeriv (b y : ℝ) :
    HasDerivAt (birth b) (birth b y * (-(1 / b ^ 2) * y)) y := by
  convert gaussianDeriv (-(1 / (2 * b ^ 2))) 0 y using 1
  · funext t
    unfold birth
    congr 1
    simp only [sub_zero, div_eq_mul_inv, mul_inv_rev]
    ring
  · unfold birth
    simp only [sub_zero, div_eq_mul_inv, mul_inv_rev]
    congr 1 <;> congr 1 <;> ring

private theorem competitionDeriv (a x y : ℝ) :
    HasDerivAt (fun t => competition a t x)
      (competition a y x * (-(1 / a ^ 2) * (y - x))) y := by
  convert gaussianDeriv (-(1 / (2 * a ^ 2))) x y using 1
  · funext t
    unfold competition
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · unfold competition
    simp only [div_eq_mul_inv, mul_inv_rev]
    congr 1 <;> congr 1 <;> ring

private theorem deathDeriv (q y : ℝ) :
    HasDerivAt (competitionDeathProbability q)
      (competitionDeathProbability q y * (-q * y)) y := by
  convert gaussianDeriv (-q / 2) 0 y using 1
  · funext t
    unfold competitionDeathProbability
    congr 1
    simp only [sub_zero]
    ring
  · unfold competitionDeathProbability
    simp only [sub_zero]
    congr 1 <;> congr 1 <;> ring

private theorem mutantDeriv (b a q x y : ℝ) :
    HasDerivAt (invasionFitness b a q x)
      (birth b y * (-(1 / b ^ 2) * y) -
        (competition a y x * (-(1 / a ^ 2) * (y - x)) * activeMonomorphic b q x *
          competitionDeathProbability q y +
          competition a y x * activeMonomorphic b q x * (competitionDeathProbability q y *
            (-q * y)))) y :=
  (birthDeriv b y).sub (((competitionDeriv a x y).mul_const (activeMonomorphic b q x)).mul
    (deathDeriv q y))

-- The diagonal fitness gradient factors into the birth rate, a width contrast and the trait.
private theorem gradient (b a q x : ℝ) :
    fitnessGradient (invasionFitness b a q) x = birth b x * (q - 1 / b ^ 2) * x := by
  rw [fitnessGradient, (mutantDeriv b a q x x).deriv]
  have hn : competitionDeathProbability q x ≠ 0 := (Real.exp_pos _).ne'
  simp only [sub_self, mul_zero, zero_mul, zero_add, competition_self a x, one_mul,
    activeMonomorphic]
  field_simp [hn]
  ring

/-- For all real `b`, `a`, `q`, the invasion fitness is `C²`, vanishes on the diagonal,
and has zero mutant gradient at the origin. -/
theorem singular (b a q : ℝ) : IsSingular (invasionFitness b a q) 0 := by
  refine ⟨?_, ?_, by simp [gradient]⟩
  · unfold invasionFitness birth activeMonomorphic competition competitionDeathProbability birth
    fun_prop (disch := intro z; exact (Real.exp_pos _).ne')
  · intro x
    have hn : competitionDeathProbability q x ≠ 0 := (Real.exp_pos _).ne'
    simp [invasionFitness, competition, activeMonomorphic, hn]

/-- At resident and mutant trait zero, the mutant second derivative is `1 / a² - 1 / b² + q`,
with Lean’s real division convention for all real widths. -/
theorem curvature (b a q : ℝ) :
    syy (invasionFitness b a q) 0 0 = 1 / a ^ 2 - 1 / b ^ 2 + q := by
  let C (y : ℝ) := birth b y * (-(1 / b ^ 2)) +
    competition a y 0 * competitionDeathProbability q y * (1 / a ^ 2 + q)
  have hzero : activeMonomorphic b q 0 = 1 := by
    simp [activeMonomorphic, birth, competitionDeathProbability]
  have hfun : deriv (invasionFitness b a q 0) = fun y => y * C y := by
    funext y
    rw [(mutantDeriv b a q 0 y).deriv]
    simp only [C, hzero, sub_zero, mul_one]
    ring
  have hdiff : DifferentiableAt ℝ C 0 := by
    dsimp [C, birth, competition, competitionDeathProbability]
    fun_prop
  unfold syy
  rw [hfun]
  change deriv ((fun y : ℝ => y) * C) 0 = _
  rw [((hasDerivAt_id' (0 : ℝ)).mul hdiff.hasDerivAt).deriv]
  simp [C, birth, competition, competitionDeathProbability]
  ring

-- Without dormancy, positive mutant curvature is equivalent to narrower competition.
private theorem noDormancyRange {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    0 < 1 / a ^ 2 - 1 / b ^ 2 ↔ a < b := by
  rw [sub_pos]
  constructor
  · intro h
    have hlt := lt_of_one_div_lt_one_div (sq_pos_of_pos hb) h
    nlinarith
  · intro h
    exact one_div_lt_one_div_of_lt (sq_pos_of_pos ha) (pow_lt_pow_left₀ h ha.le (by decide))

-- The width `a = b` witnesses strict enlargement of the positive-curvature parameter range.
private theorem rangeProper {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    {a' : ℝ | 0 < a' ∧ 0 < 1 / a' ^ 2 - 1 / b ^ 2} ⊂
      {a' : ℝ | 0 < a' ∧ 0 < 1 / a' ^ 2 - 1 / b ^ 2 + 1 / p ^ 2} := by
  have hpos : 0 < 1 / p ^ 2 := one_div_pos.mpr (sq_pos_of_pos hp)
  refine ⟨fun a h => ⟨h.1, add_pos h.2 hpos⟩, ?_⟩
  intro hsub
  have hm := hsub (show b ∈ {a' : ℝ | 0 < a' ∧ 0 < 1 / a' ^ 2 - 1 / b ^ 2 + 1 / p ^ 2}
    from ⟨hb, by simpa using hpos⟩)
  simpa using hm.2

end Fitness
end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.GaussianGram

-- The Gaussian competition quadratic form is positive for every nonzero vector of weights
-- on pairwise distinct real traits. The traits need not form a uniform grid.
private theorem gram_pos {n : ℕ} {a : ℝ} (ha : 0 < a) {x w : Fin n → ℝ}
    (hx : Function.Injective x) (hw : w ≠ 0) : 0 < ∑ i, ∑ j, w i * competition a (x i) (x j) * w
      j := by
  let A := 1 / a ^ 2
  let v (i : Fin n) := w i * Real.exp (-A * x i ^ 2 / 2)
  have hn : v ≠ 0 := by
    intro h
    apply hw
    funext i
    exact (mul_eq_zero.mp (congrFun h i)).resolve_right (Real.exp_pos _).ne'
  convert expGram_pos (x := x) (w := v) (one_div_pos.mpr (sq_pos_of_pos ha)) hx hn using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hfactor : competition a (x i) (x j) = Real.exp (-A * x i ^ 2 / 2) *
      Real.exp (-A * x j ^ 2 / 2) * Real.exp (A * x i * x j) := by
    rw [← Real.exp_add, ← Real.exp_add]
    unfold competition
    congr 1
    simp only [A, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hfactor]
  dsimp [v, A]
  ring

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.GaussianGram

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted
open MeasureTheory ProbabilityTheory
namespace MutationLaw

-- A closed interval of positive length has positive nondegenerate Gaussian mass.
private theorem gaussian_Icc_pos {ρ : NNReal} (hρ : 0 < ρ) {l u : ℝ} (hlt : l < u) :
    0 < gaussianReal 0 (ρ ^ 2) (Set.Icc l u) := by
  apply pos_iff_ne_zero.mpr
  intro h
  have hv := gaussianReal_absolutelyContinuous' 0 (pow_ne_zero 2 hρ.ne') h
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hv
  linarith only [hlt, hv]

-- Truncating the nondegenerate Gaussian and normalizing produces a probability measure.
private theorem mutation_probability {ρ : NNReal} (hρ : 0 < ρ) (x : ℝ) :
    IsProbabilityMeasure (mutationLaw ρ x) := by
  constructor
  unfold mutationLaw
  simp only [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (gaussian_Icc_pos hρ (by linarith : -2 - x < 2 - x)).ne'
    (measure_ne_top _ _)

-- Scaling a proposed step by a factor in `[0,1]` preserves the compact trait interval.
private theorem scaled_mutant_in_range (ρ : NNReal) {ε x : ℝ} (hε : ε ∈ Set.Icc 0 1)
    (hx : x ∈ Set.Icc (-2) 2) : ∀ᵐ h ∂mutationLaw ρ x, x + ε * h ∈ Set.Icc (-2) 2 := by
  unfold mutationLaw
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (μ := gaussianReal 0 (ρ ^ 2))
    (measurableSet_Icc (a := -2 - x) (b := 2 - x))] with h hh
  constructor
  · nlinarith only [mul_nonneg hε.1 (sub_nonneg.mpr hh.1),
      mul_nonneg (sub_nonneg.mpr hε.2) (sub_nonneg.mpr hx.1)]
  · nlinarith only [mul_nonneg hε.1 (sub_nonneg.mpr hh.2),
      mul_nonneg (sub_nonneg.mpr hε.2) (sub_nonneg.mpr hx.2)]

end MutationLaw
end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted
namespace TwoTraitEquilibrium

private theorem mono_potential (b a q x : ℝ) (n : Fin [x].length → ℝ) :
    equilibriumPotential b a q [x] n = n 0 ^ 2 / 2 - activeMonomorphic b q x * n 0 := by
  unfold equilibriumPotential
  simp [competition, pow_two]

-- Minimization for a singleton recovers the monomorphic density.
private theorem equilibrium_singleton (b a q x : ℝ) :
    equilibrium b a q [x] 0 = activeMonomorphic b q x := by
  let N := activeMonomorphic b q x
  have hN : 0 ≤ N := (div_pos (Real.exp_pos _) (Real.exp_pos _)).le
  let v : Fin [x].length → ℝ := fun _ => N
  have hv : IsMinOn (equilibriumPotential b a q [x]) {n | ∀ i, 0 ≤ n i} v := by
    apply isMinOn_iff.mpr
    intro n _
    simp only [mono_potential, v]
    change N ^ 2 / 2 - N * N ≤ n 0 ^ 2 / 2 - N * n 0
    nlinarith only [sq_nonneg (n 0 - N)]
  have hex : ∃ n : Fin [x].length → ℝ, (∀ i, 0 ≤ n i) ∧
      IsMinOn (equilibriumPotential b a q [x]) {n | ∀ i, 0 ≤ n i} n := ⟨v, fun _ => hN, hv⟩
  unfold equilibrium
  rw [dite_eq_left hex]
  have hmin := isMinOn_iff.mp hex.choose_spec.2 v (fun _ => hN)
  simp only [mono_potential, v] at hmin
  change hex.choose 0 ^ 2 / 2 - N * hex.choose 0 ≤ N ^ 2 / 2 - N * N at hmin
  change hex.choose 0 = N
  nlinarith only [hmin, sq_nonneg (hex.choose 0 - N)]

private theorem pair_potential (b a q x y : ℝ) (n : Fin [x, y].length → ℝ) :
    equilibriumPotential b a q [x, y] n =
      (n 0 ^ 2 + 2 * competition a x y * n 0 * n 1 + n 1 ^ 2) / 2 -
        (activeMonomorphic b q x * n 0 + activeMonomorphic b q y * n 1) := by
  have hsum (f : Fin [x, y].length → ℝ) : (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f
  unfold equilibriumPotential
  simp only [hsum]
  change (n 0 * competition a x x * n 0 + n 0 * competition a x y * n 1 +
      (n 1 * competition a y x * n 0 + n 1 * competition a y y * n 1)) / 2 -
      (activeMonomorphic b q x * n 0 + activeMonomorphic b q y * n 1) = _
  rw [competition_self, competition_self, competition_symm a y x]
  ring

private theorem pair_eq_of_balance (b a q x y : ℝ) (v : Fin [x, y].length → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hdet : 0 < 1 - competition a x y ^ 2)
    (hx : activeMonomorphic b q x = v 0 + competition a x y * v 1)
    (hy : activeMonomorphic b q y = competition a x y * v 0 + v 1) :
    equilibrium b a q [x, y] = v := by
  let r := competition a x y
  let E := equilibriumPotential b a q [x, y]
  have hgap (n : Fin [x, y].length → ℝ) : 2 * (E n - E v) =
      ((n 0 - v 0) + r * (n 1 - v 1)) ^ 2 + (1 - r ^ 2) * (n 1 - v 1) ^ 2 := by
    simp only [E, pair_potential, hx, hy, r]
    ring
  have hmin : IsMinOn E {n | ∀ i, 0 ≤ n i} v := by
    apply isMinOn_iff.mpr
    intro n _
    linarith only [hgap n, sq_nonneg ((n 0 - v 0) + r * (n 1 - v 1)),
      mul_nonneg hdet.le (sq_nonneg (n 1 - v 1))]
  have hex : ∃ n : Fin [x, y].length → ℝ, (∀ i, 0 ≤ n i) ∧ IsMinOn E {n | ∀ i, 0 ≤ n i} n :=
    ⟨v, hv, hmin⟩
  unfold equilibrium
  rw [dite_eq_left hex]
  have hlt := isMinOn_iff.mp hex.choose_spec.2 v hv
  have hU := hgap hex.choose
  have hz : (1 - r ^ 2) * (hex.choose 1 - v 1) ^ 2 = 0 := by
    linarith only [hU, hlt, sq_nonneg ((hex.choose 0 - v 0) + r * (hex.choose 1 - v 1)),
      mul_nonneg hdet.le (sq_nonneg (hex.choose 1 - v 1))]
  have h1 : hex.choose 1 - v 1 = 0 := pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp
    ((mul_eq_zero.mp hz).resolve_left hdet.ne')
  rw [h1] at hU
  simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at hU
  have h0 : hex.choose 0 = v 0 := by nlinarith only [hU, hlt, sq_nonneg (hex.choose 0 - v 0)]
  funext i
  fin_cases i
  · exact h0
  · exact sub_eq_zero.mp h1

private theorem invades_iff {b a q x y : ℝ} :
    0 < invasionFitness b a q x y ↔
      competition a y x * activeMonomorphic b q x < activeMonomorphic b q y := by
  change 0 < birth b y - _ ↔ _ < birth b y / competitionDeathProbability q y
  have hprob : 0 < competitionDeathProbability q y := Real.exp_pos _
  rw [sub_pos, lt_div_iff₀ hprob]

-- Mutual invasion gives a positive pair of equilibrium densities satisfying the two balance
-- equations.
private theorem pair_balance_of_mutual {b a q x y : ℝ} (ha : 0 < a) (hxy : x ≠ y)
    (hi : 0 < invasionFitness b a q x y) (hj : 0 < invasionFitness b a q y x) :
    let v := equilibrium b a q [x, y]
    (∀ i, 0 < v i) ∧ activeMonomorphic b q x = v 0 + competition a x y * v 1 ∧
      activeMonomorphic b q y = competition a x y * v 0 + v 1 := by
  dsimp only
  let r := competition a x y
  let X := activeMonomorphic b q x
  let Y := activeMonomorphic b q y
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))) (by positivity : 0 < 2 * a ^ 2))
  have hrpos : 0 < r := Real.exp_pos _
  have hplus : 0 < 1 + r := by linarith only [hrpos]
  have hdet : 0 < 1 - r ^ 2 := by nlinarith only [mul_pos (sub_pos.mpr hr) hplus]
  have hX : 0 < X - r * Y := sub_pos.mpr (invades_iff.mp hj)
  have hY : 0 < Y - r * X := sub_pos.mpr (by
    simpa only [competition_symm a y x] using invades_iff.mp hi)
  let v : Fin [x, y].length → ℝ := ![(X - r * Y) / (1 - r ^ 2), (Y - r * X) / (1 - r ^ 2)]
  have hv (i : Fin [x, y].length) : 0 < v i := by
    fin_cases i
    · exact div_pos hX hdet
    · exact div_pos hY hdet
  have h0 : X = v 0 + r * v 1 := by
    change X = (X - r * Y) / (1 - r ^ 2) + r * ((Y - r * X) / (1 - r ^ 2))
    field_simp [hdet.ne']
    ring
  have h1 : Y = r * v 0 + v 1 := by
    change Y = r * ((X - r * Y) / (1 - r ^ 2)) + (Y - r * X) / (1 - r ^ 2)
    field_simp [hdet.ne']
    ring
  rw [pair_eq_of_balance b a q x y v (fun i => (hv i).le) hdet h0 h1]
  exact ⟨hv, h0, h1⟩

-- Each of two distinct, mutually invading traits has positive equilibrium density.
private theorem pair_positive_of_mutual {b a q x y : ℝ} (ha : 0 < a) (hxy : x ≠ y)
    (hi : 0 < invasionFitness b a q x y) (hj : 0 < invasionFitness b a q y x) :
    ∀ i, 0 < equilibrium b a q [x, y] i := (pair_balance_of_mutual ha hxy hi hj).1

-- Settling a mutually invading pair preserves both traits in their original order.
private theorem settled_pair_of_mutual {b a q x y : ℝ} (ha : 0 < a) (hxy : x ≠ y)
    (hi : 0 < invasionFitness b a q x y) (hj : 0 < invasionFitness b a q y x) :
    settledTraits b a q [x, y] = [x, y] := by
  classical
  have hd : [x, y].Nodup := by simp [hxy]
  have hp := pair_positive_of_mutual ha hxy hi hj
  let F (t : List ℝ) := ((List.ofFn fun i : Fin t.length =>
    (t.get i, equilibrium b a q t i)).filter (fun z => 0 < z.2)).map Prod.fst
  change F [x, y].dedup = [x, y]
  rw [hd.dedup]
  change (((List.ofFn (n := 2) fun i => (([x, y] : List ℝ).get i, equilibrium b a q [x,
      y] i)).filter
    (fun z => decide (0 < z.2))).map Prod.fst) = _
  simp [List.ofFn_succ, hp]

end TwoTraitEquilibrium
end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted
open MeasureTheory Filter Topology
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted
namespace CanonicalTrajectory

-- Under the stability inequality the velocity never points away from zero.
private theorem velocity_inward (b a q m x : ℝ) (ρ : NNReal) (hm : 0 ≤ m)
    (hst : q ≤ 1 / b ^ 2) : x * canonicalVelocity b a q m ρ x ≤ 0 := by
  have hb : 0 < birth b x := Real.exp_pos _
  have hn : 0 < activeMonomorphic b q x := div_pos hb (Real.exp_pos _)
  let C := m * activeMonomorphic b q x * birth b x * (q - 1 / b ^ 2)
  have hc : C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hm hn.le) hb.le) (sub_nonpos.mpr hst)
  unfold canonicalVelocity
  rw [← integral_const_mul, Fitness.gradient]
  apply integral_nonpos
  intro h
  have heq : h * (m * activeMonomorphic b q x * (birth b x * (q - 1 / b ^ 2) * x)) =
      (x * h) * C := by dsimp [C]; ring
  dsimp only [Pi.zero_apply]
  rw [heq, ← mul_assoc]
  rcases le_or_gt (x * h) 0 with hneg | hpos
  · exact mul_nonpos_of_nonpos_of_nonneg hneg (le_max_left _ _)
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hpos.le hc), mul_zero]

-- The squared distance to the singular point is nonincreasing along every forward trajectory.
private theorem trajectory_sq_antitone {b a q m x : ℝ} {ρ : NNReal} {c : ℝ → ℝ}
    (hc : IsCanonicalTrajectory b a q m ρ x c) (hm : 0 ≤ m) (hst : q ≤ 1 / b ^ 2) :
    AntitoneOn (fun t => c t ^ 2) (Set.Ici 0) := by
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun u => c u ^ 2)
      (2 * c t * canonicalVelocity b a q m ρ (c t)) t := by
    change HasDerivAt (c ^ 2) _ t
    simpa using ((hc.2 t ht).2.pow 2)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
  intro t _
  have h := velocity_inward b a q m (c t) ρ hm hst
  linarith only [h]

end CanonicalTrajectory
end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.Optimality

-- On distinct traits a feasible density vector with nonnegative residual and complementary
-- slackness is the unique minimizer, hence the value selected by `equilibrium`.
private theorem equilibrium_of_balance {b a q : ℝ} {s : List ℝ} (ha : 0 < a) (hs : s.Nodup)
    (v : Fin s.length → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hr : ∀ i, 0 ≤ (∑ j, competition a (s.get i) (s.get j) * v j) - activeMonomorphic b q (s.get i))
    (hc : ∀ i, v i * ((∑ j, competition a (s.get i) (s.get j) * v j) - activeMonomorphic b q
      (s.get i)) = 0) :
    equilibrium b a q s = v := by
  let A (i j : Fin s.length) := competition a (s.get i) (s.get j)
  let N (i : Fin s.length) := activeMonomorphic b q (s.get i)
  let R (i : Fin s.length) := (∑ j, A i j * v j) - N i
  let E := equilibriumPotential b a q s
  have hA (i j) : A i j = A j i := competition_symm a (s.get i) (s.get j)
  have hstrict (n : Fin s.length → ℝ) (hn : ∀ i, 0 ≤ n i) (hne : n ≠ v) : E v < E n := by
    let d := n - v
    have hd : d ≠ 0 := sub_ne_zero.mpr hne
    have hg : 0 < ∑ i, ∑ j, d i * A i j * d j :=
      GaussianGram.gram_pos ha (List.nodup_iff_injective_get.mp hs) hd
    have hgradient : 0 ≤ ∑ i, d i * R i := by
      apply Finset.sum_nonneg
      intro i _
      change 0 ≤ (n i - v i) * R i
      rw [sub_mul, show v i * R i = 0 from hc i, sub_zero]
      exact mul_nonneg (hn i) (hr i)
    have he : 2 * (E (v + d) - E v) = (∑ i, ∑ j, d i * A i j * d j) +
        2 * ∑ i, d i * R i := Matrix.quadratic_increment_of_symmetric A N v d hA
    rw [show v + d = n by dsimp [d]; abel] at he
    linarith only [he, hg, hgradient]
  have hmin : IsMinOn E {n | ∀ i, 0 ≤ n i} v := by
    apply isMinOn_iff.mpr
    intro n hn
    rcases eq_or_ne n v with h | h
    · exact h ▸ le_rfl
    · exact (hstrict n hn h).le
  have hex : ∃ n : Fin s.length → ℝ, (∀ i, 0 ≤ n i) ∧ IsMinOn E {n | ∀ i, 0 ≤ n i} n :=
    ⟨v, hv, hmin⟩
  unfold equilibrium
  rw [dite_eq_left hex]
  by_contra h
  exact (hstrict hex.choose hex.choose_spec.1 h).not_ge (isMinOn_iff.mp hex.choose_spec.2 v hv)

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.Optimality

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.InvasionCone

private theorem mono_eq (b q x : ℝ) : activeMonomorphic b q x =
    Real.exp (-((1 / b ^ 2 - q) * x ^ 2) / 2) := by
  unfold activeMonomorphic birth competitionDeathProbability
  rw [← Real.exp_sub]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

-- The sign test for invasion is a product of two linear functions of the traits.
private theorem invasion_pos_iff {b a q x y : ℝ} :
    0 < invasionFitness b a q x y ↔
      0 < (y - x) * ((1 / a ^ 2) * (y - x) - (1 / b ^ 2 - q) * (x + y)) := by
  have hp : 0 < competitionDeathProbability q y := Real.exp_pos _
  change 0 < birth b y - _ ↔ _
  rw [sub_pos, ← lt_div_iff₀ hp]
  change competition a y x * activeMonomorphic b q x < activeMonomorphic b q y ↔ _
  rw [mono_eq, mono_eq, competition, ← Real.exp_add, Real.exp_lt_exp]
  simp only [div_eq_mul_inv, mul_inv_rev]
  constructor <;> intro h <;> linarith only [h]

-- For ordered traits there are two linear inequalities, one for each invasion direction.
private theorem ordered_tests {b a q x y : ℝ} (hxy : x < y) :
    let A := 1 / a ^ 2
    let K := 1 / b ^ 2 - q
    (0 < invasionFitness b a q x y ↔ (A + K) * x < (A - K) * y) ∧
    (0 < invasionFitness b a q y x ↔ (A - K) * x < (A + K) * y) := by
  dsimp only
  constructor
  · rw [invasion_pos_iff, mul_pos_iff_of_pos_left (sub_pos.mpr hxy)]
    constructor <;> intro h <;> linarith only [h]
  · rw [invasion_pos_iff, mul_pos_iff]
    simp only [not_lt.mpr (sub_neg.mpr hxy).le, false_and, false_or, sub_neg.mpr hxy, true_and]
    constructor <;> intro h <;> linarith only [h]

-- Enlarging an interval with mutually invading endpoints preserves both invasion inequalities.
private theorem extend_pair {b a q x y u v : ℝ} (hst : q < 1 / b ^ 2)
    (hbr : 0 < 1 / a ^ 2 - 1 / b ^ 2 + q) (hux : u ≤ x) (hxy : x < y) (hyv : y ≤ v)
    (h1 : 0 < invasionFitness b a q x y) (h2 : 0 < invasionFitness b a q y x) :
    0 < invasionFitness b a q u v ∧ 0 < invasionFitness b a q v u := by
  let A := 1 / a ^ 2
  let K := 1 / b ^ 2 - q
  have hm : 0 ≤ A - K := by dsimp [A, K]; linarith only [hbr]
  have hp : 0 ≤ A + K := by dsimp [A, K]; linarith only [hbr, hst]
  have hleft := ((ordered_tests hxy).1).mp h1
  have hright := ((ordered_tests hxy).2).mp h2
  have tests := ordered_tests (b := b) (a := a) (q := q) (hux.trans_lt (hxy.trans_le hyv))
  exact ⟨tests.1.mpr ((mul_le_mul_of_nonneg_left hux hp).trans_lt (hleft.trans_le
    (mul_le_mul_of_nonneg_left hyv hm))), tests.2.mpr ((mul_le_mul_of_nonneg_left hux hm).trans_lt
    (hright.trans_le (mul_le_mul_of_nonneg_left hyv hp)))⟩

-- Away from zero, an invading step below this explicit relative length moves inwards and
-- cannot be invaded in return. This argument works for either sign of the resident.
private theorem short_step {b a q x y : ℝ} (hst : q < 1 / b ^ 2) (hbr : 0 < 1 / a ^ 2 - 1 / b ^ 2 +
    q)
    (hstep : (1 / a ^ 2 + (1 / b ^ 2 - q)) * |y - x| < 2 * (1 / b ^ 2 - q) * |x|)
    (hi : 0 < invasionFitness b a q x y) : |y| < |x| ∧ invasionFitness b a q y x ≤ 0 := by
  let A := 1 / a ^ 2
  let K := 1 / b ^ 2 - q
  have hK : 0 < K := sub_pos.mpr hst
  have hA : K < A := by dsimp [A, K]; linarith only [hbr]
  have hf := invasion_pos_iff.mp hi
  have hne : x ≠ 0 := by
    intro h
    rw [h, abs_zero, mul_zero] at hstep
    exact hstep.not_ge (mul_nonneg (by dsimp [K, A] at hK hA; linarith) (abs_nonneg _))
  rcases lt_or_gt_of_ne hne with hn | hp
  · have hs : (A + K) * |(-y) - (-x)| < 2 * K * (-x) := by
      simpa only [neg_sub_neg, abs_sub_comm x y, abs_of_neg hn] using hstep
    have hi' : 0 < (-y - -x) * (A * (-y - -x) - K * (-x + -y)) := by
      dsimp [A, K]; linarith only [hf]
    obtain ⟨h1, h2⟩ := inward_test_pos hK hA (neg_pos.mpr hn) hs hi'
    refine ⟨by simpa only [abs_neg] using h1, not_lt.mp (fun h => h2 ?_)⟩
    dsimp [A, K]
    linarith only [invasion_pos_iff.mp h]
  · rw [abs_of_pos hp] at hstep
    obtain ⟨h1, h2⟩ := inward_test_pos hK hA hp hstep hf
    exact ⟨h1, not_lt.mp (fun h => h2 (invasion_pos_iff.mp h))⟩

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.InvasionCone

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.LocalPressure

-- There is one trait interval on which every positive resident's competitive pressure,
-- normalized by the mutant's monomorphic density, is strictly concave in the mutant trait.
private theorem local_pressure_concave (b a q : ℝ) (hbr : 0 < 1 / a ^ 2 - 1 / b ^ 2 + q) :
    ∃ δ > 0, ∀ x ∈ Set.Icc (-δ) δ, ∀ n > 0, StrictConcaveOn ℝ (Set.Icc (-δ) δ)
      (fun y => competition a y x * n / activeMonomorphic b q y) := by
  let A := 1 / a ^ 2
  let T := 1 / a ^ 2 - 1 / b ^ 2 + q
  obtain ⟨δ, hδ, h⟩ := local_profile_concave A T hbr
  refine ⟨δ, hδ, fun x hx n hn => ?_⟩
  convert h x hx n hn using 1
  funext y
  unfold competition activeMonomorphic birth competitionDeathProbability profile
  rw [div_div_eq_mul_div, mul_comm (Real.exp _) n, mul_assoc, mul_div_assoc,
    ← Real.exp_add, ← Real.exp_sub]
  congr 2
  simp only [A, T, div_eq_mul_inv, mul_inv_rev]
  ring

-- At each occupied trait, the balance equation sets the normalized pressure to one.
private lemma unit_pressure_at_residents {a x z u v : ℝ} {N : ℝ → ℝ}
    (hx : N x = u + competition a x z * v) (hz : N z = competition a x z * u + v)
    (nx : N x ≠ 0) (nz : N z ≠ 0) :
    let F (t : ℝ) := competition a t x * u / N t + competition a t z * v / N t
    F x = 1 ∧ F z = 1 := by
  dsimp only
  constructor
  · rw [← add_div, competition_self, one_mul, div_eq_one_iff_eq nx, ← hx]
  · rw [← add_div, competition_self, one_mul, competition_symm a z x, div_eq_one_iff_eq nz, ← hz]

-- Between two coexisting traits near zero the combined competitive pressure exceeds the
-- monomorphic density of the middle trait, so that trait cannot invade.
private theorem middle_excluded {b a q : ℝ} (ha : 0 < a) (hbr : 0 < 1 / a ^ 2 - 1 / b ^ 2 + q) :
    ∃ δ > 0, ∀ x ∈ Set.Icc (-δ) δ, ∀ z ∈ Set.Icc (-δ) δ, ∀ y, x < y → y < z →
      0 < invasionFitness b a q x z → 0 < invasionFitness b a q z x →
      activeMonomorphic b q y < competition a y x * equilibrium b a q [x, z] 0 +
        competition a y z * equilibrium b a q [x, z] 1 := by
  obtain ⟨δ, hδ, H⟩ := local_pressure_concave b a q hbr
  refine ⟨δ, hδ, fun x hx z hz y hxy hyz hi hj => ?_⟩
  let N := activeMonomorphic b q
  let v := equilibrium b a q [x, z]
  let F (t : ℝ) := competition a t x * v 0 / N t + competition a t z * v 1 / N t
  have hp (t : ℝ) : 0 < N t := div_pos (Real.exp_pos _) (Real.exp_pos _)
  obtain ⟨hv, hx0, hz1⟩ := TwoTraitEquilibrium.pair_balance_of_mutual ha (hxy.trans hyz).ne hi hj
  have hc : StrictConcaveOn ℝ (Set.Icc (-δ) δ) F := (H x hx _ (hv 0)).add (H z hz _ (hv 1))
  obtain ⟨hfx, hfz⟩ : F x = 1 ∧ F z = 1 :=
    unit_pressure_at_residents (N := N) hx0 hz1 (hp x).ne' (hp z).ne'
  have hinside := hc.lt_on_openSegment hx hz (hxy.trans hyz).ne (z := y)
    (by rw [openSegment_eq_Ioo (hxy.trans hyz)]; exact ⟨hxy, hyz⟩)
  rw [hfx, hfz, min_self] at hinside
  dsimp only [F] at hinside
  rw [← add_div, lt_div_iff₀ (hp y), one_mul] at hinside
  exact hinside

-- The pressure curvature has a uniform negative margin. Adding the quadratic `T*y²/4`
-- leaves the unit-density profile strictly concave throughout a fixed neighborhood.
private theorem local_augmented_pressure (b a q : ℝ) (hbr : 0 < 1 / a ^ 2 - 1 / b ^ 2 + q) :
    let T := 1 / a ^ 2 - 1 / b ^ 2 + q
    ∃ δ > 0, ∀ x ∈ Set.Icc (-δ) δ, StrictConcaveOn ℝ (Set.Icc (-δ) δ)
      (fun y => competition a y x / activeMonomorphic b q y + T / 4 * y ^ 2) := by
  let A := 1 / a ^ 2
  let T := 1 / a ^ 2 - 1 / b ^ 2 + q
  let G (x y : ℝ) := profile A T 1 x y + T / 4 * y ^ 2
  let H (z : ℝ × ℝ) := profile A T 1 z.1 z.2 * ((A * z.1 - T * z.2) ^ 2 - T) + T / 2
  have hreg : Continuous H := by dsimp [H, profile]; fun_prop
  have hzero : H (0, 0) < 0 := by simp [H, profile]; dsimp [T]; linarith only [hbr]
  obtain ⟨r, hr, hneg⟩ := Metric.eventually_nhds_iff.mp (hreg.continuousAt.eventually_lt_const
      hzero)
  refine ⟨r / 2, half_pos hr, fun x hx => ?_⟩
  have hrw : (fun y => competition a y x / activeMonomorphic b q y + T / 4 * y ^ 2) = G x := by
    funext y
    dsimp only [G]
    congr 1
    unfold competition activeMonomorphic birth competitionDeathProbability profile
    rw [div_div_eq_mul_div, ← Real.exp_add, ← Real.exp_sub, one_mul]
    congr 1
    simp only [A, T, div_eq_mul_inv, mul_inv_rev]
    ring
  change StrictConcaveOn ℝ _ (fun y => competition a y x / activeMonomorphic b q y + T / 4 * y ^ 2)
  rw [hrw]
  apply strictConcaveOn_of_deriv2_neg' (convex_Icc _ _)
  · dsimp [G, profile]; fun_prop
  · intro y hy
    have hquad (t : ℝ) : HasDerivAt (fun w : ℝ => T / 4 * w ^ 2) (T / 2 * t) t := by
      convert ((hasDerivAt_id' t).pow 2).const_mul (T / 4) using 1
      ring
    have hgrad : deriv (G x) = fun t => deriv (profile A T 1 x) t + T / 2 * t := by
      funext t
      rw [(profile_deriv A T 1 x t).deriv]
      exact ((profile_deriv A T 1 x t).add (hquad t)).deriv
    have hP : DifferentiableAt ℝ (deriv (profile A T 1 x)) y := by
      have he : deriv (profile A T 1 x) = fun t => profile A T 1 x t * (A * x - T * t) :=
        funext fun t => (profile_deriv A T 1 x t).deriv
      rw [he]
      dsimp [profile]; fun_prop
    have hlin : HasDerivAt (fun t : ℝ => T / 2 * t) (T / 2) y := by
      simpa using (hasDerivAt_id' y).const_mul (T / 2)
    have hadd : HasDerivAt (fun t => deriv (profile A T 1 x) t + T / 2 * t) _ y :=
      hP.hasDerivAt.add hlin
    change deriv (deriv (G x)) y < 0
    rw [hgrad, hadd.deriv, profile_deriv2]
    apply hneg (y := (x, y))
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
    exact ⟨(abs_le.mpr hx).trans_lt (half_lt_self hr), (abs_le.mpr hy).trans_lt (half_lt_self hr)⟩

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.LocalPressure

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.EcologicalSettlement

-- Among three ordered traits near the singularity, if the outer pair mutually invade, then
-- settlement keeps the outer pair and removes the middle trait.
private theorem settled_triple {b a q : ℝ} (ha : 0 < a) (hbr : 0 < 1 / a ^ 2 - 1 / b ^ 2 + q) :
    ∃ δ > 0, ∀ x ∈ Set.Icc (-δ) δ, ∀ z ∈ Set.Icc (-δ) δ, ∀ y, x < y → y < z →
      0 < invasionFitness b a q x z → 0 < invasionFitness b a q z x →
      settledTraits b a q [x, y, z] = [x, z] := by
  classical
  obtain ⟨δ, hδ, H⟩ := LocalPressure.middle_excluded ha hbr
  refine ⟨δ, hδ, fun x hx z hz y hxy hyz hi hj => ?_⟩
  have hd : [x, y, z].Nodup := by simp [hxy.ne, hyz.ne, (hxy.trans hyz).ne]
  let v := equilibrium b a q [x, z]
  obtain ⟨hp, hleft, hright⟩ := TwoTraitEquilibrium.pair_balance_of_mutual ha (hxy.trans hyz).ne hi
      hj
  let w : Fin [x, y, z].length → ℝ := ![v 0, 0, v 1]
  let residual (i : Fin [x, y, z].length) :=
    (∑ j, competition a ([x, y, z].get i) ([x, y, z].get j) * w j) - activeMonomorphic b q ([x, y,
      z].get i)
  have hr (i) : residual i = competition a ([x, y, z].get i) x * v 0 +
      competition a ([x, y, z].get i) z * v 1 - activeMonomorphic b q ([x, y, z].get i) := by
    have hsum (f : Fin [x, y, z].length → ℝ) : (∑ j, f j) = f 0 + f 1 + f 2 := Fin.sum_univ_three f
    dsimp only [residual]
    rw [hsum]
    change _ + _ * (0 : ℝ) + _ - _ = _
    simp only [mul_zero, add_zero]
    rfl
  have h0 : residual 0 = 0 := by
    rw [hr]
    change competition a x x * v 0 + competition a x z * v 1 - activeMonomorphic b q x = 0
    rw [competition_self, one_mul, hleft, sub_self]
  have h2 : residual 2 = 0 := by
    rw [hr]
    change competition a z x * v 0 + competition a z z * v 1 - activeMonomorphic b q z = 0
    rw [competition_symm a z x, competition_self, one_mul, hright, sub_self]
  have h1 : 0 < residual 1 := by rw [hr]; exact sub_pos.mpr (H x hx z hz y hxy hyz hi hj)
  have he : equilibrium b a q [x, y, z] = w := by
    apply Optimality.equilibrium_of_balance ha hd
    · intro i
      fin_cases i
      · exact (hp 0).le
      · exact le_rfl
      · exact (hp 1).le
    · change ∀ i, 0 ≤ residual i
      intro i
      fin_cases i
      · exact h0.ge
      · exact h1.le
      · exact h2.ge
    · change ∀ i, w i * residual i = 0
      intro i
      fin_cases i
      · exact mul_eq_zero_of_right _ h0
      · exact zero_mul _
      · exact mul_eq_zero_of_right _ h2
  let F (t : List ℝ) := ((List.ofFn fun i : Fin t.length =>
    (t.get i, equilibrium b a q t i)).filter (fun p => 0 < p.2)).map Prod.fst
  change F [x, y, z].dedup = _
  rw [hd.dedup]
  change (((List.ofFn (n := 3) fun i => (([x, y, z] : List ℝ).get i, equilibrium b a q [x, y,
      z] i)).filter
    (fun p => decide (0 < p.2))).map Prod.fst) = _
  rw [he]
  simp [List.ofFn_succ, w, v, hp]

-- If the old resident cannot invade the mutant's monomorphic equilibrium, settling the pair
-- keeps only the mutant. This includes zero reverse fitness.
private theorem replaces {b a q x y : ℝ} (ha : 0 < a) (hxy : x ≠ y) (hrev : invasionFitness b a q y
    x ≤ 0) :
    settledTraits b a q [x, y] = [y] := by
  classical
  let N := activeMonomorphic b q y
  have hN : 0 < N := div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hd : [x, y].Nodup := by simp [hxy]
  have hp : 0 < competitionDeathProbability q x := Real.exp_pos _
  have hres : activeMonomorphic b q x ≤ competition a x y * N := by
    exact (div_le_iff₀ hp).mpr (sub_nonpos.mp hrev)
  let w : Fin [x, y].length → ℝ := ![0, N]
  let R (i : Fin [x, y].length) := (∑ j, competition a ([x, y].get i) ([x, y].get j) * w j) -
    activeMonomorphic b q ([x, y].get i)
  have hr (i) : R i =
      competition a ([x, y].get i) y * N - activeMonomorphic b q ([x, y].get i) := by
    dsimp only [R]
    rw [show (∑ j, competition a ([x, y].get i) ([x, y].get j) * w j) = _ from Fin.sum_univ_two _]
    change _ * (0 : ℝ) + _ * N - _ = _
    rw [mul_zero, zero_add]
    rfl
  have h0 : 0 ≤ R 0 := by rw [hr]; exact sub_nonneg.mpr hres
  have h1 : R 1 = 0 := by
    rw [hr]
    change competition a y y * N - N = 0
    simp [competition]
  have he : equilibrium b a q [x, y] = w := by
    apply Optimality.equilibrium_of_balance ha hd
    · intro i
      fin_cases i
      · exact le_rfl
      · exact hN.le
    · change ∀ i, 0 ≤ R i
      intro i
      fin_cases i
      · exact h0
      · exact h1.ge
    · change ∀ i, w i * R i = 0
      intro i
      fin_cases i
      · exact zero_mul _
      · exact mul_eq_zero_of_right _ h1
  let F (t : List ℝ) := ((List.ofFn fun i : Fin t.length =>
    (t.get i, equilibrium b a q t i)).filter (fun p => 0 < p.2)).map Prod.fst
  change F [x, y].dedup = _
  rw [hd.dedup]
  change (((List.ofFn (n := 2) fun i => (([x, y] : List ℝ).get i, equilibrium b a q [x,
      y] i)).filter
    (fun p => decide (0 < p.2))).map Prod.fst) = _
  rw [he]
  simp [List.ofFn_succ, w, hN]

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.EcologicalSettlement

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.SingletonKernel
open MeasureTheory ProbabilityTheory
attribute [local instance] instTraitListMeasurableSpace

private noncomputable def accepted (b a q x y : ℝ) : ℝ :=
  max 0 (min 1 (invasionFitness b a q x y / birth b y))

private theorem singleton_step {b a q m : ℝ} (hm : 0 < m) (ρ : NNReal) (ε x : ℝ) :
    mutationStep b a q m ρ ε [x] = (mutationLaw ρ x).bind (fun h =>
      let y := x + ε * h
      let u := accepted b a q x y
      ENNReal.ofReal u • Measure.dirac (settledTraits b a q [x, y]) +
        ENNReal.ofReal (1 - u) • Measure.dirac [x]) := by
  classical
  have hs {B : Type} [AddCommMonoid B] (f : Fin [x].length → B) : (∑ i, f i) = f 0 :=
    Fin.sum_univ_one f
  have hg : [x].get 0 = x := rfl
  have hN : 0 < activeMonomorphic b q x := div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hi : 0 < mutationIntensity b a q m [x] 0 := by
    rw [mutationIntensity, hg, TwoTraitEquilibrium.equilibrium_singleton]
    exact mul_pos (mul_pos hm (Real.exp_pos _)) hN
  unfold mutationStep
  simp only [hs, ite_eq_left hi, div_self hi.ne', ENNReal.ofReal_one, one_smul, hg,
    TwoTraitEquilibrium.equilibrium_singleton, accepted, invasionFitness,
    mul_comm (competitionDeathProbability _ _) (competition _ _ _ * _)]
  rfl

-- From a singleton the mass of length-two states is the integral of the acceptance probability
-- on steps for which the resident also invades the mutant. Failed attempts contribute no mass.
private theorem dimorphic_mass_formula {b a q m : ℝ} (ha : 0 < a) (hm : 0 < m) (ρ : NNReal) (ε x :
    ℝ) :
    mutationStep b a q m ρ ε [x] {s : List ℝ | s.length = 2} =
      ∫⁻ h, let y := x + ε * h
            if 0 < invasionFitness b a q y x then
              ENNReal.ofReal (max 0 (min 1 (invasionFitness b a q x y / birth b y))) else 0
        ∂mutationLaw ρ x := by
  classical
  let y (h : ℝ) := x + ε * h
  let u (h : ℝ) := accepted b a q x (y h)
  let s (h : ℝ) := if 0 < invasionFitness b a q (y h) x then [x, y h] else [y h]
  let K (h : ℝ) : Measure (List ℝ) := ENNReal.ofReal (u h) • Measure.dirac (s h) +
    ENNReal.ofReal (1 - u h) • Measure.dirac [x]
  have hy : Measurable y := by dsimp [y]; fun_prop
  have hs : Measurable s := by
    have hf : Measurable (fun h => invasionFitness b a q (y h) x) := by
      dsimp [invasionFitness, birth, competition, activeMonomorphic, competitionDeathProbability, y]
      fun_prop
    have hsingle : Measurable (fun h => [y h]) :=
      TraitListMeasurability.measurable_cons hy measurable_const
    exact Measurable.ite (measurableSet_lt measurable_const hf)
      (TraitListMeasurability.measurable_cons measurable_const hsingle) hsingle
  have hu : Measurable u := by
    dsimp only [u, accepted, invasionFitness, birth, competition, competitionDeathProbability, y]
    fun_prop
  have hK : Measurable K := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    change Measurable (fun h => ENNReal.ofReal (u h) * (Measure.dirac (s h)) B +
      ENNReal.ofReal (1 - u h) * (Measure.dirac [x]) B)
    exact ((ENNReal.measurable_ofReal.comp hu).mul
      (((Measure.measurable_coe hB).comp Measure.measurable_dirac).comp hs)).add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub hu)).mul measurable_const)
  have heq : mutationStep b a q m ρ ε [x] = (mutationLaw ρ x).bind K := by
    rw [singleton_step hm]
    apply Measure.bind_congr_right
    filter_upwards with h
    by_cases hf : 0 < invasionFitness b a q x (y h)
    · have hne : x ≠ y h := by
        intro he
        have hzero := (Fitness.singular b a q).diag x
        exact hf.ne' (he ▸ hzero : invasionFitness b a q x (y h) = 0)
      have he : settledTraits b a q [x, y h] = s h := by
        dsimp only [s]
        split_ifs with hr
        · exact TwoTraitEquilibrium.settled_pair_of_mutual ha hne hf hr
        · exact EcologicalSettlement.replaces ha hne (le_of_not_gt hr)
      change _ • Measure.dirac (settledTraits b a q [x, y h]) + _ = K h
      rw [he]
    · have hz : u h = 0 := max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hf) (Real.exp_pos _).le))
      change ENNReal.ofReal (u h) • _ + ENNReal.ofReal (1 - u h) • Measure.dirac [x] =
        ENNReal.ofReal (u h) • _ + ENNReal.ofReal (1 - u h) • Measure.dirac [x]
      rw [hz, ENNReal.ofReal_zero, zero_smul, zero_smul]
  have htwo : MeasurableSet {s : List ℝ | s.length = 2} :=
    TraitListMeasurability.measurable_length (measurableSet_singleton 2)
  rw [heq, Measure.bind_apply htwo hK.aemeasurable]
  apply lintegral_congr
  intro h
  by_cases hr : 0 < invasionFitness b a q (x + ε * h) x
  · simp [K, s, u, accepted, y, hr, Measure.dirac_apply' _ htwo,
      Set.indicator, smul_apply]
  · simp [K, s, y, hr, Measure.dirac_apply' _ htwo, Set.indicator, smul_apply]

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.SingletonKernel

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.MutationWindows
open MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] instTraitListMeasurableSpace

-- The exact fitness-to-birth ratio. Its exponent separates displacement squared from the
-- product of displacement and resident trait.
private theorem acceptance_ratio (b a q x y : ℝ) :
    invasionFitness b a q x y / birth b y = 1 - Real.exp
      (-((1 / a ^ 2 - 1 / b ^ 2 + q) * (y - x) ^ 2 - 2 * (1 / b ^ 2 - q) * x * (y - x)) / 2) := by
  have hb : birth b y ≠ 0 := (Real.exp_pos _).ne'
  rw [invasionFitness, sub_div, div_self hb]
  unfold competition activeMonomorphic birth competitionDeathProbability
  rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  congr 2
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

-- A proposal directed toward zero has a positive acceptance lower bound depending only on
-- its minimum displacement and the branching curvature. It may cross zero.
private theorem inward_acceptance {b a q x y r : ℝ} (hK : q ≤ 1 / b ^ 2)
    (hT : 0 < 1 / a ^ 2 - 1 / b ^ 2 + q) (hr : r ^ 2 ≤ (y - x) ^ 2) (hd : x * (y - x) ≤ 0) :
    1 - Real.exp (-(1 / a ^ 2 - 1 / b ^ 2 + q) * r ^ 2 / 2) ≤ invasionFitness b a q x y / birth b
      y := by
  rw [acceptance_ratio]
  apply sub_le_sub_left
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hr hT.le, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr
      hK) hd]

-- Conditioning on the admissible interval can only increase the mass of a subevent of it.
private theorem proposal_mass_lower {ρ : NNReal} (x : ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (hinc : B ⊆ Set.Icc (-2 - x) (2 - x)) :
    gaussianReal 0 (ρ ^ 2) B ≤ mutationLaw ρ x B := by
  let G := gaussianReal 0 (ρ ^ 2)
  let I := Set.Icc (-2 - x) (2 - x)
  have hz : G I ≤ 1 := prob_le_one
  have h1 : (1 : ℝ≥0∞) ≤ (G I)⁻¹ := by simpa using ENNReal.inv_le_inv.mpr hz
  unfold mutationLaw
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Measure.restrict_apply hB,
    Set.inter_eq_left.mpr hinc]
  simpa using mul_le_mul_of_nonneg_right h1 (show 0 ≤ G B from zero_le)

private theorem mass_lower_on_window {b a q m ε x r : ℝ} (ha : 0 < a) (hm : 0 < m)
    (ρ : NNReal) {B : Set ℝ} (hB : MeasurableSet B) (hinc : B ⊆ Set.Icc (-2 - x) (2 - x))
    (hlo : r ≤ 1) (hgood : ∀ h ∈ B, let y := x + ε * h
      0 < invasionFitness b a q y x ∧ r ≤ invasionFitness b a q x y / birth b y) :
    ENNReal.ofReal r * gaussianReal 0 (ρ ^ 2) B ≤
      mutationStep b a q m ρ ε [x] {s : List ℝ | s.length = 2} := by
  classical
  let F (h : ℝ) : ℝ≥0∞ := let y := x + ε * h
    if 0 < invasionFitness b a q y x then
      ENNReal.ofReal (max 0 (min 1 (invasionFitness b a q x y / birth b y))) else 0
  rw [SingletonKernel.dimorphic_mass_formula ha hm]
  change _ ≤ ∫⁻ h, F h ∂mutationLaw ρ x
  calc
    _ ≤ ENNReal.ofReal r * mutationLaw ρ x B := mul_le_mul_of_nonneg_left
      (proposal_mass_lower x hB hinc) zero_le
    _ = ∫⁻ _ in B, ENNReal.ofReal r ∂mutationLaw ρ x := by simp
    _ ≤ ∫⁻ h in B, F h ∂mutationLaw ρ x := by
      apply setLIntegral_mono' hB
      intro h hh
      dsimp only [F]
      rw [ite_eq_left (hgood h hh).1]
      exact ENNReal.ofReal_le_ofReal ((le_min hlo (hgood h hh).2).trans (le_max_right _ _))
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

/-- Suppose `a`, `m`, `ρ` are positive, `q < 1 / b²`, and `1 / a² - 1 / b² + q > 0`.
For each `0 < ε ≤ 1` there is a positive lower bound, uniform over `|x| ≤ ε / 2`, on the
probability that one mutation attempt from `[x]` leaves exactly two traits. -/
theorem uniform_core_coexistence {b a q m ε : ℝ} {ρ : NNReal} (ha : 0 < a) (hm : 0 < m)
    (hρ : 0 < ρ) (hst : q < 1 / b ^ 2) (hbr : 0 < 1 / a ^ 2 - 1 / b ^ 2 + q)
    (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ p : ℝ≥0∞, 0 < p ∧ ∀ x : ℝ, |x| ≤ ε / 2 →
      p ≤ mutationStep b a q m ρ ε [x] {s : List ℝ | s.length = 2} := by
  let T := 1 / a ^ 2 - 1 / b ^ 2 + q
  let r := 1 - Real.exp (-T * ε ^ 2 / 2)
  let G := gaussianReal 0 (ρ ^ 2)
  let L := Set.Icc (-3 / 2 : ℝ) (-1)
  let R := Set.Icc (1 : ℝ) (3 / 2)
  have hr0 : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hbr) (sq_pos_of_pos hε))
      (by norm_num)))
  have hr1 : r ≤ 1 := by dsimp [r]; linarith only [Real.exp_pos (-T * ε ^ 2 / 2)]
  have hmass : 0 < min (G L) (G R) := lt_min
    (MutationLaw.gaussian_Icc_pos hρ (by norm_num : (-3 / 2 : ℝ) < -1))
    (MutationLaw.gaussian_Icc_pos hρ (by norm_num : (1 : ℝ) < 3 / 2))
  refine ⟨ENNReal.ofReal r * min (G L) (G R), pos_iff_ne_zero.mpr
    (mul_ne_zero (ENNReal.ofReal_pos.mpr hr0).ne' hmass.ne'), fun x hx => ?_⟩
  have H (B : Set ℝ) (hB : MeasurableSet B) (hinc : B ⊆ Set.Icc (-2 - x) (2 - x))
      (hgood : ∀ h ∈ B, 1 ≤ |h| ∧ x * (ε * h) ≤ 0 ∧ (x + ε * h) * (-(ε * h)) ≤ 0) :
      ENNReal.ofReal r * G B ≤ mutationStep b a q m ρ ε [x] {s : List ℝ | s.length = 2} := by
    apply mass_lower_on_window ha hm ρ hB hinc hr1
    intro h hh
    obtain ⟨hhmag, hf, hr⟩ := hgood h hh
    have hd : ε ^ 2 ≤ (ε * h) ^ 2 := by
      rw [← sq_abs (ε * h), abs_mul, abs_of_pos hε]
      exact pow_le_pow_left₀ hε.le (by simpa using mul_le_mul_of_nonneg_left hhmag hε.le) 2
    dsimp only
    constructor
    · have hback : ε ^ 2 ≤ (x - (x + ε * h)) ^ 2 := by simpa using hd
      have hsg : (x + ε * h) * (x - (x + ε * h)) ≤ 0 := by simpa using hr
      have hrat := inward_acceptance hst.le hbr hback hsg
      have hb : 0 < birth b x := Real.exp_pos _
      simpa using (lt_div_iff₀ hb).mp (hr0.trans_le hrat)
    · apply inward_acceptance hst.le hbr
      · simpa using hd
      · simpa using hf
  obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
  rcases le_or_gt x 0 with hneg | hpos
  · apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le) (H R measurableSet_Icc ?_
      ?_)
    · intro h hh
      obtain ⟨hl, hu⟩ := hh
      constructor <;> linarith
    · intro h hh
      obtain ⟨hl, hu⟩ := hh
      have hmul : ε ≤ ε * h := by simpa using mul_le_mul_of_nonneg_left hl hε.le
      exact ⟨(hl.trans (le_abs_self h)), mul_nonpos_of_nonpos_of_nonneg hneg (hε.le.trans hmul),
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (neg_nonpos.mpr (hε.le.trans hmul))⟩
  · apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le) (H L measurableSet_Icc ?_
      ?_)
    · intro h hh
      obtain ⟨hl, hu⟩ := hh
      constructor <;> linarith
    · intro h hh
      obtain ⟨hl, hu⟩ := hh
      have hmul : ε * h ≤ -ε := by simpa using mul_le_mul_of_nonneg_left hu hε.le
      have hle : ε * h ≤ 0 := by linarith only [hε, hmul]
      exact ⟨by rw [abs_of_nonpos (by linarith : h ≤ 0)]; linarith,
        mul_nonpos_of_nonneg_of_nonpos hpos.le hle,
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (neg_nonneg.mpr hle)⟩

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.MutationWindows

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.GaussianMoments
open MeasureTheory ProbabilityTheory Set

private lemma moment_ratio {ρ : NNReal} (hρ : 0 < ρ) (f : ℝ → ℝ) (x : ℝ) :
    (∫ h, f h ∂mutationLaw ρ x) = window (fun h => gaussianPDFReal 0 (ρ ^ 2) h * f h) x /
      window (gaussianPDFReal 0 (ρ ^ 2)) x := by
  let I := Icc (-2 - x) (2 - x)
  let G := gaussianReal 0 (ρ ^ 2)
  let p := gaussianPDFReal 0 (ρ ^ 2)
  have hv := pow_ne_zero 2 hρ.ne'
  have hmass : (G I).toReal = window p x := by
    rw [show G I = ENNReal.ofReal (∫ h in I, p h) from gaussianReal_apply_eq_integral 0 hv I,
      set_as_window, ENNReal.toReal_ofReal (zpos hρ x).le]
  have hnum : (∫ h in I, f h ∂G) = window (fun h => p h * f h) x := by
    rw [← set_as_window, ← integral_indicator measurableSet_Icc,
      integral_gaussianReal_eq_integral_smul hv, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with h
    by_cases hh : h ∈ I <;> simp [I, p, Set.indicator, hh, smul_eq_mul] at *
  unfold mutationLaw
  rw [integral_smul_measure, Measure.restrict_apply_univ, ENNReal.toReal_inv]
  change (G I).toReal⁻¹ * (∫ h in I, f h ∂G) = _
  rw [hmass, hnum, div_eq_mul_inv, mul_comm]

-- Truncation with moving endpoints makes the expected value of any continuous observable a
-- continuously differentiable function of the resident trait at positive Gaussian variance.
private theorem moment_contDiff {ρ : NNReal} (hρ : 0 < ρ) {f : ℝ → ℝ} (hf : Continuous f) :
    ContDiff ℝ 1 (fun x => ∫ h, f h ∂mutationLaw ρ x) := by
  simp_rw [moment_ratio hρ]
  exact (smooth_window ((pdf_cont ρ).mul hf)).div (smooth_window (pdf_cont ρ)) (fun x => (zpos hρ
      x).ne')

-- A nonnegative continuous observable which is strictly positive somewhere in `[-2,2]`
-- has strictly positive mutation-law mean at the origin.
private theorem moment_pos_zero {ρ : NNReal} (hρ : 0 < ρ) {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ t, 0 ≤ f t) (hw : ∃ t ∈ Icc (-2) 2, 0 < f t) : 0 < ∫ h, f h ∂mutationLaw ρ 0 := by
  rw [moment_ratio hρ]
  apply div_pos _ (zpos hρ 0)
  unfold window
  simp only [sub_zero]
  apply intervalIntegral.integral_pos (by norm_num) (((pdf_cont ρ).mul hf).continuousOn)
    (fun t _ => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hn t))
  obtain ⟨t, ht, h⟩ := hw
  exact ⟨t, ht, mul_pos (gaussianPDFReal_pos _ _ _ (pow_ne_zero 2 hρ.ne')) h⟩

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.GaussianMoments

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.VelocityFactor
open MeasureTheory
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted

-- On each half-line the velocity is `-x` times a continuously differentiable factor which
-- is strictly positive at zero. The two factors need not have the same derivative at zero.
private theorem velocity_factors {b a q m : ℝ} {ρ : NNReal} (hm : 0 < m) (hρ : 0 < ρ)
    (hst : q < 1 / b ^ 2) : ∃ P N : ℝ → ℝ, ContDiff ℝ 1 P ∧ ContDiff ℝ 1 N ∧
      0 < P 0 ∧ 0 < N 0 ∧ (∀ x, 0 ≤ x → canonicalVelocity b a q m ρ x = -x * P x) ∧
      ∀ x, x ≤ 0 → canonicalVelocity b a q m ρ x = -x * N x := by
  let C (x : ℝ) := m * activeMonomorphic b q x * birth b x * (1 / b ^ 2 - q)
  let p (h : ℝ) := (min h 0) ^ 2
  let n (h : ℝ) := (max h 0) ^ 2
  have hC (x) : 0 < C x := mul_pos (mul_pos (mul_pos hm (div_pos (Real.exp_pos _) (Real.exp_pos _)))
    (Real.exp_pos _)) (sub_pos.mpr hst)
  have hreg : ContDiff ℝ 1 C := by
    dsimp only [C, activeMonomorphic, birth, competitionDeathProbability]
    fun_prop (disch := intro t; exact (Real.exp_pos _).ne')
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hn : Continuous n := by dsimp [n]; fun_prop
  let W (f : ℝ → ℝ) (x : ℝ) := C x * ∫ h, f h ∂mutationLaw ρ x
  refine ⟨W p, W n, hreg.mul (GaussianMoments.moment_contDiff hρ hp),
    hreg.mul (GaussianMoments.moment_contDiff hρ hn),
    mul_pos (hC 0) (GaussianMoments.moment_pos_zero hρ hp (fun _ => sq_nonneg _) ⟨-1, by constructor
      <;> norm_num, by norm_num [p]⟩),
    mul_pos (hC 0) (GaussianMoments.moment_pos_zero hρ hn (fun _ => sq_nonneg _) ⟨1, by constructor
      <;> norm_num, by norm_num [n]⟩), ?_, ?_⟩
  all_goals
    intro x hx
    unfold canonicalVelocity
    rw [Fitness.gradient]
    dsimp only [W]
    rw [← mul_assoc (-x) (C x), ← integral_const_mul (-x * C x)]
    apply integral_congr_ae
    filter_upwards with h
    have he : h * (m * activeMonomorphic b q x * (birth b x * (q - 1 / b ^ 2) * x)) = h * (-x * C
      x) := by
      dsimp only [C]; ring
    rw [he]
  · have hcoef : -x * C x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (hC x).le
    rcases le_or_gt h 0 with hh | hh
    · rw [max_eq_right (mul_nonneg_of_nonpos_of_nonpos hh hcoef)]
      simp only [p, min_eq_left hh]; ring
    · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hh.le hcoef)]
      simp [p, min_eq_right hh.le]
  · have hcoef : 0 ≤ -x * C x := mul_nonneg (neg_nonneg.mpr hx) (hC x).le
    rcases le_or_gt h 0 with hh | hh
    · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg hh hcoef)]
      simp [n, max_eq_right hh]
    · rw [max_eq_right (mul_nonneg hh.le hcoef)]
      simp only [n, max_eq_left hh.le]; ring

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.VelocityFactor

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.CanonicalEquation
open Set Filter Topology

/-- If `m > 0`, `ρ > 0`, and `q < 1 / b²`, every sufficiently near initial resident admits a
canonical trajectory on nonnegative time and every such trajectory tends to zero. No sign of the
mutant second derivative is required. -/
theorem nearby_trajectories {b a q m : ℝ} {ρ : NNReal} (hm : 0 < m) (hρ : 0 < ρ)
    (hst : q < 1 / b ^ 2) : ∃ δ > 0, δ < 2 ∧ ∀ x : ℝ, |x| < δ →
      (∃ c : ℝ → ℝ, IsCanonicalTrajectory b a q m ρ x c) ∧
      ∀ c : ℝ → ℝ, IsCanonicalTrajectory b a q m ρ x c → Tendsto c atTop (𝓝 0) := by
  obtain ⟨P, N, hP, hN, hP0, hN0, ep, en⟩ := VelocityFactor.velocity_factors (a := a) hm hρ hst
  let k := min (P 0) (N 0) / 2
  have hk : 0 < k := half_pos (lt_min hP0 hN0)
  have hkP : k < P 0 := (half_lt_self (lt_min hP0 hN0)).trans_le (min_le_left _ _)
  have hkN : k < N 0 := (half_lt_self (lt_min hP0 hN0)).trans_le (min_le_right _ _)
  let pos (x : ℝ) := -x * P x
  let neg (x : ℝ) := -x * N x
  have hp : ContDiff ℝ 1 pos := contDiff_id.neg.mul hP
  have hn : ContDiff ℝ 1 neg := contDiff_id.neg.mul hN
  obtain ⟨L, U, hU, lip⟩ := (hp.contDiffAt (x := 0)).exists_lipschitzOnWith
  obtain ⟨M, V, hV, limn⟩ := (hn.contDiffAt (x := 0)).exists_lipschitzOnWith
  have hall : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ U ∧ x ∈ V ∧ k < P x ∧ k < N x :=
    (show ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ U from hU).and ((show ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ V from hV).and
      ((hP.continuous.continuousAt.eventually_const_lt hkP).and
        (hN.continuous.continuousAt.eventually_const_lt hkN)))
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.mp hall
  let δ := min 1 (r / 2)
  have hδ : 0 < δ := lt_min one_pos (half_pos hr)
  have hsmall : δ < 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hloc {z : ℝ} (hz : |z| ≤ δ) : z ∈ U ∧ z ∈ V ∧ k < P z ∧ k < N z := by
    apply H
    rw [Real.dist_eq, sub_zero]
    exact hz.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))
  have habsp {z : ℝ} (hz : z ∈ Icc 0 δ) : |z| ≤ δ := (abs_of_nonneg hz.1).symm ▸ hz.2
  have habsn {z : ℝ} (hz : z ∈ Icc (-δ) 0) : |z| ≤ δ := by
    rw [abs_of_nonpos hz.2]; linarith only [hz.1]
  refine ⟨δ, hδ, hsmall, fun x hx => ⟨?_, ?_⟩⟩
  · rcases le_or_gt 0 x with hpos | hneg
    · have hhi : pos δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le)
        ((hk.trans (hloc (by rw [abs_of_pos hδ] : |δ| ≤ δ)).2.2.1).le)
      obtain ⟨c, hc, hstay, hder⟩ := MathlibExt.Analysis.ODE.exists_forall_hasDerivAt_mem_Icc
        hδ.le (lip.mono (fun z hz => (hloc (habsp hz)).1)) (by simp [pos]) hhi 0
        (x₀ := x) ⟨hpos, (le_abs_self x).trans hx.le⟩
      refine ⟨c, hc, fun t ht => ⟨?_, ?_⟩⟩
      · have hz := hstay t ht
        constructor <;> linarith only [hz.1, hz.2, hsmall]
      · rw [ep _ (hstay t ht).1]; exact hder t ht
    · have hlo : 0 ≤ neg (-δ) := by
        change 0 ≤ -(-δ) * N (-δ)
        rw [neg_neg]
        have hbnd : abs (-δ) ≤ δ := by simp [abs_of_pos hδ]
        exact mul_nonneg hδ.le (hk.trans (hloc hbnd).2.2.2).le
      obtain ⟨c, hc, hstay, hder⟩ := MathlibExt.Analysis.ODE.exists_forall_hasDerivAt_mem_Icc
        (neg_nonpos.mpr hδ.le) (limn.mono (fun z hz => (hloc (habsn hz)).2.1)) hlo
        (by simp [neg]) 0 (x₀ := x) ⟨(abs_le.mp hx.le).1, hneg.le⟩
      refine ⟨c, hc, fun t ht => ⟨?_, ?_⟩⟩
      · have hz := hstay t ht
        constructor <;> linarith only [hz.1, hz.2, hsmall]
      · rw [en _ (hstay t ht).2]; exact hder t ht
  · intro c hc
    apply decay hk (fun t ht => (hc.2 t ht).2)
    intro t ht
    have hmono := CanonicalTrajectory.trajectory_sq_antitone hc hm.le hst.le
    have hle := hmono (a := 0) (b := t) (by simp) ht ht
    dsimp only at hle
    rw [hc.1] at hle
    have hz : |c t| ≤ δ := (sq_le_sq.mp hle).trans hx.le
    obtain ⟨_, _, hcP, hcN⟩ := hloc hz
    rcases le_or_gt 0 (c t) with hpos | hneg
    · rw [ep _ hpos]
      linarith only [mul_nonneg (sq_nonneg (c t)) (sub_nonneg.mpr hcP.le)]
    · rw [en _ hneg.le]
      linarith only [mul_nonneg (sq_nonneg (c t)) (sub_nonneg.mpr hcN.le)]

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.CanonicalEquation

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.FiniteEquilibrium
open Set

-- The frozen potential parametrized by coordinates instead of a dependent list length.
private noncomputable def pot {k : ℕ} (b a q : ℝ) (X n : Fin k → ℝ) : ℝ :=
  (∑ i, ∑ j, n i * competition a (X i) (X j) * n j) / 2 -
    ∑ i, activeMonomorphic b q (X i) * n i

-- The fixed-length version of the frozen choice of equilibrium.
private noncomputable def select {k : ℕ} (b a q : ℝ) (X : Fin k → ℝ) : Fin k → ℝ := by
  classical
  exact if h : ∃ n : Fin k → ℝ, (∀ i, 0 ≤ n i) ∧ IsMinOn (pot b a q X) {n | ∀ i, 0 ≤ n i} n then
    h.choose else fun _ => 0

-- Coordinates select exactly the same minimizer as the original dependent list definition.
private theorem select_list (b a q : ℝ) (s : List ℝ) : equilibrium b a q s = select b a q s.get :=
    rfl

-- The potential is jointly continuous in the trait locations and density vector.
private theorem continuous_pot (k : ℕ) (b a q : ℝ) : Continuous (fun p : (Fin k → ℝ) × (Fin k →
    ℝ) =>
    pot b a q p.1 p.2) := by
  unfold pot activeMonomorphic competition competitionDeathProbability birth
  fun_prop (disch := intro z; exact (Real.exp_pos _).ne')

private lemma density_le_one (b q x : ℝ) (hst : q ≤ 1 / b ^ 2) : activeMonomorphic b q x ≤ 1 := by
  rw [activeMonomorphic, birth, competitionDeathProbability, ← Real.exp_sub, Real.exp_le_one_iff]
  have h := mul_le_mul_of_nonneg_right hst (sq_nonneg x)
  simp only [div_eq_mul_inv, mul_inv_rev] at *
  linarith only [h]

-- When monomorphic densities are at most one, clipping every coordinate to one never
-- increases the potential. This holds even for repeated trait locations.
private theorem clip_le {k : ℕ} {b a q : ℝ} (hst : q ≤ 1 / b ^ 2) (X n : Fin k → ℝ)
    (hn : ∀ i, 0 ≤ n i) : pot b a q X (fun i => min (n i) 1) ≤ pot b a q X n := by
  let A (i j : Fin k) := competition a (X i) (X j)
  let N (i : Fin k) := activeMonomorphic b q (X i)
  let w (i : Fin k) := min (n i) 1
  let d := n - w
  have hw (i) : 0 ≤ w i := le_min (hn i) zero_le_one
  have hd (i) : 0 ≤ d i := sub_nonneg.mpr (min_le_left _ _)
  have hA (i j) : 0 ≤ A i j := (Real.exp_pos _).le
  have hquad : 0 ≤ ∑ i, ∑ j, d i * A i j * d j := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hd i) (hA i j)) (hd j)
  have hlin : 0 ≤ ∑ i, d i * ((∑ j, A i j * w j) - N i) := by
    apply Finset.sum_nonneg
    intro i _
    rcases le_or_gt (n i) 1 with h | h
    · have hz : d i = 0 := by simp [d, w, min_eq_left h]
      simp [hz]
    · apply mul_nonneg (hd i)
      apply sub_nonneg.mpr
      have hdiag : A i i = 1 := competition_self a (X i)
      have hone : w i = 1 := min_eq_right h.le
      have hsum := Finset.single_le_sum (f := fun j => A i j * w j)
        (fun j _ => mul_nonneg (hA i j) (hw j)) (Finset.mem_univ i)
      rw [hdiag, hone, one_mul] at hsum
      exact (density_le_one b q _ hst).trans hsum
  have he : 2 * (pot b a q X (w + d) - pot b a q X w) = (∑ i, ∑ j, d i * A i j * d j) +
      2 * ∑ i, d i * ((∑ j, A i j * w j) - N i) :=
    Matrix.quadratic_increment_of_symmetric A N w d (fun i j => competition_symm a (X i) (X j))
  rw [show w + d = n by dsimp [d]; abel] at he
  change pot b a q X w ≤ _
  linarith only [he, hquad, hlin]

private theorem unique_min {k : ℕ} {b a q : ℝ} (ha : 0 < a) {X : Fin k → ℝ}
    (hX : Function.Injective X) {v w : Fin k → ℝ} (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (hvmin : IsMinOn (pot b a q X) {n | ∀ i, 0 ≤ n i} v)
    (hwmin : IsMinOn (pot b a q X) {n | ∀ i, 0 ≤ n i} w) : v = w := by
  by_contra hne
  let A (i j : Fin k) := competition a (X i) (X j)
  let N (i : Fin k) := activeMonomorphic b q (X i)
  let u (i) := (v i + w i) / 2
  let d (i) := (v i - w i) / 2
  have hplus : u + d = v := by funext i; change (v i + w i) / 2 + (v i - w i) / 2 = _; ring
  have hminus : u + (-d) = w := by funext i; change (v i + w i) / 2 + -((v i - w i) / 2) = _; ring
  have hd : d ≠ 0 := by
    intro h
    apply hne
    funext i
    have hz : (v i - w i) / 2 = 0 := congrFun h i
    linarith only [hz]
  let Q (e : Fin k → ℝ) := ∑ i, ∑ j, e i * A i j * e j
  let L (e : Fin k → ℝ) := ∑ i, e i * ((∑ j, A i j * u j) - N i)
  have hQ : 0 < Q d := GaussianGram.gram_pos ha hX hd
  have hnegQ : Q (-d) = Q d := by simp [Q]
  have hnegL : L (-d) = -L d := by simp [L, Finset.sum_neg_distrib]
  have inc (e : Fin k → ℝ) : 2 * (pot b a q X (u + e) - pot b a q X u) = Q e + 2 * L e :=
    Matrix.quadratic_increment_of_symmetric A N u e (fun i j => competition_symm a (X i) (X j))
  have h1 := inc d
  have h2 := inc (-d)
  rw [hplus] at h1
  rw [hminus, hnegQ, hnegL] at h2
  have hu : u ∈ {n : Fin k → ℝ | ∀ i, 0 ≤ n i} := fun i => div_nonneg (add_nonneg (hv i) (hw i))
      (by norm_num)
  linarith only [h1, h2, hQ, isMinOn_iff.mp hvmin u hu, isMinOn_iff.mp hwmin u hu]

private theorem box_to_global {k : ℕ} {b a q : ℝ} (hst : q ≤ 1 / b ^ 2) {X w : Fin k → ℝ}
    (hw : IsMinOn (pot b a q X) (Icc 0 1) w) : IsMinOn (pot b a q X) {n | ∀ i, 0 ≤ n i} w := by
  apply isMinOn_iff.mpr
  intro n hn
  exact (isMinOn_iff.mp hw _ ⟨fun i => le_min (hn i) zero_le_one, fun i => min_le_right _ _⟩).trans
    (clip_le hst X n hn)

private lemma exists_box_min (k : ℕ) (b a q : ℝ) (X : Fin k → ℝ) :
    ∃ u ∈ Icc (0 : Fin k → ℝ) 1, IsMinOn (pot b a q X) (Icc 0 1) u := by
  let S : Set (Fin k → ℝ) := Icc 0 1
  have hbox : S.Nonempty := ⟨0, le_rfl, fun i => (zero_le_one : (0 : ℝ) ≤ 1)⟩
  have hcont : Continuous (pot b a q X) := by
    unfold pot
    fun_prop
  exact (isCompact_Icc : IsCompact S).exists_isMinOn hbox (f := pot b a q X) hcont.continuousOn

-- On the injective slice, the unique minimizer on the unit box is the chosen equilibrium.
-- The fallback in the definition of equilibrium is therefore not used.
private theorem argmin_box {k : ℕ} {b a q : ℝ} (ha : 0 < a) (hst : q ≤ 1 / b ^ 2)
    {X : Fin k → ℝ} (hX : Function.Injective X) :
    {w : Fin k → ℝ | w ∈ Icc 0 1 ∧ IsMinOn (pot b a q X) (Icc 0 1) w} = {select b a q X} := by
  obtain ⟨u, hu, hmin⟩ := exists_box_min k b a q X
  have hglobal := box_to_global (b := b) (a := a) (q := q) (X := X) (w := u) hst hmin
  have hex : ∃ n : Fin k → ℝ, (∀ i, 0 ≤ n i) ∧ IsMinOn (pot b a q X) {n | ∀ i, 0 ≤ n i} n :=
    ⟨u, hu.1, hglobal⟩
  have hu_eq : u = select b a q X := by
    rw [select, dite_eq_left hex]
    exact unique_min ha hX hu.1 hex.choose_spec.1 hglobal hex.choose_spec.2
  rw [← hu_eq]
  ext w
  constructor
  · intro hw
    exact unique_min ha hX hw.1.1 hu.1 (box_to_global hst hw.2) hglobal
  · rintro (rfl : w = u)
    exact ⟨hu, hmin⟩

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.FiniteEquilibrium

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.FiniteEquilibrium
open Set Filter Topology

-- At fixed list length the frozen equilibrium is continuous on the subtype of pairwise
-- distinct trait vectors. The proof uses compact minimization on the unit box.
private theorem continuous_distinct_equilibrium (k : ℕ) {b a q : ℝ} (ha : 0 < a) (hst : q ≤ 1 / b ^
    2) :
    Continuous (fun X : {X : Fin k → ℝ // Function.Injective X} => select b a q X.1) := by
  let Y := Fin k → ℝ
  let S := {X : Y // Function.Injective X}
  let B := Icc (0 : Y) 1
  let F (X : S) (n : Y) := -pot b a q X.val n
  have hf : Continuous (Function.uncurry F) := by
    have hpair : Continuous (fun p : S × Y => (p.1.val, p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact ((continuous_pot k b a q).comp (f := fun p : S × Y => (p.1.val, p.2)) hpair).neg
  have Hu : UpperHemicontinuous (fun _ : S => B) := UpperHemicontinuous.of_forall_isOpen
    fun _ _ _ h => Eventually.of_forall fun _ => h
  have Hl : LowerHemicontinuous (fun _ : S => B) := by
    rw [lowerHemicontinuous_iff]
    intro X
    rw [lowerHemicontinuousAt_iff]
    intro V _ hV
    exact Eventually.of_forall fun _ => hV
  have H := MathlibExt.Topology.BergeMaximum.berge_maximum_upperHemicontinuous_argmax
    (f := F) (φ := fun _ : S => B) hf (fun _ => (isCompact_Icc : IsCompact B))
    (fun _ => ⟨0, le_rfl, fun i => (zero_le_one : (0 : ℝ) ≤ 1)⟩) Hu Hl
  have heq (X : S) : {n ∈ B | ∀ z ∈ B, F X z ≤ F X n} = {select b a q X.val} := by
    rw [← argmin_box ha hst X.property]
    ext n
    change (n ∈ B ∧ ∀ z ∈ B, -pot b a q X.val z ≤ -pot b a q X.val n) ↔
      (n ∈ B ∧ IsMinOn (pot b a q X.val) B n)
    simp only [neg_le_neg_iff, isMinOn_iff]
    rfl
  apply upperHemicontinuous_singleton_iff.mp
  convert H using 1
  funext X
  exact (heq X).symm

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.FiniteEquilibrium


namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.SettlementMeasurability
open MeasureTheory Set
open FiniteEquilibrium TraitListMeasurability
attribute [local instance] instTraitListMeasurableSpace

-- Distinctness is a Borel condition on the coordinate vector.
private theorem measurable_injective (k : ℕ) : MeasurableSet {X : Fin k → ℝ | Function.Injective
    X} := by
  have h : {X : Fin k → ℝ | Function.Injective X} =
      ⋂ i : Fin k, ⋂ j : Fin k, {X : Fin k → ℝ | X i ≠ X j} ∪ {X : Fin k → ℝ | i = j} := by
    ext X
    simp only [mem_iInter, mem_union, mem_ofPred_eq]
    exact ⟨fun h i j => or_iff_not_imp_left.mpr (by simpa using @h i j),
      fun h i j hx => (h i j).resolve_left (not_not.mpr hx)⟩
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl.union
      (MeasurableSet.const _)

-- A measurable extension of the equilibrium density from valid coordinate vectors, set to
-- zero off the distinct-trait stratum. It is not an assertion of uniqueness on collisions.
private noncomputable def safe {k : ℕ} (b a q : ℝ) (X : Fin k → ℝ) : Fin k → ℝ := by
  classical
  exact if Function.Injective X then select b a q X else 0

-- The safe fixed-length density vector is measurable.
private theorem measurable_safe (k : ℕ) {b a q : ℝ} (ha : 0 < a) (hst : q ≤ 1 / b ^ 2) :
    Measurable (safe (k := k) b a q) := by
  classical
  apply measurable_of_restrict_of_restrict_compl (measurable_injective k)
  · convert (continuous_distinct_equilibrium k ha hst).measurable using 1
    funext X
    exact ite_eq_left X.property
  · convert (measurable_const (a := (0 : Fin k → ℝ)) : Measurable (fun _ : {X : Fin k →
      ℝ // ¬Function.Injective X} => (0 : Fin k → ℝ))) using 1
    funext X
    exact ite_eq_right X.property

private noncomputable def filt {k : ℕ} (b a q : ℝ) (X : Fin k → ℝ) : List ℝ :=
  ((List.ofFn fun i => (X i, safe b a q X i)).filter (fun z => 0 < z.2)).map Prod.fst

private lemma measurable_filt {k : ℕ} {b a q : ℝ} (ha : 0 < a) (hst : q ≤ 1 / b ^ 2) :
    Measurable (filt (k := k) b a q) := by
  classical
  have H (l : List (Fin k)) : Measurable (fun X : Fin k → ℝ =>
      ((l.map (fun i => (X i, safe b a q X i))).filter (fun z => 0 < z.2)).map Prod.fst) := by
    induction l with
    | nil => exact measurable_const
    | cons i l ih =>
      let g (X : Fin k → ℝ) := ((l.map (fun i => (X i, safe b a q X i))).filter (fun z =>
        0 < z.2)).map Prod.fst
      have hB := measurableSet_lt (measurable_const (a := (0 : ℝ))) ((measurable_pi_apply i).comp
        (measurable_safe k ha hst))
      have hm : Measurable (fun X : Fin k → ℝ => if 0 < safe b a q X i then X i :: g X else g X) :=
        Measurable.ite hB (measurable_cons (measurable_pi_apply i) (show Measurable g from ih))
          (show Measurable g from ih)
      convert hm using 1
      funext X
      by_cases hi : 0 < safe b a q X i <;> simp [g, hi]
  unfold filt
  simp only [List.ofFn_eq_map]
  exact H (List.finRange k)

-- The full frozen settlement function on lists is Borel, not just its restriction to
-- an already distinct list. Deduplication precedes density computation here.
private theorem measurable_settled {b a q : ℝ} (ha : 0 < a) (hst : q ≤ 1 / b ^ 2) : Measurable
    (settledTraits b a q) := by
  classical
  let G (s : List ℝ) := filt b a q s.get
  have hG : Measurable G := by
    apply measurable_by_length
    intro k
    let F (p : Σ n : ℕ, Fin n → ℝ) := filt b a q p.2
    have he (X : Fin k → ℝ) : G (List.ofFn X) = F ⟨k, X⟩ :=
      congrArg F ((List.equivSigmaTuple (α := ℝ)).apply_symm_apply ⟨k, X⟩)
    simp only [he]
    exact measurable_filt ha hst
  have he : settledTraits b a q = G ∘ List.dedup := by
    funext s
    have hin := List.nodup_iff_injective_get.mp (List.nodup_dedup s)
    simp only [settledTraits, G, Function.comp_def, filt, safe, ite_eq_left hin, select_list]
  rw [he]
  exact hG.comp measurable_dedup

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.SettlementMeasurability

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.MutationKernel
open MeasureTheory ProbabilityTheory Set
open TraitListMeasurability SettlementMeasurability FiniteEquilibrium
open scoped ENNReal
attribute [local instance] instTraitListMeasurableSpace

private theorem measurable_weight {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {w : α → ℝ≥0∞} {ν : α → Measure β} (hw : Measurable w) (hν : Measurable ν) :
    Measurable (fun x => w x • ν x) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  exact hw.mul ((Measure.measurable_coe hB).comp hν)

private theorem measurable_draw {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : NNReal) {l : α → ℝ} (hl : Measurable l) {G : α × ℝ → Measure β} (hG : Measurable G) :
    Measurable (fun X => (mutationLaw ρ (l X)).bind (fun h => G (X, h))) := by
  let ν := gaussianReal 0 (ρ ^ 2)
  let S : Set (α × ℝ) := {p | -2 - l p.1 ≤ p.2 ∧ p.2 ≤ 2 - l p.1}
  have hS : MeasurableSet S := (measurableSet_le (measurable_const.sub (hl.comp measurable_fst))
      measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_const.sub (hl.comp measurable_fst)))
  have hZ : Measurable (fun X => ν (Icc (-2 - l X) (2 - l X))) := measurable_measure_prodMk_left
      (ν := ν) hS
  apply Measure.measurable_of_measurable_coe
  intro B hB
  let g (p : α × ℝ) := G p B
  have hg : Measurable g := (Measure.measurable_coe hB).comp hG
  have hInt : Measurable (fun X => ∫⁻ t, (S.indicator g) (X, t) ∂ν) :=
    (hg.indicator hS).lintegral_prod_right'
  convert hZ.inv.mul hInt using 1
  funext X
  have hs : Measurable (fun h => G (X, h)) := hG.comp measurable_prodMk_left
  rw [Measure.bind_apply hB hs.aemeasurable]
  simp only [mutationLaw, lintegral_smul_measure, Measure.restrict_apply_univ]
  congr 1
  rw [← lintegral_indicator measurableSet_Icc]
  rfl

-- The two possible outcomes of an attempt from parent `i`, for given equilibrium weights.
private noncomputable def reply {k : ℕ} (b a q ε : ℝ) (i : Fin k) (X w : Fin k → ℝ) (h : ℝ) :
    Measure (List ℝ) :=
  let y := X i + ε * h
  let f := birth b y - competitionDeathProbability q y * ∑ j, competition a y (X j) * w j
  let u := max 0 (min 1 (f / birth b y))
  ENNReal.ofReal u • Measure.dirac (settledTraits b a q (List.ofFn X ++ [y])) +
    ENNReal.ofReal (1 - u) • Measure.dirac (List.ofFn X)

-- Coordinate formula for one attempt. Supplying the frozen equilibrium vector recovers
-- `mutationStep`; a measurable extension may instead supply zero on a collision stratum.
private noncomputable def stepVec {k : ℕ} (b a q m : ℝ) (ρ : NNReal) (ε : ℝ) (X w : Fin k → ℝ) :
    Measure (List ℝ) := by
  classical
  let s := List.ofFn X
  let I (i) := m * birth b (X i) * w i
  let T := ∑ i, I i
  exact if 0 < T then ∑ i : Fin k, ENNReal.ofReal (I i / T) •
    (mutationLaw ρ (X i)).bind (reply b a q ε i X w) else Measure.dirac s

-- The finite-vector formula matches the frozen transition for the original densities.
private theorem stepVec_original (b a q m : ℝ) (ρ : NNReal) (ε : ℝ) (s : List ℝ) :
    stepVec b a q m ρ ε s.get (equilibrium b a q s) = mutationStep b a q m ρ ε s := by
  classical
  unfold stepVec reply mutationStep mutationIntensity
  simp only [List.ofFn_get]

-- Measurability of a single proposal, including the Bernoulli acceptance weight.
private theorem measurable_reply {α : Type*} [MeasurableSpace α] {k : ℕ} {b a q : ℝ} (ha : 0 < a)
    (hst : q ≤ 1 / b ^ 2) (ε : ℝ) (i : Fin k) {X w : α → Fin k → ℝ} {h : α → ℝ}
    (hX : Measurable X) (hw : Measurable w) (hh : Measurable h) :
    Measurable (fun z => reply b a q ε i (X z) (w z) (h z)) := by
  let s (z : α) := List.ofFn (X z)
  let y (z : α) := X z i + ε * h z
  let f (z : α) := birth b (y z) - competitionDeathProbability q (y z) *
    ∑ j, competition a (y z) (X z j) * w z j
  let u (z : α) := max 0 (min 1 (f z / birth b (y z)))
  have hs : Measurable s := (measurable_ofFn k).comp hX
  have hy : Measurable y := ((measurable_pi_apply i).comp hX).add (measurable_const.mul hh)
  have hf : Measurable f := by
    dsimp only [f, birth, competitionDeathProbability, competition]; fun_prop
  have hu : Measurable u := by dsimp only [u, birth]; fun_prop
  let settled (z : α) := settledTraits b a q (s z ++ [y z])
  have hsett : Measurable settled := (measurable_settled ha hst).comp (measurable_snoc hy hs)
  change Measurable (fun z => ENNReal.ofReal (u z) • Measure.dirac (settled z) +
    ENNReal.ofReal (1 - u z) • Measure.dirac (s z))
  exact (measurable_weight (ENNReal.measurable_ofReal.comp hu) (Measure.measurable_dirac.comp
      hsett)).add
    (measurable_weight (ENNReal.measurable_ofReal.comp (measurable_const.sub hu))
      (Measure.measurable_dirac.comp hs))

private theorem measurable_stepVec (k : ℕ) {b a q : ℝ} (ha : 0 < a) (hst : q ≤ 1 / b ^ 2)
    (m : ℝ) (ρ : NNReal) (ε : ℝ) {w : (Fin k → ℝ) → Fin k → ℝ} (hw : Measurable w) :
    Measurable (fun X => stepVec b a q m ρ ε X (w X)) := by
  classical
  let I (i : Fin k) (X : Fin k → ℝ) := m * birth b (X i) * w X i
  let T (X : Fin k → ℝ) := ∑ i, I i X
  have hI (i) : Measurable (I i) := by dsimp [I, birth]; fun_prop
  have hT : Measurable T := Finset.measurable_sum _ (fun i _ => hI i)
  let D (i : Fin k) (X : Fin k → ℝ) := (mutationLaw ρ (X i)).bind (reply b a q ε i X (w X))
  have hD (i) : Measurable (D i) := by
    let G (p : (Fin k → ℝ) × ℝ) := reply b a q ε i p.1 (w p.1) p.2
    have hG : Measurable G := measurable_reply ha hst ε i measurable_fst (hw.comp measurable_fst)
      measurable_snd
    change Measurable (fun X : Fin k → ℝ => (mutationLaw ρ (X i)).bind (fun h => G (X, h)))
    exact measurable_draw (α := Fin k → ℝ) (β := List ℝ) (l := fun X => X i) (G := G) ρ
      (measurable_pi_apply i) hG
  let M (i : Fin k) (X : Fin k → ℝ) := ENNReal.ofReal (I i X / T X) • D i X
  have hM (i) : Measurable (M i) := measurable_weight (ENNReal.measurable_ofReal.comp ((hI i).div
      hT)) (hD i)
  change Measurable (fun X => if 0 < T X then ∑ i, M i X else Measure.dirac (List.ofFn X))
  exact Measurable.ite (measurableSet_lt measurable_const hT) (Finset.measurable_sum _ (fun i _ =>
      hM i))
    (Measure.measurable_dirac.comp (measurable_ofFn k))

-- A measurable transition on the entire list space, using the frozen transition on any
-- valid distinct list and a zero density vector on lists with repeated traits.
private noncomputable def safeStep (b a q m : ℝ) (ρ : NNReal) (ε : ℝ) (s : List ℝ) : Measure
    (List ℝ) :=
  stepVec b a q m ρ ε s.get (safe b a q s.get)

-- Valid residents see exactly the frozen mutation attempt.
private theorem safeStep_eq (b a q m : ℝ) (ρ : NNReal) (ε : ℝ) {s : List ℝ} (hs : s.Nodup) :
    safeStep b a q m ρ ε s = mutationStep b a q m ρ ε s := by
  classical
  rw [safeStep, safe, ite_eq_left (List.nodup_iff_injective_get.mp hs), ← select_list,
      stepVec_original]

-- The transition used to construct paths is measurable as a function of the current list.
private theorem measurable_safeStep {b a q : ℝ} (ha : 0 < a) (hst : q ≤ 1 / b ^ 2) (m : ℝ) (ρ :
    NNReal) (ε : ℝ) :
    Measurable (safeStep b a q m ρ ε) := by
  apply measurable_by_length
  intro k
  let F (p : Σ n : ℕ, Fin n → ℝ) := stepVec b a q m ρ ε p.2 (safe b a q p.2)
  have he (X : Fin k → ℝ) : safeStep b a q m ρ ε (List.ofFn X) = F ⟨k, X⟩ :=
    congrArg F ((List.equivSigmaTuple (α := ℝ)).apply_symm_apply ⟨k, X⟩)
  simp only [he]
  exact measurable_stepVec k ha hst m ρ ε (measurable_safe k ha hst)

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.MutationKernel

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.EcologicalMarkovKernel
open MeasureTheory ProbabilityTheory Set
open MutationKernel TraitListMeasurability FiniteEquilibrium SettlementMeasurability
open scoped ENNReal
attribute [local instance] instTraitListMeasurableSpace

-- A valid resident list has no duplicates and every coordinate is in the compact trait space.
private def valid (s : List ℝ) : Prop := s.Nodup ∧ ∀ y ∈ s, y ∈ Icc (-2) 2

private lemma stepVec_full {k : ℕ} {b a q m : ℝ} {ρ : NNReal} (ha : 0 < a)
    (hst : q ≤ 1 / b ^ 2) (hm : 0 ≤ m) (hρ : 0 < ρ) (ε : ℝ) (X w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    {B : Set (List ℝ)} (hB : MeasurableSet B) (hs : List.ofFn X ∈ B)
    (hsett : ∀ i, ∀ᵐ h ∂mutationLaw ρ (X i),
      settledTraits b a q (List.ofFn X ++ [X i + ε * h]) ∈ B) :
    stepVec b a q m ρ ε X w B = 1 := by
  classical
  let I (i) := m * birth b (X i) * w i
  let T := ∑ i, I i
  have hn (i) : 0 ≤ I i := mul_nonneg (mul_nonneg hm (Real.exp_pos _).le) (hw i)
  have hbind (i) : (mutationLaw ρ (X i)).bind (reply b a q ε i X w) B = 1 := by
    have hr : Measurable (reply b a q ε i X w) :=
      measurable_reply (X := fun _ : ℝ => X) (w := fun _ => w) (h := id) ha hst ε i measurable_const
        measurable_const measurable_id
    rw [Measure.bind_apply hB hr.aemeasurable]
    have he : (fun h => reply b a q ε i X w h B) =ᵐ[mutationLaw ρ (X i)] fun _ => 1 := by
      filter_upwards [hsett i] with h hh
      let y := X i + ε * h
      let F := birth b y - competitionDeathProbability q y * ∑ j, competition a y (X j) * w j
      let u := max 0 (min 1 (F / birth b y))
      have h0 : 0 ≤ u := le_max_left _ _
      have h1 : u ≤ 1 := max_le zero_le_one (min_le_left _ _)
      change ENNReal.ofReal u * Measure.dirac (settledTraits b a q (List.ofFn X ++ [y])) B +
        ENNReal.ofReal (1 - u) * Measure.dirac (List.ofFn X) B = 1
      change settledTraits b a q (List.ofFn X ++ [y]) ∈ B at hh
      simp only [Measure.dirac_apply' _ hB, Set.indicator_of_mem hh, Set.indicator_of_mem hs,
        Pi.one_apply,
        mul_one, ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)]
      simp
    rw [lintegral_congr_ae he]
    simpa using (MutationLaw.mutation_probability hρ (X i)).measure_univ
  change (if 0 < T then ∑ i, ENNReal.ofReal (I i / T) • (mutationLaw ρ (X i)).bind (reply b a q ε i
      X w)
    else Measure.dirac (List.ofFn X)) B = 1
  split_ifs with ht
  · simp only [sum_apply, smul_apply, smul_eq_mul, hbind, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hn i) ht.le), ← Finset.sum_div]
    simp only [show (∑ i, I i) = T from rfl, div_self ht.ne', ENNReal.ofReal_one]
  · simp [Measure.dirac_apply' _ hB, hs]

private lemma safe_nonneg {k : ℕ} {b a q : ℝ} (ha : 0 < a) (hst : q ≤ 1 / b ^ 2) (X : Fin k → ℝ) :
    ∀ i, 0 ≤ safe b a q X i := by
  classical
  by_cases h : Function.Injective X
  · have hmem : select b a q X ∈ {v : Fin k → ℝ | v ∈ Icc 0 1 ∧ IsMinOn (pot b a q X) (Icc 0 1)
      v} := by
      rw [argmin_box ha hst h]; exact mem_singleton _
    intro i
    simpa only [safe, ite_eq_left h, Pi.zero_apply] using hmem.1.1 i
  · simp [safe, h]

-- The measurable transition is normalized on every input list.
private theorem safeStep_probability {b a q m : ℝ} {ρ : NNReal} (ha : 0 < a) (hst : q ≤ 1 / b ^ 2)
    (hm : 0 ≤ m) (hρ : 0 < ρ) (ε : ℝ) (s : List ℝ) :
    IsProbabilityMeasure (safeStep b a q m ρ ε s) :=
  ⟨stepVec_full ha hst hm hρ ε s.get _ (safe_nonneg ha hst _) MeasurableSet.univ (mem_univ _)
    (fun _ => Filter.Eventually.of_forall fun _ => mem_univ _)⟩

-- Settlement retains only a sublist of the deduplicated candidates.
private theorem settled_sublist (b a q : ℝ) (s : List ℝ) : (settledTraits b a q s).Sublist
    s.dedup := by
  classical
  let t := s.dedup
  let v := List.ofFn fun i : Fin t.length => (t.get i, equilibrium b a q t i)
  have hmap : v.map Prod.fst = t := by simp [v, List.map_ofFn, Function.comp_def]
  change ((v.filter (fun z => 0 < z.2)).map Prod.fst).Sublist t
  rw [← hmap]
  exact (List.filter_sublist (l := v)).map _

-- Valid resident lists form a measurable event.
private theorem measurable_valid : MeasurableSet {s : List ℝ | valid s} := by
  have H : Measurable (fun s : List ℝ => valid s) := by
    apply measurable_by_length
    intro k
    have he (X : Fin k → ℝ) :
        valid (List.ofFn X) ↔ Function.Injective X ∧ ∀ i, X i ∈ Icc (-2) 2 := by
      simp [valid, List.nodup_ofFn, List.mem_ofFn]
    simp_rw [he]
    apply (measurable_injective k).mem.and
    exact Measurable.forall (fun i => (measurableSet_Icc.preimage (measurable_pi_apply i)).mem)
  exact H.setOf

-- One attempt preserves valid resident lists almost surely.
private theorem valid_full {b a q m ε : ℝ} {ρ : NNReal} (ha : 0 < a) (hst : q ≤ 1 / b ^ 2)
    (hm : 0 ≤ m) (hρ : 0 < ρ) (hε : ε ∈ Icc 0 1) {s : List ℝ} (hs : valid s) :
    safeStep b a q m ρ ε s {t | valid t} = 1 := by
  apply stepVec_full ha hst hm hρ ε s.get _ (safe_nonneg ha hst _) measurable_valid (by simpa using
      hs)
  intro i
  filter_upwards [MutationLaw.scaled_mutant_in_range ρ hε (hs.2 _ (List.get_mem _ i))] with h hh
  rw [List.ofFn_get]
  let u := s ++ [s.get i + ε * h]
  have hsub := settled_sublist b a q u
  refine ⟨hsub.nodup (List.nodup_dedup _), fun y hy => ?_⟩
  have hmem : y ∈ u := List.mem_dedup.mp (hsub.subset hy)
  rcases List.mem_append.mp hmem with h | h
  · exact hs.2 y h
  · simpa only [List.mem_singleton.mp h] using hh

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.EcologicalMarkovKernel

open MathlibExt.Probability.MarkovChainFinitePaths

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.EvolutionLaw
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
open MathlibExt.Probability.MarkovChainConstruction
open MutationKernel EcologicalMarkovKernel
attribute [local instance] instTraitListMeasurableSpace

private noncomputable def ecologicalKernel {b a q : ℝ} (ha : 0 < a) (hst : q ≤ 1 / b ^ 2)
    (m : ℝ) (ρ : NNReal) (ε : ℝ) : Kernel (List ℝ) (List ℝ) :=
  ⟨safeStep b a q m ρ ε, measurable_safeStep ha hst m ρ ε⟩

private lemma singleton_event (x : ℝ) : MeasurableSet {s : List ℝ | s = [x]} := by
  have he : {s : List ℝ | s = [x]} = {s : List ℝ | s.length = 1} ∩ {s : List ℝ | s[0]?.getD 0 =
      x} := by
    ext s
    cases s with
    | nil => simp
    | cons a l => cases l <;> simp
  rw [he]
  exact (TraitListMeasurability.measurable_length (measurableSet_singleton 1)).inter
    ((TraitListMeasurability.measurable_coord 0) (measurableSet_singleton x))

/-- For `a > 0`, `q ≤ 1 / b²`, `m ≥ 0`, `ρ > 0`, and `0 ≤ ε ≤ 1`, every initial resident
`x ∈ [-2, 2]` admits a polymorphic evolution sequence law with the prescribed mutation step. -/
theorem exists_pes {b a q m ε x : ℝ} {ρ : NNReal} (ha : 0 < a) (hst : q ≤ 1 / b ^ 2)
    (hm : 0 ≤ m) (hρ : 0 < ρ) (hε : ε ∈ Icc 0 1) (hx : x ∈ Icc (-2) 2) :
    ∃ P : Measure (ℕ → List ℝ), IsPolymorphicEvolutionSequence P b a q m ρ ε x := by
  let K := ecologicalKernel ha hst m ρ ε
  let instTransitionMarkov : IsMarkovKernel K := ⟨fun s => safeStep_probability ha hst hm hρ ε s⟩
  let P := markovChainMeasure K (Measure.dirac [x])
  have h0 : ∀ᵐ z ∂P, z 0 = [x] := by
    apply (ae_map_iff (μ := P) (f := fun z : ℕ → List ℝ => z 0) (p := fun s => s = [x])
      (measurable_pi_apply 0).aemeasurable (singleton_event x)).mp
    change ∀ᵐ s ∂(markovChainMeasure K (Measure.dirac [x])).map (fun z => z 0), s = [x]
    rw [markovChainMeasure_initial_distribution]
    exact (ae_dirac_iff (singleton_event x)).mpr rfl
  have hlast (n : ℕ) : MeasurableSet {h : Hist (List ℝ) n | valid (h (Fin.last n))} :=
    measurable_valid.preimage (measurable_pi_apply (Fin.last n) : Measurable (fun h : Hist (List ℝ)
      n => h (Fin.last n)))
  have hv (n : ℕ) : ∀ᵐ z ∂P, valid (z n) := by
    induction n with
    | zero => filter_upwards [h0] with z hz; rw [hz]; exact ⟨by simp, by simpa using hx⟩
    | succ n ih =>
      have hh : ∀ᵐ h ∂P.map (history n), valid (h (Fin.last n)) :=
        (ae_map_iff (meas_history n).aemeasurable (hlast n)).mpr ih
      have hj : ∀ᵐ p ∂(P.map (history n) ⊗ₘ lastK K n), valid p.2 := by
        apply Measure.ae_compProd_of_ae_ae (measurable_snd measurable_valid)
        filter_upwards [hh] with h hvalid
        apply (ae_iff_prob_eq_one measurable_valid.mem).mpr
        exact valid_full ha hst hm hρ hε hvalid
      rw [← joint_eq K (Measure.dirac [x]) n] at hj
      exact ae_of_ae_map ((meas_history n).prodMk (measurable_pi_apply (n + 1))).aemeasurable hj
  refine ⟨P, inferInstanceAs (IsProbabilityMeasure (markovChainMeasure K (Measure.dirac [x]))),
    ?_, ?_⟩
  · exact h0.and (ae_all_iff.mpr hv)
  · intro n
    change P.map (fun z => (history n z, z (n + 1))) = _
    rw [joint_eq K (Measure.dirac [x]) n, Measure.compProd_eq_comp_prod]
    apply Measure.bind_congr_right
    have hh : ∀ᵐ h ∂P.map (history n), valid (h (Fin.last n)) :=
      (ae_map_iff (meas_history n).aemeasurable (hlast n)).mpr (hv n)
    filter_upwards [hh] with h hg
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
    change (safeStep b a q m ρ ε (h (Fin.last n))).map (Prod.mk h) = _
    rw [safeStep_eq b a q m ρ ε hg.1]
    rfl

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.EvolutionLaw

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.HistoryBounds
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open EvolutionLaw MutationKernel EcologicalMarkovKernel MeasureTheory.FiniteHistoryBlocks
attribute [local instance] instTraitListMeasurableSpace

-- For every frozen path law, a measurable history-and-next-state event is evaluated by
-- integrating the measurable ecological transition over histories.
private theorem joint_integral {b a q m ε x : ℝ} {ρ : NNReal} {P : Measure (ℕ → List ℝ)}
    (ha : 0 < a) (hst : q ≤ 1 / b ^ 2) (hm : 0 ≤ m) (hρ : 0 < ρ)
    (hP : IsPolymorphicEvolutionSequence P b a q m ρ ε x) (n : ℕ)
    {G : Set (Hist (List ℝ) n × List ℝ)} (hG : MeasurableSet G) :
    P {z | (history n z, z (n + 1)) ∈ G} =
      ∫⁻ z, safeStep b a q m ρ ε (z n) (Prod.mk (history n z) ⁻¹' G) ∂P := by
  let K := lastK (ecologicalKernel ha hst m ρ ε) n
  let instP : IsProbabilityMeasure P := hP.1
  let instK : IsMarkovKernel K := ⟨fun h => safeStep_probability ha hst hm hρ ε _⟩
  have hJ : P.map (fun z => (history n z, z (n + 1))) = P.map (history n) ⊗ₘ K := by
    rw [Measure.compProd_eq_comp_prod]
    have hrec := hP.2.2 n
    change P.map (fun z => (history n z, z (n + 1))) = (P.map (history n)).bind _ at hrec
    rw [hrec]
    apply Measure.bind_congr_right
    have hvalid : ∀ᵐ h ∂P.map (history n), valid (h (Fin.last n)) := by
      apply (ae_map_iff (μ := P) (p := fun h : Hist (List ℝ) n => valid (h (Fin.last n)))
        (meas_history n).aemeasurable
        (measurable_valid.preimage (measurable_pi_apply _))).mpr
      exact hP.2.1.mono fun z hz => hz.2 n
    filter_upwards [hvalid] with h hh
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
    change _ = (safeStep b a q m ρ ε (h (Fin.last n))).map (Prod.mk h)
    rw [safeStep_eq b a q m ρ ε hh.1]
    rfl
  have hmeas : Measurable (fun z : ℕ → List ℝ => (history n z, z (n + 1))) :=
    (meas_history (Y := List ℝ) n).prodMk (measurable_pi_apply (n + 1))
  change P ((fun z => (history n z, z (n + 1))) ⁻¹' G) = _
  have hhist := meas_history (Y := List ℝ) n
  rw [← Measure.map_apply hmeas hG, hJ, Measure.compProd_apply hG,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := K) hG) hhist]
  rfl

-- A statewise lower bound inside a measurable prefix event gives the corresponding lower
-- bound after one more step, without independence of attempts.
private theorem prefix_lower {b a q m ε x : ℝ} {ρ : NNReal} {P : Measure (ℕ → List ℝ)}
    (ha : 0 < a) (hst : q ≤ 1 / b ^ 2) (hm : 0 ≤ m) (hρ : 0 < ρ)
    (hP : IsPolymorphicEvolutionSequence P b a q m ρ ε x) (n : ℕ)
    {G : Set (Hist (List ℝ) n × List ℝ)} (hG : MeasurableSet G) {p : ℝ} (hp : 0 ≤ p)
    (hlo : ∀ᵐ z ∂P, ENNReal.ofReal p ≤ safeStep b a q m ρ ε (z n) (Prod.mk (history n z) ⁻¹' G))
    (C : Set (ℕ → List ℝ)) (hC : Past n C) :
    p * P.real C ≤ P.real (C ∩ {z | (history n z, z (n + 1)) ∈ G}) := by
  let instP : IsProbabilityMeasure P := hP.1
  obtain ⟨B, hB, rfl⟩ := hC
  let E : Set (Hist (List ℝ) n × List ℝ) := Prod.fst ⁻¹' B ∩ G
  have hE : MeasurableSet E := (hB.preimage measurable_fst).inter hG
  let A := history n ⁻¹' B
  have hA : MeasurableSet A := hB.preimage (meas_history n)
  have he : ENNReal.ofReal p * P A ≤ P {z | (history n z, z (n + 1)) ∈ E} := by
    rw [joint_integral ha hst hm hρ hP n hE, ← lintegral_indicator_const hA]
    apply lintegral_mono_ae
    filter_upwards [hlo] with z hz
    by_cases hb : z ∈ A
    · rw [Set.indicator_of_mem hb]
      have hslice : Prod.mk (history n z) ⁻¹' E = Prod.mk (history n z) ⁻¹' G := by
        ext s; exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
      rwa [hslice]
    · rw [Set.indicator_of_notMem hb]; exact zero_le
  have hre := ENNReal.toReal_mono (measure_ne_top _ _) he
  have hsplit : {z | (history n z, z (n + 1)) ∈ E} =
      A ∩ {z | (history n z, z (n + 1)) ∈ G} := Set.ext fun _ => Iff.rfl
  rw [hsplit] at hre
  change p * (P A).toReal ≤ (P (A ∩ {z | (history n z, z (n + 1)) ∈ G})).toReal
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp] using hre

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.HistoryBounds

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.OutwardInvasion
open Set

-- The fitness-to-birth ratio against two mutually invading residents, in the form used
-- by the acceptance probability inside `mutationStep`.
private noncomputable def pairRatio (b a q x z y : ℝ) : ℝ :=
  (birth b y - competitionDeathProbability q y *
    (competition a y x * equilibrium b a q [x, z] 0 + competition a y z * equilibrium b a q [x,
      z] 1)) / birth b y

private lemma pairRatio_eq (b a q x z y : ℝ) :
    let v := equilibrium b a q [x, z]
    let N := activeMonomorphic b q y
    pairRatio b a q x z y = 1 - (competition a y x * v 0 / N + competition a y z * v 1 / N) := by
  have hb : birth b y ≠ 0 := (Real.exp_pos _).ne'
  have hp : competitionDeathProbability q y ≠ 0 := (Real.exp_pos _).ne'
  dsimp only [pairRatio, activeMonomorphic]
  field_simp [hb, hp]

-- Outward proposals near the branching point have a lower bound proportional to the product
-- of their two endpoint distances. The constant is independent of the pair and its densities.
private theorem outward_margin {b a q : ℝ} (ha : 0 < a) (hbr : 0 < 1 / a ^ 2 - 1 / b ^ 2 + q) :
    ∃ δ > 0, ∀ x ∈ Icc (-δ) δ, ∀ z ∈ Icc (-δ) δ, ∀ y ∈ Icc (-δ) δ, x ≠ z →
      0 < invasionFitness b a q x z → 0 < invasionFitness b a q z x → (y < min x z ∨ max x z < y) →
      ((1 / a ^ 2 - 1 / b ^ 2 + q) / 8) * ((y - x) * (y - z)) ≤ pairRatio b a q x z y := by
  let T := 1 / a ^ 2 - 1 / b ^ 2 + q
  let N := activeMonomorphic b q
  have hN (t) : 0 < N t := div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hcont : Continuous N := by
    unfold N activeMonomorphic birth competitionDeathProbability
    fun_prop (disch := intro t; exact (Real.exp_pos _).ne')
  have h0 : (1 : ℝ) / 2 < N 0 := by
    norm_num [N, activeMonomorphic, birth, competitionDeathProbability]
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.mp (hcont.continuousAt.eventually_const_lt h0)
  obtain ⟨d, hd, D⟩ := LocalPressure.local_augmented_pressure b a q hbr
  let δ := min d (r / 2)
  have inc : Icc (-δ) δ ⊆ Icc (-d) d := Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _
      _)
  refine ⟨δ, lt_min hd (half_pos hr), fun x hx z hz y hy hxz hi hj hout => ?_⟩
  let v := equilibrium b a q [x, z]
  obtain ⟨hv, hx0, hz0⟩ := TwoTraitEquilibrium.pair_balance_of_mutual ha hxz hi hj
  have hNx : (1 : ℝ) / 2 < N x := by
    apply H
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr hx).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))
  have hK : competition a x z ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hsum : (1 : ℝ) / 2 ≤ v 0 + v 1 := by
    change (1 : ℝ) / 2 < activeMonomorphic b q x at hNx
    rw [hx0] at hNx
    linarith only [hNx, mul_le_mul_of_nonneg_right hK (hv 1).le]
  let F (t : ℝ) := competition a t x * v 0 / N t + competition a t z * v 1 / N t
  let L := (v 0 + v 1) * (T / 4)
  have hL : T / 8 ≤ L := by dsimp [L]; linarith only [mul_le_mul_of_nonneg_right hsum hbr.le]
  obtain ⟨hfx, hfz⟩ : F x = 1 ∧ F z = 1 :=
    LocalPressure.unit_pressure_at_residents (N := N) hx0 hz0 (hN x).ne' (hN z).ne'
  have hc1 := ((D x (inc hx)).concaveOn.smul (hv 0).le).add ((D z (inc hz)).concaveOn.smul
      (hv 1).le)
  have hc : ConcaveOn ℝ (Icc (-d) d) (fun t => F t + L * t ^ 2) := by
    convert hc1 using 1
    funext t
    change F t + L * t ^ 2 = v 0 * (competition a t x / N t + T / 4 * t ^ 2) + v 1 * (competition a
      t z / N t + T / 4 * t ^ 2)
    dsimp only [L, F]; ring
  have hsec : L * (y - x) * (y - z) ≤ 1 - F y := by
    rcases lt_or_gt_of_ne hxz with h | h
    · apply outside_secant (inc hx) (inc hz) (inc hy) h hfx hfz hc
      simpa [min_eq_left h.le, max_eq_right h.le] using hout
    · have h' := outside_secant (inc hz) (inc hx) (inc hy) h hfz hfx hc
          (by simpa [min_eq_right h.le, max_eq_left h.le] using hout)
      linarith only [h']
  have hprod : 0 ≤ (y - x) * (y - z) := by
    rcases hout with hl | hr'
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hl.le.trans (min_le_left _ _)))
        (sub_nonpos.mpr (hl.le.trans (min_le_right _ _)))
    · exact mul_nonneg (sub_nonneg.mpr ((le_max_left _ _).trans hr'.le))
        (sub_nonneg.mpr ((le_max_right _ _).trans hr'.le))
  have hratio : pairRatio b a q x z y = 1 - F y := pairRatio_eq ..
  rw [hratio]
  linarith only [mul_le_mul_of_nonneg_right hL hprod, hsec]

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.OutwardInvasion

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.EquilibriumPermutation
open FiniteEquilibrium Set

private lemma pot_comp {k l : ℕ} (e : Fin k ≃ Fin l) (b a q : ℝ) (X w : Fin l → ℝ) :
    pot b a q (X ∘ e) (w ∘ e) = pot b a q X w := by
  unfold pot
  simp only [Function.comp_apply]
  have hinner (i : Fin k) : (∑ j, w (e i) * competition a (X (e i)) (X (e j)) * w (e j)) =
      ∑ j : Fin l, w (e i) * competition a (X (e i)) (X j) * w j :=
    e.sum_comp (fun j => w (e i) * competition a (X (e i)) (X j) * w j)
  rw [Finset.sum_congr rfl (fun i _ => hinner i),
    e.sum_comp (fun i => ∑ j : Fin l, w i * competition a (X i) (X j) * w j),
    e.sum_comp (fun i => activeMonomorphic b q (X i) * w i)]

-- Relabeling distinct traits relabels the unique minimizing density vector by the same
-- equivalence.
private theorem select_reindex {k l : ℕ} (e : Fin k ≃ Fin l) {b a q : ℝ} (ha : 0 < a) (hst :
    q ≤ 1 / b ^ 2)
    {X : Fin l → ℝ} (hX : Function.Injective X) : select b a q (X ∘ e) = select b a q X ∘ e := by
  let w := select b a q X
  have hm : w ∈ {v : Fin l → ℝ | v ∈ Icc 0 1 ∧ IsMinOn (pot b a q X) (Icc 0 1) v} := by
    rw [argmin_box ha hst hX]; exact mem_singleton _
  have hr : (w ∘ e) ∈ {v : Fin k → ℝ | v ∈ Icc 0 1 ∧ IsMinOn (pot b a q (X ∘ e)) (Icc 0 1) v} := by
    refine ⟨⟨fun i => hm.1.1 (e i), fun i => hm.1.2 (e i)⟩, isMinOn_iff.mpr ?_⟩
    intro v hv
    rw [pot_comp e]
    have hle := isMinOn_iff.mp hm.2 (v ∘ e.symm) ⟨fun i => hv.1 (e.symm i), fun i => hv.2 (e.symm
      i)⟩
    have hvec : (v ∘ e.symm) ∘ e = v := by funext i; simp
    rwa [← pot_comp e b a q X (v ∘ e.symm), hvec] at hle
  rw [argmin_box ha hst (hX.comp e.injective), mem_singleton_iff] at hr
  exact hr.symm

-- Reordering the inputs reorders (and neither adds nor removes) the surviving traits.
private theorem perm_settled {b a q : ℝ} (ha : 0 < a) (hst : q ≤ 1 / b ^ 2) {s t : List ℝ}
    (hp : s.Perm t) (hs : s.Nodup) : (settledTraits b a q s).Perm (settledTraits b a q t) := by
  classical
  have ht := hp.nodup_iff.mp hs
  have hsi := List.nodup_iff_injective_get.mp hs
  have hti := List.nodup_iff_injective_get.mp ht
  have hr : range s.get = range t.get := by
    ext y
    simpa only [mem_range, ← List.mem_iff_get] using (hp.mem_iff (a := y))
  let C : range s.get ≃ range t.get := ⟨fun y => ⟨y.1, hr ▸ y.2⟩, fun y => ⟨y.1, hr.symm ▸ y.2⟩,
    fun _ => rfl, fun _ => rfl⟩
  let e := ((Equiv.ofInjective s.get hsi).trans C).trans (Equiv.ofInjective t.get hti).symm
  have htrait (i : Fin s.length) : t.get (e i) = s.get i := by
    have he := (Equiv.ofInjective t.get hti).apply_symm_apply (C (Equiv.ofInjective s.get hsi i))
    exact congrArg Subtype.val he
  have hw := select_reindex e ha hst hti
  rw [show t.get ∘ e = s.get from funext htrait, ← select_list, ← select_list] at hw
  let f (i : Fin s.length) := (s.get i, equilibrium b a q s i)
  let g (i : Fin t.length) := (t.get i, equilibrium b a q t i)
  have hpair (i) : f i = g (e i) := Prod.ext (htrait i).symm (congrFun hw i)
  have hperm : (List.ofFn f).Perm (List.ofFn g) := by
    refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
    · exact List.nodup_ofFn.mpr (fun _ _ h => hsi (congrArg Prod.fst h))
    · exact List.nodup_ofFn.mpr (fun _ _ h => hti (congrArg Prod.fst h))
    · intro v
      simp only [List.mem_ofFn]
      exact ⟨fun ⟨i, h⟩ => ⟨e i, (hpair i).symm.trans h⟩, fun ⟨j, h⟩ =>
        ⟨e.symm j, (hpair _).trans (by simpa using h)⟩⟩
  let F (l : List ℝ) := ((List.ofFn fun i : Fin l.length => (l.get i, equilibrium b a q l i)).filter
    (fun p => 0 < p.2)).map Prod.fst
  change (F s.dedup).Perm (F t.dedup)
  rw [hs.dedup, ht.dedup]
  exact (hperm.filter _).map _

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.EquilibriumPermutation

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.TraitInterval
open Set MeasureTheory
open TraitListMeasurability
attribute [local instance] instTraitListMeasurableSpace

-- A mutually invadable pair in either list order.
private def pair (b a q : ℝ) (s : List ℝ) := s.length = 2 ∧
  0 < invasionFitness b a q (fstT s) (sndT s) ∧ 0 < invasionFitness b a q (sndT s) (fstT s)

-- Mutual invasion of the two listed traits is a measurable state predicate.
@[fun_prop] private theorem meas_pair (b a q : ℝ) : Measurable (pair b a q) := by
  unfold pair
  apply Measurable.and (measurableSet_eq_fun measurable_length measurable_const).mem
  apply Measurable.and <;> apply measurableSet_setOfPred.mp <;> apply measurableSet_lt
      measurable_const <;>
    unfold invasionFitness birth activeMonomorphic competitionDeathProbability competition birth <;>
      fun_prop

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.TraitInterval

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.PairSettlement
open Set TraitInterval InvasionCone TwoTraitEquilibrium LocalPressure EcologicalSettlement
    EquilibriumPermutation OutwardInvasion

private lemma summarize {b a q l r : ℝ} {t : List ℝ} (h : t.Perm [l, r]) (hlt : l < r)
    (h₁ : 0 < invasionFitness b a q l r) (h₂ : 0 < invasionFitness b a q r l) :
    pair b a q t ∧ lo t = l ∧ hi t = r := by
  rcases List.perm_pair.mp h with rfl | rfl <;> simp [pair, lo, hi, hlt.le, h₁, h₂]

-- For an outward proposal, the settled list has the new extremal traits, which are mutually
-- invading. Appending the mutant need not have produced a sorted list.
private theorem append_outer {b a q : ℝ} (ha : 0 < a) (hst : q < 1 / b ^ 2) (hbr : 0 < 1 / a ^ 2 - 1
    / b ^ 2 + q) :
    ∃ δ > 0, ∀ x ∈ Icc (-δ) δ, ∀ z ∈ Icc (-δ) δ, ∀ y ∈ Icc (-δ) δ, x ≠ z →
      0 < invasionFitness b a q x z → 0 < invasionFitness b a q z x → (y < min x z ∨ max x z < y) →
      let t := settledTraits b a q [x, z, y]
      pair b a q t ∧ lo t = min (min x z) y ∧ hi t = max (max x z) y := by
  obtain ⟨δ, hδ, H⟩ := settled_triple ha hbr
  refine ⟨δ, hδ, fun x hx z hz y hy hne h1 h2 hout => ?_⟩
  let l := min x z
  let r := max x z
  have hh : l < r ∧ l ∈ Icc (-δ) δ ∧ r ∈ Icc (-δ) δ ∧ [x, z].Perm [l, r] ∧
      0 < invasionFitness b a q l r ∧ 0 < invasionFitness b a q r l := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [l, r, min_eq_left h.le, max_eq_right h.le] using
        (show x < z ∧ x ∈ _ ∧ z ∈ _ ∧ [x, z].Perm [x, z] ∧ _ ∧ _ from ⟨h, hx, hz, .refl _, h1, h2⟩)
    · simpa [l, r, min_eq_right h.le, max_eq_left h.le] using
        (show z < x ∧ z ∈ _ ∧ x ∈ _ ∧ [x, z].Perm [z, x] ∧ _ ∧ _ from ⟨h, hz, hx, .swap _ _ [], h2,
          h1⟩)
  obtain ⟨hlt, hl, hr, hperm, hi, hj⟩ := hh
  have hpx : [x, z, y].Perm [l, r, y] := hperm.append_right [y]
  change pair b a q _ ∧ lo _ = min l y ∧ TraitInterval.hi _ = max r y
  rcases hout with hleft | hright
  · change y < l at hleft
    have ex := extend_pair hst hbr hleft.le hlt (le_rfl : r ≤ r) hi hj
    have hsort := H y hy r hr l hleft hlt ex.1 ex.2
    have perm : [x, z, y].Perm [y, l, r] := hpx.trans (List.perm_append_comm (l₁ := [l, r]) (l₂ :=
      [y]))
    have hn : [y, l, r].Nodup := by simp [hleft.ne, (hleft.trans hlt).ne, hlt.ne]
    have hh := perm_settled ha hst.le perm (perm.nodup_iff.mpr hn)
    rw [hsort] at hh
    rw [min_eq_right hleft.le, max_eq_left (hleft.trans hlt).le]
    exact summarize hh (hleft.trans hlt) ex.1 ex.2
  · change r < y at hright
    have ex := extend_pair hst hbr (le_rfl : l ≤ l) hlt hright.le hi hj
    have hsort := H l hl y hy r hlt hright ex.1 ex.2
    have hn : [l, r, y].Nodup := by simp [hlt.ne, hright.ne, (hlt.trans hright).ne]
    have hh := perm_settled ha hst.le hpx (hpx.nodup_iff.mpr hn)
    rw [hsort] at hh
    rw [min_eq_left (hlt.trans hright).le, max_eq_right hright.le]
    exact summarize hh (hlt.trans hright) ex.1 ex.2

-- At either endpoint and throughout the interval between two coexisting residents near zero,
-- the fitness-to-birth ratio is nonpositive, regardless of list order.
private theorem inside_ratio {b a q : ℝ} (ha : 0 < a) (hbr : 0 < 1 / a ^ 2 - 1 / b ^ 2 + q) :
    ∃ δ > 0, ∀ x ∈ Icc (-δ) δ, ∀ z ∈ Icc (-δ) δ, ∀ y ∈ Icc (min x z) (max x z), x ≠ z →
      0 < invasionFitness b a q x z → 0 < invasionFitness b a q z x →
        pairRatio b a q x z y ≤ 0 := by
  obtain ⟨δ, hδ, H⟩ := local_pressure_concave b a q hbr
  refine ⟨δ, hδ, fun x hx z hz y hy hne h1 h2 => ?_⟩
  let v := equilibrium b a q [x, z]
  let N := activeMonomorphic b q
  let F (t : ℝ) := competition a t x * v 0 / N t + competition a t z * v 1 / N t
  obtain ⟨hv, hx0, hz0⟩ := pair_balance_of_mutual ha hne h1 h2
  have hc : ConcaveOn ℝ (Icc (-δ) δ) F := ((H x hx _ (hv 0)).add (H z hz _ (hv 1))).concaveOn
  have hN (t) : 0 < N t := div_pos (Real.exp_pos _) (Real.exp_pos _)
  obtain ⟨hfx, hfz⟩ : F x = 1 ∧ F z = 1 :=
    LocalPressure.unit_pressure_at_residents (N := N) hx0 hz0 (hN x).ne' (hN z).ne'
  have hle := hc.ge_on_segment hx hz (z := y) (by rw [segment_eq_uIcc]; exact hy)
  rw [hfx, hfz, min_self] at hle
  have he : pairRatio b a q x z y = 1 - F y := pairRatio_eq ..
  rw [he]
  exact sub_nonpos.mpr hle

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.PairSettlement

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.MutationAttempt
open MeasureTheory ProbabilityTheory Set
open MutationKernel EcologicalMarkovKernel
open scoped ENNReal
attribute [local instance] instTraitListMeasurableSpace

-- Relative fitness before clipping to an acceptance probability.
private noncomputable def ratio (b a q : ℝ) (s : List ℝ) (y : ℝ) :=
  (birth b y - competitionDeathProbability q y * ∑ j, competition a y (s.get j) * equilibrium b a q
      s j) / birth b y

private noncomputable def U (b a q : ℝ) (s : List ℝ) (y : ℝ) := max 0 (min 1 (ratio b a q s y))
private lemma reply_eq (b a q ε : ℝ) (s : List ℝ) (i : Fin s.length) (h : ℝ) :
    let y := s.get i + ε * h
    reply b a q ε i s.get (equilibrium b a q s) h =
      ENNReal.ofReal (U b a q s y) • Measure.dirac (settledTraits b a q (s++[y])) +
      ENNReal.ofReal (1 - U b a q s y) • Measure.dirac s := by simp only [reply, U, ratio,
        List.ofFn_get]

-- The exact mixture formula for the measurable extension, on any distinct resident list
-- with positive total intensity, evaluated on a measurable event of next states.
private theorem attempt_apply {b a q m ε : ℝ} {s : List ℝ} (ha : 0 < a) (hst : q ≤ 1 / b ^ 2) (hs :
    s.Nodup)
    (ρ : NNReal) (ht : 0 < ∑ i, mutationIntensity b a q m s i) {B : Set (List ℝ)} (hB :
      MeasurableSet B) :
    safeStep b a q m ρ ε s B = ∑ i, ENNReal.ofReal (mutationIntensity b a q m s i / ∑ j,
      mutationIntensity b a q m s j) *
      ∫⁻ h, reply b a q ε i s.get (equilibrium b a q s) h B ∂mutationLaw ρ (s.get i) := by
  classical
  rw [safeStep_eq b a q m ρ ε hs, ← stepVec_original]
  unfold stepVec
  unfold mutationIntensity at ht ⊢
  simp only [ite_eq_left ht, sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hr : Measurable (reply b a q ε i s.get (equilibrium b a q s)) :=
    measurable_reply (X := fun _ : ℝ => s.get) (w := fun _ => equilibrium b a q s) (h := id)
      ha hst ε i measurable_const measurable_const measurable_id
  rw [Measure.bind_apply hB hr.aemeasurable]

private lemma norm_weights {b a q m : ℝ} {s : List ℝ} (hm : 0 ≤ m)
    (ht : 0 < ∑ i, mutationIntensity b a q m s i) :
    (∑ i, ENNReal.ofReal (mutationIntensity b a q m s i / ∑ j, mutationIntensity b a q m s j)) =
      1 := by
  have hn (i) : 0 ≤ equilibrium b a q s i := by
    classical
    unfold equilibrium
    split_ifs with h
    · exact h.choose_spec.1 i
    · exact le_rfl
  have hI (i) : 0 ≤ mutationIntensity b a q m s i := mul_nonneg (mul_nonneg hm (Real.exp_pos _).le)
      (hn i)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hI i) ht.le), ← Finset.sum_div]
  simp [div_self ht.ne']

-- A measurable next-state event occurs almost surely if it contains the current state
-- and every accepted outcome for supported proposals.
private theorem attempt_full {b a q m ε : ℝ} {s : List ℝ} {ρ : NNReal} (ha : 0 < a) (hst : q ≤ 1 / b
    ^ 2) (hm : 0 ≤ m)
    (hρ : 0 < ρ) (hs : valid s) {B : Set (List ℝ)} (hB : MeasurableSet B) (hstay : s ∈ B)
    (hnext : ∀ i : Fin s.length, ∀ h : ℝ, |h| ≤ 4 → let y := s.get i + ε * h
      0 < ratio b a q s y → settledTraits b a q (s++[y]) ∈ B) : safeStep b a q m ρ ε s B = 1 := by
  classical
  by_cases ht : 0 < ∑ i, mutationIntensity b a q m s i
  · rw [attempt_apply ha hst hs.1 ρ ht hB]
    have hint (i : Fin s.length) : (∫⁻ h, reply b a q ε i s.get (equilibrium b a q s) h B
      ∂mutationLaw ρ (s.get i)) = 1 := by
      have hvalid := hs.2 _ (List.get_mem _ i)
      have haux : ∀ᵐ h ∂mutationLaw ρ (s.get i), reply b a q ε i s.get (equilibrium b a q s) h B =
        1 := by
        filter_upwards [MutationLaw.scaled_mutant_in_range ρ (ε := 1) (by constructor <;> norm_num)
          hvalid] with h hh
        have hbound : |h| ≤ 4 := abs_le.mpr ⟨by linarith only [hh.1, hvalid.2], by linarith only
          [hh.2, hvalid.1]⟩
        rw [reply_eq]
        let y := s.get i + ε * h
        let u := U b a q s y
        change ENNReal.ofReal u * Measure.dirac (settledTraits b a q (s++[y])) B +
          ENNReal.ofReal (1 - u) * Measure.dirac s B = 1
        rw [Measure.dirac_apply_of_mem hstay, mul_one]
        by_cases hf : 0 < ratio b a q s y
        · have h0 : 0 ≤ u := le_max_left _ _
          have h1 : u ≤ 1 := max_le zero_le_one (min_le_left _ _)
          rw [Measure.dirac_apply_of_mem (hnext i h hbound hf), mul_one,
            ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)]
          simp
        · have hu : u = 0 := max_eq_left ((min_le_right _ _).trans (le_of_not_gt hf))
          simp [hu]
      rw [lintegral_congr_ae haux]
      simpa using (MutationLaw.mutation_probability hρ (s.get i)).measure_univ
    simp only [hint, mul_one, norm_weights hm ht]
  · rw [safeStep_eq b a q m ρ ε hs.1]
    simp only [mutationStep, ite_eq_right ht, Measure.dirac_apply_of_mem hstay]

-- If every parent has a proposal window of mass at least `p` on which acceptance is at
-- least `c` and settlement lies in `B`, then the *mixture* has mass at least `ofReal c * p` on `B`.
private theorem attempt_lower {b a q m ε c : ℝ} {s : List ℝ} {ρ : NNReal} {p : ℝ≥0∞}
    (ha : 0 < a) (hst : q ≤ 1 / b ^ 2) (hm : 0 ≤ m) (hs : s.Nodup) (hc : c ≤ 1)
    (ht : 0 < ∑ i, mutationIntensity b a q m s i) {B : Set (List ℝ)} (hB : MeasurableSet B)
    (hw : ∀ i : Fin s.length, ∃ W : Set ℝ, MeasurableSet W ∧ p ≤ gaussianReal 0 (ρ ^ 2) W ∧
      W ⊆ Icc (-2 - s.get i) (2 - s.get i) ∧ ∀ h ∈ W, let y := s.get i + ε * h
        c ≤ ratio b a q s y ∧ settledTraits b a q (s++[y]) ∈ B) :
    ENNReal.ofReal c * p ≤ safeStep b a q m ρ ε s B := by
  classical
  let w (i) := ENNReal.ofReal (mutationIntensity b a q m s i / ∑ j, mutationIntensity b a q m s j)
  have hsum : ∑ i, w i = 1 := norm_weights hm ht
  rw [attempt_apply ha hst hs ρ ht hB]
  have lower (i) : ENNReal.ofReal c * p ≤ ∫⁻ h, reply b a q ε i s.get (equilibrium b a q s) h B
      ∂mutationLaw ρ (s.get i) := by
    obtain ⟨W, hW, hmass, hinc, H⟩ := hw i
    calc
      _ ≤ ENNReal.ofReal c * mutationLaw ρ (s.get i) W := mul_le_mul_of_nonneg_left
        (hmass.trans (MutationWindows.proposal_mass_lower _ hW hinc)) zero_le
      _ = ∫⁻ _ in W, ENNReal.ofReal c ∂mutationLaw ρ (s.get i) := by simp
      _ ≤ ∫⁻ h in W, reply b a q ε i s.get (equilibrium b a q s) h B ∂mutationLaw ρ (s.get i) := by
        apply setLIntegral_mono' hW
        intro h hh
        obtain ⟨hr, hs'⟩ := H h hh
        rw [reply_eq, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hs', mul_one]
        exact (ENNReal.ofReal_le_ofReal ((le_min hc hr).trans (le_max_right _ _))).trans
          (le_add_right le_rfl)
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
  calc
    _ = ∑ i, w i * (ENNReal.ofReal c * p) := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lower i) zero_le

-- The two windows used for steps of magnitude between one quarter and one half.
private noncomputable def jumpWindow (positive : Bool) : Set ℝ := if positive then Icc (1 / 4)
    (1 / 2) else Icc (-1 / 2) (-1 / 4)

-- Both signs of the proposed jump have at least this much unconditioned Gaussian mass.
private noncomputable def jumpMass (ρ : NNReal) := min (gaussianReal 0 (ρ ^ 2) (jumpWindow true))
  (gaussianReal 0 (ρ ^ 2) (jumpWindow false))

-- Strict positivity of the common proposal mass.
private theorem jumpMass_pos {ρ : NNReal} (hρ : 0 < ρ) : 0 < jumpMass ρ :=
  lt_min (MutationLaw.gaussian_Icc_pos hρ (by norm_num)) (MutationLaw.gaussian_Icc_pos hρ
      (by norm_num))

-- For residents of absolute value at most one, either jump window lies in the mutation support.
private theorem jumpWindow_spec (ρ : NNReal) (sign : Bool) {x : ℝ} (hx : |x| ≤ 1) :
    MeasurableSet (jumpWindow sign) ∧ jumpMass ρ ≤ gaussianReal 0 (ρ ^ 2) (jumpWindow sign) ∧
      jumpWindow sign ⊆ Icc (-2 - x) (2 - x) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  cases sign with
  | false =>
    refine ⟨measurableSet_Icc, min_le_right _ _, ?_⟩
    intro h hh; obtain ⟨h1, h2⟩ := hh; constructor <;> linarith
  | true =>
    refine ⟨measurableSet_Icc, min_le_left _ _, ?_⟩
    intro h hh; obtain ⟨h1, h2⟩ := hh; constructor <;> linarith

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.MutationAttempt

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.MonomorphicPhase
open MeasureTheory ProbabilityTheory Set
open MutationAttempt MutationKernel EcologicalMarkovKernel TraitInterval TwoTraitEquilibrium
    InvasionCone EcologicalSettlement MutationWindows
open scoped ENNReal
attribute [local instance] instTraitListMeasurableSpace
attribute [local fun_prop] TraitListMeasurability.measurable_length

-- The permitted outcomes of an attempt before coexistence. A newly coexisting pair is
-- narrow and contains the old resident, which must already be close to zero.
private def monoOK (b a q η ε x : ℝ) (t : List ℝ) : Prop :=
  (t.length = 1 ∧ |fstT t| ≤ |x|) ∨
    (pair b a q t ∧ |x| < η / 4 ∧ lo t ≤ x ∧ x ≤ hi t ∧ width t ≤ 4 * ε)

-- A favorable monomorphic attempt either produces a pair or cuts the absolute trait by a quarter
-- step.
private def monoAdv (ε x : ℝ) (t : List ℝ) : Prop := t.length = 2 ∨ (t.length = 1 ∧ |fstT t| ≤ |x|-ε
    / 4)

private lemma measOK (b a q η ε x : ℝ) : MeasurableSet {t | monoOK b a q η ε x t} := by
  apply Measurable.setOf
  unfold monoOK
  fun_prop (disch := first | exact TraitListMeasurability.measurable_length | assumption)

-- The progress event is measurable.
private theorem measAdv (ε x : ℝ) : MeasurableSet {t | monoAdv ε x t} := by
  apply Measurable.setOf
  unfold monoAdv
  fun_prop (disch := exact TraitListMeasurability.measurable_length)

private lemma one_ratio (b a q x y : ℝ) : ratio b a q [x] y = invasionFitness b a q x y / birth b
    y := by
  have hsum (f : Fin [x].length → ℝ) : ∑ j, f j = f 0 := Fin.sum_univ_one f
  simp only [ratio, hsum, equilibrium_singleton, invasionFitness]
  change (birth b y - competitionDeathProbability q y * (competition a y x * activeMonomorphic b q
      x)) / _ = _
  ring

private lemma inward_of_exclusion {b a q x y : ℝ} (ha : 0 < a) (hst : q < 1 / b ^ 2) (hne : x ≠ y)
    (hr : invasionFitness b a q y x ≤ 0) : |y| < |x| := by
  have h := not_lt.mp (fun h => hr.not_gt (invasion_pos_iff.mpr h))
  change (x - y) * ((1 / a ^ 2) * (x - y) - (1 / b ^ 2 - q) * (y + x)) ≤ 0 at h
  have hp := mul_pos (one_div_pos.mpr (sq_pos_of_pos ha)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  apply sq_lt_sq.mp
  apply lt_of_mul_lt_mul_left (a := 1 / b ^ 2 - q)
  · linarith only [h, hp]
  · exact (sub_pos.mpr hst).le

-- Under the small-step inequality, every allowed monomorphic attempt satisfies `monoOK`.
private theorem mono_safe {b a q m ε η x : ℝ} {ρ : NNReal} (ha : 0 < a) (hst : q < 1 / b ^ 2)
    (hbr : 0 < 1 / a ^ 2 - 1 / b ^ 2 + q) (hm : 0 ≤ m) (hρ : 0 < ρ) (hε : 0 ≤ ε) (hx : |x| ≤ 1)
    (hsmall : (1 / a ^ 2 + (1 / b ^ 2 - q)) * (4 * ε) < 2 * (1 / b ^ 2 - q) * (η / 4)) :
    safeStep b a q m ρ ε [x] {t | monoOK b a q η ε x t} = 1 := by
  have hvalid : valid [x] := ⟨by simp, by simpa using (show x ∈ Icc (-2) 2 from
    ⟨by linarith only [(abs_le.mp hx).1], by linarith only [(abs_le.mp hx).2]⟩)⟩
  apply attempt_full ha hst.le hm hρ hvalid (measOK ..) (Or.inl ⟨rfl, le_rfl⟩)
  intro i h hh
  have hget : [x].get i = x := by
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0; rw [hi]; rfl
  rw [hget]
  dsimp only
  let y := x + ε * h
  intro hf
  rw [one_ratio] at hf
  have hbirth : 0 < birth b y := Real.exp_pos _
  have hi : 0 < invasionFitness b a q x y := by simpa using (lt_div_iff₀ hbirth).mp hf
  have hne : x ≠ y := by intro he; exact hi.ne' (he ▸ (Fitness.singular b a q).diag x)
  change monoOK b a q η ε x (settledTraits b a q [x, y])
  by_cases hr : 0 < invasionFitness b a q y x
  · rw [settled_pair_of_mutual ha hne hi hr]
    have hlen : |y - x| ≤ 4 * ε := by
      dsimp [y]; rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hε, mul_comm 4 ε]; gcongr
    have hnear : |x| < η / 4 := by
      by_contra! hfar
      have hA : 0 ≤ 1 / a ^ 2 + (1 / b ^ 2 - q) := add_nonneg (by positivity) (sub_pos.mpr hst).le
      have hc := (mul_le_mul_of_nonneg_left hlen hA).trans_lt (hsmall.trans_le
        (mul_le_mul_of_nonneg_left hfar (by linarith only [hst] : 0 ≤ 2 * (1 / b ^ 2 - q))))
      exact hr.not_ge (short_step hst hbr hc hi).2
    exact Or.inr ⟨⟨rfl, hi, hr⟩, hnear, min_le_left _ _, le_max_left _ _, by rwa [width_pair]⟩
  · rw [replaces ha hne (not_lt.mp hr)]
    exact Or.inl ⟨rfl, (inward_of_exclusion ha hst hne (not_lt.mp hr)).le⟩

private theorem desc_geom {x ε h : ℝ} (hp : 0 < ε) (hx : ε / 2 < |x|) (hh : h ∈ jumpWindow (decide
    (x < 0))) :
    |x + ε * h| ≤ |x|-ε / 4 ∧ (ε / 4) ^ 2 ≤ (x + ε * h - x) ^ 2 ∧ x * (x + ε * h - x) ≤ 0 := by
  rw [add_sub_cancel_left]
  by_cases hn : x < 0
  · simp only [hn, decide_true, jumpWindow, ite_true] at hh
    obtain ⟨h1, h2⟩ := hh
    rw [abs_of_neg hn] at hx ⊢
    have hl := mul_le_mul_of_nonneg_left h1 hp.le
    have hu := mul_le_mul_of_nonneg_left h2 hp.le
    rw [abs_of_nonpos (by linarith : x + ε * h ≤ 0)]
    exact ⟨by linarith, pow_le_pow_left₀ (by positivity) (by linarith) 2,
      mul_nonpos_of_nonpos_of_nonneg hn.le (by linarith)⟩
  · have hpos := le_of_not_gt hn
    simp only [hn, decide_false, jumpWindow] at hh
    obtain ⟨h1, h2⟩ := hh
    rw [abs_of_nonneg hpos] at hx ⊢
    have hl := mul_le_mul_of_nonneg_left h1 hp.le
    have hu := mul_le_mul_of_nonneg_left h2 hp.le
    rw [abs_of_nonneg (by linarith : 0 ≤ x + ε * h)]
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ ε / 4) (by linarith : ε / 4 ≤ -(ε * h)) 2
    exact ⟨by linarith, by simpa using hs, mul_nonpos_of_nonneg_of_nonpos hpos (by linarith)⟩

-- Uniform one-step progress over all singleton states of absolute value at most one:
-- either establish coexistence or reduce the absolute trait by at least `ε/4`.
private theorem mono_progress {b a q m ε : ℝ} {ρ : NNReal} (ha : 0 < a) (hst : q < 1 / b ^ 2)
    (hbr : 0 < 1 / a ^ 2 - 1 / b ^ 2 + q) (hm : 0 < m) (hρ : 0 < ρ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ p : ℝ≥0∞, 0 < p ∧ ∀ x : ℝ, |x| ≤ 1 → p ≤ safeStep b a q m ρ ε [x] {t | monoAdv ε x t} := by
  classical
  obtain ⟨pc, hpc, H⟩ := uniform_core_coexistence ha hm hρ hst hbr hε hε1
  let T := 1 / a ^ 2 - 1 / b ^ 2 + q
  let c := 1 - Real.exp (-T * (ε / 4) ^ 2 / 2)
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hbr) (sq_pos_of_pos (by positivity))) (by norm_num)))
  have hcle : c ≤ 1 := by dsimp [c]; linarith only [Real.exp_pos (-T * (ε / 4) ^ 2 / 2)]
  let pd := ENNReal.ofReal c * jumpMass ρ
  have hpd : 0 < pd := pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne'
      (jumpMass_pos hρ).ne')
  refine ⟨min pc pd, lt_min hpc hpd, fun x hx => ?_⟩
  by_cases hcore : |x| ≤ ε / 2
  · rw [safeStep_eq b a q m ρ ε (by simp : [x].Nodup)]
    exact (min_le_left _ _).trans ((H x hcore).trans (measure_mono (fun _ h => Or.inl h)))
  · have htot : 0 < ∑ i, mutationIntensity b a q m [x] i := by
      rw [show (∑ i, mutationIntensity b a q m [x] i) = mutationIntensity b a q m [x] 0 from
        Fin.sum_univ_one _]
      rw [mutationIntensity, equilibrium_singleton]
      exact mul_pos (mul_pos hm (Real.exp_pos _)) (div_pos (Real.exp_pos _) (Real.exp_pos _))
    apply le_trans (min_le_right _ _)
    apply attempt_lower ha hst.le hm.le (by simp) hcle htot (measAdv ..)
    intro i
    have hget : [x].get i = x := by
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0; rw [hi]; rfl
    rw [hget]
    let sign := decide (x < 0)
    obtain ⟨hW, hM, hinc⟩ := jumpWindow_spec ρ sign hx
    refine ⟨jumpWindow sign, hW, hM, hinc, fun h hh => ?_⟩
    obtain ⟨hdec, hmag, hsg⟩ := desc_geom hε (lt_of_not_ge hcore) hh
    let y := x + ε * h
    have hr : c ≤ invasionFitness b a q x y / birth b y := inward_acceptance hst.le hbr hmag hsg
    refine ⟨(one_ratio b a q x y) ▸ hr, ?_⟩
    have hf : 0 < invasionFitness b a q x y := by
      have hbirth : 0 < birth b y := Real.exp_pos _
      simpa using (lt_div_iff₀ hbirth).mp (hc.trans_le hr)
    have hne : x ≠ y := by intro he; exact hf.ne' (he ▸ (Fitness.singular b a q).diag x)
    change monoAdv ε x (settledTraits b a q [x, y])
    by_cases hrev : 0 < invasionFitness b a q y x
    · rw [settled_pair_of_mutual ha hne hf hrev]; exact Or.inl rfl
    · rw [replaces ha hne (le_of_not_gt hrev)]; exact Or.inr ⟨rfl, hdec⟩

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.MonomorphicPhase

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.DimorphicPhase
open Set MeasureTheory ProbabilityTheory
open MutationAttempt MutationKernel EcologicalMarkovKernel TraitInterval TwoTraitEquilibrium
    PairSettlement OutwardInvasion MutationWindows
open scoped ENNReal
attribute [local instance] instTraitListMeasurableSpace

-- A continuing dimorphic step encloses the previous interval and moves neither extremum by
-- more than the support bound.
private def dimOK (b a q ε : ℝ) (s t : List ℝ) : Prop := pair b a q t ∧ lo t ≤ lo s ∧ hi s ≤ hi t ∧
  lo s - 4 * ε ≤ lo t ∧ hi t ≤ hi s + 4 * ε

private theorem measOK (b a q ε : ℝ) (s : List ℝ) : MeasurableSet {t | dimOK b a q ε s t} := by
  apply Measurable.setOf; unfold dimOK; fun_prop

private lemma pair_ratio_eq (b a q x z y : ℝ) : ratio b a q [x, z] y = pairRatio b a q x z y := by
  unfold ratio pairRatio
  rw [show (∑ j, competition a y ([x, z].get j) * equilibrium b a q [x, z] j) = _ from
      Fin.sum_univ_two _]
  rfl

private theorem outside_step {l r v ε h : ℝ} (hlr : l < r) (hv : v = l ∨ v = r) (hε : 0 < ε)
    (hh : h ∈ jumpWindow (decide (v = r))) :
    let y := v + ε * h
    (y < l ∨ r < y) ∧ (ε / 4) ^ 2 ≤ (y - l) * (y - r) ∧ ε / 4 + (r - l) ≤ max r y - min l y := by
  dsimp only
  rcases hv with hv | hv <;> subst v
  · simp only [hlr.ne, decide_false, jumpWindow] at hh
    obtain ⟨h1, h2⟩ := hh
    have hm := mul_le_mul_of_nonneg_left h2 hε.le
    have he : l + ε * h < l := by linarith
    have em : ε / 4 ≤ l - (l + ε * h) := by linarith
    have ez : ε / 4 ≤ r - (l + ε * h) := by linarith
    rw [max_eq_left (he.trans hlr).le, min_eq_right he.le]
    refine ⟨Or.inl he, ?_, by linarith⟩
    nlinarith only [mul_le_mul em ez (by positivity) (by linarith : 0 ≤ l - (l + ε * h))]
  · simp only [decide_true, jumpWindow, ite_true] at hh
    obtain ⟨h1, h2⟩ := hh
    have hm := mul_le_mul_of_nonneg_left h1 hε.le
    have he : r < r + ε * h := by linarith
    have em : ε / 4 ≤ r + ε * h - l := by linarith
    have ez : ε / 4 ≤ r + ε * h - r := by linarith
    rw [max_eq_right he.le, min_eq_left (hlr.trans he).le]
    refine ⟨Or.inr he, ?_, by linarith⟩
    nlinarith only [mul_le_mul em ez (by positivity) (by linarith : 0 ≤ r + ε * h - l)]

-- Uniform step estimates for an active dimorphic pair: the interval can only expand, and
-- with a fixed positive probability its width increases by at least a quarter mutation step.
private theorem dimorphic_step {b a q m : ℝ} {ρ : NNReal} (ha : 0 < a) (hst : q < 1 / b ^ 2)
    (hbr : 0 < 1 / a ^ 2 - 1 / b ^ 2 + q) (hm : 0 < m) (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ η ε : ℝ, η ≤ δ → η ≤ 1 → 0 < ε → 4 * ε ≤ η / 4 → ∃ p : ℝ≥0∞, 0 < p ∧
      ∀ x z : ℝ, |x| ≤ 3 * η / 4 → |z| ≤ 3 * η / 4 → pair b a q [x, z] →
        safeStep b a q m ρ ε [x, z] {t | dimOK b a q ε [x, z] t} = 1 ∧
        p ≤ safeStep b a q m ρ ε [x, z] {t | width [x, z] + ε / 4 ≤ width t} := by
  classical
  obtain ⟨d₁, hd₁, Hout⟩ := append_outer ha hst hbr
  obtain ⟨d₂, hd₂, Hin⟩ := inside_ratio ha hbr
  obtain ⟨d₃, hd₃, Hmargin⟩ := outward_margin ha hbr
  let δ := min d₁ (min d₂ d₃)
  refine ⟨δ, lt_min hd₁ (lt_min hd₂ hd₃), fun η ε hη hη1 hε he => ?_⟩
  let T := 1 / a ^ 2 - 1 / b ^ 2 + q
  let c := min 1 ((T / 8) * (ε / 4) ^ 2)
  have hc : 0 < c := lt_min one_pos (mul_pos (div_pos hbr (by norm_num)) (sq_pos_of_pos
      (by positivity)))
  refine ⟨ENNReal.ofReal c * jumpMass ρ, pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr
      hc).ne' (jumpMass_pos hρ).ne'),
    fun x z hx hz hp => ?_⟩
  obtain ⟨_, h1, h2⟩ := hp
  change 0 < invasionFitness b a q x z at h1
  change 0 < invasionFitness b a q z x at h2
  have hne : x ≠ z := by intro h; subst z; exact h1.ne' ((Fitness.singular b a q).diag x)
  let l := min x z
  let r := max x z
  have hlr : l < r := by rcases lt_or_gt_of_ne hne with h | h <;> simp [l, r, h.le, h]
  have D₁ : η ≤ d₁ := hη.trans (min_le_left _ _)
  have D₂ : η ≤ d₂ := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have D₃ : η ≤ d₃ := hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have H {t d : ℝ} (ht : |t| ≤ η) (hd : η ≤ d) : t ∈ Icc (-d) d := abs_le.mp (ht.trans hd)
  have hxη : |x| ≤ η := by linarith only [hx, he, hε]
  have hzη : |z| ≤ η := by linarith only [hz, he, hε]
  have hind (i : Fin [x, z].length) : [x, z].get i = x ∨ [x, z].get i = z := by fin_cases i <;> simp
  have hside (i : Fin [x, z].length) : [x, z].get i = l ∨ [x, z].get i = r := by
    rcases le_total x z with h | h
    · simpa only [l, r, min_eq_left h, max_eq_right h] using hind i
    · simpa only [l, r, min_eq_right h, max_eq_left h] using (hind i).symm
  have hres (i : Fin [x, z].length) : |[x, z].get i| ≤ 3 * η / 4 := by
    rcases hind i with h | h
    · rw [h]; exact hx
    · rw [h]; exact hz
  have hdisp {h : ℝ} (hh : |h| ≤ 4) : |ε * h| ≤ 4 * ε := by
    rw [abs_mul, abs_of_pos hε, mul_comm 4 ε]; gcongr
  have hnear (i : Fin [x, z].length) {h : ℝ} (hh : |h| ≤ 4) : |[x, z].get i + ε * h| ≤ η :=
    (abs_add_le _ _).trans (by linarith only [hres i, hdisp hh, he])
  have validS : valid [x, z] := ⟨by simp [hne], fun y hy => by
    rcases List.mem_cons.mp hy with hy | hy
    · subst y; apply H hxη; linarith
    · rw [List.mem_singleton.mp hy]; apply H hzη; linarith⟩
  constructor
  · apply attempt_full ha hst.le hm.le hρ validS (measOK ..) ⟨⟨rfl, h1, h2⟩, le_rfl, le_rfl,
      by linarith, by linarith⟩
    intro i h hh
    dsimp only
    intro hfit
    let y := [x, z].get i + ε * h
    have hf : 0 < pairRatio b a q x z y := (pair_ratio_eq b a q x z y) ▸ hfit
    have hout : y < l ∨ r < y := by
      by_contra! hb
      exact hf.not_ge (Hin x (H hxη D₂) z (H hzη D₂) y ⟨hb.1, hb.2⟩ hne h1 h2)
    obtain ⟨hpair, hlo, hhi⟩ := Hout x (H hxη D₁) z (H hzη D₁) y (H (hnear i hh) D₁) hne h1 h2 hout
    change dimOK b a q ε [x, z] (settledTraits b a q [x, z, y])
    unfold dimOK
    change pair b a q _ ∧ lo _ ≤ l ∧ r ≤ hi _ ∧ l - 4 * ε ≤ lo _ ∧ hi _ ≤ r + 4 * ε
    rw [hlo, hhi]
    have hbounds : l ≤ [x, z].get i ∧ [x, z].get i ≤ r := by
      rcases hside i with h | h <;> rw [h] <;> simp [hlr.le]
    have hdy := abs_le.mp (hdisp hh)
    refine ⟨hpair, min_le_left _ _, le_max_left _ _, le_min (by linarith) ?_, max_le (by linarith)
      ?_⟩ <;>
      dsimp only [y] <;> linarith only [hbounds.1, hbounds.2, hdy.1, hdy.2]
  · have hv := pair_positive_of_mutual ha hne h1 h2
    have htot : 0 < ∑ i, mutationIntensity b a q m [x, z] i := by
      rw [show (∑ i, mutationIntensity b a q m [x, z] i) = _ from Fin.sum_univ_two _]
      exact add_pos (mul_pos (mul_pos hm (Real.exp_pos _)) (hv 0)) (mul_pos (mul_pos hm
        (Real.exp_pos _)) (hv 1))
    apply attempt_lower ha hst.le hm.le validS.1 (min_le_left _ _) htot (measurableSet_le
      measurable_const meas_width)
    intro i
    let v := [x, z].get i
    let sign := decide (v = r)
    obtain ⟨hW, hmass, hinc⟩ := jumpWindow_spec ρ sign (by linarith only [hres i, hη1] : |v| ≤ 1)
    refine ⟨jumpWindow sign, hW, hmass, hinc, fun h hh => ?_⟩
    let y := v + ε * h
    have hh4 : |h| ≤ 4 := by
      cases hs : sign <;> rw [hs] at hh <;> obtain ⟨hl, hu⟩ := hh <;> exact abs_le.mpr ⟨by linarith,
        by linarith⟩
    obtain ⟨hout, hmag, hgain⟩ := outside_step hlr (hside i) hε hh
    change (ε / 4) ^ 2 ≤ (y - l) * (y - r) at hmag
    have hdist : (ε / 4) ^ 2 ≤ (y - x) * (y - z) := by
      rcases le_total x z with h | h
      · simpa only [l, r, min_eq_left h, max_eq_right h] using hmag
      · simpa only [l, r, min_eq_right h, max_eq_left h, mul_comm (y - z) (y - x)] using hmag
    have hmarg := Hmargin x (H hxη D₃) z (H hzη D₃) y (H (hnear i hh4) D₃) hne h1 h2 hout
    obtain ⟨_, hlo, hhi⟩ := Hout x (H hxη D₁) z (H hzη D₁) y (H (hnear i hh4) D₁) hne h1 h2 hout
    refine ⟨(min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hdist (div_nonneg hbr.le
      (by norm_num))).trans
      (hmarg.trans_eq (pair_ratio_eq b a q x z y).symm)), ?_⟩
    change (r - l) + ε / 4 ≤ hi (settledTraits b a q [x, z, y]) - lo (settledTraits b a q [x, z, y])
    rw [hhi, hlo]
    exact (add_comm _ _).le.trans hgain

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.DimorphicPhase

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.BranchingWitness
open Set MeasureTheory TraitInterval MonomorphicPhase DimorphicPhase
attribute [local instance] instTraitListMeasurableSpace
attribute [local fun_prop] TraitListMeasurability.measurable_length

-- A singleton from which the monomorphic step estimates apply.
private def monoLive (s : List ℝ) := s.length = 1 ∧ |fstT s| ≤ 1
-- The local state condition needed to apply the two-resident transition estimates.
private def dimLive (b a q η : ℝ) (s : List ℝ) := pair b a q s ∧ |fstT s| ≤ 3 * η / 4 ∧ |sndT s| ≤ 3
    * η / 4
-- The two almost-sure transition rules, required only on their respective domains.
private def stepOK (b a q η ε : ℝ) (s t : List ℝ) :=
  (monoLive s → monoOK b a q η ε (fstT s) t) ∧ (dimLive b a q η s → dimOK b a q ε s t)
-- In the two-trait phase the interval still contains a point of the original entry zone;
-- the original monomorphic index also remains a witness.
private def phase (b a q η : ℝ) (z : ℕ → List ℝ) (n : ℕ) := monoLive (z n) ∨
  (pair b a q (z n) ∧ lo (z n) ≤ η / 4 ∧ -η / 4 ≤ hi (z n) ∧ ∃ i < n, segmentOK η z i n)

private lemma live_of_anchor {b a q η : ℝ} {s : List ℝ} (hp : pair b a q s) (hl : lo s ≤ η / 4)
    (hr : -η / 4 ≤ hi s) (hw : width s ≤ η / 2) : dimLive b a q η s := by
  obtain ⟨lb, ub⟩ := anchored_bounds hl hr hw
  obtain ⟨h1, h2, h3, h4⟩ := endpoint_bounds s
  exact ⟨hp, abs_le.mpr ⟨lb.trans h1, h2.trans ub⟩, abs_le.mpr ⟨lb.trans h3, h4.trans ub⟩⟩

private theorem phase_next {b a q η ε : ℝ} {z : ℕ → List ℝ} {n : ℕ} (hη : 0 < η)
    (hsmall : 4 * ε ≤ η / 4) (hs : phase b a q η z n) (hw : width (z n) ≤ η / 2)
    (hstep : stepOK b a q η ε (z n) (z (n + 1))) : phase b a q η z (n + 1) := by
  rcases hs with hm | ⟨hp, hl, hr, i, hi, hseg⟩
  · rcases hstep.1 hm with ⟨h1, h2⟩ | ⟨hp, hnear, hl, hr, hsize⟩
    · exact Or.inl ⟨h1, h2.trans hm.2⟩
    · obtain ⟨hx1, hx2⟩ := abs_lt.mp hnear
      have hancL : lo (z (n + 1)) ≤ η / 4 := hl.trans hx2.le
      have hancR : -η / 4 ≤ TraitInterval.hi (z (n + 1)) := by linarith only [hx1, hr]
      have hrange := pair_range hp.1 (η := η) (by unfold width at hsize; linarith only [hancR,
        hsize, hsmall, hη])
        (by unfold width at hsize; linarith only [hancL, hsize, hsmall, hη])
      refine Or.inr ⟨hp, hancL, hancR, n, Nat.lt_succ_self _, start_segment hm.1 hp.1 ?_ hrange⟩
      intro y hy
      rw [as_single hm.1] at hy
      rw [List.mem_singleton.mp hy]
      constructor <;> linarith only [hx1, hx2, hη]
  · have hLive := live_of_anchor hp hl hr hw
    obtain ⟨hp', hl', hr', hjumpL, hjumpR⟩ := hstep.2 hLive
    obtain ⟨hxl, hxr⟩ := anchored_bounds hl hr hw
    have hrange := pair_range hp'.1 (η := η) (by linarith only [hxl, hjumpL, hsmall])
      (by linarith only [hxr, hjumpR, hsmall])
    refine Or.inr ⟨hp', hl'.trans hl, hr.trans hr', i, Nat.lt_succ_of_lt hi, extend_segment hseg
      hp'.1 hrange ?_⟩
    unfold width
    linarith only [hl', hr']

-- The phase and its witness are preserved through the first index that exceeds the threshold.
private theorem phase_before {b a q η ε x : ℝ} {z : ℕ → List ℝ} (hη : 0 < η) (hsmall : 4 * ε ≤ η /
    4)
    (hx : |x| ≤ 1) (h0 : z 0 = [x]) (hs : ∀ n, stepOK b a q η ε (z n) (z (n + 1))) :
    ∀ n, (∀ j < n, width (z j) ≤ η / 2) → phase b a q η z n := by
  intro n
  induction n with
  | zero => intro _; apply Or.inl; rw [h0]; exact ⟨rfl, hx⟩
  | succ n ih =>
    intro H
    exact phase_next hη hsmall (ih (fun j hj => H j (Nat.lt_succ_of_lt hj)))
      (H n (Nat.lt_succ_self _)) (hs n)

-- Before completion there is a legitimate singleton or a pair within the working region.
private theorem live_before {b a q η ε x : ℝ} {z : ℕ → List ℝ} (hη : 0 < η) (hsmall : 4 * ε ≤ η / 4)
    (hx : |x| ≤ 1) (h0 : z 0 = [x]) (hs : ∀ n, stepOK b a q η ε (z n) (z (n + 1))) {n} (hu :
      unfinished η n z) :
    monoLive (z n) ∨ dimLive b a q η (z n) := by
  rcases phase_before hη hsmall hx h0 hs n (fun j hj => hu j hj.le) with h | ⟨hp, hl, hr, _⟩
  · exact Or.inl h
  · exact Or.inr (live_of_anchor hp hl hr (hu n le_rfl))

-- A path obeying the one-step rules and eventually crossing the threshold satisfies every
-- clause of the frozen `Branches`, including locality and monotone metric diameter.
private theorem branches_of_hit {b a q η ε x : ℝ} {z : ℕ → List ℝ} (hη : 0 < η) (hsmall : 4 * ε ≤ η
    / 4)
    (hx : |x| ≤ 1) (h0 : z 0 = [x]) (hs : ∀ n, stepOK b a q η ε (z n) (z (n + 1)))
    (hhit : ∃ n, η / 2 < width (z n)) : Branches η z := by
  classical
  let n := Nat.find hhit
  have hwidth : η / 2 < width (z n) := Nat.find_spec hhit
  have hb : ∀ j < n, width (z j) ≤ η / 2 := fun _ hj => le_of_not_gt (Nat.find_min hhit hj)
  rcases phase_before hη hsmall hx h0 hs n hb with hm | ⟨hp, _, _, i, hi, hseg⟩
  · have hz : width (z n) = 0 := (congrArg width (as_single hm.1)).trans (width_single _)
    linarith only [hwidth, hz, hη]
  · refine ⟨i, n, hi, hseg.1, hp.1, by rwa [diam_eq_width (Or.inr hp.1)], ?_, ?_⟩
    · intro j hj
      obtain ⟨hlen, hrange⟩ := hseg.2.1 j hj
      exact ⟨by omega, hrange⟩
    · intro j hj k hk hjk
      dsimp only
      rw [diam_eq_width (hseg.2.1 j hj).1, diam_eq_width (hseg.2.1 k hk).1]
      exact hseg.2.2 hj hk hjk

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.BranchingWitness

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.ProgressRank
open MeasureTheory Set TraitInterval MonomorphicPhase DimorphicPhase BranchingWitness
open EvolutionLaw HistoryBounds MeasureTheory.FiniteHistoryBlocks
attribute [local instance] instTraitListMeasurableSpace
attribute [local fun_prop] TraitListMeasurability.measurable_length

-- Width has stayed below or at the threshold in the entire given history.
private def pending {n : ℕ} (η : ℝ) (h : Hist (List ℝ) n) := ∀ i, width (h i) ≤ η / 2
-- Under the first phase progress is measured in absolute trait, under the second in width.
private def advance (ε : ℝ) (s t : List ℝ) := if s.length = 1 then monoAdv ε (fstT s) t else width s
    + ε / 4 ≤ width t
-- A good step makes progress unless a previously completed event already discharged the block.
private def goodSet (η ε : ℝ) (n : ℕ) : Set (Hist (List ℝ) n × List ℝ) :=
  {p | ¬ pending η p.1 ∨ advance ε (p.1 (Fin.last n)) p.2}
-- The event on paths corresponding to the good-step test.
private def goodEvent (η ε : ℝ) (n : ℕ) : Set (ℕ → List ℝ) :=
  {z | (history n z, z (n + 1)) ∈ goodSet η ε n}

-- The finite history and path versions of the stopping condition agree.
private theorem pending_iff {η : ℝ} {n : ℕ} {z : ℕ → List ℝ} :
    pending η (history n z) ↔ unfinished η n z :=
  ⟨fun H j hj => H ⟨j, Nat.lt_succ_of_le hj⟩, fun H i => H i (Nat.le_of_lt_succ i.isLt)⟩

private theorem meas_pending (η : ℝ) (n : ℕ) : Measurable (pending (n := n) η) := by
  unfold pending; fun_prop

-- The joint good-step event is measurable.
private theorem meas_good (η ε : ℝ) (n : ℕ) : MeasurableSet (goodSet η ε n) := by
  unfold goodSet
  apply Measurable.setOf
  apply Measurable.or ((meas_pending η n).comp measurable_fst).not
  unfold advance monoAdv
  apply Measurable.ite
  · apply measurableSet_eq_fun <;> fun_prop
  · fun_prop
  · fun_prop

-- The event of no hit yet is measurable with respect to the matching finite history.
private theorem past_unfinished (η : ℝ) (n : ℕ) : Past n {z | unfinished η n z} := by
  refine ⟨{h | pending (n := n) η h}, (meas_pending η n).setOf, Set.ext fun z => ?_⟩
  exact (pending_iff (η := η) (n := n) (z := z)).symm

-- A good-step event up to index `n+1` is a finite-history event.
private theorem past_good (η ε : ℝ) (n : ℕ) : Past (n + 1) (goodEvent η ε n) := by
  let crop (h : Hist (List ℝ) (n + 1)) (i : Fin (n + 1)) := h i.castSucc
  let f (h : Hist (List ℝ) (n + 1)) := (crop h, h (Fin.last (n + 1)))
  have hm : Measurable f := (Measurable.of_eval (fun i : Fin (n + 1) => measurable_pi_apply
      i.castSucc)).prodMk
    (measurable_pi_apply (Fin.last (n + 1)))
  exact ⟨f ⁻¹' goodSet η ε n, (meas_good η ε n).preimage hm, rfl⟩

-- Remaining width deficit for a pair, or approach distance plus the full branching phase for a
-- singleton.
private noncomputable def debt (η ε : ℝ) (s : List ℝ) :=
  if s.length = 1 then η / 2 + ε / 4 + |fstT s| else η / 2 - width s

-- Number of guaranteed favorable attempts remaining, with rank zero absorbing on paths
-- which have already crossed the threshold.
private noncomputable def rank (η ε : ℝ) (n : ℕ) (z : ℕ → List ℝ) : ℕ := by
  classical
  exact if unfinished η n z then ⌈debt η ε (z n) / (ε / 4)⌉₊ + 1 else 0

-- Unfinished histories have positive rank.
private theorem rank_pos {η ε : ℝ} {n : ℕ} {z : ℕ → List ℝ} (h : unfinished η n z) : 0 < rank η ε n
    z := by
  simp [rank, h]

private theorem width_nonneg (s : List ℝ) : 0 ≤ width s := sub_nonneg.mpr (min_le_max : lo _ ≤ hi _)

-- The rank bound uses only the initial domain bound of the monomorphic phase and
-- nonnegativity of width in the dimorphic phase.
private theorem rank_bound {b a q η ε : ℝ} {n : ℕ} {z : ℕ → List ℝ} (hε : 0 < ε) (hu : unfinished η
    n z)
    (hl : monoLive (z n) ∨ dimLive b a q η (z n)) : rank η ε n z ≤ ⌈(η / 2 + ε / 4 + 1) / (ε / 4)⌉₊
      + 1 := by
  rw [rank, ite_eq_left hu]
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold debt
  split_ifs with he
  · rcases hl with hm | hd
    · linarith only [hm.2]
    · have hdlen := hd.1.1; omega
  · linarith only [width_nonneg (z n), hε]

-- Every good step reduces the rank or reaches rank zero. This statement is deterministic.
private theorem rank_drops {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (n : ℕ) (z : ℕ → List ℝ)
    (hg : z ∈ goodEvent η ε n) : rank η ε (n + 1) z = 0 ∨ rank η ε (n + 1) z < rank η ε n z := by
  classical
  by_cases hu : unfinished η (n + 1) z
  swap; · exact Or.inl (by simp [rank, hu])
  have hu0 : unfinished η n z := fun j hj => hu j (Nat.le_succ_of_le hj)
  have hadv : advance ε (z n) (z (n + 1)) := hg.resolve_left (not_not.mpr ((pending_iff (η := η)
      (n := n) (z := z)).mpr hu0))
  have hd0 : 0 ≤ debt η ε (z (n + 1)) := by
    unfold debt
    split_ifs
    · positivity
    · exact sub_nonneg.mpr (hu _ le_rfl)
  have hdec : debt η ε (z (n + 1)) + ε / 4 ≤ debt η ε (z n) := by
    unfold advance at hadv
    unfold debt
    by_cases hm : (z n).length = 1
    · rw [ite_eq_left hm] at hadv ⊢
      rcases hadv with hpair | ⟨hmono, hdrop⟩
      · rw [ite_eq_right (by omega : (z (n + 1)).length ≠ 1)]
        linarith only [width_nonneg (z (n + 1)), abs_nonneg (fstT (z n))]
      · rw [ite_eq_left hmono]; linarith only [hdrop]
    · rw [ite_eq_right hm] at hadv ⊢
      have hnot : (z (n + 1)).length ≠ 1 := by
        intro h
        have h0 := (congrArg width (as_single h)).trans (width_single _)
        linarith only [h0, hadv, hε, width_nonneg (z n)]
      rw [ite_eq_right hnot]
      linarith only [hadv]
  have Hd : 0 < ε / 4 := by positivity
  have H1 : debt η ε (z (n + 1)) / (ε / 4) + 1 ≤ debt η ε (z n) / (ε / 4) := by
    rw [← div_self Hd.ne' , ← add_div]
    exact div_le_div_of_nonneg_right hdec Hd.le
  have H2 := Nat.ceil_mono H1
  rw [Nat.ceil_add_one (div_nonneg hd0 Hd.le)] at H2
  right
  simp only [rank, ite_eq_left hu, ite_eq_left hu0]
  omega

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.ProgressRank

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.AlmostSureBranching
open MeasureTheory ProbabilityTheory Set Filter
open MutationKernel EcologicalMarkovKernel TraitInterval MonomorphicPhase DimorphicPhase
    BranchingWitness EvolutionLaw HistoryBounds ProgressRank MeasureTheory.FiniteHistoryBlocks
open scoped ENNReal
attribute [local instance] instTraitListMeasurableSpace
attribute [local fun_prop] TraitListMeasurability.measurable_length

private theorem meas_step {α : Type*} [MeasurableSpace α] (b a q η ε : ℝ) {s t : α → List ℝ}
    (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun u => stepOK b a q η ε (s u) (t u)) := by
  dsimp only [stepOK, monoLive, dimLive, monoOK, dimOK]
  fun_prop

private theorem all_steps {b a q m η ε x : ℝ} {ρ : NNReal} {P : Measure (ℕ → List ℝ)}
    (ha : 0 < a) (hst : q ≤ 1 / b ^ 2) (hm : 0 ≤ m) (hρ : 0 < ρ)
    (hP : IsPolymorphicEvolutionSequence P b a q m ρ ε x)
    (hmono : ∀ s, monoLive s → safeStep b a q m ρ ε s {t | monoOK b a q η ε (fstT s) t} = 1)
    (hdim : ∀ s, dimLive b a q η s → safeStep b a q m ρ ε s {t | dimOK b a q ε s t} = 1) :
    ∀ᵐ z ∂P, ∀ n, stepOK b a q η ε (z n) (z (n + 1)) := by
  let instP : IsProbabilityMeasure P := hP.1
  have full (s : List ℝ) : safeStep b a q m ρ ε s {t | stepOK b a q η ε s t} = 1 := by
    let instK : IsProbabilityMeasure (safeStep b a q m ρ ε s) := safeStep_probability ha hst hm hρ ε
      s
    apply le_antisymm prob_le_one
    by_cases hs : monoLive s
    · have hnd : ¬dimLive b a q η s := by intro hd; have hdlen := hd.1.1; have hslen := hs.1; omega
      rw [← hmono s hs]
      exact measure_mono (fun t ht => ⟨fun _ => ht, fun h => (hnd h).elim⟩)
    · by_cases hd : dimLive b a q η s
      · rw [← hdim s hd]
        exact measure_mono (fun t ht => ⟨fun h => (hs h).elim, fun _ => ht⟩)
      · simp [stepOK, hs, hd]
  apply ae_all_iff.mpr
  intro n
  let G : Set (Hist (List ℝ) n × List ℝ) := {p | stepOK b a q η ε (p.1 (Fin.last n)) p.2}
  have hG : MeasurableSet G := (meas_step b a q η ε ((measurable_pi_apply _).comp measurable_fst)
      measurable_snd).setOf
  have hE : Measurable (fun z : ℕ → List ℝ => stepOK b a q η ε (z n) (z (n + 1))) :=
    meas_step b a q η ε (measurable_pi_apply _) (measurable_pi_apply _)
  apply (ae_iff_prob_eq_one hE).mpr
  change P {z | (history n z, z (n + 1)) ∈ G} = 1
  rw [joint_integral ha hst hm hρ hP n hG]
  have he (z : ℕ → List ℝ) :
      safeStep b a q m ρ ε (z n) (Prod.mk (history n z) ⁻¹' G) = 1 := full (z n)
  simp only [he, lintegral_one, measure_univ]

private theorem hit_with_rules {b a q m η ε x : ℝ} {ρ : NNReal} {P : Measure (ℕ → List ℝ)}
    (ha : 0 < a) (hst : q ≤ 1 / b ^ 2) (hm : 0 ≤ m) (hρ : 0 < ρ) (hη : 0 < η) (hε : 0 < ε)
    (hsmall : 4 * ε ≤ η / 4) (hx : |x| ≤ 1) (hP : IsPolymorphicEvolutionSequence P b a q m ρ ε x)
    (hs : ∀ᵐ z ∂P, ∀ n, stepOK b a q η ε (z n) (z (n + 1)))
    {p : ℝ≥0∞} (hp : 0 < p) (hp1 : p ≤ 1)
    (hMono : ∀ s, monoLive s → p ≤ safeStep b a q m ρ ε s {t | monoAdv ε (fstT s) t})
    (hDim : ∀ s, dimLive b a q η s → p ≤ safeStep b a q m ρ ε s {t | width s + ε / 4 ≤ width t}) :
    P {z | Branches η z} = 1 := by
  let instP : IsProbabilityMeasure P := hP.1
  let D (n : ℕ) := {z | unfinished η n z}
  have h0 : ∀ᵐ z ∂P, z 0 = [x] := hP.2.1.mono fun _ h => h.1
  have hanti : Antitone D := fun _ _ hnm _ hu j hj => hu j (hj.trans hnm)
  have hpn : p ≠ ⊤ := ne_of_lt (hp1.trans_lt ENNReal.one_lt_top)
  have hgood (n : ℕ) : ∀ᵐ z ∂P,
      p ≤ safeStep b a q m ρ ε (z n) (Prod.mk (history n z) ⁻¹' goodSet η ε n) := by
    filter_upwards [h0, hs] with z h0z hsz
    by_cases hu : unfinished η n z
    · have hPend := (pending_iff (η := η) (n := n) (z := z)).mpr hu
      have he : Prod.mk (history n z) ⁻¹' goodSet η ε n = {t | advance ε (z n) t} := by
        ext t
        change (¬ pending η (history n z) ∨ advance ε (z n) t) ↔ _
        simp [hPend]
      rw [he]
      rcases live_before hη hsmall hx h0z hsz hu with h | h
      · simpa only [advance, ite_eq_left h.1] using hMono (z n) h
      · have hn : (z n).length ≠ 1 := by have hlen := h.1.1; omega
        simpa only [advance, ite_eq_right hn] using hDim (z n) h
    · have hPend := fun h => hu ((pending_iff (η := η) (n := n) (z := z)).mp h)
      have he : Prod.mk (history n z) ⁻¹' goodSet η ε n = univ := eq_univ_of_forall fun _ => Or.inl
        hPend
      rw [he, (safeStep_probability ha hst hm hρ ε (z n)).measure_univ]
      exact hp1
  have hbound (n : ℕ) : ∀ᵐ z ∂P, z ∈ D n → rank η ε n z ≤ ⌈(η / 2 + ε / 4 + 1) / (ε / 4)⌉₊+1 := by
    filter_upwards [h0, hs] with z hz ht hu
    exact rank_bound hε hu (live_before hη hsmall hx hz ht hu)
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpn
  have hpr1 : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp1
  obtain ⟨_, hzero⟩ := geometric_blocks P (rank η ε) D (goodEvent η ε) _ p.toReal hpr hpr1
    (past_unfinished η) (past_good η ε) hanti (fun _ _ h => rank_pos h) hbound
    (fun n => Eventually.of_forall fun z h => rank_drops hη hε n z h) (fun n C hC =>
      prefix_lower ha hst hm hρ hP n (meas_good η ε n) hpr.le
        (by simpa only [ENNReal.ofReal_toReal hpn] using hgood n) C hC)
  have hits : ∀ᵐ z ∂P, ∃ n, η / 2 < width (z n) := by
    apply ae_iff.mpr
    have he : {z : ℕ → List ℝ | ¬∃ n, η / 2 < width (z n)} = ⋂ n, D n := by
      ext z
      change (¬∃ n, η / 2 < width (z n)) ↔ _
      rw [mem_iInter]
      exact ⟨fun h n j _ => le_of_not_gt (fun hj => h ⟨j, hj⟩), fun H ⟨n, hn⟩ => hn.not_ge
        (H n n le_rfl)⟩
    rwa [he]
  have haee : {z | Branches η z} =ᵐ[P] univ := by
    filter_upwards [h0, hs, hits] with z hz ht hhit
    exact ⟨fun _ => trivial, fun _ => branches_of_hit hη hsmall hx hz ht hhit⟩
  rw [measure_congr haee, measure_univ]

/-- If `a`, `m`, `ρ` are positive, `q < 1 / b²`, and `1 / a² - 1 / b² + q > 0`, then for every
`|x| ≤ 1` and all sufficiently small neighborhoods and step sizes, a path law from `[x]` exists
and every such law assigns probability one to branching at zero. -/
theorem local_branching {b a q m x : ℝ} {ρ : NNReal} (ha : 0 < a) (hst : q < 1 / b ^ 2)
    (hbr : 0 < 1 / a ^ 2 - 1 / b ^ 2 + q) (hm : 0 < m) (hρ : 0 < ρ) (hx : |x| ≤ 1) :
    BranchesLocally b a q m ρ x := by
  obtain ⟨d, hd, Dim⟩ := dimorphic_step ha hst hbr hm hρ
  refine ⟨min d 1, lt_min hd one_pos, fun η hη hηd => ?_⟩
  let A := 1 / a ^ 2
  let K := 1 / b ^ 2 - q
  have hK : 0 < K := sub_pos.mpr hst
  have hsum : 0 < A + K := add_pos (one_div_pos.mpr (sq_pos_of_pos ha)) hK
  let e₀ := min (η / 16) (2 * K * (η / 4) / (4 * (A + K)))
  refine ⟨e₀, lt_min (by positivity) (by positivity), fun ε he hlt => ?_⟩
  have hsmall : 4 * ε ≤ η / 4 := by linarith only [(lt_min_iff.mp (lt_min_iff.mp hlt).1).1]
  have hshort : (A + K) * (4 * ε) < 2 * K * (η / 4) := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4 * (A + K))).mp (lt_min_iff.mp (lt_min_iff.mp
      hlt).1).2
    linarith only [h]
  have he1 := (lt_min_iff.mp hlt).2.le
  have hxbox : x ∈ Icc (-2) 2 := ⟨by linarith only [(abs_le.mp hx).1], by linarith only [(abs_le.mp
      hx).2]⟩
  refine ⟨EvolutionLaw.exists_pes ha hst.le hm.le hρ ⟨he.le, he1⟩ hxbox, fun P hP => ?_⟩
  obtain ⟨pm, hpm, Mono⟩ := mono_progress ha hst hbr hm hρ he he1
  obtain ⟨pd, hpd, Pair⟩ := Dim η ε (lt_min_iff.mp hηd).1.le (lt_min_iff.mp hηd).2.le he hsmall
  have HMS (s) (hl : monoLive s) :
      safeStep b a q m ρ ε s {t | monoOK b a q η ε (fstT s) t} = 1 := by
    have H := mono_safe ha hst hbr hm.le hρ he.le hl.2 hshort
    rwa [← as_single hl.1] at H
  have HMP (s) (hl : monoLive s) : pm ≤ safeStep b a q m ρ ε s {t | monoAdv ε (fstT s) t} := by
    have H := Mono (fstT s) hl.2
    rwa [← as_single hl.1] at H
  have HD (s) (hl : dimLive b a q η s) :
      safeStep b a q m ρ ε s {t | dimOK b a q ε s t} = 1 ∧
      pd ≤ safeStep b a q m ρ ε s {t | width s + ε / 4 ≤ width t} := by
    have heq := as_pair hl.1.1
    have hp : pair b a q [fstT s, sndT s] := by rw [← heq]; exact hl.1
    have H := Pair (fstT s) (sndT s) hl.2.1 hl.2.2 hp
    rwa [← heq] at H
  let p := min 1 (min pm pd)
  apply hit_with_rules ha hst.le hm.le hρ hη he hsmall hx hP
    (all_steps ha hst.le hm.le hρ hP HMS (fun s hl => (HD s hl).1)) (p := p)
    (lt_min zero_lt_one (lt_min hpm hpd)) (min_le_left _ _)
  · exact fun s hl => ((min_le_right _ _).trans (min_le_left _ _)).trans (HMP s hl)
  · exact fun s hl => ((min_le_right _ _).trans (min_le_right _ _)).trans (HD s hl).2

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.AlmostSureBranching

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted
open scoped NNReal ENNReal

/-- **Evolutionary branching with competition-induced dormancy**, for exponent `r = 2`.
Birth and competition have Gaussian widths `b` and `a`; with dormancy width `p`, its probability is
`1 - exp(-x²/(2*p²))`, natural and dormant mortality vanish, and resuscitation is the
positive constant `σ`. Mutation occurs only at active births with constant factor `m`,
`0 < m ≤ 1`, and positive Gaussian step scale `ρ`. The compact-trait boundary convention is explicit
in `mutationLaw`, as in the micro-model's requirement that mutant traits belong to `[-2,2]`.

If `1/p² < 1/b²`, zero is singular and nearby canonical trajectories exist and converge to
zero. If additionally `1/a² - 1/b² + 1/p² > 0`, the limiting polymorphic evolution sequence
branches there almost surely at all sufficiently small neighborhood and mutation scales.
Without dormancy the criterion is `1/a² - 1/b² > 0`, equivalently `a < b`; its parameter
range is a proper subset of the dormancy range. The PES models the many-particle, rare-mutation
limit.

Sources: J. Blath, T. Paul, A. Tóbiás and M. Wilke Berenguer, "The impact of dormancy on
evolutionary branching", Theoretical Population Biology 156 (2024), 66–76,
https://doi.org/10.1016/j.tpb.2024.02.003; arXiv:2209.01792v1, Sections 2.2–2.3 and
Theorem 3.1, https://doi.org/10.48550/arXiv.2209.01792. Branching event: N. Champagnat
and S. Méléard, "Polymorphic evolution sequence and evolutionary branching", Probability
Theory and Related Fields 151 (2011), 45–94, Definition 4.9 and Theorem 4.10. -/
theorem branching_of_competition_induced_dormancy
    (b a p σ m : ℝ) (ρ : ℝ≥0) (hb : 0 < b) (ha : 0 < a) (hp : 0 < p)
    (hσ : 0 < σ) (hm : 0 < m) (hm₁ : m ≤ 1) (hρ : 0 < ρ)
    (hstable : 1 / p ^ 2 < 1 / b ^ 2) :
    IsSingular (invasionFitness b a (1 / p ^ 2)) 0 ∧
    syy (invasionFitness b a (1 / p ^ 2)) 0 0 =
      1 / a ^ 2 - 1 / b ^ 2 + 1 / p ^ 2 ∧
    (∃ δ > 0, δ < 2 ∧ ∀ x : ℝ, |x| < δ →
      (∃ c : ℝ → ℝ, IsCanonicalTrajectory b a (1 / p ^ 2) m ρ x c) ∧
      (∀ c : ℝ → ℝ, IsCanonicalTrajectory b a (1 / p ^ 2) m ρ x c →
        Tendsto c atTop (𝓝 0)) ∧
      (0 < 1 / a ^ 2 - 1 / b ^ 2 + 1 / p ^ 2 →
        BranchesLocally b a (1 / p ^ 2) m ρ x)) ∧
    (0 < 1 / a ^ 2 - 1 / b ^ 2 ↔ a < b) ∧
    (0 < 1 / a ^ 2 - 1 / b ^ 2 →
      ∃ δ > 0, ∀ x : ℝ, |x| < δ → BranchesLocally b a 0 m ρ x) ∧
    {a' : ℝ | 0 < a' ∧ 0 < 1 / a' ^ 2 - 1 / b ^ 2} ⊂
      {a' : ℝ | 0 < a' ∧ 0 < 1 / a' ^ 2 - 1 / b ^ 2 + 1 / p ^ 2} := by
  obtain ⟨r, hr, hr2, H⟩ := CanonicalEquation.nearby_trajectories (a := a) hm hρ hstable
  refine ⟨Fitness.singular .., Fitness.curvature .., ?_,
    Fitness.noDormancyRange hb ha, ?_, Fitness.rangeProper hb hp⟩
  · refine ⟨min r m, lt_min hr hm, (min_le_left _ _).trans_lt hr2, fun x hx => ?_⟩
    have hc := H x (hx.trans_le (min_le_left _ _))
    exact ⟨hc.1, hc.2, fun hbr => AlmostSureBranching.local_branching ha hstable hbr hm hρ
      (hx.le.trans ((min_le_right _ _).trans hm₁))⟩
  · intro hbr
    -- The reduced no-dormancy law is independent of resuscitation. Any smaller positive
    -- neighborhood of the unit interval works, in particular this one for every admissible σ.
    refine ⟨min σ 1, lt_min hσ one_pos, fun x hx => ?_⟩
    exact AlmostSureBranching.local_branching ha (one_div_pos.mpr (sq_pos_of_pos hb))
      (by simpa using hbr) hm hρ (hx.le.trans (min_le_right _ _))

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted
