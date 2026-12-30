/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import MathlibExt.Probability.MarkovChainConstruction
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Economics.MarkovMultiplicativeProcessWithResetWanted

/-- **Positive sizes and growth factors.**
Strictly positive sizes and gross growth factors, with their Borel measurable space. -/
abbrev Positive := {s : ℝ // 0 < s}

/-- **State space of sizes and actual types.**
The size and actual type of the process, with $N$ types; $\mathrm{Fin}\,N$ relabels the types
$1, \dots, N$. -/
abbrev State (N : ℕ) := Positive × Fin N

/-- **Primitives of a Markov multiplicative process with reset.**
Proposal probabilities, survival probabilities, reset types and positive growth laws. -/
structure ResetData (N : ℕ) where
  /-- Row-stochastic probabilities for the proposed type before any reset. -/
  proposal : Matrix (Fin N) (Fin N) ℝ
  proposal_stochastic : proposal ∈ Matrix.rowStochastic ℝ (Fin N)
  /-- Probability of retaining a transition, given the current and proposed types. -/
  survival : Matrix (Fin N) (Fin N) ℝ
  survival_mem : ∀ n n', survival n n' ∈ Set.Icc 0 1
  /-- Distribution of the actual type after a reset. -/
  resetTypes : ProbabilityMeasure (Fin N)
  /-- Conditional laws of the strictly positive multipliers on surviving transitions. -/
  growth : Fin N → Fin N → ProbabilityMeasure Positive

/-- **Growth of a positive size.**
Multiplication of a positive size by a positive growth factor. -/
def grow (g s : Positive) : Positive :=
  ⟨g.val * s.val, mul_pos g.property s.property⟩

/-- **Size after a reset.**
The size immediately after a reset. -/
def resetSize : Positive := ⟨1, zero_lt_one⟩

/-- **Transition kernel of a Markov multiplicative process with reset.**
The exact transition law, including the distinction between proposed and actual type. -/
noncomputable def IsResetKernel {N : ℕ} (d : ResetData N)
    (κ : Kernel (State N) (State N)) : Prop :=
  IsMarkovKernel κ ∧ ∀ (s : Positive) (n : Fin N) (B : Set (State N)),
    MeasurableSet B → κ (s, n) B =
      ∑ n', ENNReal.ofReal (d.proposal n n') *
        (ENNReal.ofReal (d.survival n n') *
            (d.growth n n' : Measure Positive) {g | (grow g s, n') ∈ B} +
          ENNReal.ofReal (1 - d.survival n n') *
            (d.resetTypes : Measure (Fin N)) {k | (resetSize, k) ∈ B})

/-- **Law of the Markov chain from an initial distribution.**
The canonical homogeneous Markov process law for a kernel and initial distribution. -/
noncomputable def processLaw {N : ℕ} (κ : Kernel (State N) (State N))
    [IsMarkovKernel κ] (μ : ProbabilityMeasure (State N)) :
    ProbabilityMeasure (ℕ → State N) :=
  ⟨MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure κ
    (μ : Measure (State N)), inferInstance⟩

/-- **Growth-rate moments.**
Extended nonnegative real-power moments; divergent expectations remain infinite. -/
noncomputable def moment {N : ℕ} (d : ResetData N) (n n' : Fin N) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ g : Positive, ENNReal.ofReal (Real.rpow g.val z)
    ∂(d.growth n n' : Measure Positive)

/-- **Common finite-moment domain.**
The common domain on which every growth moment is finite. -/
def momentDomain {N : ℕ} (d : ResetData N) : Set ℝ :=
  {z | ∀ n n', moment d n n' z < ⊤}

/-- **Weighted moment matrix.**
The moment matrix, defined only on the common finite-moment domain. -/
noncomputable def momentMatrix {N : ℕ} (d : ResetData N) (z : momentDomain d) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun n n' => d.proposal n n' * d.survival n n' * (moment d n n' z.val).toReal

/-- **Spectral radius of the moment matrix.**
Spectral radius over the complex numbers, including nonreal eigenvalues. -/
noncomputable def momentSpectralRadius {N : ℕ} (d : ResetData N)
    (z : momentDomain d) : ℝ≥0∞ :=
  spectralRadius ℂ (fun n n' => (momentMatrix d z n n' : ℂ) :
    Matrix (Fin N) (Fin N) ℂ)

/-- **Assumption 1 of Beare and Toda.**
Assumption 1: irreducibility, a possible reset, and unit moments on unused edges. -/
def AssumptionOne {N : ℕ} (d : ResetData N) : Prop :=
  Matrix.IsIrreducible (fun n n' => d.proposal n n' * d.survival n n') ∧
    (∃ n n', 0 < d.proposal n n' ∧ d.survival n n' < 1) ∧
    (∀ n n', d.proposal n n' * d.survival n n' = 0 →
      ∀ z : ℝ, moment d n n' z = 1)

/-- **Subcritical exponents.**
Exponents in the common moment domain whose moment matrix has spectral radius below one. -/
def subcriticalDomain {N : ℕ} (d : ResetData N) : Set ℝ :=
  {z | ∃ hz : z ∈ momentDomain d, momentSpectralRadius d ⟨z, hz⟩ < 1}

/-- **Reset probability from a type.**
The probability of a reset conditional on the current actual type. -/
def resetProbability {N : ℕ} (d : ResetData N) (n : Fin N) : ℝ :=
  ∑ n', d.proposal n n' * (1 - d.survival n n')

/-- **Transition matrix of the actual type.**
The transition matrix of the actual type, including types drawn on reset. -/
noncomputable def actualTypeMatrix {N : ℕ} (d : ResetData N) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun n k => d.proposal n k * d.survival n k +
    resetProbability d n * ((d.resetTypes : Measure (Fin N)) {k}).toReal

/-- **Stationary laws of size and type.**
A stationary one-time law of the size and actual type for the kernel. -/
noncomputable def IsStationaryLaw {N : ℕ} (κ : Kernel (State N) (State N))
    (μ : ProbabilityMeasure (State N)) : Prop :=
  (μ : Measure (State N)).bind κ = (μ : Measure (State N))

/-- **Actual-type marginal of a state law.**
The actual-type marginal probabilities of a one-time state law. -/
noncomputable def typeProbabilities {N : ℕ} (μ : ProbabilityMeasure (State N))
    (n : Fin N) : ℝ :=
  ((μ : Measure (State N)) {x | x.2 = n}).toReal

/-- **Stationary distributions of the actual type.**
A normalized nonnegative stationary distribution for the actual type-transition matrix. -/
def IsStationaryTypeDistribution {N : ℕ} (d : ResetData N) (p : Fin N → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧ (∑ n, p n) = 1 ∧
    ∀ k, ∑ n, p n * actualTypeMatrix d n k = p k

/-- **Average reset rate.**
The reset probability averaged over the actual-type distribution. -/
def resetRate {N : ℕ} (d : ResetData N) (p : Fin N → ℝ) : ℝ :=
  ∑ n, p n * resetProbability d n

/-- **Kernel and notation of the reset model.**
The transition kernel and notation of the definition page, constrained in the wanted type. -/
structure ResetModel (N : ℕ) (d : ResetData N) where
  /-- One-step transition law for size and actual type. -/
  kernel : Kernel (State N) (State N)
  /-- Extended real-power growth moments on each proposed edge. -/
  moments : Fin N → Fin N → ℝ → ℝ≥0∞
  /-- Exponents for which every growth moment is finite. -/
  domain : Set ℝ
  /-- Survival-weighted moment matrix on the common finite domain. -/
  matrix : momentDomain d → Matrix (Fin N) (Fin N) ℝ
  /-- Complex spectral radius of the weighted moment matrix. -/
  radius : momentDomain d → ℝ≥0∞
  /-- Regularity conditions used in the tail theory, not needed to construct the chain. -/
  assumption : Prop
  /-- Exponents in the common domain for which the spectral radius is less than one. -/
  subcritical : Set ℝ
  /-- Conditional reset probability indexed by the current actual type. -/
  q : Fin N → ℝ
  /-- Transition probabilities of actual types, including types drawn on reset. -/
  typeTransition : Matrix (Fin N) (Fin N) ℝ
  /-- Normalized stationary distributions of the actual-type matrix. -/
  stationaryTypes : (Fin N → ℝ) → Prop
  /-- Reset probability averaged over a type distribution. -/
  rate : (Fin N → ℝ) → ℝ

end MathlibExt.Economics.MarkovMultiplicativeProcessWithResetWanted

end

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

namespace MathlibExt.Economics.MarkovMultiplicativeProcessWithResetWanted

variable {N : ℕ}

private lemma grow_meas (j : Fin N) :
    Measurable (fun x : Positive × Positive => (grow x.2 x.1, j)) :=
  ((measurable_subtype_coe.comp measurable_snd).mul
    (measurable_subtype_coe.comp measurable_fst)).subtype_mk.prodMk measurable_const

private noncomputable def transition (d : ResetData N) (s : Positive) (i : Fin N) :
    Measure (State N) :=
  ∑ j, ENNReal.ofReal (d.proposal i j) •
    (ENNReal.ofReal (d.survival i j) •
        (d.growth i j : Measure Positive).map (fun g => (grow g s, j)) +
      ENNReal.ofReal (1 - d.survival i j) •
        (d.resetTypes : Measure (Fin N)).map (Prod.mk resetSize))

private lemma transition_apply (d : ResetData N) (s : Positive) (i : Fin N)
    {B : Set (State N)} (hB : MeasurableSet B) :
    transition d s i B = ∑ j, ENNReal.ofReal (d.proposal i j) *
      (ENNReal.ofReal (d.survival i j) * (d.growth i j : Measure Positive) {g | (grow g s, j) ∈ B} +
        ENNReal.ofReal (1 - d.survival i j) *
          (d.resetTypes : Measure (Fin N)) {k | (resetSize, k) ∈ B}) := by
  have hg (j : Fin N) : Measurable (fun g => (grow g s, j)) :=
    (grow_meas j).comp (measurable_const.prodMk measurable_id)
  have hr : Measurable (Prod.mk resetSize : Fin N → State N) := by fun_prop
  simp only [transition, sum_apply, smul_apply, add_apply,
    smul_eq_mul, Measure.map_apply (hg _) hB, Measure.map_apply hr hB]
  rfl

private noncomputable def resetKernel (d : ResetData N) : Kernel (State N) (State N) where
  toFun x := transition d x.1 x.2
  measurable' := by
    apply measurable_from_prod_countable_left
    intro i
    apply Measure.measurable_measure.mpr
    intro B hB
    simp_rw [transition_apply d _ i hB]
    apply Finset.measurable_sum
    intro j _
    apply measurable_const.mul
    apply Measurable.add _ measurable_const
    apply measurable_const.mul
    exact measurable_measure_prodMk_left ((grow_meas j) hB)

private lemma prop_nonneg (d : ResetData N) (i j : Fin N) : 0 ≤ d.proposal i j :=
  (Matrix.mem_rowStochastic.mp d.proposal_stochastic).1 i j

private lemma kernel_spec (d : ResetData N) : IsResetKernel d (resetKernel d) := by
  refine ⟨⟨fun ⟨s, i⟩ => ⟨?_⟩⟩, fun s i _ hB => transition_apply d s i hB⟩
  change transition d s i Set.univ = 1
  rw [transition_apply d s i MeasurableSet.univ]
  have surv (j : Fin N) :
      ENNReal.ofReal (d.survival i j) + ENNReal.ofReal (1 - d.survival i j) = 1 := by
    rw [← ENNReal.ofReal_add (d.survival_mem i j).1 (sub_nonneg.mpr (d.survival_mem i j).2)]
    simp
  simp only [Set.mem_univ, Set.ofPred_true, measure_univ, mul_one, surv,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ => prop_nonneg d i j),
    Matrix.sum_row_of_mem_rowStochastic d.proposal_stochastic, ENNReal.ofReal_one]

-- The fiber of the next actual type is independent of the current size. The two
-- contributions may give the same type, so their probabilities must be added.
private lemma kernel_type (d : ResetData N) (s : Positive) (i k : Fin N) :
    resetKernel d (s, i) {x | x.2 = k} = ENNReal.ofReal (actualTypeMatrix d i k) := by
  classical
  rw [(kernel_spec d).2 s i _ (measurableSet_eq_fun measurable_snd measurable_const)]
  have hit (j : Fin N) : (d.growth i j : Measure Positive) {g | (grow g s, j).2 = k} =
      if j = k then 1 else 0 := by
    by_cases h : j = k <;> simp [h]
  have reset : (d.resetTypes : Measure (Fin N)) {j | (resetSize, j).2 = k} =
      (d.resetTypes : Measure (Fin N)) {k} := rfl
  have hq : ∀ j, 0 ≤ d.proposal i j * (1 - d.survival i j) :=
    fun j => mul_nonneg (prop_nonneg d i j) (sub_nonneg.mpr (d.survival_mem i j).2)
  simp only [Set.mem_ofPred_eq, hit, reset, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold actualTypeMatrix resetProbability
  rw [ENNReal.ofReal_add (mul_nonneg (prop_nonneg d i k) (d.survival_mem i k).1)
    (mul_nonneg (Finset.sum_nonneg (fun j _ => hq j)) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (prop_nonneg d i k),
    ENNReal.ofReal_mul (Finset.sum_nonneg (fun j _ => hq j)),
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_sum_of_nonneg (fun j _ => hq j),
    Finset.sum_mul]
  simp only [ENNReal.ofReal_mul (prop_nonneg d i _), mul_assoc]

private lemma type_stationary (d : ResetData N) (μ : ProbabilityMeasure (State N))
    (hμ : IsStationaryLaw (resetKernel d) μ) :
    IsStationaryTypeDistribution d (typeProbabilities μ) := by
  let m : Measure (Fin N) := (μ : Measure (State N)).map Prod.snd
  have singleton (k : Fin N) : m {k} = (μ : Measure (State N)) {x | x.2 = k} :=
    Measure.map_apply measurable_snd (measurableSet_singleton _)
  let : IsProbabilityMeasure m := ⟨by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ]
    simp⟩
  have prob (k : Fin N) : (m {k}).toReal = typeProbabilities μ k := by rw [singleton]; rfl
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_, fun k => ?_⟩
  · have sum : ∑ k : Fin N, m {k} = 1 := by rw [sum_measure_singleton]; simp
    simpa only [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), prob, ENNReal.toReal_one] using
      congrArg ENNReal.toReal sum
  · let f (i : Fin N) := ENNReal.ofReal (actualTypeMatrix d i k)
    have h₁ : ∫⁻ i, f i ∂m = ∑ i, f i * m {i} := lintegral_fintype f
    have h₂ : (μ : Measure (State N)) {x | x.2 = k} = ∫⁻ i, f i ∂m := by
      conv_lhs => rw [← hμ, Measure.bind_apply
        (measurableSet_eq_fun measurable_snd measurable_const)
        (resetKernel d).measurable.aemeasurable]
      rw [lintegral_map Measurable.of_discrete measurable_snd]
      exact lintegral_congr fun ⟨s, i⟩ => kernel_type d s i k
    have hreset (i : Fin N) : 0 ≤ resetProbability d i :=
      sum_nonneg fun j _ =>
        mul_nonneg (prop_nonneg d i j) (sub_nonneg.mpr (d.survival_mem i j).2)
    have ha (i : Fin N) : 0 ≤ actualTypeMatrix d i k := add_nonneg
      (mul_nonneg (prop_nonneg d i k) (d.survival_mem i k).1)
      (mul_nonneg (hreset i) ENNReal.toReal_nonneg)
    have result := congrArg ENNReal.toReal (h₂.trans h₁).symm
    have hfin (i : Fin N) : f i * m {i} ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)
    simpa only [ENNReal.toReal_sum (fun i _ => hfin i), ENNReal.toReal_mul, f,
      ENNReal.toReal_ofReal (ha _), prob, typeProbabilities, mul_comm] using result

/- Construction notes. The positive type count records that the type space is nonempty; the
kernel formulas need no distinguished default type. Both branches are pushed forward to the same
state space. Evaluating it on actual-type events gives the surviving proposal mass plus the reset
mass. Integrating those events against a stationary joint law proves stationarity of its type
marginal. The construction follows B. K. Beare and A. A. Toda, arXiv:1712.01431v5, §§2–4. -/

/-- **Markov multiplicative process with reset.** For `N > 0`, the types are relabelled
as `Fin N`, with the discrete measurable space; sizes and growth factors are strictly
positive reals with their Borel measurable space. The proposal matrix is stochastic,
survival entries lie in `[0, 1]`, and reset types and growth factors have probability laws.

The requested bundle supplies a Markov kernel and the page's notation, each constrained
by its defining equation. Its kernel satisfies `IsResetKernel`: from `(s, n)` it proposes `n'`
with probability `proposal n n'`, then resets with probability `1 - survival n n'`
to size `1` and an independently drawn reset type; otherwise it keeps `n'` and
multiplies `s` by an independently drawn growth factor. `processLaw` uses the existing
canonical construction to give the homogeneous Markov chain for any initial law.

`moment`, `momentDomain`, `momentMatrix`, `momentSpectralRadius`, `AssumptionOne`
and `subcriticalDomain` define respectively the extended moments, common finite domain,
weighted moment matrix, spectral radius, the three clauses of Assumption 1 and the
subcritical domain. Assumption 1 is a separate condition, not required to define the process.
The matrix is defined only on the finite domain; its spectral radius is computed after
complexifying the real matrix. All real exponents, including negative ones, are allowed.

For every stationary state law, `typeProbabilities` is a stationary distribution for
`actualTypeMatrix`, which includes resets. `resetProbability` and `resetRate` give
`q_n` and `r = ∑ n, p_n q_n`. No existence of a stationary state law is asserted.

Source: B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models
driven by Markov multiplicative processes", Econometrica 90(4):1811–1833 (2022),
https://doi.org/10.3982/ECTA17984, typeset journal article: Section 2, kernel (3);
Section 3, moments (7); Section 4, Assumption 1, the matrix (9), and stationary notation. -/
public noncomputable def markovMultiplicativeProcessWithReset (N : ℕ) [_hN : NeZero N]
    (d : ResetData N) :
    {m : ResetModel N d // IsResetKernel d m.kernel ∧
      m.moments = moment d ∧
      m.domain = momentDomain d ∧
      m.matrix = momentMatrix d ∧
      m.radius = momentSpectralRadius d ∧
      (m.assumption ↔ AssumptionOne d) ∧
      m.subcritical = subcriticalDomain d ∧
      m.q = resetProbability d ∧
      m.typeTransition = actualTypeMatrix d ∧
      (∀ p : Fin N → ℝ, m.stationaryTypes p ↔ IsStationaryTypeDistribution d p) ∧
      (∀ μ : ProbabilityMeasure (State N), IsStationaryLaw m.kernel μ →
        m.stationaryTypes (typeProbabilities μ)) ∧
      m.rate = resetRate d} :=
  ⟨{ kernel := resetKernel d
     moments := moment d
     domain := momentDomain d
     matrix := momentMatrix d
     radius := momentSpectralRadius d
     assumption := AssumptionOne d
     subcritical := subcriticalDomain d
     q := resetProbability d
     typeTransition := actualTypeMatrix d
     stationaryTypes := IsStationaryTypeDistribution d
     rate := resetRate d },
    kernel_spec d, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun _ => Iff.rfl,
    type_stationary d, rfl⟩

end MathlibExt.Economics.MarkovMultiplicativeProcessWithResetWanted
