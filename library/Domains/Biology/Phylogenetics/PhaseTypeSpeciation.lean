/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.ODE.Gronwall


/-!
# Branch-length likelihood under phase-type waiting times to speciation

For a positive number of phases, a stochastic initial vector, an invertible
transient subgenerator, and survival tending to zero, the waiting-time law is a
probability measure. Its distribution and survival formulas hold at nonnegative
times, its density formula at positive times, and its mean is the inverse-matrix
formula. Positive branch lengths identify internal densities and pendant
survivals with the measure-based tree and forest likelihoods. Tree induction
gives branch counts and the counted-tip factor; forest concatenation multiplies.
Independent random variables on a probability space with this waiting-time law
jointly survive with the product of survivals at nonnegative thresholds.

Matrix-exponential positivity and derivatives, improper integrals, and the
layer-cake formula establish the measure identities. Positive-dimensional
Coxian representations with positive rates and successor probabilities in
`(0, 1]` are valid by triangularity and a Grönwall decay estimate. One phase
gives the exponential density and survival, and the Yule tree likelihood.

## Main results

* `WantedExt.Biology.PhaseTypeSpeciationWanted.phaseType_branchLength_likelihood`
  proves the distribution, survival, density, mean, probability, tree, forest,
  independence, Coxian validity, and one-phase likelihood formulas.

## Definitions

* `WantedExt.Biology.PhaseTypeSpeciationWanted.phaseExitRates`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.phaseTypeDensity`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.phaseTypeSurvival`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.phaseTypeCDF`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.phaseTypeMean`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.IsStochasticVector`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.IsTransientSubgenerator`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.IsValidPH`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.IsCoxian`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.SpeciationTree`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.internalBranches`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.pendantBranches`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.HasPositiveBranches`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.phaseTypeMeasure`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.measureDensity`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.treeLikelihood`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.treeLikelihoodFromMeasure`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.tipPermutationCount`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.treeLikelihoodCountedTips`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.forestLikelihood`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.forestLikelihoodFromMeasure`

## Private proof lemmas

* `WantedExt.Biology.PhaseTypeSpeciationWanted.exp_nonnegative`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.exp_subgenerator_nonnegative`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.vecMul_exp_nonneg`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.density_nonnegative`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.matrix_function_deriv`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.survival_deriv`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.cdf_deriv`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.measure_restrict`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.waiting_time_law`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.density_from_cdf`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.survival_nonnegative`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.matrix_function_tendsto`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.integral_survival`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.waiting_time_mean`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.forced_decay`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.coxian_valid`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.branch_product`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.branch_count`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.tree_from_measure`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.forest_from_measure`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.independent_survival`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.one_phase`
* `WantedExt.Biology.PhaseTypeSpeciationWanted.one_phase_tree`

## References

A. C. Soewongsono, B. R. Holland, M. M. O'Reilly, "The shape of
phylogenies under phase-type distributed times to speciation and extinction",
Bulletin of Mathematical Biology 84(10) (2022) 118,
https://doi.org/10.1007/s11538-022-01072-w, PMCID PMC9474389, Definitions 1-2,
Theorem 1, Section 2.4, Eqs. (14)-(17).
-/

@[expose] public section

namespace WantedExt.Biology.PhaseTypeSpeciationWanted

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Nat ENNReal

/-- Exit-rate vector `q = -Q 1`: the `i`-th entry is the total rate of leaving
transient phase `i` for the absorbing state. The source assumes `Q` is a valid
subgenerator (nonnegative off-diagonal entries, nonpositive row sums); the
formula is totalized for all real matrices. -/
noncomputable def phaseExitRates {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → ℝ :=
  fun i => -∑ j, Q i j

/-- Phase-type density `f(z) = α e^{Qz} q` at waiting time `z` (Definitions 1-2:
absorption-time density of the chain with initial vector `α` and subgenerator
`Q`). Here `NormedSpace.exp` applied to a matrix is the matrix exponential. -/
noncomputable def phaseTypeDensity {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ :=
  α ⬝ᵥ (NormedSpace.exp (z • Q) *ᵥ phaseExitRates Q)

/-- Phase-type survival function `S(z) = α e^{Qz} 1` at waiting time `z`
(Definitions 1-2: one minus the absorption-time distribution function). -/
noncomputable def phaseTypeSurvival {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ :=
  α ⬝ᵥ (NormedSpace.exp (z • Q) *ᵥ fun _ => 1)

/-- Phase-type distribution function `F(z) = 1 - α e^{Qz} 1` (Definitions 1-2). -/
noncomputable def phaseTypeCDF {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ :=
  1 - phaseTypeSurvival α Q z

/-- Phase-type mean waiting time `E(Z) = -α Q⁻¹ 1` (Definitions 1-2), using the
nonsingular inverse (zero when `Q` is singular). -/
noncomputable def phaseTypeMean {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(α ⬝ᵥ (Q⁻¹ *ᵥ fun _ => 1))

/-- A stochastic initial vector: nonnegative entries summing to one
(Definitions 1-2: initial law on the transient phases). -/
def IsStochasticVector {n : ℕ} (α : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1

/-- A transient subgenerator (Definition 1): nonnegative off-diagonal entries,
strictly negative diagonal entries, and nonpositive row sums (so the exit-rate
vector `q = -Q 1` is nonnegative). -/
def IsTransientSubgenerator {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ (∀ i, Q i i < 0) ∧ (∀ i, ∑ j, Q i j ≤ 0)

/-- Valid phase-type representation (Definitions 1-2): a stochastic initial
vector, a transient subgenerator, an invertible `Q` (so the mean formula
applies), and eventual absorption with probability one (the survival function
tends to zero). -/
def IsValidPH {n : ℕ} (α : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  IsStochasticVector α ∧ IsTransientSubgenerator Q ∧ IsUnit Q.det ∧
    Tendsto (fun z : ℝ => phaseTypeSurvival α Q z) atTop (𝓝 0)

/-- Coxian representation (Definition 2): `α = (1, 0, …, 0)` and bidiagonal `Q`
with `Q_{ii} = -rate i` for positive rates and
`Q_{i,i+1} = nextProb i * rate i` for `0 < nextProb ≤ 1` on phases that have a
successor; all other entries are zero. The chain moves through phases in order
and may exit early from any phase. -/
def IsCoxian {n : ℕ} (α : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (rate nextProb : Fin n → ℝ) : Prop :=
  (∀ i, α i = if i.val = 0 then 1 else 0) ∧
  (∀ i j, Q i j = if i = j then -(rate i)
    else if j.val = i.val + 1 then nextProb i * rate i else 0) ∧
  (∀ i, 0 < rate i) ∧
  ∀ i, i.val + 1 < n → 0 < nextProb i ∧ nextProb i ≤ 1

/-- Rooted full binary speciation tree. Each `stem` is the length of the branch
above that node: the root stem is the root branch, stems above leaves are
pendant branches, and stems above internal nodes are internal branches. The
source works with positive branch lengths (see `HasPositiveBranches`). -/
inductive SpeciationTree where
  | leaf (stem : ℝ) : SpeciationTree
  | node (stem : ℝ) (left right : SpeciationTree) : SpeciationTree

/-- Lengths of the internal branches: stems above internal nodes, root stem
included. -/
def internalBranches : SpeciationTree → List ℝ
  | .leaf _ => []
  | .node s l r => s :: internalBranches l ++ internalBranches r

/-- Lengths of the pendant branches: stems above leaves. -/
def pendantBranches : SpeciationTree → List ℝ
  | .leaf s => [s]
  | .node _ l r => pendantBranches l ++ pendantBranches r

/-- All branch lengths are positive (Theorem 1: the source works with positive
waiting-time observations). -/
def HasPositiveBranches : SpeciationTree → Prop
  | .leaf s => 0 < s
  | .node s l r => 0 < s ∧ HasPositiveBranches l ∧ HasPositiveBranches r

/-- The phase-type waiting-time law on `ℝ`: Lebesgue measure with density
`phaseTypeDensity α Q` on `[0, ∞)` and zero elsewhere. The wanted theorem
identifies its distribution function, survival function, density and mean with the
matrix-exponential formulas. In the source (Theorem 1) these formulas describe the
absorption time `Z ~ PH(α, Q)` of a continuous-time Markov chain; that
identification is not stated here. -/
noncomputable def phaseTypeMeasure {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Measure ℝ :=
  volume.withDensity fun z => if 0 ≤ z then ENNReal.ofReal (phaseTypeDensity α Q z) else 0

/-- The density of a real law at `b`, as the derivative of its distribution
function `z ↦ μ.real (Set.Iic z)`. For the phase-type law at a positive `b`
this is the waiting-time density (Definitions 1-2). -/
noncomputable def measureDensity (μ : Measure ℝ) (b : ℝ) : ℝ :=
  deriv (fun z => μ.real (Set.Iic z)) b

/-- Branch-length likelihood of a tree: an internal stem contributes the
phase-type density of its length and a pendant stem the survival probability of
its length (Theorem 1, Eqs. (14)-(17)). -/
noncomputable def treeLikelihood {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : SpeciationTree → ℝ
  | .leaf s => phaseTypeSurvival α Q s
  | .node s l r =>
    phaseTypeDensity α Q s * treeLikelihood α Q l * treeLikelihood α Q r

/-- Branch-length likelihood from a waiting-time law `μ`: an internal stem
contributes the law's density (`measureDensity`) at its length and a pendant
stem the law's tail probability `μ.real (Set.Ioi s)` (censoring: the pendant
waiting time exceeds its observed length). The wanted theorem
`phaseType_branchLength_likelihood` states that, under `IsValidPH` with
`μ = phaseTypeMeasure α Q`, this equals `treeLikelihood` for a tree with positive
branches (`HasPositiveBranches`); this definition does not state it. -/
noncomputable def treeLikelihoodFromMeasure (μ : Measure ℝ) :
    SpeciationTree → ℝ
  | .leaf s => μ.real (Set.Ioi s)
  | .node s l r =>
    measureDensity μ s * treeLikelihoodFromMeasure μ l *
      treeLikelihoodFromMeasure μ r

/-- The tip-counting factor `(ℓ - 1)!` where `ℓ` is the number of pendant
branches (Eq. (15): the number of distinct tip labelings when tip permutations
are counted). -/
def tipPermutationCount (T : SpeciationTree) : ℕ :=
  ((pendantBranches T).length - 1)!

/-- Branch-length likelihood with tip permutations counted: the tip-counting
factor times the base likelihood (Eq. (15)). -/
noncomputable def treeLikelihoodCountedTips {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (T : SpeciationTree) : ℝ :=
  (tipPermutationCount T : ℝ) * treeLikelihood α Q T

/-- Joint likelihood of a forest of independent trees: the product of the tree
likelihoods (Section 2.4: independent trees multiply). -/
noncomputable def forestLikelihood {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (F : List SpeciationTree) : ℝ :=
  (F.map (treeLikelihood α Q)).prod

/-- Joint likelihood of a forest from a waiting-time law: the product of the
measure-based tree likelihoods. The wanted theorem
`phaseType_branchLength_likelihood` states that, under `IsValidPH` with
`μ = phaseTypeMeasure α Q`, this equals `forestLikelihood` for a forest whose trees all
have positive branches (independent trees multiply); this definition does not state it. -/
noncomputable def forestLikelihoodFromMeasure (μ : Measure ℝ)
    (F : List SpeciationTree) : ℝ :=
  (F.map (treeLikelihoodFromMeasure μ)).prod

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem exp_nonnegative {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) : 0 ≤ NormedSpace.exp A i j := by
  have he : NormedSpace.exp A = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k :=
    congrFun (NormedSpace.exp_eq_tsum ℝ (𝔸 := Matrix (Fin n) (Fin n) ℝ)) A
  rw [he]
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  rw [Pi.tsum_apply hsum.summable, Pi.tsum_apply ((Pi.hasSum.mp hsum i).summable)]
  apply tsum_nonneg
  intro k
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Matrix.pow_apply_nonneg hA k i j)

set_option backward.isDefEq.respectTransparency false in
private theorem exp_subgenerator_nonnegative {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hoff : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (z : ℝ) (hz : 0 ≤ z) (i j : Fin n) : 0 ≤ NormedSpace.exp (z • Q) i j := by
  let c : ℝ := ∑ k, |Q k k|
  let B : Matrix (Fin n) (Fin n) ℝ := Q + c • 1
  have hc (k : Fin n) : |Q k k| ≤ c :=
    Finset.single_le_sum (fun a _ => abs_nonneg (Q a a)) (Finset.mem_univ k)
  have hB : ∀ a b, 0 ≤ B a b := by
    intro a b
    by_cases hab : a = b
    · subst b
      have h := neg_le_abs (Q a a)
      have hc' := hc a
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]
      linarith
    · simpa [B, Matrix.one_apply, hab] using hoff a b hab
  have he : z • Q = z • B + (-z * c) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext a b
    simp [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm : Commute (z • B) ((-z * c) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (Commute.one_right _).smul_right _
  have hscalar : NormedSpace.exp ((-z * c) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Matrix.diagonal (fun _ => Real.exp (-z * c)) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    simp [← Real.exp_eq_exp_ℝ]
  rw [he, Matrix.exp_add_of_commute _ _ hcomm, hscalar, Matrix.mul_diagonal]
  exact mul_nonneg (exp_nonnegative _ (fun a b => mul_nonneg hz (hB a b)) i j)
    (Real.exp_pos _).le

/-- For a nonnegative row vector `α`, a matrix `Q` with nonnegative off-diagonal
entries and `0 ≤ z`, every entry of the row vector `α e^{zQ}` is nonnegative. -/
private theorem vecMul_exp_nonneg {n : ℕ} (α : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hα : ∀ i, 0 ≤ α i) (hoff : ∀ i j, i ≠ j → 0 ≤ Q i j) (z : ℝ) (hz : 0 ≤ z)
    (i : Fin n) : 0 ≤ (α ᵥ* NormedSpace.exp (z • Q)) i :=
  dotProduct_nonneg_of_nonneg hα fun j => exp_subgenerator_nonnegative Q hoff z hz j i

private theorem density_nonnegative {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hPH : IsValidPH α Q) (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ phaseTypeDensity α Q z := by
  rw [phaseTypeDensity, Matrix.dotProduct_mulVec]
  exact dotProduct_nonneg_of_nonneg (vecMul_exp_nonneg α Q hPH.1.1 hPH.2.1.1 z hz)
    fun j => neg_nonneg.mpr (hPH.2.1.2.2 j)

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem matrix_function_deriv {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (z : ℝ) :
    HasDerivAt (fun t => α ⬝ᵥ (NormedSpace.exp (t • Q) *ᵥ v))
      (α ⬝ᵥ ((NormedSpace.exp (z • Q) * Q) *ᵥ v)) z := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => α ⬝ᵥ (M *ᵥ v)
      map_add' := by intro A B; simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := by intro c A; simp [Matrix.smul_mulVec, dotProduct_smul] }
  let C := L.toContinuousLinearMap
  have h := C.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const Q z)
  convert! h using 1

set_option backward.isDefEq.respectTransparency false in
private theorem survival_deriv {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    HasDerivAt (phaseTypeSurvival α Q) (-phaseTypeDensity α Q z) z := by
  have hq : phaseExitRates Q = -(Q *ᵥ fun _ => 1) := by
    ext i
    simp [phaseExitRates, Matrix.mulVec, dotProduct]
  convert! matrix_function_deriv α Q (fun _ => 1) z using 1
  simp only [phaseTypeDensity, hq, Matrix.mulVec_neg, dotProduct_neg, neg_neg,
    Matrix.mulVec_mulVec]

set_option backward.isDefEq.respectTransparency false in
private theorem cdf_deriv {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    HasDerivAt (phaseTypeCDF α Q) (phaseTypeDensity α Q z) z := by
  convert! (survival_deriv α Q z).const_sub 1 using 1; simp

private theorem measure_restrict {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    phaseTypeMeasure α Q = (volume.restrict (Set.Ioi 0)).withDensity
      (fun z => ENNReal.ofReal (phaseTypeDensity α Q z)) := by
  rw [← withDensity_indicator measurableSet_Ioi]
  apply withDensity_congr_ae
  have hne : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with z hz
  by_cases hpos : 0 < z
  · simp [hpos, hpos.le]
  · have hneg : z < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hz
    simp [hpos, not_le.mpr hneg]

private theorem waiting_time_law {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hPH : IsValidPH α Q) :
    (∀ z : ℝ, 0 ≤ z → (phaseTypeMeasure α Q).real (Set.Iic z) = phaseTypeCDF α Q z) ∧
    (∀ z : ℝ, 0 ≤ z → (phaseTypeMeasure α Q).real (Set.Ioi z) =
      phaseTypeSurvival α Q z) ∧ IsProbabilityMeasure (phaseTypeMeasure α Q) := by
  have hd := cdf_deriv α Q
  have hlim : Tendsto (phaseTypeCDF α Q) atTop (𝓝 1) := by
    convert!
      (tendsto_const_nhds.sub hPH.2.2.2 :
        Tendsto (fun z : ℝ => 1 - phaseTypeSurvival α Q z) atTop (𝓝 (1 - 0))) using 1; simp
  have hpos : ∀ z ∈ Set.Ioi (0 : ℝ), 0 ≤ phaseTypeDensity α Q z :=
    fun z hz => density_nonnegative α Q hPH z hz.le
  have hint := integrableOn_Ioi_deriv_of_nonneg'
    (fun z (_ : z ∈ Set.Ici (0 : ℝ)) => hd z) hpos hlim
  have hc0 : phaseTypeCDF α Q 0 = 0 := by
    simp [phaseTypeCDF, phaseTypeSurvival, dotProduct, hPH.1.2]
  have htotal : ∫ z in Set.Ioi (0 : ℝ), phaseTypeDensity α Q z = 1 := by
    simpa [hc0] using integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun z (_ : z ∈ Set.Ici (0 : ℝ)) => hd z) hpos hlim
  have hposae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] phaseTypeDensity α Q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact hpos z hz
  have hprob : IsProbabilityMeasure (phaseTypeMeasure α Q) := by
    constructor
    rw [measure_restrict, withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hposae, htotal]
    simp
  have := hprob
  have htail : ∀ z : ℝ, 0 ≤ z → (phaseTypeMeasure α Q).real (Set.Ioi z) =
      phaseTypeSurvival α Q z := by
    intro z hz
    have hsub : Set.Ioi z ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_of_le_of_lt hz ht
    have hinta := hint.mono_set hsub
    have hposa : 0 ≤ᵐ[volume.restrict (Set.Ioi z)] phaseTypeDensity α Q := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hpos t (hsub ht)
    rw [measure_restrict, withDensity_real_apply _ measurableSet_Ioi,
      Measure.restrict_restrict_of_subset hsub,
      ← integral_eq_lintegral_of_nonneg_ae hposa hinta.aestronglyMeasurable]
    simpa [phaseTypeCDF] using integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun t (_ : t ∈ Set.Ici z) => hd t) (fun t ht => hpos t (hsub ht)) hlim
  refine ⟨?_, htail, hprob⟩
  intro z hz
  rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    htail z hz]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem density_from_cdf {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ z : ℝ, 0 ≤ z → (phaseTypeMeasure α Q).real (Set.Iic z) =
      phaseTypeCDF α Q z) (z : ℝ) (hz : 0 < z) :
    measureDensity (phaseTypeMeasure α Q) z = phaseTypeDensity α Q z := by
  have he : (fun t => (phaseTypeMeasure α Q).real (Set.Iic t)) =ᶠ[𝓝 z]
      phaseTypeCDF α Q := by
    filter_upwards [eventually_gt_nhds hz] with t ht
    exact hc t ht.le
  have hd := cdf_deriv α Q z
  exact he.deriv_eq.trans hd.deriv

private theorem survival_nonnegative {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hPH : IsValidPH α Q) (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ phaseTypeSurvival α Q z := by
  rw [phaseTypeSurvival, Matrix.dotProduct_mulVec]
  exact dotProduct_nonneg_of_nonneg (vecMul_exp_nonneg α Q hPH.1.1 hPH.2.1.1 z hz)
    fun _ => zero_le_one

private theorem matrix_function_tendsto {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hPH : IsValidPH α Q) (v : Fin n → ℝ) :
    Tendsto (fun z : ℝ => α ⬝ᵥ (NormedSpace.exp (z • Q) *ᵥ v)) atTop (𝓝 0) := by
  let R := fun z : ℝ => α ᵥ* NormedSpace.exp (z • Q)
  have hn (z : ℝ) (hz : 0 ≤ z) (i : Fin n) : 0 ≤ R z i :=
    vecMul_exp_nonneg α Q hPH.1.1 hPH.2.1.1 z hz i
  have hs (z : ℝ) : ∑ i, R z i = phaseTypeSurvival α Q z := by
    rw [phaseTypeSurvival, Matrix.dotProduct_mulVec]
    simp [dotProduct, R]
  have hi (i : Fin n) : Tendsto (fun z => R z i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hPH.2.2.2
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      exact hn z hz i
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      rw [← hs z]
      exact Finset.single_le_sum (fun j _ => hn z hz j) (Finset.mem_univ i)
  simp_rw [Matrix.dotProduct_mulVec]
  simpa only [dotProduct, R, zero_mul, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => (hi i).mul_const (v i))

set_option backward.isDefEq.respectTransparency false in
private theorem integral_survival {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hPH : IsValidPH α Q) :
    (∫ z in Set.Ioi (0 : ℝ), phaseTypeSurvival α Q z) = phaseTypeMean α Q := by
  let v := Q⁻¹ *ᵥ fun _ => 1
  have hd (z : ℝ) : HasDerivAt (fun t => α ⬝ᵥ (NormedSpace.exp (t • Q) *ᵥ v))
      (phaseTypeSurvival α Q z) z := by
    convert! matrix_function_deriv α Q v z using 1
    change α ⬝ᵥ (NormedSpace.exp (z • Q) *ᵥ fun _ => 1) =
      α ⬝ᵥ ((NormedSpace.exp (z • Q) * Q) *ᵥ (Q⁻¹ *ᵥ fun _ => 1))
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_right Q _ hPH.2.2.1]
  simpa [v, phaseTypeMean] using integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun z (_ : z ∈ Set.Ici (0 : ℝ)) => hd z)
    (fun z hz => survival_nonnegative α Q hPH z hz.le)
    (matrix_function_tendsto α Q hPH v)

private theorem waiting_time_mean {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hPH : IsValidPH α Q) :
    (∫ z : ℝ, z ∂(phaseTypeMeasure α Q)) = phaseTypeMean α Q := by
  have hw := waiting_time_law α Q hPH
  have hprob := hw.2.2
  have hn : 0 ≤ᵐ[phaseTypeMeasure α Q] (fun z : ℝ => z) := by
    rw [measure_restrict]
    apply Filter.Eventually.filter_mono
      (withDensity_absolutelyContinuous (volume.restrict (Set.Ioi (0 : ℝ)))
        (fun z => ENNReal.ofReal (phaseTypeDensity α Q z))).ae_le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact hz.le
  rw [integral_eq_lintegral_of_nonneg_ae hn measurable_id.aestronglyMeasurable,
    lintegral_eq_lintegral_meas_lt _ hn measurable_id.aemeasurable]
  have he : (fun t : ℝ => (phaseTypeMeasure α Q) {z : ℝ | t < z})
      =ᶠ[ae (volume.restrict (Set.Ioi (0 : ℝ)))]
        (fun t => ENNReal.ofReal (phaseTypeSurvival α Q t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change (phaseTypeMeasure α Q) (Set.Ioi t) = _
    rw [← hw.2.1 t ht.le]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [lintegral_congr_ae he]
  have hS : Continuous (phaseTypeSurvival α Q) :=
    continuous_iff_continuousAt.mpr fun z => (survival_deriv α Q z).continuousAt
  have hSn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] phaseTypeSurvival α Q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact survival_nonnegative α Q hPH z hz.le
  rw [← integral_eq_lintegral_of_nonneg_ae hSn hS.aestronglyMeasurable,
    integral_survival α Q hPH]

set_option backward.isDefEq.respectTransparency false in
private theorem forced_decay (f g : ℝ → ℝ) (rate : ℝ) (hrate : 0 < rate)
    (hn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hd : ∀ t, HasDerivAt f (-rate * f t + g t) t)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let η := ε * rate / 2
  have hη : 0 < η := by positivity
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.mp (hg.eventually (eventually_lt_nhds hη))
  let a := max a₀ 0
  have ha : 0 ≤ a := le_max_right _ _
  have hga : ∀ t, a ≤ t → g t < η :=
    fun t ht => ha₀ t ((le_max_left _ _).trans ht)
  have hshift : Tendsto (fun t : ℝ => t - a) atTop atTop :=
    le_of_eq (map_sub_atTop_eq a)
  have hexp : Tendsto (fun t : ℝ => Real.exp (-rate * (t - a))) atTop (𝓝 0) := by
    convert! Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hshift.const_mul_atTop hrate) using 1
    simp [Function.comp_def]
  have hlim : Tendsto (fun t => gronwallBound (f a) (-rate) η (t - a)) atTop (𝓝 (ε / 2)) := by
    simp only [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hrate.ne')]
    convert! (hexp.const_mul (f a)).add ((hexp.sub_const 1).const_mul (η / -rate)) using 1
    dsimp [η]
    field_simp [hrate.ne']
    ring_nf
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    (hlim.eventually (eventually_lt_nhds (by linarith : ε / 2 < ε)))
  refine ⟨max a b, ?_⟩
  intro t ht
  have hat : a ≤ t := (le_max_left _ _).trans ht
  have hbt : b ≤ t := (le_max_right _ _).trans ht
  have hc : ContinuousOn f (Set.Icc a t) :=
    fun x _ => (hd x).continuousAt.continuousWithinAt
  have hf' : ∀ x ∈ Set.Ico a t, ∀ r, -rate * f x + g x < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (f z - f x) < r :=
    fun x _ _ hr => (hd x).hasDerivWithinAt.liminf_right_slope_le hr
  have hbound := le_gronwallBound_of_liminf_deriv_right_le
    (δ := f a) (K := -rate) (ε := η) hc hf' le_rfl
    (fun x hx => by linarith [hga x hx.1]) t ⟨hat, le_rfl⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn t (ha.trans hat))]
  exact hbound.trans_lt (hb t hbt)

set_option backward.isDefEq.respectTransparency false in
private theorem coxian_valid (m : ℕ) (hm : 0 < m) (α : Fin m → ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (rate nextProb : Fin m → ℝ)
    (hC : IsCoxian α Q rate nextProb) : IsValidPH α Q := by
  have : NeZero m := ⟨hm.ne'⟩
  have hαn : ∀ i, 0 ≤ α i := by
    intro i
    rw [hC.1 i]
    split_ifs <;> norm_num
  have hαs : ∑ i, α i = 1 := by
    have hz (i : Fin m) : i.val = 0 ↔ i = 0 := by
      constructor
      · intro hi
        apply Fin.ext
        simpa using hi
      · intro hi
        rw [hi]
        simp
    simp_rw [hC.1, hz]
    simp
  have hQ (i j : Fin m) : Q i j = (if i = j then -rate i else 0) +
      (if j.val = i.val + 1 then nextProb i * rate i else 0) := by
    rw [hC.2.1 i j]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  have hoff : ∀ i j, i ≠ j → 0 ≤ Q i j := by
    intro i j hij
    rw [hC.2.1 i j, ite_eq_right hij]
    split_ifs with hsucc
    · exact mul_nonneg (hC.2.2.2 i (hsucc ▸ j.isLt)).1.le (hC.2.2.1 i).le
    · exact le_rfl
  have hdiag : ∀ i, Q i i < 0 := by
    intro i
    simpa [hC.2.1 i i] using neg_neg_of_pos (hC.2.2.1 i)
  have hrows : ∀ i, ∑ j, Q i j ≤ 0 := by
    intro i
    simp_rw [hQ, Finset.sum_add_distrib]
    have hsum : (∑ j : Fin m, if i = j then -rate i else 0) = -rate i := by
      simp
    rw [hsum]
    by_cases hsucc : i.val + 1 < m
    · let k : Fin m := ⟨i.val + 1, hsucc⟩
      have hk (j : Fin m) : j.val = i.val + 1 ↔ j = k := by
        constructor
        · intro hj
          apply Fin.ext
          exact hj
        · intro hj
          rw [hj]
      simp_rw [hk]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
      have hp := (hC.2.2.2 i hsucc).2
      have hr := hC.2.2.1 i
      nlinarith
    · have hk (j : Fin m) : j.val ≠ i.val + 1 := by omega
      simp [hk, (hC.2.2.1 i).le]
  have hu : Q.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    have hjival : j.val < i.val := hji
    have hij : i ≠ j := ne_of_gt hji
    have hsucc : j.val ≠ i.val + 1 := by omega
    simp [hC.2.1 i j, hij, hsucc]
  have hdet : IsUnit Q.det := by
    rw [Matrix.det_of_isUpperTriangular hu, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hdiag i).ne
  let R := fun z : ℝ => α ᵥ* NormedSpace.exp (z • Q)
  let G := fun i : Fin m => fun z : ℝ =>
    ∑ j : Fin m, if i.val = j.val + 1 then R z j * nextProb j * rate j else 0
  have hn (i : Fin m) (z : ℝ) (hz : 0 ≤ z) : 0 ≤ R z i :=
    vecMul_exp_nonneg α Q hαn hoff z hz i
  have hd (i : Fin m) (z : ℝ) :
      HasDerivAt (fun t => R t i) (-rate i * R z i + G i z) z := by
    have hd0 := matrix_function_deriv α Q (Pi.single i 1) z
    have hdr : HasDerivAt (fun t => R t i) ((R z ᵥ* Q) i) z := by
      convert! hd0 using 1
      · funext t
        rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one]
      · rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one]
        change (α ᵥ* NormedSpace.exp (z • Q) ᵥ* Q) i =
          (α ᵥ* (NormedSpace.exp (z • Q) * Q)) i
        rw [Matrix.vecMul_vecMul]
    convert! hdr using 1
    change -rate i * R z i + G i z = ∑ j, R z j * Q j i
    simp_rw [hQ, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    simp [G, mul_comm, mul_assoc]
  have hlim : ∀ k : ℕ, ∀ i : Fin m, i.val = k →
      Tendsto (fun z => R z i) atTop (𝓝 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hik
      apply forced_decay (fun z => R z i) (G i) (rate i) (hC.2.2.1 i) (hn i) (hd i)
      have hg (j : Fin m) : Tendsto
          (fun z => if i.val = j.val + 1 then R z j * nextProb j * rate j else 0)
          atTop (𝓝 0) := by
        by_cases hji : i.val = j.val + 1
        · have hjk : j.val < k := by omega
          simpa [hji] using ((ih j.val hjk j rfl).mul_const (nextProb j)).mul_const (rate j)
        · simp only [ite_eq_right hji]
          exact tendsto_const_nhds
      simpa only [G, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hg j)
  refine ⟨⟨hαn, hαs⟩, ⟨hoff, hdiag, hrows⟩, hdet, ?_⟩
  simp_rw [phaseTypeSurvival, Matrix.dotProduct_mulVec]
  simpa only [dotProduct, mul_one, R, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => hlim i.val i rfl)

private theorem branch_product {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (T : SpeciationTree) :
    treeLikelihood α Q T =
      ((internalBranches T).map (phaseTypeDensity α Q)).prod *
      ((pendantBranches T).map (phaseTypeSurvival α Q)).prod := by
  induction T with
  | leaf s => simp [treeLikelihood, internalBranches, pendantBranches]
  | node s l r hl hr =>
    simp [treeLikelihood, internalBranches, pendantBranches, hl, hr,
      mul_assoc, mul_left_comm, mul_comm]

private theorem branch_count (T : SpeciationTree) :
    (internalBranches T).length + 1 = (pendantBranches T).length := by
  induction T with
  | leaf s => rfl
  | node s l r hl hr =>
    simp only [internalBranches, pendantBranches, List.length_cons, List.length_append]
    omega

private theorem tree_from_measure {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (μ : Measure ℝ)
    (hd : ∀ s, 0 < s → measureDensity μ s = phaseTypeDensity α Q s)
    (hs : ∀ s, 0 ≤ s → μ.real (Set.Ioi s) = phaseTypeSurvival α Q s)
    (T : SpeciationTree) (hT : HasPositiveBranches T) :
    treeLikelihoodFromMeasure μ T = treeLikelihood α Q T := by
  induction T with
  | leaf s => exact hs s hT.le
  | node s l r hl hr =>
    obtain ⟨hpos, hTl, hTr⟩ := hT
    simp only [treeLikelihoodFromMeasure, treeLikelihood, hd s hpos, hl hTl, hr hTr]

private theorem forest_from_measure {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (μ : Measure ℝ)
    (hd : ∀ s, 0 < s → measureDensity μ s = phaseTypeDensity α Q s)
    (hs : ∀ s, 0 ≤ s → μ.real (Set.Ioi s) = phaseTypeSurvival α Q s)
    (F : List SpeciationTree) (hF : ∀ T ∈ F, HasPositiveBranches T) :
    forestLikelihoodFromMeasure μ F = forestLikelihood α Q F := by
  unfold forestLikelihoodFromMeasure forestLikelihood
  congr 1
  exact List.map_congr_left fun T hT => tree_from_measure α Q μ hd hs T (hF T hT)

private theorem independent_survival {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ s, 0 ≤ s → (phaseTypeMeasure α Q).real (Set.Ioi s) =
      phaseTypeSurvival α Q s)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℓ : ℕ) (W : Fin ℓ → Ω → ℝ) (b : Fin ℓ → ℝ)
    (hW : ∀ j, HasLaw (W j) (phaseTypeMeasure α Q) P) (hi : iIndepFun W P)
    (hb : ∀ j, 0 ≤ b j) :
    P.real {ω | ∀ j, b j < W j ω} = ∏ j : Fin ℓ, phaseTypeSurvival α Q (b j) := by
  have h := hi.meas_iInter (s := fun j => W j ⁻¹' Set.Ioi (b j))
    (fun j => ⟨Set.Ioi (b j), measurableSet_Ioi, rfl⟩)
  change P (⋂ j, W j ⁻¹' Set.Ioi (b j)) = _ at h
  have he : {ω | ∀ j, b j < W j ω} = ⋂ j, W j ⁻¹' Set.Ioi (b j) := by
    ext ω
    simp
  rw [he]
  change (P (⋂ j, W j ⁻¹' Set.Ioi (b j))).toReal = _
  rw [h, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  change P.real (W j ⁻¹' Set.Ioi (b j)) = _
  have hj := (hW j).measureReal_eq (p := fun x => b j < x) measurableSet_Ioi
  exact hj.trans (hs _ (hb j))

private theorem one_phase (α₁ : Fin 1 → ℝ) (Q₁ : Matrix (Fin 1) (Fin 1) ℝ)
    (rate : ℝ) (nextProb : Fin 1 → ℝ)
    (hC : IsCoxian α₁ Q₁ (fun _ : Fin 1 => rate) nextProb) (b : ℝ) :
    phaseTypeDensity α₁ Q₁ b = rate * Real.exp (-rate * b) ∧
      phaseTypeSurvival α₁ Q₁ b = Real.exp (-rate * b) := by
  have ha : α₁ = fun _ => 1 := by
    funext i
    have hv : i.val = 0 := by omega
    simpa [hv] using hC.1 i
  have hQ : Q₁ = Matrix.diagonal (fun _ => -rate) := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simpa using hC.2.1 i i
  have hexp : NormedSpace.exp (b • Q₁) =
      Matrix.diagonal (fun _ => Real.exp (-rate * b)) := by
    rw [hQ, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext i
    simp [← Real.exp_eq_exp_ℝ, mul_comm]
  simp only [phaseTypeDensity, phaseTypeSurvival, hexp]
  simp [phaseExitRates, ha, hQ, Matrix.mulVec, dotProduct, mul_comm]

private theorem one_phase_tree (α₁ : Fin 1 → ℝ)
    (Q₁ : Matrix (Fin 1) (Fin 1) ℝ) (rate : ℝ) (nextProb : Fin 1 → ℝ)
    (hC : IsCoxian α₁ Q₁ (fun _ : Fin 1 => rate) nextProb) (T : SpeciationTree) :
    treeLikelihood α₁ Q₁ T =
      ((internalBranches T).map (fun s => rate * Real.exp (-rate * s))).prod *
      ((pendantBranches T).map (fun s => Real.exp (-rate * s))).prod := by
  rw [branch_product]
  have hd : phaseTypeDensity α₁ Q₁ = fun s => rate * Real.exp (-rate * s) :=
    funext fun s => (one_phase α₁ Q₁ rate nextProb hC s).1
  have hs : phaseTypeSurvival α₁ Q₁ = fun s => Real.exp (-rate * s) :=
    funext fun s => (one_phase α₁ Q₁ rate nextProb hC s).2
  rw [hd, hs]

/-- **Branch-length likelihood under phase-type waiting times to speciation.**
For `IsValidPH α Q`, the waiting-time law `phaseTypeMeasure` is a probability
measure with distribution function `phaseTypeCDF` and survival function
`phaseTypeSurvival` at nonnegative times, density `phaseTypeDensity` (as the derivative of
the distribution function at positive times) and mean `phaseTypeMean`.
For a tree `T` with positive branches, internal lengths `b₁, …, bₖ` and pendant
lengths `b̃₁, …, b̃ℓ` with `k = ℓ - 1`, the likelihood is
`∏ᵢ α e^{Qbᵢ} q × ∏ⱼ α e^{Qb̃ⱼ} 1`, identified with the measure-based likelihood
(densities and censored tail probabilities); with tip permutations counted it
is multiplied by `(ℓ - 1)!`. Independent trees multiply, and independent
pendant waiting times jointly survive with the product of survivals at nonnegative
lengths. Every
Coxian representation with positive rates is a valid phase-type representation,
and with one exponential phase (`Q = -λ`) the likelihood is the Yule
branch-length likelihood `∏ᵢ λ e^{-λbᵢ} ∏ⱼ e^{-λb̃ⱼ}`.

Source: A. C. Soewongsono, B. R. Holland, M. M. O'Reilly, "The shape of
phylogenies under phase-type distributed times to speciation and extinction",
Bulletin of Mathematical Biology 84(10) (2022) 118,
https://doi.org/10.1007/s11538-022-01072-w, PMCID PMC9474389, Definitions 1-2,
Theorem 1, Section 2.4, Eqs. (14)-(17). -/
public theorem phaseType_branchLength_likelihood {n : ℕ} (hn : 0 < n)
    (α : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (hPH : IsValidPH α Q)
    (T : SpeciationTree) (hT : HasPositiveBranches T)
    (F₁ F₂ : List SpeciationTree) :
    (∀ z : ℝ, 0 ≤ z → (phaseTypeMeasure α Q).real (Set.Iic z) =
      phaseTypeCDF α Q z)
    ∧ (∀ z : ℝ, 0 ≤ z → (phaseTypeMeasure α Q).real (Set.Ioi z) =
      phaseTypeSurvival α Q z)
    ∧ (∀ z : ℝ, 0 < z → measureDensity (phaseTypeMeasure α Q) z =
      phaseTypeDensity α Q z)
    ∧ ((∫ z : ℝ, z ∂(phaseTypeMeasure α Q)) = phaseTypeMean α Q)
    ∧ IsProbabilityMeasure (phaseTypeMeasure α Q)
    ∧ (treeLikelihood α Q T =
      ((internalBranches T).map (phaseTypeDensity α Q)).prod *
      ((pendantBranches T).map (phaseTypeSurvival α Q)).prod)
    ∧ ((internalBranches T).length + 1 = (pendantBranches T).length)
    ∧ (treeLikelihoodCountedTips α Q T = (tipPermutationCount T : ℝ) *
      (((internalBranches T).map (phaseTypeDensity α Q)).prod *
      ((pendantBranches T).map (phaseTypeSurvival α Q)).prod))
    ∧ (forestLikelihood α Q (F₁ ++ F₂) =
      forestLikelihood α Q F₁ * forestLikelihood α Q F₂)
    ∧ (treeLikelihoodFromMeasure (phaseTypeMeasure α Q) T =
      treeLikelihood α Q T)
    ∧ (∀ F : List SpeciationTree, (∀ T ∈ F, HasPositiveBranches T) →
      forestLikelihoodFromMeasure (phaseTypeMeasure α Q) F =
      forestLikelihood α Q F)
    ∧ (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ℓ : ℕ) (W : Fin ℓ → Ω → ℝ)
      (b : Fin ℓ → ℝ),
      (∀ j, HasLaw (W j) (phaseTypeMeasure α Q) P) → iIndepFun W P →
      (∀ j, 0 ≤ b j) →
      P.real {ω | ∀ j, b j < W j ω} = ∏ j : Fin ℓ, phaseTypeSurvival α Q (b j))
    ∧ (∀ (m : ℕ), 0 < m → ∀ (αC : Fin m → ℝ)
      (QC : Matrix (Fin m) (Fin m) ℝ) (rate nextProb : Fin m → ℝ),
      IsCoxian αC QC rate nextProb → IsValidPH αC QC)
    ∧ (∀ (α₁ : Fin 1 → ℝ) (Q₁ : Matrix (Fin 1) (Fin 1) ℝ) (rate : ℝ)
      (nextProb : Fin 1 → ℝ),
      IsCoxian α₁ Q₁ (fun _ : Fin 1 => rate) nextProb →
      (∀ b : ℝ, 0 ≤ b → phaseTypeDensity α₁ Q₁ b =
        rate * Real.exp (-rate * b)
        ∧ phaseTypeSurvival α₁ Q₁ b = Real.exp (-rate * b))
      ∧ ∀ U : SpeciationTree, HasPositiveBranches U →
        treeLikelihood α₁ Q₁ U =
        ((internalBranches U).map
          (fun s => rate * Real.exp (-rate * s))).prod *
        ((pendantBranches U).map (fun s => Real.exp (-rate * s))).prod)
    := by
  have : NeZero n := ⟨hn.ne'⟩
  have hc : ∀ z : ℝ, 0 ≤ z → (phaseTypeMeasure α Q).real (Set.Iic z) =
      phaseTypeCDF α Q z := (waiting_time_law α Q hPH).1
  have hs : ∀ z : ℝ, 0 ≤ z → (phaseTypeMeasure α Q).real (Set.Ioi z) =
      phaseTypeSurvival α Q z := (waiting_time_law α Q hPH).2.1
  have hd : ∀ z : ℝ, 0 < z → measureDensity (phaseTypeMeasure α Q) z =
      phaseTypeDensity α Q z := density_from_cdf α Q hc
  refine ⟨hc, hs, hd, ?_, ?_, branch_product α Q T, branch_count T, ?_, ?_,
    tree_from_measure α Q _ hd hs T hT, forest_from_measure α Q _ hd hs,
    independent_survival α Q hs, ?_, ?_⟩
  · exact waiting_time_mean α Q hPH
  · exact (waiting_time_law α Q hPH).2.2
  · exact congrArg ((tipPermutationCount T : ℝ) * ·) (branch_product α Q T)
  · simp [forestLikelihood, List.map_append, List.prod_append]
  · exact coxian_valid
  · intro α₁ Q₁ rate nextProb hC
    exact ⟨fun b _ => one_phase α₁ Q₁ rate nextProb hC b,
      fun U _ => one_phase_tree α₁ Q₁ rate nextProb hC U⟩

end WantedExt.Biology.PhaseTypeSpeciationWanted
