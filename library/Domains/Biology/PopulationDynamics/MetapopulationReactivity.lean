/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reactivity of linear metapopulation models in the ℓ¹ norm, and source–sink patches

A linear metapopulation model on a nonempty finite set of habitat patches is the system
`x' = A x` with `A = F - V`, where `F` is entrywise nonnegative (births: larvae produced on one
patch and settling on another) and `V` is a nonsingular M-matrix (deaths and adult movement). Its
next-generation matrix is `K = F V⁻¹`, its basic reproduction number is the spectral radius
`R₀ = ρ(K)` (`MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0`), and the column sums
`λ_j = ∑ i, A i j` and `R_j = ∑ i, K i j` are the initial growth rate of the total population
started from one individual on patch `j` and the lifetime number of offspring of an individual
starting on patch `j`; patch `j` is a source when `R_j > 1` and a sink when `R_j < 1`.

This file defines the initial relative growth rate of a norm along `x' = A x`, from the solution
`t ↦ exp (t • A) *ᵥ x₀` and at `t = 0` from the right; the ℓ¹ reactivity and attenuation, over
nonzero initial states with nonnegative entries; and the ℓ² (Euclidean) reactivity, over all nonzero
initial states. It proves the results of Harrington, Lewis and van den Driessche on them: the ℓ¹
reactivity and attenuation are the extreme column sums of `A`, the ℓ² reactivity is the largest
eigenvalue of the symmetric part `(A + Aᵀ) / 2`, and the two reactivities can disagree; `R₀` is the
sum of the `R_j` weighted by the entries of an eigenvector of `K` for `R₀` whose entries sum to `1`;
and on a patch whose adults do not migrate, `λ_j > 0` exactly when `R_j > 1`, with its consequences
for reactivity and attenuation.

## Main definitions

* `Domains.Biology.PopulationDynamics.MetapopulationReactivity.initialGrowthRate`: the initial
  relative growth rate of a function of the state along `x' = A x` from an initial state.
* `Domains.Biology.PopulationDynamics.MetapopulationReactivity.l1Reactivity`,
  `Domains.Biology.PopulationDynamics.MetapopulationReactivity.l1Attenuation`: the ℓ¹ reactivity
  and attenuation over nonzero initial states with nonnegative entries.
* `Domains.Biology.PopulationDynamics.MetapopulationReactivity.l2Reactivity`: the ℓ² reactivity.

## Main results

* `Domains.Biology.PopulationDynamics.MetapopulationReactivity.reactivity_source_sink`: the three
  results above.

## Implementation notes

The other public theorems of this file state the general facts behind the main theorem, for any
real matrix whose off-diagonal entries are nonnegative or for any real matrix, and carry plain
comments. The main theorem states the weighted-sum identity for every eigenvector of `K` for `R₀`
whose entries sum to `1`; the existence of such a vector with nonnegative entries (the weak form of
the Perron–Frobenius theorem) is not part of it.

## References

* [P. D. Harrington, M. A. Lewis and P. van den Driessche, *A framework for studying transients in
  marine metapopulations* (arXiv v1, §2 and §5)][harrington2021transients]
-/

@[expose] public section

open Matrix Set Filter Topology Asymptotics
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

namespace Domains.Biology.PopulationDynamics.MetapopulationReactivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Initial relative growth rate of a function along a linear system.** Let $A$ be a real square
matrix with rows and columns indexed by a finite set $P$, let $N$ be a real function on the states
$x \in \mathbb{R}^P$ (for instance the $\ell^1$ norm $\|x\|_1 = \sum_{i \in P} |x_i|$ or the
Euclidean norm $\|x\|_2 = (\sum_{i \in P} x_i^2)^{1/2}$), and let $x_0 \in \mathbb{R}^P$. With
$x(t) = e^{tA} x_0$, the solution of $x' = Ax$ with $x(0) = x_0$, this is the right derivative of
$t \mapsto N(x(t))$ at $t = 0$, divided by $N(x_0)$:

$$r_N(A, x_0) = \frac{1}{N(x_0)} \, \frac{d}{dt} N(x(t)) \Big|_{t = 0^+},$$

where the right derivative is taken to be $0$ when it does not exist, and a quotient by $0$ is $0$.

Source: [P. D. Harrington, M. A. Lewis and P. van den Driessche, *A framework for studying
transients in marine metapopulations* (arXiv v1, §2.1, (2) and (3), p. 4; the solution
$e^{tA} x_0$: §7, p. 28)][harrington2021transients], where the rate is taken for a norm $N$ of the
state of $x' = Ax$ with $A$ a real irreducible matrix (§2, p. 3); the rate for any real function
$N$ and any real square matrix $A$, with the derivative at $t = 0$ read as the right derivative, is
introduced here. -/
noncomputable def initialGrowthRate (N : (ι → ℝ) → ℝ) (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) : ℝ :=
  derivWithin (fun t : ℝ => N (NormedSpace.exp (t • A) *ᵥ x₀)) (Ici 0) 0 / N x₀

/-- **$\ell^1$ reactivity over nonnegative states.** For a real square matrix $A$ with rows and
columns indexed by a finite set $P$, the supremum

$$\bar\sigma_1(A) = \sup \{\, r_1(A, x_0) : x_0 \in \mathbb{R}^P,\ x_0 \ne 0,\ (x_0)_i \ge 0
\text{ for all } i \in P \,\},$$

where $r_1(A, x_0)$ is the initial relative growth rate of the $\ell^1$ norm
$\|x\|_1 = \sum_{i \in P} |x_i|$ along $x' = Ax$ from $x_0$: the right derivative at $t = 0$ of
$\|e^{tA} x_0\|_1$, divided by $\|x_0\|_1$ (taken to be $0$ when that right derivative does not
exist). A set of real numbers that is empty or not bounded above has supremum $0$ by
convention.

Source: [P. D. Harrington, M. A. Lewis and P. van den Driessche, *A framework for studying
transients in marine metapopulations* (arXiv v1, §2.1, (2), p. 4; nonnegative states: Lemma 2.1,
p. 5)][harrington2021transients], stated there for $x' = Ax$ with $A$ a real irreducible matrix
(§2, p. 3); the form for any real square matrix $A$, with the derivative at $t = 0$ read as the
right derivative, is introduced here. -/
noncomputable def l1Reactivity (A : Matrix ι ι ℝ) : ℝ :=
  sSup (initialGrowthRate (fun x => ∑ i, |x i|) A '' {x | 0 ≤ x ∧ x ≠ 0})

/-- **$\ell^1$ attenuation over nonnegative states.** For a real square matrix $A$ with rows and
columns indexed by a finite set $P$, the infimum

$$\underline\sigma_1(A) = \inf \{\, r_1(A, x_0) : x_0 \in \mathbb{R}^P,\ x_0 \ne 0,\
(x_0)_i \ge 0 \text{ for all } i \in P \,\},$$

where $r_1(A, x_0)$ is the initial relative growth rate of the $\ell^1$ norm
$\|x\|_1 = \sum_{i \in P} |x_i|$ along $x' = Ax$ from $x_0$: the right derivative at $t = 0$ of
$\|e^{tA} x_0\|_1$, divided by $\|x_0\|_1$ (taken to be $0$ when that right derivative does not
exist). A set of real numbers that is empty or not bounded below has infimum $0$ by
convention.

Source: [P. D. Harrington, M. A. Lewis and P. van den Driessche, *A framework for studying
transients in marine metapopulations* (arXiv v1, §2.1, (3), p. 4; nonnegative states: Lemma 2.2,
p. 6)][harrington2021transients], stated there for $x' = Ax$ with $A$ a real irreducible matrix
(§2, p. 3); the form for any real square matrix $A$, with the derivative at $t = 0$ read as the
right derivative, is introduced here. -/
noncomputable def l1Attenuation (A : Matrix ι ι ℝ) : ℝ :=
  sInf (initialGrowthRate (fun x => ∑ i, |x i|) A '' {x | 0 ≤ x ∧ x ≠ 0})

/-- **$\ell^2$ reactivity.** For a real square matrix $A$ with rows and columns indexed by a finite
set $P$, the supremum

$$\bar\sigma_2(A) = \sup \{\, r_2(A, x_0) : x_0 \in \mathbb{R}^P,\ x_0 \ne 0 \,\},$$

where $r_2(A, x_0)$ is the initial relative growth rate of the Euclidean norm
$\|x\|_2 = (\sum_{i \in P} x_i^2)^{1/2}$ along $x' = Ax$ from $x_0$: the right derivative at $t = 0$
of $\|e^{tA} x_0\|_2$, divided by $\|x_0\|_2$ (taken to be $0$ when that right derivative does not
exist). A set of real numbers that is empty or not bounded above has supremum $0$ by
convention.

Source: [P. D. Harrington, M. A. Lewis and P. van den Driessche, *A framework for studying
transients in marine metapopulations* (arXiv v1, §2.1, (2), p. 4)][harrington2021transients],
stated there for $x' = Ax$ with $A$ a real irreducible matrix (§2, p. 3); the form for any real
square matrix $A$, with the derivative at $t = 0$ read as the right derivative, is introduced
here. -/
noncomputable def l2Reactivity (A : Matrix ι ι ℝ) : ℝ :=
  sSup (initialGrowthRate (fun x => √(∑ i, x i ^ 2)) A '' {x | x ≠ 0})

/-! ### The solution near `t = 0` -/

-- The solution `t ↦ exp (t • A) *ᵥ x₀` of `x' = A x` has derivative `A *ᵥ x₀` at `t = 0`.
private theorem hasDerivAt_exp_smul_mulVec (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ x₀) (A *ᵥ x₀) 0 := by
  open scoped Matrix.Norms.Operator in
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
  open scoped Matrix.Norms.Operator in
  have h2 := (LinearMap.toContinuousLinearMap
    ((Matrix.mulVecBilin ℝ ℝ).flip x₀)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h2
  convert h2 using 1
  · funext t
    rfl
  · rfl

private theorem exp_zero_smul_mulVec (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    NormedSpace.exp ((0 : ℝ) • A) *ᵥ x₀ = x₀ := by
  simp [NormedSpace.exp_zero]

/-! ### The ℓ¹ growth rate -/

-- The right derivative at `0` of `|f|`, when `f 0 ≥ 0`, and `f' 0 ≥ 0` in case `f 0 = 0`.
private theorem hasDerivWithinAt_abs_Ici {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0)
    (h0 : 0 ≤ f 0) (ha : f 0 = 0 → 0 ≤ a) :
    HasDerivWithinAt (fun t => |f t|) a (Ici 0) 0 := by
  have hev : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), 0 ≤ f 0 + t * a := by
    rcases h0.lt_or_eq with h0 | h0
    · have hc : Tendsto (fun t : ℝ => f 0 + t * a) (𝓝 0) (𝓝 (f 0 + 0 * a)) :=
        tendsto_const_nhds.add (tendsto_id.mul_const a)
      rw [zero_mul, add_zero] at hc
      exact nhdsWithin_le_nhds ((hc.eventually (lt_mem_nhds h0)).mono fun t ht => ht.le)
    · have ha' := ha h0.symm
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
      rw [← h0, zero_add]
      exact mul_nonneg ht ha'
  rw [hasDerivWithinAt_iff_isLittleO]
  refine IsBigO.trans_isLittleO ?_
    (hasDerivWithinAt_iff_isLittleO.1 (hf.hasDerivWithinAt (s := Ici 0)))
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hev] with t ht
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, one_mul, abs_of_nonneg h0]
  calc abs (|f t| - f 0 - t * a) = abs (|f t| - |f 0 + t * a|) := by
        rw [abs_of_nonneg ht]
        ring_nf
    _ ≤ |f t - (f 0 + t * a)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |f t - f 0 - t * a| := by ring_nf

-- The right derivative at `t = 0` of the ℓ¹ norm of the solution from a state with nonnegative
-- entries, for a matrix whose off-diagonal entries are nonnegative.
private theorem hasDerivWithinAt_l1 {A : Matrix ι ι ℝ} (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    {x₀ : ι → ℝ} (hx₀ : 0 ≤ x₀) :
    HasDerivWithinAt (fun t : ℝ => ∑ i, |(NormedSpace.exp (t • A) *ᵥ x₀) i|)
      (∑ i, (A *ᵥ x₀) i) (Ici 0) 0 := by
  have hD := hasDerivAt_exp_smul_mulVec A x₀
  have h0 := exp_zero_smul_mulVec A x₀
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) (s := Ici (0 : ℝ)) (x := 0)
    (A := fun i (t : ℝ) => |(NormedSpace.exp (t • A) *ᵥ x₀) i|)
    (A' := fun i => (A *ᵥ x₀) i) fun i _ => by
      have hi : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A) *ᵥ x₀) i) ((A *ᵥ x₀) i) 0 :=
        hasDerivAt_pi.1 hD i
      refine hasDerivWithinAt_abs_Ici hi (by rw [h0]; exact hx₀ i) fun hzero => ?_
      rw [h0] at hzero
      simp only [mulVec, dotProduct]
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        rw [hzero, mul_zero]
      · exact mul_nonneg (hA i j hij) (hx₀ j)
  convert hsum using 1
  ext t
  simp [Finset.sum_apply]

-- The ℓ¹ initial relative growth rate from a state `x₀` with nonnegative entries, for a matrix
-- whose off-diagonal entries are nonnegative: the mean of the column sums `∑ i, A i j` weighted by
-- the entries of `x₀`.
theorem initialGrowthRate_l1 {A : Matrix ι ι ℝ} (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    {x₀ : ι → ℝ} (hx₀ : 0 ≤ x₀) :
    initialGrowthRate (fun x => ∑ i, |x i|) A x₀ = (∑ j, (1 ᵥ* A) j * x₀ j) / ∑ i, x₀ i := by
  unfold initialGrowthRate
  rw [(hasDerivWithinAt_l1 hA hx₀).derivWithin (uniqueDiffWithinAt_Ici 0)]
  congr 1
  · rw [← one_dotProduct, dotProduct_mulVec]
    rfl
  · exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hx₀ i)

omit [Fintype ι] in
private theorem single_mem_nonneg_ne_zero (k : ι) :
    (Pi.single k 1 : ι → ℝ) ∈ {x : ι → ℝ | 0 ≤ x ∧ x ≠ 0} :=
  ⟨Pi.single_nonneg.2 zero_le_one, by simp⟩

private theorem initialGrowthRate_l1_single {A : Matrix ι ι ℝ} (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (k : ι) : initialGrowthRate (fun x => ∑ i, |x i|) A (Pi.single k 1) = (1 ᵥ* A) k := by
  rw [initialGrowthRate_l1 hA (single_mem_nonneg_ne_zero k).1]
  simp [Pi.single_apply]

-- For a matrix whose off-diagonal entries are nonnegative, the ℓ¹ initial relative growth rates
-- over nonzero states with nonnegative entries have a greatest element, `l1Reactivity A`, and it
-- is the largest column sum of the matrix.
theorem isGreatest_l1Reactivity [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) :
    IsGreatest (initialGrowthRate (fun x => ∑ i, |x i|) A '' {x | 0 ≤ x ∧ x ≠ 0})
        (l1Reactivity A) ∧
      l1Reactivity A = Finset.univ.sup' Finset.univ_nonempty (1 ᵥ* A) := by
  have hG : IsGreatest (initialGrowthRate (fun x => ∑ i, |x i|) A '' {x | 0 ≤ x ∧ x ≠ 0})
      (Finset.univ.sup' Finset.univ_nonempty (1 ᵥ* A)) := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (1 ᵥ* A)
    refine ⟨⟨Pi.single k 1, single_mem_nonneg_ne_zero k,
      by rw [initialGrowthRate_l1_single hA, hk]⟩, ?_⟩
    rintro r ⟨x, ⟨hx0, hxne⟩, rfl⟩
    rw [initialGrowthRate_l1 hA hx0,
      div_le_iff₀ (Fintype.sum_pos (lt_of_le_of_ne hx0 (Ne.symm hxne))), Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (Finset.le_sup' (1 ᵥ* A) (Finset.mem_univ j)) (hx0 j)
  have heq : l1Reactivity A = Finset.univ.sup' Finset.univ_nonempty (1 ᵥ* A) := hG.csSup_eq
  exact ⟨heq ▸ hG, heq⟩

-- For a matrix whose off-diagonal entries are nonnegative, the ℓ¹ initial relative growth rates
-- over nonzero states with nonnegative entries have a least element, `l1Attenuation A`, and it is
-- the smallest column sum of the matrix.
theorem isLeast_l1Attenuation [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) :
    IsLeast (initialGrowthRate (fun x => ∑ i, |x i|) A '' {x | 0 ≤ x ∧ x ≠ 0})
        (l1Attenuation A) ∧
      l1Attenuation A = Finset.univ.inf' Finset.univ_nonempty (1 ᵥ* A) := by
  have hL : IsLeast (initialGrowthRate (fun x => ∑ i, |x i|) A '' {x | 0 ≤ x ∧ x ≠ 0})
      (Finset.univ.inf' Finset.univ_nonempty (1 ᵥ* A)) := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (1 ᵥ* A)
    refine ⟨⟨Pi.single k 1, single_mem_nonneg_ne_zero k,
      by rw [initialGrowthRate_l1_single hA, hk]⟩, ?_⟩
    rintro r ⟨x, ⟨hx0, hxne⟩, rfl⟩
    rw [initialGrowthRate_l1 hA hx0,
      le_div_iff₀ (Fintype.sum_pos (lt_of_le_of_ne hx0 (Ne.symm hxne))), Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (Finset.inf'_le (1 ᵥ* A) (Finset.mem_univ j)) (hx0 j)
  have heq : l1Attenuation A = Finset.univ.inf' Finset.univ_nonempty (1 ᵥ* A) := hL.csInf_eq
  exact ⟨heq ▸ hL, heq⟩

/-! ### The ℓ² growth rate -/

-- The derivative at `t = 0` of the Euclidean norm of the solution from a nonzero state.
private theorem hasDerivAt_l2 (A : Matrix ι ι ℝ) {x₀ : ι → ℝ} (hx₀ : x₀ ≠ 0) :
    HasDerivAt (fun t : ℝ => √(∑ i, (NormedSpace.exp (t • A) *ᵥ x₀) i ^ 2))
      ((x₀ ⬝ᵥ (A *ᵥ x₀)) / √(∑ i, x₀ i ^ 2)) 0 := by
  have hD := hasDerivAt_exp_smul_mulVec A x₀
  have h0 := exp_zero_smul_mulVec A x₀
  have hsq := HasDerivAt.sum (u := Finset.univ) (x := (0 : ℝ))
    (A := fun i (t : ℝ) => (NormedSpace.exp (t • A) *ᵥ x₀) i ^ 2)
    (A' := fun i => ((2 : ℕ) : ℝ) * ((NormedSpace.exp ((0 : ℝ) • A) *ᵥ x₀) i) ^ (2 - 1) *
      (A *ᵥ x₀) i)
    fun i _ => (hasDerivAt_pi.1 hD i).pow 2
  have hpos : 0 < ∑ i, x₀ i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx₀
    exact Finset.sum_pos' (fun j _ => sq_nonneg (x₀ j))
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))⟩
  have hsq' : HasDerivAt (fun t : ℝ => ∑ i, (NormedSpace.exp (t • A) *ᵥ x₀) i ^ 2)
      (2 * (x₀ ⬝ᵥ (A *ᵥ x₀))) 0 := by
    convert hsq using 1
    · ext t
      simp [Finset.sum_apply]
    · simp only [h0, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      norm_num
      ring
  have hval : (∑ i, (NormedSpace.exp ((0 : ℝ) • A) *ᵥ x₀) i ^ 2) = ∑ i, x₀ i ^ 2 := by
    rw [h0]
  have h := hsq'.sqrt (by rw [hval]; exact hpos.ne')
  rw [hval] at h
  convert h using 1
  field_simp

-- The ℓ² initial relative growth rate from a nonzero state `x₀` is the Rayleigh quotient
-- `x₀ ⬝ᵥ A *ᵥ x₀ / x₀ ⬝ᵥ x₀`.
theorem initialGrowthRate_l2 (A : Matrix ι ι ℝ) {x₀ : ι → ℝ} (hx₀ : x₀ ≠ 0) :
    initialGrowthRate (fun x => √(∑ i, x i ^ 2)) A x₀ = (x₀ ⬝ᵥ (A *ᵥ x₀)) / (x₀ ⬝ᵥ x₀) := by
  unfold initialGrowthRate
  rw [(hasDerivAt_l2 A hx₀).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0), div_div,
    Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x₀ i))]
  congr 1
  simp [dotProduct, sq]

omit [DecidableEq ι] in
-- The quadratic form of `A` is that of its symmetric part.
private theorem dotProduct_symmPart_mulVec (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  have hT : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := dotProduct_transpose_mulVec A x x
  calc x ⬝ᵥ (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x)
      = (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (Aᵀ *ᵥ x)) := by
        simp only [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
    _ = x ⬝ᵥ (A *ᵥ x) := by
        rw [hT]
        ring

omit [DecidableEq ι] in
private theorem rayleigh_eq_of_mulVec_eq_smul {A : Matrix ι ι ℝ} {x : ι → ℝ} {μ : ℝ}
    (hx : x ≠ 0) (h : ((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x = μ • x) :
    (x ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x) = μ := by
  rw [← dotProduct_symmPart_mulVec, h, dotProduct_smul, smul_eq_mul, mul_div_assoc,
    div_self (fun h0 => hx (dotProduct_self_eq_zero.1 h0)), mul_one]

-- For a real square matrix `A` on a nonempty index type, the ℓ² initial relative growth rates over
-- nonzero states have a greatest element, `l2Reactivity A`, and it is the largest real eigenvalue
-- of the symmetric part `(1 / 2) • (A + Aᵀ)`.
theorem isGreatest_l2Reactivity [Nonempty ι] (A : Matrix ι ι ℝ) :
    IsGreatest (initialGrowthRate (fun x => √(∑ i, x i ^ 2)) A '' {x | x ≠ 0})
        (l2Reactivity A) ∧
      IsGreatest {μ : ℝ | ∃ x : ι → ℝ, x ≠ 0 ∧ ((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x = μ • x}
        (l2Reactivity A) := by
  set H : Matrix ι ι ℝ := (1 / 2 : ℝ) • (A + Aᵀ) with hHdef
  have hH : H.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hHdef, transpose_smul, transpose_add,
      transpose_transpose, add_comm]
  set T := Matrix.toEuclideanLin H with hTdef
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hH
  have hTy : ∀ y : EuclideanSpace ℝ ι, WithLp.ofLp (T y) = H *ᵥ WithLp.ofLp y := fun y => rfl
  have hR : ∀ y : EuclideanSpace ℝ ι, RCLike.re (inner ℝ (T y) y) / ‖y‖ ^ 2 =
      (WithLp.ofLp y ⬝ᵥ (A *ᵥ WithLp.ofLp y)) / (WithLp.ofLp y ⬝ᵥ WithLp.ofLp y) := by
    intro y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), hTy, star_trivial, hHdef,
      dotProduct_symmPart_mulVec]
    simp [dotProduct, sq]
  have hbdd : BddAbove (Set.range fun x : {x : EuclideanSpace ℝ ι // x ≠ 0} =>
      RCLike.re (inner ℝ (T x) (x : EuclideanSpace ℝ ι)) / ‖(x : EuclideanSpace ℝ ι)‖ ^ 2) := by
    refine ⟨‖LinearMap.toContinuousLinearMap T‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (le_abs_self _).trans
      (ContinuousLinearMap.rayleighQuotient_le_norm (LinearMap.toContinuousLinearMap T) x)
  set μ := ⨆ x : {x : EuclideanSpace ℝ ι // x ≠ 0},
    RCLike.re (inner ℝ (T x) (x : EuclideanSpace ℝ ι)) / ‖(x : EuclideanSpace ℝ ι)‖ ^ 2 with hμ
  have hle : ∀ y : ι → ℝ, y ≠ 0 → (y ⬝ᵥ (A *ᵥ y)) / (y ⬝ᵥ y) ≤ μ := by
    intro y hy
    have hy' : (WithLp.toLp 2 y : EuclideanSpace ℝ ι) ≠ 0 := fun h0 =>
      hy (by simpa using congrArg WithLp.ofLp h0)
    have h := le_ciSup hbdd ⟨WithLp.toLp 2 y, hy'⟩
    rwa [hR] at h
  obtain ⟨v, hv⟩ := hT.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  have hTv : T v = μ • v := Module.End.mem_eigenspace_iff.1 hv.1
  have hy₀ : WithLp.ofLp v ≠ 0 := fun h0 => hv.2 (by simpa using congrArg (WithLp.toLp 2) h0)
  have hHy₀ : H *ᵥ WithLp.ofLp v = μ • WithLp.ofLp v := by
    rw [← hTy, hTv]
    rfl
  have hG : IsGreatest (initialGrowthRate (fun x => √(∑ i, x i ^ 2)) A '' {x | x ≠ 0}) μ := by
    refine ⟨⟨WithLp.ofLp v, hy₀, ?_⟩, ?_⟩
    · rw [initialGrowthRate_l2 A hy₀, rayleigh_eq_of_mulVec_eq_smul hy₀ hHy₀]
    · rintro r ⟨y, hy, rfl⟩
      rw [initialGrowthRate_l2 A hy]
      exact hle y hy
  have heq : l2Reactivity A = μ := hG.csSup_eq
  rw [heq]
  refine ⟨hG, ⟨WithLp.ofLp v, hy₀, hHy₀⟩, ?_⟩
  rintro μ' ⟨y, hy, hHy⟩
  rw [← rayleigh_eq_of_mulVec_eq_smul hy hHy]
  exact hle y hy

/-! ### Two-patch models on which the ℓ¹ and ℓ² reactivities disagree -/

-- `x' = A x` with `A = F - V` for `F = !![0, 0; 1, 1]` and `V = 1`, that is `A = !![-1, 0; 1, 0]`,
-- is reactive in the ℓ² norm but not in the ℓ¹ norm.
private theorem exists_l1Reactivity_nonpos_l2Reactivity_pos :
    ∃ F V : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 ≤ F i j) ∧ V.IsNonsingularMMatrix ∧
      l1Reactivity (F - V) ≤ 0 ∧ 0 < l2Reactivity (F - V) := by
  have hV : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsNonsingularMMatrix := by
    simpa using isNonsingularMMatrix_smul_one (ι := Fin 2) (c := 1) one_pos
  refine ⟨!![0, 0; 1, 1], 1, ?_, hV, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · have hA : ∀ i j, i ≠ j → 0 ≤ (!![0, 0; 1, 1] - 1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    rw [(isGreatest_l1Reactivity hA).2]
    refine Finset.sup'_le _ _ fun j _ => ?_
    fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  · have hx : (![1, 2] : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congr_fun h 0
    have h := (isGreatest_l2Reactivity
      (!![0, 0; 1, 1] - 1 : Matrix (Fin 2) (Fin 2) ℝ)).1.2 ⟨![1, 2], hx, rfl⟩
    rw [initialGrowthRate_l2 _ hx] at h
    refine lt_of_lt_of_le ?_ h
    norm_num [dotProduct, mulVec, Fin.sum_univ_two]

-- `x' = A x` with `A = F - V` for `F = !![0, 3/2; 1/3, 0]` and `V = 1`, that is
-- `A = !![-1, 3/2; 1/3, -1]`, is reactive in the ℓ¹ norm but not in the ℓ² norm.
private theorem exists_l2Reactivity_nonpos_l1Reactivity_pos :
    ∃ F V : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 ≤ F i j) ∧ V.IsNonsingularMMatrix ∧
      l2Reactivity (F - V) ≤ 0 ∧ 0 < l1Reactivity (F - V) := by
  have hV : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsNonsingularMMatrix := by
    simpa using isNonsingularMMatrix_smul_one (ι := Fin 2) (c := 1) one_pos
  refine ⟨!![0, 3 / 2; 1 / 3, 0], 1, ?_, hV, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · obtain ⟨x, hx, hrx⟩ := (isGreatest_l2Reactivity
      (!![0, 3 / 2; 1 / 3, 0] - 1 : Matrix (Fin 2) (Fin 2) ℝ)).1.1
    rw [← hrx, initialGrowthRate_l2 _ hx]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    norm_num [dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  · have hA : ∀ i j, i ≠ j →
        0 ≤ (!![0, 3 / 2; 1 / 3, 0] - 1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
    rw [(isGreatest_l1Reactivity hA).2, Finset.lt_sup'_iff]
    exact ⟨1, Finset.mem_univ _, by norm_num [vecMul, dotProduct, Fin.sum_univ_two]⟩

/-! ### The basic reproduction number as a weighted sum -/

omit [DecidableEq ι] in
-- If `K v = μ v` and the entries of `v` sum to `1`, then `μ` is the sum of the column sums of `K`
-- weighted by the entries of `v`.
private theorem eq_sum_vecMul_mul_of_mulVec_eq_smul {K : Matrix ι ι ℝ} {v : ι → ℝ} {μ : ℝ}
    (hv : ∑ i, v i = 1) (hK : K *ᵥ v = μ • v) : μ = ∑ j, (1 ᵥ* K) j * v j := by
  change μ = (1 ᵥ* K) ⬝ᵥ v
  rw [← dotProduct_mulVec, hK, dotProduct_smul, one_dotProduct, hv, smul_eq_mul, mul_one]

/-! ### Patches whose adults do not migrate -/

-- If the `j`-th column of an invertible matrix `V` is `V j j • Pi.single j 1` with `V j j ≠ 0`,
-- then the `j`-th column sum of `F - V` is `V j j` times the `j`-th column sum of `F * V⁻¹`
-- minus one.
private theorem vecMul_sub_eq_mul {F V : Matrix ι ι ℝ} (hV : IsUnit V) {j : ι}
    (hcol : ∀ i, i ≠ j → V i j = 0) (hd : V j j ≠ 0) :
    (1 ᵥ* (F - V)) j = V j j * ((1 ᵥ* (F * V⁻¹)) j - 1) := by
  have hdet : IsUnit V.det := (isUnit_iff_isUnit_det V).1 hV
  have hcolV : V *ᵥ Pi.single j 1 = V j j • Pi.single j 1 := by
    rw [mulVec_single_one]
    ext i
    by_cases h : i = j
    · subst h
      simp
    · simp [hcol i h, h]
  have hcolVinv : V⁻¹ *ᵥ Pi.single j 1 = (V j j)⁻¹ • Pi.single j 1 := by
    have h := congrArg (fun w => V⁻¹ *ᵥ w) hcolV
    simp only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_smul] at h
    calc V⁻¹ *ᵥ Pi.single j 1 = (V j j)⁻¹ • (V j j • V⁻¹ *ᵥ Pi.single j 1) := by
          rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
      _ = (V j j)⁻¹ • Pi.single j 1 := by rw [← h]
  have hR : (1 ᵥ* (F * V⁻¹)) j = (V j j)⁻¹ * (1 ᵥ* F) j := by
    have h1 : (1 ᵥ* (F * V⁻¹)) j = 1 ⬝ᵥ ((F * V⁻¹) *ᵥ Pi.single j 1) := by
      rw [dotProduct_mulVec, dotProduct_single, mul_one]
    have h2 : (1 ᵥ* F) j = 1 ⬝ᵥ (F *ᵥ Pi.single j 1) := by
      rw [dotProduct_mulVec, dotProduct_single, mul_one]
    rw [h1, h2, ← mulVec_mulVec, hcolVinv, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hL : (1 ᵥ* (F - V)) j = (1 ᵥ* F) j - V j j := by
    rw [vecMul_sub, Pi.sub_apply]
    congr 1
    have h3 : (1 ᵥ* V) j = 1 ⬝ᵥ (V *ᵥ Pi.single j 1) := by
      rw [dotProduct_mulVec, dotProduct_single, mul_one]
    rw [h3, hcolV, dotProduct_smul, one_dotProduct, smul_eq_mul]
    simp
  rw [hL, hR]
  field_simp

/-! ### The main theorem -/

/-- **Reactivity in the $\ell^1$ norm and source–sink patches.** Let $P$ be a nonempty finite set
of habitat patches, let $F = (f_{ij})$ be a real $P \times P$ matrix with nonnegative entries, let
$V = (V_{ij})$ be a real $P \times P$ nonsingular M-matrix (its off-diagonal entries are $\le 0$
and every complex eigenvalue of $V$ has positive real part), and let $A = F - V = (a_{ij})$, so
that $x' = Ax$ is a linear metapopulation model on $P$. Write $\lambda_j = \sum_{i \in P} a_{ij}$
for the column sums of $A$, $K = F V^{-1} = (k_{ij})$ for the next-generation matrix,
$R_j = \sum_{i \in P} k_{ij}$ for its column sums, and $\mathcal R_0 = \rho(K)$ for its spectral
radius, the largest modulus of a complex eigenvalue of $K$. For a real square matrix $B$ indexed by
a finite set and a state $x_0$, let $r_1(B, x_0)$ and $r_2(B, x_0)$ be the initial relative growth
rates along $x' = Bx$ of the $\ell^1$ norm $\|x\|_1 = \sum_i |x_i|$ and of the Euclidean norm
$\|x\|_2 = (\sum_i x_i^2)^{1/2}$: the right derivative at $t = 0$ of $\|e^{tB} x_0\|$, divided by
$\|x_0\|$ (taken to be $0$ when that right derivative does not exist). Let $\bar\sigma_1(B)$ and
$\underline\sigma_1(B)$ be the supremum and the infimum of $r_1(B, \cdot)$ over the nonzero states
with nonnegative entries (the $\ell^1$ reactivity and attenuation), and $\bar\sigma_2(B)$ the
supremum of $r_2(B, \cdot)$ over all nonzero states (the $\ell^2$ reactivity); by convention, a set
of real numbers that is empty or not bounded above has supremum $0$, and one that is empty or not
bounded below has infimum $0$. Then:

1. On the nonzero states with nonnegative entries, $r_1(A, \cdot)$ attains its supremum and its
   infimum, with $\bar\sigma_1(A) = \max_j \lambda_j$ and
   $\underline\sigma_1(A) = \min_j \lambda_j$. On the nonzero states, $r_2(A, \cdot)$ attains its
   supremum, and $\bar\sigma_2(A)$ is the largest
   real eigenvalue of the symmetric part $\tfrac12 (A + A^{\mathsf T})$: the largest real number
   $\mu$ such that $\tfrac12 (A + A^{\mathsf T}) x = \mu x$ for some nonzero $x \in \mathbb{R}^P$.
   The two reactivities can disagree: there are a real $2 \times 2$ matrix $F_1$ with nonnegative
   entries and a $2 \times 2$ nonsingular M-matrix $V_1$ with
   $\bar\sigma_1(F_1 - V_1) \le 0 < \bar\sigma_2(F_1 - V_1)$ (reactive in the $\ell^2$ norm but not
   in the $\ell^1$ norm), and $F_2$, $V_2$ of the same kind with
   $\bar\sigma_2(F_2 - V_2) \le 0 < \bar\sigma_1(F_2 - V_2)$.
2. For every $v \in \mathbb{R}^P$ with $\sum_{i \in P} v_i = 1$ and $K v = \mathcal R_0 v$, for
   instance the right Perron eigenvector of $K$ normalized by $\sum_i v_i = 1$,
   $\mathcal R_0 = \sum_{j \in P} R_j v_j$. The existence of such a vector is not part of this
   statement.
3. Let $S \subseteq P$ be a set of patches whose adults do not migrate: for each $j \in S$ the
   $j$-th column of $V$ is $d_j e_j$, with $d_j = V_{jj} > 0$ and $e_j$ the $j$-th unit vector.
   Numbering the patches of $S$ last, this says that $V$ has a zero upper right block and a lower
   right block $\operatorname{diag}(d_j)_{j \in S}$ with positive diagonal. Then for every
   $j \in S$, $\lambda_j > 0$ if and only if $R_j > 1$. Moreover, $\bar\sigma_1(A) > 0$ (the model
   is reactive in the $\ell^1$ norm) if $R_j > 1$ for some $j \in S$ (some such patch is a source),
   and $\underline\sigma_1(A) < 0$ (the model attenuates in the $\ell^1$ norm) if $R_j < 1$ for some
   $j \in S$ (some such patch is a sink). If $V$ is diagonal with positive diagonal entries, then
   $\bar\sigma_1(A) > 0$ if and only if $\max_j R_j > 1$, and $\underline\sigma_1(A) < 0$ if and
   only if $\min_j R_j < 1$.

Source: [P. D. Harrington, M. A. Lewis and P. van den Driessche, *A framework for studying
transients in marine metapopulations* (arXiv v1, §2.1, (2) and (3), p. 4, Lemma 2.1, p. 5, and
Lemma 2.2, p. 6; §2.2, Examples 1 and 2, pp. 6–7; §2.3, proof of Lemma 2.4, (6), pp. 9–10; §5,
pp. 17–18, and Lemma 5.1, p. 18; §5.2, Lemma 5.2, p. 19, and Corollaries 5.3–5.5,
p. 20)][harrington2021transients]; the paper assumes $A$ irreducible (§2, p. 3), which none of
these statements needs (they are derived here without it), states the $\ell^2$ claim after Neubert
and Caswell (§2.1, p. 4) and in the proof of its Lemma 2.4 (§2.3, (6), pp. 9–10), and gives the
two-patch models as matrices $A$ (its Examples 1 and 2), written here as $F_1 - V_1$ and
$F_2 - V_2$ with $V_1 = V_2$ the identity. -/
theorem reactivity_source_sink [Nonempty ι] {F V : Matrix ι ι ℝ} (hF : ∀ i j, 0 ≤ F i j)
    (hV : V.IsNonsingularMMatrix) :
    ((IsGreatest (initialGrowthRate (fun x => ∑ i, |x i|) (F - V) '' {x | 0 ≤ x ∧ x ≠ 0})
          (l1Reactivity (F - V)) ∧
        l1Reactivity (F - V) = Finset.univ.sup' Finset.univ_nonempty (1 ᵥ* (F - V))) ∧
      (IsLeast (initialGrowthRate (fun x => ∑ i, |x i|) (F - V) '' {x | 0 ≤ x ∧ x ≠ 0})
          (l1Attenuation (F - V)) ∧
        l1Attenuation (F - V) = Finset.univ.inf' Finset.univ_nonempty (1 ᵥ* (F - V))) ∧
      IsGreatest (initialGrowthRate (fun x => √(∑ i, x i ^ 2)) (F - V) '' {x | x ≠ 0})
        (l2Reactivity (F - V)) ∧
      IsGreatest {μ : ℝ | ∃ x : ι → ℝ, x ≠ 0 ∧ ((1 / 2 : ℝ) • (F - V + (F - V)ᵀ)) *ᵥ x = μ • x}
        (l2Reactivity (F - V)) ∧
      (∃ F₁ V₁ : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 ≤ F₁ i j) ∧ V₁.IsNonsingularMMatrix ∧
        l1Reactivity (F₁ - V₁) ≤ 0 ∧ 0 < l2Reactivity (F₁ - V₁)) ∧
      (∃ F₂ V₂ : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 ≤ F₂ i j) ∧ V₂.IsNonsingularMMatrix ∧
        l2Reactivity (F₂ - V₂) ≤ 0 ∧ 0 < l1Reactivity (F₂ - V₂))) ∧
    (∀ v : ι → ℝ, ∑ i, v i = 1 → (F * V⁻¹) *ᵥ v = R0 F V • v →
      R0 F V = ∑ j, (1 ᵥ* (F * V⁻¹)) j * v j) ∧
    (∀ S : Set ι, (∀ j ∈ S, (∀ i, i ≠ j → V i j = 0) ∧ 0 < V j j) →
      (∀ j ∈ S, (0 < (1 ᵥ* (F - V)) j ↔ 1 < (1 ᵥ* (F * V⁻¹)) j)) ∧
      ((∃ j ∈ S, 1 < (1 ᵥ* (F * V⁻¹)) j) → 0 < l1Reactivity (F - V)) ∧
      ((∃ j ∈ S, (1 ᵥ* (F * V⁻¹)) j < 1) → l1Attenuation (F - V) < 0)) ∧
    ((∀ j, (∀ i, i ≠ j → V i j = 0) ∧ 0 < V j j) →
      (0 < l1Reactivity (F - V) ↔
        1 < Finset.univ.sup' Finset.univ_nonempty (1 ᵥ* (F * V⁻¹))) ∧
      (l1Attenuation (F - V) < 0 ↔
        Finset.univ.inf' Finset.univ_nonempty (1 ᵥ* (F * V⁻¹)) < 1)) := by
  have hA : ∀ i j, i ≠ j → 0 ≤ (F - V) i j := fun i j hij => by
    rw [Matrix.sub_apply]
    linarith [hF i j, hV.1 i j hij]
  have hl1 := isGreatest_l1Reactivity hA
  have hat := isLeast_l1Attenuation hA
  have hl2 := isGreatest_l2Reactivity (F - V)
  have hrel : ∀ j, (∀ i, i ≠ j → V i j = 0) → 0 < V j j →
      (1 ᵥ* (F - V)) j = V j j * ((1 ᵥ* (F * V⁻¹)) j - 1) := fun j hcol hd =>
    vecMul_sub_eq_mul hV.isUnit hcol hd.ne'
  have hpos : ∀ j, (∀ i, i ≠ j → V i j = 0) → 0 < V j j →
      (0 < (1 ᵥ* (F - V)) j ↔ 1 < (1 ᵥ* (F * V⁻¹)) j) := fun j hcol hd => by
    rw [hrel j hcol hd, mul_pos_iff_of_pos_left hd, sub_pos]
  have hneg : ∀ j, (∀ i, i ≠ j → V i j = 0) → 0 < V j j →
      ((1 ᵥ* (F - V)) j < 0 ↔ (1 ᵥ* (F * V⁻¹)) j < 1) := fun j hcol hd => by
    rw [hrel j hcol hd]
    constructor <;> intro h <;> nlinarith
  refine ⟨⟨hl1, hat, hl2.1, hl2.2, exists_l1Reactivity_nonpos_l2Reactivity_pos,
    exists_l2Reactivity_nonpos_l1Reactivity_pos⟩,
    fun v hv hKv => eq_sum_vecMul_mul_of_mulVec_eq_smul hv hKv, fun S hS => ?_, fun hdiag => ?_⟩
  · refine ⟨fun j hj => hpos j (hS j hj).1 (hS j hj).2, ?_, ?_⟩
    · rintro ⟨j, hj, hRj⟩
      rw [hl1.2]
      exact lt_of_lt_of_le ((hpos j (hS j hj).1 (hS j hj).2).2 hRj)
        (Finset.le_sup' _ (Finset.mem_univ j))
    · rintro ⟨j, hj, hRj⟩
      rw [hat.2]
      exact lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_univ j))
        ((hneg j (hS j hj).1 (hS j hj).2).2 hRj)
  · refine ⟨?_, ?_⟩
    · rw [hl1.2, Finset.lt_sup'_iff, Finset.lt_sup'_iff]
      exact exists_congr fun j => and_congr_right fun _ => hpos j (hdiag j).1 (hdiag j).2
    · rw [hat.2, Finset.inf'_lt_iff, Finset.inf'_lt_iff]
      exact exists_congr fun j => and_congr_right fun _ => hneg j (hdiag j).1 (hdiag j).2

end Domains.Biology.PopulationDynamics.MetapopulationReactivity
