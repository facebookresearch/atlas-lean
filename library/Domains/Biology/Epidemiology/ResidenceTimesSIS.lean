/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import MathlibExt.LinearAlgebra.Matrix.Irreducible
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Residence times in the multipatch SIS model

The resident populations converge to their demographic equilibria. At fixed population sizes,
the contact matrix accounts for the time spent together at each destination. The infection
field preserves the population box. When a group shares no destination, its patch reproduction
number depends only on the time-weighted risks and its removal rate.

## References

* [D. Bichara, Y. Kang, C. Castillo-Chavez, R. Horan and C. Perrings,
  *SIS and SIR epidemic models under virtual dispersal* (Section 2)
  (not read; unverified)][bichara2015virtual]
-/

public section

namespace Domains.Biology.Epidemiology.ResidenceTimesSIS

open Matrix Set Filter Topology
open MetaMathlibExt.Matrix (IsSupportIrreducible)
open MathlibExt.Analysis.ODE

/-- **Limiting resident population in a patch.** For constant recruitment $b$ and death rate
$d > 0$, every real solution of $N' = b - d N$ on nonnegative times tends to $b/d$.
Here the derivative is two-sided even at time zero.

Source: D. Bichara et al., arXiv:1503.08881 (2015), Section 2 (not read; unverified). -/
theorem residentPopulation_tendsto {b d : ℝ} (hd : 0 < d) {N : ℝ → ℝ}
    (hN : ∀ t ≥ 0, HasDerivAt N (b - d * N t) t) : Tendsto N atTop (𝓝 (b / d)) := by
  open MathlibExt.Biology.Biophysics.CompartmentKinetics in
    exact (tendsto_amount hd b (N 0)).congr' <|
      (eventually_ge_atTop 0).mono fun _ ht => (IsSolution.eq_amount hN ht).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Contact matrix for the residence-times SIS model.** For finitely many patches, write
$P_{ij}$ for the fraction of time group $i$ spends at destination $j$, $N_i$ for its size and
$β_j$ for the risk at $j$. With effective populations $M=P^T N$, the matrix is
$C=P\,\mathrm{diag}(β_j/M_j)P^T$. The formula accepts real inputs and uses zero for division by
zero; a destination visited by a positive population has $M_j>0$ for nonnegative inputs.

Source: D. Bichara et al., arXiv:1503.08881 (2015), Section 2 (not read; unverified). -/
noncomputable def residenceContact (P : Matrix ι ι ℝ) (N β : ι → ℝ) : Matrix ι ι ℝ :=
  P * diagonal (fun j => β j / (Pᵀ *ᵥ N) j) * Pᵀ

/-- **Infection field for the residence-times SIS model.** Given real vectors of resident
populations $N$, destination risks $β$, removal rates $δ$ and infected counts $I$ on a finite
set of patches and a real residence matrix $P$, put $C=P\,\mathrm{diag}(β/(P^T N))P^T$ with
componentwise division and zero quotients at zero denominators. The rate of change in group
$i$ is $(N_i-I_i)(CI)_i-δ_i I_i$.

Source: D. Bichara et al., arXiv:1503.08881 (2015), Section 2 (not read; unverified). -/
noncomputable def infectedField (P : Matrix ι ι ℝ) (N β δ I : ι → ℝ) (i : ι) : ℝ :=
  (N i - I i) * (residenceContact P N β *ᵥ I) i - δ i * I i

/-- **Patch reproduction number with residence times.** For finitely many patches with real
residence fractions $P_{ij}$, group sizes $N_i$, risks $β_j$ and removal rates $δ_i$, the
isolated ratio $β_i/δ_i$ is weighted by the risks and population shares at the destinations:

$$
R_i(P)=\frac{β_i}{δ_i}\sum_j\frac{β_j}{β_i}P_{ij}\frac{P_{ij}N_i}{(P^T N)_j}.
$$

Division by zero returns zero. The risk ratios require $β_i>0$ for their interpretation.

Source: D. Bichara et al., arXiv:1503.08881 (2015),
Section 2, Theorem 2.2 (not read; unverified). -/
noncomputable def patchReproductionNumber (P : Matrix ι ι ℝ) (N β δ : ι → ℝ) (i : ι) : ℝ :=
  β i / δ i * ∑ j, β j / β i * P i j * (P i j * N i / (Pᵀ *ᵥ N) j)

variable {P : Matrix ι ι ℝ} {N β δ : ι → ℝ}

omit [DecidableEq ι] in
/-- **Patch reproduction number without shared destinations.** On a finite set of patches,
let $P$ be a nonnegative residence matrix, $N$ the vector of group sizes, $β$ the risks and
$δ$ the removal rates, all real. If $N_i>0$ and nobody else visits a destination used by $i$,
then $R_i(P)=(β_i/δ_i)\sum_j(β_j/β_i)P_{ij}$. The algebraic identity uses zero for division
by zero, including when $β_i$ or $δ_i$ vanishes.

Source: D. Bichara et al., arXiv:1503.08881 (2015),
Section 2, Theorem 2.2 (not read; unverified). -/
theorem patchReproductionNumber_of_noSharing (hP : ∀ i j, 0 ≤ P i j) (β δ : ι → ℝ) {i : ι}
    (hN : 0 < N i) (hsolo : ∀ j, 0 < P i j → ∀ k, k ≠ i → P k j = 0) :
    patchReproductionNumber P N β δ i = β i / δ i * ∑ j, β j / β i * P i j := by
  unfold patchReproductionNumber
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases (hP i j).eq_or_lt with hj | hj
  · simp [← hj]
  have he : (Pᵀ *ᵥ N) j = P i j * N i := by
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk =>
      by rw [hsolo j hj k hk, zero_mul]
  rw [he, div_self (mul_pos hj hN).ne', mul_one]

omit [DecidableEq ι] in
private theorem present_pos (hP : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∃ i, 0 < P i j)
    (hN : ∀ i, 0 < N i) (j : ι) : 0 < (Pᵀ *ᵥ N) j := by
  obtain ⟨i, hi⟩ := hcol j
  exact (Finset.sum_pos_iff_of_nonneg (fun k _ => mul_nonneg (hP k j) (hN k).le)).2
    ⟨i, Finset.mem_univ i, mul_pos hi (hN i)⟩

/-- **Irreducibility of the residence contact matrix.** For a nonnegative real residence matrix
$P$ on a finite patch set with no zero column, positive group sizes $N$ and nonnegative risks
$β$, the matrices $P\,\mathrm{diag}(β/(P^T N))P^T$ and $P\,\mathrm{diag}(β)P^T$ are irreducible
together. Irreducibility means reachability between every pair along nonzero off-diagonal
entries, allowing paths of length zero. This includes every singleton and the empty set.

Source: derived here for the residence-times model. -/
theorem residenceContact_irreducible_iff (hP : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∃ i, 0 < P i j)
    (hN : ∀ i, 0 < N i) (hβ : ∀ j, 0 ≤ β j) :
    IsSupportIrreducible (residenceContact P N β) ↔ IsSupportIrreducible (P * diagonal β * Pᵀ) := by
  have hM := present_pos hP hcol hN
  have hz (i k : ι) : residenceContact P N β i k = 0 ↔ (P * diagonal β * Pᵀ) i k = 0 := by
    rw [residenceContact, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hP i j) (div_nonneg (hβ j) (hM j).le)) (hP k j)),
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hP i j) (hβ j)) (hP k j))]
    simp [mul_eq_zero, div_eq_zero_iff, (hM _).ne']
  simp only [IsSupportIrreducible, ne_eq, hz]

/-- **Forward solutions in the residence-times SIS box.** For finitely many patches, let $P$
be a nonnegative real residence matrix with each column visited, $N$ positive group sizes,
$β$ nonnegative risks and $δ$ nonnegative removal rates. In the infection equation
$I'=(N-I)\,\odot(CI)-δ\odot I$ with residence contact matrix $C$ and componentwise products,
zero is an equilibrium. Every initial point of $[0,N]$ has a solution on $[0,∞)$, and every
solution starting there stays in the box throughout its forward interval.

Source: D. Bichara et al., arXiv:1503.08881 (2015), Section 2 (not read; unverified). -/
theorem infectionBox_invariant (hP : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∃ i, 0 < P i j)
    (hN : ∀ i, 0 < N i) (hβ : ∀ j, 0 ≤ β j) (hδ : ∀ i, 0 ≤ δ i) :
    infectedField P N β δ 0 = 0 ∧
    (∀ y ∈ Icc 0 N, ∃ x : ℝ → ι → ℝ, x 0 = y ∧
      IsIntegralCurveOn x (fun _ => infectedField P N β δ) (Ici 0)) ∧
    ∀ T : ℝ, ∀ x : ℝ → ι → ℝ, IsIntegralCurveOn x (fun _ => infectedField P N β δ) (Icc 0 T) →
      x 0 ∈ Icc 0 N → MapsTo x (Icc 0 T) (Icc 0 N) := by
  have hC (i k : ι) : 0 ≤ residenceContact P N β i k := by
    rw [residenceContact, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hP i j)
      (div_nonneg (hβ j) (present_pos hP hcol hN j).le)) (hP k j)
  have hc : ContDiff ℝ 1 (infectedField P N β δ) := by
    apply contDiff_pi.mpr
    intro i
    simp only [infectedField, mulVec, dotProduct]
    fun_prop
  have hin : ∀ y ∈ Icc 0 N, ∀ i, (y i = 0 → 0 ≤ infectedField P N β δ y i) ∧
      (y i = N i → infectedField P N β δ y i ≤ 0) := by
    intro y hy i
    constructor
    · intro hi
      simp only [infectedField, hi, sub_zero, mul_zero]
      exact mul_nonneg (hN i).le (Finset.sum_nonneg fun k _ => mul_nonneg (hC i k) (hy.1 k))
    · intro hi
      simpa [infectedField, hi] using mul_nonneg (hδ i) (hN i).le
  have h0 : 0 ≤ N := fun i => (hN i).le
  refine ⟨by ext; simp [infectedField], ?_, fun _ _ hx hx₀ =>
    mapsTo_Icc_of_inward h0 hc.locallyLipschitz hin hx hx₀⟩
  intro y hy
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc 0 N)) hc.locallyLipschitz.locallyLipschitzOn
  obtain ⟨x, hxy, -, hx⟩ := exists_forward_solution_in_Icc h0 hK hin 0 hy
  exact ⟨x, hxy, fun t ht => (hx t ht).hasDerivWithinAt⟩

end Domains.Biology.Epidemiology.ResidenceTimesSIS
