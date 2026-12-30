/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Domains.Biology.Epidemiology.SEPIAModel

/-!
# Spatial next-generation matrix of a mobility-coupled SEPIA network

Communities running the SEPIA dynamics and coupled by mobility have one generation matrix per
infectious stage, built from the population sizes, the mobility matrices of the stages and the
rates of the model. Their sum is the spatially explicit next-generation matrix, and when the
exit rates of the exposed, presymptomatic, symptomatic and asymptomatic stages are nonzero its
spectral radius is the basic reproduction number of the network.
-/

public section

open Matrix

namespace Domains.Biology.Epidemiology.SEPIASpatial

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open Domains.Biology.Epidemiology.SEPIAModel (Params)

variable {n : ℕ}

/-- **Susceptibles present at a community.** For population sizes $N_1, \dots, N_n$ and the
mobility matrix $C^S$ of susceptibles, the diagonal matrix $\Delta = \operatorname{diag}(u N C^S)$
of the page, with $u$ the row vector of ones, whose $j$-th entry $\sum_k N_k C^S_{kj}$ is the
number of susceptibles making contacts in community $j$ at the disease-free equilibrium. The
definition takes any sizes $N$ and any matrix $C^S$; the page takes positive sizes and
row-stochastic mobility matrices.

Source: as defined on the repository page [Spatial next-generation matrix of a mobility-coupled SEPIA network](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/sepia-model-with-presymptomatic-transmission/spatial-next-generation-matrix-of-a-mobility-coupled-sepia-network.md),
which credits [M. Gatto, E. Bertuzzo, L. Mari, S. Miccoli, L. Carraro, R. Casagrandi and
A. Rinaldo, *Spread and dynamics of the COVID-19 epidemic in Italy: Effects of emergency
containment measures* (Materials and Methods, "Epidemiological Model", and
Results)][gatto2020spread] (not read; unverified). -/
noncomputable def presentSusceptibles (N : Fin n → ℝ) (CS : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j => ∑ k, N k * CS k j

/-- **Value of the susceptibles present at a community.** The $j$-th diagonal entry of $\Delta$ is
$\sum_k N_k C^S_{kj}$, and its off-diagonal entries vanish.

Source: derived here. -/
theorem presentSusceptibles_apply (N : Fin n → ℝ) (CS : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    presentSusceptibles N CS i j = if i = j then ∑ k, N k * CS k j else 0 := by
  rw [presentSusceptibles, Matrix.diagonal_apply]
  split <;> simp_all

/-- **Spatial allocation of new infections.** The matrix $G = N C^S \Delta^{-1}$ of the page,
which spreads the infections caused in community $j$ over the residents of the communities,
in proportion to the susceptibles they have present at $j$. The page assumes $\Delta$
invertible, that is, every community has susceptibles present; when it is not, the matrix
inverse here is $0$ and so is $G$.

Source: as defined on the repository page [Spatial next-generation matrix of a mobility-coupled SEPIA network](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/sepia-model-with-presymptomatic-transmission/spatial-next-generation-matrix-of-a-mobility-coupled-sepia-network.md),
which credits [M. Gatto, E. Bertuzzo, L. Mari, S. Miccoli, L. Carraro, R. Casagrandi and
A. Rinaldo, *Spread and dynamics of the COVID-19 epidemic in Italy: Effects of emergency
containment measures* (Materials and Methods, "Epidemiological Model", and
Results)][gatto2020spread] (not read; unverified). -/
noncomputable def allocation (N : Fin n → ℝ) (CS : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal N * CS * (presentSusceptibles N CS)⁻¹

/-- **Entries of the spatial allocation.** When every community has susceptibles present,
$G_{ij} = N_i C^S_{ij} / \sum_k N_k C^S_{kj}$.

It follows by inverting the diagonal matrix $\Delta$ entrywise.

Source: Derived here from the repository page [Spatial next-generation matrix of a mobility-coupled SEPIA network](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/sepia-model-with-presymptomatic-transmission/spatial-next-generation-matrix-of-a-mobility-coupled-sepia-network.md),
which credits [M. Gatto, E. Bertuzzo, L. Mari, S. Miccoli, L. Carraro, R. Casagrandi and
A. Rinaldo, *Spread and dynamics of the COVID-19 epidemic in Italy: Effects of emergency
containment measures* (Materials and Methods, "Epidemiological Model", and
Results)][gatto2020spread] (not read; unverified). -/
theorem allocation_apply {N : Fin n → ℝ} {CS : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ j, 0 < ∑ k, N k * CS k j) (i j : Fin n) :
    allocation N CS i j = N i * CS i j / ∑ k, N k * CS k j := by
  have hcancel : (fun j => (∑ k, N k * CS k j) * (∑ k, N k * CS k j)⁻¹) =
      fun _ : Fin n => (1 : ℝ) := by
    funext j
    exact mul_inv_cancel₀ (hpos j).ne'
  have hinv : (Matrix.diagonal fun j => ∑ k, N k * CS k j)⁻¹ =
      Matrix.diagonal fun j => (∑ k, N k * CS k j)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, hcancel]
    exact Matrix.diagonal_one
  rw [allocation, presentSusceptibles, hinv, Matrix.mul_assoc, Matrix.diagonal_mul,
    Matrix.mul_diagonal, div_eq_mul_inv, mul_assoc]

/-- **The spatial allocation shares each community's infections among residents.** When every
community has susceptibles present, the entries of each column of $G$ sum to $1$.

Source: derived here. -/
theorem sum_allocation_column {N : Fin n → ℝ} {CS : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ j, 0 < ∑ k, N k * CS k j) (j : Fin n) :
    ∑ i, allocation N CS i j = 1 := by
  have hne : (∑ k, N k * CS k j) ≠ 0 := (hpos j).ne'
  calc ∑ i, allocation N CS i j
      = ∑ i, N i * CS i j / ∑ k, N k * CS k j := by
        exact Finset.sum_congr rfl fun i _ => allocation_apply hpos i j
    _ = (∑ i, N i * CS i j) / ∑ k, N k * CS k j := by rw [Finset.sum_div]
    _ = 1 := div_self hne

/-- **The three generation matrices of the network.** For a SEPIA parameter set $p$, population
sizes $N$ and mobility matrices $C^S, C^P, C^I, C^A$, the page's generation matrices

$$G_P = \frac{\beta_P}{\delta_P} G (C^P)^{\mathsf T}, \quad
G_I = \frac{\sigma \beta_I}{\eta + \gamma_I + \alpha_I} G (C^I)^{\mathsf T}, \quad
G_A = \frac{(1-\sigma)\beta_A}{\gamma_A} G (C^A)^{\mathsf T},$$

with $G$ the spatial allocation, as a function of the stage: a case of a stage transmits at that
stage's rate for its mean residence time, and its contacts are spread by the stage's mobility.
Here $\beta_P$, $\beta_I$ and $\beta_A$ are the transmission coefficients of the three infectious
stages, $\delta_P$ the rate of leaving the presymptomatic stage, $\sigma$ the probability of
severe symptoms, $\eta$ the isolation rate of symptomatic cases, $\gamma_I$ and $\gamma_A$ their
recovery rates and $\alpha_I$ the death rate of severely symptomatic cases, all read off the
model's parameters. The definition takes any sizes and mobility matrices; the page takes positive
sizes, row-stochastic mobility matrices and positive rates. A rate quotient with a zero
denominator reads as $0$, which zeroes that generation matrix, and a singular $\Delta$ zeroes all
three.

Source: as defined on the repository page [Spatial next-generation matrix of a mobility-coupled SEPIA network](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/sepia-model-with-presymptomatic-transmission/spatial-next-generation-matrix-of-a-mobility-coupled-sepia-network.md),
which credits [M. Gatto, E. Bertuzzo, L. Mari, S. Miccoli, L. Carraro, R. Casagrandi and
A. Rinaldo, *Spread and dynamics of the COVID-19 epidemic in Italy: Effects of emergency
containment measures* (Materials and Methods, "Epidemiological Model", and
Results)][gatto2020spread] (not read; unverified). -/
noncomputable def generation (p : Params) (N : Fin n → ℝ)
    (CS CP CI CA : Matrix (Fin n) (Fin n) ℝ) : Fin 3 → Matrix (Fin n) (Fin n) ℝ
  | 0 => (p.βP / p.δP) • (allocation N CS * CP.transpose)
  | 1 => (p.σ * p.βI / (p.η + p.γI + p.αI)) • (allocation N CS * CI.transpose)
  | 2 => ((1 - p.σ) * p.βA / p.γA) • (allocation N CS * CA.transpose)

/-- **Value of the three generation matrices.** They are the three scalar multiples of
$G (C^P)^{\mathsf T}$, $G (C^I)^{\mathsf T}$ and $G (C^A)^{\mathsf T}$ written above.

Source: derived here. -/
theorem generation_eq (p : Params) (N : Fin n → ℝ) (CS CP CI CA : Matrix (Fin n) (Fin n) ℝ) :
    generation p N CS CP CI CA 0 = (p.βP / p.δP) • (allocation N CS * CP.transpose) ∧
      generation p N CS CP CI CA 1 =
        (p.σ * p.βI / (p.η + p.γI + p.αI)) • (allocation N CS * CI.transpose) ∧
      generation p N CS CP CI CA 2 = ((1 - p.σ) * p.βA / p.γA) • (allocation N CS * CA.transpose) :=
  ⟨rfl, rfl, rfl⟩

/-- **The spatially explicit next-generation matrix.** The page's $K_L = G_P + G_I + G_A$. It
inherits the conventions of the generation matrices: a zero rate denominator drops that term, and
a singular $\Delta$ makes $K_L$ zero.

Source: as defined on the repository page [Spatial next-generation matrix of a mobility-coupled SEPIA network](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/sepia-model-with-presymptomatic-transmission/spatial-next-generation-matrix-of-a-mobility-coupled-sepia-network.md),
which credits [M. Gatto, E. Bertuzzo, L. Mari, S. Miccoli, L. Carraro, R. Casagrandi and
A. Rinaldo, *Spread and dynamics of the COVID-19 epidemic in Italy: Effects of emergency
containment measures* (Materials and Methods, "Epidemiological Model", and
Results)][gatto2020spread] (not read; unverified). -/
noncomputable def nextGeneration (p : Params) (N : Fin n → ℝ)
    (CS CP CI CA : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ s, generation p N CS CP CI CA s

/-- **The next-generation matrix is the allocation times the stage mobilities.** $K_L$ is the
spatial allocation $G$ times the sum of the three transposed mobility matrices weighted by the
stage rates:

$$K_L = G\Bigl(\frac{\beta_P}{\delta_P}(C^P)^{\mathsf T}
+ \frac{\sigma\beta_I}{\eta + \gamma_I + \alpha_I}(C^I)^{\mathsf T}
+ \frac{(1-\sigma)\beta_A}{\gamma_A}(C^A)^{\mathsf T}\Bigr).$$

Source: derived here. -/
theorem nextGeneration_eq_allocation_mul (p : Params) (N : Fin n → ℝ)
    (CS CP CI CA : Matrix (Fin n) (Fin n) ℝ) :
    nextGeneration p N CS CP CI CA =
      allocation N CS * ((p.βP / p.δP) • CP.transpose +
        (p.σ * p.βI / (p.η + p.γI + p.αI)) • CI.transpose +
        ((1 - p.σ) * p.βA / p.γA) • CA.transpose) := by
  rw [nextGeneration, Fin.sum_univ_three]
  simp only [generation, Matrix.mul_add, Matrix.mul_smul]

/-- **The transmission matrix of the network at the disease-free equilibrium.** The infected
states of the network are the exposed, presymptomatic, severely symptomatic and asymptomatic
compartments of each of the $n$ communities, in that order. New infections appear only among the
exposed, and at the disease-free equilibrium a case of an infectious stage $Y$, one of $P$, $I$
and $A$, resident in community $k$ infects residents of community $i$ at the transmission
coefficient $\beta_Y$ of that stage times $\sum_j G_{ij} C^Y_{kj}$, the contact time the case
spends in each community paired with the susceptibles of community $i$ present there, so the
exposed row of the transmission matrix is
$[0, \beta_P G (C^P)^{\mathsf T}, \beta_I G (C^I)^{\mathsf T}, \beta_A G (C^A)^{\mathsf T}]$,
whose leading zero block is the exposed column, and every other row vanishes. The
transmission matrix of the network is introduced here.

Source: as defined on the repository page [Spatial next-generation matrix of a mobility-coupled SEPIA network](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/sepia-model-with-presymptomatic-transmission/spatial-next-generation-matrix-of-a-mobility-coupled-sepia-network.md),
which credits [M. Gatto, E. Bertuzzo, L. Mari, S. Miccoli, L. Carraro, R. Casagrandi and
A. Rinaldo, *Spread and dynamics of the COVID-19 epidemic in Italy: Effects of emergency
containment measures* (Materials and Methods, "Epidemiological Model", and
Results)][gatto2020spread] (not read; unverified). -/
noncomputable def transmission (p : Params) (N : Fin n → ℝ)
    (CS CP CI CA : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Fin n))) (Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Fin n))) ℝ :=
  fromBlocks 0
    (fromCols (p.βP • (allocation N CS * CP.transpose))
      (fromCols (p.βI • (allocation N CS * CI.transpose))
        (p.βA • (allocation N CS * CA.transpose)))) 0 0

/-- **The transition matrix of the network at the disease-free equilibrium.** On the same
infected states, the transitions are those of the model within each community: the exposed leave
at the rate $\delta_E$ of leaving latency and become presymptomatic, the presymptomatic leave at
$\delta_P$ and become severely symptomatic with probability $\sigma$ and asymptomatic otherwise,
the severely symptomatic leave at $\eta + \gamma_I + \alpha_I$, the isolation, recovery and death
rates, and the asymptomatic recover at $\gamma_A$. Mobility does not enter: individuals progress
where they live. In matrix form each diagonal block is the exit rate of a stage times the
identity and each block below the diagonal is minus the rate of transfer into the later stage,
so that the matrix is block lower-triangular. The transition matrix of the network is introduced
here; its rates are those of the SEPIA compartmental model.

Source: as defined on the repository page [Spatial next-generation matrix of a mobility-coupled SEPIA network](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/sepia-model-with-presymptomatic-transmission/spatial-next-generation-matrix-of-a-mobility-coupled-sepia-network.md),
which credits [M. Gatto, E. Bertuzzo, L. Mari, S. Miccoli, L. Carraro, R. Casagrandi and
A. Rinaldo, *Spread and dynamics of the COVID-19 epidemic in Italy: Effects of emergency
containment measures* (Materials and Methods, "Epidemiological Model", and
Results)][gatto2020spread] (not read; unverified). -/
noncomputable def transition (p : Params) :
    Matrix (Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Fin n))) (Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Fin n))) ℝ :=
  fromBlocks (p.δE • 1) 0 (fromRows (-p.δE • 1) (fromRows 0 0))
    (fromBlocks (p.δP • 1) 0
      (fromRows (-(p.σ * p.δP) • 1) (-((1 - p.σ) * p.δP) • 1))
      (fromBlocks ((p.η + p.γI + p.αI) • 1) 0 0 (p.γA • 1)))

-- The inverse of the transition matrix: the mean time a case spends in each stage, and the
-- probabilities of reaching the symptomatic and asymptomatic stages.
private noncomputable def transitionInv (p : Params) :
    Matrix (Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Fin n))) (Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Fin n))) ℝ :=
  fromBlocks (p.δE⁻¹ • 1) 0
    (fromRows (p.δP⁻¹ • 1)
      (fromRows ((p.σ / (p.η + p.γI + p.αI)) • 1) (((1 - p.σ) / p.γA) • 1)))
    (fromBlocks (p.δP⁻¹ • 1) 0
      (fromRows ((p.σ / (p.η + p.γI + p.αI)) • 1) (((1 - p.σ) / p.γA) • 1))
      (fromBlocks ((p.η + p.γI + p.αI)⁻¹ • 1) 0 0 (p.γA⁻¹ • 1)))

-- The stage block of the transition matrix: presymptomatic, symptomatic and asymptomatic.
private noncomputable def stageTransition (p : Params) :
    Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ :=
  fromBlocks (p.δP • 1) 0 (fromRows (-(p.σ * p.δP) • 1) (-((1 - p.σ) * p.δP) • 1))
    (fromBlocks ((p.η + p.γI + p.αI) • 1) 0 0 (p.γA • 1))

-- Its inverse: the mean durations of the stages and the branch probabilities.
private noncomputable def stageTransitionInv (p : Params) :
    Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ :=
  fromBlocks (p.δP⁻¹ • 1) 0
    (fromRows ((p.σ / (p.η + p.γI + p.αI)) • 1) (((1 - p.σ) / p.γA) • 1))
    (fromBlocks ((p.η + p.γI + p.αI)⁻¹ • 1) 0 0 (p.γA⁻¹ • 1))

private theorem stageTransition_mul_inv (p : Params) (hδP : p.δP ≠ 0)
    (hI : p.η + p.γI + p.αI ≠ 0) (hγA : p.γA ≠ 0) :
    stageTransition (n := n) p * stageTransitionInv p = 1 := by
  ext (i | i | i) (j | j | j) <;>
    simp [stageTransition, stageTransitionInv, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, mul_comm] <;>
    field_simp <;>
    ring

private theorem transition_mul_transitionInv (p : Params) (hδE : p.δE ≠ 0) (hδP : p.δP ≠ 0)
    (hI : p.η + p.γI + p.αI ≠ 0) (hγA : p.γA ≠ 0) :
    transition (n := n) p * transitionInv p = 1 := by
  have hcol : (fromRows (-p.δE • (1 : Matrix (Fin n) (Fin n) ℝ)) (fromRows 0 0)) *
        (p.δE⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) +
      stageTransition p *
        fromRows (p.δP⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
          (fromRows ((p.σ / (p.η + p.γI + p.αI)) • 1) (((1 - p.σ) / p.γA) • 1)) = 0 := by
    ext (i | i | i) j <;>
      simp [stageTransition, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, mul_comm] <;>
      field_simp <;>
      ring
  have hE : (p.δE • (1 : Matrix (Fin n) (Fin n) ℝ)) * (p.δE⁻¹ • 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hδE, one_smul]
  have hstage : (fromBlocks (p.δP • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fromRows (-(p.σ * p.δP) • 1) (-((1 - p.σ) * p.δP) • 1))
      (fromBlocks ((p.η + p.γI + p.αI) • 1) 0 0 (p.γA • 1))) = stageTransition p := rfl
  have hstageInv : (fromBlocks (p.δP⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fromRows ((p.σ / (p.η + p.γI + p.αI)) • 1) (((1 - p.σ) / p.γA) • 1))
      (fromBlocks ((p.η + p.γI + p.αI)⁻¹ • 1) 0 0 (p.γA⁻¹ • 1))) = stageTransitionInv p := rfl
  rw [transition, transitionInv, fromBlocks_multiply, hstage, hstageInv, hE, hcol,
    stageTransition_mul_inv p hδP hI hγA, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  simp [← fromBlocks_one]

private theorem transmission_mul_transitionInv (p : Params) (N : Fin n → ℝ)
    (CS CP CI CA : Matrix (Fin n) (Fin n) ℝ) :
    transmission p N CS CP CI CA * transitionInv p =
      fromBlocks (nextGeneration p N CS CP CI CA)
        (fromCols (p.βP • (allocation N CS * CP.transpose))
          (fromCols (p.βI • (allocation N CS * CI.transpose))
            (p.βA • (allocation N CS * CA.transpose))) *
          fromBlocks (p.δP⁻¹ • 1) 0
            (fromRows ((p.σ / (p.η + p.γI + p.αI)) • 1) (((1 - p.σ) / p.γA) • 1))
            (fromBlocks ((p.η + p.γI + p.αI)⁻¹ • 1) 0 0 (p.γA⁻¹ • 1))) 0 0 := by
  rw [transmission, transitionInv, fromBlocks_multiply]
  congr 1
  · rw [Matrix.zero_mul, zero_add, fromCols_mul_fromRows, fromCols_mul_fromRows]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [nextGeneration, Fin.sum_univ_three]
    simp only [generation]
    rw [show p.δP⁻¹ * p.βP = p.βP / p.δP by rw [div_eq_mul_inv]; ring,
      show p.σ / (p.η + p.γI + p.αI) * p.βI = p.σ * p.βI / (p.η + p.γI + p.αI) by ring,
      show (1 - p.σ) / p.γA * p.βA = (1 - p.σ) * p.βA / p.γA by ring]
    exact (add_assoc _ _ _).symm
  · simp
  · simp
  · simp

-- The spectral radius of a matrix whose only nonzero rows are the first block.
private theorem spectralRadius_fromBlocks_zero (K : Matrix (Fin n) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin n ⊕ (Fin n ⊕ Fin n)) ℂ) :
    spectralRadius ℂ (fromBlocks K R (0 : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n) ℂ)
      (0 : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n ⊕ (Fin n ⊕ Fin n)) ℂ)) =
      spectralRadius ℂ K := by
  have hspec : spectrum ℂ (fromBlocks K R (0 : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n) ℂ)
      (0 : Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n ⊕ (Fin n ⊕ Fin n)) ℂ)) ∪ {0} =
      spectrum ℂ K ∪ {0} := by
    ext r
    simp only [Set.mem_union, Set.mem_singleton_iff, Matrix.mem_spectrum_iff_isRoot_charpoly,
      Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, Polynomial.IsRoot.def,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero]
    constructor
    · rintro (⟨h | h⟩ | h)
      · exact Or.inl h
      · exact Or.inr (pow_eq_zero_iff'.mp h).1
      · exact Or.inr h
    · rintro (h | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
  simp only [spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec]

/-- **The basic reproduction number of the network is the spectral radius of its spatial
next-generation matrix.** Take $n$ communities with population sizes $N$, mobility matrices
$C^S$, $C^P$, $C^I$, $C^A$ and the parameters of the SEPIA model. Let $F$ be the transmission
matrix of the network and $V$ its transition matrix, both at the disease-free equilibrium, and
suppose the rate of leaving latency, the rate of leaving the presymptomatic stage, the rate
$\eta + \gamma_I + \alpha_I$ of leaving the severely symptomatic stage and the recovery rate of
the asymptomatic stage are nonzero. Then the basic reproduction number of the next-generation
construction, the spectral radius of $F V^{-1}$, is the spectral radius of
$K_L = G_P + G_I + G_A$: the page's $R_0 = \rho(K_L)$.

Source: Derived here from the repository page [Spatial next-generation matrix of a mobility-coupled SEPIA network](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/sepia-model-with-presymptomatic-transmission/spatial-next-generation-matrix-of-a-mobility-coupled-sepia-network.md),
which credits [M. Gatto, E. Bertuzzo, L. Mari, S. Miccoli, L. Carraro, R. Casagrandi and
A. Rinaldo, *Spread and dynamics of the COVID-19 epidemic in Italy: Effects of emergency
containment measures* (Materials and Methods, "Epidemiological Model", and
Results)][gatto2020spread] (not read; unverified). -/
theorem r0_transmission_transition (p : Params) (N : Fin n → ℝ)
    (CS CP CI CA : Matrix (Fin n) (Fin n) ℝ) (hδE : p.δE ≠ 0) (hδP : p.δP ≠ 0)
    (hI : p.η + p.γI + p.αI ≠ 0) (hγA : p.γA ≠ 0) :
    R0 (transmission p N CS CP CI CA) (transition p) =
      (spectralRadius ℂ
        ((nextGeneration p N CS CP CI CA).map (algebraMap ℝ ℂ))).toReal := by
  have hinv : (transition (n := n) p)⁻¹ = transitionInv p :=
    Matrix.inv_eq_right_inv (transition_mul_transitionInv p hδE hδP hI hγA)
  rw [MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0, hinv,
    transmission_mul_transitionInv, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_zero _ (map_zero _), spectralRadius_fromBlocks_zero]

end Domains.Biology.Epidemiology.SEPIASpatial
