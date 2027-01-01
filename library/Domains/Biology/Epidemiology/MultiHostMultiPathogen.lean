/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LocalExponentialStability
import MathlibExt.Analysis.ODE.LinearizedInstability
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.LinearAlgebra.Matrix.MetzlerGershgorin
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A multi-host, multi-pathogen transmission model

`Domains.Biology.Epidemiology.MultiHostMultiPathogen.Parameters` bundles the rates of a model of
`P` host species and `V` pathogens with susceptible, latent, infectious and recovered hosts, and
`Domains.Biology.Epidemiology.MultiHostMultiPathogen.field` is its vector field, on states indexed
by the infected compartments (stage, species, pathogen) followed by the susceptible and recovered
compartments (class, species). `diseaseFreeEquilibrium` is the disease-free equilibrium,
`newInfections` and `transitions` are the next-generation matrices of each pathogen and
`pathogenR0` is the reproduction number of each pathogen.

## Main results

* `threshold_at_diseaseFreeEquilibrium`: the disease-free equilibrium is an equilibrium; the
  block-diagonal new-infection matrix is nonnegative, the block-diagonal transition matrix is a
  nonsingular M-matrix, and the basic reproduction number `R₀` of the system is the supremum of
  the pathogen reproduction numbers; the Jacobian matrix at the disease-free equilibrium is block
  lower triangular with a Hurwitz lower-right block; if `R₀ < 1`, every state near the
  disease-free equilibrium starts a forward solution and the equilibrium is locally exponentially
  stable; if `R₀ > 1`, its Jacobian matrix has an eigenvalue with positive real part and solutions
  starting arbitrarily close to it reach a fixed distance from it.
-/

-- Main's `Domains.Biology.Epidemiology.MultiHostMultiStageMultiVector` is a host–vector model
-- (hosts infected only by vectors and vectors only by hosts), a different system, so nothing
-- there is reused here.

public section

namespace Domains.Biology.Epidemiology.MultiHostMultiPathogen

open Matrix
open MathlibExt.Analysis.ODE (IsForwardSolution IsLocallyExponentiallyStable)
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0 isHurwitz_sub_iff_R0_lt_one
  isHurwitz_fromBlocks_zero₁₂_iff globalSolution_decay_of_R0_lt_one
  exists_re_pos_jacobian_of_one_lt_R0)

/-- **Parameters of the multi-host, multi-pathogen transmission model.** For numbers $P$ of host
species and $V$ of pathogens, the birth rates $b_p > 0$ and per-capita death rates $d_p > 0$ of
the species $p$, the cross-species transmission rates $\beta_{pqv} \ge 0$ at which infectious
hosts of species $q$ infect susceptible hosts of species $p$ with pathogen $v$, the latency exit
rates $\varepsilon_{pv} > 0$ and the recovery rates $\gamma_{pv} \ge 0$. Bundling these rates and
their signs into one type is introduced here.

Source: as defined on the repository page
[Outbreak probability for multiple pathogens across host species](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/epidemics-on-random-graphs/stochastic-and-network-epidemics/multi-host-multi-pathogen-transmission/outbreak-probability-for-multiple-pathogens-across-host-species.md),
which credits C. Djuikem and J. Arino, *Transmission of Multiple Pathogens Across Species*,
Bulletin of Mathematical Biology 87 (2025), 87, with locators from its [preprint version,
arXiv:2405.20264 (2024) (multi-species model)][djuikem2024transmission] (not read; unverified). -/
structure Parameters (P V : ℕ) where
  b : Fin P → ℝ
  d : Fin P → ℝ
  β : Fin P → Fin P → Fin V → ℝ
  ε : Fin P → Fin V → ℝ
  γ : Fin P → Fin V → ℝ
  b_pos : ∀ p, 0 < b p
  d_pos : ∀ p, 0 < d p
  β_nonneg : ∀ p q v, 0 ≤ β p q v
  ε_pos : ∀ p v, 0 < ε p v
  γ_nonneg : ∀ p v, 0 ≤ γ p v

-- The fields are introduced by the docstring of `Parameters`.
attribute [nolint docBlame] Parameters.b Parameters.d Parameters.β Parameters.ε Parameters.γ
  Parameters.b_pos Parameters.d_pos Parameters.β_nonneg Parameters.ε_pos Parameters.γ_nonneg

variable {P V : ℕ} (p : Parameters P V)

/-- **Vector field of the multi-host, multi-pathogen transmission model.** For the rates of the
model (birth and death rates $b_p, d_p$, transmission rates $\beta_{pqv}$, latency exit rates
$\varepsilon_{pv}$ and recovery rates $\gamma_{pv}$), let $S_p$, $L_{pv}$, $I_{pv}$ and $R_p$ be
the numbers of susceptible hosts of species $p$, of latent and infectious hosts of species $p$
carrying pathogen $v$, and of recovered hosts of species $p$. The model is the system

$$
\begin{aligned}
\dot S_p &= b_p - \Bigl(\sum_{q} \sum_{v} \beta_{pqv} I_{qv} + d_p\Bigr) S_p, &
\dot L_{pv} &= \sum_{q} \beta_{pqv} I_{qv} S_p - (\varepsilon_{pv} + d_p) L_{pv}, \\
\dot I_{pv} &= \varepsilon_{pv} L_{pv} - (\gamma_{pv} + d_p) I_{pv}, &
\dot R_p &= \sum_{v} \gamma_{pv} I_{pv} - d_p R_p.
\end{aligned}
$$

This is its right-hand side, on states written as vectors indexed by the infected compartments
$(L_{pv}, I_{pv})$, labelled by the stage ($0$ for latent, $1$ for infectious), the species and
the pathogen, followed by the other compartments $(S_p, R_p)$, labelled by $0$ for susceptible and
$1$ for recovered and by the species, with the same formulas at every vector. Writing the state
this way is introduced here.

Source: as defined on the repository page
[Outbreak probability for multiple pathogens across host species](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/epidemics-on-random-graphs/stochastic-and-network-epidemics/multi-host-multi-pathogen-transmission/outbreak-probability-for-multiple-pathogens-across-host-species.md),
which credits C. Djuikem and J. Arino, *Transmission of Multiple Pathogens Across Species*,
Bulletin of Mathematical Biology 87 (2025), 87, with locators from its [preprint version,
arXiv:2405.20264 (2024) (multi-species model)][djuikem2024transmission] (not read; unverified). -/
noncomputable def field (x : ((Fin 2 × Fin P) × Fin V) ⊕ (Fin 2 × Fin P) → ℝ) :
    ((Fin 2 × Fin P) × Fin V) ⊕ (Fin 2 × Fin P) → ℝ :=
  Sum.elim
    (fun i => ![(∑ q, p.β i.1.2 q i.2 * x (.inl ((1, q), i.2))) * x (.inr (0, i.1.2)) -
        (p.ε i.1.2 i.2 + p.d i.1.2) * x (.inl ((0, i.1.2), i.2)),
      p.ε i.1.2 i.2 * x (.inl ((0, i.1.2), i.2)) -
        (p.γ i.1.2 i.2 + p.d i.1.2) * x (.inl ((1, i.1.2), i.2))] i.1.1)
    (fun j => ![p.b j.2 -
        (∑ q, ∑ v, p.β j.2 q v * x (.inl ((1, q), v)) + p.d j.2) * x (.inr (0, j.2)),
      ∑ v, p.γ j.2 v * x (.inl ((1, j.2), v)) - p.d j.2 * x (.inr (1, j.2))] j.1)

variable (x : ((Fin 2 × Fin P) × Fin V) ⊕ (Fin 2 × Fin P) → ℝ)

theorem field_latent (r : Fin P) (v : Fin V) :
    field p x (.inl ((0, r), v)) =
      (∑ q, p.β r q v * x (.inl ((1, q), v))) * x (.inr (0, r)) -
        (p.ε r v + p.d r) * x (.inl ((0, r), v)) := by
  rw [field, Sum.elim_inl]; rfl

theorem field_infectious (r : Fin P) (v : Fin V) :
    field p x (.inl ((1, r), v)) =
      p.ε r v * x (.inl ((0, r), v)) - (p.γ r v + p.d r) * x (.inl ((1, r), v)) := by
  rw [field, Sum.elim_inl]; rfl

theorem field_susceptible (r : Fin P) :
    field p x (.inr (0, r)) =
      p.b r - (∑ q, ∑ v, p.β r q v * x (.inl ((1, q), v)) + p.d r) * x (.inr (0, r)) := by
  rw [field, Sum.elim_inr]; rfl

theorem field_recovered (r : Fin P) :
    field p x (.inr (1, r)) =
      ∑ v, p.γ r v * x (.inl ((1, r), v)) - p.d r * x (.inr (1, r)) := by
  rw [field, Sum.elim_inr]; rfl

/-- **Disease-free equilibrium of the multi-host, multi-pathogen transmission model.** For the
birth and death rates $b_p, d_p$ of the species, this is the state with no latent, infectious or
recovered hosts and $S_p^0 = b_p / d_p$ susceptible hosts of each species $p$.

Source: as defined on the repository page
[Outbreak probability for multiple pathogens across host species](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/epidemics-on-random-graphs/stochastic-and-network-epidemics/multi-host-multi-pathogen-transmission/outbreak-probability-for-multiple-pathogens-across-host-species.md),
which credits C. Djuikem and J. Arino, *Transmission of Multiple Pathogens Across Species*,
Bulletin of Mathematical Biology 87 (2025), 87, with locators from its [preprint version,
arXiv:2405.20264 (2024) (multi-species model)][djuikem2024transmission] (not read; unverified). -/
noncomputable def diseaseFreeEquilibrium : ((Fin 2 × Fin P) × Fin V) ⊕ (Fin 2 × Fin P) → ℝ :=
  Sum.elim 0 fun j => ![p.b j.2 / p.d j.2, 0] j.1

theorem diseaseFreeEquilibrium_inl (i : (Fin 2 × Fin P) × Fin V) :
    diseaseFreeEquilibrium p (.inl i) = 0 := by
  rw [diseaseFreeEquilibrium, Sum.elim_inl, Pi.zero_apply]

theorem diseaseFreeEquilibrium_susceptible (r : Fin P) :
    diseaseFreeEquilibrium p (.inr (0, r)) = p.b r / p.d r := by
  rw [diseaseFreeEquilibrium, Sum.elim_inr]; rfl

theorem diseaseFreeEquilibrium_recovered (r : Fin P) :
    diseaseFreeEquilibrium p (.inr (1, r)) = 0 := by
  rw [diseaseFreeEquilibrium, Sum.elim_inr]; rfl

/-! ### The next-generation matrix at the disease-free equilibrium -/

/-- **New-infection matrix of a pathogen in the multi-host, multi-pathogen transmission model.**
For a pathogen $v$, the transmission rates $\beta_{pqv}$ and the susceptible numbers
$S_p^0 = b_p / d_p$ of the disease-free equilibrium, this is the matrix $F_v$ of new infections
in the compartments $(L_{pv}, I_{pv})$ of pathogen $v$, labelled by the stage ($0$ for latent,
$1$ for infectious) and the species: its only nonzero entries are $\beta_{pqv} S_p^0$, in the
row of $L_{pv}$ and the column of $I_{qv}$. Labelling the compartments this way is introduced
here.

Source: as defined on the repository page
[Outbreak probability for multiple pathogens across host species](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/epidemics-on-random-graphs/stochastic-and-network-epidemics/multi-host-multi-pathogen-transmission/outbreak-probability-for-multiple-pathogens-across-host-species.md),
which credits C. Djuikem and J. Arino, *Transmission of Multiple Pathogens Across Species*,
Bulletin of Mathematical Biology 87 (2025), 87, with locators from its [preprint version,
arXiv:2405.20264 (2024) (multi-species model)][djuikem2024transmission] (not read; unverified). -/
noncomputable def newInfections (v : Fin V) : Matrix (Fin 2 × Fin P) (Fin 2 × Fin P) ℝ :=
  Matrix.of fun i j => if i.1 = 0 ∧ j.1 = 1 then p.β i.2 j.2 v * (p.b i.2 / p.d i.2) else 0

/-- **Transition matrix of a pathogen in the multi-host, multi-pathogen transmission model.**
For a pathogen $v$, the death rates $d_p$, the latency exit rates $\varepsilon_{pv}$ and the
recovery rates $\gamma_{pv}$, this is the matrix $V_v$ of transitions out of and between the
compartments $(L_{pv}, I_{pv})$ of pathogen $v$, labelled by the stage ($0$ for latent, $1$ for
infectious) and the species: for each species $p$ it has the block
$\begin{pmatrix} \varepsilon_{pv} + d_p & 0 \\ -\varepsilon_{pv} & \gamma_{pv} + d_p \end{pmatrix}$
on the compartments $(L_{pv}, I_{pv})$, and its other entries are $0$. Labelling the compartments
this way is introduced here.

Source: as defined on the repository page
[Outbreak probability for multiple pathogens across host species](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/epidemics-on-random-graphs/stochastic-and-network-epidemics/multi-host-multi-pathogen-transmission/outbreak-probability-for-multiple-pathogens-across-host-species.md),
which credits C. Djuikem and J. Arino, *Transmission of Multiple Pathogens Across Species*,
Bulletin of Mathematical Biology 87 (2025), 87, with locators from its [preprint version,
arXiv:2405.20264 (2024) (multi-species model)][djuikem2024transmission] (not read; unverified). -/
noncomputable def transitions (v : Fin V) : Matrix (Fin 2 × Fin P) (Fin 2 × Fin P) ℝ :=
  Matrix.of fun i j =>
    if i.2 = j.2 then !![p.ε i.2 v + p.d i.2, 0; -p.ε i.2 v, p.γ i.2 v + p.d i.2] i.1 j.1 else 0

/-- **Reproduction number of a pathogen in the multi-host, multi-pathogen transmission model.**
For a pathogen $v$, this is $\mathcal R_{0v} = \rho(F_v V_v^{-1})$, the spectral radius of the
product of the new-infection matrix $F_v$ and the inverse of the transition matrix $V_v$ of
pathogen $v$.

Source: as defined on the repository page
[Outbreak probability for multiple pathogens across host species](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/epidemics-on-random-graphs/stochastic-and-network-epidemics/multi-host-multi-pathogen-transmission/outbreak-probability-for-multiple-pathogens-across-host-species.md),
which credits C. Djuikem and J. Arino, *Transmission of Multiple Pathogens Across Species*,
Bulletin of Mathematical Biology 87 (2025), 87, with locators from its [preprint version,
arXiv:2405.20264 (2024) (multi-species model)][djuikem2024transmission] (not read; unverified). -/
noncomputable def pathogenR0 (v : Fin V) : ℝ :=
  R0 (newInfections p v) (transitions p v)

theorem newInfections_apply (v : Fin V) (i j : Fin 2 × Fin P) :
    newInfections p v i j =
      if i.1 = 0 ∧ j.1 = 1 then p.β i.2 j.2 v * (p.b i.2 / p.d i.2) else 0 := by
  rw [newInfections, of_apply]

theorem transitions_apply (v : Fin V) (i j : Fin 2 × Fin P) :
    transitions p v i j =
      if i.2 = j.2 then !![p.ε i.2 v + p.d i.2, 0; -p.ε i.2 v, p.γ i.2 v + p.d i.2] i.1 j.1
      else 0 := by
  rw [transitions, of_apply]

theorem pathogenR0_eq (v : Fin V) : pathogenR0 p v = R0 (newInfections p v) (transitions p v) := by
  rw [pathogenR0]

theorem newInfections_nonneg (v : Fin V) (i j : Fin 2 × Fin P) : 0 ≤ newInfections p v i j := by
  rw [newInfections_apply]
  split_ifs
  · exact mul_nonneg (p.β_nonneg _ _ _) (div_pos (p.b_pos _) (p.d_pos _)).le
  · exact le_rfl

theorem transitions_isNonsingularMMatrix (v : Fin V) : (transitions p v).IsNonsingularMMatrix := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · obtain ⟨s, r⟩ := i
    obtain ⟨t, q⟩ := j
    rw [transitions_apply]
    split_ifs with hrq
    · have hst : s ≠ t := fun hst => hij (by simp_all)
      have := (p.ε_pos r v).le
      fin_cases s <;> fin_cases t <;> simp_all
    · exact le_rfl
  · refine isHurwitz_of_sum_col_neg (fun i j hij => ?_) (fun j => ?_)
    · obtain ⟨s, r⟩ := i
      obtain ⟨t, q⟩ := j
      rw [Matrix.neg_apply, transitions_apply]
      split_ifs with hrq
      · have hst : s ≠ t := fun hst => hij (by simp_all)
        have := (p.ε_pos r v).le
        fin_cases s <;> fin_cases t <;> simp_all
      · simp
    · obtain ⟨t, q⟩ := j
      have hd := p.d_pos q
      have hγ := p.γ_nonneg q v
      simp_rw [Matrix.neg_apply, transitions_apply]
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases t <;> simp [Finset.sum_ite_eq'] <;> linarith

theorem blockDiagonal_newInfections_nonneg (i j : (Fin 2 × Fin P) × Fin V) :
    0 ≤ blockDiagonal (newInfections p) i j := by
  rw [blockDiagonal_apply]
  split_ifs with h
  · rw [newInfections_apply]
    split_ifs
    · exact mul_nonneg (p.β_nonneg _ _ _) (div_pos (p.b_pos _) (p.d_pos _)).le
    · exact le_rfl
  · exact le_rfl

theorem blockDiagonal_transitions_isNonsingularMMatrix :
    (blockDiagonal (transitions p)).IsNonsingularMMatrix := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · obtain ⟨⟨s, r⟩, v⟩ := i
    obtain ⟨⟨t, q⟩, w⟩ := j
    rw [blockDiagonal_apply]
    split_ifs with h
    · rw [transitions_apply]
      split_ifs with hrq
      · have hst : s ≠ t := fun hst => hij (by simp_all)
        have := (p.ε_pos r v).le
        fin_cases s <;> fin_cases t <;> simp_all
      · exact le_rfl
    · exact le_rfl
  · refine isHurwitz_of_sum_col_neg (fun i j hij => ?_) (fun j => ?_)
    · obtain ⟨⟨s, r⟩, v⟩ := i
      obtain ⟨⟨t, q⟩, w⟩ := j
      rw [Matrix.neg_apply, blockDiagonal_apply]
      split_ifs with h
      · rw [transitions_apply]
        split_ifs with hrq
        · have hst : s ≠ t := fun hst => hij (by simp_all)
          have := (p.ε_pos r v).le
          fin_cases s <;> fin_cases t <;> simp_all
        · simp
      · simp
    · obtain ⟨⟨t, q⟩, w⟩ := j
      have hd := p.d_pos q
      have hγ := p.γ_nonneg q w
      simp_rw [Matrix.neg_apply, blockDiagonal_apply, transitions_apply]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases t <;> simp [Finset.sum_ite_eq'] <;> linarith

-- The inverse of a block-diagonal matrix of invertible blocks is block diagonal, and the
-- characteristic polynomial of a block-diagonal matrix is the product of those of its blocks, so
-- the eigenvalues of a block-diagonal matrix are those of its blocks.
private theorem charpoly_blockDiagonal {m o R : Type*} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] [CommRing R] (K : o → Matrix m m R) :
    (blockDiagonal K).charpoly = ∏ v, (K v).charpoly := by
  have h : (blockDiagonal K).charmatrix = blockDiagonal fun v => (K v).charmatrix := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    by_cases hk : k = k'
    · subst hk
      by_cases hij : i = j
      · subst hij; simp [blockDiagonal_apply_eq]
      · simp [blockDiagonal_apply_eq, hij]
    · simp [blockDiagonal_apply_ne _ _ _ hk, hk]
  rw [charpoly, h, det_blockDiagonal]
  rfl

-- Main computes `R₀` in closed form only for scalar matrices (`R0_smul_one`); a block-diagonal
-- next-generation matrix has the largest `R₀` of its blocks.
private theorem R0_blockDiagonal {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] (F W : o → Matrix m m ℝ) (hW : ∀ v, IsUnit (W v).det) :
    R0 (blockDiagonal F) (blockDiagonal W) = ⨆ v, R0 (F v) (W v) := by
  have hinv : (blockDiagonal W)⁻¹ = blockDiagonal fun v => (W v)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [← blockDiagonal_mul]
    simp_rw [mul_nonsing_inv _ (hW _)]
    exact blockDiagonal_one
  have hspec : ∀ K : o → Matrix m m ℂ,
      spectrum ℂ (blockDiagonal K) = ⋃ v, spectrum ℂ (K v) := fun K => by
    ext μ
    simp only [Set.mem_iUnion, mem_spectrum_iff_isRoot_charpoly, charpoly_blockDiagonal,
      Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  have hne : ∀ M : Matrix m m ℂ, spectralRadius ℂ M ≠ ⊤ := by
    intro M
    let _ : NormedRing (Matrix m m ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix m m ℂ) := Matrix.linftyOpNormedAlgebra
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm M)
  simp only [R0]
  rw [hinv, ← blockDiagonal_mul, blockDiagonal_map _ _ (map_zero _),
    spectralRadius_eq_of_unital, hspec, iSup_iUnion, ← ENNReal.toReal_iSup]
  · exact congrArg _ (iSup_congr fun v => (spectralRadius_eq_of_unital _).symm)
  · exact fun v => hne _

theorem transitions_isUnit_det (v : Fin V) : IsUnit (transitions p v).det := by
  have h := ((isUnit_iff_isUnit_det _).1
    (blockDiagonal_transitions_isNonsingularMMatrix p).isUnit).ne_zero
  rw [det_blockDiagonal, Finset.prod_ne_zero_iff] at h
  exact (h v (Finset.mem_univ v)).isUnit

theorem R0_blockDiagonal_eq_iSup :
    R0 (blockDiagonal (newInfections p)) (blockDiagonal (transitions p)) =
      ⨆ v, pathogenR0 p v :=
  R0_blockDiagonal _ _ (transitions_isUnit_det p)

/-! ### The Jacobian matrix at the disease-free equilibrium -/

-- The lower blocks of the Jacobian matrix at the disease-free equilibrium: the susceptible and
-- recovered rows against the infected columns, and against themselves.
private noncomputable def jacC : Matrix (Fin 2 × Fin P) ((Fin 2 × Fin P) × Fin V) ℝ :=
  Matrix.of fun j i =>
    if i.1.1 = 1 then
      (if j.1 = 0 then -(p.β j.2 i.1.2 i.2 * (p.b j.2 / p.d j.2))
        else if i.1.2 = j.2 then p.γ j.2 i.2 else 0)
    else 0

private noncomputable def jacD : Matrix (Fin 2 × Fin P) (Fin 2 × Fin P) ℝ :=
  diagonal fun j => -p.d j.2

private theorem hasFDerivAt_field_diseaseFree :
    HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (toLin' (fromBlocks
      (blockDiagonal (newInfections p) - blockDiagonal (transitions p)) 0 (jacC p) (jacD p))))
      (diseaseFreeEquilibrium p) := by
  set x₀ := diseaseFreeEquilibrium p with hx₀
  have e := fun i => hasFDerivAt_apply (𝕜 := ℝ) i x₀
  rw [hasFDerivAt_pi']
  rintro (⟨⟨s, r⟩, v⟩ | ⟨s, r⟩) <;> fin_cases s
  · have hd := HasFDerivAt.sub (HasFDerivAt.mul (HasFDerivAt.fun_sum (u := Finset.univ)
      fun q _ => HasFDerivAt.const_mul (e (.inl ((1, q), v))) (p.β r q v)) (e (.inr (0, r))))
      (HasFDerivAt.const_mul (e (.inl ((0, r), v))) (p.ε r v + p.d r))
    convert hd using 1
    · funext y; simp [field_latent]
    · ext w
      simp [hx₀, diseaseFreeEquilibrium_inl, diseaseFreeEquilibrium_susceptible,
        fromBlocks_mulVec, Matrix.toLin'_apply, mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, blockDiagonal_apply, newInfections_apply, transitions_apply]
      simp only [Finset.mul_sum, mul_comm, mul_left_comm]
      ring
  · have hd := HasFDerivAt.sub (HasFDerivAt.const_mul (e (.inl ((0, r), v))) (p.ε r v))
      (HasFDerivAt.const_mul (e (.inl ((1, r), v))) (p.γ r v + p.d r))
    convert hd using 1
    · funext y; simp [field_infectious]
    · ext w
      simp [fromBlocks_mulVec, Matrix.toLin'_apply, mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, blockDiagonal_apply, newInfections_apply, transitions_apply]
      ring
  · have hd := HasFDerivAt.const_sub (HasFDerivAt.mul (HasFDerivAt.add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun q _ => HasFDerivAt.fun_sum (u := Finset.univ)
        fun w _ => HasFDerivAt.const_mul (e (.inl ((1, q), w))) (p.β r q w))
      (hasFDerivAt_const (p.d r) x₀)) (e (.inr (0, r)))) (p.b r)
    convert hd using 1
    · funext y; simp [field_susceptible]
    · ext w
      simp [hx₀, diseaseFreeEquilibrium_inl, diseaseFreeEquilibrium_susceptible,
        fromBlocks_mulVec, Matrix.toLin'_apply, mulVec, dotProduct, Fintype.sum_prod_type, jacC,
        jacD, diagonal_apply]
      simp only [Finset.mul_sum, mul_comm, mul_left_comm]
  · have hd := HasFDerivAt.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun w _ =>
      HasFDerivAt.const_mul (e (.inl ((1, r), w))) (p.γ r w))
      (HasFDerivAt.const_mul (e (.inr (1, r))) (p.d r))
    convert hd using 1
    · funext y; simp [field_recovered]
    · ext w
      simp [fromBlocks_mulVec, Matrix.toLin'_apply, mulVec, dotProduct, Fintype.sum_prod_type,
        jacC, jacD, diagonal_apply]
      ring

theorem field_diseaseFreeEquilibrium : field p (diseaseFreeEquilibrium p) = 0 := by
  funext i
  rcases i with ⟨⟨s, r⟩, v⟩ | ⟨s, r⟩ <;> fin_cases s
  · simp [field_latent, diseaseFreeEquilibrium_inl]
  · simp [field_infectious, diseaseFreeEquilibrium_inl]
  · have := (p.d_pos r).ne'
    simp only [Fin.zero_eta, field_susceptible, diseaseFreeEquilibrium_inl,
      diseaseFreeEquilibrium_susceptible, mul_zero, Finset.sum_const_zero, zero_add,
      Pi.zero_apply]
    field_simp
    ring
  · simp [field_recovered, diseaseFreeEquilibrium_inl, diseaseFreeEquilibrium_recovered]

private theorem contDiff_field : ContDiff ℝ 1 (field p) := by
  rw [contDiff_pi]
  rintro (⟨⟨s, r⟩, v⟩ | ⟨s, r⟩) <;> fin_cases s
  · simp only [Fin.zero_eta, field_latent]; fun_prop
  · simp only [Fin.mk_one, field_infectious]; fun_prop
  · simp only [Fin.zero_eta, field_susceptible]; fun_prop
  · simp only [Fin.mk_one, field_recovered]; fun_prop

private theorem jacD_isHurwitz : (jacD (V := V) p).IsHurwitz := by
  refine isHurwitz_of_sum_row_neg (fun i j hij => by simp [jacD, hij]) (fun i => ?_)
  simp [jacD, diagonal_apply, p.d_pos]

/-- **Threshold behaviour at the disease-free equilibrium of the multi-host, multi-pathogen model.**
For the rates of the multi-host, multi-pathogen transmission model, let $x^0$ be the
disease-free equilibrium, $F_v$ and $V_v$ the new-infection and transition matrices of pathogen
$v$, $F$ and $V$ the block-diagonal matrices with blocks $F_v$ and $V_v$ (the next-generation
matrices of all the infected compartments), $\mathcal R_{0v} = \rho(F_v V_v^{-1})$ the
reproduction number of pathogen $v$ and $\mathcal R_0 = \rho(F V^{-1})$ the basic reproduction
number of the system. Then:

* $x^0$ is an equilibrium;
* $F$ is entrywise nonnegative, $V$ is a nonsingular M-matrix, and
  $\mathcal R_0 = \max_v \mathcal R_{0v}$, read as the supremum over the pathogens, which is $0$
  when there are none;
* the Jacobian matrix of the vector field at $x^0$ is
  $\begin{pmatrix} F - V & 0 \\ C & D \end{pmatrix}$ for some matrices $C$ and $D$ with $D$ Hurwitz;
* if $\mathcal R_0 < 1$, then every state near $x^0$ starts a solution on $[0, \infty)$, and $x^0$
  is locally exponentially stable: there are $r, K, \alpha > 0$ such that every solution $x$ on
  $[0, \infty)$ with $\lVert x(0) - x^0 \rVert < r$ satisfies
  $\lVert x(t) - x^0 \rVert \le K e^{-\alpha t} \lVert x(0) - x^0 \rVert$ for $t \ge 0$;
* if $\mathcal R_0 > 1$, then the Jacobian matrix at $x^0$ has an eigenvalue with positive real
  part, and $x^0$ is unstable: there is $\eta > 0$ such that arbitrarily close to $x^0$ there are
  initial states from which a solution on some interval $[0, T]$ reaches distance at least $\eta$
  from $x^0$.

Reading the maximum over the pathogens as this supremum, local asymptotic stability as local
exponential stability together with this existence of solutions, and instability as this escape
of solutions, is introduced here.

Source: as stated on the repository page
[Outbreak probability for multiple pathogens across host species](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/epidemics-on-random-graphs/stochastic-and-network-epidemics/multi-host-multi-pathogen-transmission/outbreak-probability-for-multiple-pathogens-across-host-species.md),
which credits C. Djuikem and J. Arino, *Transmission of Multiple Pathogens Across Species*,
Bulletin of Mathematical Biology 87 (2025), 87, with locators from its [preprint version,
arXiv:2405.20264 (2024) (multi-species model, Lemma 1, Theorems 2–4)][djuikem2024transmission]
(not read; unverified). -/
theorem threshold_at_diseaseFreeEquilibrium :
    field p (diseaseFreeEquilibrium p) = 0 ∧
    ((∀ i j, 0 ≤ blockDiagonal (newInfections p) i j) ∧
      (blockDiagonal (transitions p)).IsNonsingularMMatrix ∧
      R0 (blockDiagonal (newInfections p)) (blockDiagonal (transitions p)) =
        ⨆ v, pathogenR0 p v) ∧
    (∃ (C : Matrix (Fin 2 × Fin P) ((Fin 2 × Fin P) × Fin V) ℝ)
        (D : Matrix (Fin 2 × Fin P) (Fin 2 × Fin P) ℝ), D.IsHurwitz ∧
      HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (toLin' (fromBlocks
        (blockDiagonal (newInfections p) - blockDiagonal (transitions p)) 0 C D)))
        (diseaseFreeEquilibrium p)) ∧
    (R0 (blockDiagonal (newInfections p)) (blockDiagonal (transitions p)) < 1 →
      (∃ r > 0, ∀ x₀ : ((Fin 2 × Fin P) × Fin V) ⊕ (Fin 2 × Fin P) → ℝ,
        ‖x₀ - diseaseFreeEquilibrium p‖ < r →
        ∃ x : ℝ → ((Fin 2 × Fin P) × Fin V) ⊕ (Fin 2 × Fin P) → ℝ,
          x 0 = x₀ ∧ IsForwardSolution (field p) x) ∧
      IsLocallyExponentiallyStable (field p) (diseaseFreeEquilibrium p)) ∧
    (1 < R0 (blockDiagonal (newInfections p)) (blockDiagonal (transitions p)) →
      (∃ J : Matrix (((Fin 2 × Fin P) × Fin V) ⊕ (Fin 2 × Fin P))
          (((Fin 2 × Fin P) × Fin V) ⊕ (Fin 2 × Fin P)) ℝ,
        HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (toLin' J))
          (diseaseFreeEquilibrium p) ∧
        ∃ μ ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), 0 < μ.re) ∧
      ∃ η > 0, ∀ δ > 0, ∃ x₀ : ((Fin 2 × Fin P) × Fin V) ⊕ (Fin 2 × Fin P) → ℝ,
        ‖x₀ - diseaseFreeEquilibrium p‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧
        ∃ x : ℝ → ((Fin 2 × Fin P) × Fin V) ⊕ (Fin 2 × Fin P) → ℝ, x 0 = x₀ ∧
          (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field p (x t)) t) ∧
          η ≤ ‖x T - diseaseFreeEquilibrium p‖) := by
  have h0 := field_diseaseFreeEquilibrium p
  have hF := blockDiagonal_newInfections_nonneg p
  have hV := blockDiagonal_transitions_isNonsingularMMatrix p
  have hD := jacD_isHurwitz p
  have hJ := hasFDerivAt_field_diseaseFree p
  refine ⟨h0, ⟨hF, hV, R0_blockDiagonal_eq_iSup p⟩, ⟨_, _, hD, hJ⟩, fun hR => ?_,
    fun hR => ⟨⟨_, hJ, exists_re_pos_jacobian_of_one_lt_R0 _ _ hF hV hR⟩,
      MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt h0
        (contDiff_field p) hJ (exists_re_pos_jacobian_of_one_lt_R0 _ _ hF hV hR)⟩⟩
  have hH : (fromBlocks (blockDiagonal (newInfections p) - blockDiagonal (transitions p)) 0
      (jacC p) (jacD p)).IsHurwitz :=
    isHurwitz_fromBlocks_zero₁₂_iff.2 ⟨(isHurwitz_sub_iff_R0_lt_one hF hV).2 hR, hD⟩
  obtain ⟨r, _K, _α, hr, -, -, hex⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt h0 hJ hH
      ((contDiff_field p).contDiffAt)
  exact ⟨⟨r, hr, fun x₀ hx₀ => (hex x₀ hx₀).1⟩,
    globalSolution_decay_of_R0_lt_one h0 hJ hF hV hD hR⟩

end Domains.Biology.Epidemiology.MultiHostMultiPathogen
