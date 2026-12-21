/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Basic reproduction number of an epidemic model with super-spreaders and hospital transmission

A closed population splits into susceptible, exposed, symptomatic infectious, super-spreading,
asymptomatic, hospitalized, recovered and dead individuals. Taking the exposed, symptomatic,
super-spreading and hospitalized compartments as the infected ones, the next-generation
construction at the disease-free equilibrium has a reproduction number given in closed form by
the transmission coefficients, the branch probabilities of the exposed and the exit rates of the
stages. That number is linear in the two branch probabilities and in the two transmission
coefficients, so the normalized sensitivity indices of each pair sum to one when the
reproduction number is nonzero. The equations of the asymptomatic, recovered and dead
compartments decouple from the rest, and along a solution whose total is the population size the
susceptibles are that size minus the other classes. When the susceptibles are at the population
size, the infected equations are the transmission matrix minus the transition matrix applied to
the infected state; this linearized infected subsystem at the disease-free equilibrium is stable
exactly when the reproduction number is below one and has an unstable mode exactly when it is
above one.
-/

public section

open Matrix

namespace Domains.Biology.Epidemiology.SuperSpreaderR0

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

/-- **Parameters of the super-spreader model.** The transmission coefficient $\beta$ of
symptomatic cases, the transmission coefficient $\beta'$ of super-spreaders, the relative
infectiousness $l \ge 0$ of hospitalized cases, the rate $\kappa$ of leaving latency, the
probabilities $\rho_1, \rho_2 \ge 0$ with $\rho_1 + \rho_2 \le 1$ that an exposed individual
becomes symptomatic or a super-spreader, the hospitalization rate $\gamma_a$, the recovery rates
$\gamma_i$ of infectious and $\gamma_r$ of hospitalized cases, and the death rates $\delta_i$,
$\delta_p$ and $\delta_h$ of symptomatic, super-spreading and hospitalized cases. All rates are
positive, as the page requires. The parameters of the model are collected here.

Source: as defined on the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
structure Params where
  /-- Transmission coefficient of symptomatic infectious individuals. -/
  β : ℝ
  /-- Transmission coefficient of super-spreaders. -/
  β' : ℝ
  /-- Relative infectiousness of hospitalized individuals. -/
  l : ℝ
  /-- Rate of leaving latency. -/
  κ : ℝ
  /-- Probability that an exposed individual becomes symptomatic. -/
  ρ₁ : ℝ
  /-- Probability that an exposed individual becomes a super-spreader. -/
  ρ₂ : ℝ
  /-- Hospitalization rate of symptomatic and super-spreading individuals. -/
  γa : ℝ
  /-- Recovery rate of symptomatic and super-spreading individuals. -/
  γi : ℝ
  /-- Recovery rate of hospitalized individuals. -/
  γr : ℝ
  /-- Death rate of symptomatic individuals. -/
  δi : ℝ
  /-- Death rate of super-spreaders. -/
  δp : ℝ
  /-- Death rate of hospitalized individuals. -/
  δh : ℝ
  /-- The transmission coefficient of symptomatic individuals is positive. -/
  β_pos : 0 < β
  /-- The transmission coefficient of super-spreaders is positive. -/
  β'_pos : 0 < β'
  /-- Hospitalized individuals have nonnegative relative infectiousness. -/
  l_nonneg : 0 ≤ l
  /-- The rate of leaving latency is positive. -/
  κ_pos : 0 < κ
  /-- The probability of becoming symptomatic is nonnegative. -/
  ρ₁_nonneg : 0 ≤ ρ₁
  /-- The probability of becoming a super-spreader is nonnegative. -/
  ρ₂_nonneg : 0 ≤ ρ₂
  /-- The two branch probabilities sum to at most one. -/
  ρ_le_one : ρ₁ + ρ₂ ≤ 1
  /-- The hospitalization rate is positive. -/
  γa_pos : 0 < γa
  /-- The recovery rate of infectious individuals is positive. -/
  γi_pos : 0 < γi
  /-- The recovery rate of hospitalized individuals is positive. -/
  γr_pos : 0 < γr
  /-- The death rate of symptomatic individuals is positive. -/
  δi_pos : 0 < δi
  /-- The death rate of super-spreaders is positive. -/
  δp_pos : 0 < δp
  /-- The death rate of hospitalized individuals is positive. -/
  δh_pos : 0 < δh

namespace Params

variable (p : Params)

/-- **Exit rate of the symptomatic stage.** The page's
$\varpi_i = \gamma_a + \gamma_i + \delta_i$: hospitalization, recovery and death.

Source: as defined on the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
def varpiI : ℝ := p.γa + p.γi + p.δi

/-- **Exit rate of the super-spreading stage.** The page's
$\varpi_p = \gamma_a + \gamma_i + \delta_p$.

Source: as defined on the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
def varpiP : ℝ := p.γa + p.γi + p.δp

/-- **Exit rate of the hospitalized stage.** The page's $\varpi_h = \gamma_r + \delta_h$.

Source: as defined on the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
def varpiH : ℝ := p.γr + p.δh

theorem varpi_eq : p.varpiI = p.γa + p.γi + p.δi ∧ p.varpiP = p.γa + p.γi + p.δp ∧
    p.varpiH = p.γr + p.δh := ⟨rfl, rfl, rfl⟩

/-- **The exit rates are positive.** Each of $\varpi_i$, $\varpi_p$ and $\varpi_h$ is a sum of
positive rates.

Source: derived here. -/
theorem varpi_pos : 0 < p.varpiI ∧ 0 < p.varpiP ∧ 0 < p.varpiH :=
  ⟨by have := p.γa_pos; have := p.γi_pos; have := p.δi_pos; unfold varpiI; linarith,
    by have := p.γa_pos; have := p.γi_pos; have := p.δp_pos; unfold varpiP; linarith,
    by have := p.γr_pos; have := p.δh_pos; unfold varpiH; linarith⟩

end Params


/-- **The transmission matrix of the model at the disease-free equilibrium.** The infected states
are the exposed, symptomatic, super-spreading and hospitalized compartments, in that order. New
infections appear only among the exposed, and at the disease-free equilibrium a symptomatic case
infects at the rate $\beta$, a super-spreader at $\beta'$ and a hospitalized case at $l\beta$,
so the exposed row of the transmission matrix is $[0, \beta, \beta', l\beta]$, whose leading
zero is the exposed column, and every other row vanishes. The transmission matrix of the model is
introduced here.

Source: as defined on the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
noncomputable def transmission (p : Params) : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) ℝ :=
  fromBlocks 0 (Matrix.of fun _ j => ![p.β, p.β', p.l * p.β] j) 0 0

/-- **The transition matrix of the model at the disease-free equilibrium.** On the same infected
states, the exposed leave at the rate $\kappa$ of leaving latency and become symptomatic with
probability $\rho_1$ and super-spreaders with probability $\rho_2$, the symptomatic and the
super-spreaders leave at $\varpi_i$ and $\varpi_p$ and are hospitalized at the rate $\gamma_a$,
and the hospitalized leave at $\varpi_h$. In matrix form each diagonal entry is the exit rate of
a stage and each entry below the diagonal is minus the rate of transfer into the later stage, so
the matrix is lower-triangular. The transition matrix of the model is introduced here; its rates
are those of the model on the page.

Source: as defined on the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
noncomputable def transition (p : Params) : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) ℝ :=
  fromBlocks (Matrix.of fun _ _ => p.κ) 0
    (Matrix.of fun i _ => ![-(p.κ * p.ρ₁), -(p.κ * p.ρ₂), 0] i)
    (Matrix.of fun i j => ![![p.varpiI, 0, 0], ![0, p.varpiP, 0],
      ![-p.γa, -p.γa, p.varpiH]] i j)

-- The inverse of the transition matrix: mean stage durations and the chances of reaching each
-- stage from the exposed compartment.
private noncomputable def transitionInv (p : Params) :
    Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) ℝ :=
  fromBlocks (Matrix.of fun _ _ => p.κ⁻¹) 0
    (Matrix.of fun i _ => ![p.ρ₁ / p.varpiI, p.ρ₂ / p.varpiP,
      p.γa * p.ρ₁ / (p.varpiI * p.varpiH) + p.γa * p.ρ₂ / (p.varpiP * p.varpiH)] i)
    (Matrix.of fun i j => ![![p.varpiI⁻¹, 0, 0], ![0, p.varpiP⁻¹, 0],
      ![p.γa / (p.varpiI * p.varpiH), p.γa / (p.varpiP * p.varpiH), p.varpiH⁻¹]] i j)

private theorem transition_mul_transitionInv (p : Params) :
    transition p * transitionInv p = 1 := by
  obtain ⟨hI, hP, hH⟩ := p.varpi_pos
  have hκ := p.κ_pos
  ext (i | i) (j | j) <;> fin_cases i
  all_goals fin_cases j
  all_goals
    simp [transition, transitionInv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three]
  all_goals field_simp
  all_goals ring

private theorem transmission_mul_transitionInv (p : Params) :
    transmission p * transitionInv p =
      fromBlocks (Matrix.of fun _ _ => p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) /
          (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH))
        (Matrix.of (fun _ j => ![p.β, p.β', p.l * p.β] j) *
          Matrix.of fun i j => ![![p.varpiI⁻¹, 0, 0], ![0, p.varpiP⁻¹, 0],
            ![p.γa / (p.varpiI * p.varpiH), p.γa / (p.varpiP * p.varpiH), p.varpiH⁻¹]] i j)
        0 0 := by
  obtain ⟨hI, hP, hH⟩ := p.varpi_pos
  rw [transmission, transitionInv, fromBlocks_multiply]
  congr 1
  · ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_three]
    field_simp
    ring
  · simp
  · simp
  · simp


-- The spectral radius of a matrix whose only nonzero rows are the first block.
private theorem spectralRadius_fromBlocks_zero (K : Matrix Unit Unit ℂ)
    (R : Matrix Unit (Fin 3) ℂ) :
    spectralRadius ℂ (fromBlocks K R (0 : Matrix (Fin 3) Unit ℂ)
      (0 : Matrix (Fin 3) (Fin 3) ℂ)) = spectralRadius ℂ K := by
  have hspec : spectrum ℂ (fromBlocks K R (0 : Matrix (Fin 3) Unit ℂ)
      (0 : Matrix (Fin 3) (Fin 3) ℂ)) ∪ {0} = spectrum ℂ K ∪ {0} := by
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

-- The spectral radius of a one-by-one matrix is the norm of its entry.
private theorem spectralRadius_one_by_one (r : ℂ) :
    spectralRadius ℂ (Matrix.of (fun _ _ => r) : Matrix Unit Unit ℂ) = ‖r‖₊ := by
  have hchar : (Matrix.of (fun _ _ => r) : Matrix Unit Unit ℂ).charpoly = Polynomial.X -
      Polynomial.C r := by
    rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]
    rfl
  have hspec : spectrum ℂ (Matrix.of (fun _ _ => r) : Matrix Unit Unit ℂ) = {r} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
    simp [Polynomial.IsRoot.def, sub_eq_zero, eq_comm]
  simp only [spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec]
  apply le_antisymm
  · simp only [iSup_le_iff, Set.mem_union, Set.mem_singleton_iff]
    rintro k (rfl | rfl) <;> simp
  · exact le_iSup₂ (f := fun k (_ : k ∈ ({r} : Set ℂ) ∪ {0}) => (‖k‖₊ : ENNReal)) r
      (Set.mem_union_left _ rfl)

/-- **The basic reproduction number of the model.** Take the parameters of the model, let $F$ be
its transmission matrix and $V$ its transition matrix, both at the disease-free equilibrium on
the infected states. Then the basic reproduction number of the next-generation construction, the
spectral radius of $F V^{-1}$, is

$$R_0 = \frac{\beta\rho_1(\gamma_a l + \varpi_h)}{\varpi_i\varpi_h}
+ \frac{(\beta\gamma_a l + \beta'\varpi_h)\rho_2}{\varpi_p\varpi_h},$$

the page's closed form, with $\varpi_i$, $\varpi_p$ and $\varpi_h$ the exit rates of the
symptomatic, super-spreading and hospitalized stages.

Source: Derived here from the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
theorem r0_transmission_transition (p : Params) :
    R0 (transmission p) (transition p) =
      p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH) := by
  obtain ⟨hI, hP, hH⟩ := p.varpi_pos
  have hr : 0 ≤ p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
      (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH) := by
    have := p.β_pos; have := p.β'_pos; have := p.l_nonneg; have := p.ρ₁_nonneg
    have := p.ρ₂_nonneg; have := p.γa_pos
    positivity
  have hinv : (transition p)⁻¹ = transitionInv p :=
    Matrix.inv_eq_right_inv (transition_mul_transitionInv p)
  rw [MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0, hinv,
    transmission_mul_transitionInv, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_zero _ (map_zero _), spectralRadius_fromBlocks_zero]
  rw [show ((Matrix.of fun _ _ => p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ /
          (p.varpiP * p.varpiH) : Matrix Unit Unit ℝ)).map (algebraMap ℝ ℂ) =
      Matrix.of fun _ _ => ((p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH) : ℝ) : ℂ) from rfl,
    spectralRadius_one_by_one]
  rw [ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real]
  exact Real.norm_of_nonneg hr

/-- **The reproduction number is linear in the branch probabilities and in the transmission
coefficients.** The page's $R_0$ is $c_1\rho_1 + c_2\rho_2$ with
$c_1 = \beta(\gamma_a l + \varpi_h)/(\varpi_i\varpi_h)$ and
$c_2 = (\beta\gamma_a l + \beta'\varpi_h)/(\varpi_p\varpi_h)$, which do not involve $\rho_1$
or $\rho_2$, and it is $\beta a + \beta' b$ with
$a = \rho_1(\gamma_a l + \varpi_h)/(\varpi_i\varpi_h) + \gamma_a l\rho_2/(\varpi_p\varpi_h)$ and
$b = \rho_2/\varpi_p$, which do not involve $\beta$ or $\beta'$.

Source: Derived here from the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
theorem r0_linear (p : Params) :
    p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH) =
      (p.β * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH)) * p.ρ₁ +
        ((p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiP * p.varpiH)) * p.ρ₂ ∧
      p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH) =
      p.β * (p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
          p.γa * p.l * p.ρ₂ / (p.varpiP * p.varpiH)) +
        p.β' * (p.ρ₂ / p.varpiP) := by
  obtain ⟨hI, hP, hH⟩ := p.varpi_pos
  constructor
  · ring
  · field_simp
    ring



-- The transmission matrix is entrywise nonnegative.
private theorem transmission_nonneg (p : Params) (i j : Unit ⊕ Fin 3) :
    0 ≤ transmission p i j := by
  have hβ := p.β_pos; have hβ' := p.β'_pos; have hl := p.l_nonneg
  cases i <;> cases j <;> rename_i j <;> fin_cases j
  all_goals simp [transmission, Matrix.cons_val_zero, Matrix.cons_val_one, hβ.le, hβ'.le,
    mul_nonneg hl hβ.le]

-- The transition matrix is a nonsingular M-matrix: its off-diagonal entries are nonpositive and
-- its negative is Hurwitz, the diagonal carrying the positive exit rates.
private theorem transition_isNonsingularMMatrix (p : Params) :
    (transition p).IsNonsingularMMatrix := by
  obtain ⟨hI, hP, hH⟩ := p.varpi_pos
  have hκ := p.κ_pos
  have hρ₁ := p.ρ₁_nonneg
  have hρ₂ := p.ρ₂_nonneg
  have hγa := p.γa_pos
  constructor
  · intro i j hij
    cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
      simp_all [transition, Matrix.cons_val_zero, Matrix.cons_val_one, mul_nonneg hκ.le hρ₁,
        mul_nonneg hκ.le hρ₂, hγa.le]
  · intro μ hμ
    rw [show -transition p = fromBlocks (Matrix.of fun _ _ => -p.κ) 0
        (Matrix.of fun i _ => ![p.κ * p.ρ₁, p.κ * p.ρ₂, 0] i)
        (Matrix.of fun i j => ![![-p.varpiI, 0, 0], ![0, -p.varpiP, 0],
          ![p.γa, p.γa, -p.varpiH]] i j) from ?_] at hμ
    · rcases MathlibExt.Biology.Epidemiology.NextGenerationMatrix.mem_spectrum_fromBlocks_zero₁₂.1
        hμ with h | h
      · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly, Matrix.det_unique] at h
        simp only [Matrix.charmatrix_apply_eq, Matrix.map_apply, Matrix.of_apply,
          Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
        have hre := congrArg Complex.re (sub_eq_zero.mp h)
        simp only [Complex.coe_algebraMap, Complex.ofReal_neg, Complex.neg_re,
          Complex.ofReal_re] at hre
        rw [hre]
        simpa using hκ
      · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly, Matrix.det_fin_three] at h
        simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.map_apply,
          Matrix.of_apply, Polynomial.IsRoot.def] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
        rcases h with (h | h) | h <;>
          · have hre := congrArg Complex.re h
            simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
            linarith
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [transition, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **Threshold at the disease-free equilibrium, stability half.** The linearized infected
subsystem at the disease-free equilibrium is $F - V$, with $F$ the transmission matrix and $V$
the transition matrix of the model. Every eigenvalue of $F - V$ has negative real part, so the
disease-free equilibrium of the linearization is asymptotically stable, exactly when $R_0 < 1$.

Source: Derived here from the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
theorem isHurwitz_iff (p : Params) :
    (transmission p - transition p).IsHurwitz ↔
      p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH) < 1 := by
  rw [← r0_transmission_transition]
  exact MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one
    (transmission_nonneg p) (transition_isNonsingularMMatrix p)

/-- **Threshold at the disease-free equilibrium, instability half.** The linearized infected
subsystem $F - V$ has an eigenvalue with positive real part, so the disease-free equilibrium of
the linearization is unstable, exactly when $R_0 > 1$.

Source: Derived here from the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
theorem exists_re_pos_iff (p : Params) :
    (∃ μ ∈ spectrum ℂ ((transmission p - transition p).map (algebraMap ℝ ℂ)), 0 < μ.re) ↔
      1 < p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH) := by
  rw [← r0_transmission_transition]
  exact MathlibExt.Biology.Epidemiology.NextGenerationMatrix.exists_re_pos_iff_one_lt_R0
    (transmission_nonneg p) (transition_isNonsingularMMatrix p)

/-- **The sensitivity indices of the two branch probabilities sum to one.** Write
$R_0(\rho_1, \rho_2)$ for the reproduction number as a function of the probabilities that an
exposed individual becomes symptomatic or a super-spreader, with the other parameters fixed. Its
partial derivatives are the coefficients of its linear form in $\rho_1$ and $\rho_2$, and the
normalized sensitivity indices $\Upsilon_\theta = (\theta / R_0)\,\partial R_0 / \partial\theta$
satisfy $\Upsilon_{\rho_1} + \Upsilon_{\rho_2} = 1$. The reproduction number is assumed nonzero,
as the indices require.

Source: Derived here from the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
theorem sensitivity_branch_sum_eq_one (p : Params)
    (hR : p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
      (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH) ≠ 0) :
    HasDerivAt (fun r => p.β * r * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH))
      (p.β * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH)) p.ρ₁ ∧
      HasDerivAt (fun r => p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * r / (p.varpiP * p.varpiH))
      ((p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiP * p.varpiH)) p.ρ₂ ∧
      p.ρ₁ / (p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
          (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH)) *
        (p.β * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH)) +
      p.ρ₂ / (p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
          (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH)) *
        ((p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiP * p.varpiH)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (fun r => p.β * r * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH)) =
        fun r => p.β * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) * r +
          (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH) := by
      funext r; ring
    rw [h]
    exact (hasDerivAt_const_mul _).add_const _
  · have h : (fun r => p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + p.β' * p.varpiH) * r / (p.varpiP * p.varpiH)) =
        fun r => (p.β * p.γa * p.l + p.β' * p.varpiH) / (p.varpiP * p.varpiH) * r +
          p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) := by
      funext r; ring
    rw [h]
    exact (hasDerivAt_const_mul _).add_const _
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hR]
    ring

/-- **The sensitivity indices of the two transmission coefficients sum to one.** Write
$R_0(\beta, \beta')$ for the reproduction number as a function of the transmission coefficients
of symptomatic cases and of super-spreaders, with the other parameters fixed; hospitalized cases
transmit at $l\beta$. Its partial derivatives are the coefficients of its linear form in $\beta$
and $\beta'$, and the normalized sensitivity indices
$\Upsilon_\theta = (\theta / R_0)\,\partial R_0 / \partial\theta$ satisfy
$\Upsilon_\beta + \Upsilon_{\beta'} = 1$. The reproduction number is assumed nonzero, as the
indices require.

Source: Derived here from the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
theorem sensitivity_transmission_sum_eq_one (p : Params)
    (hR : p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
      (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH) ≠ 0) :
    HasDerivAt (fun b => b * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (b * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH))
      (p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        p.γa * p.l * p.ρ₂ / (p.varpiP * p.varpiH)) p.β ∧
      HasDerivAt (fun b => p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + b * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH))
      (p.ρ₂ / p.varpiP) p.β' ∧
      p.β / (p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
          (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH)) *
        (p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
          p.γa * p.l * p.ρ₂ / (p.varpiP * p.varpiH)) +
      p.β' / (p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
          (p.β * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH)) *
        (p.ρ₂ / p.varpiP) = 1 := by
  obtain ⟨hI, hP, hH⟩ := p.varpi_pos
  refine ⟨?_, ?_, ?_⟩
  · have h : (fun b => b * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (b * p.γa * p.l + p.β' * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH)) =
        fun b => (p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
          p.γa * p.l * p.ρ₂ / (p.varpiP * p.varpiH)) * b +
          p.β' * p.varpiH * p.ρ₂ / (p.varpiP * p.varpiH) := by
      funext b; ring
    rw [h]
    exact (hasDerivAt_const_mul _).add_const _
  · have h : (fun b => p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
        (p.β * p.γa * p.l + b * p.varpiH) * p.ρ₂ / (p.varpiP * p.varpiH)) =
        fun b => p.ρ₂ / p.varpiP * b +
          (p.β * p.ρ₁ * (p.γa * p.l + p.varpiH) / (p.varpiI * p.varpiH) +
            p.β * p.γa * p.l * p.ρ₂ / (p.varpiP * p.varpiH)) := by
      funext b; field_simp; ring
    rw [h]
    exact (hasDerivAt_const_mul _).add_const _
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hR]
    field_simp
    ring

/-- **The compartments of the model.** The page's eight classes $S$, $E$, $I$, $P$, $A$, $H$,
$R$ and $F$: susceptible, exposed, symptomatic infectious, super-spreading, asymptomatic,
hospitalized, recovered and dead.

Source: as defined on the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
inductive Compartment where
  /-- Susceptible individuals. -/
  | S
  /-- Exposed individuals. -/
  | E
  /-- Symptomatic infectious individuals. -/
  | I
  /-- Super-spreaders. -/
  | P
  /-- Asymptomatic or mildly symptomatic individuals. -/
  | A
  /-- Hospitalized individuals. -/
  | H
  /-- Recovered individuals. -/
  | R
  /-- Dead individuals. -/
  | F
  deriving DecidableEq

/-- **The vector field of the model.** The page's system: susceptibles are infected at the rate
$\frac{S}{N}(\beta I + l\beta H + \beta' P)$, the exposed leave at $\kappa$ and become
symptomatic with probability $\rho_1$, super-spreaders with probability $\rho_2$ and
asymptomatic otherwise, the symptomatic and the super-spreaders are hospitalized at $\gamma_a$,
recover at $\gamma_i$ and die at $\delta_i$ and $\delta_p$, and the hospitalized recover at
$\gamma_r$ and die at $\delta_h$. The field takes the total population $N$ and the state as
arguments; with the convention $x / 0 = 0$ the force of infection is $0$ at $N = 0$.

Source: as defined on the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
noncomputable def field (p : Params) (N : ℝ) (x : Compartment → ℝ) : Compartment → ℝ
  | .S => -(x .S / N) * (p.β * x .I + p.l * p.β * x .H + p.β' * x .P)
  | .E => (x .S / N) * (p.β * x .I + p.l * p.β * x .H + p.β' * x .P) - p.κ * x .E
  | .I => p.κ * p.ρ₁ * x .E - p.varpiI * x .I
  | .P => p.κ * p.ρ₂ * x .E - p.varpiP * x .P
  | .A => p.κ * (1 - p.ρ₁ - p.ρ₂) * x .E
  | .H => p.γa * (x .I + x .P) - p.varpiH * x .H
  | .R => p.γi * (x .I + x .P) + p.γr * x .H
  | .F => p.δi * x .I + p.δp * x .P + p.δh * x .H

/-- **The equations of the asymptomatic, recovered and dead compartments decouple.** The right
sides of the $S$, $E$, $I$, $P$ and $H$ equations are determined by those five coordinates
alone: two states that agree on them have the same right side there. The equations for $A$, $R$
and $F$ therefore only integrate those five, as the page's first item says.

Source: Derived here from the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
theorem field_decoupled (p : Params) (N : ℝ) {x y : Compartment → ℝ}
    (hS : x .S = y .S) (hE : x .E = y .E) (hI : x .I = y .I) (hP : x .P = y .P)
    (hH : x .H = y .H) :
    field p N x .S = field p N y .S ∧ field p N x .E = field p N y .E ∧
      field p N x .I = field p N y .I ∧ field p N x .P = field p N y .P ∧
      field p N x .H = field p N y .H := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [field, hS, hE, hI, hP, hH]

/-- **At the disease-free level of susceptibles the infected equations are the linear system
$F - V$.** When $S = N \ne 0$, the right sides of the exposed, symptomatic, super-spreading and
hospitalized equations are the transmission matrix minus the transition matrix applied to the
infected state $(E, I, P, H)$. So $F - V$ is the matrix of the infected subsystem linearized at
the disease-free equilibrium, where $S = N$.

Source: derived here. -/
theorem field_infected_eq_mulVec (p : Params) {N : ℝ} (hN : N ≠ 0) (x : Compartment → ℝ)
    (hS : x .S = N) :
    Sum.elim (fun _ : Unit => field p N x .E) ![field p N x .I, field p N x .P, field p N x .H] =
      (transmission p - transition p).mulVec
        (Sum.elim (fun _ : Unit => x .E) ![x .I, x .P, x .H]) := by
  ext (i | i)
  · simp [field, transmission, transition, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_three, hS, div_self hN]
    ring
  · fin_cases i <;>
      simp [field, transmission, transition, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_three] <;>
      ring

/-- **The right sides of the model sum to zero.** The eight right sides add up to $0$, which is
why the total $S + E + I + P + A + H + R + F$ is conserved.

Source: Derived here from the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
theorem sum_field_eq_zero (p : Params) (N : ℝ) (x : Compartment → ℝ) :
    field p N x .S + field p N x .E + field p N x .I + field p N x .P + field p N x .A +
      field p N x .H + field p N x .R + field p N x .F = 0 := by
  obtain ⟨hI, hP, hH⟩ := Params.varpi_eq p
  simp only [field, hI, hP, hH]
  ring

/-- **Along a solution the susceptibles are the population minus the other classes.** Let $x$ be
a solution of the model on the whole line, that is, a function of time whose derivative at every
time is the vector field at its value. If the total $S + E + I + P + A + H + R + F$ equals $N$ at
time $0$, then at every time $S = N - (E + I + P + A + H + R + F)$, the page's expression for
$S$.

Source: Derived here from the repository page [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/compartmental-model-with-a-super-spreader-class/basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),
which credits [F. Ndaïrou, I. Area, J. J. Nieto and D. F. M. Torres, *Mathematical modeling of
COVID-19 transmission dynamics with a case study of Wuhan* (Eqs. (1)–(7), Theorem 1 and Section
4)][ndairou2020mathematical] (not read; unverified). -/
theorem susceptible_eq_of_hasDerivAt (p : Params) (N : ℝ) {x : ℝ → Compartment → ℝ}
    (hx : ∀ t, HasDerivAt x (field p N (x t)) t)
    (h0 : x 0 .S + x 0 .E + x 0 .I + x 0 .P + x 0 .A + x 0 .H + x 0 .R + x 0 .F = N) (t : ℝ) :
    x t .S = N - (x t .E + x t .I + x t .P + x t .A + x t .H + x t .R + x t .F) := by
  have hc : ∀ (c : Compartment) (s : ℝ), HasDerivAt (fun u => x u c) (field p N (x s) c) s :=
    fun c s => hasDerivAt_pi.1 (hx s) c
  have hg : ∀ s, HasDerivAt (fun u => x u .S + x u .E + x u .I + x u .P + x u .A + x u .H +
      x u .R + x u .F) 0 s := by
    intro s
    have := ((((((((hc .S s).add (hc .E s)).add (hc .I s)).add (hc .P s)).add (hc .A s)).add
      (hc .H s)).add (hc .R s)).add (hc .F s))
    rwa [sum_field_eq_zero] at this
  have hconst := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  linarith

end Domains.Biology.Epidemiology.SuperSpreaderR0
