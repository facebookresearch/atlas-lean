/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.Module

/-!
# An SEAIR epidemic on a weighted mobility graph

Cities carry mobility weights $\omega(x, y) \ge 0$, the flow from city $y$ to city $x$, with
$\omega(x, x) = 0$. In each city the susceptible, exposed, asymptomatic, symptomatic and removed
numbers $S, E, A, I, R$ evolve by an SEAIR model in which people travel along the weights and can
be infected in transit. This file proves the following.

* For at least one city, weights $\omega \ge 0$ with $\omega(x, x) = 0$, rates
  $\sigma, \gamma_A, \gamma_I > 0$ and $\varepsilon \ge 0$: the new-infection and transition
  matrices $F$ and $V$ of the infected classes $(E, A, I)$ at the disease-free equilibrium have
  the page's block form, the diagonal blocks $V_{11}, V_{22}, V_{33}$ of $V$ are invertible, and
  the basic reproduction number is
  $R_0 = \rho(F V^{-1}) = \rho(K_{\mathrm{loc}} + K_{\mathrm{tr}})$, the spectral radius of the
  sum of the local and travel matrices. Without mobility,
  $R_0 = \beta \big(\xi (1 - \theta) / \gamma_A + \theta / \gamma_I\big)$ when moreover
  $\beta, \xi \ge 0$ and $0 \le \theta \le 1$.
* The spectral radius does not split over this sum: for two cities with balanced travel and
  admissible parameters,
  $\rho(K_{\mathrm{loc}} + K_{\mathrm{tr}}) \ne \rho(K_{\mathrm{loc}}) + \rho(K_{\mathrm{tr}})$.
* Under balanced travel $\omega(y, x) N^*(x) = \omega(x, y) N^*(y)$ the state
  $(N^*, 0, 0, 0, 0)$ is an equilibrium. The total population of all cities is conserved along
  every forward solution, so a solution can approach $(N^*, 0, 0, 0, 0)$ only if its initial
  total population is $\sum_x N^*(x)$; nonnegative data with $S(\cdot, 0) = 2 N^*$ cannot
  approach it when $\sum_x N^*(x) > 0$.

The page's global-stability conclusion is not formalized: the model has neither demography nor
waning immunity, so the removed class only grows. Also, in the $S$ equation the in-transit term
$\beta^* \nabla_\omega(\varepsilon I + \xi A)$ does not vanish where $S = 0$, so nonnegative
initial data need not give nonnegative solutions.

## Conventions

* The page's sums over the neighbours $y \sim x$ of a city run over all cities; a city that is
  not a neighbour of $x$ has weight $0$.
* A state lists $S, E, A, I, R$, each a function on the cities, as its components $0$ to $4$,
  and the incidence $\beta S (I + \xi A) / N$ is read as $0$ in a city with $N = 0$.
* A forward solution is a curve that solves the system at every time $t \ge 0$.
-/

public section

open Matrix Filter Topology

namespace Domains.Biology.Epidemiology.SEAIRMobilityNetwork

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix MathlibExt.Analysis.ODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- A matrix `c • 1 + s • (D - M)` with `c > 0`, `s ≥ 0`, `M` the nonnegative mobility matrix with
-- zero diagonal and `D` its column sums is strictly column diagonally dominant, hence invertible.
private theorem isUnit_smul_one_add_smul (ω : ι → ι → ℝ) (hω : ∀ x y, 0 ≤ ω x y)
    (hω₀ : ∀ x, ω x x = 0) {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    IsUnit (c • (1 : Matrix ι ι ℝ) + s • (diagonal (fun x => ∑ y, ω y x) - Matrix.of ω)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  apply det_ne_zero_of_sum_col_lt_diag
  intro k
  have hoff : ∀ i ∈ Finset.univ.erase k,
      ‖(c • (1 : Matrix ι ι ℝ) + s • (diagonal (fun x => ∑ y, ω y x) - Matrix.of ω)) i k‖ =
        s * ω i k := by
    intro i hi
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, of_apply,
      Real.norm_eq_abs, Matrix.one_apply_ne hik, Matrix.diagonal_apply_ne _ hik, mul_zero,
      zero_add, zero_sub, mul_neg, abs_neg, abs_mul, abs_of_nonneg hs, abs_of_nonneg (hω i k)]
  have hdiag : (c • (1 : Matrix ι ι ℝ) + s • (diagonal (fun x => ∑ y, ω y x) - Matrix.of ω)) k k =
      c + s * ∑ y, ω y k := by
    simp [hω₀]
  have hpos : 0 < c + s * ∑ y, ω y k :=
    add_pos_of_pos_of_nonneg hc (mul_nonneg hs (Finset.sum_nonneg fun y _ => hω y k))
  rw [Finset.sum_congr rfl hoff, ← Finset.mul_sum,
    Finset.sum_erase (f := fun i => ω i k) _ (hω₀ k), hdiag, Real.norm_eq_abs, abs_of_pos hpos]
  have : 0 ≤ ∑ y, ω y k := Finset.sum_nonneg fun y _ => hω y k
  linarith

-- The inverse of the block lower-triangular transition matrix.
private theorem inv_fromBlocks_transition (V₁₁ V₂₂ V₃₃ : Matrix ι ι ℝ) (h₁ : IsUnit V₁₁)
    (h₂ : IsUnit V₂₂) (h₃ : IsUnit V₃₃) (a b : ℝ) :
    (fromBlocks V₁₁ 0 (fromRows ((-a) • (1 : Matrix ι ι ℝ)) ((-b) • (1 : Matrix ι ι ℝ)))
        (fromBlocks V₂₂ 0 0 V₃₃))⁻¹ =
      fromBlocks V₁₁⁻¹ 0 (fromRows (a • (V₂₂⁻¹ * V₁₁⁻¹)) (b • (V₃₃⁻¹ * V₁₁⁻¹)))
        (fromBlocks V₂₂⁻¹ 0 0 V₃₃⁻¹) := by
  have e₁ : V₁₁ * V₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h₁)
  have e₂ : V₂₂ * V₂₂⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h₂)
  have e₃ : V₃₃ * V₃₃⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h₃)
  refine Matrix.inv_eq_right_inv ?_
  rw [fromBlocks_multiply, fromBlocks_mul_fromRows, fromRows_mul, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, ← Matrix.mul_assoc, e₁, e₂, e₃, neg_smul, neg_mul,
    smul_zero]
  rw [← fromRows_neg, neg_add_cancel]
  simp

-- The spectral radius of a matrix whose only nonzero rows are the first block.
private theorem spectralRadius_fromBlocks_zero {m p : Type*} [Fintype m] [Fintype p]
    (K : Matrix m m ℂ) (B : Matrix m p ℂ) :
    spectralRadius ℂ (fromBlocks K B (0 : Matrix p m ℂ) (0 : Matrix p p ℂ)) =
      spectralRadius ℂ K := by
  classical
  have hspec : spectrum ℂ (fromBlocks K B (0 : Matrix p m ℂ) (0 : Matrix p p ℂ)) ∪ {0} =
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

-- A real `2 × 2` matrix with trace `a + b` and determinant `a b` has spectral radius
-- `max |a| |b|`.
private theorem spectralRadius_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) {a b : ℝ}
    (htr : A 0 0 + A 1 1 = a + b) (hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = a * b) :
    (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal = max |a| |b| := by
  have hmem : ∀ μ : ℂ, μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔ μ = a ∨ μ = b := by
    intro μ
    have htr' : (A 0 0 : ℂ) + A 1 1 = a + b := by exact_mod_cast htr
    have hdet' : (A 0 0 : ℂ) * A 1 1 - A 0 1 * A 1 0 = a * b := by exact_mod_cast hdet
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two]
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.map_apply, Complex.coe_algebraMap,
      htr', hdet']
    constructor
    · intro h
      have h' : (μ - a) * (μ - b) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact Or.inl (sub_eq_zero.1 h'')
      · exact Or.inr (sub_eq_zero.1 h'')
    · rintro (rfl | rfl) <;> ring
  have hρ : spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) =
      max (‖(a : ℂ)‖₊ : ENNReal) (‖(b : ℂ)‖₊ : ENNReal) := by
    rw [spectralRadius_eq_of_unital]
    apply le_antisymm
    · refine iSup₂_le fun z hz => ?_
      rcases (hmem z).1 hz with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le
        (le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) =>
          (‖z‖₊ : ENNReal)) _ ((hmem _).2 (Or.inl rfl)))
        (le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) =>
          (‖z‖₊ : ENNReal)) _ ((hmem _).2 (Or.inr rfl)))
  rw [hρ, ENNReal.toReal_max ENNReal.coe_ne_top ENNReal.coe_ne_top]
  simp

/-- **SEAIR epidemic on a weighted mobility graph.** Let finitely many cities $x$ carry mobility
weights $\omega(x, y)$, the flow from city $y$ to city $x$. For a function $f$ on the cities put
$\Delta_\omega f(x) = \sum_y \big(\omega(x, y) f(y) - \omega(y, x) f(x)\big)$ and
$\nabla_\omega f(x) = \sum_y \omega(x, y) f(y)$, the sums running over all cities. With
transmission rate $\beta$, relative infectiousness $\xi$ of asymptomatics, incubation rate
$\sigma$, symptomatic fraction $\theta$, removal rates $\gamma_A, \gamma_I$, a fraction
$\varepsilon$ of symptomatics able to travel and in-transit transmission rate $\beta^* = k \beta$,
this is the vector field of the susceptible, exposed, asymptomatic, symptomatic and removed
numbers $S, E, A, I, R$ of the cities, with $N = S + E + A + I + R$ in each city:

$$S' = \Delta_\omega S - \beta^* \nabla_\omega(\varepsilon I + \xi A) - \beta S \frac{I + \xi A}{N},
\qquad E' = \Delta_\omega E + \beta^* \nabla_\omega(\varepsilon I + \xi A) +
\beta S \frac{I + \xi A}{N} - \sigma E,$$

$$A' = \Delta_\omega A + (1 - \theta) \sigma E - \gamma_A A, \qquad
I' = \varepsilon \Delta_\omega I + \theta \sigma E - \gamma_I I, \qquad
R' = \Delta_\omega R + \gamma_A A + \gamma_I I.$$

A state lists $S, E, A, I, R$ as its components $0$ to $4$, and the incidence
$\beta S (I + \xi A) / N$ is read as $0$ in a city with $N = 0$. The definition takes any real
weights and parameters; the page's setting has $\omega \ge 0$ and $\omega(x, x) = 0$, and its
sums over the neighbours of $x$ are the sums over all cities here, a city that is not a
neighbour of $x$ having weight $0$.

Source: as defined on the repository page [Next-generation reproduction number of an SEAIR
model on a weighted mobility graph](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/seair-epidemics-on-weighted-mobility-networks/next-generation-reproduction-number-of-an-seair-model-on-a-weighted-mobility-graph.md),
which credits [J. Ge, D. He, Z. Lin and H. Zhu, *Four-tier response system and spatial
propagation of COVID-19 in China by a network model* (Section 2 (weighted network model and
graph operators), Section 3 (next-generation matrix, reproduction number and
Theorem 3.1))][ge2020fourtier] (not read; unverified). -/
noncomputable def seairField (ω : ι → ι → ℝ) (β ξ σ θ γA γI ε k : ℝ) (u : Fin 5 → ι → ℝ) :
    Fin 5 → ι → ℝ :=
  let Δ : (ι → ℝ) → ι → ℝ := fun f x => ∑ y, (ω x y * f y - ω y x * f x)
  let travel : ι → ℝ := fun x => k * β * ∑ y, ω x y * (ε * u 3 y + ξ * u 2 y)
  let incidence : ι → ℝ := fun x =>
    β * u 0 x * (u 3 x + ξ * u 2 x) / (u 0 x + u 1 x + u 2 x + u 3 x + u 4 x)
  ![fun x => Δ (u 0) x - travel x - incidence x,
    fun x => Δ (u 1) x + travel x + incidence x - σ * u 1 x,
    fun x => Δ (u 2) x + (1 - θ) * σ * u 1 x - γA * u 2 x,
    fun x => ε * Δ (u 3) x + θ * σ * u 1 x - γI * u 3 x,
    fun x => Δ (u 4) x + γA * u 2 x + γI * u 3 x]

/-- **Reproduction number of the SEAIR model on a weighted mobility graph.** Let $n \ge 1$ cities
$x$ carry mobility weights $\omega(x, y) \ge 0$, the flow from city $y$ to city $x$, with
$\omega(x, x) = 0$; let $M = (\omega(x, y))$ be the adjacency matrix, $I_n$ the identity matrix
and $D_\omega = \operatorname{diag}\big(\sum_y \omega(y, x)\big)$ the diagonal matrix of the
column sums of $M$. For a function $f$ on the cities put
$\Delta_\omega f(x) = \sum_y \big(\omega(x, y) f(y) - \omega(y, x) f(x)\big)$ and
$\nabla_\omega f(x) = \sum_y \omega(x, y) f(y)$, the sums running over all cities. Let $\beta$ be
the transmission rate, $\xi$ the relative infectiousness of asymptomatics, $\sigma > 0$ the
incubation rate, $\theta$ the symptomatic fraction, $\gamma_A, \gamma_I > 0$ the removal rates,
$\varepsilon \ge 0$ the fraction of symptomatics able to travel and $\beta^* = k \beta$ the
in-transit transmission rate. Put

$$V_{11} = \sigma I_n + D_\omega - M, \qquad V_{22} = \gamma_A I_n + D_\omega - M, \qquad
V_{33} = \gamma_I I_n + \varepsilon (D_\omega - M),$$

$$K_{\mathrm{loc}} = \beta \sigma \big(\xi (1 - \theta) V_{22}^{-1} V_{11}^{-1} +
\theta V_{33}^{-1} V_{11}^{-1}\big), \qquad
K_{\mathrm{tr}} = \beta^* \sigma \big(\xi (1 - \theta) M V_{22}^{-1} V_{11}^{-1} +
\theta \varepsilon M V_{33}^{-1} V_{11}^{-1}\big),$$

and let $F$ and $V$ be the new-infection and transition matrices of the exposed, asymptomatic
and symptomatic numbers $(E, A, I)$ of all cities at the disease-free equilibrium, in blocks

$$F = \begin{pmatrix} 0 & \beta \xi I_n + \beta^* \xi M & \beta I_n + \beta^* \varepsilon M \\
0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \qquad
V = \begin{pmatrix} V_{11} & 0 & 0 \\ -(1 - \theta) \sigma I_n & V_{22} & 0 \\
-\theta \sigma I_n & 0 & V_{33} \end{pmatrix}.$$

Then:
1. the matrices $V_{11}$, $V_{22}$ and $V_{33}$ are invertible;
2. $F$ applied to $(E, A, I)$ gives the new infections
   $\beta^* \nabla_\omega(\varepsilon I + \xi A) + \beta (I + \xi A)$ of the exposed class and $0$
   in the other two;
3. $V$ applied to $(E, A, I)$ gives the transitions $\sigma E - \Delta_\omega E$,
   $\gamma_A A - \Delta_\omega A - (1 - \theta) \sigma E$ and
   $\gamma_I I - \varepsilon \Delta_\omega I - \theta \sigma E$;
4. the basic reproduction number $R_0 = \rho(F V^{-1})$, where $\rho$ is the spectral radius, is
   $R_0 = \rho(K_{\mathrm{loc}} + K_{\mathrm{tr}})$;
5. without mobility, that is $\omega = 0$, if $\beta, \xi \ge 0$ and $0 \le \theta \le 1$, then
   $R_0 = \beta \big(\xi (1 - \theta) / \gamma_A + \theta / \gamma_I\big)$.

Items 1 to 4 need no sign conditions on $\beta$, $\xi$, $\theta$ and $k$.

Source: Derived here from the repository page [Next-generation reproduction number of an SEAIR
model on a weighted mobility graph](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/seair-epidemics-on-weighted-mobility-networks/next-generation-reproduction-number-of-an-seair-model-on-a-weighted-mobility-graph.md),
which credits [J. Ge, D. He, Z. Lin and H. Zhu, *Four-tier response system and spatial
propagation of COVID-19 in China by a network model* (Section 2 (weighted network model and
graph operators), Section 3 (next-generation matrix, reproduction number and
Theorem 3.1))][ge2020fourtier] (not read; unverified). -/
theorem r0_eq_spectralRadius_local_add_travel [Nonempty ι] (ω : ι → ι → ℝ)
    (hω : ∀ x y, 0 ≤ ω x y) (hω₀ : ∀ x, ω x x = 0) {β ξ σ θ γA γI ε k : ℝ} (hσ : 0 < σ)
    (hγA : 0 < γA) (hγI : 0 < γI) (hε : 0 ≤ ε) :
    let M : Matrix ι ι ℝ := Matrix.of ω
    let D : Matrix ι ι ℝ := diagonal fun x => ∑ y, ω y x
    let Δ : (ι → ℝ) → ι → ℝ := fun f x => ∑ y, (ω x y * f y - ω y x * f x)
    let grad : (ι → ℝ) → ι → ℝ := fun f x => ∑ y, ω x y * f y
    let V₁₁ : Matrix ι ι ℝ := σ • 1 + D - M
    let V₂₂ : Matrix ι ι ℝ := γA • 1 + D - M
    let V₃₃ : Matrix ι ι ℝ := γI • 1 + ε • (D - M)
    let F : Matrix (ι ⊕ ι ⊕ ι) (ι ⊕ ι ⊕ ι) ℝ :=
      fromBlocks 0 (fromCols ((β * ξ) • 1 + (k * β * ξ) • M) (β • 1 + (k * β * ε) • M)) 0 0
    let V : Matrix (ι ⊕ ι ⊕ ι) (ι ⊕ ι ⊕ ι) ℝ :=
      fromBlocks V₁₁ 0 (fromRows ((-((1 - θ) * σ)) • 1) ((-(θ * σ)) • 1))
        (fromBlocks V₂₂ 0 0 V₃₃)
    let Kloc : Matrix ι ι ℝ :=
      (β * σ) • ((ξ * (1 - θ)) • (V₂₂⁻¹ * V₁₁⁻¹) + θ • (V₃₃⁻¹ * V₁₁⁻¹))
    let Ktr : Matrix ι ι ℝ :=
      (k * β * σ) • ((ξ * (1 - θ)) • (M * V₂₂⁻¹ * V₁₁⁻¹) + (θ * ε) • (M * V₃₃⁻¹ * V₁₁⁻¹))
    (IsUnit V₁₁ ∧ IsUnit V₂₂ ∧ IsUnit V₃₃) ∧
    (∀ E A I : ι → ℝ, F *ᵥ Sum.elim E (Sum.elim A I) =
      Sum.elim (fun x => k * β * grad (fun y => ε * I y + ξ * A y) x + β * (I x + ξ * A x))
        0) ∧
    (∀ E A I : ι → ℝ, V *ᵥ Sum.elim E (Sum.elim A I) =
      Sum.elim (fun x => σ * E x - Δ E x)
        (Sum.elim (fun x => γA * A x - Δ A x - (1 - θ) * σ * E x)
          (fun x => γI * I x - ε * Δ I x - θ * σ * E x))) ∧
    R0 F V = (spectralRadius ℂ ((Kloc + Ktr).map (algebraMap ℝ ℂ))).toReal ∧
    ((∀ x y, ω x y = 0) → 0 ≤ β → 0 ≤ ξ → 0 ≤ θ → θ ≤ 1 →
      R0 F V = β * (ξ * (1 - θ) / γA + θ / γI)) := by
  intro M D Δ grad V₁₁ V₂₂ V₃₃ F V Kloc Ktr
  have hV₁ : IsUnit V₁₁ := by
    have h := isUnit_smul_one_add_smul ω hω hω₀ hσ zero_le_one
    rwa [one_smul, ← add_sub_assoc] at h
  have hV₂ : IsUnit V₂₂ := by
    have h := isUnit_smul_one_add_smul ω hω hω₀ hγA zero_le_one
    rwa [one_smul, ← add_sub_assoc] at h
  have hV₃ : IsUnit V₃₃ := isUnit_smul_one_add_smul ω hω hω₀ hγI hε
  have hVinv : V⁻¹ = fromBlocks V₁₁⁻¹ 0
      (fromRows (((1 - θ) * σ) • (V₂₂⁻¹ * V₁₁⁻¹)) ((θ * σ) • (V₃₃⁻¹ * V₁₁⁻¹)))
      (fromBlocks V₂₂⁻¹ 0 0 V₃₃⁻¹) :=
    inv_fromBlocks_transition V₁₁ V₂₂ V₃₃ hV₁ hV₂ hV₃ _ _
  have hK : F * V⁻¹ = fromBlocks (Kloc + Ktr)
      (fromCols ((β * ξ) • 1 + (k * β * ξ) • M) (β • 1 + (k * β * ε) • M) *
        fromBlocks V₂₂⁻¹ 0 0 V₃₃⁻¹) 0 0 := by
    rw [hVinv, fromBlocks_multiply]
    congr 1
    · rw [Matrix.zero_mul, zero_add, fromCols_mul_fromRows]
      simp only [Kloc, Ktr, add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_assoc, smul_add, smul_smul]
      module
    · simp
    · simp
    · simp
  have hR0 : R0 F V = (spectralRadius ℂ ((Kloc + Ktr).map (algebraMap ℝ ℂ))).toReal := by
    rw [R0, hK, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _),
      Matrix.map_zero _ (map_zero _), spectralRadius_fromBlocks_zero]
  refine ⟨⟨hV₁, hV₂, hV₃⟩, fun E A I => ?_, fun E A I => ?_, hR0, ?_⟩
  · funext i
    rcases i with x | x | x
    · have h : ∑ y, ω x y * (ε * I y + ξ * A y) =
          ε * ∑ y, ω x y * I y + ξ * ∑ y, ω x y * A y := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      simp only [F, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inr, fromCols_mulVec_sumElim,
        Matrix.zero_mulVec, zero_add, Pi.add_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      simp only [M, grad, Matrix.mulVec, dotProduct, Matrix.of_apply, h]
      ring
    · simp [F, fromBlocks_mulVec]
    · simp [F, fromBlocks_mulVec]
  · have hΔ : ∀ f : ι → ℝ, ∀ x, Δ f x = ∑ y, ω x y * f y - (∑ y, ω y x) * f x := fun f x => by
      simp only [Δ, Finset.sum_sub_distrib, Finset.sum_mul]
    funext i
    rcases i with x | x | x
    · simp only [V, V₁₁, D, M, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, Pi.add_apply, Pi.sub_apply,
        Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, hΔ]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      ring
    · simp only [V, V₂₂, D, M, fromBlocks_mulVec, fromRows_mulVec, Sum.elim_inr, Sum.elim_inl,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, Pi.add_apply,
        Pi.sub_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, hΔ]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      ring
    · simp only [V, V₃₃, D, M, fromBlocks_mulVec, fromRows_mulVec, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, Pi.add_apply,
        Pi.sub_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, hΔ]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      ring
  · intro hω0 hβ hξ hθ0 hθ1
    have hM : M = 0 := by ext x y; simp [M, hω0]
    have hD : D = 0 := by ext x y; simp [D, hω0]
    have hinv : ∀ c : ℝ, c ≠ 0 → (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • 1 := fun c hc =>
      Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul, inv_mul_cancel₀ hc, one_smul])
    have h₁ : V₁₁⁻¹ = σ⁻¹ • 1 := by
      rw [← hinv σ hσ.ne']; simp only [V₁₁, hM, hD, add_zero, sub_zero]
    have h₂ : V₂₂⁻¹ = γA⁻¹ • 1 := by
      rw [← hinv γA hγA.ne']; simp only [V₂₂, hM, hD, add_zero, sub_zero]
    have h₃ : V₃₃⁻¹ = γI⁻¹ • 1 := by
      rw [← hinv γI hγI.ne']; simp only [V₃₃, hM, hD, sub_zero, smul_zero, add_zero]
    have hsum : Kloc + Ktr = (β * (ξ * (1 - θ) / γA + θ / γI)) • (1 : Matrix ι ι ℝ) := by
      simp only [Kloc, Ktr, h₁, h₂, h₃, hM, Matrix.zero_mul, smul_zero, add_zero,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
      congr 1
      field_simp
    have hρ := R0_smul_one (ι := ι) (β * (ξ * (1 - θ) / γA + θ / γI)) one_pos
    rw [R0, one_smul, inv_one, Matrix.mul_one, div_one] at hρ
    rw [hR0, hsum, hρ, abs_of_nonneg]
    exact mul_nonneg hβ (add_nonneg (div_nonneg (mul_nonneg hξ (sub_nonneg.2 hθ1)) hγA.le)
      (div_nonneg hθ0 hγI.le))

omit [DecidableEq ι] in
theorem seairField_spec (ω : ι → ι → ℝ) (β ξ σ θ γA γI ε k : ℝ) (u : Fin 5 → ι → ℝ) (x : ι) :
    let Δ : (ι → ℝ) → ι → ℝ := fun f x => ∑ y, (ω x y * f y - ω y x * f x)
    let T : ℝ := k * β * ∑ y, ω x y * (ε * u 3 y + ξ * u 2 y)
    let Q : ℝ := β * u 0 x * (u 3 x + ξ * u 2 x) / (u 0 x + u 1 x + u 2 x + u 3 x + u 4 x)
    seairField ω β ξ σ θ γA γI ε k u 0 x = Δ (u 0) x - T - Q ∧
    seairField ω β ξ σ θ γA γI ε k u 1 x = Δ (u 1) x + T + Q - σ * u 1 x ∧
    seairField ω β ξ σ θ γA γI ε k u 2 x = Δ (u 2) x + (1 - θ) * σ * u 1 x - γA * u 2 x ∧
    seairField ω β ξ σ θ γA γI ε k u 3 x = ε * Δ (u 3) x + θ * σ * u 1 x - γI * u 3 x ∧
    seairField ω β ξ σ θ γA γI ε k u 4 x = Δ (u 4) x + γA * u 2 x + γI * u 3 x :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Witness: cities `0, 1` with `ω 0 1 = 1/4`, `ω 1 0 = 1`, `N* = (1, 4)`, `β = ξ = σ = ε = 1`,
-- `θ = 1/2`, `γA = γI = 2` and `k = 2`, where `ρ(Kloc + Ktr) = 217/234`, `ρ(Kloc) = 1/2` and
-- `ρ(Ktr) = 4/9`.
/-- **The reproduction number does not split over local and travel infections.** For mobility
weights $\omega(x, y)$ on finitely many cities, let $M = (\omega(x, y))$,
$D_\omega = \operatorname{diag}\big(\sum_y \omega(y, x)\big)$ and $I$ the identity matrix, put
$V_{11} = \sigma I + D_\omega - M$, $V_{22} = \gamma_A I + D_\omega - M$ and
$V_{33} = \gamma_I I + \varepsilon (D_\omega - M)$, and let

$$K_{\mathrm{loc}} = \beta \sigma \big(\xi (1 - \theta) V_{22}^{-1} V_{11}^{-1} +
\theta V_{33}^{-1} V_{11}^{-1}\big), \qquad
K_{\mathrm{tr}} = k \beta \sigma \big(\xi (1 - \theta) M V_{22}^{-1} V_{11}^{-1} +
\theta \varepsilon M V_{33}^{-1} V_{11}^{-1}\big)$$

be the local and travel matrices of the SEAIR model on the weighted mobility graph. Then there
are two cities with weights $\omega \ge 0$ and $\omega(x, x) = 0$, populations $N^* > 0$ with
balanced travel $\omega(y, x) N^*(x) = \omega(x, y) N^*(y)$, and parameters $\beta, \xi \ge 0$,
$\sigma, \gamma_A, \gamma_I > 0$, $0 \le \theta \le 1$, $0 \le \varepsilon \le 1$ and $k > 1$,
such that

$$\rho(K_{\mathrm{loc}} + K_{\mathrm{tr}}) \ne \rho(K_{\mathrm{loc}}) + \rho(K_{\mathrm{tr}}),$$

where $\rho$ is the spectral radius.

The page notes that the source splits the reproduction number $R_0$ into a sum of two spectral
radii (not read; unverified); that this split fails is the repository page's observation.

Source: Derived here from the repository page [Next-generation reproduction number of an SEAIR
model on a weighted mobility graph](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/seair-epidemics-on-weighted-mobility-networks/next-generation-reproduction-number-of-an-seair-model-on-a-weighted-mobility-graph.md),
which credits [J. Ge, D. He, Z. Lin and H. Zhu, *Four-tier response system and spatial
propagation of COVID-19 in China by a network model* (Section 2 (weighted network model and
graph operators), Section 3 (next-generation matrix, reproduction number and
Theorem 3.1))][ge2020fourtier] (not read; unverified). -/
theorem exists_spectralRadius_add_ne_add :
    ∃ (ω : Fin 2 → Fin 2 → ℝ) (Nstar : Fin 2 → ℝ) (β ξ σ θ γA γI ε k : ℝ),
      (∀ x y, 0 ≤ ω x y) ∧ (∀ x, ω x x = 0) ∧ (∀ x, 0 < Nstar x) ∧
      (∀ x y, ω y x * Nstar x = ω x y * Nstar y) ∧ 0 ≤ β ∧ 0 ≤ ξ ∧ 0 < σ ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      0 < γA ∧ 0 < γI ∧ 0 ≤ ε ∧ ε ≤ 1 ∧ 1 < k ∧
      let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ω
      let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun x => ∑ y, ω y x
      let V₁₁ : Matrix (Fin 2) (Fin 2) ℝ := σ • 1 + D - M
      let V₂₂ : Matrix (Fin 2) (Fin 2) ℝ := γA • 1 + D - M
      let V₃₃ : Matrix (Fin 2) (Fin 2) ℝ := γI • 1 + ε • (D - M)
      let Kloc : Matrix (Fin 2) (Fin 2) ℝ :=
        (β * σ) • ((ξ * (1 - θ)) • (V₂₂⁻¹ * V₁₁⁻¹) + θ • (V₃₃⁻¹ * V₁₁⁻¹))
      let Ktr : Matrix (Fin 2) (Fin 2) ℝ :=
        (k * β * σ) • ((ξ * (1 - θ)) • (M * V₂₂⁻¹ * V₁₁⁻¹) + (θ * ε) • (M * V₃₃⁻¹ * V₁₁⁻¹))
      (spectralRadius ℂ ((Kloc + Ktr).map (algebraMap ℝ ℂ))).toReal ≠
        (spectralRadius ℂ (Kloc.map (algebraMap ℝ ℂ))).toReal +
          (spectralRadius ℂ (Ktr.map (algebraMap ℝ ℂ))).toReal := by
  refine ⟨![![0, 1 / 4], ![1, 0]], ![1, 4], 1, 1, 1, 1 / 2, 2, 2, 1, 2, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num
  · intro x; fin_cases x <;> rfl
  · intro x; fin_cases x <;> norm_num
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num
  intro M D V₁₁ V₂₂ V₃₃ Kloc Ktr
  have hM : M = !![0, 1 / 4; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hD : D = !![1, 0; 0, 1 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Fin.sum_univ_two]
  have h₁ : V₁₁⁻¹ = !![5 / 9, 1 / 9; 4 / 9, 8 / 9] := by
    refine Matrix.inv_eq_left_inv ?_
    simp only [V₁₁, hM, hD]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h₂ : V₂₂⁻¹ = !![9 / 26, 1 / 26; 2 / 13, 6 / 13] := by
    refine Matrix.inv_eq_left_inv ?_
    simp only [V₂₂, hM, hD]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h₃ : V₃₃⁻¹ = !![9 / 26, 1 / 26; 2 / 13, 6 / 13] := by
    refine Matrix.inv_eq_left_inv ?_
    simp only [V₃₃, hM, hD]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hloc : Kloc = !![49 / 234, 17 / 234; 34 / 117, 50 / 117] := by
    simp only [Kloc, h₁, h₂, h₃]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have htr : Ktr = !![17 / 117, 25 / 117; 49 / 117, 17 / 117] := by
    simp only [Ktr, hM, h₁, h₂, h₃]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [spectralRadius_fin_two (Kloc + Ktr) (a := 217 / 234) (b := 0)
      (by rw [hloc, htr]; simp; norm_num) (by rw [hloc, htr]; simp; norm_num),
    spectralRadius_fin_two Kloc (a := 1 / 2) (b := 16 / 117)
      (by rw [hloc]; simp; norm_num) (by rw [hloc]; simp; norm_num),
    spectralRadius_fin_two Ktr (a := 4 / 9) (b := -2 / 13)
      (by rw [htr]; simp; norm_num) (by rw [htr]; simp; norm_num)]
  norm_num [abs_of_pos, abs_of_neg]

omit [DecidableEq ι] in
/-- **Equilibrium and conservation of the total population.** For the SEAIR model on a weighted
mobility graph with weights $\omega(x, y)$ and any parameters, write $N^{\mathrm{tot}}$ for the
total population $\sum_x \big(S(x) + E(x) + A(x) + I(x) + R(x)\big)$ of a state and
$(N^*, 0, 0, 0, 0)$ for the disease-free state with populations $N^*$. Then:
1. under balanced travel $\omega(y, x) N^*(x) = \omega(x, y) N^*(y)$, the state
   $(N^*, 0, 0, 0, 0)$ is an equilibrium;
2. the components of the vector field sum to $0$ over all compartments and cities;
3. along every forward solution $u$, $N^{\mathrm{tot}}(u(t)) = N^{\mathrm{tot}}(u(0))$ for all
   $t \ge 0$;
4. a forward solution $u$ converging to $(N^*, 0, 0, 0, 0)$ has
   $N^{\mathrm{tot}}(u(0)) = \sum_x N^*(x)$;
5. so if $\sum_x N^*(x) > 0$, a forward solution with nonnegative initial data and
   $S(\cdot, 0) = 2 N^*$ does not converge to $(N^*, 0, 0, 0, 0)$.

A forward solution is a curve that solves the system at every time $t \ge 0$. Item 5 is the
repository page's observation that a solution need not approach $(N^*, 0, 0, 0, 0)$ unless every
city $x$ starts with total population $N^*(x)$, a condition the page attributes to the source as
(A1) (not read; unverified).

Source: Derived here from the repository page [Next-generation reproduction number of an SEAIR
model on a weighted mobility graph](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/seair-epidemics-on-weighted-mobility-networks/next-generation-reproduction-number-of-an-seair-model-on-a-weighted-mobility-graph.md),
which credits [J. Ge, D. He, Z. Lin and H. Zhu, *Four-tier response system and spatial
propagation of COVID-19 in China by a network model* (Section 2 (weighted network model and
graph operators), Section 3 (next-generation matrix, reproduction number and
Theorem 3.1))][ge2020fourtier] (not read; unverified). -/
theorem seairField_total_conserved (ω : ι → ι → ℝ) (β ξ σ θ γA γI ε k : ℝ) :
    let f := seairField ω β ξ σ θ γA γI ε k
    let total : (Fin 5 → ι → ℝ) → ℝ := fun v => ∑ c, ∑ x, v c x
    let dfe : (ι → ℝ) → Fin 5 → ι → ℝ := fun Nstar => ![Nstar, 0, 0, 0, 0]
    (∀ Nstar : ι → ℝ, (∀ x y, ω y x * Nstar x = ω x y * Nstar y) → f (dfe Nstar) = 0) ∧
    (∀ v, total (f v) = 0) ∧
    (∀ u : ℝ → Fin 5 → ι → ℝ, IsForwardSolution f u → ∀ t, 0 ≤ t → total (u t) = total (u 0)) ∧
    (∀ (Nstar : ι → ℝ) (u : ℝ → Fin 5 → ι → ℝ), IsForwardSolution f u →
      Tendsto u atTop (𝓝 (dfe Nstar)) → total (u 0) = ∑ x, Nstar x) ∧
    (∀ (Nstar : ι → ℝ) (u : ℝ → Fin 5 → ι → ℝ), IsForwardSolution f u → 0 < ∑ x, Nstar x →
      (∀ c, 0 ≤ u 0 c) → u 0 0 = (2 : ℝ) • Nstar → ¬ Tendsto u atTop (𝓝 (dfe Nstar))) := by
  intro f total dfe
  have hΔ : ∀ g : ι → ℝ, ∑ x, ∑ y, (ω x y * g y - ω y x * g x) = 0 := fun g => by
    simp only [Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm]
  have hfield : ∀ v, total (f v) = 0 := by
    intro v
    have hpt : ∀ x, ∑ c, f v c x = ∑ y, (ω x y * v 0 y - ω y x * v 0 x) +
        ∑ y, (ω x y * v 1 y - ω y x * v 1 x) + ∑ y, (ω x y * v 2 y - ω y x * v 2 x) +
        ε * ∑ y, (ω x y * v 3 y - ω y x * v 3 x) + ∑ y, (ω x y * v 4 y - ω y x * v 4 x) := by
      intro x
      simp only [f, seairField, Fin.sum_univ_five]
      simp
      ring
    simp only [total]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => hpt x]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hΔ]
    ring
  have hconst : ∀ u : ℝ → Fin 5 → ι → ℝ, IsForwardSolution f u →
      ∀ t, 0 ≤ t → total (u t) = total (u 0) := by
    intro u hu t ht
    have hder : ∀ s, 0 ≤ s → HasDerivAt (fun s => total (u s)) 0 s := by
      intro s hs
      have hc : ∀ c x, HasDerivAt (fun s => u s c x) (f (u s) c x) s := fun c x =>
        hasDerivAt_pi.1 (hasDerivAt_pi.1 (hu s hs) c) x
      have h2 : HasDerivAt (fun s => ∑ c, ∑ x, u s c x) (∑ c, ∑ x, f (u s) c x) s :=
        HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun x _ => hc c x
      rw [show (∑ c, ∑ x, f (u s) c x) = 0 from hfield (u s)] at h2
      exact h2
    exact constant_of_has_deriv_right_zero (f := fun s => total (u s))
      (fun s hs => (hder s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hder s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have hcont : Continuous total :=
    continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun x _ =>
      (continuous_apply x).comp (continuous_apply c)
  have hlim : ∀ (Nstar : ι → ℝ) (u : ℝ → Fin 5 → ι → ℝ), IsForwardSolution f u →
      Tendsto u atTop (𝓝 (dfe Nstar)) → total (u 0) = ∑ x, Nstar x := by
    intro Nstar u hu hT
    have h1 : Tendsto (fun t => total (u t)) atTop (𝓝 (total (dfe Nstar))) :=
      (hcont.tendsto _).comp hT
    have h2 : Tendsto (fun t => total (u t)) atTop (𝓝 (total (u 0))) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨0, fun t ht => (hconst u hu t ht).symm⟩)
    rw [tendsto_nhds_unique h2 h1]
    simp [total, dfe, Fin.sum_univ_five]
  refine ⟨fun Nstar hbal => ?_, hfield, hconst, hlim, ?_⟩
  · funext c x
    fin_cases c
    · simp only [f, dfe, seairField]
      simp only [Fin.isValue, cons_val', Pi.zero_apply, cons_val_fin_one, cons_val_zero,
        Finset.sum_sub_distrib, cons_val, cons_val_one, mul_zero, add_zero, Finset.sum_const_zero,
        sub_zero, zero_div, sub_self, Fin.zero_eta]
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun y _ => (hbal x y).symm
    all_goals simp [f, dfe, seairField]
  · intro Nstar u hu hpos hnn h0 hT
    have h := hlim Nstar u hu hT
    have hnn' : ∀ c, 0 ≤ ∑ x, u 0 c x := fun c => Finset.sum_nonneg fun x _ => hnn c x
    have htot : total (u 0) = 2 * ∑ x, Nstar x + ∑ x, u 0 1 x + ∑ x, u 0 2 x +
        ∑ x, u 0 3 x + ∑ x, u 0 4 x := by
      simp only [total, Fin.sum_univ_five, h0, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    linarith [hnn' 1, hnn' 2, hnn' 3, hnn' 4]

omit [DecidableEq ι] in
-- Negation of the page's global-stability clause: a forward solution with nonnegative initial
-- data, along which `A, I ≥ 0`, that converges to `(N*, 0, 0, 0, 0)` has `R(·, 0) = 0` and
-- `E = A = I = 0` at all times `t ≥ 0`.
theorem seairField_infection_free_of_tendsto (ω : ι → ι → ℝ) {β ξ σ θ γA γI ε k : ℝ}
    (hσ : 0 < σ) (hγA : 0 < γA) (hγI : 0 < γI) (Nstar : ι → ℝ) (u : ℝ → Fin 5 → ι → ℝ)
    (hu : IsForwardSolution (seairField ω β ξ σ θ γA γI ε k) u) (h0 : ∀ c, 0 ≤ u 0 c)
    (hAI : ∀ t, 0 ≤ t → 0 ≤ u t 2 ∧ 0 ≤ u t 3)
    (hT : Tendsto u atTop (𝓝 ![Nstar, 0, 0, 0, 0])) :
    u 0 4 = 0 ∧ ∀ t, 0 ≤ t → u t 1 = 0 ∧ u t 2 = 0 ∧ u t 3 = 0 := by
  have hΔ : ∀ g : ι → ℝ, ∑ x, ∑ y, (ω x y * g y - ω y x * g x) = 0 := fun g => by
    simp only [Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm]
  have hd0 : ∀ {g : ℝ → ℝ} {d t : ℝ}, HasDerivAt g d t → (∀ s, t ≤ s → g s = 0) → d = 0 :=
    fun hg hz => (uniqueDiffWithinAt_Ici _).eq_deriv _ hg.hasDerivWithinAt
      ((hasDerivWithinAt_const _ (Set.Ici _) (0 : ℝ)).congr (fun s hs => hz s hs) (hz _ le_rfl))
  have hc : ∀ s, 0 ≤ s → ∀ c x,
      HasDerivAt (fun s => u s c x) (seairField ω β ξ σ θ γA γI ε k (u s) c x) s :=
    fun s hs c x => hasDerivAt_pi.1 (hasDerivAt_pi.1 (hu s hs) c) x
  have hR : ∀ s, 0 ≤ s → HasDerivAt (fun s => ∑ x, u s 4 x)
      (γA * ∑ x, u s 2 x + γI * ∑ x, u s 3 x) s := by
    intro s hs
    have h : HasDerivAt (fun s => ∑ x, u s 4 x)
        (∑ x, seairField ω β ξ σ θ γA γI ε k (u s) 4 x) s :=
      HasDerivAt.fun_sum fun x _ => hc s hs 4 x
    convert h using 1
    simp only [seairField]
    simp only [Matrix.cons_val, Finset.sum_add_distrib, hΔ, ← Finset.mul_sum]
    ring
  have hmono : MonotoneOn (fun s => ∑ x, u s 4 x) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs => (hR s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hR s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
    have h := hAI s (interior_subset hs)
    exact add_nonneg (mul_nonneg hγA.le (Finset.sum_nonneg fun x _ => h.1 x))
      (mul_nonneg hγI.le (Finset.sum_nonneg fun x _ => h.2 x))
  have hlim : Tendsto (fun s => ∑ x, u s 4 x) atTop (𝓝 0) := by
    have hcont : Continuous fun v : Fin 5 → ι → ℝ => ∑ x, v 4 x :=
      continuous_finsetSum _ fun x _ => (continuous_apply x).comp (continuous_apply 4)
    simpa [Function.comp_def] using (hcont.tendsto _).comp hT
  have hR0 : 0 ≤ ∑ x, u 0 4 x := Finset.sum_nonneg fun x _ => h0 4 x
  have hzero : ∀ t, 0 ≤ t → ∑ x, u t 4 x = 0 := fun t ht =>
    le_antisymm (ge_of_tendsto hlim (eventually_atTop.2 ⟨t, fun s hs =>
      hmono ht (le_trans ht hs) hs⟩)) (le_trans hR0 (hmono le_rfl ht ht))
  have hAI0 : ∀ t, 0 ≤ t → u t 2 = 0 ∧ u t 3 = 0 := by
    intro t ht
    have hd := hd0 (hR t ht) fun s hs => hzero s (le_trans ht hs)
    have hA : 0 ≤ ∑ x, u t 2 x := Finset.sum_nonneg fun x _ => (hAI t ht).1 x
    have hI : 0 ≤ ∑ x, u t 3 x := Finset.sum_nonneg fun x _ => (hAI t ht).2 x
    have hA0 : ∑ x, u t 2 x = 0 := by
      nlinarith [mul_nonneg hγA.le hA, mul_nonneg hγI.le hI]
    have hI0 : ∑ x, u t 3 x = 0 := by
      nlinarith [mul_nonneg hγA.le hA, mul_nonneg hγI.le hI]
    exact ⟨funext fun x => (Finset.sum_eq_zero_iff_of_nonneg fun y _ => (hAI t ht).1 y).1 hA0 x
        (Finset.mem_univ x),
      funext fun x => (Finset.sum_eq_zero_iff_of_nonneg fun y _ => (hAI t ht).2 y).1 hI0 x
        (Finset.mem_univ x)⟩
  refine ⟨funext fun x => (Finset.sum_eq_zero_iff_of_nonneg fun y _ => h0 4 y).1
      (hzero 0 le_rfl) x (Finset.mem_univ x), fun t ht => ⟨?_, (hAI0 t ht).1, (hAI0 t ht).2⟩⟩
  funext x
  have hA' := hd0 (hc t ht 2 x) fun s hs =>
    congrFun (hAI0 s (le_trans ht hs)).1 x
  have hI' := hd0 (hc t ht 3 x) fun s hs =>
    congrFun (hAI0 s (le_trans ht hs)).2 x
  obtain ⟨h2, h3⟩ := hAI0 t ht
  have k2 : seairField ω β ξ σ θ γA γI ε k (u t) 2 x = (1 - θ) * σ * u t 1 x := by
    simp [seairField, h2]
  have k3 : seairField ω β ξ σ θ γA γI ε k (u t) 3 x = θ * σ * u t 1 x := by
    simp [seairField, h3]
  rw [k2] at hA'
  rw [k3] at hI'
  have hE : σ * u t 1 x = 0 := by linear_combination hA' + hI'
  exact (mul_eq_zero.1 hE).resolve_left hσ.ne'

end Domains.Biology.Epidemiology.SEAIRMobilityNetwork
