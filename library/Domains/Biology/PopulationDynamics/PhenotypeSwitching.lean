/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PhenotypicProportions
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Logic.Relation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Phenotype switching in a Markov environment

The population equation, log growth and two-phenotype fraction dynamics between environment
jumps, and the finite-time variance per unit time. Both rate matrices use source rows.
The first phenotype in the two-type model has index `0`.

The model follows the ATLAS page on growth-rate variance of a phenotype-switching population
in a Markov environment. The pathwise identities are derived here.
-/

@[expose] public section

namespace Domains.Biology.PopulationDynamics.PhenotypeSwitching

open Matrix ProbabilityTheory
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.PhenotypicProportions (proportions)

variable {X S : Type*} [Fintype X] [Fintype S]

/-- A population path in a Markov environment. On finite phenotype and environment sets,
$Q$ and $K$ are respectively the blind switching and environment rate matrices, with
nonnegative off-diagonal entries, zero row sums and positive-rate paths between all pairs
of states. Starting at environment $s_0$, a sequence of jump maps and clocks determines the
path $s(t)$ of $K$ (the random input has law `ctmcInputMeasure`). For nonnegative times the
real sizes $N_x$ are continuous and nonnegative with positive total. Strictly between successive
jump times, starting with time zero, they satisfy

$$
N'_x(t) = k(s(t),x) N_x(t) + \sum_y N_y(t) Q_{yx}.
$$

The real growth rates $k$ can have either sign. The diagonal term is loss to other phenotypes.
This condition is on one input sequence; it asserts no law for that sequence and imposes no
ODE at jumps or after explosion. An empty phenotype set cannot have positive total. -/
structure IsPopulationPath (Q : Matrix X X ℝ) (K : Matrix S S ℝ) (k : S → X → ℝ)
    (s₀ : S) (ω : ℕ → (S → S) × ℝ) (N : ℝ → X → ℝ) : Prop where
  switching : IsRateMatrix Q
  environment : IsRateMatrix K
  switching_irreducible : ∀ x y, Relation.ReflTransGen (fun i j => 0 < Q i j) x y
  environment_irreducible : ∀ a b, Relation.ReflTransGen (fun i j => 0 < K i j) a b
  continuousOn : ContinuousOn N (Set.Ici 0)
  nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ N t x
  total_pos : ∀ t, 0 ≤ t → 0 < ∑ x, N t x
  flow : ∀ (t : ℝ≥0) (n : ℕ), ctmcJumpTime K s₀ ω n < t →
    (t : ℝ≥0∞) < ctmcJumpTime K s₀ ω (n + 1) → ∀ x,
      HasDerivAt (fun u => N u x)
        (k (ctmcPath K s₀ ω t) x * N t x + (N t ᵥ* Q) x) (t : ℝ)

/-- **Finite-time growth variance per unit time.** For a finite discrete environment with
rate matrix $K$ and real sizes indexed by its jump inputs $ω$, time and finitely many
phenotypes, put $M(ω,t) = \sum_x N_x(ω,t)$. At a real horizon $T$ this is
$\operatorname{Var}(\log(M(ω,T)/M(ω,0)))/T$ under the input law of $K$. The population
interpretation uses solutions with positive totals, $T>0$ and square-integrable log ratio.
The expression also accepts arbitrary sizes, even an empty sum: division by zero and
$\log 0$ give zero, the real logarithm uses absolute values, and real variance converts
an infinite integral of squared deviations to zero. -/
noncomputable def varianceRate [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {K : Matrix S S ℝ} (hK : IsRateMatrix K) (N : (ℕ → (S → S) × ℝ) → ℝ → X → ℝ)
    (T : ℝ) : ℝ :=
  variance (fun ω => Real.log ((∑ x, N ω T x) / ∑ x, N ω 0 x)) (ctmcInputMeasure hK) / T

/-- **Cancellation of switching flows.** For any finite phenotype set, any real sizes $m_y$
and any switching rate matrix $Q$ (nonnegative off the diagonal with zero row sums), the
net switching terms $\sum_y m_y Q_{yx}$ sum to zero over $x$, also for the empty set. -/
theorem sum_switching_eq_zero {Q : Matrix X X ℝ} (hQ : IsRateMatrix Q) (m : X → ℝ) :
    ∑ x, (m ᵥ* Q) x = 0 := by
  rw [← dotProduct_one, ← dotProduct_mulVec, hQ.mulVec_one, dotProduct_zero]

namespace IsPopulationPath

variable {Q : Matrix X X ℝ} {K : Matrix S S ℝ} {k : S → X → ℝ}
  {s₀ : S} {ω : ℕ → (S → S) × ℝ} {N : ℝ → X → ℝ} {t : ℝ≥0} {n : ℕ}

private theorem hasDerivAt_total (h : IsPopulationPath Q K k s₀ ω N)
    (hl : ctmcJumpTime K s₀ ω n < t) (hr : (t : ℝ≥0∞) < ctmcJumpTime K s₀ ω (n + 1)) :
    HasDerivAt (fun u => ∑ x, N u x) (k (ctmcPath K s₀ ω t) ⬝ᵥ N t) (t : ℝ) := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => h.flow t n hl hr x
  rw [Finset.sum_add_distrib, sum_switching_eq_zero h.switching, add_zero] at hd
  exact hd

/-- **Logarithmic growth between jumps.** On a population path with finite phenotype and
state sets, at any time strictly inside a holding interval of the environment chain, the
logarithm of the positive total size has derivative $\sum_x k(s(t),x)\phi_x(t)$, where
$\phi_x(t)=N_x(t)/\sum_y N_y(t)$ is the share of phenotype $x$. -/
theorem hasDerivAt_log_total (h : IsPopulationPath Q K k s₀ ω N)
    (hl : ctmcJumpTime K s₀ ω n < t) (hr : (t : ℝ≥0∞) < ctmcJumpTime K s₀ ω (n + 1)) :
    HasDerivAt (fun u => Real.log (∑ x, N u x))
      (k (ctmcPath K s₀ ω t) ⬝ᵥ proportions N t) (t : ℝ) := by
  rw [proportions, dotProduct_smul, smul_eq_mul, ← div_eq_inv_mul]
  exact (h.hasDerivAt_total hl hr).log (h.total_pos t t.coe_nonneg).ne'

/-- **Two-phenotype flow.** On a population path with phenotypes $0,1$ and any finite
set of environments, let $p=N_0/(N_0+N_1)$ and $d=k(s(t),0)-k(s(t),1)$. Strictly inside
any holding interval of the environment chain the first share has derivative
$d p(1-p)-Q_{01}p+Q_{10}(1-p)$, with $Q_{ij}$ the rate from $i$ to $j$. This includes
zero shares and either sign of the growth difference. -/
theorem hasDerivAt_first_fraction {Q : Matrix (Fin 2) (Fin 2) ℝ} {k : S → Fin 2 → ℝ}
    {N : ℝ → Fin 2 → ℝ} (h : IsPopulationPath Q K k s₀ ω N)
    (hl : ctmcJumpTime K s₀ ω n < t) (hr : (t : ℝ≥0∞) < ctmcJumpTime K s₀ ω (n + 1)) :
    let p := proportions N t 0
    let s := ctmcPath K s₀ ω t
    HasDerivAt (fun u => proportions N u 0)
      ((k s 0 - k s 1) * p * (1 - p) - Q 0 1 * p + Q 1 0 * (1 - p)) (t : ℝ) := by
  have ht := (h.total_pos t t.coe_nonneg).ne'
  have hd := (h.flow t n hl hr 0).fun_div (h.hasDerivAt_total hl hr) ht
  have hrow := h.switching.sum_row 0
  rw [Fin.sum_univ_two] at hrow
  simp only [proportions, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  convert hd using 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, eq_neg_of_add_eq_zero_left hrow] at ht ⊢
  field_simp
  ring

end IsPopulationPath

end Domains.Biology.PopulationDynamics.PhenotypeSwitching
