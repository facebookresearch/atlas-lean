/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.NNReal.Defs

/-! # Generic identifiability of the multitype pure-birth tree model -/

@[expose] public section

namespace WantedExt.Biology.MultitypePureBirthIdentifiabilityWanted

open scoped BigOperators NNReal

/-- The matrix with columns `1, U 1, …, U^(m - 1) 1`, indexed by `Fin m`. -/
noncomputable def krylovMatrix {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i k => ((U ^ k.val).mulVec (fun _ => 1)) i

/-- The edge-length CDF for initial type `i` at nonnegative time `t`, where
`U = S - diag(λ)`: the `i`th entry of `1 - exp(t U) 1`. -/
noncomputable def edgeLengthCDF {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ≥0) (i : Fin m) : ℝ :=
  1 - (NormedSpace.exp ((t : ℝ) • U)).mulVec (fun _ => 1) i

/-- The value $\sum_i \sum_j u_i P_{ij}(t_0) F_j(t_1) F_j(t_2)$ for the rates $\lambda$, a matrix
$S$, a vector $u$ and times $t_0, t_1, t_2 \ge 0$, where $U = S - \operatorname{diag}(\lambda)$,
$P(t_0) = (\exp(t_0 U) - I)\, U^{-1} \operatorname{diag}(\lambda)$ with $U^{-1}$ taken as $0$ when
$U$ is singular, and $F_j(t) = (1 - \exp(tU)\mathbf 1)_j$ is the edge-length CDF.
For $\lambda_i > 0$, positive off-diagonal switching rates with zero row sums, and $u$ the
positive normalized leading left eigenvector of $S + \operatorname{diag}(\lambda)$, this is the
limiting joint CDF of the residual parental lifetime and the two daughter lifetimes (edge chosen
uniformly at depth $T/2$, daughters untruncated at depth $T$, $T \to \infty$); Dragomir, Allman
and Rhodes, Lemma 5.3. -/
noncomputable def nodeCDF {m : ℕ} (rates : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (t₀ t₁ t₂ : ℝ≥0) : ℝ :=
  let U := S - Matrix.diagonal rates
  let P := (NormedSpace.exp ((t₀ : ℝ) • U) - 1) * U⁻¹ * Matrix.diagonal rates
  ∑ i, ∑ j, u i * P i j * edgeLengthCDF U t₁ j * edgeLengthCDF U t₂ j

/-- **Generic identifiability of the multitype pure-birth tree model.** Fix a finite nonempty
set of `m` types. Suppose all speciation rates are positive and pairwise distinct, all
off-diagonal switching rates are positive, the switching generator has zero row sums,
and the matrix with columns `1, U 1, …, U^(m - 1) 1`, for `U = S - diag(λ)`, is nonsingular.
Then equality of the limiting three-edge CDFs implies that both `λ` and `S` agree under
one permutation of type labels. The comparison model has the same type count and positive
speciation and off-diagonal switching rates; no distinctness or Krylov nonsingularity is
assumed for it.

The frequency vectors are positive, sum to one, and are left eigenvectors of
`A = S + diag(λ)` (respectively of the comparison matrix). Positivity selects the leading
eigenvector uniquely under the switching assumptions, as in Lemma 4.4 of the source.
The root-type distribution does not enter the limiting CDF and is not identified.
Nonnegative real times specify the full CDF on its support.

Source: D. Dragomir, E. S. Allman and J. A. Rhodes, "Parameter Identifiability of a Multitype
Pure-Birth Model of Speciation", Journal of Computational Biology 30 (2023), 277–292,
https://doi.org/10.1089/cmb.2022.0330; arXiv:2206.09057, Theorem 5.6, with Propositions
3.3–3.4, Lemma 4.4 and Lemma 5.3. -/
public theorem_wanted identifiable_of_generic {m : ℕ} (hm : 0 < m)
    (rates rates' : Fin m → ℝ) (S S' : Matrix (Fin m) (Fin m) ℝ)
    (u u' : Fin m → ℝ)
    (h_rates_pos : ∀ i, 0 < rates i) (hS_pos : ∀ i j, i ≠ j → 0 < S i j)
    (hS_rows : ∀ i, ∑ j, S i j = 0)
    (h_rates_distinct : Function.Injective rates)
    (hK : (krylovMatrix (S - Matrix.diagonal rates)).det ≠ 0)
    (hu_pos : ∀ i, 0 < u i) (hu_sum : ∑ i, u i = 1)
    (hu_eigen : ∃ ω : ℝ, Matrix.vecMul u (S + Matrix.diagonal rates) = ω • u)
    (h_rates'_pos : ∀ i, 0 < rates' i) (hS'_pos : ∀ i j, i ≠ j → 0 < S' i j)
    (hS'_rows : ∀ i, ∑ j, S' i j = 0)
    (hu'_pos : ∀ i, 0 < u' i) (hu'_sum : ∑ i, u' i = 1)
    (hu'_eigen : ∃ ω' : ℝ, Matrix.vecMul u' (S' + Matrix.diagonal rates') = ω' • u')
    (hG : ∀ t₀ t₁ t₂ : ℝ≥0, nodeCDF rates S u t₀ t₁ t₂ = nodeCDF rates' S' u' t₀ t₁ t₂) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ i, rates' i = rates (σ i)) ∧ (∀ i j, S' i j = S (σ i) (σ j))

end WantedExt.Biology.MultitypePureBirthIdentifiabilityWanted
