/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.KruskalUniqueness

/-!
# Latent class models

The latent class model `M(r; k_1, …, k_p)` has a hidden variable with `r` classes and `p`
observed variables, conditionally independent given the class, with `k_j` states. Its parameters
are the class proportions `π` (a probability vector) and, for each `j`, an `r × k_j` matrix
`M_j` with stochastic rows; the joint distribution is
`P(x_1, …, x_p) = ∑_i π_i ∏_j M_j(i, x_j)`.

**Theorem 4** (Allman–Matias–Rhodes 2009). If the observed variables have a tripartition
`S_1 ⊔ S_2 ⊔ S_3` into nonempty parts with `κ_t = ∏_{j ∈ S_t} k_j` and
`min(r, κ_1) + min(r, κ_2) + min(r, κ_3) ≥ 2r + 2`, then the parameters of `M(r; k_1, …, k_p)`
are generically identifiable up to label swapping.

Generically identifiable means: identifiability holds outside the zero set of some polynomial in
the parameters that does not vanish identically on the parameter space. Theorem 4 is proved by
applying Kruskal's uniqueness theorem to three agglomerated variables, so only the latent class
model, its coordinates and identifiability up to label swapping are defined here. The paper's
variant with fixed positive class proportions, its hidden Markov model result (Theorem 6, whose
treatment of the initial distribution is not reproduced here), and its results for random graph
mixtures and nonparametric mixtures (Theorems 7-9) are not stated.

## References

* [E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure
  models with many observed variables* (Theorem 4)][allman2009identifiability]
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.KruskalIdentifiabilityWanted

variable {r : ℕ}

/-- **Parameters of a finite latent-class model.** A point of `M(r; k₁, …, kₚ)` consists of
nonnegative class proportions `π` summing to one and, for every observed variable `j`, a matrix
`M j` whose `r` nonnegative rows of length `k j` each sum to one. Allman–Matias–Rhodes take the
class proportions in `(0, 1)^r`; this structure permits zero proportions while retaining
normalization.

Source: [E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent
structure models with many observed variables* (§3, (1), pp. 9–10)][allman2009identifiability]. -/
structure LatentClassParams (r p : ℕ) (k : Fin p → ℕ) where
  /-- The class proportions. -/
  π : Fin r → ℝ
  /-- The conditional distribution of observed variable `j` given each class. -/
  M : (j : Fin p) → Fin r → Fin (k j) → ℝ
  π_nonneg : ∀ i, 0 ≤ π i
  π_sum : ∑ i, π i = 1
  M_nonneg : ∀ j i u, 0 ≤ M j i u
  M_sum : ∀ j i, ∑ u, M j i u = 1

namespace LatentClassParams

variable {p : ℕ} {k : Fin p → ℕ}

/-- **Joint distribution of a latent-class parameter.** At an observed state `x`,
`P.joint x = ∑ i, P.π i * ∏ j, P.M j i (x j)`.

Source: [E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent
structure models with many observed variables* (§3, (1), pp. 9–10)][allman2009identifiability]. -/
noncomputable def joint (P : LatentClassParams r p k) (x : (j : Fin p) → Fin (k j)) : ℝ :=
  ∑ i, P.π i * ∏ j, P.M j i (x j)

/-- **Coordinates of a latent-class parameter.** This function records the `r` class proportions
and every conditional probability `P.M j i u` in one real-valued coordinate family.

Source: introduced here. -/
def coords (P : LatentClassParams r p k) : Fin r ⊕ (Σ j : Fin p, Fin r × Fin (k j)) → ℝ :=
  Sum.elim P.π fun e => P.M e.1 e.2.1 e.2.2

/-- **Identifiability up to label swapping at a parameter.** `P` is identifiable when every
`P'` with the same joint distribution is obtained by one permutation `σ` of the `r` classes:
`P'.π i = P.π (σ i)` and `P'.M j i u = P.M j (σ i) u` for all `i`, `j`, and `u`.

Source: [E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent
structure models with many observed variables* (§2, p. 3; §3, p. 10)][allman2009identifiability]. -/
def IsIdentifiableAt (P : LatentClassParams r p k) : Prop :=
  ∀ P' : LatentClassParams r p k, P'.joint = P.joint →
    ∃ σ : Equiv.Perm (Fin r), ∀ i, P'.π i = P.π (σ i) ∧ ∀ j u, P'.M j i u = P.M j (σ i) u

end LatentClassParams

end WantedExt.Biology.ComputationalBiology.KruskalIdentifiabilityWanted
