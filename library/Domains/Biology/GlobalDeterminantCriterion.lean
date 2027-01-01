/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.MultistationarityDegreeUniqueness
public import Domains.Biology.GlobalDeterminantCriterion.Euclidean
public import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanPair.FlowHomotopy

/-!
# The global determinant criterion

For an admissible reaction system with a row-reduced conservation matrix, a dissipative semiflow
and no boundary equilibria in the classes with positive points, if `det M(x)` has the sign
`(-1)^rank(N)` at every positive point, then every such class has exactly one positive
equilibrium, and it is nondegenerate.

## References

* [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
  multistationarity* (main text, Eqs. (2)–(6), Theorem 1 and Corollary
  1)][conradi2017multistationarity]
-/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.GlobalDeterminantCriterionWanted

open WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted

/-- **Global determinant criterion**: for an admissible reaction system with a row-reduced
conservation matrix `W` and pivots `piv`, assume the semiflow is dissipative and every class
`P_c` whose positive part is nonempty has no boundary equilibria. If
`sign det M(x) = (-1)^rank(N)` at every strictly positive point, then every such class contains
exactly one positive equilibrium, and it is nondegenerate.

Source: C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, "Identifying parameter regions for
multistationarity", PLoS Computational Biology 13 (2017), e1005751, Eqs. (2)-(6), Theorem 1
and Corollary 1, https://doi.org/10.1371/journal.pcbi.1005751. -/
public theorem existsUnique_equilibrium_in_every_class {n ℓ d : ℕ}
    (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation G.N W piv) (hdiss : G.Dissipative W)
    (hbd : ∀ c : Fin d → ℝ, (posClassSet W c).Nonempty →
      ∀ x ∈ classSet W c, (∃ i, x i = 0) → G.f x ≠ 0)
    (hsign : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
      SignType.sign (G.M W piv x).det = (-1) ^ G.N.rank) :
    ∀ c : Fin d → ℝ, (posClassSet W c).Nonempty →
      (∃! x, x ∈ posClassSet W c ∧ G.f x = 0) ∧
        ∀ x ∈ posClassSet W c, G.f x = 0 → G.Nondegenerate x := by
  intro c hc
  exact existsUnique_equilibrium G hG W piv hW c hc hdiss (hbd c hc) fun x hx _ => hsign x hx.1

end WantedExt.Biology.GlobalDeterminantCriterionWanted
