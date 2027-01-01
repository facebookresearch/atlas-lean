/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.NonlinearDecompositionPrinciple

/-!
# Local existence for the decomposed compartmental system

For a `CompartmentalSystem` of
`Domains.Biology.Dynamics.NonlinearDecompositionPrinciple`, `exists_decomposedSolution`: the
decomposed system has a local solution through every initial time and storage (Theorem 3 of
arXiv:1811.11885v5). The uniqueness half of Theorem 3, the uniqueness for the original system and
`x = X̲ 1 + X 1` (Theorem 4, item 2) are proved in the `Domains` module.

## References

* H. Coskun, *Nonlinear decomposition principle and fundamental matrix solutions for dynamic
  compartmental systems*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 6553-6605,
  <https://doi.org/10.3934/dcdsb.2019155>; read as arXiv:1811.11885v5 (the latest version,
  September 2019), Section 2.3 (Theorem 3).
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.NonlinearDecompositionPrincipleWanted

open Set
open Domains.Biology.Dynamics.NonlinearDecompositionPrinciple

variable {n : ℕ} (S : CompartmentalSystem n)

/-- **Local existence for the decomposed system** (Theorem 3 of the preprint): for every initial
time `t₀ ∈ I` and storage `x₀ ∈ Ω` there is `r > 0` such that the decomposed system has a solution
on `(t₀ - r, t₀ + r) ⊆ I`. The uniqueness is `decomposedSolution_unique`.

Source: Coskun (2019), Theorem 3 (numbering of arXiv:1811.11885v5), which applies Picard's theorem
to the decomposed vector field. The preprint writes "a positive integer `r > 0`". The statement
follows from `ode_maximal_solution_exit_compact` (`MathlibExt.Analysis.ODE.MaximalSolution`)
applied to the decomposed field on the open set `{(t, Y, W) | t ∈ I, ∑_k (Y_k + W_k) ∈ Ω}`, whose
continuity is `IsRegular.1` and whose local Lipschitz bound is the `LocallyBddLip` calculus of the
`Domains` module. -/
theorem_wanted exists_decomposedSolution {t₀ : ℝ} (ht₀ : t₀ ∈ S.I) {x₀ : State n}
    (hx₀ : x₀ ∈ S.Ω) :
    ∃ r > 0, Ioo (t₀ - r) (t₀ + r) ⊆ S.I ∧
      ∃ Y W : Fin n → ℝ → State n,
        IsDecomposedSolution S 1 1 t₀ x₀ (Ioo (t₀ - r) (t₀ + r)) Y W

end WantedExt.Biology.Dynamics.NonlinearDecompositionPrincipleWanted
