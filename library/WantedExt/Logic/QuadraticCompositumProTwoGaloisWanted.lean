/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KrullTopology
public import WantedExt.GroupTheory.FreeProPFixedSubgroupKourovka12Problem70Wanted

@[expose] public section

namespace WantedExt.Logic.QuadraticCompositumProTwoGaloisWanted

open MathlibExt.GroupTheory.FreeProPFixedSubgroupKourovka12Problem70Wanted

/-- **The compositum of all quadratic fields is a pro-$2$ Galois extension of the rationals.**
Fix an algebraic closure $\Omega$ of $\mathbb{Q}$. Let $\mathbb{Q}^{(2)}$ be the compositum
of all intermediate fields $F$ in $\Omega$ with $[F:\mathbb{Q}] \le 2$. Then
$\mathbb{Q}^{(2)}/\mathbb{Q}$ is Galois, and its Galois group with the Krull topology is
a pro-$2$ group. The assumption that $\Omega$ is an algebraic closure of $\mathbb{Q}$ restricts the
fields considered; the statement's terms do not use it.

Source: C. Martínez-Ranero, J. Utreras and C. R. Videla, *Undecidability of $\mathbb{Q}^{(2)}$*,
Proceedings of the American Mathematical Society 148 (2020), 961–964, doi:10.1090/proc/14849. -/
public theorem_wanted quadraticCompositum_isGalois_and_isProTwo
    (Ω : Type) [Field Ω] [Algebra ℚ Ω] [_hΩ : IsAlgClosure ℚ Ω] :
    let L : IntermediateField ℚ Ω :=
      IntermediateField.adjoin ℚ
        {x : Ω | ∃ F : IntermediateField ℚ Ω,
          Module.Finite ℚ F ∧ Module.finrank ℚ F ≤ 2 ∧ x ∈ F}
    IsGalois ℚ L ∧ IsProP 2 (L ≃ₐ[ℚ] L)

end WantedExt.Logic.QuadraticCompositumProTwoGaloisWanted
