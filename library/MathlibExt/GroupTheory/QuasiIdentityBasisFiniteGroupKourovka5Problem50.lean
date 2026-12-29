/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import MathlibExt.GroupTheory.GroupLawsSharedDefs
import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Nonindependence

/-!
# A finite group whose quasi-identities have no independent basis

For the Kourovka Notebook, Problem 5.50, we give a local construction using the Heisenberg group
of order $27$. From a finite countermodel and a variable bound we construct another finite group
in which the obstruction persists but cannot be detected on tuples of the prescribed length.
The construction does not identify this witness with the one in the historical resolution.

Source: Problem statement adapted from
[UnsolvedMath Contributors, *UnsolvedMath* (v1.8.0, record UM-00700331)][unsolvedMath180],
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50Wanted

open MathlibExt.GroupTheory.GroupLawsShared

/-- Kourovka 5.50 (D. M. Smirnov): there is a finite group whose quasi-identities have no
independent basis. -/
def existsFiniteGroupQuasiIdentitiesNoIndependentBasis : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G), ¬ HasIndependentQuasiIdentityBasis G

/--
Resolved true: the Kourovka Archive answers 5.50 "Yes, there is", citing Fedorov, Subquasivarieties
of nilpotent minimal non-Abelian group varieties (Siberian Math. J. 21 (1980), 840-850). Source: E.
I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.50 (D. M. Smirnov);
resolution: A. N. Fedorov, Subquasivarieties of nilpotent minimal non-Abelian group varieties,
Siberian Math. J. 21 (1980), 840-850, Kourovka Archive, Problem 5.50: Yes, there is (Fedorov),
https://doi.org/10.1007/BF00968471.
-/
public theorem existsFiniteGroupQuasiIdentitiesNoIndependentBasis_holds :
    existsFiniteGroupQuasiIdentitiesNoIndependentBasis :=
  ⟨MathlibExt.GroupTheory.GroupQuasiIdentityBasis.Heis 1, inferInstance, inferInstance,
    MathlibExt.GroupTheory.GroupQuasiIdentityBasis.heisenberg_not_independent⟩

end MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50Wanted
