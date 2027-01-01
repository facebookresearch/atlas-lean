/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.McKayGraphSymmetric
import Mathlib.RepresentationTheory.Character

/-!
# Tests for the symmetry of McKay multiplicities for finite subgroups of SU(2)

Both parts of the criterion apply to any nontrivial finite subgroup of `SU(2)`, and the action on
`ℂ²` used for the McKay graph has character `2` at the identity, the dimension of `ℂ²`.
-/

open WantedExt.GroupTheory.McKayGraphWanted
open MathlibExt.GroupTheory.UniqueIrreducibleRepresentationsSU2Kourovka16Problem58Wanted
  (IsIrreducibleRep)

namespace MathlibExtTest.GroupTheory.McKayGraphSymmetric

variable (G : Subgroup (Matrix.specialUnitaryGroup (Fin 2) ℂ)) [Fintype G]

/-- The arrow counts of the McKay graph of `(G, ℂ²)` are symmetric. -/
example (hG : G ≠ ⊥) (u w) :
    arrowCount (mckayGraph G (Fin 2 → ℂ)
        ((Units.coeHom _).comp ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp
          ((Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype.toHomUnits.comp G.subtype)))).1 u w =
      arrowCount (mckayGraph G (Fin 2 → ℂ)
        ((Units.coeHom _).comp ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp
          ((Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype.toHomUnits.comp G.subtype)))).1 w u :=
  (MathlibExt.GroupTheory.McKayGraph.multiplicity_tprod_symm G hG).2 u w

/-- The multiplicity of `W` in `ℂ² ⊗ U` equals that of `U` in `ℂ² ⊗ W` for irreducible
homomorphisms `ρU` and `ρW` into `GL_m(ℂ)` and `GL_n(ℂ)`. -/
example (hG : G ≠ ⊥) {m n : ℕ} (ρU : G →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (ρW : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) (hU : IsIrreducibleRep ρU)
    (hW : IsIrreducibleRep ρW) :
    Module.finrank ℂ (Representation.IntertwiningMap
        ((Units.coeHom _).comp ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp ρW))
        (Representation.tprod
          ((Units.coeHom _).comp ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp
            ((Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype.toHomUnits.comp G.subtype)))
          ((Units.coeHom _).comp ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp ρU)))) =
      Module.finrank ℂ (Representation.IntertwiningMap
        ((Units.coeHom _).comp ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp ρU))
        (Representation.tprod
          ((Units.coeHom _).comp ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp
            ((Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype.toHomUnits.comp G.subtype)))
          ((Units.coeHom _).comp ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp ρW)))) :=
  (MathlibExt.GroupTheory.McKayGraph.multiplicity_tprod_symm G hG).1 ρU ρW hU hW

/-- The action of `G` on `ℂ²` has character `2` at the identity. -/
example : Representation.character
    ((Units.coeHom _).comp ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp
      ((Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype.toHomUnits.comp G.subtype))) 1 = 2 := by
  simp [Representation.character, Module.End.one_eq_id, LinearMap.trace_id]

end MathlibExtTest.GroupTheory.McKayGraphSymmetric
