/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.CurveAdeles.EulerCharacteristic

/-!
# The adeles of a one-point family

The smallest instance of the finiteness conditions `CurveAdeles.IsAdelic`: one index, with the field
`k` itself as ring. Every idele then has degree zero.
-/

noncomputable section

open CurveAdeles

namespace MathlibExtTest.AlgebraicGeometry.CurveAdeles.EulerCharacteristic

variable (k : Type*) [Field k]

/-- The family with one index and ring `k`. -/
private abbrev point : Unit → Subalgebra k k := fun _ ↦ ⊤

private theorem isAdelic_point : IsAdelic (point k) where
  finite_notMem _ := Set.toFinite _
  exists_mul_eq _ g := ⟨⟨g, trivial⟩, 1, one_ne_zero, by simp⟩
  finite_quotient _ _ _ := inferInstance
  finite_ker := inferInstance
  finite_coker := inferInstance

private theorem degree_point (a : (adeles (point k))ˣ) : (isAdelic_point k).degree a = 1 := by
  let g : kˣ := Units.map ((Pi.evalMonoidHom (fun _ : Unit ↦ k) ()).comp
    (adeles (point k)).val.toMonoidHom) a
  exact (isAdelic_point k).degree_eq_one_of_forall_eq_mul a 1 g fun _ ↦ (one_mul _).symm

end MathlibExtTest.AlgebraicGeometry.CurveAdeles.EulerCharacteristic
