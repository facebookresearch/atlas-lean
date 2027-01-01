/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.CategoryTheory.Abelian.Basic

/-! Three actual component isomorphisms induce the local homology isomorphism. -/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c}

lemma homologyMap_isIso_of_three_component_isos (φ : K ⟶ L) (i : ι)
    [IsIso (φ.f (c.prev i))] [IsIso (φ.f i)] [IsIso (φ.f (c.next i))] :
    IsIso (homologyMap φ i) := by
  let e : K.sc i ≅ L.sc i := ShortComplex.isoMk
    (asIso (φ.f (c.prev i))) (asIso (φ.f i)) (asIso (φ.f (c.next i)))
    (by exact φ.comm (c.prev i) i) (by exact φ.comm i (c.next i))
  have he : ShortComplex.homologyMap e.hom = homologyMap φ i := by rfl
  rw [← he]
  change IsIso (ShortComplex.homologyMapIso e).hom
  infer_instance

end HomologicalComplex
