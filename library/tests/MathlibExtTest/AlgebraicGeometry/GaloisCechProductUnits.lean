/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GaloisCechProductUnits

open AlgebraicGeometry BrauerEvaluation BrauerCoefficients Opposite

variable {K : Type} [Field K] (P : GaloisCechChart K)

example (u : P.Eˣ) (g : Field.absoluteGaloisGroup K) :
    (unitPointValue (cechGeometricPoint P 0 ![g])
      ((cechUnitsEquiv P 0).symm (Additive.ofMul fun _ => u))).toMul.val =
      sepAutomorphism g (P.E.val u.val) := by
  rw [unitPointValue_coordinates P 0 _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i),
    AddEquiv.apply_symm_apply]
  rfl

example (u : (Fin 2 → Gal(P.E/K)) → P.Eˣ) :
    (unitPointValue (cechGeometricPoint P 2 ![1, 1, 1])
      ((cechUnitsEquiv P 2).symm (Additive.ofMul u))).toMul.val =
      P.E.val (u (fun _ => 1)).val := by
  rw [unitPointValue_coordinates P 2 _ (fun _ => 1) (by intro i; fin_cases i <;> intro x <;> rfl),
    AddEquiv.apply_symm_apply]
  rfl

example (s : unitsPresheaf.obj (op (cechTerm P 3)))
    (h : ∀ g, unitPointValue (cechGeometricPoint P 3 g) s = 0) : s = 0 :=
  cechUnits_ext P 3 (fun g => (h g).trans (by
    apply Additive.toMul.injective
    apply Units.ext
    change (1 : SeparableClosure K) =
      ((Scheme.ΓSpecIso _).hom.hom.comp (Scheme.Γ.map (cechGeometricPoint P 3 g).op).hom) 1
    rw [map_one]))
