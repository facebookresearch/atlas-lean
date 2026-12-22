/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.PrismaticCosimplicialAssembly
import Batteries.Tactic.Lint

open CategoryTheory
open MathlibExt.AlgebraicGeometry.PrismaticCosimplicialAlgebras
open WantedExt.AlgebraicGeometry.PrismaticAlgebraModels
open scoped Simplicial

noncomputable section

private abbrev Coloring (n : SimplexCategory) := Fin (n.len + 1) → ULift.{1} ℤ

-- A simplex map pulls back vertex colorings. Functions on colorings therefore form a
-- cosimplicial algebra in which the front and back edges can be distinguished.
private def diagram : AlgebraDiagram ℤ where
  obj n := CommAlgCat.of ℤ (Coloring n → ℤ)
  map f := CommAlgCat.ofHom
    { toFun := fun a c => a (fun i => c (f.toOrderHom i))
      map_zero' := rfl
      map_one' := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev firstVertex : diagram.obj ⦋1⦌ := fun c => (c 0).down
private abbrev lastVertex : diagram.obj ⦋1⦌ := fun c => (c 1).down
private abbrev triangle : Coloring ⦋2⦌ := fun i => ⟨(i.val : ℤ) + 1⟩

-- On the triangle (1,2,3), the front first vertex times the back last vertex gives 3;
-- interchanging the two edge cochains instead gives 2 * 2 = 4.
example : let M := cosimplicialAlgebra ℤ diagram
    let cup (x y : diagram.obj ⦋1⦌) := (degreeIso diagram 2).hom
      (multiply M.multiplication 1 1 2 rfl
        ((degreeIso diagram 1).inv x) ((degreeIso diagram 1).inv y))
    cup firstVertex lastVertex triangle = 3 ∧ cup lastVertex firstVertex triangle = 4 := by
  let M := cosimplicialAlgebra ℤ diagram
  constructor
  · exact (congrFun (M.product 1 1 firstVertex lastVertex) triangle).trans (by rfl)
  · exact (congrFun (M.product 1 1 lastVertex firstVertex) triangle).trans (by rfl)

-- The degree-(1,1) switch has the negative Koszul sign, including on this nonconstant diagram.
example (x y : (complex diagram).X 1) :
    (cosimplicialAlgebra ℤ diagram).swap.f 2
      (tensorGenerator (complex diagram) (complex diagram) 1 1 2 rfl x y) =
      -tensorGenerator (complex diagram) (complex diagram) 1 1 2 rfl y x := by
  simpa using (cosimplicialAlgebra ℤ diagram).swap_generator 1 1 2 rfl x y

#print axioms WantedExt.AlgebraicGeometry.PrismaticAlgebraModels.cosimplicialAlgebra

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.PrismaticCosimplicialAssembly
