/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal.AlexanderWhitney

/-!
# Tests for the two orders in the Alexander–Whitney map

These checks fix the conventions in low degrees: the overlap of the two maps of ordinals in the
homotopy, the degenerate cell in degree zero, and the sign in bidegree `(1, 1)`.
-/

open CategoryTheory AlgebraicTopology.AlexanderWhitney.Symmetry

example : (List.range 4).map (outer 1 2) = [0, 1, 3, 4] := by decide

example : (List.range 3).map (inner 1) = [1, 2, 3] := by decide

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (T : C ⥤ C ⥤ D) [T.Additive] [∀ Z : C, (T.obj Z).Additive] (X Y : SimplicialObject C)
  [HomologicalComplex.HasMapBifunctor (alternating X) (alternating Y) T (ComplexShape.down ℕ)]

example : homotopyHom T X Y 0 1 = natCell T X Y 0 1 1 0 (outer 0 0) (inner 0) := by
  simp [homotopyHom]

example : backFront T X Y 2 = natCell T X Y 2 2 0 2 (inner 2) id -
    natCell T X Y 2 2 1 1 (inner 1) id + natCell T X Y 2 2 2 0 (inner 0) id := by
  simp [backFront, Finset.Nat.antidiagonal_succ]
  abel

example (φ ψ : alternating (diagonal T X Y) ⟶ total T X Y) (hφ : ∀ n, φ.f n = backFront T X Y n)
    (hψ : ∀ n, ψ.f n = frontBack T X Y n) (n : ℕ)
    [(alternating (diagonal T X Y)).HasHomology n] [(total T X Y).HasHomology n] :
    HomologicalComplex.homologyMap φ n = HomologicalComplex.homologyMap ψ n :=
  (homotopy T X Y φ ψ hφ hψ).homologyMap_eq n
