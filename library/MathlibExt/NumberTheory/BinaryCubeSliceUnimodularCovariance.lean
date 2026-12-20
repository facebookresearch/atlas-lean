/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

/-! # Slicing an integral cube into three quadratic forms -/

namespace MetaMathlibExt
open scoped MatrixGroups
open Matrix

private abbrev Cube := Fin 2 → Matrix (Fin 2) (Fin 2) ℤ
private abbrev face (t : Cube) (x y : ℤ) :=
  -(Matrix.of fun i j ↦ x*t 0 i j + y*t 1 i j).det
private abbrev side (t : Cube) : Cube := fun k i j ↦ t i j k
private abbrev lid (t : Cube) : Cube := fun j k i ↦ t i j k
private abbrev D (f : ℤ → ℤ → ℤ) := (f 1 1 - f 1 0 - f 0 1)^2 - 4 * f 1 0 * f 0 1
private abbrev changeFace (S : SL(2, ℤ)) (t : Cube) : Cube :=
  fun i j k ↦ S 0 i*t 0 j k + S 1 i*t 1 j k

private lemma cov (t : Cube) (S : SL(2, ℤ)) (x y : ℤ) :
    face (changeFace S t) x y = face t (S 0 0*x+S 0 1*y) (S 1 0*x+S 1 1*y) ∧
    face (side (changeFace S t)) x y = face (side t) x y ∧
    face (lid (changeFace S t)) x y = face (lid t) x y := by
  have det : S 0 0*S 1 1-S 0 1*S 1 0=1 := by simpa only [Matrix.det_fin_two] using S.det_coe
  constructor
  · simp only [face, changeFace, Matrix.det_fin_two, Matrix.of_apply]; ring
  constructor
  · calc _ = (S 0 0*S 1 1-S 0 1*S 1 0)*face (side t) x y := by
           simp only [face, side, changeFace, Matrix.det_fin_two, Matrix.of_apply]; ring
         _ = _ := by rw [det,one_mul]
  · calc _ = (S 0 0*S 1 1-S 0 1*S 1 0)*face (lid t) x y := by
           simp only [face, lid, changeFace, Matrix.det_fin_two, Matrix.of_apply]; ring
         _ = _ := by rw [det,one_mul]

private lemma discs (t : Cube) :
    D (face t) = D (face (side t)) ∧ D (face (side t)) = D (face (lid t)) := by
  constructor <;> simp [D,face,side,lid,Matrix.det_fin_two] <;> ring

/-- **A unimodular change of two opposite cube faces preserves their common discriminant.**
An integral cube gives three binary forms by taking the negative determinant of
each pair of opposite faces with weights $x,y$. Their discriminants coincide. Mixing the
front and back faces by a determinant-one substitution changes the first form by that
substitution, fixes the other two forms, and preserves the cube discriminant. The cube is
assumed primitive (its eight entries generate the unit ideal of $\mathbb Z$), the source's
standing assumption on cubes; the proof does not use this hypothesis.

Source: F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf),
Chapter 4, §4.3, pp. 67–69, the common discriminant formula and Lemma 4.12. -/
public theorem binary_cube_slice_unimodular_covariance (t : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ)
    (_primitive : Ideal.span (Set.range (fun v : Fin 2 × Fin 2 × Fin 2 ↦ t v.1 v.2.1 v.2.2)) = ⊤)
    (S : SL(2, ℤ)) :
    let F (c : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (x y : ℤ) :=
      -(Matrix.of fun i j ↦ x * c 0 i j + y * c 1 i j).det
    let G (c : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) := F (fun k i j ↦ c i j k)
    let H (c : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) := F (fun j k i ↦ c i j k)
    let disc (f : ℤ → ℤ → ℤ) := (f 1 1 - f 1 0 - f 0 1) ^ 2 - 4 * f 1 0 * f 0 1
    let u := fun i j k ↦ S 0 i * t 0 j k + S 1 i * t 1 j k
    disc (F t) = disc (G t) ∧ disc (G t) = disc (H t) ∧ disc (F u) = disc (F t) ∧
    ∀ x y, F u x y = F t (S 0 0*x+S 0 1*y) (S 1 0*x+S 1 1*y) ∧
      G u x y = G t x y ∧ H u x y = H t x y := by
  have eq : face (side (changeFace S t)) = face (side t) := funext fun x ↦ funext fun y ↦
    (cov t S x y).2.1
  exact ⟨(discs t).1,(discs t).2,
    ((discs (changeFace S t)).1.trans (congrArg D eq)).trans (discs t).1.symm,cov t S⟩

end MetaMathlibExt
