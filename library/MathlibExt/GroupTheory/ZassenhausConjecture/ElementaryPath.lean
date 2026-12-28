/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ZassenhausConjecture.PolynomialPath
import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Elementary conjugators and polynomial paths

A product of elementary transformations need not be expanded as a polynomial. Each factor
has a polynomial lift separately, and the endpoints of such lifts form a subgroup.
-/

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open Polynomial MonoidAlgebra

/-- **Endpoints of polynomial unit paths.** For a group $G$, this subgroup of $\mathbb Q[G]^\times$
consists of $W(1)$ for polynomial group-ring units $W$ satisfying $W(0)=1$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§6, local-to-global problem; polynomial criterion proved here)][eisele-margolis2018zassenhaus]. -/
@[expose] public noncomputable def polynomialEndpoints (G : Type*) [Group G] :
    Subgroup (MonoidAlgebra ℚ G)ˣ :=
  (Units.map (mapRingHom G (evalRingHom (0 : ℚ))).toMonoidHom).ker.map
    (Units.map (mapRingHom G (evalRingHom (1 : ℚ))).toMonoidHom)

private def shear {R : Type*} [Ring R] (x : R) (hx : x * x = 0) : Rˣ :=
  ⟨1 + x, 1 - x, by simp [add_mul, mul_sub, hx], by simp [sub_mul, mul_add, hx]⟩

/-- **Square-zero transformations lift.** If $x^2=0$ in $\mathbb Q[G]$, then a unit with value
$1+x$ is the endpoint of a polynomial unit starting at $1$. Its lift has value $1+Xx$ and inverse
$1-Xx$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§6, local-to-global problem; elementary lift proved here)][eisele-margolis2018zassenhaus]. -/
public theorem unit_mem_polynomialEndpoints_of_squareZero {G : Type*} [Group G]
    (u : (MonoidAlgebra ℚ G)ˣ) (x : MonoidAlgebra ℚ G) (hx : x * x = 0)
    (hu : (u : MonoidAlgebra ℚ G) = 1 + x) : u ∈ polynomialEndpoints G := by
  let c := mapRingHom G (C : ℚ →+* ℚ[X])
  let y : MonoidAlgebra ℚ[X] G := (X : ℚ[X]) • c x
  have hy : y * y = 0 := by simp [y, ← map_mul, hx]
  have he (t : ℚ) : mapRingHom G (evalRingHom t) y = t • x := by
    ext g
    simpa [y, c] using mul_comm (x.coeff g) t
  refine ⟨shear y hy, ?_, ?_⟩
  · apply Units.ext
    change mapRingHom G (evalRingHom 0) (1 + y) = 1
    simp [he]
  · apply Units.ext
    change mapRingHom G (evalRingHom 1) (1 + y) = (u : MonoidAlgebra ℚ G)
    simp [he, hu]

/-- **Signed interchange of two orthogonal blocks.** Suppose $e$ and $f$ are orthogonal
idempotents and $g$ is a rational group-ring unit with $ge=fg$. There is a polynomial unit path
from the identity to a unit with value $1-e-f+ge-eg^{-1}$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§6, local-to-global problem; elementary swap proved here)][eisele-margolis2018zassenhaus]. -/
public theorem exists_signed_swap {G : Type*} [Group G] (e f : MonoidAlgebra ℚ G)
    (he : e * e = e) (hef : e * f = 0) (hfe : f * e = 0) (g : (MonoidAlgebra ℚ G)ˣ)
    (hg : (g : MonoidAlgebra ℚ G) * e = f * g) :
    ∃ w ∈ polynomialEndpoints G, (w : MonoidAlgebra ℚ G) =
      1 - e - f + (g : MonoidAlgebra ℚ G) * e - e * (↑g⁻¹ : MonoidAlgebra ℚ G) := by
  let a := (g : MonoidAlgebra ℚ G) * e
  let b := e * (↑g⁻¹ : MonoidAlgebra ℚ G)
  have hg' : b = (↑g⁻¹ : MonoidAlgebra ℚ G) * f := by
    calc b = (↑g⁻¹ : MonoidAlgebra ℚ G) * ((↑g * e) * ↑g⁻¹) := by simp [b, mul_assoc]
         _ = _ := by rw [hg]; simp
  have ha : a * a = 0 := by
    calc a * a = ((g : MonoidAlgebra ℚ G) * e) * (f * g) := by rw [← hg]
         _ = (g : MonoidAlgebra ℚ G) * (e * f) * g := by simp only [mul_assoc]
         _ = _ := by simp [hef]
  have hb : b * b = 0 := by
    calc b * b = ((↑g⁻¹ : MonoidAlgebra ℚ G) * f) * (e * ↑g⁻¹) := by rw [← hg']
         _ = _ := by simp [mul_assoc, ← mul_assoc f, hfe]
  have hab : a * b = f := by
    calc a * b = (g : MonoidAlgebra ℚ G) * (e * e) * ↑g⁻¹ := by simp only [a, b, mul_assoc]
         _ = _ := by rw [he, hg]; simp
  have hba : b * a = e := by simp [b, a, mul_assoc, he]
  have haba : a * b * a = a := by rw [mul_assoc, hba]; simp [a, mul_assoc, he]
  let x := shear a ha
  let y := shear (-b) (by simpa using hb)
  have hx := unit_mem_polynomialEndpoints_of_squareZero x a ha rfl
  have hy := unit_mem_polynomialEndpoints_of_squareZero y (-b) (by simpa using hb) rfl
  refine ⟨x * y * x, (polynomialEndpoints G).mul_mem ((polynomialEndpoints G).mul_mem hx hy) hx, ?_⟩
  change (1 + a) * (1 + -b) * (1 + a) = _
  calc
    _ = 1 + a + a - b - b * a - a * b + a * a - a * b * a := by noncomm_ring
    _ = _ := by rw [ha, haba, hab, hba]; dsimp [a, b]; abel

end MathlibExt.GroupTheory.ZassenhausConjecture
