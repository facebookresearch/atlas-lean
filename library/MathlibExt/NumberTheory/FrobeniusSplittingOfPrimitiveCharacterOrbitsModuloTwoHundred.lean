/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Frobenius splitting of primitive character orbits modulo two hundred -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def pts : Finset (Fin 2 × Fin 2 × Fin 20) :=
  univ

private def residue (x : Fin 2 × Fin 2 × Fin 20) : ℕ :=
  (151 ^ x.1.val * 101 ^ x.2.1.val * 177 ^ x.2.2.val) % 200

private def phase (z x : Fin 2 × Fin 2 × Fin 20) : ℕ :=
  (10 * z.1.val * x.1.val + 10 * z.2.1.val * x.2.1.val + z.2.2.val * x.2.2.val) % 20

private def addC (x y : Fin 2 × Fin 2 × Fin 20) : Fin 2 × Fin 2 × Fin 20 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

private def divs : Finset ℕ :=
  (Icc 1 200).filter (fun d ↦ d ∣ 200)

private def prim (z : Fin 2 × Fin 2 × Fin 20) : Bool :=
  decide (∀ d ∈ divs, d < 200 → ∃ x ∈ pts, residue x % d = 1 % d ∧ phase z x ≠ 0)

private def P : Finset (Fin 2 × Fin 2 × Fin 20) :=
  pts.filter (fun z ↦ prim z = true)

private def ordr (z : Fin 2 × Fin 2 × Fin 20) : ℕ :=
  ((List.range' 1 20).find?
        (fun t ↦
          (t * 10 * z.1.val) % 20 = 0 ∧
            (t * 10 * z.2.1.val) % 20 = 0 ∧ (t * z.2.2.val) % 20 = 0)).getD
    0

private def orb (G : Finset ℕ) (z : Fin 2 × Fin 2 × Fin 20) :
    Finset (Fin 2 × Fin 2 × Fin 20) :=
  G.image fun t : ℕ ↦ (z.1, z.2.1, (Fin.ofNat 20 t) * z.2.2)

private def qG : Finset ℕ :=
  (range 20).filter (fun t ↦ t.Coprime 20)

private def f3 : Finset ℕ :=
  (range 4).image (fun i ↦ 3 ^ i % 20)

private def f11 : Finset ℕ :=
  (range 2).image (fun i ↦ 11 ^ i % 20)

private def reps : Fin 6 → (Fin 2 × Fin 2 × Fin 20) :=
  ![(0, 1, 1), (0, 1, 2), (0, 1, 4), (1, 1, 1), (1, 1, 2), (1, 1, 4)]

private theorem finiteCensus :
    pts.image residue = (range 200).filter (fun n ↦ n.Coprime 200) ∧
      pts.card = 80 ∧
        (pts.image residue).card = 80 ∧
          (∀ x ∈ pts, ∀ y ∈ pts, residue (addC x y) = residue x * residue y % 200) ∧
            (∀ z ∈ pts, prim z = true ↔ z.2.1 = 1 ∧ z.2.2.val % 5 ≠ 0) ∧
              P.card = 32 ∧
                (P.filter (fun z ↦ ordr z = 10)).card = 16 ∧
                  (P.filter (fun z ↦ ordr z = 20)).card = 16 ∧
                    P.image (orb qG) =
                        (univ : Finset (Fin 6)).image (fun i ↦ orb qG (reps i)) ∧
                      (P.image (orb qG)).card = 6 ∧
                        (P.image (orb f3)).card = 8 ∧
                          (P.image (orb f11)).card = 24 ∧
                            ∀ i : Fin 6,
                              let o := orb qG (reps i);
                              o.card = ![8, 4, 4, 8, 4, 4] i ∧
                                (o.image (orb f3)).card = ![2, 1, 1, 2, 1, 1] i ∧
                                  (o.image (orb f11)).card = 4 :=
  by repeat' apply And.intro <;> try decide +kernel

/-- **Frobenius splitting of primitive character orbits modulo two hundred**

Use generators $151,101,177$ of $(\mathbb Z/200)^\times$, of orders $2,2,20$.
For character coordinates $(a,b,j)$ the three values are $(-1)^a,(-1)^b,\zeta_{20}^j$.
Test primitivity on the kernels of reduction to every proper divisor of 200. Exactly the
32 characters with $b=1$ and $5\nmid j$ pass; 16 have order 10 and 16 have order 20.
The six rational orbits have representatives $(a,1,j)$ with $a=0,1$ and $j=1,2,4$.
For either $a$ their sizes are $8,4,4$. Multiplication of $j$ by 3 gives $2,1,1$ orbits
inside these respective rational orbits; multiplication by 11 gives $4,4,4$.
There are eight primitive orbits in characteristic 3 and 24 in characteristic 11.

Source: William A. Stein, [Modular Forms: A Computational Approach](https://wstein.org/books/modform/stein-modform.pdf#page=80),
Examples 4.6, 4.9 and 4.20, and Algorithm 4.30, pp. 65–67, 72, 76–77. -/
public theorem frobenius_splitting_of_primitive_character_orbits_modulo_two_hundred :
    let pts : Finset (Fin 2 × Fin 2 × Fin 20) := univ
    let residue (x : Fin 2 × Fin 2 × Fin 20) : ℕ :=
      (151 ^ x.1.val * 101 ^ x.2.1.val * 177 ^ x.2.2.val) % 200
    let phase (z x : Fin 2 × Fin 2 × Fin 20) : ℕ :=
      (10 * z.1.val * x.1.val + 10 * z.2.1.val * x.2.1.val + z.2.2.val * x.2.2.val) % 20
    let addC (x y : Fin 2 × Fin 2 × Fin 20) : Fin 2 × Fin 2 × Fin 20 :=
      (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
    let divs : Finset ℕ := (Icc 1 200).filter (fun d ↦ d ∣ 200)
    let prim (z : Fin 2 × Fin 2 × Fin 20) : Bool :=
      decide (∀ d ∈ divs, d < 200 → ∃ x ∈ pts, residue x % d = 1 % d ∧ phase z x ≠ 0)
    let P : Finset (Fin 2 × Fin 2 × Fin 20) := pts.filter (fun z ↦ prim z = true)
    let ordr (z : Fin 2 × Fin 2 × Fin 20) : ℕ :=
      ((List.range' 1 20).find?
            (fun t ↦
              (t * 10 * z.1.val) % 20 = 0 ∧
                (t * 10 * z.2.1.val) % 20 = 0 ∧ (t * z.2.2.val) % 20 = 0)).getD
        0
    let orb (G : Finset ℕ) (z : Fin 2 × Fin 2 × Fin 20) : Finset (Fin 2 × Fin 2 × Fin 20) :=
      G.image fun t : ℕ ↦ (z.1, z.2.1, (Fin.ofNat 20 t) * z.2.2)
    let qG : Finset ℕ := (range 20).filter (fun t ↦ t.Coprime 20)
    let f3 : Finset ℕ := (range 4).image (fun i ↦ 3 ^ i % 20)
    let f11 : Finset ℕ := (range 2).image (fun i ↦ 11 ^ i % 20)
    let reps : Fin 6 → (Fin 2 × Fin 2 × Fin 20) :=
      ![(0, 1, 1), (0, 1, 2), (0, 1, 4), (1, 1, 1), (1, 1, 2), (1, 1, 4)]
    pts.image residue = (range 200).filter (fun n ↦ n.Coprime 200) ∧
      pts.card = 80 ∧
        (pts.image residue).card = 80 ∧
          (∀ x ∈ pts, ∀ y ∈ pts, residue (addC x y) = residue x * residue y % 200) ∧
            (∀ z ∈ pts, prim z = true ↔ z.2.1 = 1 ∧ z.2.2.val % 5 ≠ 0) ∧
              P.card = 32 ∧
                (P.filter (fun z ↦ ordr z = 10)).card = 16 ∧
                  (P.filter (fun z ↦ ordr z = 20)).card = 16 ∧
                    P.image (orb qG) =
                        (univ : Finset (Fin 6)).image (fun i ↦ orb qG (reps i)) ∧
                      (P.image (orb qG)).card = 6 ∧
                        (P.image (orb f3)).card = 8 ∧
                          (P.image (orb f11)).card = 24 ∧
                            ∀ i : Fin 6,
                              let o := orb qG (reps i);
                              o.card = ![8, 4, 4, 8, 4, 4] i ∧
                                (o.image (orb f3)).card = ![2, 1, 1, 2, 1, 1] i ∧
                                  (o.image (orb f11)).card = 4 := by
  intro pts residue phase addC divs prim P ordr orb qG f3 f11 reps
  exact finiteCensus

end MetaMathlibExt
