/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Affine orbits and stabilizers of cubic maps over five -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def ev (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) (x : ZMod 5) : ZMod 5 :=
  ((f.1 * x + f.2.1) * x + f.2.2.1) * x + f.2.2.2

private noncomputable def poly (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :
    Polynomial (ZMod 5) :=
  Polynomial.C f.1 * Polynomial.X ^ 3 + Polynomial.C f.2.1 * Polynomial.X ^ 2 +
      Polynomial.C f.2.2.1 * Polynomial.X +
    Polynomial.C f.2.2.2

private def cub : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
  univ.filter (fun f ↦ f.1 ≠ 0)

private def irr (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Bool :=
  (List.finRange 5).all (fun i ↦ ev f i.val != 0)

private def reps : Fin 3 → (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
  ![(1, 0, 0, 0), (1, 0, 2, 0), (1, 0, 1, 0)]

private def act (g f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :
    ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 :=
  let (u, v, w, z) := g;
  let (a, b, c, _d) := f;
  (w * a * u ^ 3, w * u ^ 2 * (3 * a * v + b), w * u * (3 * a * v ^ 2 + 2 * b * v + c),
    w * ev f v + z)

private def grp : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
  univ.filter (fun g ↦ g.1 ≠ 0 ∧ g.2.2.1 ≠ 0)

private def orb (i : Fin 3) : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
  grp.image (fun g ↦ act g (reps i))

private def delta (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 :=
  f.2.1 ^ 2 - 3 * f.1 * f.2.2.1

private def kind (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Fin 3 :=
  if delta f = 0 then 0 else if delta f = 1 ∨ delta f = 4 then 1 else 2

private def stab (i : Fin 3) : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
  grp.filter (fun g ↦ act g (reps i) = reps i)

private def profile (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : List ℕ :=
  (List.range 6).reverse.flatMap
    (fun n ↦
      List.replicate
        ((List.range 5).countP
          (fun y ↦ ((List.range 5).countP (fun x ↦ ev f x == (y : ZMod 5))) == n))
        n)

private instance primeFive : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private theorem evEq (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) (x : ZMod 5) :
    (poly f).eval x = ev f x := by simp [poly, ev]; ring

private theorem ir {f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5} (h : f ∈ cub) :
    Irreducible (poly f) ↔ irr f = true := by
  have dg : (poly f).natDegree = 3 := Polynomial.natDegree_cubic (mem_filter.mp h).2
  have nz : poly f ≠ 0 := by intro e; rw [e, Polynomial.natDegree_zero] at dg; omega
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem];
  simp only [irr, List.all_eq_true, List.mem_finRange, true_implies, bne_iff_ne]; constructor
  · intro q i e; exact q _ ((Polynomial.mem_roots nz).mpr ((evEq f _).trans e))
  · intro q x hx; have v := (Polynomial.mem_roots nz).mp hx; change (poly f).eval x = 0 at v;
    rw [evEq] at v; exact q ⟨x.val, ZMod.val_lt x⟩ (by simpa using v)

set_option maxHeartbeats 1400000 in
-- The finite orbit comparison expands the action on all 500 cubics.
private theorem census :
    cub.card = 500 ∧
      grp.card = 400 ∧
        (∀ i : Fin 3, orb i = cub.filter (fun f ↦ kind f = i)) ∧
          (∀ i : Fin 3,
              (orb i).card = ![100, 200, 200] i ∧
                ((orb i).filter (fun f ↦ irr f = true)).card = ![0, 80, 80] i) ∧
            (∀ f ∈ cub,
                profile f =
                  (![[1, 1, 1, 1, 1], [2, 2, 1, 0, 0], [3, 1, 1, 0, 0]] (kind f) : List ℕ)) ∧
              (stab 0 = {(1, 0, 1, 0), (2, 0, 2, 0), (3, 0, 3, 0), (4, 0, 4, 0)} ∧
                stab 1 = {(1, 0, 1, 0), (4, 0, 4, 0)} ∧ stab 2 = stab 1) := by
  refine
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
      decide +kernel, by decide +kernel⟩

private theorem action (g f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :
    poly (act g f) =
      Polynomial.C g.2.2.1 *
          (poly f).comp (Polynomial.C g.1 * Polynomial.X + Polynomial.C g.2.1) +
        Polynomial.C g.2.2.2 := by
  rcases g with ⟨u, v, w, z⟩; rcases f with ⟨a, b, c, d⟩; simp [poly, act, ev, map_ofNat]
  ring

/-- **Affine orbits and stabilizers of cubic maps over five**

For $h=aX^3+bX^2+cX+d$ over $\mathbb F_5$ with $a\ne0$, allow all changes
$h(X)\mapsto wh(uX+v)+z$ with $uw\ne0$. The 500 cubics have three orbits, represented
by $X^3,X^3+2X,X^3+X$, of sizes $100,200,200$. The invariant is the square class of
$b^2-3ac$, with zero separate. The three classes are respectively $\{0\},\{1,4\},\{2,3\}$.
The decreasing fiber sizes are
$(1,1,1,1,1),(2,2,1,0,0),(3,1,1,0,0)$. The first stabilizer consists of the four
$(u,0,u,0)$ with $u\ne0$; the other two consist of $(1,0,1,0),(4,0,4,0)$.
The orbits contain respectively $0,80,80$ irreducible polynomials.

Source: Hendrik Lenstra, [Irreducible cubics modulo five](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/2010a/cubics.pdf#page=5),
p. 820, “Counting cubics.” The stabilizers and the irreducible counts are derived here. -/
public theorem affine_orbits_and_stabilizers_of_cubic_maps_over_five :
    let ev (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) (x : ZMod 5) : ZMod 5 :=
      ((f.1 * x + f.2.1) * x + f.2.2.1) * x + f.2.2.2
    let poly (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Polynomial (ZMod 5) :=
      Polynomial.C f.1 * Polynomial.X ^ 3 + Polynomial.C f.2.1 * Polynomial.X ^ 2 +
          Polynomial.C f.2.2.1 * Polynomial.X +
        Polynomial.C f.2.2.2
    let cub : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) := univ.filter (fun f ↦ f.1 ≠ 0)
    let irr (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Bool :=
      (List.finRange 5).all (fun i ↦ ev f i.val != 0)
    let reps : Fin 3 → (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
      ![(1, 0, 0, 0), (1, 0, 2, 0), (1, 0, 1, 0)]
    let act (g f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 :=
      let (u, v, w, z) := g;
      let (a, b, c, _d) := f;
      (w * a * u ^ 3, w * u ^ 2 * (3 * a * v + b), w * u * (3 * a * v ^ 2 + 2 * b * v + c),
        w * ev f v + z)
    let grp : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
      univ.filter (fun g ↦ g.1 ≠ 0 ∧ g.2.2.1 ≠ 0)
    let orb (i : Fin 3) : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
      grp.image (fun g ↦ act g (reps i))
    let delta (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 :=
      f.2.1 ^ 2 - 3 * f.1 * f.2.2.1
    let kind (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Fin 3 :=
      if delta f = 0 then 0 else if delta f = 1 ∨ delta f = 4 then 1 else 2
    let stab (i : Fin 3) : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
      grp.filter (fun g ↦ act g (reps i) = reps i)
    let profile (f : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : List ℕ :=
      (List.range 6).reverse.flatMap
        (fun n ↦
          List.replicate
            ((List.range 5).countP
              (fun y ↦ ((List.range 5).countP (fun x ↦ ev f x == (y : ZMod 5))) == n))
            n)
    (cub.card = 500 ∧
        grp.card = 400 ∧
          (∀ i : Fin 3, orb i = cub.filter (fun f ↦ kind f = i)) ∧
            (∀ i : Fin 3,
                (orb i).card = ![100, 200, 200] i ∧
                  ((orb i).filter (fun f ↦ irr f = true)).card = ![0, 80, 80] i) ∧
              (∀ f ∈ cub,
                  profile f =
                    (![[1, 1, 1, 1, 1], [2, 2, 1, 0, 0], [3, 1, 1, 0, 0]] (kind f) :
                      List ℕ)) ∧
                (stab 0 = {(1, 0, 1, 0), (2, 0, 2, 0), (3, 0, 3, 0), (4, 0, 4, 0)} ∧
                  stab 1 = {(1, 0, 1, 0), (4, 0, 4, 0)} ∧ stab 2 = stab 1)) ∧
      (∀ f ∈ cub, Irreducible (poly f) ↔ irr f = true) ∧
        ∀ g f,
          poly (act g f) =
            Polynomial.C g.2.2.1 *
                (poly f).comp (Polynomial.C g.1 * Polynomial.X + Polynomial.C g.2.1) +
              Polynomial.C g.2.2.2 := by
  intro ev poly cub irr reps act grp orb delta kind stab profile
  exact ⟨census, fun _ h ↦ ir h, action⟩

end MetaMathlibExt
