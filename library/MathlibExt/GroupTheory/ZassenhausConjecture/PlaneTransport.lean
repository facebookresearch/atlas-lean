/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ZassenhausConjecture.PlaneBlocks
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Transport of slope projectors and translated blocks

Two scalar equalities on basis vectors suffice to test transport of a line. No enumeration of
points of the ambient group is needed.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open MonoidAlgebra

/-- **Line covector.** The weights are $(0,0)$ for the trivial block, $(1,0)$ for the vertical
line and $(-s,1)$ for slope $s$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, directions of rational characters; coordinates here)][eisele-margolis2018zassenhaus]. -/
def weights {K : Type*} [Field K] : Option (Option K) → K × K
  | none => (0, 0)
  | some none => (1, 0)
  | some (some s) => (-s, 1)

/-- **Line functional.** For a finite slope $s$, use $(x,y)\mapsto y-sx$; for the vertical
line use $x$, and for the trivial block use zero.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, directions of rational characters; coordinates here)][eisele-margolis2018zassenhaus]. -/
def lineValue {K : Type*} [Field K] (i : Option (Option K)) (z : K × K) : K :=
  (weights i).1 * z.1 + (weights i).2 * z.2

private theorem value_sub {K : Type*} [Field K] (i : Option (Option K)) (x y : K × K) :
    lineValue i (x - y) = lineValue i x - lineValue i y := by
  simp only [lineValue, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem incidence {K : Type*} [Field K] [DecidableEq K] {s : Option K} {z : K × K} :
    onSlope s z = true ↔ lineValue (some s) z = 0 := by
  cases s with
  | none => simp [onSlope, lineValue, weights]
  | some m => simp [onSlope, lineValue, weights, neg_mul, neg_add_eq_sub, sub_eq_zero]

private theorem coeff_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {i j : Option (Option K)} {x y : K × K} (hs : i.isSome = j.isSome)
    (h : lineValue i x = 0 ↔ lineValue j y = 0) : planeCoefficient i x = planeCoefficient j y := by
  cases i <;> cases j <;> simp_all [planeCoefficient, incidence]

/-- **Multiplication on coordinates.** If $T^2=a+bT$, multiplication by $v$ takes the
coordinates of $x+yT$ to the coordinates of $v(x+yT)$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§1, multiplier action)][eisele-margolis2018zassenhaus]. -/
def planeProduct {K : Type*} [Field K] {a b : K} (v : QuadraticAlgebra K a b) (z : K × K) :
    K × K := let y := v * (⟨z.1, z.2⟩ : QuadraticAlgebra K a b); (y.re, y.im)

/-- **Quadratic coordinates.** The additive isomorphism $x+yT\mapsto(x,y)$ expresses the quadratic
algebra in its defining basis.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§1, quadratic coordinates for the multiplier action)][eisele-margolis2018zassenhaus]. -/
def coords (K : Type*) [Field K] (a b : K) : QuadraticAlgebra K a b ≃+ K × K where
  __ := QuadraticAlgebra.equivProd a b
  map_add' _ _ := rfl

/-- **Plane automorphism of a multiplier.** A quadratic-algebra unit $v$ acts on the additive
plane by multiplication; its inverse acts by multiplication by $v^{-1}$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§1, multiplier action)][eisele-margolis2018zassenhaus]. -/
def planeAut {K : Type*} [Field K] {a b : K} (v : (QuadraticAlgebra K a b)ˣ) :
    MulAut (Multiplicative (K × K)) := AddEquiv.toMultiplicative <|
  ((coords K a b).symm.trans (v.mulLeftLinearEquiv ℤ _).toAddEquiv).trans (coords K a b)

/-- **Direction transport test.** The trivial-block flags must agree. The two coefficients of
the transported target functional must be those of the source functional multiplied by one
nonzero scalar $c$. The test takes $c$ from the coefficient of $x$ in the vertical case and
of $y$ for a finite slope; for trivial blocks it takes $c=1$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§1, multiplier action; linear test proved here)][eisele-margolis2018zassenhaus]. -/
def directionOK {K : Type*} [Field K] [DecidableEq K] {a b : K} (v : QuadraticAlgebra K a b)
    (i j : Option (Option K)) : Bool :=
  let x := lineValue j (planeProduct v (1, 0))
  let y := lineValue j (planeProduct v (0, 1))
  let c := i.elim 1 (fun k ↦ k.elim x fun _ ↦ y)
  decide (i.isSome = j.isSome ∧ c ≠ 0 ∧ x = c * (weights i).1 ∧ y = c * (weights i).2)

/-- **Transport of a plane block.** If a unit $v$ passes the two-coefficient test from $i$ to
$j$, its action on the plane group ring maps the whole projector $e_i$ to $e_j$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; transport proof here)][eisele-margolis2018zassenhaus]. -/
theorem transport_planeBlock {K : Type*} [Field K] [Fintype K] [DecidableEq K] {a b : K}
    (v : (QuadraticAlgebra K a b)ˣ) {i j : Option (Option K)} (hv : directionOK v.val i j) :
    mapDomainRingHom ℚ (planeAut v).toMonoidHom (planeBlock K i) = planeBlock K j := by
  obtain ⟨hs, hc, hx, hy⟩ := of_decide_eq_true hv
  ext t
  obtain ⟨z, rfl⟩ := (planeAut v).surjective t
  change ((planeBlock K i).coeff.mapDomain (planeAut v)) (planeAut v z) = _
  rw [Finsupp.mapDomain_apply_of_injective (planeAut v).injective]
  change (planeBlock K i).coeff (Multiplicative.ofAdd z.toAdd) =
    (planeBlock K j).coeff (Multiplicative.ofAdd (planeProduct v.val z.toAdd))
  rw [coeff_planeBlock, coeff_planeBlock]
  apply coeff_eq hs
  have h (u : K × K) : lineValue j (planeProduct v.val u) =
      lineValue j (planeProduct v.val (1, 0)) * u.1 +
      lineValue j (planeProduct v.val (0, 1)) * u.2 := by
    simp [lineValue, planeProduct]
    ring
  generalize i.elim (1 : K) (fun k ↦ k.elim (lineValue j (planeProduct v.val (1, 0)))
    fun _ ↦ lineValue j (planeProduct v.val (0, 1))) = c at hc hx hy
  rw [h, hx, hy, mul_assoc, mul_assoc, ← mul_add, mul_eq_zero, or_iff_right hc]
  rfl

/-- **Offsets differing along the line.** Two translations with the same value under the
functional for slot $i$ have identical products with $e_i$ in the rational plane group ring.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; coset proof here)][eisele-margolis2018zassenhaus]. -/
theorem planeBlock_shift_eq {K : Type*} [Field K] [Fintype K]
    (i : Option (Option K)) {x y : K × K} (h : lineValue i x = lineValue i y) :
    planeBlock K i * single (Multiplicative.ofAdd x) 1 =
      planeBlock K i * single (Multiplicative.ofAdd y) 1 := by
  classical
  ext t
  obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective t
  simp only [coeff_mul_single_apply, mul_one, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg,
    coeff_planeBlock]
  exact coeff_eq rfl (by rw [value_sub, value_sub, h])

end MathlibExt.GroupTheory.ZassenhausConjecture
