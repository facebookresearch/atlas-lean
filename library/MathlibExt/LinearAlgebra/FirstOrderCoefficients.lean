/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.BigOperators.Fin
public meta import Mathlib.Tactic

/-!
# First-order maps on doubled coefficient modules

A pair of linear maps f,df acts on X×X by
(x,y) ↦ (f(x),df(x)+f(y)).
These are actual linear maps. Composition, finite sums and powers
compute their first-order components. This supplies operator bookkeeping
for a derivation coefficient extension without a new Hochschild complex.
-/

@[expose] public noncomputable section

open scoped BigOperators

universe u v w z

namespace MathlibExt.LinearAlgebra.FirstOrder

variable {R : Type u} [CommRing R]
  {X : Type v} [AddCommGroup X] [Module R X]
  {Y : Type w} [AddCommGroup Y] [Module R Y]
  {Z : Type z} [AddCommGroup Z] [Module R Z]

/-- The actual linear map represented by a first-order coefficient pair. -/
def lift (f df : X →ₗ[R] Y) : X × X →ₗ[R] Y × Y where
  toFun x := (f x.1, df x.1 + f x.2)
  map_add' x y := by
    ext <;> simp [map_add]
    abel
  map_smul' r x := by
    ext <;> simp [map_smul, smul_add]

/-- The first component of `lift f df x` is `f` applied to the first component of `x`. -/
@[simp]
theorem lift_fst (f df : X →ₗ[R] Y) (x : X × X) : (lift f df x).1 = f x.1 := rfl

/-- The second component of `lift f df x` is `df x.1 + f x.2`. -/
@[simp]
theorem lift_snd (f df : X →ₗ[R] Y) (x : X × X) :
    (lift f df x).2 = df x.1 + f x.2 := rfl

/-- Composition is the actual first-order product rule. -/
theorem lift_comp (f df : X →ₗ[R] Y) (g dg : Y →ₗ[R] Z) :
    (lift g dg).comp (lift f df) =
      lift (g.comp f) (dg.comp f + g.comp df) := by
  ext x <;> simp [lift, add_assoc]

/-- The identity has zero first-order component. -/
@[simp]
theorem lift_id : lift (LinearMap.id : X →ₗ[R] X) 0 = LinearMap.id := by
  ext x <;> simp [lift]

/-- The zero pair is the zero map on the actual doubled modules. -/
@[simp]
theorem lift_zero : lift (0 : X →ₗ[R] Y) 0 = 0 := by ext x <;> simp [lift]

/-- Addition is computed componentwise on coefficient pairs. -/
theorem lift_add (f df g dg : X →ₗ[R] Y) :
    lift (f + g) (df + dg) = lift f df + lift g dg := by
  ext x <;> simp [lift]

/-- Integer signs act on both actual coefficient components. -/
theorem lift_zsmul (n : ℤ) (f df : X →ₗ[R] Y) :
    lift (n • f) (n • df) = n • lift f df := by
  ext x <;> simp [lift]

/-- Ground-ring scalars act on both actual coefficient components. -/
theorem lift_smul (r : R) (f df : X →ₗ[R] Y) :
    lift (r • f) (r • df) = r • lift f df := by
  ext x <;> simp [lift]

/-- Negation is computed in both coefficient components. -/
theorem lift_neg (f df : X →ₗ[R] Y) : lift (-f) (-df) = -lift f df := by
  ext x <;> simp [lift]

/-- Subtraction is computed in both actual coefficient components. -/
theorem lift_sub (f df g dg : X →ₗ[R] Y) :
    lift (f - g) (df - dg) = lift f df - lift g dg := by
  rw [sub_eq_add_neg, sub_eq_add_neg, lift_add, lift_neg, sub_eq_add_neg]

/-- The first-order coefficient of a finite operator sum is its finite coefficient sum. -/
theorem lift_sum {I : Type*} (s : Finset I) (f df : I → X →ₗ[R] Y) :
    lift (∑ i ∈ s, f i) (∑ i ∈ s, df i) = ∑ i ∈ s, lift (f i) (df i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi h =>
      simp only [Finset.sum_insert hi, lift_add, h]

/-- The explicit first-order coefficient of an endomorphism power. -/
def powerCoefficient (f df : Module.End R X) : ℕ → Module.End R X
  | 0 => 0
  | j + 1 => df.comp (f ^ j) + f.comp (powerCoefficient f df j)

/-- Every first-order endomorphism power has its computed diagonal and lower-left coefficients. -/
theorem lift_pow (f df : Module.End R X) (j : ℕ) :
    lift f df ^ j = lift (f ^ j) (powerCoefficient f df j) := by
  induction j with
  | zero =>
      simp only [pow_zero, powerCoefficient]
      change (LinearMap.id : X × X →ₗ[R] X × X) =
        lift (LinearMap.id : X →ₗ[R] X) 0
      exact (lift_id (R := R) (X := X)).symm
  | succ j h =>
      rw [pow_succ', h]
      change (lift f df).comp (lift (f ^ j) (powerCoefficient f df j)) = _
      rw [lift_comp]
      simp only [powerCoefficient, ← Module.End.mul_eq_comp, ← pow_succ']

/-- The first-order coefficient of a power is the literal sum over its differentiated factor. -/
theorem powerCoefficient_sum (f df : Module.End R X) (j : ℕ) :
    powerCoefficient f df j =
      ∑ r ∈ Finset.range j, (f ^ r).comp (df.comp (f ^ (j - 1 - r))) := by
  induction j with
  | zero => simp [powerCoefficient]
  | succ j h =>
      let term (r : ℕ) : Module.End R X := (f ^ r).comp (df.comp (f ^ (j - 1 - r)))
      have hcomp : f.comp (∑ r ∈ Finset.range j, term r) =
          ∑ r ∈ Finset.range j, f.comp (term r) := by
        apply LinearMap.ext
        intro x
        simpa only [LinearMap.comp_apply, LinearMap.sum_apply] using
          (map_sum f (fun r => term r x) (Finset.range j))
      rw [powerCoefficient, h]
      change df.comp (f ^ j) + f.comp (∑ r ∈ Finset.range j, term r) = _
      rw [hcomp, Finset.sum_range_succ', add_comm (df.comp (f ^ j))]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_
      · intro r _
        dsimp only [term]
        have hsub : j + 1 - 1 - (r + 1) = j - 1 - r := by omega
        rw [hsub, pow_succ' f r, Module.End.mul_eq_comp, LinearMap.comp_assoc]
      · simp only [pow_zero, Module.End.one_eq_id, LinearMap.id_comp]
        have hj : j + 1 - 1 - 0 = j :=
          (Nat.sub_zero (j + 1 - 1)).trans (Nat.add_sub_cancel j 1)
        exact congrArg (fun n : ℕ => df.comp (f ^ n)) hj.symm

/-- A first-order norm has the actual ordinary norm and the computed finite power coefficients. -/
theorem lift_norm (f df : Module.End R X) (n : ℕ) :
    (∑ j ∈ Finset.range n, lift f df ^ j) =
      lift (∑ j ∈ Finset.range n, f ^ j)
        (∑ j ∈ Finset.range n, powerCoefficient f df j) := by
  simp only [lift_pow]
  exact (lift_sum (Finset.range n) (fun j => f ^ j) (powerCoefficient f df)).symm

/-- Equality of actual first-order maps detects their lower-left coefficients. -/
theorem coefficient_eq_of_lift_eq {f df g dg : X →ₗ[R] Y}
    (h : lift f df = lift g dg) : df = dg := by
  ext x
  have hx := congrArg Prod.snd (DFunLike.congr_fun h (x, 0))
  simpa only [lift_snd, map_zero, add_zero] using hx

end MathlibExt.LinearAlgebra.FirstOrder
