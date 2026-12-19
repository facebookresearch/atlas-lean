/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.Int.Basic
public import Mathlib.GroupTheory.OrderOfElement
public meta import Mathlib.Tactic

/-!
# A nonzero order-three class in the lim-one of the integral doubling tower

The original inverse sequence has object ℤ and transition multiplication
by two. Its native difference has coordinates x_n - 2*x_(n+1).
The representative is 1 in even positions and 0 in odd positions.

Three times that representative is the boundary of the periodic tuple
(-1,-2,-1,-2,...). A hypothetical boundary for the representative forces
3*x_0+1 to be divisible by every power of four. Native integer size and
divisibility imply that integer is zero, contradicting its residue modulo
three. No completion, p-adic object or nonzero class is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace MathlibExtTest.IntegralDoublingLimOne

abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- The original integral scalar map, with its literal coefficient value. -/
def integerScalar (a : ℤ) : Z ⟶ Z :=
  ModuleCat.ofHom
    { toFun := fun z => a * z
      map_add' := by intro x y; ring
      map_smul' := by intro r z; simp only [smul_eq_mul]; ring }

@[simp]
theorem integerScalar_apply (a z : ℤ) : (integerScalar a).hom z = a * z := rfl

/-- The actual inverse tower, with every bonding map multiplication by two. -/
def tower : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  Functor.ofOpSequence (X := fun _ => Z) (fun _ => integerScalar 2)

@[simp]
theorem tower_transition (n : ℕ) :
    tower.map (homOfLE (Nat.le_succ n)).op = integerScalar 2 := by
  simpa only [tower] using
    Functor.ofOpSequence_map_homOfLE_succ (fun _ => integerScalar 2) n

abbrev family : ℕ → ModuleCat.{0} ℤ := fun n => tower.obj (op n)
abbrev product : ModuleCat.{0} ℤ := sequentialProduct tower

/-- The original alternating representative coordinates. -/
def rCoord (n : ℕ) : ℤ := if n % 2 = 0 then 1 else 0

/-- Periodic coordinates whose native difference is three times the representative. -/
def xCoord (n : ℕ) : ℤ := if n % 2 = 0 then -1 else -2

private theorem rCoord_even (k : ℕ) : rCoord (2 * k) = 1 := by
  simp [rCoord, Nat.mul_mod]

private theorem rCoord_odd (k : ℕ) : rCoord (2 * k + 1) = 0 := by
  simp [rCoord, Nat.add_mod, Nat.mul_mod]

private theorem xCoord_difference (n : ℕ) :
    xCoord n - 2 * xCoord (n + 1) = 3 * rCoord n := by
  by_cases hn : n % 2 = 0
  · have hnext : (n + 1) % 2 = 1 := by omega
    simp [xCoord, rCoord, hn, hnext]
  · have hn' : n % 2 = 1 := by omega
    have hnext : (n + 1) % 2 = 0 := by omega
    simp [xCoord, rCoord, hn, hn', hnext]

private theorem lt_four_pow (k : ℕ) : k < (4 : ℕ) ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

private theorem eq_zero_of_all_four_pow_dvd (a : ℤ)
    (h : ∀ k : ℕ, (4 : ℤ) ^ k ∣ a) : a = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h a.natAbs)
  have h4 : Int.natAbs (4 : ℤ) = (4 : ℕ) := rfl
  simpa only [Int.natAbs_pow, h4] using lt_four_pow a.natAbs

private theorem integer_boundary_impossible (x : ℕ → ℤ)
    (h : ∀ n, x n - 2 * x (n + 1) = rCoord n) : False := by
  have pair : ∀ k, x (2 * k) = 1 + 4 * x (2 * (k + 1)) := by
    intro k
    have he := h (2 * k)
    have ho := h (2 * k + 1)
    have hi : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [rCoord_even] at he
    rw [rCoord_odd, hi] at ho
    linarith
  have hp : ∀ k : ℕ, 3 * x 0 + 1 = (4 : ℤ) ^ k * (3 * x (2 * k) + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, pair k, pow_succ]
      ring
  have hd : ∀ k : ℕ, (4 : ℤ) ^ k ∣ 3 * x 0 + 1 := by
    intro k
    exact ⟨3 * x (2 * k) + 1, hp k⟩
  have hz := eq_zero_of_all_four_pow_dvd (3 * x 0 + 1) hd
  have hm := congrArg (fun z : ℤ => z % 3) hz
  norm_num [Int.add_emod, Int.mul_emod] at hm

/-- Insert the original alternating coordinates into the actual categorical product. -/
def rMap : Z ⟶ product := Pi.lift (fun n => integerScalar (rCoord n))

/-- Insert the periodic boundary coordinates into that same categorical product. -/
def xMap : Z ⟶ product := Pi.lift (fun n => integerScalar (xCoord n))

@[reassoc (attr := simp)]
theorem rMap_π (n : ℕ) : rMap ≫ Pi.π family n = integerScalar (rCoord n) :=
  Pi.lift_comp_π _ _

@[reassoc (attr := simp)]
theorem xMap_π (n : ℕ) : xMap ≫ Pi.π family n = integerScalar (xCoord n) :=
  Pi.lift_comp_π _ _

/-- The actual maps into the product satisfy the original identity-minus-shift equation. -/
theorem periodic_boundary_map :
    xMap ≫ sequentialDifference tower = integerScalar 3 ≫ rMap := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
    xMap_π, xMap_π_assoc, rMap_π, tower_transition]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change xCoord n * z - 2 * (xCoord (n + 1) * z) = rCoord n * (3 * z)
  calc
    _ = (xCoord n - 2 * xCoord (n + 1)) * z := by ring
    _ = (3 * rCoord n) * z := by rw [xCoord_difference]
    _ = _ := by ring

/-- The actual element representative is chosen before taking its cokernel class. -/
def representative : product := rMap.hom 1

/-- The actual periodic preimage element. -/
def periodicPreimage : product := xMap.hom 1

@[simp]
theorem representative_π (n : ℕ) : (Pi.π family n).hom representative = rCoord n := by
  have h := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) (rMap_π n)
  simpa only [representative, ModuleCat.hom_comp, LinearMap.comp_apply,
    integerScalar_apply, mul_one] using h

/-- Three times the original representative is an actual boundary. -/
theorem periodic_boundary :
    (sequentialDifference tower).hom periodicPreimage = (3 : ℕ) • representative := by
  have h := congrArg (fun f : Z ⟶ product => f.hom (1 : ℤ)) periodic_boundary_map
  change (sequentialDifference tower).hom periodicPreimage = rMap.hom 3 at h
  have hs := rMap.hom.map_nsmul (1 : ℤ) 3
  have hn : (3 : ℕ) • (1 : ℤ) = (3 : ℤ) := by norm_num
  rw [hn] at hs
  exact h.trans hs

/-- The ORIGINAL native sequentialLimOne class of the alternating representative. -/
def alternatingClass : sequentialLimOne tower := (sequentialLimOneπ tower).hom representative

/-- The class is killed by three using the actual native boundary and quotient projection. -/
theorem alternatingClass_three : (3 : ℕ) • alternatingClass = 0 := by
  have hzero : integerScalar 3 ≫ rMap ≫ sequentialLimOneπ tower = 0 := by
    rw [← Category.assoc, ← periodic_boundary_map, Category.assoc,
      sequentialDifference_comp_limOneπ, comp_zero]
  have hv := congrArg (fun f : Z ⟶ sequentialLimOne tower => f.hom (1 : ℤ)) hzero
  change (rMap ≫ sequentialLimOneπ tower).hom 3 = 0 at hv
  have hs := (rMap ≫ sequentialLimOneπ tower).hom.map_nsmul (1 : ℤ) 3
  have hn : (3 : ℕ) • (1 : ℤ) = (3 : ℤ) := by norm_num
  rw [hn] at hs
  change (3 : ℕ) • (rMap ≫ sequentialLimOneπ tower).hom 1 = 0
  exact hs.symm.trans hv

/-- No actual product element has native difference equal to the original representative. -/
theorem representative_not_boundary :
    ¬ ∃ x : product, (sequentialDifference tower).hom x = representative := by
  rintro ⟨x, hx⟩
  let a : ℕ → ℤ := fun n => (Pi.π family n).hom x
  have ha : ∀ n, a n - 2 * a (n + 1) = rCoord n := by
    intro n
    have hδ := congrArg (fun f : product ⟶ Z => f.hom x) (sequentialDifference_π tower n)
    have hd : (Pi.π family n).hom ((sequentialDifference tower).hom x) =
        a n - 2 * a (n + 1) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sub,
        LinearMap.sub_apply, tower_transition, integerScalar_apply] using hδ
    have hp := congrArg (fun y : product => (Pi.π family n).hom y) hx
    exact hd.symm.trans (hp.trans (representative_π n))
  exact integer_boundary_impossible a ha

/-- Native exactness turns a zero cokernel class into a boundary, which the recurrence forbids. -/
theorem alternatingClass_ne_zero : alternatingClass ≠ 0 := by
  intro hz
  have hex := (ShortComplex.moduleCat_exact_iff
    (ShortComplex.mk (sequentialDifference tower) (sequentialLimOneπ tower)
      (sequentialDifference_comp_limOneπ tower))).mp
        (sequentialDifference_limOne_exact tower)
  obtain ⟨x, hx⟩ := hex representative hz
  exact representative_not_boundary ⟨x, hx⟩

/-- Nonzeroness and the prime-three annihilator give exact additive order three. -/
theorem alternatingClass_order : addOrderOf alternatingClass = 3 := by
  have hd : addOrderOf alternatingClass ∣ 3 :=
    addOrderOf_dvd_of_nsmul_eq_zero alternatingClass_three
  rcases (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd
      (addOrderOf alternatingClass) hd with h | h
  · exact False.elim (alternatingClass_ne_zero (AddMonoid.addOrderOf_eq_one_iff.mp h))
  · exact h

end MathlibExtTest.IntegralDoublingLimOne

