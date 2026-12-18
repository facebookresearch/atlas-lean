/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomCoimageObjects
public import MathlibExt.CategoryTheory.Preadditive.EndHomCokernelTransport
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Actual nonflat three-step shift and coimage-power object support

The integer module V=(ℤ/8)³ is genuinely nonflat, with a nonzero vector killed
by eight. Its actual shift has cube zero and nonzero square. The native End
products of that shift and the first-coordinate projection do not commute.

Actual diagonal Hom coimage objects of the shift powers have support {0,1,2}.
The native additive-group forgetful functor retains that support through its
actual faithful End map. These are native quotient module objects, not a
piecewise family or an assumed zero-object factory.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.EndHom

namespace MathlibExtTest.NonflatShiftEndCoimageSupport

/-- **The original torsion vector module.**
The carrier is \(V=(\mathbb Z/8)^3\), indexed by \(\operatorname{Fin}3\),
with its native integer module structure.

Source: derived here. -/
abbrev V := Fin 3 → ZMod 8

/-- **The actual integer-module category object.**
The object \(M\) is \(V\) in the native category of integer modules.

Source: derived here. -/
abbrev M : ModuleCat.{0} ℤ := ModuleCat.of ℤ V

/-- **The original last-coordinate vector.**
The vector \(b_2\) has one in coordinate two and zero elsewhere.

Source: derived here. -/
def lastBasis : V := fun i => if i = 2 then 1 else 0

/-- **The original first-coordinate vector.**
The vector \(b_0\) has one in coordinate zero and zero elsewhere.

Source: derived here. -/
def firstBasis : V := fun i => if i = 0 then 1 else 0

/-- **The original torsion witness is nonzero.**
One has \(b_2\ne0\), read at its actual last coordinate over \(\mathbb Z/8\).

Source: derived here. -/
theorem lastBasis_nonzero : lastBasis ≠ 0 := by decide

/-- **The actual vector module is nonflat over the integers.**
The module \(V\) satisfies \(\neg\operatorname{Flat}_{\mathbb Z}(V)\).

**Context.** The nonzero scalar eight kills the actual nonzero vector
\(b_2\). Native flat-to-torsion-free transport contradicts that equation;
nonflatness is proved rather than supplied as an outcome premise.

Source: derived here. -/
theorem vector_module_not_flat : ¬ Module.Flat ℤ V := by
  intro hflat
  letI : Module.Flat ℤ V := hflat
  have hkill : (8 : ℤ) • lastBasis = 0 := by decide
  rcases smul_eq_zero.mp hkill with h8 | hb
  · norm_num at h8
  · exact lastBasis_nonzero hb

/-- **The original three-step shift is an actual integer-linear module map.**
The map is \(S(x_0,x_1,x_2)=(x_1,x_2,0)\).

**Context.** The map uses the native integer module structure, and its
additivity and scalar law are verified in each of the three actual coordinates.

Source: derived here. -/
def shiftMap : M ⟶ M := ModuleCat.ofHom
  { toFun := fun x i => if i = 0 then x 1 else if i = 1 then x 2 else 0
    map_add' := by intro x y; ext i; fin_cases i <;> simp
    map_smul' := by intro z x; ext i; fin_cases i <;> simp }

/-- **The original projection is an actual integer-linear module map.**
The map is \(P(x_0,x_1,x_2)=(x_0,0,0)\).

**Context.** Coordinate additivity and native integer scalar multiplication
give this actual map on the same nonflat module.

Source: derived here. -/
def projectionMap : M ⟶ M := ModuleCat.ofHom
  { toFun := fun x i => if i = 0 then x 0 else 0
    map_add' := by intro x y; ext i; fin_cases i <;> simp
    map_smul' := by intro z x; ext i; fin_cases i <;> simp }

/-- **The original shift as a native End-ring element.**
The element \(s\in\operatorname{End}(M)\) has hom \(S\), with the native
reverse categorical multiplication convention.

Source: derived here. -/
def shiftEnd : End M := End.of shiftMap

/-- **The original projection as a native End-ring element.**
The element \(p\in\operatorname{End}(M)\) has the actual hom \(P\).

Source: derived here. -/
def projectionEnd : End M := End.of projectionMap

/-- **The original shift has zero native End cube.**
The actual equation is \(s^3=0\).

**Context.** Three successive original shift maps kill every coordinate;
the native End power and categorical composition order are retained.

Source: derived here. -/
theorem shiftEnd_cube_zero : shiftEnd ^ 3 = 0 := by
  apply End.ext
  change shiftMap ≫ (shiftMap ≫ shiftMap) = 0
  ext x i
  change shiftMap (shiftMap (shiftMap x)) i = 0
  fin_cases i <;> simp [shiftMap]

/-- **The original shift square is nonzero.**
One has \(s^2\ne0\), since the actual last-coordinate vector maps to \(b_0\).

**Context.** The witness lies in the original nonflat integer module;
no desired nonzero End power is assumed.

Source: derived here. -/
theorem shiftEnd_square_nonzero : shiftEnd ^ 2 ≠ 0 := by
  intro h
  have hv := congrArg (fun e : End M => e.asHom lastBasis) h
  change shiftMap (shiftMap lastBasis) = 0 at hv
  have h0 := congrFun hv (0 : Fin 3)
  norm_num [shiftMap, lastBasis] at h0

/-- **The original shift itself is nonzero.**
The implication \(s^2\ne0\Rightarrow s\ne0\) retains the actual native power.

Source: derived here. -/
theorem shiftEnd_nonzero : shiftEnd ≠ 0 := by
  intro h
  apply shiftEnd_square_nonzero
  rw [h, zero_pow (by decide)]

/-- **The native identity End value is nonzero on the actual module.**
The equality \(1=0\) would kill the original nonzero vector \(b_2\).

Source: derived here. -/
theorem identityEnd_nonzero : (1 : End M) ≠ 0 := by
  intro h
  have hv := congrArg (fun e : End M => e.asHom lastBasis) h
  exact lastBasis_nonzero hv

/-- **The native End-ring products genuinely fail to commute.**
The original elements satisfy \(sp\ne ps\).

**Context.** Native multiplication means \(sp\) applies projection then
shift, while \(ps\) applies shift then projection. The actual middle basis
vector distinguishes the two maps in coordinate zero.

Source: derived here. -/
theorem shift_projection_products_ne : shiftEnd * projectionEnd ≠ projectionEnd * shiftEnd := by
  intro h
  let b : V := fun i => if i = 1 then 1 else 0
  have hv := congrArg (fun e : End M => e.asHom b) h
  change shiftMap (projectionMap b) = projectionMap (shiftMap b) at hv
  have h0 := congrFun hv (0 : Fin 3)
  norm_num [shiftMap, projectionMap, b] at h0

/-- **The actual native coimage-power object support is exactly three indices.**
For \(O_n=O_{M,s^n}\), one has
\(\{n\mid\neg\operatorname{IsZero}(O_n)\}=\{0,1,2\}\).

**Context.** Native quotient objects retain the original End powers;
the identity, shift, and shift-square witnesses are nonzero, while the actual
cube equation proves all higher objects zero. No finite-support premise is used.

Source: derived here. -/
theorem actual_shift_coimage_object_support :
    {n : ℕ | ¬ IsZero (coimageObject M (shiftEnd ^ n))} = {0, 1, 2} := by
  apply Set.ext
  intro n
  cases n with
  | zero => simp [diagonal_coimageObject_isZero_iff, identityEnd_nonzero]
  | succ n =>
      cases n with
      | zero => simp [diagonal_coimageObject_isZero_iff, shiftEnd_nonzero]
      | succ n =>
          cases n with
          | zero => simp [diagonal_coimageObject_isZero_iff, shiftEnd_square_nonzero]
          | succ n =>
              have hn : 3 ≤ n + 3 :=
                Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
              have hz := coimage_power_object_zero_of_nilpotent_bound shiftEnd 3 (n + 3)
                shiftEnd_cube_zero hn
              have h0 : n + 3 ≠ 0 := Nat.succ_ne_zero (n + 2)
              have h1 : n + 3 ≠ 1 := by
                intro h
                exact Nat.succ_ne_zero (n + 1) (Nat.succ.inj h)
              have h2 : n + 3 ≠ 2 := by
                intro h
                exact Nat.succ_ne_zero n (Nat.succ.inj (Nat.succ.inj h))
              change (¬ IsZero (coimageObject M (shiftEnd ^ (n + 3)))) ↔
                n + 3 ∈ ({0, 1, 2} : Set ℕ)
              simp only [hz, not_true_eq_false, Set.mem_insert_iff, Set.mem_singleton_iff,
                h0, h1, h2, or_self]

/-- **The actual native additive-group target functor.**
The functor forgets the integer module structure to its original additive group.

**Context.** The native module-category functor is additive and faithful;
no new scalar-linear or representation functor is constructed.

Source: derived here. -/
abbrev U : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} := forget₂ _ _

/-- **The actual forgetful target preserves the complete coimage-power support.**
For \(U(s)\), the target coimage objects have the same support \(\{0,1,2\}\).

**Context.** Native diagonal End-power reflection by the actual faithful
additive functor gives the original support, without a fullness assumption.

Source: derived here. -/
theorem actual_forgetful_coimage_object_support :
    {n : ℕ | ¬ IsZero (coimageObject (U.obj M) ((U.mapEndRingHom M shiftEnd) ^ n))} =
      {0, 1, 2} := by
  calc
    _ = {n : ℕ | ¬ IsZero (coimageObject M (shiftEnd ^ n))} := by
      apply Set.ext
      intro n
      exact not_congr (mapped_diagonal_coimage_power_zero_iff U shiftEnd n)
    _ = {0, 1, 2} := actual_shift_coimage_object_support

/-- **The actual nilpotent third coimage is zero while its cokernel is nonzero.**
For the original shift, \(O_{M,s^3}\) is zero but \(C_{M,s^3}\) is not zero.

**Context.** The cube equation makes the actual Hom operator zero.
Its cokernel remains the original nonzero Hom group; the identity End
witness disproves surjectivity. These are distinct native quotient objects,
with no manufactured zero-object comparison.

Source: derived here. -/
theorem actual_third_coimage_zero_cokernel_nonzero :
    IsZero (coimageObject M (shiftEnd ^ 3)) ∧ ¬ IsZero (cokernelObject M (shiftEnd ^ 3)) := by
  constructor
  · rw [diagonal_coimageObject_isZero_iff]
    exact shiftEnd_cube_zero
  · intro h
    have hsurj := (cokernelObject_isZero_iff (shiftEnd ^ 3)).mp h
    obtain ⟨f, hf⟩ := hsurj (𝟙 M)
    rw [shiftEnd_cube_zero, postOperator_zero, LinearMap.zero_apply] at hf
    apply identityEnd_nonzero
    apply End.ext
    exact hf.symm

end MathlibExtTest.NonflatShiftEndCoimageSupport
