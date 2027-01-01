/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberLocalCriteria
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.FinCases

/-!
# A nontrivial fiber of multiplication by two on ZMod four

Let `V` be the rank-one `ZMod 4` module. The short complex with first
map zero and last map multiplication by two has a nontrivial fiber over
zero: the middle maps zero and multiplication by two are distinct.
Their native-kernel difference is nonzero and reconstructs the scalar
two map. The row has no section for its last map, since its value at
one would require solving `2x=1` in `ZMod 4`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace KernelEndpointFiberZModFour

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

abbrev R := ZMod 4
abbrev C := ModuleCat.{0} R
abbrev V : C := ModuleCat.of R R

/-- Multiplication by two is the last map of the row.

\(g(x)=2x\).

Source: defined here. -/
def twice : V ⟶ V := ModuleCat.ofHom ((2 : R) • LinearMap.id)

/-- The short complex has zero first map and last map twice.

\(S=(V\xrightarrow{0}V\xrightarrow{2}V)\).

Source: defined here. -/
def row : ShortComplex C := ShortComplex.mk (0 : V ⟶ V) twice (by simp)

/-- The zero middle map belongs to the zero-endpoint fiber.

\(b=0\in\operatorname{Fiber}_S(V,0)\).

Source: defined here. -/
def base : row.endpointFiber (0 : V ⟶ row.X₃) :=
  ⟨(0 : V ⟶ row.X₂), by rw [zero_comp]⟩

/-- Multiplication by two is another lift of the zero endpoint.

\(x=2\,1_V\in\operatorname{Fiber}_S(V,0)\).

Source: defined here. -/
def point : row.endpointFiber (0 : V ⟶ row.X₃) :=
  ⟨twice, by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let z : ZMod 4 := x
    change (2 : ZMod 4) * ((2 : ZMod 4) * z) = 0
    have htwo : (2 : ZMod 4) * 2 = 0 := by decide
    rw [← mul_assoc, htwo, zero_mul]⟩

/-- Multiplication by two is nonzero, as seen at one.

\(2\,1_V\ne0\).

Source: derived here. -/
theorem twice_ne_zero : twice ≠ 0 := by
  intro h
  have hh := congrArg (fun f : V ⟶ V => f.hom (1 : R)) h
  change (2 : ZMod 4) * 1 = 0 at hh
  exact (by decide : (2 : ZMod 4) * 1 ≠ 0) hh

/-- The two zero-endpoint lifts are distinct.

\(x\ne b\).

Source: derived here. -/
theorem point_ne_base : point ≠ base := by
  intro h
  exact twice_ne_zero (congrArg Subtype.val h)

/-- The kernel difference reconstructs the scalar-two middle map.

\(d_K(x,b)\star\iota_g=2\,1_V\).

Source: derived here. -/
theorem difference_ι : kernelFiberDifference point base ≫ kernel.ι row.g = twice := by
  have hι := kernelFiberDifference_ι (S := row) (y := (0 : V ⟶ row.X₃)) point base
  exact hι.trans (by
    change twice - (0 : V ⟶ V) = twice
    exact sub_zero twice)

/-- The native kernel difference of the two lifts is nonzero.

\(d_K(x,b)\ne0\).

Source: derived here. -/
theorem difference_ne_zero : kernelFiberDifference point base ≠ 0 := by
  intro h
  have hh := difference_ι
  rw [h, zero_comp] at hh
  exact twice_ne_zero hh.symm

/-- Multiplication by two cannot have a right inverse on the rank-one ZMod four module.

\(\nexists r:V\to V,\ r\star2\,1_V=1_V\).

Source: derived here. -/
theorem twice_no_section : ¬ ∃ r : V ⟶ V, r ≫ twice = 𝟙 V := by
  rintro ⟨r, hr⟩
  have h := congrArg (fun f : V ⟶ V => f.hom (1 : R)) hr
  let z : ZMod 4 := r.hom (1 : R)
  change (2 : ZMod 4) * z = 1 at h
  exact (by decide : ∀ v : ZMod 4, (2 : ZMod 4) * v ≠ 1) z h

/-- The short complex has no splitting.

\(\neg\operatorname{Nonempty}(S.\operatorname{Splitting})\).

Source: derived here. -/
theorem row_not_split : ¬ Nonempty row.Splitting := by
  rintro ⟨s⟩
  exact twice_no_section ⟨s.s, s.s_g⟩

end KernelEndpointFiberZModFour
