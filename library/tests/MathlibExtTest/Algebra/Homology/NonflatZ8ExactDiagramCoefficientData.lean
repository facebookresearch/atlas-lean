/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorCanonicalCentralizerCoefficientMaps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
meta import Mathlib.Tactic.FinCases
meta import Lean.Elab.Tactic.Omega

/-!
# Actual torsion coefficient data and tensor monicity loss over the integers

The original constant finite diagram has the integral module ZMod8 and
operator two. Its canonical centralizer contains actual coefficients two
and three. A retained nonzero tensor is killed by the original monic scalar-eight map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatZ8ExactDiagram

open CategoryTheory CategoryTheory.Limits MathlibExt.OperatorDiagram

/-- **The actual finite diagram retains the integral module ℤ/8.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

Let \(M=\mathbb Z/8\mathbb Z\), with its native \(\mathbb Z\)-module structure.
The native constant diagram \(F\) on the walking parallel pair has this original
module at both objects and identity maps on its original arrows.

Source: derived here.
-/
def F : WalkingParallelPair ⥤ ModuleCat ℤ :=
  (Functor.const WalkingParallelPair).obj (ModuleCat.of ℤ (ZMod 8))

/-- **The original diagram operator is integral scalar two.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For \(F\) above, the actual endomorphism \(b\in\operatorname{End}F\) has
\(b.\mathrm{asHom}=2\,\mathrm{id}_F\), on the original \(\mathbb Z/8\)-carriers.

Source: derived here.
-/
def b : End F := End.of ((2 : ℤ) • 𝟙 F)

/-- **The original operator itself is a canonical centralizer coefficient.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For \(b=2\,\mathrm{id}_F\), its actual coefficient
\(u_2=b\in\operatorname{Cent}(\{b\})\) satisfies the native commutation equation.

Source: derived here.
-/
def u2 : Subring.centralizer ({b} : Set (End F)) :=
  ⟨b, by
    rw [Subring.mem_centralizer_iff]
    intro g hg
    have he : g = b := Set.mem_singleton_iff.mp hg
    subst g
    rfl⟩

/-- **The actual coefficient three is identity plus the original operator.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

In the same canonical centralizer, set \(u_3=1+u_2\). Its original carrier
map is integral scalar three, with the original operator and diagram unchanged.

Source: derived here.
-/
def u3 : Subring.centralizer ({b} : Set (End F)) := 1 + u2

/-- **The original integral unit reads an actual natural coefficient.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For \(e\in\operatorname{End}F\), define
\(v(e)=e.\mathrm{asHom}_0(1)\in\mathbb Z/8\mathbb Z\), at the actual zero object.

Source: derived here.
-/
def atUnit (e : End F) : ZMod 8 := e.asHom.app WalkingParallelPair.zero (1 : ZMod 8)

/-- **Coefficient two retains its original nonzero unit value.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For \(u_2=b\), the actual unit reader is \(v(u_2)=2\ne0\) in \(\mathbb Z/8\mathbb Z\).

Source: derived here.
-/
theorem atUnit_u2 : atUnit (u2 : End F) = (2 : ZMod 8) := by decide

/-- **The actual square coefficient retains original value four.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For the native End product, \(v(u_2^2)=4\ne0\) in the original \(\mathbb Z/8\)-carrier.

Source: derived here.
-/
theorem atUnit_u2_sq : atUnit ((u2 ^ 2 : Subring.centralizer ({b} : Set (End F))) : End F) =
    (4 : ZMod 8) := by decide

/-- **The original coefficient two is nonzero in its canonical centralizer.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

Its unit reader is \(2\ne0\), so \(u_2\ne0\) as an actual natural endomorphism,
not merely as a support label.

Source: derived here.
-/
theorem u2_nonzero : u2 ≠ 0 := by
  intro h
  have hv := congrArg (fun u : Subring.centralizer ({b} : Set (End F)) => atUnit (u : End F)) h
  exact (by decide : atUnit (u2 : End F) ≠ atUnit ((0 : Subring.centralizer ({b} : Set (End F))) :
      End F)) hv

/-- **The original square coefficient is nonzero.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

Its actual value on the original unit is \(4\ne0\) in \(\mathbb Z/8\mathbb Z\);
therefore \(u_2^2\ne0\) in the canonical centralizer.

Source: derived here.
-/
theorem u2_sq_nonzero : u2 ^ 2 ≠ 0 := by
  intro h
  have hv := congrArg (fun u : Subring.centralizer ({b} : Set (End F)) => atUnit (u : End F)) h
  exact (by decide : atUnit ((u2 ^ 2 : Subring.centralizer ({b} : Set (End F))) : End F) ≠
    atUnit ((0 : Subring.centralizer ({b} : Set (End F))) : End F)) hv

/-- **The actual coefficient cube is zero on the entire original diagram.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For \(u_2=2\,\mathrm{id}_F\), its cube is integral scalar eight and annihilates
every element of each original \(\mathbb Z/8\)-carrier. Thus \(u_2^3=0\).

Source: derived here.
-/
theorem u2_cube_zero : u2 ^ 3 = 0 := by
  apply Subtype.ext
  apply End.homEquiv.injective
  apply NatTrans.ext'
  funext j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x <;> decide

/-- **The actual coefficient three has square identity.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

On each original carrier, \(u_3=3\,\mathrm{id}\) satisfies \(u_3u_3=1\)
because \(9=1\) in \(\mathbb Z/8\mathbb Z\); every original component is retained.

Source: derived here.
-/
theorem u3_square_one : u3 * u3 = 1 := by
  apply Subtype.ext
  apply End.homEquiv.injective
  apply NatTrans.ext'
  funext j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x <;> decide

/-- **The actual coefficient three is an earned canonical centralizer unit.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

The preceding original equation makes \(u_3\) its own inverse, defining an
actual unit of \(\operatorname{Cent}(\{b\})\), with no assumed target isomorphism.

Source: derived here.
-/
def u3Unit : (Subring.centralizer ({b} : Set (End F)))ˣ where
  val := u3
  inv := u3
  val_inv := u3_square_one
  inv_val := u3_square_one

/-- **The earned coefficient unit is not identity.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

Its value on the original unit is \(3\ne1\) in \(\mathbb Z/8\mathbb Z\),
so \(u_3\ne1\) in the actual canonical centralizer.

Source: derived here.
-/
theorem u3_ne_one : u3 ≠ 1 := by
  intro h
  have hv := congrArg (fun u : Subring.centralizer ({b} : Set (End F)) => atUnit (u : End F)) h
  exact (by decide : atUnit (u3 : End F) ≠ atUnit ((1 : Subring.centralizer ({b} : Set (End F))) :
      End F)) hv

/-- **The original integral scalar-eight map is monic.**
The actual map \(t:\mathbb Z\to\mathbb Z\), \(t(r)=8r\), is injective
on its original integer carrier, independently of the tensor coefficient module.

Source: derived here.
-/
theorem scalar_eight_injective : Function.Injective ((8 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  intro x y h
  change (8 : ℤ) * x = 8 * y at h
  omega

/-- **The original torsion coefficient has a nonzero native tensor unit.**
For \(M=\mathbb Z/8\mathbb Z\), the native tensor \(w=1_M\otimes1\in M\otimes\mathbb Z\)
is nonzero because the native right unit chart reads it as \(1_M\ne0\).

Source: derived here.
-/
theorem tensor_unit_nonzero : ((1 : ZMod 8) ⊗ₜ[ℤ] (1 : ℤ)) ≠ 0 := by
  intro h
  have hv := congrArg (TensorProduct.rid ℤ (ZMod 8)) h
  simp only [TensorProduct.rid_tmul, one_smul, map_zero] at hv
  exact (by decide : (1 : ZMod 8) ≠ 0) hv

/-- **The original scalar-eight tensor map kills that retained nonzero tensor.**
For the actual \(t(r)=8r\) and \(w\) above, \((1_M\otimes t)(w)=0\)
although \(t\) is monic and \(w\ne0\). This is a concrete nonflat coefficient control.

Source: derived here.
-/
theorem tensor_scalar_eight_unit_zero :
    (((8 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor (ZMod 8))
      ((1 : ZMod 8) ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
  apply (TensorProduct.rid ℤ (ZMod 8)).injective
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero]
  change (8 : ℤ) • (1 : ZMod 8) = 0
  decide

/-- **The actual torsion tensor map fails monicity on the original scalar-eight sequence.**
For \(t(r)=8r\), the map \(1_M\otimes t\) is not injective: it kills the
original \(w\ne0\). No tensor-exactness or flatness outcome is assumed.

Source: derived here.
-/
theorem tensor_scalar_eight_not_injective :
    ¬ Function.Injective (((8 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor (ZMod 8)) := by
  intro h
  exact tensor_unit_nonzero (h (tensor_scalar_eight_unit_zero.trans (map_zero _).symm))

end MathlibExtTest.NonflatZ8ExactDiagram
