/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.PositiveDiskPairHomology
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Two detected cubic mixed homology classes

For the disk pair on two rank-two modules, the cubic interior module contains the weights
`(2,1)` and `(1,2)`. Exterior-basis coordinates and ordered tensor evaluations detect a
unit class in each weight. These detectors remain valid over arbitrary nonzero commutative
rings, including the integers and characteristic two.

\(\epsilon_{21}(g_{21})=1,\quad\epsilon_{21}(g_{12})=0,
  \quad\epsilon_{12}(g_{12})=1\).

Source: derived here.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.PositiveExteriorCubicClasses

open CategoryTheory Limits HomologicalComplex exteriorPower
open scoped TensorProduct DirectSum

variable (R : Type*) [CommRing R]

/-- The endpoint module is the rank-two coordinate module.

\(P=R^2\).

Source: derived here. -/
abbrev P : ModuleCat R := ModuleCat.of R (Fin 2 → R)

/-- The coordinate basis supplies the two exterior generators.

\(b_i(j)=\delta_{ij}\).

Source: derived here. -/
def basis : Module.Basis (Fin 2) R (P R) := Pi.basisFun R (Fin 2)

/-- The full ordered rank-two subset indexes the exterior basis vector.

\(s=\{0,1\}\).

Source: derived here. -/
def fullIndex : Set.powersetCard (Fin 2) 2 :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.refl (Fin 2))

/-- The degree-two exterior basis vector is the ordered volume element.

\(v_2=b_0\wedge b_1\).

Source: derived here. -/
def volume : ⋀[R]^2 (P R) := (basis R).exteriorPower 2 fullIndex

/-- The degree-one exterior vector is the inverse degree-one coordinate of the first basis vector.

\(v_1=\iota_1(b_0)\).

Source: derived here. -/
def vector : ⋀[R]^1 (P R) := (_root_.exteriorPower.oneEquiv R (P R)).symm ((basis R) 0)

/-- The first cubic interior index has exterior weights two and one.

\(p_{21}=(2,1)\).

Source: derived here. -/
def index21 : ProductInterior.Index 3 := ⟨⟨(2, 1), rfl⟩, by decide⟩

/-- The second cubic interior index has exterior weights one and two.

\(p_{12}=(1,2)\).

Source: derived here. -/
def index12 : ProductInterior.Index 3 := ⟨⟨(1, 2), rfl⟩, by decide⟩

/-- The first interior vector is the volume tensor the first exterior coordinate vector.

\(z_{21}=\iota_{21}(v_2\otimes v_1)\).

Source: derived here. -/
def interior21 : ProductInterior.Pieces R (P R) (P R) 3 :=
  DirectSum.lof R (ProductInterior.Index 3)
    (fun p => ProductFiltration.Piece R (P R) (P R) 3 p.val)
      index21 (volume R ⊗ₜ[R] vector R)

/-- The second interior vector reverses the two exterior degrees.

\(z_{12}=\iota_{12}(v_1\otimes v_2)\).

Source: derived here. -/
def interior12 : ProductInterior.Pieces R (P R) (P R) 3 :=
  DirectSum.lof R (ProductInterior.Index 3)
    (fun p => ProductFiltration.Piece R (P R) (P R) 3 p.val)
      index12 (vector R ⊗ₜ[R] volume R)

/-- The two-one tensor evaluation uses the volume coordinate and the first linear coordinate.

\(E_{21}(x\otimes y)=v_2^*(x)b_0^*(\operatorname{oneEquiv}(y))\).

Source: derived here. -/
def tensorRead21 : (⋀[R]^2 (P R)) ⊗[R] (⋀[R]^1 (P R)) →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map
    (((basis R).exteriorPower 2).coord fullIndex)
    (((basis R).coord 0).comp (_root_.exteriorPower.oneEquiv R (P R)).toLinearMap))

/-- The one-two tensor evaluation uses the corresponding reversed ordered coordinates.

\(E_{12}(x\otimes y)=b_0^*(\operatorname{oneEquiv}(x))v_2^*(y)\).

Source: derived here. -/
def tensorRead12 : (⋀[R]^1 (P R)) ⊗[R] (⋀[R]^2 (P R)) →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map
    (((basis R).coord 0).comp (_root_.exteriorPower.oneEquiv R (P R)).toLinearMap)
    (((basis R).exteriorPower 2).coord fullIndex))

/-- The first tensor evaluation reads its selected volume-coordinate tensor as one.

\(E_{21}(v_2\otimes v_1)=1\).

Source: derived here. -/
theorem tensorRead21_unit : tensorRead21 R (volume R ⊗ₜ[R] vector R) = 1 := by
  classical
  simp only [tensorRead21, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, volume, vector, LinearEquiv.apply_symm_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]

/-- The reversed tensor evaluation reads its selected tensor as one.

\(E_{12}(v_1\otimes v_2)=1\).

Source: derived here. -/
theorem tensorRead12_unit : tensorRead12 R (vector R ⊗ₜ[R] volume R) = 1 := by
  classical
  simp only [tensorRead12, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, volume, vector, LinearEquiv.apply_symm_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]

/-- The first interior readout extracts its own exterior tensor weight.

\(\epsilon_{21}:G_3(P,P)\to R\).

Source: derived here. -/
def read21 : ProductInterior.Pieces R (P R) (P R) 3 →ₗ[R] R :=
  (tensorRead21 R).comp (DirectSum.component R (ProductInterior.Index 3)
    (fun p => ProductFiltration.Piece R (P R) (P R) 3 p.val) index21)

/-- The second interior readout extracts the other exterior tensor weight.

\(\epsilon_{12}:G_3(P,P)\to R\).

Source: derived here. -/
def read12 : ProductInterior.Pieces R (P R) (P R) 3 →ₗ[R] R :=
  (tensorRead12 R).comp (DirectSum.component R (ProductInterior.Index 3)
    (fun p => ProductFiltration.Piece R (P R) (P R) 3 p.val) index12)

/-- The first readout detects the first interior vector.

\(\epsilon_{21}(z_{21})=1\).

Source: derived here. -/
theorem read21_self : read21 R (interior21 R) = 1 := by
  classical
  simp only [read21, interior21, LinearMap.comp_apply, DirectSum.component.lof_self,
    tensorRead21_unit]

/-- The first readout kills the other interior weight.

\(\epsilon_{21}(z_{12})=0\).

Source: derived here. -/
theorem read21_other : read21 R (interior12 R) = 0 := by
  classical
  have h : index12 ≠ index21 := by
    intro he
    have hv := congrArg (fun p : ProductInterior.Index 3 => p.val.val.1) he
    change (1 : ℕ) = 2 at hv
    omega
  simp only [read21, interior12, LinearMap.comp_apply, DirectSum.component.of,
    dif_neg h, map_zero]

/-- The second readout detects the reversed interior vector.

\(\epsilon_{12}(z_{12})=1\).

Source: derived here. -/
theorem read12_self : read12 R (interior12 R) = 1 := by
  classical
  simp only [read12, interior12, LinearMap.comp_apply, DirectSum.component.lof_self,
    tensorRead12_unit]

/-- The first cubic mixed homology class is defined by the computed inverse interior coordinate.

\(g_{21}=\Phi_3^{-1}(z_{21})\).

Source: derived here. -/
def class21 := positiveDiskPairHomologySection R 3 (P R) (P R) (interior21 R)

/-- The second cubic mixed homology class is the inverse coordinate of the reversed vector.

\(g_{12}=\Phi_3^{-1}(z_{12})\).

Source: derived here. -/
def class12 := positiveDiskPairHomologySection R 3 (P R) (P R) (interior12 R)

/-- A cubic mixed homology class has its prescribed interior coordinate.

\(\Phi_3(g_{21})=z_{21}\).

Source: derived here. -/
theorem class21_coordinate :
    (positiveDiskPairHomologyIso R 3 (P R) (P R)).hom (class21 R) = interior21 R :=
  congrArg (fun f => f (interior21 R)) (positiveDiskPairHomologySection_coordinate R 3 (P R) (P R))

/-- The reversed cubic class has its prescribed coordinate.

\(\Phi_3(g_{12})=z_{12}\).

Source: derived here. -/
theorem class12_coordinate :
    (positiveDiskPairHomologyIso R 3 (P R) (P R)).hom (class12 R) = interior12 R :=
  congrArg (fun f => f (interior12 R))
    (positiveDiskPairHomologySection_coordinate R 3 (P R) (P R))

/-- The first cubic homology readout is the interior detector after the computed homology
coordinate.

\(\epsilon_{H,21}=\epsilon_{21}\circ\Phi_3\).

Source: derived here. -/
def homologyRead21 :
    (positiveExteriorDiskPair R 3 (P R) (P R)).homology 1 →ₗ[R] R :=
  (read21 R).comp (positiveDiskPairHomologyIso R 3 (P R) (P R)).hom.hom

/-- The homology readout detects the first cubic class as one.

\(\epsilon_{H,21}(g_{21})=1\).

Source: derived here. -/
theorem homologyRead21_class : homologyRead21 R (class21 R) = 1 := by
  rw [homologyRead21, LinearMap.comp_apply, class21_coordinate, read21_self]

variable [Nontrivial R]

/-- The first cubic interior vector is nonzero over a nonzero coefficient ring.

\(z_{21}\ne0\).

Source: derived here. -/
theorem interior21_ne_zero : interior21 R ≠ 0 := by
  intro h
  have hr := congrArg (read21 R) h
  rw [read21_self, map_zero] at hr
  exact one_ne_zero hr

/-- The reversed cubic interior vector is also nonzero.

\(z_{12}\ne0\).

Source: derived here. -/
theorem interior12_ne_zero : interior12 R ≠ 0 := by
  intro h
  have hr := congrArg (read12 R) h
  rw [read12_self, map_zero] at hr
  exact one_ne_zero hr

/-- The two detected cubic homology classes are both nonzero.

\(g_{21}\ne0,\qquad g_{12}\ne0\).

Source: derived here. -/
theorem cubic_classes_ne_zero : class21 R ≠ 0 ∧ class12 R ≠ 0 :=
  ⟨positiveDiskPairHomologySection_ne_zero R 3 (P R) (P R) _ (interior21_ne_zero R),
    positiveDiskPairHomologySection_ne_zero R 3 (P R) (P R) _ (interior12_ne_zero R)⟩

/-- The cubic exterior disk pair is not contractible over a nonzero coefficient ring.

\(E_3(K(P,P))\not\simeq0\).

Source: derived here. -/
theorem cubic_not_contractible :
    ¬Nonempty (Homotopy (𝟙 (positiveExteriorDiskPair R 3 (P R) (P R))) 0) :=
  positiveDiskPair_not_contractible_of_interior R 3 (P R) (P R) _ (interior21_ne_zero R)

/-- Both cubic mixed classes survive over the integers.

\(g_{21},g_{12}\ne0\text{ over }\mathbb Z\).

Source: derived here. -/
theorem integer_cubic_classes : class21 ℤ ≠ 0 ∧ class12 ℤ ≠ 0 := cubic_classes_ne_zero ℤ

/-- Both cubic mixed classes survive in characteristic two.

\(g_{21},g_{12}\ne0\text{ over }\mathbb F_2\).

Source: derived here. -/
theorem charTwo_cubic_classes : class21 (ZMod 2) ≠ 0 ∧ class12 (ZMod 2) ≠ 0 :=
  cubic_classes_ne_zero (ZMod 2)

end MathlibExtTest.PositiveExteriorCubicClasses
