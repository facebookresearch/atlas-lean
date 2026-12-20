/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DegreewiseWedgeKernelSequence
public import MathlibExtTest.Algebra.Homology.WedgePolynomialXYQuotient
public import MathlibExtTest.Algebra.Homology.WedgeRankOneTensorDifferential
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# A polynomial two-term complex and its wedge boundary representative

The differential on `R²` has matrix `[[X,Y],[0,0]]` over `R=F₂[X,Y]`.
Its exterior word is a cycle. The tensor lift of that word has differential
`XY(e₀⊗e₀)`, which lies in the wedge kernel. The connecting-map
formula identifies the boundary of the word with the homology class of
this diagonal representative.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.WedgePolynomialXYComplex

open CategoryTheory Limits exteriorPower
open WedgePolynomialXYQuotient WedgeRankOneTensorDifferential
open scoped TensorProduct

/-- The two-term modules have two free coordinates over the polynomial ring.

\(M=R e_0\oplus R e_1\).

Source: derived here. -/
abbrev XYModule := XYRing × XYRing

/-- The first coordinate vector is the tensor diagonal used below.

\(e_0=(1,0)\).

Source: derived here. -/
def e₀ : XYModule := (1, 0)

/-- The second coordinate vector gives the exterior cycle.

\(e_1=(0,1)\).

Source: derived here. -/
def e₁ : XYModule := (0, 1)

/-- The complex has `R²` in degrees one and zero and the zero module elsewhere.

\(K_1=K_0=R^2,\quad K_n=0\;(n\ge2)\).

Source: derived here. -/
def xyModules : ℕ → ModuleCat XYRing
  | 0 => ModuleCat.of XYRing XYModule
  | 1 => ModuleCat.of XYRing XYModule
  | _ + 2 => ModuleCat.of XYRing (Fin 0 → XYRing)

/-- Its only nonzero differential is the two-column polynomial map.

\(d_1(a,b)=(Xa+Yb,0)\).

Source: derived here. -/
def xyDifferential : ∀ n, xyModules (n + 1) ⟶ xyModules n
  | 0 => ModuleCat.ofHom (rankOneMap XYRing x y)
  | _ + 1 => 0

private theorem xyDifferential_sq (n : ℕ) :
    xyDifferential (n + 1) ≫ xyDifferential n = 0 := by
  cases n <;> simp only [xyDifferential, zero_comp]

/-- The chain complex is defined by these degree modules and differentials.

\(K=(R^2\xrightarrow{A_{X,Y}}R^2)\).

Source: derived here. -/
def xyComplex : ChainComplex (ModuleCat XYRing) ℕ :=
  ChainComplex.of xyModules xyDifferential (by exact xyDifferential_sq)

/-- Its differential from degree one to degree zero is the displayed matrix map.

\(d_{1,0}=A_{X,Y}\).

Source: derived here. -/
theorem xyComplex_d_one_zero :
    xyComplex.d 1 0 = ModuleCat.ofHom (rankOneMap XYRing x y) := by
  exact ChainComplex.of_d xyModules xyDifferential 0

/-- The degreewise wedge-kernel short sequence belongs to this chain complex.

\(S(K):D(K)\to T(K)\to\Lambda^2(K)\).

Source: derived here. -/
abbrev xySequence := degreewiseWedgeKernelSequence XYRing (ComplexShape.down ℕ) xyComplex

/-- This sequence is short exact at every degree and hence as a sequence of complexes.

\(S(K)\text{ is short exact}\).

Source: derived here. -/
def xySequenceShortExact : xySequence.ShortExact :=
  degreewiseWedgeKernelSequence_shortExact XYRing (ComplexShape.down ℕ) xyComplex

/-- The chosen tensor lift is the ordered off-diagonal tensor.

\(t=e_0\otimes e_1\).

Source: derived here. -/
def tensorLift : XYModule ⊗[XYRing] XYModule := e₀ ⊗ₜ[XYRing] e₁

/-- The exterior word is the image of this tensor under wedge.

\(w=e_0\wedge e_1=\mu(t)\).

Source: derived here. -/
def wedgeWord : ⋀[XYRing]^2 XYModule := twoTensorWedge XYRing XYModule tensorLift

/-- The diagonal tensor has zero wedge by alternation, without cancelling two.

\(\mu(e_0\otimes e_0)=0\).

Source: derived here. -/
theorem diagonalTensor_wedge_zero :
    twoTensorWedge XYRing XYModule (e₀ ⊗ₜ[XYRing] e₀) = 0 := by
  rw [twoTensorWedge_tmul]
  exact (ιMulti XYRing 2).map_eq_zero_of_eq ![e₀, e₀]
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by rfl) (by decide)

/-- The diagonal tensor is a point of the wedge kernel.

\(d_{00}=e_0\otimes e_0\in\ker\mu\).

Source: derived here. -/
def diagonalPoint : LinearMap.ker (twoTensorWedge XYRing XYModule) :=
  ⟨e₀ ⊗ₜ[XYRing] e₀, diagonalTensor_wedge_zero⟩

/-- The exterior word is annihilated by the exterior differential.

\(\Lambda^2(A_{X,Y})(w)=0\).

Source: derived here. -/
theorem wedgeWord_cycle : map 2 (rankOneMap XYRing x y) wedgeWord = 0 := by
  change map 2 (rankOneMap XYRing x y) (twoTensorWedge XYRing XYModule tensorLift) = 0
  rw [LinearMap.congr_fun (twoTensorWedge_naturality XYRing XYModule
    (rankOneMap XYRing x y)) tensorLift]
  rw [rankOneMap_tensor_lift, map_smul, diagonalTensor_wedge_zero, smul_zero]

/-- The scalar exterior point selects the degree-one cycle `w`.

\(x_3(r)=r w\).

Source: derived here. -/
def exteriorPoint : ModuleCat.of XYRing XYRing ⟶ xySequence.X₃.X 1 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton XYRing _ (ULift.up wedgeWord))

/-- The scalar tensor point selects the lift `t` of that exterior cycle.

\(x_2(r)=r t\).

Source: derived here. -/
def tensorPoint : ModuleCat.of XYRing XYRing ⟶ xySequence.X₂.X 1 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton XYRing _ (ULift.up tensorLift))

/-- The scalar kernel point is the diagonal boundary representative.

\(x_1(r)=rXY d_{00}\).

Source: derived here. -/
def kernelPoint : ModuleCat.of XYRing XYRing ⟶ xySequence.X₁.X 0 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton XYRing _
    (ULift.up ((x * y) • diagonalPoint)))

private theorem exteriorPoint_cycle : exteriorPoint ≫ xySequence.X₃.d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  apply ULift.ext
  change map 2 (rankOneMap XYRing x y) (r • wedgeWord) = 0
  rw [map_smul, wedgeWord_cycle, smul_zero]

private theorem tensorPoint_lifts : tensorPoint ≫ xySequence.g.f 1 = exteriorPoint := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  apply ULift.ext
  change twoTensorWedge XYRing XYModule (r • tensorLift) = r • wedgeWord
  rw [map_smul]
  rfl

private theorem kernelPoint_lifts :
    kernelPoint ≫ xySequence.f.f 0 = tensorPoint ≫ xySequence.X₂.d 1 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  apply ULift.ext
  change r • ((x * y) • (e₀ ⊗ₜ[XYRing] e₀)) =
    TensorProduct.map (rankOneMap XYRing x y) (rankOneMap XYRing x y) (r • tensorLift)
  rw [map_smul]
  exact congrArg (r • ·) (rankOneMap_tensor_lift XYRing x y).symm

private theorem down_next_zero : (ComplexShape.down ℕ).next 0 = 0 := by
  apply ComplexShape.next_eq_self'
  intro n hn
  exact Nat.succ_ne_zero n hn

private theorem kernelPoint_cycle : kernelPoint ≫ xySequence.X₁.d 0 0 = 0 := by
  rw [xySequence.X₁.shape 0 0 (by decide), comp_zero]

/-- The exterior cycle gives its degree-one homology class map.

\([w]:R\to H_1(\Lambda^2(K))\).

Source: derived here. -/
def exteriorClass : ModuleCat.of XYRing XYRing ⟶ xySequence.X₃.homology 1 :=
  xySequence.X₃.liftCycles exteriorPoint 0
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
    (by exact exteriorPoint_cycle) ≫ xySequence.X₃.homologyπ 1

/-- The diagonal representative gives its degree-zero homology class map.

\([XYd_{00}]:R\to H_0(D(K))\).

Source: derived here. -/
def boundaryClass : ModuleCat.of XYRing XYRing ⟶ xySequence.X₁.homology 0 :=
  xySequence.X₁.liftCycles kernelPoint 0 (by exact down_next_zero)
    (by exact kernelPoint_cycle) ≫
    xySequence.X₁.homologyπ 0

/-- Connecting-map evaluation sends the exterior word to this diagonal class.

\(\partial([w])=[XYd_{00}]\).

Source: derived here. -/
theorem boundary_on_word :
    exteriorClass ≫ xySequenceShortExact.δ 1 0 (show (ComplexShape.down ℕ).Rel 1 0 from rfl) =
      boundaryClass := by
  exact xySequenceShortExact.δ_eq 1 0 (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
    exteriorPoint exteriorPoint_cycle tensorPoint tensorPoint_lifts
    kernelPoint kernelPoint_lifts 0 down_next_zero

end MathlibExtTest.WedgePolynomialXYComplex
