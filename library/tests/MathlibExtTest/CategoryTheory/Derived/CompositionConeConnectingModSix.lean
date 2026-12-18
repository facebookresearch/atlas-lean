/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Derived.CompositionCoefficientIsoModSix
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Actual derived coefficient probes and native cone connecting signs

Let $K$ be the original zero-differential complex with regular $\mathbb Z/6$
module in every integer degree. The actual native derived scalar-three reader
defines $\phi:K\to K$. In the native cone of $\phi$, the derived scalar-two
reader followed by the first-coordinate inclusion gives a closed degree-zero map.

Reading the actual cone-triangle connecting map through the native degree-one
chart gives the negative of that original scalar-two reader. Its value on one
is four, which is nonzero and differs from two. Thus this control detects the
native connecting sign as well as a genuine zero-divisor cocycle.

The earned scalar-five coefficient isomorphism gives an actual complex
isomorphism and a native cone-triangle map. Its connecting square holds in
every consecutive degree for any native shifted reader. These are original
cochain and triangle readouts; no cone-homology nonzero outcome is asserted.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open MathlibExtTest.DerivedCompositionCoefficientModSix
open MathlibExtTest.DerivedCompositionCoefficientIsoModSix

namespace MathlibExtTest.DerivedCompositionConeConnectingModSix

/-- **The original regular zero-differential complex.**
The complex $K$ has $K^n=\mathbb Z/6$ and $d^{n,m}=0$ for every pair
of integer degrees. It uses the native cochain-complex constructor and original
regular module, with no supplied model or comparison isomorphism.

Source: derived here. -/
def original : CochainComplex C ℤ where
  X := fun _ => regular
  d := fun _ _ => 0
  shape := by intros; rfl
  d_comp_d' := by intros; exact CategoryTheory.Limits.zero_comp

/-- **Every original differential is the literal zero map.**
For all integers $n,m$, one has $d_K^{n,m}=0$.

Source: derived here. -/
@[simp] theorem original_d (n m : ℤ) : original.d n m = 0 := rfl

/-- **The actual derived scalar-three comparison reader gives the complex map.**
The cochain map $\phi:K\to K$ has components
$\phi_n=\kappa_{\mathbb Z/6}\circ r(3\,1_I)_{\mathbb Z/6}$.
Its commutation with the original zero differentials is proved directly.

Source: derived here. -/
def originalThree : original ⟶ original :=
  CochainComplex.ofHom (fun _ => (derivedScalar 3).app regular ≫ comparison.app regular)
    (by intro n; simp only [original_d, comp_zero, zero_comp])

/-- **The earned scalar-five coefficient isomorphism gives an actual complex isomorphism.**
The isomorphism $\psi_5:K\cong K$ has in every degree the component of the
native derived scalar-five isomorphism. Native component isomorphisms and the
literal zero differentials prove the original complex compatibility.

Source: derived here. -/
def originalFiveIso : original ≅ original :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => derivedFiveIso.app regular)
    (by intro n m h; simp only [original_d, comp_zero, zero_comp])

/-- **The actual scalar-two reader followed by the original scalar-three map is zero.**
For every degree $n$, $\phi_n\circ\kappa_V\circ r(2\,1_I)_V=0$, where
$V=\mathbb Z/6$. The actual original reader values satisfy $3(2x)=0$.

Source: derived here. -/
theorem reader_two_originalThree_zero (n : ℤ) :
    ((derivedScalar 2).app regular ≫ comparison.app regular) ≫ originalThree.f n = 0 := by
  change ((derivedScalar 2).app regular ≫ comparison.app regular) ≫
    ((derivedScalar 3).app regular ≫ comparison.app regular) = 0
  rw [comparison_component, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (((derivedScalar 3).app regular).hom
    (((derivedScalar 2).app regular).hom x)) = 0
  simpa only [derivedScalar_apply] using
    (by decide : ∀ x : ZMod 6, (3 : ℕ) • ((2 : ℕ) • x) = 0) x

/-- **The original derived scalar-two probe enters the actual native cone.**
The map $h_2:V\to\operatorname{Cone}(\phi)^0$ is the original scalar-two
comparison reader followed by the native first-coordinate inclusion
$K^1\to\operatorname{Cone}(\phi)^0$.

Source: derived here. -/
def headTwo : regular ⟶ (CochainComplex.mappingCone originalThree).X 0 :=
  ((derivedScalar 2).app regular ≫ comparison.app regular) ≫
    (CochainComplex.mappingCone.inl originalThree).v 1 0 (by decide)

/-- **The original probe is an actual closed cone map.**
One has $d_{\operatorname{Cone}(\phi)}^{0,1}\circ h_2=0$.
The native first-coordinate differential formula and the actual scalar
relation $3\cdot2=0$ prove this with the original cone and signs.

Source: derived here. -/
theorem headTwo_closed :
    headTwo ≫ (CochainComplex.mappingCone originalThree).d 0 1 = 0 := by
  let r := (derivedScalar 2).app regular ≫ comparison.app regular
  change (r ≫ (CochainComplex.mappingCone.inl originalThree).v 1 0 (by decide)) ≫
    (CochainComplex.mappingCone originalThree).d 0 1 = 0
  calc
    _ = r ≫ ((CochainComplex.mappingCone.inl originalThree).v 1 0 (by decide) ≫
        (CochainComplex.mappingCone originalThree).d 0 1) := Category.assoc _ _ _
    _ = r ≫ (originalThree.f 1 ≫ (CochainComplex.mappingCone.inr originalThree).f 1 -
        original.d 1 2 ≫
          (CochainComplex.mappingCone.inl originalThree).v 2 1 (by decide)) :=
      congrArg (fun f => r ≫ f)
        (CochainComplex.mappingCone.inl_v_d originalThree 1 0 2 (by decide) (by decide))
    _ = r ≫ (originalThree.f 1 ≫ (CochainComplex.mappingCone.inr originalThree).f 1) := by
      rw [original_d, zero_comp, sub_zero]
    _ = (r ≫ originalThree.f 1) ≫ (CochainComplex.mappingCone.inr originalThree).f 1 :=
      (Category.assoc _ _ _).symm
    _ = 0 := by rw [reader_two_originalThree_zero, zero_comp]

/-- **The actual cone-triangle connecting map has its native degree readout.**
The map $c_2:V\to V$ is $h_2$ followed by the actual degree-zero connecting
component and the native chart $K[1]^0\cong K^1$.
The specified original triangle determines the connecting sign.

Source: derived here. -/
def connectingReadout : regular ⟶ regular :=
  headTwo ≫ (CochainComplex.mappingCone.triangle originalThree).mor₃.f 0 ≫
    (original.shiftFunctorObjXIso 1 0 1 (by decide)).hom

/-- **The connecting readout is the negative original derived scalar-two reader.**
The actual equation is $c_2=-(\kappa_V\circ r(2\,1_I)_V)$.
The native first-coordinate connecting formula and the same shift chart
prove the sign; no expected negative-reader equation is an input.

Source: derived here. -/
theorem connectingReadout_eq_neg :
    connectingReadout = -((derivedScalar 2).app regular ≫ comparison.app regular) := by
  let r := (derivedScalar 2).app regular ≫ comparison.app regular
  let a := (CochainComplex.mappingCone.inl originalThree).v 1 0 (by decide)
  let c := (CochainComplex.mappingCone.triangle originalThree).mor₃.f 0
  let ε := original.shiftFunctorObjXIso 1 0 1 (by decide)
  have hc : a ≫ c = -ε.inv :=
    CochainComplex.mappingCone.inl_v_triangle_mor₃_f originalThree 1 0 (by decide)
  change (r ≫ (CochainComplex.mappingCone.inl originalThree).v 1 0 (by decide)) ≫
      ((CochainComplex.mappingCone.triangle originalThree).mor₃.f 0 ≫
        (original.shiftFunctorObjXIso 1 0 1 (by decide)).hom) = -r
  calc
    _ = r ≫ (a ≫ (c ≫ ε.hom)) := Category.assoc _ _ _
    _ = r ≫ ((a ≫ c) ≫ ε.hom) :=
      congrArg (fun f => r ≫ f) (Category.assoc a c ε.hom).symm
    _ = r ≫ ((-ε.inv) ≫ ε.hom) :=
      congrArg (fun f => r ≫ (f ≫ ε.hom)) hc
    _ = r ≫ (-(ε.inv ≫ ε.hom)) :=
      congrArg (fun f => r ≫ f) (Preadditive.neg_comp ε.inv ε.hom)
    _ = r ≫ (-𝟙 _) := congrArg (fun f => r ≫ (-f)) ε.inv_hom_id
    _ = -(r ≫ 𝟙 _) := Preadditive.comp_neg r (𝟙 _)
    _ = -r := congrArg (fun f => -f) (Category.comp_id r)

/-- **The original connecting readout has the nonzero value four.**
On the original regular element one, $c_2(1)=4=-2$ in $\mathbb Z/6$.
This value detects the conventional native connecting sign.

Source: derived here. -/
theorem connectingReadout_value : connectingReadout.hom (1 : ZMod 6) = 4 := by
  calc
    _ = -(((derivedScalar 2).app regular ≫ comparison.app regular).hom (1 : ZMod 6)) := by
      simpa only [ModuleCat.hom_neg, LinearMap.neg_apply] using
        congrArg (fun f : regular ⟶ regular => f.hom (1 : ZMod 6)) connectingReadout_eq_neg
    _ = 4 := by
      rw [comparison_component, Category.comp_id, derivedScalar_apply]
      decide

/-- **The actual connecting sign is distinguishable from the original leading value.**
One has $c_2(1)\ne2$, because the proved value is four and $4\ne2$ in $\mathbb Z/6$.
This is an actual signed readout rather than a two-torsion sign-insensitive test.

Source: derived here. -/
theorem connectingReadout_value_ne_two : connectingReadout.hom (1 : ZMod 6) ≠ 2 := by
  simpa only [connectingReadout_value] using (by decide : (4 : ZMod 6) ≠ 2)

/-- **The original closed cone probe is nonzero.**
The map $h_2$ is nonzero, since its actual connecting readout on one is four.
This asserts a nonzero original cochain map with a proved cycle condition;
it does not replace that condition by an assumed cone-homology class.

Source: derived here. -/
theorem headTwo_nonzero : headTwo ≠ 0 := by
  intro h
  have hc : connectingReadout = 0 := by
    unfold connectingReadout
    rw [h, zero_comp]
  have hv := congrArg (fun f : regular ⟶ regular => f.hom (1 : ZMod 6)) hc
  have h4 : (4 : ZMod 6) = 0 := by
    simpa only [connectingReadout_value] using hv
  exact (by decide : (4 : ZMod 6) ≠ 0) h4

/-- **The original derived scalar-three map commutes with the earned scalar-five isomorphism.**
The actual equation is $\psi_5\circ\phi=\phi\circ\psi_5$ on the original complex.
Its components use the proved native derived coefficient readouts and
the actual scalar commutation $5(3x)=3(5x)$.

Source: derived here. -/
theorem originalThree_five_comm :
    originalThree ≫ originalFiveIso.hom = originalFiveIso.hom ≫ originalThree := by
  apply HomologicalComplex.Hom.ext
  intro n
  change ((derivedScalar 3).app regular ≫ comparison.app regular) ≫
      derivedFiveIso.hom.app regular =
    derivedFiveIso.hom.app regular ≫
      ((derivedScalar 3).app regular ≫ comparison.app regular)
  rw [derivedFiveIso_hom, comparison_component, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((derivedScalar 5).app regular).hom (((derivedScalar 3).app regular).hom x) =
    ((derivedScalar 3).app regular).hom (((derivedScalar 5).app regular).hom x)
  simpa only [derivedScalar_apply] using smul_comm (5 : ℕ) (3 : ℕ) x

/-- **The earned original coefficient isomorphism induces the native cone-triangle map.**
The map $\gamma_5$ is the native triangle map associated to the actual square
$\psi_5\circ\phi=\phi\circ\psi_5$. Its first two components are $\psi_5$.
No cone comparison isomorphism is assumed in constructing its third component.

Source: derived here. -/
def originalFiveTriangleMap :
    CochainComplex.mappingCone.triangle originalThree ⟶
      CochainComplex.mappingCone.triangle originalThree :=
  CochainComplex.mappingCone.triangleMap originalThree originalThree
    originalFiveIso.hom originalFiveIso.hom originalThree_five_comm

/-- **The actual coefficient triangle map respects every connecting reader.**
For any native shifted reader $P$ on the original cochain category and
$n_0+1=n_1$, the connecting square is
$$
\delta\circ P[n_0]((\gamma_5)_3)
 =P[n_1](\psi_5)\circ\delta.
$$
The original cone triangle, scalar-five map and native connecting signs are retained.

Source: derived here. -/
theorem originalFiveTriangle_connecting {A : Type*} [Category* A]
    (P : CochainComplex C ℤ ⥤ A) [P.ShiftSequence ℤ]
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (P.shift n₀).map originalFiveTriangleMap.hom₃ ≫
        P.homologySequenceδ (CochainComplex.mappingCone.triangle originalThree) n₀ n₁ h =
      P.homologySequenceδ (CochainComplex.mappingCone.triangle originalThree) n₀ n₁ h ≫
        (P.shift n₁).map originalFiveIso.hom := by
  exact P.homologySequenceδ_naturality originalFiveTriangleMap n₀ n₁ h

end MathlibExtTest.DerivedCompositionConeConnectingModSix
