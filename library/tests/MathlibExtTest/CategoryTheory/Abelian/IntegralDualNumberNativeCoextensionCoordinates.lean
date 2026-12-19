/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNativeFreeUnitRetraction
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.Tactic.Abel

/-!
# Actual integral coextension coordinates at epsilon and one

The native coextension of an integer module consists of original integer-linear
maps out of the integral dual-number ring. Evaluating at one and epsilon gives
its actual two coordinates. Conversely, the original two-coordinate formula
constructs the map, so the coordinate equivalence is earned from original data.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.IntegralDualNumberNativeCoextensionCoordinates

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction

/-- **The two actual module coordinates construct a native coextension element.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, $\varepsilon=(0,1)$, native integer restriction
$F$, coextension $G$ and actual integer module $X:\operatorname{ModuleCat}^{0}(\mathbb Z)$.
For actual $a,b:X$, the original integer-linear map
$\ell_{a,b}:R\to X$ is $\ell_{a,b}(r)=r.\mathrm{fst}\,a+r.\mathrm{snd}\,b$.
The native coextension carrier equivalence turns this actual linear map into
an element of $G(X)$. No coordinate isomorphism or lifting result is assumed.

Source: derived here. -/
def coextensionFromCoordinates (X : ModuleCat.{0} ℤ) (a b : X) : G.obj X :=
  (ModuleCat.CoextendScalars.equiv (algebraMap ℤ R) X).symm
    { toFun := fun r => (r.fst : ℤ) • a + (r.snd : ℤ) • b
      map_add' r s := by
        change ((r + s).fst : ℤ) • a + ((r + s).snd : ℤ) • b = _
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, add_smul]
        abel
      map_smul' n r := by
        change ((algebraMap ℤ R n * r).fst : ℤ) • a +
          ((algebraMap ℤ R n * r).snd : ℤ) • b = n • _
        simp only [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_mul,
          TrivSqZeroExt.snd_mul, TrivSqZeroExt.inl_fst, TrivSqZeroExt.inl_snd,
          zero_smul, add_zero, smul_eq_mul, mul_smul, smul_add] }

/-- **Every actual native coextension element satisfies the original coordinate formula.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, $\varepsilon=(0,1)$, native coextension $G$
and actual integer module $X$.
For every actual $x:G(X)$ and original $r:R$,
$x(r)=r.\mathrm{fst}\,x(1)+r.\mathrm{snd}\,x(\varepsilon)$.
The original ring decomposition and the additive/integer-linear laws of the
native carrier map prove the equation, without an assumed coordinate chart.

Source: derived here. -/
lemma coextension_original_coordinate_formula (X : ModuleCat.{0} ℤ)
    (x : G.obj X) (r : R) :
    x r = (r.fst : ℤ) • x (1 : R) + (r.snd : ℤ) • x epsilon := by
  have h := congrArg (fun s : R => x s) (integer_pair_decomposition r).symm
  exact h.trans (by
    change (ModuleCat.CoextendScalars.equiv (algebraMap ℤ R) X x)
      ((r.fst : ℤ) • (1 : R) + (r.snd : ℤ) • epsilon) = _
    rw [map_add, map_zsmul, map_zsmul])

/-- **The native coextension coordinates form an actual additive equivalence.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, $\varepsilon=(0,1)$, native $G$ and actual
integer module $X$.
The actual additive equivalence $G(X)\simeq_+X\times X$ sends
$x$ to $(x(1),x(\varepsilon))$ and has inverse
$(a,b)\mapsto[r\mapsto r.\mathrm{fst}\,a+r.\mathrm{snd}\,b]$.
The two inverse equations are the proved original coordinate formula and
evaluation at the actual ring elements one and epsilon.

Source: derived here. -/
def coextensionCoordinates (X : ModuleCat.{0} ℤ) : G.obj X ≃+ X × X where
  toFun x := (x (1 : R), x epsilon)
  invFun x := coextensionFromCoordinates X x.1 x.2
  left_inv x := by
    apply ModuleCat.CoextendScalars.ext
    apply LinearMap.ext
    intro r
    exact (coextension_original_coordinate_formula X x r).symm
  right_inv x := by
    apply Prod.ext <;> simp [coextensionFromCoordinates, epsilon]
  map_add' x y := by apply Prod.ext <;> rfl

/-- **The actual coextension coordinate equivalence preserves every integer scalar.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, $\varepsilon=(0,1)$, native coextension $G$
and actual integer module $X$.
The original additive coordinate equivalence $G(X)\simeq_+X\times X$ satisfies
$c(n\cdot x)=n\cdot c(x)$ for every $n\in\mathbb Z$ and actual $x:G(X)$.
The native additive equivalence preserves integer scalar multiplication; no
ring-linear coefficient hypothesis is introduced.

Source: derived here. -/
lemma coextensionCoordinates_zsmul (X : ModuleCat.{0} ℤ)
    (x : G.obj X) (n : ℤ) :
    coextensionCoordinates X (n • x) = n • coextensionCoordinates X x :=
  map_zsmul (coextensionCoordinates X) x n

/-- **The actual additive coextension chart upgrades to an integer-linear equivalence.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, $\varepsilon=(0,1)$, native restriction and
coextension $F,G$, and actual integer module $X$.
The actual integer-linear equivalence $F(GX)\simeq_{\mathbb Z}X\times X$ has
underlying additive map $x\mapsto(x(1),x(\varepsilon))$ and the already proved
original inverse. The integer scalar law upgrades the same native chart, rather
than assuming or constructing a second comparison on Ext classes.

Source: derived here. -/
def coextensionCoordinatesIntLinear (X : ModuleCat.{0} ℤ) :
    F.obj (G.obj X) ≃ₗ[ℤ] X × X :=
  { coextensionCoordinates X with
    map_smul' n x := coextensionCoordinates_zsmul X x n }

/-- **The actual native coextension chart lands in the existing native binary biproduct.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, native integer restriction/coextension $F,G$
and actual integer module $X$.
The actual integer-module isomorphism $F(GX)\simeq X\oplus X$ is the proved
coordinate equivalence followed by the inverse of native ModuleCat.biprodIsoProd.
The product target and its native biproduct comparison are existing objects;
no output isomorphism or Ext comparison is assumed.

Source: derived here. -/
def coextensionCoordinatesBiprod (X : ModuleCat.{0} ℤ) : F.obj (G.obj X) ≅ X ⊞ X :=
  (coextensionCoordinatesIntLinear X).toModuleIso ≪≫
    (ModuleCat.biprodIsoProd X X).symm

/-- **The actual biproduct chart reads the original coextension value at one.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, native $F,G$ and actual integer module $X$.
For every original $x:F(GX)$, the first projection of its actual native biproduct
chart is $x(1)$. The existing ModuleCat.biprodIsoProd first-projection law and
the original two-coordinate map prove the formula.

Source: derived here. -/
lemma coextensionCoordinatesBiprod_fst (X : ModuleCat.{0} ℤ) (x : F.obj (G.obj X)) :
    biprod.fst ((coextensionCoordinatesBiprod X).hom x) = x (1 : R) := by
  have h := ModuleCat.biprodIsoProd_inv_comp_fst X X
  have hx := congrArg (fun a : ModuleCat.of ℤ (X × X) ⟶ X =>
    a.hom (coextensionCoordinatesIntLinear X x)) h
  exact hx

/-- **The actual biproduct chart reads the original coextension value at epsilon.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, $\varepsilon=(0,1)$, native $F,G$ and actual
integer module $X$. For every original $x:F(GX)$, the second projection of its
actual native biproduct chart is $x(\varepsilon)$.
The existing native second-projection equation and actual original coordinate
map supply the readout, without a desired projection premise.

Source: derived here. -/
lemma coextensionCoordinatesBiprod_snd (X : ModuleCat.{0} ℤ) (x : F.obj (G.obj X)) :
    biprod.snd ((coextensionCoordinatesBiprod X).hom x) = x epsilon := by
  have h := ModuleCat.biprodIsoProd_inv_comp_snd X X
  have hx := congrArg (fun a : ModuleCat.of ℤ (X × X) ⟶ X =>
    a.hom (coextensionCoordinatesIntLinear X x)) h
  exact hx

/-- **The actual native biproduct comparison commutes with an arbitrary original coefficient map.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, native $F,G$, actual integer modules $X,Y$
and original $g:X\to Y$.
The actual comparison satisfies
$FG(g);c_Y=c_X;(g\oplus g)$ as maps $F(GX)\to Y\oplus Y$.
Both original projections reduce to the native coextension postcomposition
formula; native biproduct extensionality then proves the same map.
No invertibility or expected naturality square is assumed.

Source: derived here. -/
lemma coextensionCoordinatesBiprod_naturality {X Y : ModuleCat.{0} ℤ} (g : X ⟶ Y) :
    (G ⋙ F).map g ≫ (coextensionCoordinatesBiprod Y).hom =
      (coextensionCoordinatesBiprod X).hom ≫ biprod.map g g := by
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.map_fst]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change biprod.fst ((coextensionCoordinatesBiprod Y).hom ((G ⋙ F).map g x)) =
      g (biprod.fst ((coextensionCoordinatesBiprod X).hom x))
    rw [coextensionCoordinatesBiprod_fst, coextensionCoordinatesBiprod_fst]
    rfl
  · simp only [Category.assoc, biprod.map_snd]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change biprod.snd ((coextensionCoordinatesBiprod Y).hom ((G ⋙ F).map g x)) =
      g (biprod.snd ((coextensionCoordinatesBiprod X).hom x))
    rw [coextensionCoordinatesBiprod_snd, coextensionCoordinatesBiprod_snd]
    rfl

/-- **The actual native integral coextension chart is natural into the existing pointwise
biproduct.**
Fix $R=\mathbb Z\ltimes\mathbb Z$ and native integer restriction/coextension $F,G$.
The actual functor $GF:\operatorname{ModuleCat}^{0}(\mathbb Z)\to
\operatorname{ModuleCat}^{0}(\mathbb Z)$ is naturally isomorphic to the native
pointwise binary-bicone functor of two identities, $X\mapsto X\oplus X$.
The components are the proved actual biproduct charts; their original
coefficient-map square supplies naturality. The target functor is native
pointwiseBinaryBicone.pt, so no second biproduct or Ext factory is introduced.

Source: derived here. -/
def nativeCoextensionPointwiseBiprodIso : G ⋙ F ≅
    (pointwiseBinaryBicone (𝟭 (ModuleCat.{0} ℤ)) (𝟭 (ModuleCat.{0} ℤ))).pt :=
  NatIso.ofComponents coextensionCoordinatesBiprod
    (fun g => coextensionCoordinatesBiprod_naturality g)

/-- **An actual integer-module map acts on both native coextension coordinates.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, $\varepsilon=(0,1)$, native coextension $G$
and actual integer-module map $g:X\to Y$.
For every actual $x:G(X)$, the two original coordinates of $G(g)(x)$ are
$(g(x(1)),g(x(\varepsilon)))$.
Native coextension postcomposition gives both components; the original map
need not be invertible, monic or epic.

Source: derived here. -/
lemma coextensionCoordinates_map {X Y : ModuleCat.{0} ℤ}
    (g : X ⟶ Y) (x : G.obj X) :
    coextensionCoordinates Y (G.map g x) =
      (g (x (1 : R)), g (x epsilon)) := by
  apply Prod.ext <;> rfl

/-- **The same integer-linear chart has the actual coefficient-morphism characteristic.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, native $F,G$, actual integer modules $X,Y$
and original $g:X\to Y$.
For every $x:F(GX)$, the original linear chart satisfies
$c_Y(FG(g)(x))=(g(c_X(x)_1),g(c_X(x)_2))$.
Both components are the native coextension postcomposition formula; the chart
and coefficient map are the existing actual maps, with no invertibility premise.

Source: derived here. -/
lemma coextensionCoordinatesIntLinear_map {X Y : ModuleCat.{0} ℤ}
    (g : X ⟶ Y) (x : F.obj (G.obj X)) :
    coextensionCoordinatesIntLinear Y ((G ⋙ F).map g x) =
      (g (coextensionCoordinatesIntLinear X x).1,
        g (coextensionCoordinatesIntLinear X x).2) := by
  apply Prod.ext <;> rfl

/-- **Actual coefficient-map composition has the same ordered coextension coordinate readout.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, native $G$, actual integer modules $X,Y,Z$
and original maps $g:X\to Y$, $h:Y\to Z$.
For actual $x:G(X)$, the coordinates of $G(g;h)(x)$ are
$(h(g(x(1))),h(g(x(\varepsilon))))$.
The native coextension functor composition and its original map characteristic
give the formula without a coefficient-isomorphism assumption.

Source: derived here. -/
lemma coextensionCoordinates_map_comp {X Y Z : ModuleCat.{0} ℤ}
    (g : X ⟶ Y) (h : Y ⟶ Z) (x : G.obj X) :
    coextensionCoordinates Z (G.map (g ≫ h) x) =
      (h (g (x (1 : R))), h (g (x epsilon))) := by
  apply Prod.ext <;> rfl

/-- **The actual inverse coextension chart commutes with an original coefficient map.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, native $G$, actual integer modules $X,Y$,
original $g:X\to Y$ and actual $a,b:X$.
The original formula satisfies
$G(g)(\ell_{a,b})=\ell_{g(a),g(b)}$, where
$\ell_{a,b}(r)=r.\mathrm{fst}\,a+r.\mathrm{snd}\,b$.
Native postcomposition and the original integer-linear law of $g$ prove equality
of every ring-input value; no inverse-map naturality premise is assumed.

Source: derived here. -/
lemma coextensionFromCoordinates_map {X Y : ModuleCat.{0} ℤ}
    (g : X ⟶ Y) (a b : X) :
    G.map g (coextensionFromCoordinates X a b) =
      coextensionFromCoordinates Y (g a) (g b) := by
  apply ModuleCat.CoextendScalars.ext
  apply LinearMap.ext
  intro r
  change g.hom ((r.fst : ℤ) • a + (r.snd : ℤ) • b) =
    (r.fst : ℤ) • g.hom a + (r.snd : ℤ) • g.hom b
  rw [map_add, map_zsmul, map_zsmul]

/-- **The native unit at the original regular module has its actual two integral coordinates.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, $\varepsilon=(0,1)$, regular $P=R$ and native
restriction/coextension $F\dashv G$.
For every original $m:R$, the coextension coordinates of the actual unit are
$(m,\varepsilon m)$, because its original carrier map is $z\mapsto zm$.
The first component is evaluation at one and the second at the actual epsilon.

Source: derived here. -/
lemma coextensionCoordinates_native_unit_regular (m : R) :
    coextensionCoordinates (F.obj P) ((nativeAdjunction.unit.app P).hom m) =
      (m, epsilon * m) := by
  apply Prod.ext
  · change (nativeAdjunction.unit.app P).hom m (1 : R) = m
    rw [native_unit_apply, one_mul]
  · change (nativeAdjunction.unit.app P).hom m epsilon = epsilon * m
    exact native_unit_apply m epsilon

end MathlibExtTest.IntegralDualNumberNativeCoextensionCoordinates
