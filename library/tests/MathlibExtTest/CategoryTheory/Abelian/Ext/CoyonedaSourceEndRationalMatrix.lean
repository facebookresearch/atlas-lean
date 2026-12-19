/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndZeroYoneda
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndInjectiveCocycles
public import MathlibExtTest.CategoryTheory.Abelian.Injective.NatRationalModels
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# **Noncommutative source-endomorphism values through the actual op Ext reader**

Work in $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, with
$X=\mathbb Q^2$ and $Y=\mathbb Q$. The actual source maps are
$u(x_0,x_1)=(x_1,0)$ and $v(x_0,x_1)=(0,x_0)$; the row $p:X\to Y$ selects $x_0$.
Put $r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ in the opposite source ring and
$\alpha=\operatorname{mk}_0(p)$. The intrinsic actions of $r_ur_v$ and $r_vr_u$
on $\alpha$ read respectively $0$ and $1$ on the sample vector $(1,0)$.

The actual op-derived element $a$ is the inverse existing linear op Ext reader
of $\alpha$. The earned zero-degree Coyoneda chart reads $a$ as $p$ and retains
both noncommuting derived coefficient products. The actual coefficient of $u$
is square-zero and nonidentity. Every resolution, source map, coefficient and
sample value is concrete; no expected derived value is a premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Abelian CategoryTheory.Abelian.Ext.SourceEnd

namespace MathlibExtTest.CoyonedaSourceEndRationalMatrix

abbrev C := ModuleCat.{0} ℚ
abbrev X : C := ModuleCat.of ℚ (Fin 2 → ℚ)
abbrev Y : C := ModuleCat.of ℚ ℚ

local instance enoughInjectives : EnoughInjectives C where
  presentation M := ⟨{ J := M, f := 𝟙 M }⟩

local instance actualExtUniverse : HasExt.{0} C :=
  CategoryTheory.hasExt_of_enoughInjectives (C := C)

local instance actualProjectiveDuals : HasProjectiveResolutions Cᵒᵖ :=
  CategoryTheory.InjectiveResolution.Selected.Dual.hasProjectiveResolutions
    MathlibExtTest.InjectiveNatRationalModels.selfFamily

/-- **Actual rational source matrix.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 On $X=\mathbb Q^2$, the map
$e_{ij}$ sends the $j$-th coordinate into the $i$-th coordinate and kills the
other output coordinate. Its additivity and scalar linearity are explicit.

Source: derived here. -/
def sourceMatrix (i j : Fin 2) : X ⟶ X := ModuleCat.ofHom
  { toFun := fun x k => if k = i then x j else 0
    map_add' := fun x y => by
      funext k
      by_cases hk : k = i <;> simp [hk]
    map_smul' := fun r x => by
      funext k
      by_cases hk : k = i <;> simp [hk] }

/-- **First actual source map.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 On $X=\mathbb Q^2$, the concrete linear map
$u(x_0,x_1)=(x_1,0)$ is the coordinate matrix $e_{01}$.

Source: derived here. -/
def u : X ⟶ X := sourceMatrix 0 1

/-- **Second actual source map.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 On $X=\mathbb Q^2$, the concrete linear map
$v(x_0,x_1)=(0,x_0)$ is the coordinate matrix $e_{10}$.

Source: derived here. -/
def v : X ⟶ X := sourceMatrix 1 0

/-- **Actual rational row.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 For $X=\mathbb Q^2$ and $Y=\mathbb Q$, the
linear map $p_i:X\to Y$ selects the $i$-th coordinate.

Source: derived here. -/
def row (i : Fin 2) : X ⟶ Y := ModuleCat.ofHom
  { toFun := fun x => x i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- **Actual sample vector.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 In $X=\mathbb Q^2$, the sample vector is
$x=(1,0)$, used to detect the two noncommuting source actions.

Source: derived here. -/
def sample : X := fun i => if i = 0 then 1 else 0

/-- **First opposite source element.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The actual coordinate map $u$ on
$X=\mathbb Q^2$ gives $r_u$ in $(\operatorname{End}X)^{\mathrm{op}}$.

Source: derived here. -/
def ru : (End X)ᵐᵒᵖ := MulOpposite.op (End.of u)

/-- **Second opposite source element.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The actual coordinate map $v$ on
$X=\mathbb Q^2$ gives $r_v$ in $(\operatorname{End}X)^{\mathrm{op}}$.

Source: derived here. -/
def rv : (End X)ᵐᵒᵖ := MulOpposite.op (End.of v)

/-- **Actual rational row class.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 For $X=\mathbb Q^2$ and $Y=\mathbb Q$,
the concrete class $\alpha\in\operatorname{Ext}^0(X,Y)$ is
$\operatorname{mk}_0(p_0)$, with $p_0$ the first coordinate row.

Source: derived here. -/
def rowClass : Ext X Y 0 := Ext.mk₀ (row 0)

/-- **Native Ext zero-value readout.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 For the actual rational modules
$X,Y$ and $f:X\to Y$, the native additive Ext-to-Hom equivalence sends
$\operatorname{mk}_0(f)$ to the original linear map $f$.

Source: derived here. -/
theorem extZeroValue (f : X ⟶ Y) : Ext.addEquiv₀ (Ext.mk₀ f) = f := by
  simpa only [Ext.addEquiv₀_symm_apply] using (Ext.addEquiv₀.right_inv f)

/-- **Square-zero actual source matrix.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The concrete map
$u(x_0,x_1)=(x_1,0)$ satisfies $u\,;u=0$ on $X=\mathbb Q^2$.

Source: derived here. -/
theorem u_square_zero : u ≫ u = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext k
  change u.hom (u.hom x) k = 0
  norm_num [u, sourceMatrix]

/-- **Square-zero opposite source element.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The actual opposite
endomorphism $r_u$ satisfies $r_u^2=0$, with native opposite ring multiplication.

Source: derived here. -/
theorem ru_square_zero : ru * ru = 0 := by
  apply MulOpposite.unop_injective
  apply End.homEquiv.injective
  change u ≫ u = (0 : X ⟶ X)
  exact u_square_zero

/-- **First noncommutative source product.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The intrinsic action of
$r_ur_v$ on the actual class $\operatorname{mk}_0(p)$ reads $0$ on $(1,0)$.

Source: derived here. -/
theorem sourceUV_value :
    (zeroLinearEquiv X Y (act X Y 0 (ru * rv) rowClass)).hom sample = (0 : ℚ) := by
  change (Ext.addEquiv₀ (act X Y 0 (ru * rv) (Ext.mk₀ (row 0)))).hom sample = 0
  rw [act_mk₀]
  change (Ext.addEquiv₀ (Ext.mk₀ ((ru * rv).unop.asHom ≫ row 0))).hom sample = 0
  rw [extZeroValue]
  change (row 0).hom (v.hom (u.hom sample)) = 0
  norm_num [u, v, row, sourceMatrix, sample]

/-- **Reversed noncommutative source product.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The intrinsic action of
$r_vr_u$ on the same actual class reads $1$ on $(1,0)$.

Source: derived here. -/
theorem sourceVU_value :
    (zeroLinearEquiv X Y (act X Y 0 (rv * ru) rowClass)).hom sample = (1 : ℚ) := by
  change (Ext.addEquiv₀ (act X Y 0 (rv * ru) (Ext.mk₀ (row 0)))).hom sample = 1
  rw [act_mk₀]
  change (Ext.addEquiv₀ (Ext.mk₀ ((rv * ru).unop.asHom ≫ row 0))).hom sample = 1
  rw [extZeroValue]
  change (row 0).hom (u.hom (v.hom sample)) = 1
  norm_num [u, v, row, sourceMatrix, sample]

/-- **Actual noncommuting source actions on Ext.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The two concrete
source-endomorphism products act differently on $\operatorname{mk}_0(p)$;
their opposite ring order is detected by rational values $0$ and $1$.

Source: derived here. -/
theorem source_actions_ne : act X Y 0 (ru * rv) rowClass ≠ act X Y 0 (rv * ru) rowClass := by
  intro h
  have e := congrArg (fun α => (zeroLinearEquiv X Y α).hom sample) h
  rw [sourceUV_value, sourceVU_value] at e
  norm_num at e

/-- **Actual rational injective model.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The given model $I$ of
$Y=\mathbb Q$ is the native degree-zero self resolution, available because
every rational module is injective.

Source: derived here. -/
def actualI : InjectiveResolution Y := MathlibExtTest.InjectiveNatRationalModels.selfFamily Y

/-- **Earned actual cocycle for the row class.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 Native Ext cocycle
surjectivity chooses a cocycle on the actual self model $I$ projecting to
$\operatorname{mk}_0(p_0)$. No lift or projected value is an input premise.

Source: derived here. -/
def actualRowCycle : cycleObject X actualI 0 :=
  Classical.choose (cycleProjection_surjective X actualI 0 rowClass)

/-- **Actual row projection.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The chosen cocycle on the actual rational
model projects to the original native row class by the earned lift theorem.

Source: derived here. -/
theorem actualRowProjection : cycleProjection X actualI 0 actualRowCycle = rowClass :=
  Classical.choose_spec (cycleProjection_surjective X actualI 0 rowClass)

/-- **Actual cocycle coefficient readout.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 For every source-ring element
$r$, the original source-linear cocycle projection sends $r\cdot c$ to the
intrinsic action on the row class. The projected class is earned above.

Source: derived here. -/
theorem actualRowActionProjection (r : (End X)ᵐᵒᵖ) :
    cycleProjection X actualI 0 (r • actualRowCycle) = act X Y 0 r rowClass := by
  have h := (cycleProjection X actualI 0).hom.map_smul r actualRowCycle
  rw [actualRowProjection] at h
  exact h

/-- **Actual model detects the first source product.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 Projecting the
actual cocycle action of $r_ur_v$ and reading its native Ext zero chart gives
the original rational value $0$ on the sample.

Source: derived here. -/
theorem actualCycleUV_value :
    (zeroLinearEquiv X Y (cycleProjection X actualI 0 ((ru * rv) • actualRowCycle))).hom sample =
      (0 : ℚ) := by
  rw [actualRowActionProjection]
  exact sourceUV_value

/-- **Actual model detects the reversed source product.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The same
actual cocycle and projection retain value $1$ for the reversed product
$r_vr_u$, with the original opposite source-ring order.

Source: derived here. -/
theorem actualCycleVU_value :
    (zeroLinearEquiv X Y (cycleProjection X actualI 0 ((rv * ru) • actualRowCycle))).hom sample =
      (1 : ℚ) := by
  rw [actualRowActionProjection]
  exact sourceVU_value

/-- **Actual op-derived input class.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The element $a$ of the actual
opposite-derived group is the inverse existing source-linear op Ext reader
of the native rational class $\operatorname{mk}_0(p)$.

Source: derived here. -/
def input : ((preadditiveCoyoneda.obj (op X)).op.leftDerived 0).unop.obj Y :=
  (opFunctorIsoExt X 0).inv.app Y rowClass

/-- **Original value of the actual op-derived input.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The earned
zero-degree Coyoneda chart sends the actual input $a$ to the original row $p$.

Source: derived here. -/
theorem input_row : (opZeroFunctorIsoCoyoneda X).hom.app Y input = row 0 := by
  let e := (opFunctorIsoExt X 0).app Y
  change (zeroFunctorIsoCoyoneda X).hom.app Y (e.hom (e.inv rowClass)) = row 0
  rw [ModuleCat.hom_inv_apply]
  exact zeroFunctorIsoCoyoneda_mk₀ X Y (row 0)

/-- **First actual derived coefficient product.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The actual native
coefficient of $r_ur_v$ reads $0$ on the sample under the earned op-derived
zero-degree chart.

Source: derived here. -/
theorem opUV_value :
    ((opZeroFunctorIsoCoyoneda X).hom.app Y
      ((opCoefficient X 0 (ru * rv)).app Y input)).hom sample = (0 : ℚ) := by
  rw [opZeroFunctorIsoCoyoneda_coefficient, input_row]
  change (row 0).hom (v.hom (u.hom sample)) = 0
  norm_num [u, v, row, sourceMatrix, sample]

/-- **Reversed actual derived coefficient product.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The native
coefficient of $r_vr_u$ reads $1$ on the same sample and the same input.

Source: derived here. -/
theorem opVU_value :
    ((opZeroFunctorIsoCoyoneda X).hom.app Y
      ((opCoefficient X 0 (rv * ru)).app Y input)).hom sample = (1 : ℚ) := by
  rw [opZeroFunctorIsoCoyoneda_coefficient, input_row]
  change (row 0).hom (u.hom (v.hom sample)) = 1
  norm_num [u, v, row, sourceMatrix, sample]

/-- **Actual noncommuting derived coefficients.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The two concrete
native opposite-derived coefficient products act differently on $a$;
the earned chart detects their actual rational values.

Source: derived here. -/
theorem op_actions_ne :
    (opCoefficient X 0 (ru * rv)).app Y input ≠ (opCoefficient X 0 (rv * ru)).app Y input := by
  intro h
  have e := congrArg (fun a => ((opZeroFunctorIsoCoyoneda X).hom.app Y a).hom sample) h
  rw [opUV_value, opVU_value] at e
  norm_num at e

/-- **One actual derived coefficient value.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The native coefficient
of $u$ reads $0$ on $(1,0)$, whereas the actual input $a$ reads $1$.

Source: derived here. -/
theorem opU_value :
    ((opZeroFunctorIsoCoyoneda X).hom.app Y ((opCoefficient X 0 ru).app Y input)).hom sample =
      (0 : ℚ) := by
  rw [opZeroFunctorIsoCoyoneda_coefficient, input_row]
  change (row 0).hom (u.hom sample) = 0
  norm_num [u, row, sourceMatrix, sample]

/-- **Nonidentity actual source coefficient.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 The native opposite-derived
coefficient of the concrete source map $u$ is not the identity on the actual
degree-zero derived group.

Source: derived here. -/
theorem opU_ne_id : (opCoefficient X 0 ru).app Y ≠ 𝟙 _ := by
  intro h
  have e := opU_value
  rw [h] at e
  change ((opZeroFunctorIsoCoyoneda X).hom.app Y input).hom sample = 0 at e
  rw [input_row] at e
  norm_num [row, sample] at e

/-- **Square-zero actual derived coefficient.**
Let $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$, $X=\mathbb Q^2$ and $Y=\mathbb Q$. Put
$u(x_0,x_1)=(x_1,0)$, $v(x_0,x_1)=(0,x_0)$, $p(x)=x_0$ and $x=(1,0)$. Write
$r_u=u^{\mathrm{op}}$, $r_v=v^{\mathrm{op}}$ and $\alpha=\operatorname{mk}_0(p)$.

 On every element of the
actual opposite-derived group, the native source coefficient of $u$ squares
to zero, as earned from the intrinsic source module and $u^2=0$.

Source: derived here. -/
theorem opU_square_zero
    (a : ((preadditiveCoyoneda.obj (op X)).op.leftDerived 0).unop.obj Y) :
    (opCoefficient X 0 ru).app Y ((opCoefficient X 0 ru).app Y a) = 0 := by
  letI := opModule X Y 0
  rw [← opModule_smul_eq, ← opModule_smul_eq, ← mul_smul, ru_square_zero]
  exact zero_smul _ _

example : u ≫ u = 0 := u_square_zero
example : ru * ru = 0 := ru_square_zero
example : (zeroLinearEquiv X Y (act X Y 0 (ru * rv) rowClass)).hom sample = (0 : ℚ) :=
  sourceUV_value
example : (zeroLinearEquiv X Y (act X Y 0 (rv * ru) rowClass)).hom sample = (1 : ℚ) :=
  sourceVU_value
example : act X Y 0 (ru * rv) rowClass ≠ act X Y 0 (rv * ru) rowClass := source_actions_ne
example : cycleProjection X actualI 0 actualRowCycle = rowClass := actualRowProjection
example : (zeroLinearEquiv X Y
    (cycleProjection X actualI 0 ((ru * rv) • actualRowCycle))).hom sample = (0 : ℚ) :=
  actualCycleUV_value
example : (zeroLinearEquiv X Y
    (cycleProjection X actualI 0 ((rv * ru) • actualRowCycle))).hom sample = (1 : ℚ) :=
  actualCycleVU_value
example : (opZeroFunctorIsoCoyoneda X).hom.app Y input = row 0 := input_row
example : ((opZeroFunctorIsoCoyoneda X).hom.app Y
    ((opCoefficient X 0 (ru * rv)).app Y input)).hom sample = (0 : ℚ) := opUV_value
example : ((opZeroFunctorIsoCoyoneda X).hom.app Y
    ((opCoefficient X 0 (rv * ru)).app Y input)).hom sample = (1 : ℚ) := opVU_value
example : (opCoefficient X 0 (ru * rv)).app Y input ≠
    (opCoefficient X 0 (rv * ru)).app Y input := op_actions_ne
example : ((opZeroFunctorIsoCoyoneda X).hom.app Y
    ((opCoefficient X 0 ru).app Y input)).hom sample = (0 : ℚ) := opU_value
example : (opCoefficient X 0 ru).app Y ≠ 𝟙 _ := opU_ne_id
example (a : ((preadditiveCoyoneda.obj (op X)).op.leftDerived 0).unop.obj Y) :
    (opCoefficient X 0 ru).app Y ((opCoefficient X 0 ru).app Y a) = 0 := opU_square_zero a

end MathlibExtTest.CoyonedaSourceEndRationalMatrix
