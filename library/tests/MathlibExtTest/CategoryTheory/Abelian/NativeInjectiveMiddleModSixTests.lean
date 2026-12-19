/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.RepresentableInjectiveCokernelExt
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A genuine injective-middle nonzero Hom-of-Mod-six obstruction

Let $Z=\mathbb Z$, $T=\mathbb Z/6$, and use the actual native mono
$i:Z\to I=\operatorname{Injective.under}(Z)$. Its actual cokernel sequence
$0\to Z\xrightarrow{i}I\xrightarrow{q}Y\to0$ has injective middle object.
Injectivity extends $i$ across multiplication by six and supplies $y\in I$
with $6y=i(1)$. Thus $q(y)$ gives an actual map $x:T\to Y$.

If $a x$ lifted to $T\to I$, subtracting its value at one from $a y$
would lie in the original image of $i$. Multiplication by six and injectivity
of $i$ would force $6k=a$ in the integers. Therefore the actual original
$H_T$ connecting class of $x$ is nonzero, is not killed by two or three,
and is killed by six. The earned representable/Ext comparison gives the same
nonzero native Ext-one class. No rational injective model or expected Ext
comparison is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.NativeInjectiveMiddleModSix

/-- **The actual small integer module category.** All coefficient objects
belong to $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero.

Source: derived here. -/
abbrev C := ModuleCat.{0} ℤ

variable [HasInjectiveResolutions C] [HasDerivedCategory C]
  [HasDerivedCategory AddCommGrpCat.{0}]

/-- **The original integer object.** $Z=\operatorname{ModuleCat}_{\mathbb Z}(\mathbb Z)$.

Source: derived here. -/
abbrev Z : C := ModuleCat.of ℤ ℤ

/-- **The actual Mod-six representable source.**
$T=\operatorname{ModuleCat}_{\mathbb Z}(\mathbb Z/6)$.

Source: derived here. -/
abbrev T : C := ModuleCat.of ℤ (ZMod 6)

/-- **The native chosen injective middle object.** $I=\operatorname{Injective.under}(Z)$
is injective by the actual native enough-injectives construction.

Source: derived here. -/
abbrev I : C := Injective.under Z

/-- **The actual original injective embedding.** $i:Z\to I$ is the native mono.

Source: derived here. -/
def i : Z ⟶ I := Injective.ι Z

/-- **The original multiplication-six map.** $m_6:Z\to Z$ sends $z$ to $6z$.

Source: derived here. -/
def six : Z ⟶ Z := ModuleCat.ofHom ((6 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- **Multiplication six is an actual mono over the integers.** The underlying
map $z\mapsto6z$ is injective.

Source: derived here. -/
instance six_mono : Mono six := by
  apply (ModuleCat.mono_iff_injective six).2
  intro a b h
  change (6 : ℤ) * a = 6 * b at h
  exact mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0) h

/-- **The native original embedding is mono.** This uses the actual chosen
injective presentation, rather than an assumed injectivity outcome.

Source: derived here. -/
instance i_mono : Mono i := by dsimp only [i]; infer_instance

/-- **The original cokernel of the actual injective embedding.** $Y=\operatorname{coker}(i)$.

Source: derived here. -/
abbrev Y : C := cokernel i

/-- **The actual original quotient projection.** $q:I\to Y$ is the native cokernel map.

Source: derived here. -/
def q : I ⟶ Y := cokernel.π i

/-- **The genuine original injective-middle sequence.**
$S=(Z\xrightarrow{i}I\xrightarrow{q}Y)$ is the native cokernel sequence.

Source: derived here. -/
abbrev S : ShortComplex C := ShortComplex.cokernelSequence i

/-- **The actual injective-middle sequence is short exact.** Its maps, mono and
cokernel projection are the original native ones.

Source: derived here. -/
def hS : S.ShortExact := monoCokernelSequenceShortExact i

/-- **Injectivity extends the original embedding across multiplication six.**
$u:Z\to I$ is the native factor-through map with $m_6;u=i$.

Source: derived here. -/
def u : Z ⟶ I := Injective.factorThru i six

/-- **The actual injective extension has its original equation.** $m_6;u=i$.

Source: derived here. -/
lemma six_u : six ≫ u = i := Injective.comp_factorThru _ _

/-- **The original chosen sixth-root term.** $y=u(1)$ is an actual element of $I$.

Source: derived here. -/
def y : I := u (1 : ℤ)

/-- **The original term has exact sixth multiple.** $6y=i(1)$ follows from the
actual native factor-through equation.

Source: derived here. -/
lemma six_y : (6 : ℤ) • y = i (1 : ℤ) := by
  have h := congrArg (fun f : Z ⟶ I => f (1 : ℤ)) six_u
  change u ((6 : ℤ) • (1 : ℤ)) = i (1 : ℤ) at h
  exact (u.hom.map_smul (6 : ℤ) (1 : ℤ)).symm.trans h

/-- **The original quotient of the extension kills six.** $q(u(6))=0$.

Source: derived here. -/
lemma quotient_u_six : q (u (6 : ℤ)) = 0 := by
  have h := congrArg (fun f : Z ⟶ I => f (1 : ℤ)) six_u
  change u (6 : ℤ) = i (1 : ℤ) at h
  rw [h]
  exact (ShortComplex.cokernelSequence i).moduleCat_zero_apply 1

/-- **The original sixth-root quotient defines an actual Mod-six map.**
$x:T\to Y$ is the native additive lift of $q;u$ through integer reduction.

Source: derived here. -/
def x : T ⟶ Y :=
  let f := ZMod.lift 6 ⟨(u ≫ q).hom.toAddMonoidHom, quotient_u_six⟩
  ModuleCat.ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a z => by
        simpa only [int_smul_eq_zsmul] using (map_zsmul f a z) }

/-- **The actual map retains the original term at one.** $x(1)=q(y)$.

Source: derived here. -/
lemma x_one : x (1 : ZMod 6) = q y := by
  change (ZMod.lift 6 ⟨(u ≫ q).hom.toAddMonoidHom, quotient_u_six⟩)
    ((1 : ℤ) : ZMod 6) = q (u 1)
  exact ZMod.lift_coe _ _ _

/-- **A Mod-six map into the injective middle has zero sixth multiple.**
For every $f:T\to I$, $6f(1)=0$ by its actual integer-linear action.

Source: derived here. -/
lemma six_f_one (f : T ⟶ I) : (6 : ℤ) • f (1 : ZMod 6) = 0 := by
  rw [← f.hom.map_smul]
  have h : (6 : ℤ) • (1 : ZMod 6) = 0 := by norm_num
  rw [h, map_zero]

/-- **Every actual lift of a scaled quotient map forces an integer divisibility.**
If $f:T\to I$ satisfies $f;q=a x$, then $6\mid a$ in the integers.

Source: derived here. -/
lemma six_dvd_of_lift (a : ℤ) (f : T ⟶ I) (hf : f ≫ q = a • x) : (6 : ℤ) ∣ a := by
  have hf₁ := congrArg (fun g : T ⟶ Y => g (1 : ZMod 6)) hf
  change q (f (1 : ZMod 6)) = a • x (1 : ZMod 6) at hf₁
  rw [x_one] at hf₁
  have hk : q (a • y - f (1 : ZMod 6)) = 0 := by
    rw [map_sub, q.hom.map_smul, hf₁, sub_self]
  obtain ⟨k, hk⟩ := (S.moduleCat_exact_iff).1 hS.exact _ hk
  change i k = a • y - f (1 : ZMod 6) at hk
  have hy : (6 : ℤ) • (a • y) = i a := by
    calc
      _ = a • ((6 : ℤ) • y) := smul_comm _ _ _
      _ = a • i (1 : ℤ) := by rw [six_y]
      _ = i (a • (1 : ℤ)) := (i.hom.map_smul a (1 : ℤ)).symm
      _ = i a := by simp
  have hi : i ((6 : ℤ) * k) = i a := by
    calc
      _ = (6 : ℤ) • i k := i.hom.map_smul (6 : ℤ) k
      _ = (6 : ℤ) • (a • y - f (1 : ZMod 6)) := by rw [hk]
      _ = i a := by rw [smul_sub, hy, six_f_one, sub_zero]
  exact ⟨k, ((ModuleCat.mono_iff_injective i).1 inferInstance hi).symm⟩

/-- **The actual Mod-six representable coefficient functor.**
$H_T(X)=\operatorname{Hom}(T,X)$ is the native additive limit-preserving functor.

Source: derived here. -/
abbrev H : C ⥤ AddCommGrpCat.{0} := originalRepresentable T

/-- **The actual injective-middle connecting class.**
$b=\delta_{H_T}(x)\in R^1H_T(Z)$ uses the original native sequence $S$.

Source: derived here. -/
def boundary : (H.rightDerived 1).obj Z := H.nativeRightDerivedZeroConnecting S hS x

/-- **A scaled connecting class can vanish only for a multiple of six.**
$a b=0$ implies $6\mid a$ through the same original Hom lifting criterion.

Source: derived here. -/
lemma six_dvd_of_smul_boundary_eq_zero (a : ℤ) (ha : a • boundary = 0) : (6 : ℤ) ∣ a := by
  let δ := H.nativeRightDerivedZeroConnecting S hS
  have hx : δ (a • x) = 0 := by
    rw [map_zsmul]
    exact ha
  let U := H.nativeRightDerivedZeroConnectingShortComplex S hS
  obtain ⟨f, hf⟩ := (U.ab_exact_iff).1 (H.nativeRightDerivedZeroConnecting_exact S hS)
    (a • x) hx
  change f ≫ q = a • x at hf
  exact six_dvd_of_lift a f hf

/-- **The genuine original connecting class is nonzero.** $b\ne0$ because $6\nmid1$.

Source: derived here. -/
lemma boundary_ne_zero : boundary ≠ 0 := by
  intro h
  have hh := six_dvd_of_smul_boundary_eq_zero 1 (by simpa using h)
  norm_num at hh

/-- **The original scalar-two connecting class is nonzero.** $2b\ne0$ because $6\nmid2$.

Source: derived here. -/
lemma two_boundary_ne_zero : (2 : ℤ) • boundary ≠ 0 := by
  intro h
  have hh := six_dvd_of_smul_boundary_eq_zero 2 h
  norm_num at hh

/-- **The original scalar-three connecting class is nonzero.** $3b\ne0$ because $6\nmid3$.

Source: derived here. -/
lemma three_boundary_ne_zero : (3 : ℤ) • boundary ≠ 0 := by
  intro h
  have hh := six_dvd_of_smul_boundary_eq_zero 3 h
  norm_num at hh

/-- **Six kills the actual original Mod-six map.** $6x=0$ follows from $6T=0$.

Source: derived here. -/
lemma six_x : (6 : ℤ) • x = 0 := by
  ext z
  change (6 : ℤ) • x z = 0
  rw [← x.hom.map_smul]
  have hz : (6 : ℤ) • z = 0 := by
    change ((6 : ℤ) : ZMod 6) * z = 0
    simp
  rw [hz, map_zero]

/-- **Six kills the genuine injective-middle connecting class.** $6b=0$
uses the actual additive connecting map and the original equation $6x=0$.

Source: derived here. -/
lemma six_boundary : (6 : ℤ) • boundary = 0 := by
  rw [boundary, ← map_zsmul, six_x, map_zero]

/-- **The original connecting class has precisely the mod-six annihilator.**
$a b=0\iff6\mid a$ retains the actual injective-middle divisibility calculation.

Source: derived here. -/
lemma smul_boundary_eq_zero_iff_six_dvd (a : ℤ) :
    a • boundary = 0 ↔ (6 : ℤ) ∣ a := by
  constructor
  · exact six_dvd_of_smul_boundary_eq_zero a
  · rintro ⟨k, rfl⟩
    rw [mul_comm, ← smul_smul, six_boundary, smul_zero]

/-- **The first derived representable object is genuinely nonzero.**
$R^1\operatorname{Hom}(T,Z)$ contains the nonzero original connecting class $b$.

Source: derived here. -/
lemma rightDerivedOne_not_isZero : ¬ IsZero ((H.rightDerived 1).obj Z) := by
  intro h
  have hi : (𝟙 ((H.rightDerived 1).obj Z)) = 0 := h.eq_of_src _ _
  have hz := congrArg (fun f : (H.rightDerived 1).obj Z ⟶ (H.rightDerived 1).obj Z =>
    f boundary) hi
  exact boundary_ne_zero (by simpa using hz)

/-- **The original native Ext-one class is the canonical chart image.**
$e=\kappa(b)\in\operatorname{Ext}^1(T,Z)$ is the image of the same actual connecting
class under the canonical all-degree Coyoneda comparison at degree one.

Source: derived here. -/
def extClass : Ext T Z 1 :=
  ((Abelian.rightDerivedCoyonedaIsoExtFunctorObj T 1).app Z).hom boundary

/-- **The same actual native Ext-one class is nonzero.** The earned comparison
is injective and retains the nonzero original connecting class.

Source: derived here. -/
lemma extClass_ne_zero : extClass ≠ 0 := by
  intro h
  let e := (Abelian.rightDerivedCoyonedaIsoExtFunctorObj T 1).app Z
  have he := (AddCommGrpCat.mono_iff_injective e.hom).1 inferInstance
  exact boundary_ne_zero (he (h.trans (map_zero e.hom).symm))

end MathlibExtTest.NativeInjectiveMiddleModSix
