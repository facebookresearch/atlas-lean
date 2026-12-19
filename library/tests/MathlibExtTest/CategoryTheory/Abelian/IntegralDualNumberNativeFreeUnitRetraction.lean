/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# An explicit native coextension-unit retraction at the integral free target

For integral dual numbers, a native coextension element is an actual integer
linear map out of the original ring. Reading its second coordinates at epsilon
and at one gives an original ring-linear retraction of the native unit at the
free regular module. This target calculation uses no injectivity assumption.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction

abbrev R := TrivSqZeroExt ℤ ℤ
abbrev C := ModuleCat.{0} R
abbrev P : C := ModuleCat.of R R
abbrev F : C ⥤ ModuleCat.{0} ℤ := ModuleCat.restrictScalars (algebraMap ℤ R)
abbrev G : ModuleCat.{0} ℤ ⥤ C := ModuleCat.coextendScalars (algebraMap ℤ R)
abbrev nativeAdjunction : F ⊣ G := ModuleCat.restrictCoextendScalarsAdj (algebraMap ℤ R)
def epsilon : R := TrivSqZeroExt.inr (1 : ℤ)

/-- **The actual integral dual-number element has its two original scalar coordinates.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, $\varepsilon=(0,1)$ and actual $r=(a,b):R$.
Then $a\cdot1+b\cdot\varepsilon=r$ as an equality of original elements.
Both scalar actions are the native integer action on the ring's additive group.

Source: derived here. -/
lemma integer_pair_decomposition (r : R) :
    (r.fst : ℤ) • (1 : R) + (r.snd : ℤ) • epsilon = r := by
  apply TrivSqZeroExt.ext <;> simp [epsilon, smul_eq_mul]

/-- **Right multiplication of epsilon uses the actual first integral coordinate.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, $\varepsilon=(0,1)$ and original $r:R$.
One has $\varepsilon r=r.\mathrm{fst}\cdot\varepsilon$ in the original ring.
The equality is the native square-zero multiplication formula.

Source: derived here. -/
lemma epsilon_mul (r : R) : epsilon * r = (r.fst : ℤ) • epsilon := by
  apply TrivSqZeroExt.ext <;> simp [epsilon, smul_eq_mul]

/-- **The actual native coextension element preserves addition on its original ring input.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$, native restriction $F$, coextension
$G$, and actual $x:G(FP)$. For original $a,b:R$, one has $x(a+b)=x(a)+x(b)$.
The native coextension carrier equivalence identifies $x$ with an actual
integer-linear map $R\to R$; its original additive law proves the formula.

Source: derived here. -/
lemma coextension_eval_add (x : G.obj (F.obj P)) (a b : R) :
    x (a + b) = x a + x b :=
  (ModuleCat.CoextendScalars.equiv (algebraMap ℤ R) (F.obj P) x).map_add a b

/-- **The actual native coextension element preserves every original integer scalar.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$, native $F,G$ and actual $x:G(FP)$.
For original $a:R$ and $n\in\mathbb Z$, one has $x(n\cdot a)=n\cdot x(a)$.
The additive homomorphism underlying the native carrier equivalence preserves
integer scalar multiplication, independently of any exactness of $G$.

Source: derived here. -/
lemma coextension_eval_zsmul (x : G.obj (F.obj P)) (a : R) (n : ℤ) :
    x (n • a) = n • x a :=
  by
    have ha : (algebraMap ℤ R) n * a = n • a := by
      change TrivSqZeroExt.inl n * a = n • a
      apply TrivSqZeroExt.ext <;> simp [smul_eq_mul]
    have h := (ModuleCat.CoextendScalars.equiv (algebraMap ℤ R) (F.obj P) x).map_smul n a
    change x ((algebraMap ℤ R) n * a) = n • x a at h
    rw [ha] at h
    exact h

private lemma restricted_integer_scalar_snd (n : ℤ) (a : F.obj P) :
    (n • a).snd = n * a.snd := by
  change ((algebraMap ℤ R) n * a).snd = n * a.snd
  change (TrivSqZeroExt.inl n * a).snd = n * a.snd
  simp [smul_eq_mul]

/-- **The original native unit at the regular module reads as multiplication.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, $P=R$, native restriction/coextension
$F\dashv G$ and original $m,z:R$. Its actual unit satisfies
$\eta_P(m)(z)=zm$. This is the native restriction/coextension unit's original
module-action definition, with the regular action equal to ring multiplication.

Source: derived here. -/
lemma native_unit_apply (m z : R) : (nativeAdjunction.unit.app P).hom m z = z * m := rfl

/-- **The actual second-coordinate readouts define an original ring-linear return map.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, $\varepsilon=(0,1)$, regular $P=R$ and native
$F\dashv G$. For actual $x:G(FP)$ define
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})\in R$.
This gives an actual $R$-linear morphism $\rho:G(FP)\to P$.
Native coextension scalar multiplication is $ (r\cdot x)(z)=x(zr)$;
the original two-coordinate decomposition and integer linearity give its
two required scalar equations. No return-map existence or injectivity is assumed.

Source: derived here. -/
def nativeFreeUnitRetraction : G.obj (F.obj P) ⟶ P := ModuleCat.ofHom
  { toFun := fun x => ⟨(x epsilon).snd, (x (1 : R)).snd⟩
    map_add' x y := by apply TrivSqZeroExt.ext <;> rfl
    map_smul' r x := by
      have hε : (r • x) epsilon = (r.fst : ℤ) • x epsilon := by
        rw [ModuleCat.CoextendScalars.smul_apply, epsilon_mul, coextension_eval_zsmul]
      have hr : x r = (r.fst : ℤ) • x (1 : R) + (r.snd : ℤ) • x epsilon := by
        calc
          x r = x ((r.fst : ℤ) • (1 : R) + (r.snd : ℤ) • epsilon) :=
            congrArg (fun a : R => x a) (integer_pair_decomposition r).symm
          _ = _ := by rw [coextension_eval_add, coextension_eval_zsmul, coextension_eval_zsmul]
      have h1 : (r • x) (1 : R) =
          (r.fst : ℤ) • x (1 : R) + (r.snd : ℤ) • x epsilon := by
        rw [ModuleCat.CoextendScalars.smul_apply, one_mul, hr]
      apply TrivSqZeroExt.ext
      · change ((r • x) epsilon).snd = r.fst * (x epsilon).snd
        simpa only [restricted_integer_scalar_snd] using congrArg TrivSqZeroExt.snd hε
      · change ((r • x) (1 : R)).snd =
          r.fst * (x (1 : R)).snd + r.snd * (x epsilon).snd
        simpa only [TrivSqZeroExt.snd_add, restricted_integer_scalar_snd] using
          congrArg TrivSqZeroExt.snd h1 }

/-- **The explicit original return map retracts the actual native unit at the free target.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$, native $F\dashv G$ and actual
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$.
One has $\eta_P;\rho=\mathrm{id}_P$ as an original $R$-linear morphism.
The native unit reads as $z\mapsto zm$, so epsilon and one recover respectively
the first and second coordinates of every original $m:R$.
No natural family of retractions or injectivity of $P$ is assumed.

Source: derived here. -/
lemma native_free_unit_retraction :
    nativeAdjunction.unit.app P ≫ nativeFreeUnitRetraction = 𝟙 P := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  apply TrivSqZeroExt.ext
  · change ((nativeAdjunction.unit.app P).hom m epsilon).snd = m.fst
    rw [native_unit_apply]
    simp [epsilon, smul_eq_mul]
  · change ((nativeAdjunction.unit.app P).hom m (1 : R)).snd = m.snd
    rw [native_unit_apply, one_mul]

end MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction
