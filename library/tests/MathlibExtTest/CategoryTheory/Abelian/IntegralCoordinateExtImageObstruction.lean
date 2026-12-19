/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientNaturalEndExtObstruction
public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNativeExactCoefficientUpgrade
public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNoninjectiveTargetReflection
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Lean.Elab.Tactic.Omega

/-!
# A positive integral Ext coefficient class outside the original image

For the actual integral dual-number ring, restrict the native doubling
extension to integer modules and postcompose its class with the first-coordinate
projection. Multiplication by epsilon acts naturally on the original category,
but its two endpoint actions on this coefficient class differ by a nonzero
native Ext class. Consequently the projected class cannot be the restriction of
an original class. The native cokernel exact sequence proves nonvanishing by
the impossibility of an integer half of epsilon.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.IntegralCoordinateExtImageObstruction

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction
open MathlibExtTest.IntegralDualNumberNativeExactCoefficientUpgrade
open MathlibExtTest.IntegralDualNumberNoninjectiveTargetReflection

private instance : F.Additive := by infer_instance
private instance : G.Additive := nativeAdjunction.right_adjoint_additive
private instance : PreservesFiniteLimits F := by infer_instance
private instance : PreservesFiniteColimits F := by infer_instance
private instance : PreservesFiniteLimits G := native_coextension_finite_exactness.1
private instance : PreservesFiniteColimits G := native_coextension_finite_exactness.2

/-- **Multiplication by epsilon is an actual natural endomorphism of original modules.**
Fix $R=\mathbb Z\ltimes\mathbb Z$ and original
$C=\operatorname{ModuleCat}^{0}(R)$, with $\varepsilon=(0,1)$.
The actual identity-functor endomorphism has component $x\mapsto\varepsilon x$
on each original module. Commutativity of $R$ gives its linearity, and every
original linear map commutes with this multiplication.

Source: derived here. -/
def epsilonNatural : 𝟭 C ⟶ 𝟭 C where
  app X := ModuleCat.ofHom
    { toFun := fun x => epsilon • x
      map_add' x y := smul_add epsilon x y
      map_smul' r x := smul_comm epsilon r x }
  naturality X Y f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change epsilon • f.hom x = f.hom (epsilon • x)
    exact (f.hom.map_smul epsilon x).symm

/-- **The actual restricted epsilon endomorphism shifts the first coordinate to the second.**
Fix integral $R=\mathbb Z\ltimes\mathbb Z$, regular original $P=R$, and
native integer restriction $F$. The actual integer-linear endomorphism of $FP$
is the restriction of the epsilon component on $P$.
Its value on $(a,b)$ is $(0,a)$, retaining the original nonzero nilpotent action.

Source: derived here. -/
def epsilonRestricted : F.obj P ⟶ F.obj P := F.map (epsilonNatural.app P)

/-- **Restricted epsilon has its exact original two-coordinate value.**
Fix integral $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$, native $F$ and
actual $x=(a,b):FP$. The restricted epsilon morphism sends $x$ to $(0,a)$.
The original ring multiplication formula proves the equality.

Source: derived here. -/
lemma epsilonRestricted_apply (x : R) : epsilonRestricted.hom x = (0, x.fst) := by
  change epsilon * x = (0, x.fst)
  rw [epsilon_mul]
  apply TrivSqZeroExt.ext <;> simp [epsilon]

/-- **The actual first-coordinate projection is an integer-linear coefficient map.**
Fix integral $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$ and native integer
restriction $F$. The actual endomorphism $p:FP\to FP$ sends $(a,b)$ to $(a,0)$.
Its integer-linear laws use the original coordinate operations. No original
$R$-linear lift or fullness assumption is supplied.

Source: derived here. -/
def firstProjection : F.obj P ⟶ F.obj P := ModuleCat.ofHom
  { toFun := fun x => (x.fst, 0)
    map_add' x y := by
      apply TrivSqZeroExt.ext <;> simp
    map_smul' n x := by
      apply TrivSqZeroExt.ext <;> simp }

/-- **First projection followed by epsilon retains the actual nilpotent map.**
For integral regular $P=\mathbb Z\ltimes\mathbb Z$ and native integer
restriction $F$, the actual coefficient maps satisfy $p;N=N$.
Their coordinate composite sends $(a,b)$ to $(0,a)$.

Source: derived here. -/
lemma firstProjection_comp_epsilonRestricted :
    firstProjection ≫ epsilonRestricted = epsilonRestricted := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change epsilonRestricted.hom (firstProjection.hom x) = epsilonRestricted.hom x
  rw [epsilonRestricted_apply, epsilonRestricted_apply]
  rfl

/-- **Epsilon followed by first projection has actual zero coefficient value.**
For integral regular $P=\mathbb Z\ltimes\mathbb Z$ and native integer
restriction $F$, the actual coefficient maps satisfy $N;p=0$.
Their coordinate composite sends every $(a,b)$ to $(0,0)$.

Source: derived here. -/
lemma epsilonRestricted_comp_firstProjection :
    epsilonRestricted ≫ firstProjection = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change firstProjection.hom (epsilonRestricted.hom x) = 0
  rw [epsilonRestricted_apply]
  rfl

/-- **The actual restricted epsilon endomorphism is nonzero.**
For integral regular $P=\mathbb Z\ltimes\mathbb Z$ and native integer
restriction $F$, the actual coefficient endomorphism $N$ is nonzero.
Its second coordinate at $1=(1,0)$ is the integer $1$.

Source: derived here. -/
lemma epsilonRestricted_ne_zero : epsilonRestricted ≠ 0 := by
  intro h
  have hx := congrArg (fun f : F.obj P ⟶ F.obj P => (f.hom (1 : R)).snd) h
  change (epsilonRestricted.hom (1 : R)).snd = 0 at hx
  rw [epsilonRestricted_apply] at hx
  change (1 : ℤ) = 0 at hx
  omega

/-- **The actual first projection has no original module-morphism lift.**
For integral regular $P=\mathbb Z\ltimes\mathbb Z$ and native integer
restriction $F$, there is no original $R$-linear $a:P\to P$ with $Fa=p$.
Every original morphism commutes with the natural epsilon action, whereas
the actual coefficient maps satisfy $p;N=N\ne0$ and $N;p=0$.

Source: derived here. -/
lemma firstProjection_no_original_morphism_lift :
    ¬ ∃ a : P ⟶ P, F.map a = firstProjection := by
  rintro ⟨a, ha⟩
  have hm := congrArg F.map (epsilonNatural.naturality a)
  change F.map (a ≫ epsilonNatural.app P) = F.map (epsilonNatural.app P ≫ a) at hm
  simp only [F.map_comp, ha] at hm
  change firstProjection ≫ epsilonRestricted = epsilonRestricted ≫ firstProjection at hm
  rw [firstProjection_comp_epsilonRestricted, epsilonRestricted_comp_firstProjection] at hm
  exact epsilonRestricted_ne_zero hm

/-- **The actual integral coefficient restriction is nonfull.**
For $R=\mathbb Z\ltimes\mathbb Z$ and native integer restriction
$F:\operatorname{ModuleCat}^{0}(R)\to\operatorname{ModuleCat}^{0}(\mathbb Z)$,
the functor is not full. Fullness would supply an original preimage of the
actual first-coordinate morphism, contrary to its epsilon commutator.

Source: derived here. -/
lemma integerRestriction_not_full : ¬ F.Full := by
  intro h
  letI := h
  exact firstProjection_no_original_morphism_lift
    ⟨F.preimage firstProjection, F.map_preimage firstProjection⟩

/-- **Restricted epsilon has no actual integer-linear lift through doubling.**
Fix integral regular $P=\mathbb Z\ltimes\mathbb Z$, native integer restriction
$F$, original doubling $d(x)=2x$ and actual restricted epsilon $N(a,b)=(0,a)$.
There is no actual $g:FP\to FP$ with $Fd;g=N$.
Evaluating such a square at $1=(1,0)$ would give
$2\,(g(1)).\mathrm{snd}=1$ in the integers.

Source: derived here. -/
lemma doubling_no_epsilonRestricted_lift :
    ¬ ∃ g : F.obj P ⟶ F.obj P, F.map doubling ≫ g = epsilonRestricted := by
  rintro ⟨g, hg⟩
  have h := congrArg (fun a : F.obj P ⟶ F.obj P => (a.hom (1 : R)).snd) hg
  change (g.hom ((2 : ℤ) • (1 : R))).snd = (epsilonRestricted.hom (1 : R)).snd at h
  rw [epsilonRestricted_apply] at h
  simp only [TrivSqZeroExt.snd_mk] at h
  rw [g.hom.map_smul] at h
  change (2 : ℤ) * (g.hom (1 : R)).snd = 1 at h
  omega

/-- **The actual integer restriction of the native doubling extension is the base class.**
Fix integral regular $P=\mathbb Z\ltimes\mathbb Z$, native integer restriction
$F$ and original doubling cokernel $Q$.
The base coefficient class is the actual image of the original native short
exact sequence $P\xrightarrow{2}P\to Q$ in
$\operatorname{Ext}^1_{\mathbb Z}(FQ,FP)$.

Source: derived here. -/
def baseExtension : Ext.{0} (F.obj (cokernel doubling)) (F.obj P) 1 :=
  doubling_sequence_shortExact.extClass.mapExactFunctor F

/-- **The epsilon postcomposition of the actual base class is nonzero.**
Fix integral regular $P=\mathbb Z\ltimes\mathbb Z$, native $F$, original
doubling cokernel $Q$, actual base class $u\in\operatorname{Ext}^1_{\mathbb Z}(FQ,FP)$
and actual restricted epsilon $N$. Then $u;[N]\ne0$.
Native contravariant Ext exactness would otherwise lift $N$ through $Fd$,
contradicting the proved integer half obstruction.

Source: derived here. -/
lemma baseExtension_comp_epsilonRestricted_ne_zero :
    baseExtension.comp (Ext.mk₀ epsilonRestricted) (add_zero 1) ≠ 0 := by
  intro h
  let hS := doubling_sequence_shortExact.map_of_exact F
  have hc : hS.extClass.comp (Ext.mk₀ epsilonRestricted) (add_zero 1) = 0 := by
    simpa only [baseExtension, Ext.mapExactFunctor_extClass F] using h
  obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hS (F.obj P)
    (Ext.mk₀ epsilonRestricted) (add_zero 1) hc
  obtain ⟨g, hg⟩ := (Ext.mk₀_bijective (F.obj P) (F.obj P)).2 b
  rw [← hg, Ext.mk₀_comp_mk₀] at hb
  have hf : F.map doubling ≫ g = epsilonRestricted :=
    (Ext.mk₀_bijective (F.obj P) (F.obj P)).1 hb
  exact doubling_no_epsilonRestricted_lift ⟨g, hf⟩

/-- **The actual projected positive class uses the first-coordinate coefficient map.**
Fix integral regular $P=\mathbb Z\ltimes\mathbb Z$, native $F$, original
doubling cokernel $Q$, actual base class $u$ and actual first projection $p$.
The projected class is $u;[p]\in\operatorname{Ext}^1_{\mathbb Z}(FQ,FP)$.
It uses an actual noninvertible coefficient map; no original lift is postulated.

Source: derived here. -/
def projectedExtension : Ext.{0} (F.obj (cokernel doubling)) (F.obj P) 1 :=
  baseExtension.comp (Ext.mk₀ firstProjection) (add_zero 1)

/-- **The projected class has its exact signed natural-end obstruction.**
Fix integral $R=\mathbb Z\ltimes\mathbb Z$, regular $P$, native integer
restriction $F$ and original doubling cokernel $Q$.
For the actual projected class $u;[p]$, the epsilon endpoint obstruction is
$-[u;N]$. Native naturality of the original class and the actual coefficient
equations $N;p=0$, $p;N=N$ prove this signed value.

Source: derived here. -/
lemma projectedExtension_naturalEndObstruction :
    Ext.coefficientNaturalEndObstruction F epsilonNatural (cokernel doubling) P 1
        projectedExtension =
      -(baseExtension.comp (Ext.mk₀ epsilonRestricted) (add_zero 1)) := by
  have hu := Ext.coefficientNaturalEndObstruction_mapExactFunctor F epsilonNatural
    doubling_sequence_shortExact.extClass
  change (Ext.mk₀ (F.map (epsilonNatural.app (cokernel doubling)))).comp
      baseExtension (zero_add 1) -
    baseExtension.comp (Ext.mk₀ epsilonRestricted) (add_zero 1) = 0 at hu
  have hnat := sub_eq_zero.mp hu
  change (Ext.mk₀ (F.map (epsilonNatural.app (cokernel doubling)))).comp
      (baseExtension.comp (Ext.mk₀ firstProjection) (add_zero 1)) (zero_add 1) -
    (baseExtension.comp (Ext.mk₀ firstProjection) (add_zero 1)).comp
      (Ext.mk₀ epsilonRestricted) (add_zero 1) = _
  rw [← Ext.comp_assoc_of_third_deg_zero, hnat,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    epsilonRestricted_comp_firstProjection, Ext.mk₀_zero, Ext.comp_zero,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    firstProjection_comp_epsilonRestricted, zero_sub]

/-- **The projected positive class is outside the actual original native Ext image.**
Fix integral regular $P=\mathbb Z\ltimes\mathbb Z$, native $F$, original
doubling cokernel $Q$ and the actual projected class $u;[p]$.
There is no original $e\in\operatorname{Ext}^1_R(Q,P)$ whose coefficient image
is $u;[p]$. Its computed epsilon obstruction is the negative of the proved
nonzero native class $u;[N]$.

Source: derived here. -/
lemma projectedExtension_not_in_coefficient_image :
    ¬ ∃ e : Ext.{0} (cokernel doubling) P 1, e.mapExactFunctor F = projectedExtension := by
  apply Ext.not_exists_coefficient_image_of_naturalEndObstruction_ne_zero F
    epsilonNatural projectedExtension
  rw [projectedExtension_naturalEndObstruction]
  exact neg_ne_zero.mpr baseExtension_comp_epsilonRestricted_ne_zero

/-- **The actual projected degree-one coefficient class is nonzero.**
Fix integral regular $P=\mathbb Z\ltimes\mathbb Z$, native $F$, original
doubling cokernel $Q$ and the actual projected class $u;[p]$.
This native degree-one class is nonzero: zero is the coefficient image of
the actual original zero class, whereas $u;[p]$ is proved outside that image.

Source: derived here. -/
lemma projectedExtension_ne_zero : projectedExtension ≠ 0 := by
  intro h
  apply projectedExtension_not_in_coefficient_image
  exact ⟨0, by rw [Ext.mapExactFunctor_zero, h]⟩

/-- **The actual split-target image obstruction of the projected positive class is nonzero.**
Fix integral regular $P=\mathbb Z\ltimes\mathbb Z$, native exact integer
restriction/coextension $F\dashv G$, original doubling cokernel $Q$ and actual
projected class $u;[p]$. The explicit original free-target unit retraction gives
a nonzero split-unit image obstruction of this class.
Earned exactness of the actual return functor and the computed native epsilon
obstruction supply the result; the regular target is not assumed injective.

Source: derived here. -/
lemma projectedExtension_splitTargetUnitObstruction_ne_zero :
    Ext.splitTargetUnitObstruction F G nativeAdjunction.unit nativeFreeUnitRetraction
      (cokernel doubling) 1 projectedExtension ≠ 0 := by
  apply Ext.splitTargetUnitObstruction_ne_zero_of_naturalEndObstruction F epsilonNatural G
    nativeAdjunction.unit nativeFreeUnitRetraction native_free_unit_retraction
    1 projectedExtension
  rw [projectedExtension_naturalEndObstruction]
  exact neg_ne_zero.mpr baseExtension_comp_epsilonRestricted_ne_zero

end MathlibExtTest.IntegralCoordinateExtImageObstruction
