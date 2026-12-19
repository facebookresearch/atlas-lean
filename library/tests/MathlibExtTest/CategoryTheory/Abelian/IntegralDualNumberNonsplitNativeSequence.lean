/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNativeFreeUnitRetraction
public import MathlibExt.CategoryTheory.Abelian.Ext.ShortExactSectionCriterion
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The original integral dual-number extension is nonsplit and lost under restriction

The native quotient action on the integer module gives the actual original
sequence Z -> Z plus epsilon Z -> Z. Its projection has no original module
section, because epsilon kills the quotient but not an element with first
coordinate one. Native extension-class splitting detects its nonzero class.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.IntegralDualNumberNonsplitNativeSequence

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction

abbrev quotientMap : R →+* ℤ :=
  (TrivSqZeroExt.fstHom (R := ℤ) (M := ℤ) (S := ℤ)).toRingHom
abbrev M : C := (ModuleCat.restrictScalars quotientMap).obj (ModuleCat.of ℤ ℤ)

private instance : F.Additive := by infer_instance
private instance : PreservesFiniteLimits F := by infer_instance
private instance : PreservesFiniteColimits F := by infer_instance

/-- **The actual original inclusion sends the quotient integer to epsilon times that integer.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$ and original quotient module
$M=\mathbb Z$ with action $(a,b)\cdot m=am$.
The actual $R$-linear inclusion $i:M\to P$ is $i(m)=(0,m)$.
The native square-zero multiplication gives $r\,i(m)=i(r\cdot m)$.

Source: derived here. -/
def originalInclusion : M ⟶ P := ModuleCat.ofHom
  { toFun := fun m => (⟨0, m⟩ : R)
    map_add' _ _ := rfl
    map_smul' r m := by
      apply TrivSqZeroExt.ext
      · change (0 : ℤ) = r.fst * 0
        simp
      · change r.fst * m = r.fst * m + r.snd * 0
        simp }

/-- **The actual original projection takes the first integral coordinate.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$ and quotient $M=\mathbb Z$ with
the native first-coordinate action. The actual $R$-linear projection $p:P\to M$
is $p(a,b)=a$. Native multiplication gives $p(rx)=r.\mathrm{fst}\,p(x)$.

Source: derived here. -/
def originalProjection : P ⟶ M := ModuleCat.ofHom
  { toFun := fun r => r.fst
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

private instance : Mono originalInclusion :=
  (ModuleCat.mono_iff_injective originalInclusion).2
    (fun _ _ h => congrArg TrivSqZeroExt.snd h)
private instance : Epi originalProjection :=
  (ModuleCat.epi_iff_surjective originalProjection).2
    (fun m => ⟨TrivSqZeroExt.inl m, rfl⟩)

/-- **The actual original integral sequence is the explicit native short complex.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, quotient $M=\mathbb Z$, regular $P=R$,
$i(m)=(0,m)$ and $p(a,b)=a$. The original short complex is
$S=(M\to^iP\to^pM)$, with its original zero composite $p(i(m))=0$.
Every map is the actual native module morphism defined above.

Source: derived here. -/
def originalSequence : ShortComplex C := ShortComplex.mk originalInclusion originalProjection (by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  rfl)

/-- **The actual original integral sequence is short exact.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, quotient $M=\mathbb Z$, regular $P=R$ and
original $S=(M\to^{(0,-)}P\to^{\mathrm{fst}}M)$.
The native sequence is short exact. The inclusion is injective and the projection
surjective; any original $(a,b)$ killed by the projection has $a=0$ and equals
$i(b)$. The native module-category exactness criterion supplies exactness.

Source: derived here. -/
lemma originalSequence_shortExact : originalSequence.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (by infer_instance) (by infer_instance)
  apply (ShortComplex.moduleCat_exact_iff originalSequence).2
  intro x hx
  refine ⟨x.snd, ?_⟩
  apply TrivSqZeroExt.ext
  · exact hx.symm
  · rfl

/-- **The actual original integral projection admits no module section.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, quotient $M=\mathbb Z$, regular $P=R$,
$p(a,b)=a$ and $\varepsilon=(0,1)$.
There is no original $R$-linear $s:M\to P$ with $s;p=\mathrm{id}_M$.
A section would make the first coordinate of $s(1)$ equal to one. Original
linearity and $\varepsilon\cdot1_M=0$ would give $\varepsilon s(1)=0$, whose
second coordinate is that same first coordinate, contradicting $1\ne0$ in Z.

Source: derived here. -/
lemma original_projection_no_section :
    ¬ ∃ s : M ⟶ P, s ≫ originalProjection = 𝟙 M := by
  rintro ⟨s, hs⟩
  have hfst : (s.hom (1 : M)).fst = 1 := by
    have h := congrArg (fun f : M ⟶ M => f.hom (1 : M)) hs
    exact h
  have hε : epsilon * s.hom (1 : M) = 0 := by
    change epsilon • s.hom (1 : M) = 0
    rw [← s.hom.map_smul]
    have hz : epsilon • (1 : M) = 0 := by
      change (0 : ℤ) * 1 = 0
      simp
    rw [hz, map_zero]
  have h := congrArg TrivSqZeroExt.snd hε
  change (0 : ℤ) * (s.hom (1 : M)).snd + 1 * (s.hom (1 : M)).fst = 0 at h
  have hbad : (1 : ℤ) = 0 := by simpa only [zero_mul, one_mul, zero_add, hfst] using h
  exact one_ne_zero hbad

/-- **The actual original integral extension class is nonzero.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, quotient $M=\mathbb Z$, regular $P=R$ and
the proved original short exact $S=(M\to^{(0,-)}P\to^{\mathrm{fst}}M)$.
Its native class $[S]\in\operatorname{Ext}^{1,\{0\}}_R(M,M)$ is nonzero: the
existing original section criterion would otherwise split the actual projection.
No expected Ext group or nonsplitting premise is used.

Source: derived here. -/
lemma original_extClass_ne_zero :
    (originalSequence_shortExact.extClass : Ext.{0} M M 1) ≠ 0 := by
  intro hz
  exact original_projection_no_section
    ((ShortComplex.ShortExact.extClass_eq_zero_iff_exists_section
      originalSequence_shortExact).1 hz)

/-- **Actual integer scalar restriction kills the nonzero original integral extension.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, quotient $M=\mathbb Z$, original short exact
$S=(M\to^{(0,-)}R\to^{\mathrm{fst}}M)$ and native integer restriction $F$.
The actual $FM$ is the regular integer module, whose native projectivity gives
$F_*[S]=0\in\operatorname{Ext}^{1,\{0\}}_{\mathbb Z}(FM,FM)$.
The original nonzero class and native coefficient map are retained; no expected
Ext isomorphism, mapped injectivity or vanishing outcome is assumed.

Source: derived here. -/
lemma original_extClass_integerRestriction_zero :
    (originalSequence_shortExact.extClass.mapExactFunctor F :
      Ext.{0} (F.obj M) (F.obj M) 1) = 0 := by
  letI : Projective (F.obj M) := inferInstanceAs (Projective (ModuleCat.of ℤ ℤ))
  exact Ext.eq_zero_of_projective _

end MathlibExtTest.IntegralDualNumberNonsplitNativeSequence
