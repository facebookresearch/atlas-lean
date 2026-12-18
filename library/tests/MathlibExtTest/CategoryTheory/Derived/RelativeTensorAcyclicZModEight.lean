/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeCoefficientAdditive
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Data.ZMod.Basic

/-!
# An original nonsplit integral complex and the raw tensor obstruction

The integer row $\mathbb Z\xrightarrow{8}\mathbb Z\to\mathbb Z/8$ is
short exact and has no splitting. Place its terms in degrees $0,1,2$ and zero
in later degrees. Exactness at every degree proves that this original complex
is acyclic, hence its map from zero is a native quasi-isomorphism.

The native right-tensor functor with $\mathbb Z/8$ sends the first differential
to zero. Its left term remains nonzero, and the actual degree-zero homology
identifies with $\mathbb Z/8$. The class read as $4$ is nonzero and is killed
by $2$. Thus the raw tensor functor on complexes does not carry every original
quasi-isomorphism to a quasi-isomorphism. In particular it cannot supply the
weak-map field of a morphism between these quasi-isomorphism localizers.

This obstruction concerns the raw complex functor. It does not rule out its
derived replacement or impose a tensor-preservation hypothesis on the generic
relative original-unit maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct
open scoped ZeroObject

namespace MathlibExtTest.RelativeTensorAcyclicZModEight

/-- **The original source and middle module are the integers.**
They have their standard $\mathbb Z$-module structure and carrier universe zero.

Source: derived here. -/
abbrev integers : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- **The original coefficient module is the zero-divisor ring of order eight.**
Its $\mathbb Z$-module structure is the canonical one on $\operatorname{ZMod}8$.

Source: derived here. -/
abbrev residue : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 8)

/-- **The first original differential is multiplication by eight.**
It is eight times the identity of the integer module, with no regularity premise.

Source: derived here. -/
def multiplyEight : integers ⟶ integers := (8 : ℕ) • 𝟙 integers

/-- **The second original differential is the actual integer quotient.**
The additive integer cast gives its canonical $\mathbb Z$-linear map.

Source: derived here. -/
def quotientEight : integers ⟶ residue :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 8)).toIntLinearMap

private lemma multiplyEight_apply (x : ℤ) : multiplyEight x = (8 : ℤ) * x := by
  simp [multiplyEight, nsmul_eq_mul]

private lemma quotientEight_apply (x : ℤ) : quotientEight x = (x : ZMod 8) := rfl

/-- **The integer quotient annihilates the first original differential.**
For $x\in\mathbb Z$, its image is $8x=0$ in $\operatorname{ZMod}8$.

Source: derived here. -/
theorem multiplyEight_comp_quotientEight : multiplyEight ≫ quotientEight = 0 := by
  ext x
  have h8 : (8 : ZMod 8) = 0 := by decide
  simp [ModuleCat.comp_apply, multiplyEight_apply, quotientEight_apply, h8]

private lemma original_function_exact : Function.Exact multiplyEight quotientEight := by
  intro x
  constructor
  · intro hx
    have hd : (8 : ℤ) ∣ x :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd x 8).1 hx
    obtain ⟨y, hy⟩ := hd
    exact ⟨y, (multiplyEight_apply y).trans hy.symm⟩
  · rintro ⟨y, rfl⟩
    have h8 : (8 : ZMod 8) = 0 := by decide
    simp [multiplyEight_apply, quotientEight_apply, h8]

private lemma multiplyEight_injective : Function.Injective multiplyEight := by
  intro x y hxy
  have hm : (8 : ℤ) * x = (8 : ℤ) * y := by
    simpa only [multiplyEight_apply] using hxy
  exact mul_left_cancel₀ (by decide : (8 : ℤ) ≠ 0) hm

private lemma quotientEight_surjective : Function.Surjective quotientEight :=
  ZMod.intCast_surjective

/-- **The original integer eight-row is a native short complex.**
Its arrows are exactly multiplication by eight and the integer quotient.

Source: derived here. -/
def originalRow : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk multiplyEight quotientEight multiplyEight_comp_quotientEight

/-- **The original row is short exact with its actual two arrows.**
Divisibility by eight identifies the quotient kernel, cancellation in $\mathbb Z$
proves injectivity, and integer cast is surjective onto $\operatorname{ZMod}8$.

Source: derived here. -/
theorem originalRow_shortExact : originalRow.ShortExact := by
  exact ModuleCat.shortComplex_shortExact originalRow original_function_exact
    multiplyEight_injective quotientEight_surjective

/-- **The quotient has no $\mathbb Z$-linear section.**
A proposed section must send the residue of $1$ to an integer killed by $8$,
hence to zero. Its quotient image would then be both zero and the residue of $1$.

Source: derived here. -/
theorem quotientEight_no_section (s : residue ⟶ integers) :
    s ≫ quotientEight ≠ 𝟙 residue := by
  intro hs
  have h8 : (8 : ℤ) • (1 : ZMod 8) = 0 := by
    have h8' : (8 : ZMod 8) = 0 := by decide
    simp only [zsmul_eq_mul, h8', zero_mul]
  have hm : (8 : ℤ) * s (1 : ZMod 8) = 0 := by
    have hm' := (s.hom.map_smul (8 : ℤ) (1 : ZMod 8)).symm
    rw [h8, map_zero] at hm'
    simpa only [smul_eq_mul] using hm'
  have hzero : s (1 : ZMod 8) = 0 :=
    (mul_eq_zero.1 hm).resolve_left (by decide : (8 : ℤ) ≠ 0)
  have hread := congrArg (fun f : residue ⟶ residue => f (1 : ZMod 8)) hs
  have h01 : (0 : ZMod 8) = 1 := by
    simpa only [ModuleCat.comp_apply, ModuleCat.id_apply, hzero, map_zero] using hread
  exact (by decide : (0 : ZMod 8) ≠ 1) h01

/-- **The actual short-exact integer eight-row does not split.**
Any native short-complex splitting supplies the forbidden section of its quotient.

Source: derived here. -/
theorem originalRow_not_split : ¬ Nonempty originalRow.Splitting := by
  rintro ⟨s⟩
  exact quotientEight_no_section s.s s.s_g

/-- **The original finite cochain terms retain the exact integer row.**
Degrees $0,1$ are $\mathbb Z$, degree $2$ is $\operatorname{ZMod}8$,
and every degree at least $3$ is the native zero module.

Source: derived here. -/
def originalTerms : ℕ → ModuleCat.{0} ℤ
  | 0 => integers
  | 1 => integers
  | 2 => residue
  | _ + 3 => 0

/-- **The finite cochain differentials are the actual two row maps.**
The maps in degrees $0,1$ are multiplication by eight and quotient; later maps are zero.

Source: derived here. -/
def originalDifferential : ∀ n, originalTerms n ⟶ originalTerms (n + 1)
  | 0 => multiplyEight
  | 1 => quotientEight
  | _ + 2 => 0

private lemma original_d_square :
    ∀ n, originalDifferential n ≫ originalDifferential (n + 1) = 0
  | 0 => multiplyEight_comp_quotientEight
  | 1 => by simp [originalDifferential]
  | _ + 2 => by simp [originalDifferential]

/-- **The finite integer row gives its original square-zero cochain complex.**
The native `CochainComplex.of` constructor uses the two literal row differentials.

Source: derived here. -/
def originalComplex : CochainComplex (ModuleCat.{0} ℤ) ℕ := by
  exact CochainComplex.of originalTerms originalDifferential original_d_square

private lemma original_d_next (n : ℕ) :
    originalComplex.d n (n + 1) = originalDifferential n :=
  CochainComplex.of_d originalTerms originalDifferential n

private lemma shape_prev_zero : (ComplexShape.up ℕ).prev 0 = 0 :=
  (ComplexShape.up ℕ).prev_eq_self' 0 (by
    intro k hk
    exact Nat.succ_ne_zero k hk)

private lemma shape_next (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 :=
  (ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk n (n + 1) rfl)

private lemma shape_prev_succ (n : ℕ) : (ComplexShape.up ℕ).prev (n + 1) = n :=
  (ComplexShape.up ℕ).prev_eq' (ComplexShape.up_mk n (n + 1) rfl)

/-- **The original complex is exact at every degree.**
At degree zero this is injectivity of multiplication by eight, in degree one
it is the actual short-exact row, and in degree two it is surjectivity of quotient.
All later middle terms are zero. Thus acyclicity is earned from the original maps.

Source: derived here. -/
theorem originalComplex_acyclic : originalComplex.Acyclic := by
  intro n
  rcases n with _ | n
  · rw [originalComplex.exactAt_iff' shape_prev_zero (shape_next 0)]
    apply ((originalComplex.sc' 0 0 1).exact_iff_mono
      (originalComplex.shape 0 0 (by decide))).2
    change Mono (originalComplex.d 0 1)
    rw [original_d_next 0]
    exact (ModuleCat.mono_iff_injective _).2 multiplyEight_injective
  · rcases n with _ | n
    · rw [originalComplex.exactAt_iff' (shape_prev_succ 0) (shape_next 1)]
      apply ModuleCat.shortComplex_exact
      intro x
      change originalComplex.d 1 2 x = 0 ↔ x ∈ Set.range (originalComplex.d 0 1)
      rw [original_d_next 1, original_d_next 0]
      exact original_function_exact x
    · rcases n with _ | n
      · rw [originalComplex.exactAt_iff' (shape_prev_succ 1) (shape_next 2)]
        apply ((originalComplex.sc' 1 2 3).exact_iff_epi (original_d_next 2)).2
        change Epi (originalComplex.d 1 2)
        rw [original_d_next 1]
        exact (ModuleCat.epi_iff_surjective _).2 quotientEight_surjective
      · apply HomologicalComplex.ExactAt.of_isZero
        change IsZero (0 : ModuleCat.{0} ℤ)
        exact isZero_zero _

/-- **The zero-to-original-complex map is an actual native quasi-isomorphism.**
Both its source and its target are exact at every degree, as proved above.

Source: derived here. -/
theorem original_zeroMap_quasiIso :
    QuasiIso (0 : (0 : CochainComplex (ModuleCat.{0} ℤ) ℕ) ⟶ originalComplex) := by
  apply (quasiIso_iff _).2
  intro n
  have hz : (0 : CochainComplex (ModuleCat.{0} ℤ) ℕ).Acyclic :=
    HomologicalComplex.acyclic_of_isZero (K := (0 : CochainComplex (ModuleCat.{0} ℤ) ℕ))
      (isZero_zero _)
  exact (quasiIsoAt_iff_exactAt _ n (hz n)).2 (originalComplex_acyclic n)

/-- **The coefficient reader is the existing native right-tensor functor.**
It sends $M$ to $M\otimes_{\mathbb Z}\operatorname{ZMod}8$ with the original tensor maps.

Source: derived here. -/
abbrev tensorEight : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorRight residue

/-- **The raw complex reader applies the native tensor functor degreewise.**
Its term and differential maps are exactly those of the native `mapHomologicalComplex`.

Source: derived here. -/
abbrev rawTensor : CochainComplex (ModuleCat.{0} ℤ) ℕ ⥤
    CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  tensorEight.mapHomologicalComplex (ComplexShape.up ℕ)

/-- **The actual tensor image of the original complex retains its original degrees.**
No truncation, replacement complex or comparison-isomorphism premise enters this object.

Source: derived here. -/
abbrev tensorComplex := rawTensor.obj originalComplex

private lemma residue_eight_identity_zero : (8 : ℕ) • 𝟙 residue = 0 := by
  ext x
  have h8 : (8 : ZMod 8) = 0 := by decide
  simp [nsmul_eq_mul, h8]

/-- **Tensoring kills the original multiplication-by-eight differential.**
The native tensor left unitor identifies its image with eight times the identity
of $\operatorname{ZMod}8$, which is zero. The original arrow is not monic after tensor.

Source: derived here. -/
theorem tensor_multiplyEight_zero : tensorEight.map multiplyEight = 0 := by
  apply (cancel_mono (λ_ residue).hom).1
  calc
    _ = (8 : ℕ) • (λ_ residue).hom := by
      simp only [multiplyEight, Functor.map_nsmul, Functor.map_id,
        Preadditive.nsmul_comp, Category.id_comp]
    _ = (λ_ residue).hom ≫ (8 : ℕ) • 𝟙 residue := by
      simp only [Preadditive.comp_nsmul, Category.comp_id]
    _ = _ := by rw [residue_eight_identity_zero, comp_zero, zero_comp]

private lemma tensor_d_zero_one : tensorComplex.d 0 1 = 0 := by
  change tensorEight.map (originalComplex.d 0 1) = 0
  rw [original_d_next 0]
  exact tensor_multiplyEight_zero

private lemma residue_not_isZero : ¬ IsZero residue := by
  intro hz
  letI : Subsingleton residue := ModuleCat.subsingleton_of_isZero hz
  exact (by decide : (1 : ZMod 8) ≠ 0) (Subsingleton.elim _ _)

private lemma tensor_left_not_isZero : ¬ IsZero (tensorComplex.X 0) := by
  intro hz
  exact residue_not_isZero (IsZero.of_iso hz (λ_ residue).symm)

/-- **The tensor complex is not exact in degree zero.**
Both adjacent differentials are zero, while its degree-zero term identifies
with the nonzero residue module by the actual native tensor left unitor.

Source: derived here. -/
theorem tensorComplex_not_exactAt_zero : ¬ tensorComplex.ExactAt 0 := by
  intro he
  have hs := (tensorComplex.exactAt_iff' shape_prev_zero (shape_next 0)).1 he
  exact tensor_left_not_isZero (hs.isZero_X₂
    (tensorComplex.shape 0 0 (by decide)) tensor_d_zero_one)

/-- **The actual tensor degree-zero homology has the original residue readout.**
Native short-complex homology data for two zero arrows and the tensor left unitor
give an earned isomorphism $H^0(\operatorname{rawTensor}A)\cong\operatorname{ZMod}8$.

Source: derived here. -/
def tensorDegreeZeroIso : tensorComplex.homology 0 ≅ residue := by
  exact tensorComplex.homologyIsoSc' 0 0 1 shape_prev_zero (shape_next 0) ≪≫
    (ShortComplex.LeftHomologyData.ofZeros (tensorComplex.sc' 0 0 1)
      (tensorComplex.shape 0 0 (by decide)) tensor_d_zero_one).homologyIso ≪≫ λ_ residue

/-- **The obstruction class is the original homology class read as four.**
It is obtained by the inverse earned degree-zero homology readout, rather than
being supplied as a nonzero-class hypothesis.

Source: derived here. -/
def fourthClass : tensorComplex.homology 0 := tensorDegreeZeroIso.inv (4 : ZMod 8)

/-- **The original tensor homology readout sends the obstruction class to four.**
This is the native inverse identity for the earned homology isomorphism.

Source: derived here. -/
theorem fourthClass_readout : tensorDegreeZeroIso.hom fourthClass = (4 : ZMod 8) := by
  simp [fourthClass]

/-- **The obstruction class is nonzero in actual degree-zero homology.**
Its readout is the nonzero residue of four, so it cannot equal the zero class.

Source: derived here. -/
theorem fourthClass_ne_zero : fourthClass ≠ 0 := by
  intro hz
  have hr := fourthClass_readout
  rw [hz, map_zero] at hr
  exact (by decide : (0 : ZMod 8) ≠ 4) hr

/-- **Twice the actual nonzero obstruction class is zero.**
The faithful homology readout turns this equation into $2\cdot4=0$ in $\operatorname{ZMod}8$.

Source: derived here. -/
theorem two_kills_fourthClass : (2 : ℕ) • fourthClass = 0 := by
  apply (ModuleCat.mono_iff_injective tensorDegreeZeroIso.hom).1 inferInstance
  change tensorDegreeZeroIso.hom.hom ((2 : ℕ) • fourthClass) = tensorDegreeZeroIso.hom.hom 0
  rw [map_nsmul, fourthClass_readout, map_zero]
  decide

/-- **The raw tensor image of the original quasi-isomorphism fails to be a quasi-isomorphism.**
Its source is still a zero complex, whereas the actual target has the nonzero
degree-zero homology class constructed above.

Source: derived here. -/
theorem rawTensor_zeroMap_not_quasiIso :
    ¬ QuasiIso (rawTensor.map
      (0 : (0 : CochainComplex (ModuleCat.{0} ℤ) ℕ) ⟶ originalComplex)) := by
  intro hq
  letI : QuasiIso (rawTensor.map
      (0 : (0 : CochainComplex (ModuleCat.{0} ℤ) ℕ) ⟶ originalComplex)) := hq
  have hz : IsZero (rawTensor.obj (0 : CochainComplex (ModuleCat.{0} ℤ) ℕ)) :=
    rawTensor.map_isZero (isZero_zero _)
  have ha := HomologicalComplex.acyclic_of_isZero
    (K := rawTensor.obj (0 : CochainComplex (ModuleCat.{0} ℤ) ℕ)) hz
  apply tensorComplex_not_exactAt_zero
  exact (quasiIsoAt_iff_exactAt _ 0 (ha 0)).1 inferInstance

/-- **The raw tensor functor cannot define a morphism of quasi-isomorphism localizers.**
Such a morphism would have to send the earned original zero-map quasi-isomorphism
to a quasi-isomorphism, contradicting its actual nonzero tensor homology.

Source: derived here. -/
theorem rawTensor_not_localizer_functor :
    ¬ ∃ Γ : LocalizerMorphism
      (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℕ))
      (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℕ)),
      Γ.functor = rawTensor := by
  rintro ⟨Γ, hΓ⟩
  have hm := Γ.map
    (0 : (0 : CochainComplex (ModuleCat.{0} ℤ) ℕ) ⟶ originalComplex)
    original_zeroMap_quasiIso
  rw [hΓ] at hm
  exact rawTensor_zeroMap_not_quasiIso hm

private lemma reader_derives (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) :
    (LocalizerMorphism.id (MorphismProperty.isomorphisms (ModuleCat.{0} ℤ))).Derives F := by
  intro X Y f hf
  letI : IsIso f := hf
  change IsIso (F.map f)
  infer_instance

private lemma reader_isRightDerived (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) :
    F.IsRightDerivedFunctor (Functor.leftUnitor F).inv
      (MorphismProperty.isomorphisms (ModuleCat.{0} ℤ)) := by
  apply (reader_derives F).isRightDerivedFunctor_of_isIso
  intro X
  infer_instance

/-- **The nonflat tensor reader still gives valid actual relative scalar coefficients.**
Use the identity localization of $\mathbb Z$-modules at isomorphisms, original
identity and tensor units, and the coefficient $k$ times the identity of the
tensor functor. The native structural criterion earns both right-derived units.
This legitimate localizer has no raw quasi-isomorphism-preservation premise.

Source: derived here. -/
def relativeTensorCoefficient (k : ℕ) :
    𝟭 (ModuleCat.{0} ℤ) ⋙ tensorEight ⟶ 𝟭 (ModuleCat.{0} ℤ) ⋙ tensorEight := by
  let W := MorphismProperty.isomorphisms (ModuleCat.{0} ℤ)
  let Γ := LocalizerMorphism.id W
  let L := 𝟭 (ModuleCat.{0} ℤ)
  letI : L.IsRightDerivedFunctor (Functor.leftUnitor L).inv W := reader_isRightDerived L
  letI : tensorEight.IsRightDerivedFunctor (Functor.leftUnitor tensorEight).inv W :=
    reader_isRightDerived tensorEight
  exact relativeRightDerivedMap Γ L L L
    ((Functor.rightUnitor L) ≪≫ (Functor.leftUnitor L).symm) tensorEight
    (Functor.leftUnitor tensorEight).inv (k • 𝟙 (L ⋙ tensorEight)) Γ
    (reader_derives L) (Functor.leftUnitor L).inv

/-- **The actual relative tensor coefficient is its original scalar action.**
For each $k$, the original-unit equation identifies the coefficient-one map
with the identity. The general relative-map natural scalar law then gives
the original $k$-fold identity, without an invertibility premise.

Source: derived here. -/
theorem relativeTensorCoefficient_eq_nsmul (k : ℕ) :
    relativeTensorCoefficient k = k • 𝟙 (𝟭 (ModuleCat.{0} ℤ) ⋙ tensorEight) := by
  let W := MorphismProperty.isomorphisms (ModuleCat.{0} ℤ)
  let Γ := LocalizerMorphism.id W
  let L := 𝟭 (ModuleCat.{0} ℤ)
  let ω := (Functor.rightUnitor L) ≪≫ (Functor.leftUnitor L).symm
  let α := (Functor.leftUnitor L).inv
  let α' := (Functor.leftUnitor tensorEight).inv
  letI : L.IsRightDerivedFunctor α W := reader_isRightDerived L
  letI : tensorEight.IsRightDerivedFunctor α' W := reader_isRightDerived tensorEight
  change relativeRightDerivedMap Γ L L L ω tensorEight α'
    (k • 𝟙 (L ⋙ tensorEight)) Γ (reader_derives L) α = k • 𝟙 (L ⋙ tensorEight)
  rw [relativeRightDerivedMap_nsmul]
  have hid : relativeRightDerivedMap Γ L L L ω tensorEight α'
      (𝟙 (L ⋙ tensorEight)) Γ (reader_derives L) α = 𝟙 (L ⋙ tensorEight) := by
    ext X
    have hs := relativeRightDerivedMap_original_unit Γ L L L ω tensorEight α'
      (𝟙 (L ⋙ tensorEight)) Γ (reader_derives L) α X
    simpa [α, α', ω, L, Γ, Functor.leftUnitor, Functor.rightUnitor] using hs
  rw [hid]

/-- **The actual relative coefficient has the original integral tensor-unit readout.**
The tensor left unitor identifies its value on $\mathbb Z$ with multiplication
by $k$ on $\operatorname{ZMod}8$. The equality retains that actual unitor.

Source: derived here. -/
theorem relativeTensorCoefficient_readout (k : ℕ) :
    (relativeTensorCoefficient k).app integers ≫ (λ_ residue).hom =
      (λ_ residue).hom ≫ k • 𝟙 residue := by
  rw [relativeTensorCoefficient_eq_nsmul]
  simp only [NatTrans.app_nsmul, NatTrans.id_app,
    Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

/-- **The actual scalar-two relative coefficient fails to be monic.**
The original tensor-unit vector read as four is nonzero and is killed by two.
It is constructed from the actual tensor left unitor, rather than being supplied
as a kernel-class premise.

Source: derived here. -/
theorem relativeTensorCoefficient_two_not_mono :
    ¬ Mono ((relativeTensorCoefficient 2).app integers) := by
  let t : tensorEight.obj integers := (λ_ residue).inv (4 : ZMod 8)
  have ht : t ≠ 0 := by
    intro hz
    have h4 : (4 : ZMod 8) = 0 := by
      simpa [t] using congrArg (fun x => (λ_ residue).hom x) hz
    exact (by decide : (4 : ZMod 8) ≠ 0) h4
  have hk : (relativeTensorCoefficient 2).app integers t = 0 := by
    apply (ModuleCat.mono_iff_injective (λ_ residue).hom).1 inferInstance
    have hr := congrArg (fun f : tensorEight.obj integers ⟶ residue => f t)
      (relativeTensorCoefficient_readout 2)
    have h24 : (2 : ℕ) • (4 : ZMod 8) = 0 := by decide
    simpa [ModuleCat.comp_apply, t, h24] using hr
  intro hm
  exact ht ((ModuleCat.mono_iff_injective _).1 hm (by simpa only [map_zero] using hk))

private lemma residue_five_square :
    ((5 : ℕ) • 𝟙 residue) ≫ ((5 : ℕ) • 𝟙 residue) = 𝟙 residue := by
  ext x
  have h55 : (5 : ZMod 8) * (5 : ZMod 8) = 1 := by decide
  simp [ModuleCat.comp_apply, nsmul_eq_mul, ← mul_assoc, h55]

/-- **The actual scalar-five relative coefficient is its own inverse.**
The integral tensor-unit readout gives $5\cdot5=1$ on $\operatorname{ZMod}8$.
The actual unitor then proves the square of the relative component is the identity.

Source: derived here. -/
theorem relativeTensorCoefficient_five_square :
    (relativeTensorCoefficient 5).app integers ≫ (relativeTensorCoefficient 5).app integers =
      𝟙 (tensorEight.obj integers) := by
  let δ := (relativeTensorCoefficient 5).app integers
  let s : residue ⟶ residue := (5 : ℕ) • 𝟙 residue
  have hr : δ ≫ (λ_ residue).hom = (λ_ residue).hom ≫ s :=
    relativeTensorCoefficient_readout 5
  apply (cancel_mono (λ_ residue).hom).1
  change (δ ≫ δ) ≫ (λ_ residue).hom = 𝟙 (tensorEight.obj integers) ≫ (λ_ residue).hom
  calc
    _ = δ ≫ ((λ_ residue).hom ≫ s) := by rw [Category.assoc, hr]
    _ = ((λ_ residue).hom ≫ s) ≫ s := by rw [← Category.assoc, hr]
    _ = (λ_ residue).hom := by
      rw [Category.assoc, residue_five_square, Category.comp_id]
    _ = _ := by rw [Category.id_comp]

/-- **The scalar-five component is an actual native isomorphism with the residue coefficient.**
Its inverse is the same original relative component. This positive control
uses the earned square identity, unlike the scalar-two nonmonic component.

Source: derived here. -/
theorem relativeTensorCoefficient_five_isIso :
    IsIso ((relativeTensorCoefficient 5).app integers) :=
  ⟨⟨(relativeTensorCoefficient 5).app integers,
    relativeTensorCoefficient_five_square, relativeTensorCoefficient_five_square⟩⟩

end MathlibExtTest.RelativeTensorAcyclicZModEight
