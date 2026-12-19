/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveCokernelNaturality

/-!
# Comparing actual injective embeddings without a model-isomorphism premise

For monos $i:X\to I$ and $j:Y\to J$ with injective $I,J$, an actual
object map $f:X\to Y$ extends through $i$ to a map $b:I\to J$ with
$i;b=f;j$. This produces the original cokernel-sequence diagram and hence
a map between $\operatorname{coker}F(\pi_i)$ and
$\operatorname{coker}F(\pi_j)$.

The earned injective-cokernel charts identify this map with $R^1F(f)$.
Consequently the quotient map is independent of the extension $b$, even
though the extension itself need not be unique. For the same object, two
injective embeddings yield an earned comparison isomorphism with identity,
composition and coefficient squares. No model isomorphism is an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- **An actual mono has its original short exact cokernel sequence.**
For mono $i:X\to I$, the native sequence
$X\xrightarrow{i}I\xrightarrow{\pi_i}\operatorname{coker}(i)$ is short exact.

Source: derived here. -/
def monoCokernelSequenceShortExact {X I : C} (i : X ⟶ I) [Mono i] :
    (ShortComplex.cokernelSequence i).ShortExact :=
  { exact := ShortComplex.cokernelSequence_exact i
    mono_f := inferInstance
    epi_g := inferInstance }

/-- **An injective target extends the original object map.** For mono
$i:X\to I$, injective $J$, and $f:X\to Y$, the native extension
$b:I\to J$ satisfies $i;b=f;j$.

Source: derived here. -/
def injectiveEmbeddingExtension {X Y I J : C} (i : X ⟶ I) (j : Y ⟶ J)
    [Mono i] [Injective J] (f : X ⟶ Y) : I ⟶ J :=
  Injective.factorThru (f ≫ j) i

/-- **The native extension retains the original embedding square.**
$i;\operatorname{extend}(f)=f;j$.

Source: derived here. -/
@[reassoc (attr := simp)]
lemma injectiveEmbeddingExtension_comm {X Y I J : C} (i : X ⟶ I) (j : Y ⟶ J)
    [Mono i] [Injective J] (f : X ⟶ Y) :
    i ≫ injectiveEmbeddingExtension i j f = f ≫ j :=
  Injective.comp_factorThru _ _

/-- **A supplied embedding square gives the original cokernel-sequence map.**
$i;b=f;j$ yields components $f,b,\operatorname{coker}(f,b)$ on the actual
native cokernel sequences.

Source: derived here. -/
def injectiveEmbeddingSequenceMap {X Y I J : C} (i : X ⟶ I) (j : Y ⟶ J)
    (f : X ⟶ Y) (b : I ⟶ J) (hb : i ≫ b = f ≫ j) :
    ShortComplex.cokernelSequence i ⟶ ShortComplex.cokernelSequence j :=
  ShortComplex.homMk f b (cokernel.map i j f b hb) hb.symm
    (cokernel.π_desc i (b ≫ cokernel.π j) _).symm

/-- **The original first component is the given object map.**
$(\operatorname{sequenceMap}(f,b)).\tau_1=f$.

Source: derived here. -/
@[simp]
lemma injectiveEmbeddingSequenceMap_τ₁ {X Y I J : C} (i : X ⟶ I) (j : Y ⟶ J)
    (f : X ⟶ Y) (b : I ⟶ J) (hb : i ≫ b = f ≫ j) :
    (injectiveEmbeddingSequenceMap i j f b hb).τ₁ = f := rfl

namespace Functor

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- **An actual injective embedding computes the original first-derived object.**
For mono $i:X\to I$ and injective $I$, the earned chart is
$\operatorname{coker}F(\pi_i)\cong R^1F(X)$.

Source: derived here. -/
def nativeInjectiveEmbeddingIso {X I : C} (i : X ⟶ I) [Mono i] [Injective I] :
    cokernel (F.map (cokernel.π i)) ≅ (F.rightDerived 1).obj X :=
  F.nativeInjectiveCokernelIso (ShortComplex.cokernelSequence i)
    (monoCokernelSequenceShortExact i)

/-- **An actual embedding square induces its original coefficient cokernel map.**
$i;b=f;j$ induces $Q_F(f,b)$ between the two original mapped projections.

Source: derived here. -/
def nativeInjectiveEmbeddingMap {X Y I J : C} (i : X ⟶ I) (j : Y ⟶ J)
    (f : X ⟶ Y) (b : I ⟶ J) (hb : i ≫ b = f ≫ j) :
    cokernel (F.map (cokernel.π i)) ⟶ cokernel (F.map (cokernel.π j)) :=
  F.nativeInjectiveCokernelMap (injectiveEmbeddingSequenceMap i j f b hb)

/-- **The actual derived map determines every embedding-square quotient map.**
For injective $I,J$,
$Q_F(f,b)=\kappa_i;R^1F(f);\kappa_j^{-1}$.

Source: derived here. -/
lemma nativeInjectiveEmbeddingMap_eq {X Y I J : C} (i : X ⟶ I) (j : Y ⟶ J)
    [Mono i] [Mono j] [Injective I] [Injective J]
    (f : X ⟶ Y) (b : I ⟶ J) (hb : i ≫ b = f ≫ j) :
    F.nativeInjectiveEmbeddingMap i j f b hb =
      (F.nativeInjectiveEmbeddingIso i).hom ≫ (F.rightDerived 1).map f ≫
        (F.nativeInjectiveEmbeddingIso j).inv := by
  let s := injectiveEmbeddingSequenceMap i j f b hb
  have h := F.nativeInjectiveCokernelComparison_naturality
    (monoCokernelSequenceShortExact i) (monoCokernelSequenceShortExact j) s
  change F.nativeInjectiveEmbeddingMap i j f b hb ≫
      (F.nativeInjectiveEmbeddingIso j).hom =
    (F.nativeInjectiveEmbeddingIso i).hom ≫ (F.rightDerived 1).map f at h
  apply (cancel_mono (F.nativeInjectiveEmbeddingIso j).hom).1
  calc
    _ = (F.nativeInjectiveEmbeddingIso i).hom ≫ (F.rightDerived 1).map f := h
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The original quotient map is independent of the injective extension.**
Two actual extensions $b,b'$ of the same $f$ give the same $Q_F(f,b)$.
Their equality follows from the earned derived charts, not uniqueness of extensions.

Source: derived here. -/
lemma nativeInjectiveEmbeddingMap_independent {X Y I J : C}
    (i : X ⟶ I) (j : Y ⟶ J) [Mono i] [Mono j] [Injective I] [Injective J]
    (f : X ⟶ Y) (b b' : I ⟶ J) (hb : i ≫ b = f ≫ j) (hb' : i ≫ b' = f ≫ j) :
    F.nativeInjectiveEmbeddingMap i j f b hb =
      F.nativeInjectiveEmbeddingMap i j f b' hb' := by
  rw [F.nativeInjectiveEmbeddingMap_eq i j f b hb,
    F.nativeInjectiveEmbeddingMap_eq i j f b' hb']

/-- **The native factor-through extension supplies a concrete object-map computation.**
Its quotient map is the original $R^1F(f)$ in the two embedding charts.

Source: derived here. -/
def nativeInjectiveEmbeddingChosenMap {X Y I J : C} (i : X ⟶ I) (j : Y ⟶ J)
    [Mono i] [Injective J] (f : X ⟶ Y) :
    cokernel (F.map (cokernel.π i)) ⟶ cokernel (F.map (cokernel.π j)) :=
  F.nativeInjectiveEmbeddingMap i j f (injectiveEmbeddingExtension i j f)
    (injectiveEmbeddingExtension_comm i j f)

/-- **The chosen original extension computes the actual first-derived map.**
$Q_F(f,\operatorname{extend}(f))=\kappa_i;R^1F(f);\kappa_j^{-1}$.

Source: derived here. -/
lemma nativeInjectiveEmbeddingChosenMap_eq {X Y I J : C}
    (i : X ⟶ I) (j : Y ⟶ J) [Mono i] [Mono j] [Injective I] [Injective J]
    (f : X ⟶ Y) :
    F.nativeInjectiveEmbeddingChosenMap i j f =
      (F.nativeInjectiveEmbeddingIso i).hom ≫ (F.rightDerived 1).map f ≫
        (F.nativeInjectiveEmbeddingIso j).inv :=
  F.nativeInjectiveEmbeddingMap_eq i j f _ _

/-- **Two original injective embeddings of one object have an earned comparison.**
$\operatorname{coker}F(\pi_i)\cong\operatorname{coker}F(\pi_j)$ is
$\kappa_i;\kappa_j^{-1}$ and requires no supplied model isomorphism.

Source: derived here. -/
def nativeInjectiveEmbeddingChangeIso {X I J : C} (i : X ⟶ I) (j : X ⟶ J)
    [Mono i] [Mono j] [Injective I] [Injective J] :
    cokernel (F.map (cokernel.π i)) ≅ cokernel (F.map (cokernel.π j)) :=
  F.nativeInjectiveEmbeddingIso i ≪≫ (F.nativeInjectiveEmbeddingIso j).symm

/-- **The actual identity-object extension is the earned embedding change.**
$Q_F(\mathrm{id}_X,\operatorname{extend}(\mathrm{id}_X))=
\operatorname{change}(i,j).\mathrm{hom}$.

Source: derived here. -/
lemma nativeInjectiveEmbeddingChosenMap_id {X I J : C} (i : X ⟶ I) (j : X ⟶ J)
    [Mono i] [Mono j] [Injective I] [Injective J] :
    F.nativeInjectiveEmbeddingChosenMap i j (𝟙 X) =
      (F.nativeInjectiveEmbeddingChangeIso i j).hom := by
  rw [F.nativeInjectiveEmbeddingChosenMap_eq i j (𝟙 X)]
  simp only [Functor.map_id, Category.id_comp, Category.comp_id, nativeInjectiveEmbeddingChangeIso,
    Iso.trans_hom, Iso.symm_hom]

/-- **Original embedding changes compose through the same derived chart.**
$\operatorname{change}(i,j);\operatorname{change}(j,k)=\operatorname{change}(i,k)$.

Source: derived here. -/
@[reassoc]
lemma nativeInjectiveEmbeddingChangeIso_comp {X I J K : C}
    (i : X ⟶ I) (j : X ⟶ J) (k : X ⟶ K)
    [Mono i] [Mono j] [Mono k] [Injective I] [Injective J] [Injective K] :
    (F.nativeInjectiveEmbeddingChangeIso i j).hom ≫
        (F.nativeInjectiveEmbeddingChangeIso j k).hom =
      (F.nativeInjectiveEmbeddingChangeIso i k).hom := by
  simp only [nativeInjectiveEmbeddingChangeIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]

end Functor
end CategoryTheory
