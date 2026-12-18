/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractCokernelTargetNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.ModuleRangeComparisonSequences

/-!
# Canonical short exact sequences of actual source comparisons

For an original retract arrow and its true source coefficients, package the
actual Hom comparison \(V_Z=v^*\) as an arrow of modules over the original
opposite coefficient ring. Every actual \(g:Z\to W\) gives its native arrow
square using the original target maps.

Native range factorization gives the two canonical short exact sequences.
Their actual endpoint charts are the already-constructed comparison kernel
and cokernel block charts, transported through native module isomorphisms.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {X Y X' Y' : C} {u : X ⟶ X'} {v : Y ⟶ Y'} (h : RetractArrow u v)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* Subring.centralizer ({retractEndProjector h.left} : Set (End Y)))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} : Set (End Y')))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)

/-- **The original Hom comparison is an actual arrow in the coefficient module category.**
For \(Z\in C\), its domain is the original \(\operatorname{Hom}(Y',Z)\)
with coefficients restricted along \(\sigma\chi\), and its codomain is
\(\operatorname{Hom}(Y,Z)\) with the original \(\rho\)-coefficients.
Its actual arrow is the original \(v^*\).

Let \(C\) be preadditive with independent universes and \(h=(u,v):(X\hookrightarrow
Y)\to(X'\hookrightarrow Y')\) an original native retract arrow. For rings \(A,B\),
the original projector coefficient maps \(\rho:A\to\operatorname{Cent}(p)\),
\(\sigma:B\to\operatorname{Cent}(p')\), \(\chi:A\to B\) satisfy
\(v\rho(a)=\sigma(\chi(a))v\). The actual target is \(Z\in C\), with opposite
\(A\)-coefficients on the comparison Hom groups.

Source: derived here.
-/
def sourceComparisonModuleArrow (Z : C) : Arrow (ModuleCat.{vC} Aᵐᵒᵖ) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  exact Arrow.mk (ModuleCat.ofHom (largerSourceComparison h ρ σ χ hv Z))

/-- **Actual target morphisms make the original source comparison a module-arrow functor.**
For \(g:Z\to W\), use the original target postcomposition on both Hom groups.
Associativity gives its actual comparison square; original identity and
composition of these target maps give the two arrow functor laws.

Let \(C\) be preadditive with independent universes and \(h=(u,v):(X\hookrightarrow
Y)\to(X'\hookrightarrow Y')\) an original native retract arrow. For rings \(A,B\),
the original projector coefficient maps \(\rho:A\to\operatorname{Cent}(p)\),
\(\sigma:B\to\operatorname{Cent}(p')\), \(\chi:A\to B\) satisfy
\(v\rho(a)=\sigma(\chi(a))v\). The actual target is \(Z\in C\), with opposite
\(A\)-coefficients on the comparison Hom groups.

Source: derived here.
-/
def sourceComparisonModuleArrowFunctor : C ⥤ Arrow (ModuleCat.{vC} Aᵐᵒᵖ) where
  obj Z := sourceComparisonModuleArrow h ρ σ χ hv Z
  map {Z W} g := by
    letI := largerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := largerSourceCoefficients h.left W ρ
    letI := largerSourceCoefficients h.right W (σ.comp χ)
    exact Arrow.homMk (ModuleCat.ofHom (largerSourceTargetMap h.right (σ.comp χ) g))
      (ModuleCat.ofHom (largerSourceTargetMap h.left ρ g)) (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        exact (Category.assoc _ _ _).symm)
  map_id Z := by
    apply Arrow.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      exact Category.comp_id f
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      exact Category.comp_id f
  map_comp f g := by
    apply Arrow.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (Category.assoc _ _ _).symm
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (Category.assoc _ _ _).symm

/-- **The original comparison kernel-to-range sequence is functorial in its actual target.**
Compose the original comparison module-arrow functor with native module
range restriction and its native kernel-sequence functor.

Let \(C\) be preadditive with independent universes and \(h=(u,v):(X\hookrightarrow
Y)\to(X'\hookrightarrow Y')\) an original native retract arrow. For rings \(A,B\),
the original projector coefficient maps \(\rho:A\to\operatorname{Cent}(p)\),
\(\sigma:B\to\operatorname{Cent}(p')\), \(\chi:A\to B\) satisfy
\(v\rho(a)=\sigma(\chi(a))v\). The actual target is \(Z\in C\), with opposite
\(A\)-coefficients on the comparison Hom groups.

Source: derived here.
-/
def sourceComparisonKernelRangeSequenceFunctor : C ⥤ ShortComplex (ModuleCat.{vC} Aᵐᵒᵖ) :=
  sourceComparisonModuleArrowFunctor h ρ σ χ hv ⋙ moduleKernelRangeSequenceFunctor

/-- **The original comparison range-to-cokernel sequence is functorial in its actual target.**
Compose the original comparison arrow with the native range inclusion and
its native cokernel-sequence functor, retaining the original target squares.

Let \(C\) be preadditive with independent universes and \(h=(u,v):(X\hookrightarrow
Y)\to(X'\hookrightarrow Y')\) an original native retract arrow. For rings \(A,B\),
the original projector coefficient maps \(\rho:A\to\operatorname{Cent}(p)\),
\(\sigma:B\to\operatorname{Cent}(p')\), \(\chi:A\to B\) satisfy
\(v\rho(a)=\sigma(\chi(a))v\). The actual target is \(Z\in C\), with opposite
\(A\)-coefficients on the comparison Hom groups.

Source: derived here.
-/
def sourceComparisonRangeCokernelSequenceFunctor : C ⥤ ShortComplex (ModuleCat.{vC} Aᵐᵒᵖ) :=
  sourceComparisonModuleArrowFunctor h ρ σ χ hv ⋙ moduleRangeCokernelSequenceFunctor

/-- **Every original comparison kernel-to-range sequence is genuinely short exact.**
For the actual target \(Z\), native range restriction of the original \(v^*\)
is epic. Its canonical kernel sequence is therefore short exact.

Let \(C\) be preadditive with independent universes and \(h=(u,v):(X\hookrightarrow
Y)\to(X'\hookrightarrow Y')\) an original native retract arrow. For rings \(A,B\),
the original projector coefficient maps \(\rho:A\to\operatorname{Cent}(p)\),
\(\sigma:B\to\operatorname{Cent}(p')\), \(\chi:A\to B\) satisfy
\(v\rho(a)=\sigma(\chi(a))v\). The actual target is \(Z\in C\), with opposite
\(A\)-coefficients on the comparison Hom groups.

Source: derived here.
-/
theorem sourceComparisonKernelRangeSequence_shortExact (Z : C) :
    ((sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv).obj Z).ShortExact :=
  moduleKernelRangeSequence_shortExact (sourceComparisonModuleArrow h ρ σ χ hv Z)

/-- **Every original comparison range-to-cokernel sequence is genuinely short exact.**
The original range inclusion of \(v^*\) is monic. Native cokernel exactness
gives the canonical short exact sequence, with its original range and quotient.

Let \(C\) be preadditive with independent universes and \(h=(u,v):(X\hookrightarrow
Y)\to(X'\hookrightarrow Y')\) an original native retract arrow. For rings \(A,B\),
the original projector coefficient maps \(\rho:A\to\operatorname{Cent}(p)\),
\(\sigma:B\to\operatorname{Cent}(p')\), \(\chi:A\to B\) satisfy
\(v\rho(a)=\sigma(\chi(a))v\). The actual target is \(Z\in C\), with opposite
\(A\)-coefficients on the comparison Hom groups.

Source: derived here.
-/
theorem sourceComparisonRangeCokernelSequence_shortExact (Z : C) :
    ((sourceComparisonRangeCokernelSequenceFunctor h ρ σ χ hv).obj Z).ShortExact :=
  moduleRangeCokernelSequence_shortExact (sourceComparisonModuleArrow h ρ σ χ hv Z)

/-- **The first actual kernel-sequence object has the original comparison block kernel chart.**
Native module kernel/range isomorphisms identify the sequence endpoint with
\(\ker V_Z\), then the original comparison chart gives
\(\ker U_Z\times\ker\kappa_Z\), with the original opposite coefficient action.

Let \(C\) be preadditive with independent universes and \(h=(u,v):(X\hookrightarrow
Y)\to(X'\hookrightarrow Y')\) an original native retract arrow. For rings \(A,B\),
the original projector coefficient maps \(\rho:A\to\operatorname{Cent}(p)\),
\(\sigma:B\to\operatorname{Cent}(p')\), \(\chi:A\to B\) satisfy
\(v\rho(a)=\sigma(\chi(a))v\). The actual target is \(Z\in C\), with opposite
\(A\)-coefficients on the comparison Hom groups.

Source: derived here.
-/
def sourceComparisonKernelRangeSequence_blockIso (Z : C) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ((sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv).obj Z).X₁ ≅
      ModuleCat.of Aᵐᵒᵖ ((smallerSourceComparison h ρ σ χ hv Z).ker ×
        (sourceKernelComparison Z h ρ σ χ hv).ker) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  exact moduleKernelRangeSequence_firstIso (sourceComparisonModuleArrow h ρ σ χ hv Z) ≪≫
    (sourceComparisonKernelEquiv h ρ σ χ hv Z).toModuleIso

/-- **The last actual cokernel-sequence object has the original comparison block quotient chart.**
Native module cokernel/range isomorphisms identify the actual endpoint with
\(H_Z/\operatorname{im}V_Z\). The original chart retains its two original
smaller and kernel-block quotient representatives.

Let \(C\) be preadditive with independent universes and \(h=(u,v):(X\hookrightarrow
Y)\to(X'\hookrightarrow Y')\) an original native retract arrow. For rings \(A,B\),
the original projector coefficient maps \(\rho:A\to\operatorname{Cent}(p)\),
\(\sigma:B\to\operatorname{Cent}(p')\), \(\chi:A\to B\) satisfy
\(v\rho(a)=\sigma(\chi(a))v\). The actual target is \(Z\in C\), with opposite
\(A\)-coefficients on the comparison Hom groups.

Source: derived here.
-/
def sourceComparisonRangeCokernelSequence_blockIso (Z : C) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ((sourceComparisonRangeCokernelSequenceFunctor h ρ σ χ hv).obj Z).X₃ ≅
      ModuleCat.of Aᵐᵒᵖ (((X ⟶ Z) ⧸ (smallerSourceComparison h ρ σ χ hv Z).range) ×
        ((restrictSourceCoefficients h.left Z ρ).ker ⧸
          (sourceKernelComparison Z h ρ σ χ hv).range)) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  exact moduleRangeCokernelSequence_lastIso (sourceComparisonModuleArrow h ρ σ χ hv Z) ≪≫
    (sourceComparisonCokernelEquiv h ρ σ χ hv Z).toModuleIso

end CategoryTheory.Limits.WeightedKernel
