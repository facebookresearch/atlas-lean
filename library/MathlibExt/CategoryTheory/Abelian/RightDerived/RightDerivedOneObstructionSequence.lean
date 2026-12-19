/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveCokernelNaturality

/-!
# The first right-derived obstruction as an actual short exact sequence

Let \(F:C\to D\) be additive and preserve finite limits, with \(C,D\) abelian
and the stated native injective-resolution and derived-category structures.
For an original short exact sequence \(S=(X\to Y\to Z)\), the existing native
connecting comparison embeds \(\operatorname{coker}(F(Y)\to F(Z))\) into
\(R^1F(X)\).

The original native long-exact pair identifies the image of this comparison
with \(\ker(R^1F(X)\to R^1F(Y))\). Its native image projection gives the actual
short exact sequence
\[
0\to\operatorname{coker}(F(Y)\to F(Z))\to R^1F(X)
 \to\operatorname{im}(R^1F(X)\to R^1F(Y))\to0.
\]
The original connecting map and both quotient projections are retained.
No injectivity assumption on the original middle object is imposed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- **The actual first-derived obstruction inclusion.** For an original
short exact \(S=(X\to Y\to Z)\), the existing native connecting comparison
gives \(\operatorname{coker}(Fg)\to R^1F(X)\).
The comparison is defined and monic for this original sequence.

Source: derived here. -/
abbrev rightDerivedOneObstructionInclusion (S : ShortComplex C) (hS : S.ShortExact) :
    cokernel (F.map S.g) ⟶ (F.rightDerived 1).obj S.X₁ :=
  F.nativeInjectiveCokernelComparison S hS

/-- **The obstruction inclusion retains the original connecting map.**
For the same original short exact \(S\), composing with \(\pi_{Fg}\) gives
the native degree-zero-to-one connecting morphism \(FZ\to R^1F(X)\).

Source: derived here. -/
@[reassoc]
theorem rightDerivedOneObstructionInclusion_projection
    (S : ShortComplex C) (hS : S.ShortExact) :
    cokernel.π (F.map S.g) ≫ F.rightDerivedOneObstructionInclusion S hS =
      F.nativeRightDerivedZeroConnecting S hS :=
  F.nativeInjectiveCokernelComparison_projection S hS

/-- **The actual obstruction inclusion is monic.** This holds for every
original short exact sequence \(S\) under the native left-exact coefficient
hypotheses. The original middle object need not be injective.

Source: derived here. -/
instance rightDerivedOneObstructionInclusion_mono (S : ShortComplex C) (hS : S.ShortExact) :
    Mono (F.rightDerivedOneObstructionInclusion S hS) :=
  F.nativeInjectiveCokernelComparison_mono S hS

private theorem obstructionInclusion_comp_zero (S : ShortComplex C) (hS : S.ShortExact) :
    F.rightDerivedOneObstructionInclusion S hS ≫ (F.rightDerived 1).map S.f = 0 := by
  apply (cancel_epi (cokernel.π (F.map S.g))).mp
  rw [← Category.assoc, rightDerivedOneObstructionInclusion_projection,
    nativeRightDerivedZeroConnecting_comp_zero, comp_zero]

private def obstructionPair (S : ShortComplex C) (hS : S.ShortExact) : ShortComplex D :=
  ShortComplex.mk (F.rightDerivedOneObstructionInclusion S hS)
    ((F.rightDerived 1).map S.f) (obstructionInclusion_comp_zero F S hS)

private def nativePostPairMap (S : ShortComplex C) (hS : S.ShortExact) :
    F.nativeRightDerivedZeroConnectingLeftShortComplex S hS ⟶ obstructionPair F S hS where
  τ₁ := cokernel.π (F.map S.g)
  τ₂ := 𝟙 _
  τ₃ := 𝟙 _
  comm₁₂ := by
    rw [Category.comp_id]
    exact F.rightDerivedOneObstructionInclusion_projection S hS
  comm₂₃ := by simp

private theorem obstructionPair_exact (S : ShortComplex C) (hS : S.ShortExact) :
    (obstructionPair F S hS).Exact := by
  let φ := nativePostPairMap F S hS
  letI : Epi φ.τ₁ := inferInstanceAs (Epi (cokernel.π (F.map S.g)))
  letI : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 ((F.rightDerived 1).obj S.X₁)))
  letI : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 ((F.rightDerived 1).obj S.X₂)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp
    (F.nativeRightDerivedZeroConnecting_left_exact S hS)

private theorem obstructionInclusion_comp_image_zero
    (S : ShortComplex C) (hS : S.ShortExact) :
    F.rightDerivedOneObstructionInclusion S hS ≫
      factorThruImage ((F.rightDerived 1).map S.f) = 0 := by
  apply (cancel_mono (image.ι ((F.rightDerived 1).map S.f))).mp
  rw [Category.assoc, image.fac, obstructionInclusion_comp_zero, zero_comp]

/-- **The actual obstruction short complex.** For original short exact \(S\),
its maps are the native obstruction inclusion and the native image projection
of \(R^1F(f)\). Thus its three objects are
\(\operatorname{coker}(Fg),R^1F(X),\operatorname{im}(R^1F(f))\).

Source: derived here. -/
def rightDerivedOneObstructionSequence (S : ShortComplex C) (hS : S.ShortExact) :
    ShortComplex D :=
  ShortComplex.mk (F.rightDerivedOneObstructionInclusion S hS)
    (factorThruImage ((F.rightDerived 1).map S.f))
    (by exact obstructionInclusion_comp_image_zero F S hS)

/-- **The first-derived obstruction sequence is genuinely short exact.**
For every original short exact \(S\), native long-exactness earns exactness
of the obstruction inclusion followed by the image projection. The first
map is monic and the second is epic.

Source: derived here. -/
theorem rightDerivedOneObstructionSequence_shortExact
    (S : ShortComplex C) (hS : S.ShortExact) :
    (F.rightDerivedOneObstructionSequence S hS).ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · exact ShortComplex.exact_of_g_is_cokernel (obstructionPair_exact F S hS).isColimitImage
  · infer_instance
  · infer_instance

/-- **The obstruction is the actual kernel of the first-derived source map.**
For original short exact \(S\), the original monic obstruction pair is a
limiting kernel fork. It gives
\(\operatorname{coker}(Fg)\cong\ker(R^1F(f))\).

Source: derived here. -/
def rightDerivedOneObstructionKernelIso (S : ShortComplex C) (hS : S.ShortExact) :
    cokernel (F.map S.g) ≅ kernel ((F.rightDerived 1).map S.f) := by
  let T : ShortComplex D := ShortComplex.mk
    (F.rightDerivedOneObstructionInclusion S hS) ((F.rightDerived 1).map S.f)
    (by exact obstructionInclusion_comp_zero F S hS)
  have hE : T.Exact := by exact obstructionPair_exact F S hS
  exact hE.fIsKernel.conePointUniqueUpToIso
    (kernelIsKernel ((F.rightDerived 1).map S.f))

/-- **The kernel comparison preserves its original inclusion.** Its forward
map composes with \(\iota_{R^1F(f)}\) to the original obstruction inclusion
\(\operatorname{coker}(Fg)\to R^1F(X)\).

Source: derived here. -/
@[reassoc]
theorem rightDerivedOneObstructionKernelIso_ι (S : ShortComplex C) (hS : S.ShortExact) :
    (F.rightDerivedOneObstructionKernelIso S hS).hom ≫
        kernel.ι ((F.rightDerived 1).map S.f) =
      F.rightDerivedOneObstructionInclusion S hS :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- **The residual first-derived image is the actual obstruction quotient.**
For original short exact \(S\), the native image projection is the cokernel
of its original obstruction inclusion. Hence
\(\operatorname{coker}(\operatorname{obs})\cong\operatorname{im}(R^1F(f))\).

Source: derived here. -/
def rightDerivedOneObstructionQuotientIso (S : ShortComplex C) (hS : S.ShortExact) :
    cokernel (F.rightDerivedOneObstructionInclusion S hS) ≅
      image ((F.rightDerived 1).map S.f) := by
  let T : ShortComplex D := ShortComplex.mk
    (F.rightDerivedOneObstructionInclusion S hS) ((F.rightDerived 1).map S.f)
    (by exact obstructionInclusion_comp_zero F S hS)
  have hE : T.Exact := by exact obstructionPair_exact F S hS
  exact IsColimit.coconePointUniqueUpToIso
    (cokernelIsCokernel (F.rightDerivedOneObstructionInclusion S hS)) hE.isColimitImage

/-- **The actual obstruction quotient retains the first-derived image projection.**
For original short exact \(S\), its forward map sends the original cokernel
projection of the obstruction inclusion to \(q_{R^1F(f)}\).

Source: derived here. -/
@[reassoc]
theorem rightDerivedOneObstructionQuotientIso_projection
    (S : ShortComplex C) (hS : S.ShortExact) :
    cokernel.π (F.rightDerivedOneObstructionInclusion S hS) ≫
        (F.rightDerivedOneObstructionQuotientIso S hS).hom =
      factorThruImage ((F.rightDerived 1).map S.f) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

/-- **Original mapped epimorphisms have zero first-derived obstruction.**
For original short exact \(S\), if \(Fg\) is epic, the original obstruction
object is zero. Its actual kernel comparison therefore identifies
\(\ker(R^1F(f))\) with a zero object.

Source: derived here. -/
theorem rightDerivedOneObstruction_isZero_of_epi_map
    (S : ShortComplex C) (hS : S.ShortExact) [Epi (F.map S.g)] :
    IsZero (cokernel (F.map S.g)) := by
  exact Limits.isZero_cokernel_of_epi _

/-- **The first-derived source map detects the original mapped epimorphism.**
For every original short exact \(S\), the actual \(Fg\) is epic precisely
when \(R^1F(f)\) is monic. The original obstruction inclusion is the
intermediate kernel witness; no injective-middle hypothesis is needed.

Source: derived here. -/
theorem epi_map_iff_mono_rightDerivedOne (S : ShortComplex C) (hS : S.ShortExact) :
    Epi (F.map S.g) ↔ Mono ((F.rightDerived 1).map S.f) := by
  constructor
  · intro h
    letI := h
    have ha : F.rightDerivedOneObstructionInclusion S hS = 0 := by
      apply (cancel_epi (cokernel.π (F.map S.g))).mp
      rw [cokernel.π_of_epi, zero_comp, zero_comp]
    exact (obstructionPair_exact F S hS).mono_g ha
  · intro h
    letI := h
    have ha : F.rightDerivedOneObstructionInclusion S hS = 0 := by
      apply (cancel_mono ((F.rightDerived 1).map S.f)).mp
      rw [obstructionInclusion_comp_zero, zero_comp]
    have hp : cokernel.π (F.map S.g) = 0 := by
      apply (cancel_mono (F.rightDerivedOneObstructionInclusion S hS)).mp
      rw [ha, comp_zero, comp_zero]
    exact Abelian.epi_of_cokernel_π_eq_zero hp

end CategoryTheory.Functor
