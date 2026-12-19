/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormCompositionExactness
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Sharp outer short-exactness of the actual composition sequence

The positive connecting map simultaneously detects epicity of the induced
kernel map and monicity of the induced cokernel map. It therefore detects
short exactness of both outer rows. Monicity of the original second factor
or epicity of the original first factor is sufficient, without an assumed
connecting-map formula or desired short-exact sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uD vD

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- **The actual composite-kernel map is epic exactly when the obstruction is zero.**
Let \(C\) be abelian and \(f:X\to Y\), \(g:Y\to Z\) arbitrary.
For the actual induced kernel map \(k_{f,g}:\ker(fg)\to\ker g\),
\[\mathrm{Epi}(k_{f,g})\iff\iota_g;\pi_f=0.\]
The native exactness criterion is applied to the first actual obstruction row,
whose connecting map already has its earned positive formula.

Source: derived here.
-/
theorem normCompositeKernelMap_epi_iff_boundary_zero :
    Epi (normCompositeKernelMap f g) ↔ normCompositeBoundary f g = 0 :=
  (normCompositeFirstObstructionRow_exact f g).epi_f_iff

/-- **The actual composite-cokernel map is monic exactly when the obstruction is zero.**
For abelian \(C\) and arbitrary \(f:X\to Y\), \(g:Y\to Z\), let
\(c_{f,g}:\operatorname{coker}f\to\operatorname{coker}(fg)\) be the actual map.
Then
\[\mathrm{Mono}(c_{f,g})\iff\iota_g;\pi_f=0.\]
The second actual obstruction row is exact, so the native criterion supplies
both directions without assuming monicity of either original factor.

Source: derived here.
-/
theorem normCompositeCokernelMap_mono_iff_boundary_zero :
    Mono (normCompositeCokernelMap f g) ↔ normCompositeBoundary f g = 0 :=
  (normCompositeSecondObstructionRow_exact f g).mono_g_iff

/-- **The actual kernel outer row is short exact exactly at zero obstruction.**
Let \(C\) be abelian, \(f:X\to Y\), and \(g:Y\to Z\). Then
\[[0\to\ker f\to\ker(fg)\to\ker g\to0]\text{ is short exact}
 \iff\iota_g;\pi_f=0.\]
Exactness and initial monicity always hold. The native epicity criterion for
the last kernel map gives the remaining condition.

Source: derived here.
-/
theorem normCompositeKernelRow_shortExact_iff :
    (normCompositeKernelRow f g).ShortExact ↔ normCompositeBoundary f g = 0 := by
  constructor
  · intro h
    exact (normCompositeKernelMap_epi_iff_boundary_zero f g).mp h.epi_g
  · intro h
    exact ShortComplex.ShortExact.mk' (normCompositeKernelRow_exact f g)
      (normCompositeKernelInclusion_mono f g)
      ((normCompositeKernelMap_epi_iff_boundary_zero f g).mpr h)

/-- **The actual cokernel outer row is short exact exactly at zero obstruction.**
For abelian \(C\) and arbitrary \(f:X\to Y\), \(g:Y\to Z\),
\[[0\to\operatorname{coker}f\to\operatorname{coker}(fg)
 \to\operatorname{coker}g\to0]\text{ is short exact}
 \iff\iota_g;\pi_f=0.\]
The existing exactness and epic final projection reduce this to the sharp
native monicity criterion for the first cokernel map.

Source: derived here.
-/
theorem normCompositeCokernelRow_shortExact_iff :
    (normCompositeCokernelRow f g).ShortExact ↔ normCompositeBoundary f g = 0 := by
  constructor
  · intro h
    exact (normCompositeCokernelMap_mono_iff_boundary_zero f g).mp h.mono_f
  · intro h
    exact ShortComplex.ShortExact.mk' (normCompositeCokernelRow_exact f g)
      ((normCompositeCokernelMap_mono_iff_boundary_zero f g).mpr h)
      (normCompositeCokernelProjection_epi f g)

/-- **The two actual outer rows are short exact simultaneously.**
Let \(C\) be abelian and \(f:X\to Y\), \(g:Y\to Z\) arbitrary.
The actual kernel row is short exact if and only if the actual cokernel row is
short exact. Both assertions are equivalent to the same original coefficient
map \(\iota_g;\pi_f\) being zero.

Source: derived here.
-/
theorem normCompositeOuterRows_shortExact_iff :
    (normCompositeKernelRow f g).ShortExact ↔ (normCompositeCokernelRow f g).ShortExact := by
  rw [normCompositeKernelRow_shortExact_iff, normCompositeCokernelRow_shortExact_iff]

/-- **Monicity of the original second factor kills the actual connecting obstruction.**
For abelian \(C\), arbitrary \(f:X\to Y\), and monic \(g:Y\to Z\),
\[\iota_g;\pi_f=0.\]
The original kernel inclusion satisfies \(\iota_g;g=0\), so monic
cancellation gives \(\iota_g=0\). No connecting-map vanishing is a hypothesis.

Source: derived here.
-/
theorem normCompositeBoundary_zero_of_mono_second [Mono g] :
    normCompositeBoundary f g = 0 := by
  have hi : kernel.ι g = 0 := by
    apply (cancel_mono g).mp
    rw [kernel.condition, zero_comp]
  rw [normCompositeBoundary, hi, zero_comp]

/-- **Epicity of the original first factor kills the actual connecting obstruction.**
For abelian \(C\), epic \(f:X\to Y\), and arbitrary \(g:Y\to Z\),
\[\iota_g;\pi_f=0.\]
The original quotient projection satisfies \(f;\pi_f=0\), so epic
cancellation gives \(\pi_f=0\). No exactness of a coefficient functor is used.

Source: derived here.
-/
theorem normCompositeBoundary_zero_of_epi_first [Epi f] :
    normCompositeBoundary f g = 0 := by
  have hp : cokernel.π f = 0 := by
    apply (cancel_epi f).mp
    rw [cokernel.condition, comp_zero]
  rw [normCompositeBoundary, hp, comp_zero]

/-- **A monic original second factor gives both actual outer short-exact rows.**
Let \(C\) be abelian, \(f:X\to Y\) arbitrary, and \(g:Y\to Z\) monic.
The actual kernel row \([\ker f\to\ker(fg)\to\ker g]\) and actual
cokernel row \([\operatorname{coker}f\to\operatorname{coker}(fg)
\to\operatorname{coker}g]\) are both short exact. The original monicity
earns their common zero obstruction.

Source: derived here.
-/
theorem normCompositeOuterRows_shortExact_of_mono_second [Mono g] :
    (normCompositeKernelRow f g).ShortExact ∧ (normCompositeCokernelRow f g).ShortExact := by
  have h := normCompositeBoundary_zero_of_mono_second f g
  exact ⟨(normCompositeKernelRow_shortExact_iff f g).mpr h,
    (normCompositeCokernelRow_shortExact_iff f g).mpr h⟩

/-- **An epic original first factor gives both actual outer short-exact rows.**
For abelian \(C\), epic \(f:X\to Y\), and arbitrary \(g:Y\to Z\),
both actual outer rows \([\ker f\to\ker(fg)\to\ker g]\) and
\([\operatorname{coker}f\to\operatorname{coker}(fg)\to\operatorname{coker}g]\)
are short exact. Epicity of the original factor supplies the zero obstruction,
without assuming the resulting short-exact sequence.

Source: derived here.
-/
theorem normCompositeOuterRows_shortExact_of_epi_first [Epi f] :
    (normCompositeKernelRow f g).ShortExact ∧ (normCompositeCokernelRow f g).ShortExact := by
  have h := normCompositeBoundary_zero_of_epi_first f g
  exact ⟨(normCompositeKernelRow_shortExact_iff f g).mpr h,
    (normCompositeCokernelRow_shortExact_iff f g).mpr h⟩

section Functor

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- **One actual kernel preservation condition retains mapped kernel-row exactness.**
Let \(C,D\) be abelian, \(F:C\to D\) preserve zero morphisms, and
\(f:X\to Y\), \(g:Y\to Z\) arbitrary. Assume \(F\) preserves only the
limit of the actual parallel pair \((k_{f,g},0)\). Then
\[F[\ker f\to\ker(fg)\to\ker g]\text{ is exact}.\]
The original kernel row is exact with monic first map, so the existing native
individual-kernel preservation theorem applies. No global exactness is assumed.

Source: derived here.
-/
theorem normCompositeKernelRow_map_exact
    [PreservesLimit (parallelPair (normCompositeKernelMap f g) 0) F] :
    ((normCompositeKernelRow f g).map F).Exact :=
  (normCompositeKernelRow_exact f g).map_of_mono_of_preservesKernel F
    (normCompositeKernelInclusion_mono f g) inferInstance

/-- **One actual cokernel preservation condition retains mapped quotient-row exactness.**
For abelian \(C,D\), zero-preserving \(F:C\to D\), and arbitrary
\(f:X\to Y\), \(g:Y\to Z\), assume \(F\) preserves only the colimit
of the actual pair \((c_{f,g},0)\). Then
\[F[\operatorname{coker}f\to\operatorname{coker}(fg)
 \to\operatorname{coker}g]\text{ is exact}.\]
The original final projection is epic, so the native individual-cokernel
preservation theorem supplies exactness without an exact-functor premise.

Source: derived here.
-/
theorem normCompositeCokernelRow_map_exact
    [PreservesColimit (parallelPair (normCompositeCokernelMap f g) 0) F] :
    ((normCompositeCokernelRow f g).map F).Exact :=
  (normCompositeCokernelRow_exact f g).map_of_epi_of_preservesCokernel F
    (normCompositeCokernelProjection_epi f g) inferInstance

end Functor

end CategoryTheory.Abelian
