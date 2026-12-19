/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormFactorizationNativeRows

/-!
# Canonical maps of the composition obstruction sequence

The four endpoint maps are the existing native kernel and cokernel maps
for the two original factor squares. The middle obstruction is the actual
composite \(\ker g\to Y\to\operatorname{coker}f\).
Their zero composites and the first mono/last epi properties require no
monicity or epicity assumption on either factor. Exactness is supplied
by the native block-factor snake input and its constructed charts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z : C}

/-- **The native inclusion into a composite kernel.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\), the original
identity-source factor square defines
\(i_{f,g}:\ker f\to\ker(f;g)\) with \(i_{f,g};\iota_{f;g}=\iota_f\).
This is the native kernel map, not a new kernel construction.

Source: derived here.
-/
abbrev normCompositeKernelInclusion (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernel f ⟶ kernel (f ≫ g) := kernel.map f (f ≫ g) (𝟙 X) g (by simp)

/-- **The native factor map between actual kernels.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), the original second-factor
square defines \(k_{f,g}:\ker(f;g)\to\ker g\), with
\(k_{f,g};\iota_g=\iota_{f;g};f\). No injectivity of \(f\) is required.

Source: derived here.
-/
abbrev normCompositeKernelMap (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernel (f ≫ g) ⟶ kernel g := kernel.map (f ≫ g) g f (𝟙 Z) (by simp)

/-- **The actual positive composition obstruction.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), the map
\(\partial_{f,g}:\ker g\to\operatorname{coker}f\) is
\(\iota_g;\pi_f\). It sends a kernel representative of \(g\) to its original
quotient class modulo \(f\), with no chosen lift or desired connecting law as input.

Source: derived here.
-/
def normCompositeBoundary (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernel g ⟶ cokernel f := kernel.ι g ≫ cokernel.π f

/-- **The native factor map between actual cokernels.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), the original first-factor
square defines \(c_{f,g}:\operatorname{coker}f\to\operatorname{coker}(f;g)\),
with \(\pi_f;c_{f,g}=g;\pi_{f;g}\).

Source: derived here.
-/
abbrev normCompositeCokernelMap (f : X ⟶ Y) (g : Y ⟶ Z) :
    cokernel f ⟶ cokernel (f ≫ g) := cokernel.map f (f ≫ g) (𝟙 X) g (by simp)

/-- **The native projection from a composite cokernel.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), the original second-factor
square defines \(p_{f,g}:\operatorname{coker}(f;g)\to\operatorname{coker}g\),
with \(\pi_{f;g};p_{f,g}=\pi_g\).

Source: derived here.
-/
abbrev normCompositeCokernelProjection (f : X ⟶ Y) (g : Y ⟶ Z) :
    cokernel (f ≫ g) ⟶ cokernel g := cokernel.map (f ≫ g) g f (𝟙 Z) (by simp)

/-- **The first native kernel map retains its inclusion.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\),
\(i_{f,g};\iota_{f;g}=\iota_f\).

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem normCompositeKernelInclusion_inclusion (f : X ⟶ Y) (g : Y ⟶ Z) :
    normCompositeKernelInclusion f g ≫ kernel.ι (f ≫ g) = kernel.ι f := by
  simp only [normCompositeKernelInclusion, kernel.map, kernel.lift_ι, Category.comp_id]

/-- **The second native kernel map retains its factor.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\),
\(k_{f,g};\iota_g=\iota_{f;g};f\).

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem normCompositeKernelMap_inclusion (f : X ⟶ Y) (g : Y ⟶ Z) :
    normCompositeKernelMap f g ≫ kernel.ι g = kernel.ι (f ≫ g) ≫ f := by
  simp only [normCompositeKernelMap, kernel.map, kernel.lift_ι]

/-- **The first native cokernel map retains its factor.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\),
\(\pi_f;c_{f,g}=g;\pi_{f;g}\).

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem normCompositeCokernelMap_projection (f : X ⟶ Y) (g : Y ⟶ Z) :
    cokernel.π f ≫ normCompositeCokernelMap f g = g ≫ cokernel.π (f ≫ g) := by
  simp only [normCompositeCokernelMap, cokernel.map, cokernel.π_desc]

/-- **The final native projection retains the original quotient.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\),
\(\pi_{f;g};p_{f,g}=\pi_g\).

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem normCompositeCokernelProjection_projection (f : X ⟶ Y) (g : Y ⟶ Z) :
    cokernel.π (f ≫ g) ≫ normCompositeCokernelProjection f g = cokernel.π g := by
  simp only [normCompositeCokernelProjection, cokernel.map, cokernel.π_desc, Category.id_comp]

/-- **The two original kernel maps have zero composite.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\),
\(i_{f,g};k_{f,g}=0\), by the original kernel condition for \(f\).

Source: derived here.
-/
theorem normCompositeKernel_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    normCompositeKernelInclusion f g ≫ normCompositeKernelMap f g = 0 := by
  apply (cancel_mono (kernel.ι g)).1
  rw [Category.assoc, normCompositeKernelMap_inclusion, ← Category.assoc,
    normCompositeKernelInclusion_inclusion, kernel.condition, zero_comp]

/-- **The original composite-kernel map is killed by its quotient obstruction.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\),
\(k_{f,g};\partial_{f,g}=0\), using the original cokernel condition for \(f\).

Source: derived here.
-/
theorem normCompositeKernel_boundary (f : X ⟶ Y) (g : Y ⟶ Z) :
    normCompositeKernelMap f g ≫ normCompositeBoundary f g = 0 := by
  rw [normCompositeBoundary, ← Category.assoc, normCompositeKernelMap_inclusion,
    Category.assoc, cokernel.condition, comp_zero]

/-- **The original quotient obstruction is killed by the cokernel factor map.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\),
\(\partial_{f,g};c_{f,g}=0\), using the original kernel condition for \(g\).

Source: derived here.
-/
theorem normCompositeBoundary_cokernel (f : X ⟶ Y) (g : Y ⟶ Z) :
    normCompositeBoundary f g ≫ normCompositeCokernelMap f g = 0 := by
  rw [normCompositeBoundary, Category.assoc, normCompositeCokernelMap_projection,
    ← Category.assoc, kernel.condition, zero_comp]

/-- **The two original cokernel maps have zero composite.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\),
\(c_{f,g};p_{f,g}=0\), by the original cokernel condition for \(g\).

Source: derived here.
-/
theorem normCompositeCokernel_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    normCompositeCokernelMap f g ≫ normCompositeCokernelProjection f g = 0 := by
  apply (cancel_epi (cokernel.π f)).1
  rw [← Category.assoc, normCompositeCokernelMap_projection, Category.assoc,
    normCompositeCokernelProjection_projection, cokernel.condition, comp_zero]

/-- **The actual composite-kernel inclusion is always monic.**
For abelian \(C\) and arbitrary \(f:X\to Y\), \(g:Y\to Z\),
\(i_{f,g}:\ker f\to\ker(f;g)\) is monic because its composite with
the native composite-kernel inclusion is \(\iota_f\).

Source: derived here.
-/
theorem normCompositeKernelInclusion_mono (f : X ⟶ Y) (g : Y ⟶ Z) :
    Mono (normCompositeKernelInclusion f g) := by
  refine ⟨fun {W} a b hab => ?_⟩
  apply (cancel_mono (kernel.ι f)).mp
  have h := congrArg (fun m => m ≫ kernel.ι (f ≫ g)) hab
  simpa only [Category.assoc, normCompositeKernelInclusion_inclusion] using h

/-- **The actual composite-cokernel projection is always epic.**
For abelian \(C\) and arbitrary \(f:X\to Y\), \(g:Y\to Z\),
\(p_{f,g}:\operatorname{coker}(f;g)\to\operatorname{coker}g\) is epic because
its composite with \(\pi_{f;g}\) is the native epic projection \(\pi_g\).

Source: derived here.
-/
theorem normCompositeCokernelProjection_epi (f : X ⟶ Y) (g : Y ⟶ Z) :
    Epi (normCompositeCokernelProjection f g) := by
  refine ⟨fun {W} a b hab => ?_⟩
  apply (cancel_epi (cokernel.π g)).mp
  have h := congrArg (fun m => cokernel.π (f ≫ g) ≫ m) hab
  simpa only [← Category.assoc, normCompositeCokernelProjection_projection] using h

end CategoryTheory.Abelian
