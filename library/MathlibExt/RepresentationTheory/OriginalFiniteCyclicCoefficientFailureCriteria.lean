/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalFiniteCyclicCohomologyCoefficientComparison
public import MathlibExt.RepresentationTheory.OriginalFiniteCyclicTrivialActionArithmetic

/-!
# Original cyclic coefficient failures are detected through the actual native comparison

The actual native cyclic cohomology comparison is an isomorphism. Its coefficient
square therefore compares the kernel and cokernel of the actual native group
cohomology map with the kernel and cokernel of the original cyclic homology map.
This concerns the original maps after cohomology, without an exactness assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory CategoryTheory.Limits

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

/-- **The original cyclic comparison retains the actual coefficient kernel.**
Fix \(k,G,A,B,a,g,h_G,n\), with actual \(a:A\to B\) and original cyclic
generator \(g\). Let \(c_n=H^n(a)\) and
\(d_n=H^n(\operatorname{Cyc}(a,g))\). The actual native comparison gives
\[\ker(c_n)\simeq\ker(d_n).\]
The forward morphism is the existing native kernel map of the earned coefficient square.

Source: derived here.
-/
def originalFiniteCyclicCoefficientKernelIso {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ) :
    kernel (groupCohomology.map (MonoidHom.id G) a n) ≅
      kernel (HomologicalComplex.homologyMap (originalFiniteCyclicCoefficientComplexMap a g) n) :=
  kernel.mapIso _ _ (originalFiniteCyclicComplexCohomologyIso A g hg n)
    (originalFiniteCyclicComplexCohomologyIso B g hg n)
    (originalFiniteCyclicComplexCohomology_coefficient_square a g hg n)

/-- **The original cyclic comparison retains the actual coefficient cokernel.**
For \(k,G,A,B,a,g,h_G,n,c_n,d_n\) above,
\[\operatorname{coker}(c_n)\simeq\operatorname{coker}(d_n).\]
The native cokernel map uses the actual original coefficient square and its
computed chart isomorphisms; no desired quotient isomorphism is a hypothesis.

Source: derived here.
-/
def originalFiniteCyclicCoefficientCokernelIso {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ) :
    cokernel (groupCohomology.map (MonoidHom.id G) a n) ≅
      cokernel (HomologicalComplex.homologyMap (originalFiniteCyclicCoefficientComplexMap a g) n) :=
  cokernel.mapIso _ _ (originalFiniteCyclicComplexCohomologyIso A g hg n)
    (originalFiniteCyclicComplexCohomologyIso B g hg n)
    (originalFiniteCyclicComplexCohomology_coefficient_square a g hg n)

/-- **Original cyclic coefficient monicity is detected on the actual cyclic homology map.**
With the same original maps, the native comparison gives
\[c_n\text{ is monic}\ \Longleftrightarrow\ d_n\text{ is monic}.\]
This does not assert that an original monomorphism stays monic after cohomology.

Source: derived here.
-/
theorem originalFiniteCyclicCoefficient_mono_iff {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ) :
    Mono (groupCohomology.map (MonoidHom.id G) a n) ↔
      Mono (HomologicalComplex.homologyMap (originalFiniteCyclicCoefficientComplexMap a g) n) := by
  let p := originalFiniteCyclicComplexCohomologyIso A g hg n
  let q := originalFiniteCyclicComplexCohomologyIso B g hg n
  let c := groupCohomology.map (MonoidHom.id G) a n
  let d := HomologicalComplex.homologyMap (originalFiniteCyclicCoefficientComplexMap a g) n
  have h : c ≫ q.hom = p.hom ≫ d :=
    originalFiniteCyclicComplexCohomology_coefficient_square a g hg n
  change Mono c ↔ Mono d
  calc
    Mono c ↔ Mono (c ≫ q.hom) := (mono_comp_iff_of_mono c q.hom).symm
    _ ↔ Mono (p.hom ≫ d) := by rw [h]
    _ ↔ Mono d := mono_comp_iff_of_isIso p.hom d

/-- **Original cyclic coefficient epicity is detected on the actual cyclic homology map.**
For the original \(c_n,d_n\) above,
\[c_n\text{ is epic}\ \Longleftrightarrow\ d_n\text{ is epic}.\]
The statement retains the actual native coefficient maps and original generator,
without any surjectivity or exactness conclusion imposed as a premise.

Source: derived here.
-/
theorem originalFiniteCyclicCoefficient_epi_iff {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ) :
    Epi (groupCohomology.map (MonoidHom.id G) a n) ↔
      Epi (HomologicalComplex.homologyMap (originalFiniteCyclicCoefficientComplexMap a g) n) := by
  let p := originalFiniteCyclicComplexCohomologyIso A g hg n
  let q := originalFiniteCyclicComplexCohomologyIso B g hg n
  let c := groupCohomology.map (MonoidHom.id G) a n
  let d := HomologicalComplex.homologyMap (originalFiniteCyclicCoefficientComplexMap a g) n
  have h : c ≫ q.hom = p.hom ≫ d :=
    originalFiniteCyclicComplexCohomology_coefficient_square a g hg n
  change Epi c ↔ Epi d
  calc
    Epi c ↔ Epi (c ≫ q.hom) := (epi_comp_iff_of_isIso c q.hom).symm
    _ ↔ Epi (p.hom ≫ d) := by rw [h]
    _ ↔ Epi d := epi_comp_iff_of_epi p.hom d

end MathlibExt.OriginalFiniteCyclicCoefficients
