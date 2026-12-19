/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalFiniteCyclicCoefficientFailureCriteria

/-!
# Original cyclic coefficient zero defects retain their native objects

The actual coefficient kernel and cokernel comparisons are the existing native
maps of the original cyclic square. They reflect zero defect objects in each
degree. An actual zero original representation map also induces a zero cyclic
complex and zero group-cohomology coefficient map, without an exactness premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory CategoryTheory.Limits

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

/-- **Original cyclic coefficient kernels are zero exactly at the actual cyclic model.**
Fix \(k,G,A,B,a,g,h_G,n\), with actual \(a:A\to B\) and original cyclic
generator \(g\). For the actual coefficient maps \(c_n=H^n(a)\) and
\(d_n=H^n(\operatorname{Cyc}(a,g))\),
\[\ker(c_n)\text{ is zero}\ \Longleftrightarrow\ \ker(d_n)\text{ is zero}.\]
The two kernels are the original native categorical kernels, not assumed models.

Source: derived here.
-/
theorem originalFiniteCyclicCoefficientKernel_isZero_iff {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ) :
    IsZero (kernel (groupCohomology.map (MonoidHom.id G) a n)) ↔
      IsZero (kernel (HomologicalComplex.homologyMap
        (originalFiniteCyclicCoefficientComplexMap a g) n)) :=
  (originalFiniteCyclicCoefficientKernelIso a g hg n).isZero_iff

/-- **Original cyclic coefficient cokernels are zero exactly at the actual cyclic model.**
For the same original \(c_n,d_n\),
\[\operatorname{coker}(c_n)\text{ is zero}\ \Longleftrightarrow
  \operatorname{coker}(d_n)\text{ is zero}.\]
The actual coefficient and cyclic-complex maps remain unchanged in every degree.

Source: derived here.
-/
theorem originalFiniteCyclicCoefficientCokernel_isZero_iff {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ) :
    IsZero (cokernel (groupCohomology.map (MonoidHom.id G) a n)) ↔
      IsZero (cokernel (HomologicalComplex.homologyMap
        (originalFiniteCyclicCoefficientComplexMap a g) n)) :=
  (originalFiniteCyclicCoefficientCokernelIso a g hg n).isZero_iff

/-- **An actual zero original representation map gives a zero cyclic coefficient complex.**
For original \(k,G,A,B,g\), the actual zero coefficient map has
\[\operatorname{Cyc}(0,g)=0.\]
Every component is the original zero linear map; no assignment-additivity
instance is assumed.

Source: derived here.
-/
theorem originalFiniteCyclicCoefficientComplexMap_zero (A B : Rep k G) (g : G) :
    originalFiniteCyclicCoefficientComplexMap (0 : A ⟶ B) g = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- **An actual zero original representation coefficient gives zero native cohomology.**
With original \(k,G,A,B,g,h_G,n\) and actual \(a:A\to B\), if \(a=0\), then
\[H^n(a)=0.\]
This follows through the actual cyclic coefficient complex and its native
cohomology comparison; no derived zero-map conclusion is a premise.

Source: derived here.
-/
theorem originalFiniteCyclicCohomology_coefficient_zero_of_original_zero {A B : Rep k G}
    (a : A ⟶ B) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ)
    (ha : a = 0) : groupCohomology.map (MonoidHom.id G) a n = 0 := by
  apply originalFiniteCyclicCohomology_zero_of_cyclic_homology_zero a g hg n
  rw [ha, originalFiniteCyclicCoefficientComplexMap_zero]
  exact HomologicalComplex.homologyMap_zero n

end MathlibExt.OriginalFiniteCyclicCoefficients
