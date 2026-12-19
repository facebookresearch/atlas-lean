/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# A native monic comparison from an actual kernel quotient

For an actual epimorphism f : I ⟶ G and monomorphism g : I ⟶ Z, the
kernel quotient of f maps monically into the quotient of Z by kernel(f) followed
by g. The map and its monicity are constructed from native universal properties.

This supplies the graded-to-genuine-infinity contribution without assuming that
the surviving-class cokernel vanishes. No convergence definition is changed.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.Abelian

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual epi/kernel quotient map into the larger cokernel.

Let f : I ⟶ G be epic and g : I ⟶ Z be an actual map in an abelian category C.
Put κ = kernel.ι f and q = cokernel.π (κ ≫ g). This constructs
χ : G ⟶ cokernel (κ ≫ g) by factoring g ≫ q through the actual cokernel f of κ.
No quotient isomorphism, triangle sequence or monicity of χ is an input.

Hypotheses: the displayed actual epimorphism and map only.
Source: native kernelIsKernel and epiIsCokernelOfKernel.
-/
def kernelQuotientComparison {I G Z : C} (f : I ⟶ G) [Epi f] (g : I ⟶ Z) :
    G ⟶ cokernel (kernel.ι f ≫ g) := by
  let κ := kernel.ι f
  let s : KernelFork f := KernelFork.ofι κ (kernel.condition f)
  let hs : IsLimit s := kernelIsKernel f
  let hc := Abelian.epiIsCokernelOfKernel s hs
  exact hc.desc (CokernelCofork.ofπ (g ≫ cokernel.π (κ ≫ g)) (by
    rw [← Category.assoc, cokernel.condition]))

/-- The constructed comparison factors the original map exactly.

For C,I,G,Z,f,g,κ,q,χ as above, the typed identity is
f ≫ χ = g ≫ q : I ⟶ cokernel (κ ≫ g). This is the original cokernel equation.

Hypotheses: actual Epi f, without any expected comparison property.
Source: IsColimit.fac for the native epi/kernel cofork.
-/
theorem kernelQuotientComparison_fac {I G Z : C}
    (f : I ⟶ G) [Epi f] (g : I ⟶ Z) :
    f ≫ kernelQuotientComparison f g = g ≫ cokernel.π (kernel.ι f ≫ g) := by
  let s : KernelFork f := KernelFork.ofι (kernel.ι f) (kernel.condition f)
  let hs : IsLimit s := kernelIsKernel f
  let hc := Abelian.epiIsCokernelOfKernel s hs
  change f ≫ hc.desc (CokernelCofork.ofπ
    (g ≫ cokernel.π (kernel.ι f ≫ g)) (by
      rw [← Category.assoc, cokernel.condition])) =
    g ≫ cokernel.π (kernel.ι f ≫ g)
  exact hc.fac (CokernelCofork.ofπ (g ≫ cokernel.π (kernel.ι f ≫ g)) (by
    rw [← Category.assoc, cokernel.condition])) WalkingParallelPair.one

private theorem comparison_zero_test {I G Z T : C}
    (f : I ⟶ G) [Epi f] (g : I ⟶ Z) [Mono g] (d : T ⟶ G)
    (hd : d ≫ kernelQuotientComparison f g = 0) : d = 0 := by
  let κ := kernel.ι f
  let q := cokernel.π (κ ≫ g)
  let χ := kernelQuotientComparison f g
  let a := pullback.fst f d
  let b := pullback.snd f d
  letI : Epi b := by
    dsimp [b]
    infer_instance
  have h0 : (a ≫ g) ≫ q = 0 := by
    calc
      (a ≫ g) ≫ q = a ≫ (g ≫ q) := Category.assoc _ _ _
      _ = a ≫ (f ≫ χ) := congrArg (fun t => a ≫ t) (kernelQuotientComparison_fac f g).symm
      _ = (a ≫ f) ≫ χ := (Category.assoc _ _ _).symm
      _ = (b ≫ d) ≫ χ := congrArg (fun t => t ≫ χ) (pullback.condition (f := f) (g := d))
      _ = b ≫ (d ≫ χ) := Category.assoc _ _ _
      _ = 0 := by rw [hd, comp_zero]
  letI : Mono (κ ≫ g) := inferInstance
  let s : CokernelCofork (κ ≫ g) := CokernelCofork.ofπ q (cokernel.condition (κ ≫ g))
  let hs : IsColimit s := cokernelIsCokernel (κ ≫ g)
  let hn := Abelian.monoIsKernelOfCokernel s hs
  let t : KernelFork q := KernelFork.ofι (a ≫ g) h0
  let l := hn.lift t
  have hl : l ≫ (κ ≫ g) = a ≫ g := hn.fac t WalkingParallelPair.zero
  have hk : l ≫ κ = a := by
    apply (cancel_mono g).mp
    exact (Category.assoc l κ g).trans hl
  have ha : a ≫ f = 0 := by
    calc
      a ≫ f = (l ≫ κ) ≫ f := congrArg (fun t => t ≫ f) hk.symm
      _ = l ≫ (κ ≫ f) := Category.assoc _ _ _
      _ = 0 := by rw [kernel.condition, comp_zero]
  apply (cancel_epi b).mp
  rw [comp_zero]
  exact (pullback.condition (f := f) (g := d)).symm.trans ha

/-- The comparison is genuinely monic when the original inclusion is monic.

For an actual Epi f : I ⟶ G and Mono g : I ⟶ Z in the stated category C,
the constructed χ : G ⟶ cokernel (kernel.ι f ≫ g) satisfies Mono χ.
A test map annihilated by χ is pulled back along f, factored through the actual
normal mono kernel.ι f ≫ g, and canceled through g and the pullback epimorphism.

Hypotheses: actual Epi f and Mono g; no monicity or errorzero of χ is assumed.
Source: native monoIsKernelOfCokernel and categorical pullback/cancellation.
-/
theorem kernelQuotientComparison_mono {I G Z : C}
    (f : I ⟶ G) [Epi f] (g : I ⟶ Z) [Mono g] :
    Mono (kernelQuotientComparison f g) := by
  refine ⟨?_⟩
  intro T u v huv
  have h0 : (u - v) ≫ kernelQuotientComparison f g = 0 := by
    rw [Preadditive.sub_comp, huv, sub_self]
  have hz : u - v = 0 := comparison_zero_test f g (u - v) h0
  exact sub_eq_zero.mp hz


/-- The actual cokernel-error projection for the constructed comparison.
For maps f : I ⟶ G and g : I ⟶ Z in an abelian category, put κ=kernel.ι f.
This constructs v : cokernel(κ≫g) ⟶ cokernel g from the original cokernel projections.
Source: native cokernel.desc and the actual zero composite through g. -/
def kernelQuotientErrorProjection {I G Z : C} (f : I ⟶ G) (g : I ⟶ Z) :
    cokernel (kernel.ι f ≫ g) ⟶ cokernel g :=
  cokernel.desc (kernel.ι f ≫ g) (cokernel.π g) (by
    rw [Category.assoc, cokernel.condition, comp_zero])

/-- The error projection has the original cokernel characteristic.
For f,g,κ,v as above, cokernel.π(κ≫g) ≫ v = cokernel.π g as a map Z ⟶ cokernel g.
Source: native cokernel.π_desc. -/
theorem kernelQuotientErrorProjection_fac {I G Z : C} (f : I ⟶ G) (g : I ⟶ Z) :
    cokernel.π (kernel.ι f ≫ g) ≫ kernelQuotientErrorProjection f g = cokernel.π g := by
  exact cokernel.π_desc _ _ _

/-- The constructed comparison is killed by the actual error projection.
For actual Epi f and any g, the typed result is χ ≫ v = 0 : G ⟶ cokernel g.
Source: the two original projection equations and cancellation through f. -/
theorem kernelQuotientComparison_comp_error {I G Z : C}
    (f : I ⟶ G) [Epi f] (g : I ⟶ Z) :
    kernelQuotientComparison f g ≫ kernelQuotientErrorProjection f g = 0 := by
  let χ := kernelQuotientComparison f g
  let v := kernelQuotientErrorProjection f g
  apply (cancel_epi f).mp
  calc
    f ≫ (χ ≫ v) = (f ≫ χ) ≫ v := (Category.assoc _ _ _).symm
    _ = (g ≫ cokernel.π (kernel.ι f ≫ g)) ≫ v :=
      congrArg (fun t => t ≫ v) (kernelQuotientComparison_fac f g)
    _ = g ≫ (cokernel.π (kernel.ι f ≫ g) ≫ v) := Category.assoc _ _ _
    _ = g ≫ cokernel.π g := by rw [kernelQuotientErrorProjection_fac]
    _ = 0 := cokernel.condition g
    _ = f ≫ 0 := (comp_zero _).symm

/-- The actual error projection satisfies the unique cokernel factorization property.
For actual Epi f, any g and any t : cokernel(κ≫g) ⟶ W with χ≫t=0, there is
a unique d : cokernel g ⟶ W with v≫d=t. Its actual value is the native cokernel
desc of cokernel.π(κ≫g)≫t. No error object or quotient isomorphism is an input.
Source: the original comparison characteristic and both native cokernel universal properties. -/
theorem kernelQuotientErrorProjection_universal {I G Z W : C}
    (f : I ⟶ G) [Epi f] (g : I ⟶ Z)
    (t : cokernel (kernel.ι f ≫ g) ⟶ W)
    (ht : kernelQuotientComparison f g ≫ t = 0) :
    ∃! d : cokernel g ⟶ W, kernelQuotientErrorProjection f g ≫ d = t := by
  let κ := kernel.ι f
  let q := cokernel.π (κ ≫ g)
  let χ := kernelQuotientComparison f g
  let v := kernelQuotientErrorProjection f g
  have hk : g ≫ (q ≫ t) = 0 := by
    calc
      g ≫ (q ≫ t) = (g ≫ q) ≫ t := (Category.assoc _ _ _).symm
      _ = (f ≫ χ) ≫ t :=
        congrArg (fun a => a ≫ t) (kernelQuotientComparison_fac f g).symm
      _ = f ≫ (χ ≫ t) := Category.assoc _ _ _
      _ = 0 := by rw [ht, comp_zero]
  let d := cokernel.desc g (q ≫ t) hk
  refine ⟨d, ?_, ?_⟩
  · apply (cancel_epi q).mp
    calc
      q ≫ (v ≫ d) = (q ≫ v) ≫ d := (Category.assoc _ _ _).symm
      _ = cokernel.π g ≫ d :=
        congrArg (fun a => a ≫ d) (kernelQuotientErrorProjection_fac f g)
      _ = q ≫ t := cokernel.π_desc g (q ≫ t) hk
  · intro e he
    apply (cancel_epi (cokernel.π g)).mp
    calc
      cokernel.π g ≫ e = (q ≫ v) ≫ e :=
        congrArg (fun a => a ≫ e) (kernelQuotientErrorProjection_fac f g).symm
      _ = q ≫ (v ≫ e) := Category.assoc _ _ _
      _ = q ≫ t := congrArg (fun a => q ≫ a) he
      _ = cokernel.π g ≫ d := (cokernel.π_desc g (q ≫ t) hk).symm

/-- The comparison is epic exactly when the original full-image map is epic.
For actual Epi f and any g in the stated abelian category, Epi χ ↔ Epi g.
This criterion exposes the missing compatibility-lift condition; it does not assume it.
Together with the proved monicity for Mono g, it identifies the exact isomorphism obstruction.
Source: the actual cokernel-error projection and native cokernel cancellation. -/
theorem kernelQuotientComparison_epi_iff {I G Z : C}
    (f : I ⟶ G) [Epi f] (g : I ⟶ Z) :
    Epi (kernelQuotientComparison f g) ↔ Epi g := by
  let χ := kernelQuotientComparison f g
  let v := kernelQuotientErrorProjection f g
  constructor
  · intro hχ
    letI : Epi χ := hχ
    have hv : v = 0 := by
      apply (cancel_epi χ).mp
      rw [kernelQuotientComparison_comp_error, comp_zero]
    have hq : cokernel.π g = 0 := by
      rw [← kernelQuotientErrorProjection_fac f g, hv, comp_zero]
    refine ⟨?_⟩
    intro W u v huv
    have h0 : g ≫ (u - v) = 0 := by
      rw [Preadditive.comp_sub, huv, sub_self]
    have hz : u - v = 0 := by
      calc
        u - v = cokernel.π g ≫ cokernel.desc g (u - v) h0 :=
          (cokernel.π_desc g (u - v) h0).symm
        _ = 0 := by rw [hq, zero_comp]
    exact sub_eq_zero.mp hz
  · intro hg
    letI : Epi g := hg
    refine ⟨?_⟩
    intro W u v huv
    apply (cancel_epi (cokernel.π (kernel.ι f ≫ g))).mp
    apply (cancel_epi g).mp
    calc
      g ≫ (cokernel.π (kernel.ι f ≫ g) ≫ u) =
          (g ≫ cokernel.π (kernel.ι f ≫ g)) ≫ u := (Category.assoc _ _ _).symm
      _ = (f ≫ χ) ≫ u :=
        congrArg (fun a => a ≫ u) (kernelQuotientComparison_fac f g).symm
      _ = f ≫ (χ ≫ u) := Category.assoc _ _ _
      _ = f ≫ (χ ≫ v) := congrArg (fun a => f ≫ a) huv
      _ = (f ≫ χ) ≫ v := (Category.assoc _ _ _).symm
      _ = (g ≫ cokernel.π (kernel.ι f ≫ g)) ≫ v :=
        congrArg (fun a => a ≫ v) (kernelQuotientComparison_fac f g)
      _ = g ≫ (cokernel.π (kernel.ι f ≫ g) ≫ v) := Category.assoc _ _ _


/-- The exact isomorphism condition is epimorphy of the original full-image inclusion.
For actual Epi f : I ⟶ G and Mono g : I ⟶ Z in an abelian category,
IsIso(kernelQuotientComparison f g) ↔ Epi g. The map χ and its monicity were
constructed; this criterion exposes, rather than assumes, the missing lifting condition.
Source: the proved Epi comparison criterion and native abelian balancedness. -/
theorem kernelQuotientComparison_isIso_iff {I G Z : C}
    (f : I ⟶ G) [Epi f] (g : I ⟶ Z) [Mono g] :
    IsIso (kernelQuotientComparison f g) ↔ Epi g := by
  constructor
  · intro h
    letI : IsIso (kernelQuotientComparison f g) := h
    exact (kernelQuotientComparison_epi_iff f g).mp inferInstance
  · intro h
    letI : Epi (kernelQuotientComparison f g) :=
      (kernelQuotientComparison_epi_iff f g).mpr h
    letI : Mono (kernelQuotientComparison f g) := kernelQuotientComparison_mono f g
    infer_instance


/-- The proved unique factorization is the actual native cokernel model.
For actual Epi f : I ⟶ G and any g : I ⟶ Z in an abelian category, the error
projection v is a cokernel of the constructed χ. The descent is chosen from the
already-proved unique factorization; no universal-property conclusion is assumed.
Source: native CokernelCofork.IsColimit.ofπ and the explicit factorization theorem. -/
noncomputable def kernelQuotientErrorProjectionIsCokernel {I G Z : C}
    (f : I ⟶ G) [Epi f] (g : I ⟶ Z) :
    IsColimit (CokernelCofork.ofπ (kernelQuotientErrorProjection f g)
      (kernelQuotientComparison_comp_error f g)) := by
  refine CokernelCofork.IsColimit.ofπ (f := kernelQuotientComparison f g)
    (kernelQuotientErrorProjection f g) (kernelQuotientComparison_comp_error f g)
    (fun {W} t ht => (kernelQuotientErrorProjection_universal f g t ht).choose) ?_ ?_
  · intro W t ht
    exact (kernelQuotientErrorProjection_universal f g t ht).choose_spec.1
  · intro W t ht m hm
    exact (kernelQuotientErrorProjection_universal f g t ht).choose_spec.2 m hm

/-- The actual cokernel of the comparison is exactly the original full-image error.
For actual Epi f and any g in the stated category, this constructs
cokernel(kernelQuotientComparison f g) ≅ cokernel g. The isomorphism is obtained
from the two native cokernel universal properties, not supplied as a model hypothesis.
Source: cokernelIsCokernel and the constructed error-projection cokernel. -/
noncomputable def kernelQuotientComparisonCokernelIso {I G Z : C}
    (f : I ⟶ G) [Epi f] (g : I ⟶ Z) :
    cokernel (kernelQuotientComparison f g) ≅ cokernel g :=
  (cokernelIsCokernel (kernelQuotientComparison f g)).coconePointUniqueUpToIso
    (kernelQuotientErrorProjectionIsCokernel f g)

/-- The canonical error-object isomorphism preserves the original quotient projection.
With f,g,χ,v as above, the typed identity is cokernel.π χ ≫ e.hom = v,
where e is the constructed isomorphism from cokernel χ to cokernel g.
Source: IsColimit.fac for the actual error-projection cofork. -/
theorem kernelQuotientComparisonCokernelIso_hom {I G Z : C}
    (f : I ⟶ G) [Epi f] (g : I ⟶ Z) :
    cokernel.π (kernelQuotientComparison f g) ≫
        (kernelQuotientComparisonCokernelIso f g).hom = kernelQuotientErrorProjection f g := by
  change cokernel.π (kernelQuotientComparison f g) ≫
    (cokernelIsCokernel (kernelQuotientComparison f g)).desc
      (CokernelCofork.ofπ (kernelQuotientErrorProjection f g)
        (kernelQuotientComparison_comp_error f g)) = kernelQuotientErrorProjection f g
  exact (cokernelIsCokernel (kernelQuotientComparison f g)).fac
    (CokernelCofork.ofπ (kernelQuotientErrorProjection f g)
      (kernelQuotientComparison_comp_error f g)) WalkingParallelPair.one

end CategoryTheory.Abelian
