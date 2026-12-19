/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Kernel quotient comparison

Let f : I ⟶ G be an epimorphism and g : I ⟶ Z a morphism in an abelian
category. The kernel inclusion of f followed by g defines a quotient of Z
and a comparison from G. Its projection to cokernel g is a cokernel of
the comparison. When g is monic, the comparison is monic; the comparison
is epic if and only if g is epic.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.Abelian

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let C be abelian, f : I ⟶ G epic, and g : I ⟶ Z.
Put κ = kernel.ι f and q = cokernel.π (κ ≫ g).
The comparison χ : G ⟶ cokernel (κ ≫ g) is the factor of g ≫ q through f.
-/
def kernelQuotientComparison {I G Z : C} (f : I ⟶ G) [Epi f] (g : I ⟶ Z) :
    G ⟶ cokernel (kernel.ι f ≫ g) := by
  let κ := kernel.ι f
  let s : KernelFork f := KernelFork.ofι κ (kernel.condition f)
  let hs : IsLimit s := kernelIsKernel f
  let hc := Abelian.epiIsCokernelOfKernel s hs
  exact hc.desc (CokernelCofork.ofπ (g ≫ cokernel.π (κ ≫ g)) (by
    change kernel.ι f ≫ (g ≫ cokernel.π (kernel.ι f ≫ g)) = 0
    exact (Category.assoc _ _ _).symm.trans (cokernel.condition (kernel.ι f ≫ g))))

/-- Let C be abelian, f : I ⟶ G epic, g : I ⟶ Z, and κ = kernel.ι f.
With χ = kernelQuotientComparison f g and q = cokernel.π (κ ≫ g),
the comparison satisfies f ≫ χ = g ≫ q.
-/
theorem kernelQuotientComparison_fac {I G Z : C}
    (f : I ⟶ G) [Epi f] (g : I ⟶ Z) :
    f ≫ kernelQuotientComparison f g = g ≫ cokernel.π (kernel.ι f ≫ g) := by
  let s : KernelFork f := KernelFork.ofι (kernel.ι f) (kernel.condition f)
  let hs : IsLimit s := kernelIsKernel f
  let hc := Abelian.epiIsCokernelOfKernel s hs
  change f ≫ hc.desc (CokernelCofork.ofπ
    (g ≫ cokernel.π (kernel.ι f ≫ g)) (by
      change kernel.ι f ≫ (g ≫ cokernel.π (kernel.ι f ≫ g)) = 0
      exact (Category.assoc _ _ _).symm.trans (cokernel.condition (kernel.ι f ≫ g)))) =
    g ≫ cokernel.π (kernel.ι f ≫ g)
  exact hc.fac (CokernelCofork.ofπ (g ≫ cokernel.π (kernel.ι f ≫ g)) (by
    change kernel.ι f ≫ (g ≫ cokernel.π (kernel.ι f ≫ g)) = 0
    exact (Category.assoc _ _ _).symm.trans (cokernel.condition (kernel.ι f ≫ g))))
    WalkingParallelPair.one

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

/-- Let C be abelian, f : I ⟶ G epic, and g : I ⟶ Z monic.
Then χ = kernelQuotientComparison f g : G ⟶ cokernel (kernel.ι f ≫ g)
is monic.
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


/-- Let C be abelian, f : I ⟶ G, g : I ⟶ Z, and κ = kernel.ι f.
The projection v : cokernel (κ ≫ g) ⟶ cokernel g is induced by
cokernel.π g through the cokernel of κ ≫ g.
-/
def kernelQuotientErrorProjection {I G Z : C} (f : I ⟶ G) (g : I ⟶ Z) :
    cokernel (kernel.ι f ≫ g) ⟶ cokernel g :=
  cokernel.desc (kernel.ι f ≫ g) (cokernel.π g) (by
    rw [Category.assoc, cokernel.condition, comp_zero])

/-- Let C be abelian, f : I ⟶ G, g : I ⟶ Z, and κ = kernel.ι f.
For v = kernelQuotientErrorProjection f g, the characteristic equation is
cokernel.π (κ ≫ g) ≫ v = cokernel.π g.
-/
theorem kernelQuotientErrorProjection_fac {I G Z : C} (f : I ⟶ G) (g : I ⟶ Z) :
    cokernel.π (kernel.ι f ≫ g) ≫ kernelQuotientErrorProjection f g = cokernel.π g := by
  exact cokernel.π_desc _ _ _

/-- Let C be abelian, f : I ⟶ G epic, and g : I ⟶ Z.
The comparison χ = kernelQuotientComparison f g is killed by
v = kernelQuotientErrorProjection f g: χ ≫ v = 0.
-/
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
    _ = f ≫ 0 := by simp only [comp_zero]

/-- Let C be abelian, f : I ⟶ G epic, g : I ⟶ Z, and κ = kernel.ι f.
Put χ = kernelQuotientComparison f g and v = kernelQuotientErrorProjection f g.
For every t : cokernel (κ ≫ g) ⟶ W with χ ≫ t = 0, there is a unique
d : cokernel g ⟶ W such that v ≫ d = t.
-/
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

/-- Let C be abelian, f : I ⟶ G epic, and g : I ⟶ Z.
The comparison χ = kernelQuotientComparison f g is epic if and only if g is epic.
-/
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
      change kernelQuotientErrorProjection f g = 0 at hv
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


/-- Let C be abelian, f : I ⟶ G epic, and g : I ⟶ Z monic.
The comparison kernelQuotientComparison f g is an isomorphism
if and only if g is epic.
-/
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
    exact isIso_of_mono_of_epi (kernelQuotientComparison f g)


/-- Let C be abelian, f : I ⟶ G epic, and g : I ⟶ Z.
The projection v = kernelQuotientErrorProjection f g is a cokernel of
χ = kernelQuotientComparison f g, with the descent specified by its
unique factorization property.
-/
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

/-- Let C be abelian, f : I ⟶ G epic, and g : I ⟶ Z.
The cokernel of χ = kernelQuotientComparison f g is isomorphic to cokernel g;
the isomorphism compares the two cokernel factorizations through
v = kernelQuotientErrorProjection f g.
-/
noncomputable def kernelQuotientComparisonCokernelIso {I G Z : C}
    (f : I ⟶ G) [Epi f] (g : I ⟶ Z) :
    cokernel (kernelQuotientComparison f g) ≅ cokernel g :=
  (cokernelIsCokernel (kernelQuotientComparison f g)).coconePointUniqueUpToIso
    (kernelQuotientErrorProjectionIsCokernel f g)

/-- Let C be abelian, f : I ⟶ G epic, and g : I ⟶ Z.
Put χ = kernelQuotientComparison f g and v = kernelQuotientErrorProjection f g.
The comparison e : cokernel χ ≅ cokernel g satisfies cokernel.π χ ≫ e.hom = v.
-/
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
