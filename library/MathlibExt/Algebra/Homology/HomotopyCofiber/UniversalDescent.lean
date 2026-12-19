/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.RowMap

/-!
# Universal point maps for the cofiber homology extension

A map into cofiber homology whose kernel projection vanishes factors
uniquely through the original homology cokernel. Dually, a map out of
cofiber homology that kills the cokernel inclusion descends uniquely
through the preceding homology kernel. These constructions are additive,
compatible with composition, and natural under actual arrow squares.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : ChainComplex C ℤ} (φ : X ⟶ Y) (n : ℤ)

/-- A point map killed by the kernel projection lifts to the homology cokernel.

For \(a:T\to H_n\operatorname{Cof}(\varphi)\) with \(aR=0\),
this is the unique \(\ell:T\to\operatorname{coker}H_n(\varphi)\) satisfying \(\ell L=a\). -/
def cofiberHomologyLift {T : C} (a : T ⟶ (homotopyCofiber φ).homology n)
    (ha : a ≫ cofiberHomologyKernelProjection φ n = 0) :
    T ⟶ cokernel (homologyMap φ n) :=
  (cofiberHomologyKernelCokernelRow_shortExact φ n).exact.lift a ha

@[reassoc (attr := simp)]
lemma cofiberHomologyLift_fac {T : C} (a : T ⟶ (homotopyCofiber φ).homology n)
    (ha : a ≫ cofiberHomologyKernelProjection φ n = 0) :
    cofiberHomologyLift φ n a ha ≫ cofiberHomologyCokernelInclusion φ n = a :=
  (cofiberHomologyKernelCokernelRow_shortExact φ n).exact.lift_f a ha

/-- A cokernel point map is determined by its image in cofiber homology. -/
lemma cofiberHomologyLift_unique {T : C} (a : T ⟶ (homotopyCofiber φ).homology n)
    (ha : a ≫ cofiberHomologyKernelProjection φ n = 0)
    (b : T ⟶ cokernel (homologyMap φ n))
    (hb : b ≫ cofiberHomologyCokernelInclusion φ n = a) :
    b = cofiberHomologyLift φ n a ha := by
  apply (cancel_mono (cofiberHomologyCokernelInclusion φ n)).1
  exact hb.trans (cofiberHomologyLift_fac φ n a ha).symm

/-- Precomposition of a point map commutes with its canonical lift. -/
lemma cofiberHomologyLift_precomp {T U : C}
    (a : T ⟶ (homotopyCofiber φ).homology n)
    (ha : a ≫ cofiberHomologyKernelProjection φ n = 0) (u : U ⟶ T) :
    cofiberHomologyLift φ n (u ≫ a)
        (by simpa only [Category.assoc, comp_zero] using congrArg (fun f => u ≫ f) ha) =
      u ≫ cofiberHomologyLift φ n a ha := by
  apply (cancel_mono (cofiberHomologyCokernelInclusion φ n)).1
  simp only [Category.assoc, cofiberHomologyLift_fac]

/-- The canonical lift vanishes exactly when its point map vanishes. -/
lemma cofiberHomologyLift_eq_zero_iff {T : C}
    (a : T ⟶ (homotopyCofiber φ).homology n)
    (ha : a ≫ cofiberHomologyKernelProjection φ n = 0) :
    cofiberHomologyLift φ n a ha = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [← cofiberHomologyLift_fac φ n a ha, h, zero_comp]
  · intro h
    apply (cancel_mono (cofiberHomologyCokernelInclusion φ n)).1
    simp only [cofiberHomologyLift_fac, zero_comp, h]

/-- Canonical point lifts are additive. -/
lemma cofiberHomologyLift_add {T : C}
    (a b : T ⟶ (homotopyCofiber φ).homology n)
    (ha : a ≫ cofiberHomologyKernelProjection φ n = 0)
    (hb : b ≫ cofiberHomologyKernelProjection φ n = 0) :
    cofiberHomologyLift φ n (a + b)
        (by simp only [Preadditive.add_comp, ha, hb, add_zero]) =
      cofiberHomologyLift φ n a ha + cofiberHomologyLift φ n b hb := by
  apply (cancel_mono (cofiberHomologyCokernelInclusion φ n)).1
  simp only [cofiberHomologyLift_fac, Preadditive.add_comp]

/-- A functional killing the cokernel inclusion descends to the homology kernel.

For \(b:H_n\operatorname{Cof}(\varphi)\to T\) with \(Lb=0\),
this is the unique \(d:\ker H_{n-1}(\varphi)\to T\) satisfying \(Rd=b\). -/
def cofiberHomologyDesc {T : C} (b : (homotopyCofiber φ).homology n ⟶ T)
    (hb : cofiberHomologyCokernelInclusion φ n ≫ b = 0) :
    kernel (homologyMap φ (n - 1)) ⟶ T :=
  (cofiberHomologyKernelCokernelRow_shortExact φ n).exact.desc b hb

@[reassoc (attr := simp)]
lemma cofiberHomologyDesc_fac {T : C} (b : (homotopyCofiber φ).homology n ⟶ T)
    (hb : cofiberHomologyCokernelInclusion φ n ≫ b = 0) :
    cofiberHomologyKernelProjection φ n ≫ cofiberHomologyDesc φ n b hb = b :=
  (cofiberHomologyKernelCokernelRow_shortExact φ n).exact.g_desc b hb

/-- A descended map is uniquely determined on cofiber homology. -/
lemma cofiberHomologyDesc_unique {T : C} (b : (homotopyCofiber φ).homology n ⟶ T)
    (hb : cofiberHomologyCokernelInclusion φ n ≫ b = 0)
    (d : kernel (homologyMap φ (n - 1)) ⟶ T)
    (hd : cofiberHomologyKernelProjection φ n ≫ d = b) :
    d = cofiberHomologyDesc φ n b hb := by
  apply (cancel_epi (cofiberHomologyKernelProjection φ n)).1
  exact hd.trans (cofiberHomologyDesc_fac φ n b hb).symm

/-- Postcomposition of a cofiber functional commutes with descent. -/
lemma cofiberHomologyDesc_postcomp {T U : C}
    (b : (homotopyCofiber φ).homology n ⟶ T)
    (hb : cofiberHomologyCokernelInclusion φ n ≫ b = 0) (u : T ⟶ U) :
    cofiberHomologyDesc φ n (b ≫ u)
        (by simpa only [← Category.assoc, zero_comp] using congrArg (fun f => f ≫ u) hb) =
      cofiberHomologyDesc φ n b hb ≫ u := by
  apply (cancel_epi (cofiberHomologyKernelProjection φ n)).1
  simp only [← Category.assoc, cofiberHomologyDesc_fac]

/-- A descended map vanishes exactly when its cofiber functional vanishes. -/
lemma cofiberHomologyDesc_eq_zero_iff {T : C}
    (b : (homotopyCofiber φ).homology n ⟶ T)
    (hb : cofiberHomologyCokernelInclusion φ n ≫ b = 0) :
    cofiberHomologyDesc φ n b hb = 0 ↔ b = 0 := by
  constructor
  · intro h
    rw [← cofiberHomologyDesc_fac φ n b hb, h, comp_zero]
  · intro h
    apply (cancel_epi (cofiberHomologyKernelProjection φ n)).1
    simp only [cofiberHomologyDesc_fac, comp_zero, h]

/-- Canonical descents are additive. -/
lemma cofiberHomologyDesc_add {T : C}
    (a b : (homotopyCofiber φ).homology n ⟶ T)
    (ha : cofiberHomologyCokernelInclusion φ n ≫ a = 0)
    (hb : cofiberHomologyCokernelInclusion φ n ≫ b = 0) :
    cofiberHomologyDesc φ n (a + b)
        (by simp only [Preadditive.comp_add, ha, hb, add_zero]) =
      cofiberHomologyDesc φ n a ha + cofiberHomologyDesc φ n b hb := by
  apply (cancel_epi (cofiberHomologyKernelProjection φ n)).1
  simp only [cofiberHomologyDesc_fac, Preadditive.comp_add]

variable {X' Y' : ChainComplex C ℤ} (ψ : X' ⟶ Y')

/-- Arrow transport preserves the condition for a cokernel lift. -/
lemma cofiberHomologyLift_transport_condition
    (α : Arrow.mk φ ⟶ Arrow.mk ψ) {T : C}
    (a : T ⟶ (homotopyCofiber φ).homology n)
    (ha : a ≫ cofiberHomologyKernelProjection φ n = 0) :
    (a ≫ homologyMap (cofiberSequenceMap φ ψ α).τ₂ n) ≫
      cofiberHomologyKernelProjection ψ n = 0 := by
  rw [Category.assoc, ← cofiberHomology_projection_kernelMap]
  simp only [← Category.assoc, ha, zero_comp]

/-- The unique cokernel lift commutes with an actual arrow-square map. -/
lemma cofiberHomologyLift_naturality
    (α : Arrow.mk φ ⟶ Arrow.mk ψ) {T : C}
    (a : T ⟶ (homotopyCofiber φ).homology n)
    (ha : a ≫ cofiberHomologyKernelProjection φ n = 0) :
    cofiberHomologyLift ψ n (a ≫ homologyMap (cofiberSequenceMap φ ψ α).τ₂ n)
        (cofiberHomologyLift_transport_condition φ n ψ α a ha) =
      cofiberHomologyLift φ n a ha ≫ cofiberHomologyCokernelMap φ ψ α n := by
  apply (cancel_mono (cofiberHomologyCokernelInclusion ψ n)).1
  simp only [Category.assoc, cofiberHomologyLift_fac,
    cofiberHomologyCokernelMap_inclusion, cofiberHomologyLift_fac_assoc]

/-- Arrow transport preserves the condition for a kernel descent. -/
lemma cofiberHomologyDesc_transport_condition
    (α : Arrow.mk φ ⟶ Arrow.mk ψ) {T : C}
    (b : (homotopyCofiber ψ).homology n ⟶ T)
    (hb : cofiberHomologyCokernelInclusion ψ n ≫ b = 0) :
    cofiberHomologyCokernelInclusion φ n ≫
      (homologyMap (cofiberSequenceMap φ ψ α).τ₂ n ≫ b) = 0 := by
  rw [← Category.assoc, ← cofiberHomologyCokernelMap_inclusion]
  simp only [Category.assoc, hb, comp_zero]

/-- The unique kernel descent commutes with an actual arrow-square map. -/
lemma cofiberHomologyDesc_naturality
    (α : Arrow.mk φ ⟶ Arrow.mk ψ) {T : C}
    (b : (homotopyCofiber ψ).homology n ⟶ T)
    (hb : cofiberHomologyCokernelInclusion ψ n ≫ b = 0) :
    cofiberHomologyDesc φ n (homologyMap (cofiberSequenceMap φ ψ α).τ₂ n ≫ b)
        (cofiberHomologyDesc_transport_condition φ n ψ α b hb) =
      cofiberHomologyKernelMap φ ψ α n ≫ cofiberHomologyDesc ψ n b hb := by
  apply (cancel_epi (cofiberHomologyKernelProjection φ n)).1
  simp only [← Category.assoc, cofiberHomologyDesc_fac,
    cofiberHomology_projection_kernelMap_assoc, Category.assoc]

end HomologicalComplex
