/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import MathlibExt.CategoryTheory.Abelian.PairedLevelComplexDiagram
meta import Lean.Elab.Tactic.Omega

/-!
# Sections of the actual paired-level complex diagram

Every positive main leg of a cone vanishes through the arrow from the other
vertex at level zero. The remaining main-zero leg is killed by K.d 0 1.
Its native kernel is therefore the actual limiting cone, with the original
projection and kernel-map naturality. No expected limit or model Iso is input.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace CategoryTheory.PairedLevelComplexDiagram

open Limits HomologicalComplex Topology.PairedLevel
open scoped ZeroObject

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Every positive main component of an actual diagram cone is zero. -/
theorem cone_main_positive_zero (K : CochainComplex C ℕ) (s : Cone (diagram K))
    (n : ℕ) (hn : 0 < n) : s.π.app (main n) = 0 := by
  let h : other 0 ⟶ main n := homOfLE (le_of_level_lt hn)
  let leg : s.pt ⟶ (0 : C) := s.π.app (other 0)
  have hw : leg ≫ (0 : (0 : C) ⟶ K.X n) = s.π.app (main n) := s.w h
  exact hw.symm.trans comp_zero

/-- The remaining actual main-zero cone leg is killed by the original differential. -/
theorem cone_main_zero_cycle (K : CochainComplex C ℕ) (s : Cone (diagram K)) :
    s.π.app (main 0) ≫ K.d 0 1 = 0 := by
  let h : main 0 ⟶ main 1 := homOfLE (le_of_level_lt (by decide))
  have hw := s.w h
  change s.π.app (main 0) ≫ K.d 0 1 = s.π.app (main 1) at hw
  exact hw.trans (cone_main_positive_zero K s 1 (by decide))

/-- The kernel cone has the original main-zero inclusion and zero other legs. -/
def kernelConeLeg (K : CochainComplex C ℕ) :
    (x : Topology.PairedLevel) → kernel (K.d 0 1) ⟶ obj K x
  | ⟨0, false⟩ => kernel.ι (K.d 0 1)
  | ⟨_n + 1, false⟩ => 0
  | ⟨_, true⟩ => 0

/-- The actual kernel supplies a cone on the actual paired-level diagram. -/
def kernelSectionsCone (K : CochainComplex C ℕ) : Cone (diagram K) where
  pt := kernel (K.d 0 1)
  π :=
    { app := kernelConeLeg K
      naturality := by
        intro x y f
        change 𝟙 (kernel (K.d 0 1)) ≫ kernelConeLeg K y = kernelConeLeg K x ≫ map K f
        refine (Category.id_comp _).trans ?_
        rcases x with ⟨n, bx⟩
        rcases y with ⟨m, bY⟩
        cases bY
        · cases bx
          · cases n with
            | zero =>
              cases m with
              | zero =>
                let i : kernel (K.d 0 1) ⟶ K.X 0 := kernel.ι (K.d 0 1)
                have h : mainMap K 0 0 = 𝟙 (K.X 0) := by simp [mainMap]
                change i = i ≫ mainMap K 0 0
                exact ((congrArg (fun g => i ≫ g) h).trans (Category.comp_id i)).symm
              | succ m =>
                let i : kernel (K.d 0 1) ⟶ K.X 0 := kernel.ι (K.d 0 1)
                have hne : (0 : ℕ) ≠ m + 1 := by omega
                change (0 : kernel (K.d 0 1) ⟶ K.X (m + 1)) = i ≫ mainMap K 0 (m + 1)
                have h : mainMap K 0 (m + 1) = K.d 0 (m + 1) := by
                  simp only [mainMap, dite_eq_right hne]
                refine ((congrArg (fun g => i ≫ g) h).trans ?_).symm
                cases m with
                | zero => exact kernel.condition (K.d 0 1)
                | succ m =>
                  have hs : ¬ (ComplexShape.up ℕ).Rel 0 (m + 1 + 1) := by
                    change ¬ (0 : ℕ) + 1 = m + 1 + 1
                    omega
                  exact (congrArg (fun g => i ≫ g) (K.shape 0 _ hs)).trans comp_zero
            | succ n =>
              cases m with
              | zero =>
                have hh : n + 1 ≤ 0 := level_le_of_le f.le
                omega
              | succ m =>
                change (0 : kernel (K.d 0 1) ⟶ K.X (m + 1)) =
                  (0 : kernel (K.d 0 1) ⟶ K.X (n + 1)) ≫ mainMap K (n + 1) (m + 1)
                exact zero_comp.symm
          · cases m with
            | zero =>
              have hh : n < 0 := level_lt_other_main f.le
              omega
            | succ m =>
              change (0 : kernel (K.d 0 1) ⟶ obj K ⟨m + 1, false⟩) =
                kernelConeLeg K ⟨n, true⟩ ≫ map K f
              have sourceZero : IsZero (obj K ⟨n, true⟩) := by
                change IsZero (0 : C)
                exact isZero_zero C
              have hLeg : kernelConeLeg K ⟨n, true⟩ = 0 := sourceZero.eq_of_tgt _ _
              have hComp : (0 : kernel (K.d 0 1) ⟶ obj K ⟨n, true⟩) ≫ map K f = 0 :=
                zero_comp
              exact ((congrArg (fun g => g ≫ map K f) hLeg).trans hComp).symm
        · have h : IsZero (obj K ⟨m, true⟩) := by
            change IsZero (0 : C)
            exact isZero_zero C
          exact h.eq_of_tgt _ _ }

/-- The native kernel cone has the actual universal property of sections. -/
def kernelSectionsIsLimit (K : CochainComplex C ℕ) : IsLimit (kernelSectionsCone K) where
  lift s := kernel.lift (K.d 0 1) (s.π.app (main 0)) (cone_main_zero_cycle K s)
  fac s x := by
    rcases x with ⟨n, b⟩
    cases b
    · cases n with
      | zero => exact kernel.lift_ι _ _ _
      | succ n =>
        let l : s.pt ⟶ kernel (K.d 0 1) :=
          kernel.lift (K.d 0 1) (s.π.app (main 0)) (cone_main_zero_cycle K s)
        change l ≫ (0 : kernel (K.d 0 1) ⟶ K.X (n + 1)) = s.π.app (main (n + 1))
        exact comp_zero.trans (cone_main_positive_zero K s (n + 1) (by omega)).symm
    · exact (isZero_zero C).eq_of_tgt _ _
  uniq s m hm := by
    let u : s.pt ⟶ kernel (K.d 0 1) := m
    let l : s.pt ⟶ kernel (K.d 0 1) :=
      kernel.lift (K.d 0 1) (s.π.app (main 0)) (cone_main_zero_cycle K s)
    let leg : s.pt ⟶ K.X 0 := s.π.app (main 0)
    let i : kernel (K.d 0 1) ⟶ K.X 0 := kernel.ι (K.d 0 1)
    have hU : u ≫ i = leg := hm (main 0)
    have hL : l ≫ i = leg := kernel.lift_ι _ _ _
    change u = l
    exact (cancel_mono i).1 (hU.trans hL.symm)

instance diagram_hasLimit (K : CochainComplex C ℕ) : HasLimit (diagram K) :=
  ⟨⟨⟨kernelSectionsCone K, kernelSectionsIsLimit K⟩⟩⟩

/-- The actual chosen limit of the paired-level diagram is its original degree-zero kernel. -/
def sectionsKernelIso (K : CochainComplex C ℕ) :
    limit (diagram K) ≅ kernel (K.d 0 1) :=
  limit.isoLimitCone ⟨kernelSectionsCone K, kernelSectionsIsLimit K⟩

/-- The comparison retains the actual limiting projection at main-zero. -/
@[reassoc]
theorem sectionsKernelIso_hom_ι (K : CochainComplex C ℕ) :
    (sectionsKernelIso K).hom ≫ kernel.ι (K.d 0 1) = limit.π (diagram K) (main 0) :=
  limit.isoLimitCone_hom_π ⟨kernelSectionsCone K, kernelSectionsIsLimit K⟩ (main 0)

/-- A complex morphism gives the actual native map between the section kernels. -/
def sectionsKernelMap {K L : CochainComplex C ℕ} (f : K ⟶ L) :
    kernel (K.d 0 1) ⟶ kernel (L.d 0 1) :=
  kernel.map (K.d 0 1) (L.d 0 1) (f.f 0) (f.f 1) (f.comm 0 1).symm

/-- The native kernel map preserves the original component-zero square. -/
@[reassoc]
theorem sectionsKernelMap_ι {K L : CochainComplex C ℕ} (f : K ⟶ L) :
    sectionsKernelMap f ≫ kernel.ι (L.d 0 1) = kernel.ι (K.d 0 1) ≫ f.f 0 := by
  simp only [sectionsKernelMap, kernel.map, kernel.lift_ι]

/-- The actual chosen-limit and original native-kernel comparisons are natural. -/
theorem sectionsKernelIso_naturality {K L : CochainComplex C ℕ} (f : K ⟶ L) :
    (sectionsKernelIso K).hom ≫ sectionsKernelMap f =
      limMap (mapMorphism f) ≫ (sectionsKernelIso L).hom := by
  let iK : kernel (K.d 0 1) ⟶ K.X 0 := kernel.ι (K.d 0 1)
  let iL : kernel (L.d 0 1) ⟶ L.X 0 := kernel.ι (L.d 0 1)
  let πK : limit (diagram K) ⟶ K.X 0 := limit.π (diagram K) (main 0)
  let πL : limit (diagram L) ⟶ L.X 0 := limit.π (diagram L) (main 0)
  let eK := (sectionsKernelIso K).hom
  let eL := (sectionsKernelIso L).hom
  let mK := sectionsKernelMap f
  let mL := limMap (mapMorphism f)
  let f₀ : K.X 0 ⟶ L.X 0 := f.f 0
  have hK : eK ≫ iK = πK := sectionsKernelIso_hom_ι K
  have hL : eL ≫ iL = πL := sectionsKernelIso_hom_ι L
  have hMap : mK ≫ iL = iK ≫ f₀ := sectionsKernelMap_ι f
  have hLimit : mL ≫ πL = πK ≫ f₀ := limMap_π (mapMorphism f) (main 0)
  have left : (eK ≫ mK) ≫ iL = πK ≫ f₀ := by
    have step₁ := Category.assoc eK mK iL
    have step₂ := congrArg (fun g => eK ≫ g) hMap
    have step₃ := (Category.assoc eK iK f₀).symm
    have step₄ := congrArg (fun g => g ≫ f₀) hK
    exact step₁.trans (step₂.trans (step₃.trans step₄))
  have right : (mL ≫ eL) ≫ iL = πK ≫ f₀ :=
    (Category.assoc mL eL iL).trans ((congrArg (fun g => mL ≫ g) hL).trans hLimit)
  exact (cancel_mono iL).1 (left.trans right.symm)

end CategoryTheory.PairedLevelComplexDiagram
