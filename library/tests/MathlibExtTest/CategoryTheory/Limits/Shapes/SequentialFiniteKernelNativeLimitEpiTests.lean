/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteKernelNativeLimitEpi
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Lifting an integer through a limit with stabilized kernel images

The kernel tower has a copy of `ℤ` at every stage and zero bonding maps.
Its images stabilize past the first step. The short exact tower is the
biproduct row with constant target `ℤ`. The finite-kernel-image construction
gives a native limit lift of the constant value `-2`, with that value read
back through the original projection at stage zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace SequentialFiniteKernelNativeLimitEpiTests

abbrev C := ModuleCat ℤ
abbrev Z : C := ModuleCat.of ℤ ℤ

abbrev zeroOpposite : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun _ ↦ Z) (fun _ ↦ (0 : Z ⟶ Z))

abbrev kernelTower : OrderDual ℕ ⥤ C :=
  (orderDualEquivalence ℕ).functor ⋙ zeroOpposite

abbrev targetTower : OrderDual ℕ ⥤ C := (Functor.const (OrderDual ℕ)).obj Z

def row : ShortComplex (OrderDual ℕ ⥤ C) :=
  ShortComplex.mk (biprod.inl : kernelTower ⟶ kernelTower ⊞ targetTower)
    (biprod.snd : kernelTower ⊞ targetTower ⟶ targetTower) (by simp)

theorem row_shortExact : row.ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct kernelTower targetTower).shortExact

theorem kernel_step_zero (r : ℕ) :
    (kernelTower.map (originalSequentialBondArrow r) : Z ⟶ Z) = 0 := by
  change (zeroOpposite.map (homOfLE (Nat.le_succ r)).op : Z ⟶ Z) = 0
  exact Functor.ofOpSequence_map_homOfLE_succ
    (X := fun _ ↦ Z) (fun _ ↦ (0 : Z ⟶ Z)) r

theorem kernel_long_map_zero (r s : ℕ) (hs : r + 1 ≤ s) :
    (kernelTower.map (@homOfLE (OrderDual ℕ) _ s r (Nat.le_trans (Nat.le_succ r) hs)) : Z ⟶ Z) = 0 := by
  let first : @Quiver.Hom (OrderDual ℕ) inferInstance s (r + 1 : ℕ) :=
    @homOfLE (OrderDual ℕ) _ s (r + 1 : ℕ) hs
  let step := originalSequentialBondArrow r
  let total : @Quiver.Hom (OrderDual ℕ) inferInstance s r :=
    @homOfLE (OrderDual ℕ) _ s r (Nat.le_trans (Nat.le_succ r) hs)
  change (kernelTower.map total : Z ⟶ Z) = 0
  have hfactor : total = first ≫ step :=
    @Subsingleton.elim (@Quiver.Hom (OrderDual ℕ) inferInstance s r)
      (Preorder.subsingleton_hom (α := OrderDual ℕ) s r) total (first ≫ step)
  have hmap : (kernelTower.map total : Z ⟶ Z) =
      (kernelTower.map first : Z ⟶ Z) ≫ (kernelTower.map step : Z ⟶ Z) :=
    (congrArg (fun f : @Quiver.Hom (OrderDual ℕ) inferInstance s r ↦ kernelTower.map f)
      hfactor).trans (kernelTower.map_comp first step)
  exact hmap.trans
    ((congrArg (fun f : Z ⟶ Z ↦ (kernelTower.map first : Z ⟶ Z) ≫ f)
      (kernel_step_zero r)).trans comp_zero)

theorem kernel_bond_not_epi (r : ℕ) : ¬ Epi (row.X₁.map (originalSequentialBondArrow r)) := by
  change ¬ Epi (kernelTower.map (originalSequentialBondArrow r) : Z ⟶ Z)
  rw [kernel_step_zero r]
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (0 : Z ⟶ Z)).1 h (1 : ℤ)
  have hZero : (0 : ℤ) = 1 := by
    simpa only [ModuleCat.hom_zero, LinearMap.zero_apply] using hx
  exact zero_ne_one hZero

theorem finiteKernelLimitMap_epi : Epi (limMap row.g) := by
  apply nativeSequentialLimitMap_epi_of_finiteKernelImageStabilization row row_shortExact
    (fun r ↦ r + 1) Nat.le_succ
  intro r s hs
  change LinearMap.range (kernelTower.map (@homOfLE (OrderDual ℕ) _ s r (Nat.le_trans (Nat.le_succ r) hs)) : Z ⟶ Z).hom =
    LinearMap.range (kernelTower.map (originalSequentialBondArrow r) : Z ⟶ Z).hom
  exact (congrArg (fun f : Z ⟶ Z => LinearMap.range f.hom) (kernel_long_map_zero r s hs)).trans
    (congrArg (fun f : Z ⟶ Z => LinearMap.range f.hom) (kernel_step_zero r)).symm

def targetCone : Cone row.X₃ := Cone.mk Z (𝟙 targetTower)

def targetFamily (r : OrderDual ℕ) : (row.X₃ ⋙ forget C).obj r :=
  (targetCone.π.app r).hom (-2 : ℤ)

theorem targetFamily_compatible
    (r s : OrderDual ℕ) (f : @Quiver.Hom (OrderDual ℕ) inferInstance r s) :
    (row.X₃ ⋙ forget C).map f (targetFamily r) = targetFamily s :=
  ConcreteCategory.congr_hom (targetCone.w f) (-2 : ℤ)

def targetTypeValue : limit (row.X₃ ⋙ forget C) :=
  Types.Limit.mk (row.X₃ ⋙ forget C) targetFamily targetFamily_compatible

def targetValue : ↑(limit row.X₃) :=
  ConcreteCategory.hom (preservesLimitIso (forget C) row.X₃).inv targetTypeValue

theorem finiteKernel_limitLift_at_zero :
    ∃ mid : ↑(limit row.X₂),
      (limMap row.g) mid = targetValue ∧
        (row.g.app (0 : OrderDual ℕ)) (limit.π row.X₂ (0 : OrderDual ℕ) mid) = (-2 : ℤ) := by
  obtain ⟨mid, hmid⟩ :=
    (ModuleCat.epi_iff_surjective (limMap row.g)).1 finiteKernelLimitMap_epi targetValue
  let j₀ : OrderDual ℕ := (0 : ℕ)
  have hread := congrArg
    (fun f : limit (row.X₃ ⋙ forget C) ⟶ (row.X₃ ⋙ forget C).obj j₀ =>
      ConcreteCategory.hom f targetTypeValue)
    (preservesLimitIso_inv_π (forget C) row.X₃ j₀)
  change limit.π row.X₃ j₀ targetValue =
    limit.π (row.X₃ ⋙ forget C) j₀ targetTypeValue at hread
  have hfamily : limit.π (row.X₃ ⋙ forget C) j₀ targetTypeValue = targetFamily j₀ :=
    Types.Limit.π_mk (row.X₃ ⋙ forget C) targetFamily targetFamily_compatible j₀
  have htarget : limit.π row.X₃ j₀ targetValue = (-2 : ℤ) :=
    hread.trans (hfamily.trans (ModuleCat.id_apply Z (-2 : ℤ)))
  have hprojection :
      limit.π row.X₃ (0 : OrderDual ℕ) ((limMap row.g) mid) =
        (row.g.app (0 : OrderDual ℕ)) (limit.π row.X₂ (0 : OrderDual ℕ) mid) :=
    ConcreteCategory.congr_hom (limMap_π row.g (0 : OrderDual ℕ)) mid
  have heval :=
    congrArg (fun x : ↑(limit row.X₃) ↦ limit.π row.X₃ (0 : OrderDual ℕ) x) hmid
  refine ⟨mid, hmid, ?_⟩
  exact hprojection.symm.trans (heval.trans htarget)

end SequentialFiniteKernelNativeLimitEpiTests
