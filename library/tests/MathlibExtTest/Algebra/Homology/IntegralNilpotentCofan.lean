/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CofanLoweringPowers
public import MathlibExt.Algebra.Homology.HomologicalComplex.LocallyNilpotentContraction
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic

/-!
# Integral coprojection checks for a lowering endomorphism

The two weights 0 and 1 each carry one copy of ℤ. The map (x,y) ↦ (y,0)
has a nonzero lower component but its square vanishes. The cofan is an
actual coproduct, and 1 minus the defect sends (0,1) to (-1,1).
-/

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

noncomputable section
namespace MathlibExtTest.LocallyNilpotentCofan

private abbrev V (j : ℤ) : ModuleCat ℤ :=
  if j = 0 ∨ j = 1 then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit

private abbrev W : ModuleCat ℤ := ModuleCat.of ℤ (ℤ × ℤ)

private def inc (j : ℤ) : V j ⟶ W := by
  by_cases h₀ : j = 0
  · subst j
    change ModuleCat.of ℤ ℤ ⟶ W
    exact ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
  · by_cases h₁ : j = 1
    · subst j
      change ModuleCat.of ℤ ℤ ⟶ W
      exact ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
    · exact 0

private lemma zeroAt {j : ℤ} (h₀ : j ≠ 0) (h₁ : j ≠ 1) : IsZero (V j) := by
  have hj : ¬ (j = 0 ∨ j = 1) := fun h => h.elim h₀ h₁
  unfold V
  rw [ite_eq_right hj]
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)

private lemma inc_zero : inc 0 = ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ) := rfl
private lemma inc_one : inc 1 = ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ) := rfl

private def cofan : Cofan V := Cofan.mk W inc

private def cofanDesc (d : Cofan V) : W ⟶ d.pt :=
  ModuleCat.ofHom ((d.inj 0).hom.coprod (d.inj 1).hom)

private lemma fac_zero (d : Cofan V) : inc 0 ≫ cofanDesc d = d.inj 0 := by
  apply ModuleCat.hom_ext
  rw [inc_zero]
  exact LinearMap.coprod_inl (d.inj 0).hom (d.inj 1).hom

private lemma fac_one (d : Cofan V) : inc 1 ≫ cofanDesc d = d.inj 1 := by
  apply ModuleCat.hom_ext
  rw [inc_one]
  exact LinearMap.coprod_inr (d.inj 0).hom (d.inj 1).hom

private def colimitCofan : IsColimit cofan :=
  Cofan.IsColimit.mk cofan cofanDesc
    (by
      intro d j
      change inc j ≫ cofanDesc d = d.inj j
      by_cases h₀ : j = 0
      · subst j
        exact fac_zero d
      · by_cases h₁ : j = 1
        · subst j
          exact fac_one d
        · exact (zeroAt h₀ h₁).eq_of_src _ _)
    (by
      intro d m hm
      apply ModuleCat.hom_ext
      have hp : m.hom.comp (LinearMap.inl ℤ ℤ ℤ) = (d.inj 0).hom := by
        have h : inc 0 ≫ m = d.inj 0 := hm 0
        rw [inc_zero] at h
        exact congrArg (fun a : V 0 ⟶ d.pt => a.hom) h
      have hq : m.hom.comp (LinearMap.inr ℤ ℤ ℤ) = (d.inj 1).hom := by
        have h : inc 1 ≫ m = d.inj 1 := hm 1
        rw [inc_one] at h
        exact congrArg (fun a : V 1 ⟶ d.pt => a.hom) h
      exact (LinearMap.coprod_comp_inl_inr m.hom).symm.trans
        (congrArg₂ (fun f g : ℤ →ₗ[ℤ] d.pt => f.coprod g) hp hq))

private def defect : End W :=
  End.of (ModuleCat.ofHom ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)))

private def lowerMap (j : ℤ) : V j ⟶ V (j - 1) := by
  by_cases h : j = 1
  · subst j
    change ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ
    exact 𝟙 _
  · exact 0

private lemma readout (j : ℤ) :
    cofan.inj j ≫ defect.asHom = (0 : V j ⟶ V j) ≫ cofan.inj j +
      lowerMap j ≫ cofan.inj (j - 1) := by
  change inc j ≫ defect.asHom = (0 : V j ⟶ V j) ≫ inc j +
    lowerMap j ≫ inc (j - 1)
  by_cases h₀ : j = 0
  · subst j
    have hz : lowerMap 0 = 0 := rfl
    rw [hz, zero_comp, zero_comp, zero_add, inc_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (0, 0) = (0, 0)
    rfl
  · by_cases h₁ : j = 1
    · subst j
      let i₀ : ModuleCat.of ℤ ℤ ⟶ W := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
      let i₁ : ModuleCat.of ℤ ℤ ⟶ W := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
      have h₀' : (0 : V 1 ⟶ V 1) ≫ inc 1 = 0 := zero_comp
      have h₁' : lowerMap 1 ≫ inc (1 - 1) = i₀ := by
        change 𝟙 (ModuleCat.of ℤ ℤ) ≫ inc 0 = i₀
        exact (Category.id_comp (inc 0)).trans inc_zero
      exact (show inc 1 ≫ defect.asHom =
          (0 : ModuleCat.of ℤ ℤ ⟶ W) + i₀ from by
        change i₁ ≫ defect.asHom = (0 : ModuleCat.of ℤ ℤ ⟶ W) + i₀
        rw [zero_add]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change (x, 0) = (x, 0)
        rfl).trans
          (congrArg₂ (fun a b : ModuleCat.of ℤ ℤ ⟶ W => a + b) h₀' h₁').symm
    · exact (zeroAt h₀ h₁).eq_of_src _ _

private lemma finiteSupport (j : ℤ) :
    ∃ (m : ℕ) (idx : Fin m → ℤ) (f : ∀ k : Fin m, V j ⟶ V (idx k)),
      cofan.inj j ≫ defect.asHom = ∑ k, f k ≫ cofan.inj (idx k) :=
  Cofan.inj_comp_hasTwoTermSupport cofan defect (0 : V j ⟶ V j)
    (lowerMap j) (readout j)

private lemma killed (j : ℤ) :
    cofan.inj j ≫ (defect ^ (3 * (j.toNat + 1))).asHom = 0 :=
  Cofan.inj_comp_pow_eq_zero_of_diagonalCube_and_lower cofan defect id
    (fun k : ℤ => k - 1) (fun _ => rfl)
    (fun k hk => by
      change k < 0 at hk
      exact zeroAt (by omega) (by omega))
    (fun _ => 0) lowerMap (fun _ => by simp) readout j

example : (cofan.inj 1 ≫ defect.asHom).hom (1 : ℤ) = (1, 0) := rfl

example : cofan.inj 1 ≫ defect.asHom ≠ 0 := by
  intro h
  have hx := congrArg (fun f : V 1 ⟶ W => f.hom (1 : ℤ)) h
  change ((1 : ℤ), (0 : ℤ)) = (0, 0) at hx
  exact one_ne_zero (congrArg Prod.fst hx)

example : cofan.inj 1 ≫ (defect ^ 2).asHom = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (0, 0) = (0, 0)
  rfl

example : cofan.inj 1 ≫ (defect ^ 6).asHom = 0 := killed 1

example : IsIso ((𝟙 W : W ⟶ W) - (defect.asHom : W ⟶ W)) := by
  let e : End cofan.pt := End.of (show cofan.pt ⟶ cofan.pt from defect.asHom)
  have h :
      (𝟙 cofan.pt : cofan.pt ⟶ cofan.pt) - e.asHom =
        ((𝟙 W : W ⟶ W) - defect.asHom : W ⟶ W) := rfl
  exact h ▸ Cofan.isIso_id_sub_of_locallyNilpotent colimitCofan e finiteSupport
    (fun j => ⟨3 * (j.toNat + 1), killed j⟩)

example : (𝟙 W - defect.asHom).hom (0, 1) = (-1, 1) := rfl

end MathlibExtTest.LocallyNilpotentCofan
