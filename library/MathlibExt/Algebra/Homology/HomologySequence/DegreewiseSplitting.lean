/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! Connecting maps computed by actual degreewise splitting retractions. -/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace CategoryTheory.ShortComplex.ShortExact

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type*} {c : ComplexShape ι}
variable {S : ShortComplex (HomologicalComplex C c)}
variable (σ : ∀ n : ι, (S.map (HomologicalComplex.eval C c n)).Splitting)

noncomputable def degreewiseBoundaryLift {T : C} (i j : ι)
    (x₂ : T ⟶ S.X₂.X i) : T ⟶ S.X₁.X j :=
  x₂ ≫ S.X₂.d i j ≫ (σ j).r

lemma degreewiseBoundaryLift_comp_f {T : C} (i j : ι)
    (x₃ : T ⟶ S.X₃.X i) (hx₃ : x₃ ≫ S.X₃.d i j = 0)
    (x₂ : T ⟶ S.X₂.X i) (hx₂ : x₂ ≫ S.g.f i = x₃) :
    degreewiseBoundaryLift σ i j x₂ ≫ S.f.f j = x₂ ≫ S.X₂.d i j := by
  have hz : (x₂ ≫ S.X₂.d i j) ≫ S.g.f j = 0 := by
    rw [Category.assoc, ← S.g.comm i j, ← Category.assoc, hx₂, hx₃]
  let r : S.X₂.X j ⟶ S.X₁.X j := (σ j).r
  let s : S.X₃.X j ⟶ S.X₂.X j := (σ j).s
  have hid : r ≫ S.f.f j + S.g.f j ≫ s = 𝟙 (S.X₂.X j) := (σ j).id
  have hzs : (x₂ ≫ S.X₂.d i j) ≫ (S.g.f j ≫ s) = 0 := by
    rw [← Category.assoc, hz, Limits.zero_comp]
  calc
    degreewiseBoundaryLift σ i j x₂ ≫ S.f.f j =
        (x₂ ≫ S.X₂.d i j) ≫ (r ≫ S.f.f j) := by
          change (x₂ ≫ S.X₂.d i j ≫ r) ≫ S.f.f j =
            (x₂ ≫ S.X₂.d i j) ≫ (r ≫ S.f.f j)
          simp only [Category.assoc]
    _ = (x₂ ≫ S.X₂.d i j) ≫ (r ≫ S.f.f j + S.g.f j ≫ s) := by
          simp only [Preadditive.comp_add, hzs, add_zero]
    _ = x₂ ≫ S.X₂.d i j := by
          rw [hid, Category.comp_id]

lemma degreewiseBoundaryLift_closed {T : C} (i j : ι)
    (x₃ : T ⟶ S.X₃.X i) (hx₃ : x₃ ≫ S.X₃.d i j = 0)
    (x₂ : T ⟶ S.X₂.X i) (hx₂ : x₂ ≫ S.g.f i = x₃) :
    degreewiseBoundaryLift σ i j x₂ ≫ S.X₁.d j (c.next j) = 0 := by
  let r : S.X₂.X (c.next j) ⟶ S.X₁.X (c.next j) := (σ (c.next j)).r
  have hfr : S.f.f (c.next j) ≫ r = 𝟙 (S.X₁.X (c.next j)) := (σ (c.next j)).f_r
  haveI : Mono (S.f.f (c.next j)) := by
    letI : Mono (𝟙 (S.X₁.X (c.next j))) := inferInstance
    exact mono_of_mono_fac hfr
  apply (cancel_mono (S.f.f (c.next j))).1
  rw [Category.assoc, ← S.f.comm j (c.next j), ← Category.assoc,
    degreewiseBoundaryLift_comp_f σ i j x₃ hx₃ x₂ hx₂,
    Category.assoc, S.X₂.d_comp_d i j (c.next j),
    Limits.comp_zero, Limits.zero_comp]

noncomputable def degreewiseBoundaryCycle {T : C} (i j : ι)
    (x₃ : T ⟶ S.X₃.X i) (hx₃ : x₃ ≫ S.X₃.d i j = 0)
    (x₂ : T ⟶ S.X₂.X i) (hx₂ : x₂ ≫ S.g.f i = x₃) :
    T ⟶ S.X₁.cycles j :=
  S.X₁.liftCycles (i := j) (degreewiseBoundaryLift σ i j x₂) (c.next j) rfl
    (degreewiseBoundaryLift_closed σ i j x₃ hx₃ x₂ hx₂)

@[reassoc] lemma degreewiseBoundaryCycle_iCycles {T : C} (i j : ι)
    (x₃ : T ⟶ S.X₃.X i) (hx₃ : x₃ ≫ S.X₃.d i j = 0)
    (x₂ : T ⟶ S.X₂.X i) (hx₂ : x₂ ≫ S.g.f i = x₃) :
    degreewiseBoundaryCycle σ i j x₃ hx₃ x₂ hx₂ ≫ S.X₁.iCycles j =
      degreewiseBoundaryLift σ i j x₂ := by
  simp only [degreewiseBoundaryCycle, HomologicalComplex.liftCycles_i]

/-- The native connecting map is computed from the actual differential and retraction. -/
lemma δ_eq_degreewiseBoundaryLift (hS : S.ShortExact) {T : C}
    (i j : ι) (hij : c.Rel i j)
    (x₃ : T ⟶ S.X₃.X i) (hx₃ : x₃ ≫ S.X₃.d i j = 0)
    (x₂ : T ⟶ S.X₂.X i) (hx₂ : x₂ ≫ S.g.f i = x₃) :
    S.X₃.liftCycles (i := i) x₃ j (c.next_eq' hij) hx₃ ≫
        S.X₃.homologyπ i ≫ hS.δ i j hij =
      degreewiseBoundaryCycle σ i j x₃ hx₃ x₂ hx₂ ≫ S.X₁.homologyπ j := by
  simpa only [degreewiseBoundaryCycle] using
    hS.δ_eq i j hij x₃ hx₃ x₂ hx₂ (degreewiseBoundaryLift σ i j x₂)
      (degreewiseBoundaryLift_comp_f σ i j x₃ hx₃ x₂ hx₂) (c.next j) rfl

end CategoryTheory.ShortComplex.ShortExact
