/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.Augmentation
public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.FreeResolution
public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.MorseRetraction

/-!
# A resolution on the critical cells

Compose inclusion, cubical boundary, and projection to obtain the differential
on critical coordinates. The two chain maps transfer exactness including at
the augmentation. The resulting free resolution has finitely generated terms.
-/

@[expose] public section

noncomputable section

namespace ThompsonCubical.Morse

open CategoryTheory ThompsonPL

private theorem dd {n : ℕ} (x : Chains (n + 2)) : boundary n (boundary (n + 1) x) = 0 :=
  DFunLike.congr_fun (boundary_squared n) x

private theorem commute_retract {n : ℕ} (x : Chains (n + 1)) :
    boundary n (liftCore (n + 1) (project (n + 1) x)) = liftCore n (project n (boundary n x)) := by
  rw [retract_succ, map_sub, map_sub, dd, sub_zero]
  cases n with
  | zero => rw [retract_zero]
  | succ n => rw [retract_succ, dd, map_zero, sub_zero]

/-- The Morse differential on the unmatched cells. -/
def criticalBoundary (n : ℕ) : Reduced (n + 1) →ₗ[GroupRing] Reduced n :=
  (project n).comp ((boundary n).comp (liftCore (n + 1)))

/-- The inclusion corrected by the upper part is a chain map. -/
theorem lift_boundary {n : ℕ} (x : Reduced (n + 1)) :
    liftCore n (criticalBoundary n x) = boundary n (liftCore (n + 1) x) := by
  change liftCore n (project n (boundary n _)) = _
  rw [← commute_retract, project_liftCore]

/-- The projection corrected by the lower part is a chain map. -/
theorem project_boundary {n : ℕ} (x : Chains (n + 1)) :
    criticalBoundary n (project (n + 1) x) = project n (boundary n x) := by
  change project n (boundary n (liftCore (n + 1) _)) = _
  rw [commute_retract, project_liftCore]

/-- The Morse differential squares to zero in every degree. -/
theorem critical_squared {n : ℕ} (x : Reduced (n + 2)) :
    criticalBoundary n (criticalBoundary (n + 1) x) = 0 := by
  change project n (boundary n (liftCore (n + 1) (criticalBoundary _ x))) = 0
  rw [lift_boundary, dd, map_zero]

/-- The compressed complex is exact in positive degrees. -/
theorem critical_exact {n : ℕ} (x : Reduced (n + 1)) (h : criticalBoundary n x = 0) :
    ∃ y, criticalBoundary (n + 1) y = x := by
  have hc : boundary n (liftCore (n + 1) x) = 0 := by rw [← lift_boundary, h, map_zero]
  obtain ⟨y, hy⟩ := boundary_exact _ hc
  exact ⟨project (n + 2) y, by rw [project_boundary, hy, project_liftCore]⟩

/-- Augmentation of a degree-zero critical chain. -/
def criticalAugmentation : Reduced 0 →ₗ[GroupRing] TrivialModule := augmentation.comp (liftCore 0)

/-- The projective augmentation is unchanged by elimination. -/
theorem aug_project (x : Chains 0) :
    criticalAugmentation (project 0 x) = augmentation x := by
  change augmentation (liftCore 0 (project 0 x)) = _
  rw [retract_zero, map_sub, augmentation_boundary, sub_zero]

/-- The image of the first Morse differential is the kernel of the augmentation. -/
theorem critical_aug_exact (x : Reduced 0) (h : criticalAugmentation x = 0) :
    ∃ y, criticalBoundary 0 y = x := by
  obtain ⟨y, hy⟩ := augmentation_exact (liftCore 0 x) h
  exact ⟨project 1 y, by rw [project_boundary, hy, project_liftCore]⟩

/-- An exact resolution of the trivial integers, free on the critical labels in each degree. -/
def resolution : ProjectiveResolution TrivialModule :=
  ThompsonHomology.freeResolution TrivialModule Critical criticalBoundary (fun _ ↦ critical_squared)
    criticalAugmentation (fun x ↦ by
      change augmentation (liftCore 0 (criticalBoundary 0 x)) = 0
      rw [lift_boundary, augmentation_boundary]) (fun r ↦ by
      obtain ⟨x, hx⟩ := augmentation_surjective r
      exact ⟨project 0 x, (aug_project x).trans hx⟩) critical_aug_exact (fun _ ↦ critical_exact)

/-- Every term in this single projective resolution is finitely generated over the group ring. -/
theorem resolution_finite (n : ℕ) : Module.Finite GroupRing (resolution.complex.X n) :=
  inferInstanceAs (Module.Finite GroupRing (Reduced n))

end ThompsonCubical.Morse
