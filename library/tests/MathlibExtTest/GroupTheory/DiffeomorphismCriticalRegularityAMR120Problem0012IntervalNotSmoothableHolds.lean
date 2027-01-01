/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.GroupTheory.DiffeomorphismCriticalRegularityAMR120Problem0012IntervalNotSmoothableHolds

open MathlibExt.GroupTheory.DiffeomorphismCriticalRegularityAMR120Problem0012Wanted

namespace MathlibExtTest.GroupTheory
namespace DiffeomorphismCriticalRegularityAMR120Problem0012IntervalNotSmoothableHolds

private abbrev IntervalAut := Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1

example :
    ∃ G : Subgroup IntervalAut, G.FG ∧
      (∀ g ∈ G, IsIntervalDiffOneAlpha (1 / 3) g) ∧
      ∀ k : IntervalAut, ∃ g ∈ G, ¬ IsIntervalDiffOneAlpha (2 / 3) (k * g * k⁻¹) := by
  obtain ⟨G, fg, reg, obstruct⟩ :=
    intervalNotSmoothable_holds (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨G, fg, reg, fun k ↦ ?_⟩
  obtain ⟨g, hg⟩ := obstruct ((MulAut.conj k).toMonoidHom.comp G.subtype)
    ((MulAut.conj k).injective.comp G.subtype_injective)
  exact ⟨g, g.property, hg⟩

end DiffeomorphismCriticalRegularityAMR120Problem0012IntervalNotSmoothableHolds
end MathlibExtTest.GroupTheory
