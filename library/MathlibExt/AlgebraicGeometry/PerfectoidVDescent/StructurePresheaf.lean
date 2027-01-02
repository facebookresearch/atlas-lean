/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
import Mathlib.CategoryTheory.Sites.Canonical
import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.Functions

/-!
# The structure presheaf on affinoid perfectoids is a v-sheaf

Scholze, *Etale cohomology of diamonds*, arXiv:1709.07343v4:
Theorem 8.7, p43, proves the structural presheaves and representables
are v-sheaves.
-/

namespace WantedExt.AlgebraicGeometry.PerfectoidVDescent

open CategoryTheory
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
open MathlibExt.AlgebraicGeometry.PerfectoidVDescent

/-- For a prime $p$, the structure presheaf $(R, R^+) \mapsto R$ on affinoid perfectoids of
characteristic $p$ is a sheaf for the v-topology. -/
public theorem structurePresheafIsVSheaf
    (p : ℕ) [Fact p.Prime] :
    Presheaf.IsSheaf (topology p) (structurePresheaf p) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget _), isSheaf_iff_isSheaf_of_type]
  have hle : topology p ≤ Sheaf.finestTopologySingle (structurePresheaf p ⋙ forget _) := by
    refine sInf_le ?_
    intro ι X U f hf Y g x hx
    rw [Presieve.compatible_iff_sieveCompatible] at hx
    obtain ⟨b, hb⟩ := exists_function_of_pullback_sieve hf g (fun Z h hS ↦ (x h hS).down)
      fun Z W h hS k ↦ (congrArg ULift.down (hx h k hS)).symm
    refine ⟨ULift.up b, fun Z h hS ↦ ULift.ext (hb Z h hS), fun d hd ↦ ?_⟩
    apply ULift.ext
    rw [← sub_eq_zero]
    refine eq_zero_of_pullback_sieve hf g fun Z h hS ↦ ?_
    rw [map_sub, sub_eq_zero, hb Z h hS]
    exact congrArg ULift.down (hd h hS)
  intro X S hS
  simpa using hle X hS X (𝟙 X)

end WantedExt.AlgebraicGeometry.PerfectoidVDescent
