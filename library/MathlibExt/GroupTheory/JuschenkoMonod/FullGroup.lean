/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.Int
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact

/-! # Topological full group of a homeomorphism

The full group consists of homeomorphisms given by integer powers of the generating map,
with a continuous integer exponent depending on the point. Compactness bounds that exponent
uniformly; freeness makes it unique.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

variable {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X)

/-- The subgroup of all homeomorphisms of `X` acting at each point as an integer power of `T`
whose exponent is a continuous function of that point.

Source: [H. Matui, *Some remarks on topological full groups of Cantor minimal systems*
(§1, description preceding Definition 2.6)][matui2006topological]. -/
def fullGroup : Subgroup (X ≃ₜ X) where
  carrier := {g | ∃ c : X → ℤ, Continuous c ∧ ∀ x, g x = (T ^ c x) x}
  one_mem' := ⟨fun _ => 0, continuous_const, by simp⟩
  mul_mem' := by
    rintro f g ⟨c, hc, hf⟩ ⟨d, hd, hg⟩
    refine ⟨fun x => c (g x) + d x, (hc.comp g.continuous).add hd, fun x => ?_⟩
    rw [Homeomorph.mul_apply, hf, zpow_add, Homeomorph.mul_apply, ← hg]
  inv_mem' := by
    rintro g ⟨c, hc, hg⟩
    refine ⟨fun x => -c (g.symm x), (hc.comp g.symm.continuous).neg, fun x => ?_⟩
    rw [zpow_neg, Homeomorph.inv_apply, Homeomorph.inv_apply, Homeomorph.eq_symm_apply]
    exact (hg _).symm.trans (g.apply_symm_apply x)

/-- For a homeomorphism acting freely, a topological full group element has a unique
continuous integer exponent. -/
theorem existsUnique_cocycle (free : ∀ x : X, Function.Injective (fun n : ℤ => (T ^ n) x))
    (g : fullGroup T) : ∃! c : X → ℤ, Continuous c ∧ ∀ x, g.val x = (T ^ c x) x := by
  obtain ⟨c, hc, hg⟩ := g.property
  exact ⟨c, ⟨hc, hg⟩, fun d hd => funext fun x => free x ((hd.2 x).symm.trans (hg x))⟩

/-- On a compact space a full group element admits a continuous integer exponent whose
absolute value is uniformly bounded. -/
theorem exists_bounded_cocycle [CompactSpace X] (g : fullGroup T) :
    ∃ (c : X → ℤ) (C : ℕ), Continuous c ∧ ∀ x, g.val x = (T ^ c x) x ∧ (c x).natAbs ≤ C := by
  obtain ⟨c, hc, hg⟩ := g.property
  have hfin := (isCompact_range hc).finite_of_discrete
  classical
  refine ⟨c, hfin.toFinset.sup Int.natAbs, hc, fun x => ⟨hg x, Finset.le_sup ?_⟩⟩
  exact hfin.mem_toFinset.mpr ⟨x, rfl⟩

end MathlibExt.GroupTheory.JuschenkoMonod
