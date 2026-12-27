/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.TopCat.MappingCone
public import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Tactic

/-! # Uniform collars at the apex of a topological cone -/
noncomputable section
open CategoryTheory Function Set Filter Topology
universe u
namespace ConeApex
variable {X : Type u} [TopologicalSpace X]
local notation "Cone" T:arg => TopCat.cone (TopCat.of T)
local notation "apex" T:arg => TopCat.conePoint (TopCat.of T) PUnit.unit

public def mark (x : X) (s : unitInterval) : Cone X :=
  TopCat.coneCylinder (TopCat.of X) (x, TopCat.I.homeomorph.{u}.symm s)

public theorem mark_eq (x : X) (s : unitInterval) : mark x s =
    TopCat.coneCylinder (TopCat.of X) (x, TopCat.I.homeomorph.{u}.symm s) := by rfl

public theorem mark_top (x : X) : mark x 1 = apex X := by
  apply TopCat.coneCylinder_eq_conePoint_of_snd_eq_one
  exact (TopCat.I.homeomorph.{u}.symm_apply_eq.mpr TopCat.I.homeomorph_one.{u}.symm)

public theorem mark_quotient [Nonempty X] : IsQuotientMap (uncurry (mark (X := X))) :=
  (TopCat.coneCylinder_isQuotientMap (TopCat.of X)).comp
    ((Homeomorph.refl X).prodCongr TopCat.I.homeomorph.{u}.symm).isQuotientMap

public theorem mark_eq_iff (x y : X) (s t : unitInterval) : mark x s = mark y t ↔
    (x = y ∧ s = t) ∨ (s = 1 ∧ t = 1) := by
  constructor
  · intro h
    rcases TopCat.coneCylinder_eq_or (TopCat.of X) _ _ h with eq | ⟨hs, ht⟩
    · exact Or.inl ⟨congrArg Prod.fst eq,
        TopCat.I.homeomorph.{u}.symm.injective (congrArg Prod.snd eq)⟩
    · exact Or.inr ⟨by simpa using congrArg TopCat.I.homeomorph.{u} hs,
        by simpa using congrArg TopCat.I.homeomorph.{u} ht⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [mark_top]

public def height (X : Type u) [TopologicalSpace X] : C(Cone X, unitInterval) :=
  (⟨TopCat.I.homeomorph.{u}, TopCat.I.homeomorph.{u}.continuous⟩ :
    C(TopCat.I.{u}, unitInterval)).comp (TopCat.coneHeight (TopCat.of X)).hom

public theorem height_eq (p : Cone X) : height X p =
    TopCat.I.homeomorph.{u} (TopCat.coneHeight (TopCat.of X) p) := by rfl

public theorem height_mark (x : X) (t : unitInterval) : height X (mark x t) = t := by
  have eq := TopCat.coneHeight_coneCylinder_apply (TopCat.of X)
    (x, TopCat.I.homeomorph.{u}.symm t)
  exact (congrArg TopCat.I.homeomorph.{u} eq).trans (TopCat.I.homeomorph.{u}.apply_symm_apply t)

public theorem height_apex (X : Type u) [TopologicalSpace X] : height X (apex X) = 1 := by
  have eq := TopCat.coneHeight_conePoint_apply (TopCat.of X)
  exact (congrArg TopCat.I.homeomorph.{u} eq).trans TopCat.I.homeomorph_one.{u}

/-- **Uniform height collars generate the apex neighborhoods of a countably compact base.**
For a nonempty countably compact base, the neighborhood filter at the cone apex is
the pullback of the height neighborhood filter at the collapsed interval endpoint.

Source: Derived here for the quotient cone in A. Hatcher, *Algebraic Topology*, author's
online edition, Ch. 0, p. 9 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem uniform_collars [Nonempty X] [CountablyCompactSpace X] :
    𝓝 (apex X) = comap (height X) (𝓝 1) := by
  apply le_antisymm
  · apply tendsto_iff_comap.mp; rw [← height_apex X]; exact (height X).continuous.continuousAt
  · intro U hU
    -- A sequence of missed levels approaching one would accumulate above a base point.
    have disj : (1 : unitInterval) ∉ closure (height X '' Uᶜ) := by
      intro h; obtain ⟨t, ht, conv⟩ := mem_closure_iff_seq_limit.mp h
      choose z outside ez using ht
      choose p hp using fun n ↦ mark_quotient.surjective (z n)
      have levels (n) : (p n).2 = t n :=
        (height_mark (p n).1 (p n).2).symm.trans ((congrArg (height X) (hp n)).trans (ez n))
      obtain ⟨x, _, acc⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt
        (fun n ↦ (p n).1) (Eventually.of_forall fun _ ↦ mem_univ _)
      have pre : uncurry (mark (X := X)) ⁻¹' U ∈ 𝓝 (x, (1 : unitInterval)) :=
        mark_quotient.continuous.continuousAt (by change U ∈ 𝓝 (mark x 1); rwa [mark_top])
      obtain ⟨A, hA, B, hB, sub⟩ := mem_nhds_prod_iff.mp pre
      obtain ⟨n, h₁, h₂⟩ := ((mapClusterPt_iff_frequently.mp acc A hA).and_eventually
        (conv hB)).exists
      exact outside n (hp n ▸ sub (show p n ∈ A ×ˢ B from ⟨h₁, levels n ▸ h₂⟩))
    refine mem_comap.mpr ⟨(closure (height X '' Uᶜ))ᶜ,
      isClosed_closure.isOpen_compl.mem_nhds disj, ?_⟩
    intro p hp; by_contra hn; exact hp (subset_closure (mem_image_of_mem _ hn))

end ConeApex
end
