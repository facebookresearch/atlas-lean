/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/Topology/Homotopy/Lifting.lean` (Mathlib):
Copyright (c) 2025 Junyan Xu. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Junyan Xu
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Lifting
import MathlibExt.Topology.Covering.LiftingCriterion

/-!
# Deck transformations of normal and universal coverings

Let `p : E → X` be a covering map. This file relates Mathlib's deck transformation group `deck p`
to the fundamental group of `X`, through the monodromy action of `π₁(X, x)` on the fiber over `x`
and Mathlib's quotient coverings.

* `IsCoveringMap.monodromy_deck_smul`: deck transformations commute with monodromy.
* `IsCoveringMap.deck_eq_of_smul_eq`: if `E` is preconnected, a deck transformation is determined
  by the image of one point.
* `IsCoveringMap.isQuotientCoveringMap_deck` and `IsCoveringMap.isQuotientCoveringMap_deck_iff`:
  if `E` is preconnected, `p` is a quotient covering map for the action of `deck p` if and only if
  `p` is surjective and `deck p` acts transitively on every fiber.
* `IsCoveringMap.mem_range_mapOfEq_iff_monodromy_eq`: a loop at `x = p e` comes from a loop at `e`
  if and only if its monodromy fixes `e`; `IsCoveringMap.exists_monodromy_eq`: if `E` is
  path-connected, monodromy relates any two points of `E`.
* `IsCoveringMap.exists_deck_smul_eq_iff`: if `E` is path-connected and locally path-connected,
  there is a deck transformation sending `e₁` to `e₂` in the same fiber if and only if
  `p_* π₁(E, e₁) = p_* π₁(E, e₂)`.
* `IsCoveringMap.forall_exists_deck_smul_eq_iff_normal`: under the same hypotheses, `deck p` acts
  transitively on every fiber if and only if `p_* π₁(E, e)` is a normal subgroup of `π₁(X, p e)`.
* `IsCoveringMap.exists_deck_smul_eq`: if `E` is simply connected and locally path-connected,
  `deck p` acts transitively on every fiber.
* `IsCoveringMap.isQuotientCoveringMap_deck_of_normal` and
  `IsCoveringMap.isQuotientCoveringMap_deck_of_simplyConnectedSpace`: the two previous cases give
  quotient covering maps for the action of `deck p`, when `p` is surjective.
* `IsCoveringMap.quotientRangeMulEquivDeck` (with `quotientRangeMulEquivDeck_mk_smul`): for a
  surjective covering map with path-connected, locally path-connected `E` and normal
  `p_* π₁(E, e)`, the quotient `π₁(X, x) ⧸ p_* π₁(E, e)` is isomorphic to the opposite group of
  `deck p`.
* `IsCoveringMap.fundamentalGroupMulEquivDeck` (with `fundamentalGroupMulEquivDeck_smul`): for a
  surjective covering map with simply connected, locally path-connected `E`, `π₁(X, x)` is
  isomorphic to the opposite group of `deck p`.

The last two isomorphisms come from Mathlib's `IsQuotientCoveringMap.fundamentalGroupEquiv` and
`IsQuotientCoveringMap.fundamentalGroupToMulOpposite`, applied to the action of `deck p`. They send
a loop class `γ` to the deck transformation taking `e` to the monodromy of `γ` at `e`. The
opposite group appears because the fiber over `x` is identified with `deck p` through `e`, and
under this identification the monodromy of a loop becomes right multiplication.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3, Proposition 1.39.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Appendix C, Propositions C.21 and C.22.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Function Topology unitInterval

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

namespace IsCoveringMap

variable (hp : IsCoveringMap p)
include hp

/-- A deck transformation `g` commutes with monodromy: the monodromy of a class of paths
starting at `g • e` is `g` applied to its monodromy starting at `e`. -/
theorem monodromy_deck_smul (g : deck p) {x y : X} (γ : Path.Homotopic.Quotient x y)
    (e : p ⁻¹' {x}) :
    (hp.monodromy γ ⟨g • (e : E), (deck.proj_smul g (e : E)).trans e.2⟩ : E) =
      g • (hp.monodromy γ e : E) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  set Γ := hp.liftPath γ e (γ.source.trans e.2.symm)
  have hΓ : p ∘ Γ = γ := hp.liftPath_lifts _ _ _
  let gΓ : C(I, E) := (⟨(g : E ≃ₜ E), (g : E ≃ₜ E).continuous⟩ : C(E, E)).comp Γ
  have hgΓ : p ∘ gΓ = γ := by
    ext t
    exact (deck.proj_smul g (Γ t)).trans congr($hΓ t)
  have hgΓ0 : gΓ 0 = g • (e : E) := by
    change (g : E ≃ₜ E) (Γ 0) = _
    rw [hp.liftPath_zero]
    rfl
  rw [hp.monodromy_eq_apply_one hgΓ hgΓ0, hp.coe_monodromy_mk]
  rfl

omit hp in
/-- On a preconnected total space, a deck transformation of a covering map is determined by the
image of a single point. -/
theorem deck_eq_of_smul_eq [PreconnectedSpace E] (hp : IsCoveringMap p) {g g' : deck p} {e : E}
    (h : g • e = g' • e) : g = g' := by
  have := hp.eq_of_comp_eq (g₁ := (g : E ≃ₜ E)) (g₂ := (g' : E ≃ₜ E))
    (g : E ≃ₜ E).continuous (g' : E ≃ₜ E).continuous (by rw [deck.comp_eq, deck.comp_eq]) e h
  exact Subtype.ext (Homeomorph.ext (congrFun this))

/-- Let `p` be a surjective covering map with preconnected total space on whose fibers `deck p`
acts transitively. Then `p` is a quotient covering map for the action of `deck p`. -/
theorem isQuotientCoveringMap_deck [PreconnectedSpace E] (hsurj : Surjective p)
    (htrans : ∀ e₁ e₂ : E, p e₁ = p e₂ → ∃ g : deck p, g • e₁ = e₂) :
    IsQuotientCoveringMap p (deck p) :=
  (isQuotientCoveringMap_iff_isCoveringMap_and p (deck p)).2
    ⟨hp, hsurj, inferInstance, ⟨fun _ _ _ ↦ hp.deck_eq_of_smul_eq⟩, fun {e₁ e₂} ↦
      ⟨fun h ↦ htrans e₂ e₁ h.symm, fun ⟨g, hg⟩ ↦ hg ▸ deck.proj_smul g e₂⟩⟩

/-- Let `p` be a covering map with preconnected total space. Then `p` is a quotient covering map
for the action of `deck p` if and only if `p` is surjective and `deck p` acts transitively on every
fiber. -/
theorem isQuotientCoveringMap_deck_iff [PreconnectedSpace E] :
    IsQuotientCoveringMap p (deck p) ↔
      Surjective p ∧ ∀ e₁ e₂ : E, p e₁ = p e₂ → ∃ g : deck p, g • e₁ = e₂ := by
  refine ⟨fun h ↦ ⟨h.surjective, fun e₁ e₂ he ↦ ?_⟩, fun h ↦ hp.isQuotientCoveringMap_deck h.1 h.2⟩
  exact MulAction.mem_orbit_iff.1 (h.apply_eq_iff_mem_orbit.1 he.symm)

/-! ### Monodromy and the subgroups `p_* π₁(E, e)` -/

set_option backward.isDefEq.respectTransparency.types false in
/-- A loop class `γ` at `x` lies in the image of `π₁(E, e)` under `p`, for a point `e` of the fiber
over `x`, if and only if its monodromy fixes `e`. -/
theorem mem_range_mapOfEq_iff_monodromy_eq {x : X} (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    γ ∈ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range ↔
      hp.monodromy γ.asHom e = e := by
  constructor
  · rintro ⟨γ, rfl⟩
    exact hp.monodromy_eq_of_map_eq γ.asHom (by aesop (add simp FundamentalGroup.mapOfEq_apply))
  · intro h
    refine ⟨.of ((hp.liftPathQuotient γ.asHom e).cast rfl congr($(h.symm).val)), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.map_cast,
      IsCoveringMap.map_liftPathQuotient]
    aesop

/-- If `E` is path-connected, monodromy acts transitively: any two points `e` and `e'` of `E`
lying over `x` and `y` are related by the monodromy of some class of paths from `x` to `y`. -/
theorem exists_monodromy_eq [PathConnectedSpace E] {x y : X} (e : p ⁻¹' {x}) (e' : p ⁻¹' {y}) :
    ∃ γ : Path.Homotopic.Quotient x y, hp.monodromy γ e = e' := by
  let Γ : Path (e : E) (e' : E) := PathConnectedSpace.somePath _ _
  let γ : Path x y := (Γ.map hp.continuous).cast e.2.symm e'.2.symm
  exact ⟨⟦γ⟧, hp.monodromy_eq_of_map_eq (γ := ⟦γ⟧) (Γ := ⟦Γ⟧) rfl⟩

/-- Let `p` be a covering map with path-connected, locally path-connected total space, and let
`e₁` and `e₂` be points of the fiber over `x`. There is a continuous map `F : E → E` with
`F e₁ = e₂` and `p ∘ F = p` if and only if `p_* π₁(E, e₁) ≤ p_* π₁(E, e₂)` in `π₁(X, x)`. -/
private theorem exists_lift_iff_range_le [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    {x : X} {e₁ e₂ : E} (h₁ : p e₁ = x) (h₂ : p e₂ = x) :
    (∃ F : C(E, E), F e₁ = e₂ ∧ p ∘ F = p) ↔
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ h₁).range ≤
        (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ h₂).range := by
  subst h₁
  rw [show FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ rfl = FundamentalGroup.map _ e₁ from
    MonoidHom.ext fun _ ↦ CategoryTheory.Iso.refl_conj _]
  exact hp.exists_lift_iff_range_map_le (f := ⟨p, hp.continuous⟩) h₂

omit hp in
/-- For a covering map `p` with preconnected total space, let `F` and `G` be continuous maps with
`p ∘ F = p`, `p ∘ G = p`, `F e₁ = e₂` and `G e₂ = e₁`. Then some deck transformation sends `e₁`
to `e₂` (namely `F`, with inverse `G`). -/
private theorem exists_deck_smul_eq_of_lifts [PreconnectedSpace E] (hp : IsCoveringMap p)
    {e₁ e₂ : E} (F G : C(E, E)) (hF : p ∘ F = p) (hG : p ∘ G = p) (hF₁ : F e₁ = e₂)
    (hG₂ : G e₂ = e₁) : ∃ g : deck p, g • e₁ = e₂ := by
  have hGF : G ∘ F = id := hp.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id
    (by rw [← Function.comp_assoc, hG, hF, Function.comp_id]) e₁ (by simp [hF₁, hG₂])
  have hFG : F ∘ G = id := hp.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id
    (by rw [← Function.comp_assoc, hF, hG, Function.comp_id]) e₂ (by simp [hF₁, hG₂])
  let φ : E ≃ₜ E :=
    { toFun := F
      invFun := G
      left_inv := congrFun hGF
      right_inv := congrFun hFG
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  exact ⟨⟨φ, hF⟩, hF₁⟩

/-- Let `p` be a covering map with path-connected, locally path-connected total space, and let
`e₁` and `e₂` be points of the fiber over `x`. There is a deck transformation sending `e₁` to `e₂`
if and only if `p_* π₁(E, e₁) = p_* π₁(E, e₂)` as subgroups of `π₁(X, x)`. -/
theorem exists_deck_smul_eq_iff [PathConnectedSpace E] [LocallyPathConnectedSpace E] {x : X}
    (e₁ e₂ : p ⁻¹' {x}) :
    (∃ g : deck p, g • (e₁ : E) = e₂) ↔
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₁.2).range =
        (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₂.2).range := by
  constructor
  · rintro ⟨g, hg⟩
    have hg' : g⁻¹ • (e₂ : E) = e₁ := inv_smul_eq_iff.2 hg.symm
    exact le_antisymm
      ((hp.exists_lift_iff_range_le e₁.2 e₂.2).1 ⟨g.1, hg, deck.comp_eq g⟩)
      ((hp.exists_lift_iff_range_le e₂.2 e₁.2).1 ⟨g⁻¹.1, hg', deck.comp_eq g⁻¹⟩)
  · intro h
    obtain ⟨F, hF₁, hF⟩ := (hp.exists_lift_iff_range_le e₁.2 e₂.2).2 h.le
    obtain ⟨G, hG₂, hG⟩ := (hp.exists_lift_iff_range_le e₂.2 e₁.2).2 h.ge
    exact exists_deck_smul_eq_of_lifts hp F G hF hG hF₁ hG₂

/-- If `E` is path-connected and `deck p` acts transitively on the fiber over `x`, then it acts
transitively on every fiber. -/
private theorem forall_exists_deck_smul_eq_of_fiber [PathConnectedSpace E] {x : X}
    (htrans : ∀ e₁ e₂ : p ⁻¹' {x}, ∃ g : deck p, g • (e₁ : E) = e₂) (e₀ : p ⁻¹' {x}) :
    ∀ e₁ e₂ : E, p e₁ = p e₂ → ∃ g : deck p, g • e₁ = e₂ := by
  intro e₁ e₂ h
  obtain ⟨γ, hγ⟩ := hp.exists_monodromy_eq e₀ (⟨e₁, rfl⟩ : p ⁻¹' {p e₁})
  obtain ⟨e', he'⟩ := (hp.monodromy_bijective γ).2 (⟨e₂, h.symm⟩ : p ⁻¹' {p e₁})
  obtain ⟨g, hg⟩ := htrans e₀ e'
  refine ⟨g, ?_⟩
  have := hp.monodromy_deck_smul g γ e₀
  rw [hγ] at this
  have hge : (⟨g • (e₀ : E), (deck.proj_smul g (e₀ : E)).trans e₀.2⟩ : p ⁻¹' {x}) = e' :=
    Subtype.ext hg
  rw [hge, he'] at this
  exact this.symm

/-- Let `p` be a covering map with path-connected, locally path-connected total space, and let `e`
be a point of the fiber over `x`. Then `deck p` acts transitively on every fiber of `p` if and only
if `p_* π₁(E, e)` is a normal subgroup of `π₁(X, x)`. -/
theorem forall_exists_deck_smul_eq_iff_normal [PathConnectedSpace E]
    [LocallyPathConnectedSpace E] {x : X} (e : p ⁻¹' {x}) :
    (∀ e₁ e₂ : E, p e₁ = p e₂ → ∃ g : deck p, g • e₁ = e₂) ↔
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range.Normal := by
  -- The subgroup is the stabilizer of `e` for the monodromy action.
  let := hp.fundamentalGroupMulAction x
  have hstab (e' : p ⁻¹' {x}) : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e'.2).range =
      MulAction.stabilizer (FundamentalGroup X x) e' :=
    Subgroup.ext (hp.mem_range_mapOfEq_iff_monodromy_eq e')
  have hsmul (e' : p ⁻¹' {x}) : ∃ γ : FundamentalGroup X x, γ • e = e' :=
    (hp.exists_monodromy_eq e e').imp' .of fun _ ↦ id
  rw [hstab, Subgroup.normal_iff_map_conj_eq]
  constructor
  · intro htrans γ
    obtain ⟨g, hg⟩ := htrans e (γ • e : p ⁻¹' {x}) (e.2.trans (γ • e).2.symm)
    have h := (hp.exists_deck_smul_eq_iff e (γ • e)).1 ⟨g, hg⟩
    rw [hstab, hstab, MulAction.stabilizer_smul_eq_stabilizer_map_conj] at h
    exact h.symm
  · intro hN
    refine hp.forall_exists_deck_smul_eq_of_fiber (fun e₁ e₂ ↦ ?_) e
    obtain ⟨γ₁, rfl⟩ := hsmul e₁
    obtain ⟨γ₂, rfl⟩ := hsmul e₂
    rw [hp.exists_deck_smul_eq_iff, hstab, hstab,
      MulAction.stabilizer_smul_eq_stabilizer_map_conj,
      MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    exact (hN γ₁).trans (hN γ₂).symm

/-! ### Universal coverings -/

omit hp in
/-- If the total space `E` of a covering map is simply connected and locally path-connected, then
`deck p` acts transitively on every fiber. -/
theorem exists_deck_smul_eq [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {e₁ e₂ : E} (h : p e₁ = p e₂) : ∃ g : deck p, g • e₁ = e₂ := by
  obtain ⟨F, hF, -⟩ := hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e₁ e₂ h.symm
  obtain ⟨G, hG, -⟩ := hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e₂ e₁ h
  exact exists_deck_smul_eq_of_lifts hp F G hF.2 hG.2 hF.1 hG.1

/-! ### Fundamental groups and deck groups -/

/-- A surjective covering map with path-connected, locally path-connected total space and normal
subgroup `p_* π₁(E, e)` is a quotient covering map for the action of `deck p`. -/
theorem isQuotientCoveringMap_deck_of_normal [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hsurj : Surjective p) {x : X} (e : p ⁻¹' {x})
    (hN : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range.Normal) :
    IsQuotientCoveringMap p (deck p) :=
  hp.isQuotientCoveringMap_deck hsurj ((hp.forall_exists_deck_smul_eq_iff_normal e).2 hN)

/-- Let `p` be a surjective covering map with path-connected, locally path-connected total space,
and let `e` be a point of the fiber over `x` such that `p_* π₁(E, e)` is normal in `π₁(X, x)`.
Then `π₁(X, x) ⧸ p_* π₁(E, e)` is isomorphic to the opposite group of `deck p`. -/
noncomputable def quotientRangeMulEquivDeck [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hsurj : Surjective p) {x : X} (e : p ⁻¹' {x})
    [hN : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range.Normal] :
    FundamentalGroup X x ⧸ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range ≃*
      (deck p)ᵐᵒᵖ :=
  have hq := hp.isQuotientCoveringMap_deck_of_normal hsurj e hN
  (QuotientGroup.quotientMulEquivOfEq (by
      rw [hq.ker_fundamentalGroupToMulOpposite e, hq.ker_monodromyPerm e])).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (hq.fundamentalGroupToMulOpposite_surjective e))

/-- The deck transformation corresponding to the class of a loop `γ` under
`IsCoveringMap.quotientRangeMulEquivDeck` sends `e` to the monodromy of `γ` at `e`. -/
theorem quotientRangeMulEquivDeck_mk_smul [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hsurj : Surjective p) {x : X} (e : p ⁻¹' {x})
    [hN : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range.Normal]
    (γ : FundamentalGroup X x) :
    (hp.quotientRangeMulEquivDeck hsurj e (QuotientGroup.mk γ)).unop • (e : E) =
      hp.monodromy γ.asHom e :=
  (hp.isQuotientCoveringMap_deck_of_normal hsurj e hN).unop_fundamentalGroupToMulOpposite_smul

/-- A surjective covering map with simply connected, locally path-connected total space is a
quotient covering map for the action of `deck p`. -/
theorem isQuotientCoveringMap_deck_of_simplyConnectedSpace [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (hsurj : Surjective p) : IsQuotientCoveringMap p (deck p) :=
  hp.isQuotientCoveringMap_deck hsurj fun _ _ h ↦ hp.exists_deck_smul_eq h

/-- Let `p` be a surjective covering map with simply connected, locally path-connected total
space. For any point `e` of the fiber over `x`, `π₁(X, x)` is isomorphic to the opposite group of
`deck p`; the isomorphism sends a loop class `γ` to the deck transformation sending `e` to the
monodromy of `γ` at `e`. -/
noncomputable def fundamentalGroupMulEquivDeck [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (hsurj : Surjective p) {x : X} (e : p ⁻¹' {x}) :
    FundamentalGroup X x ≃* (deck p)ᵐᵒᵖ :=
  (hp.isQuotientCoveringMap_deck_of_simplyConnectedSpace hsurj).fundamentalGroupEquiv e

/-- The deck transformation corresponding to a loop class `γ` under
`IsCoveringMap.fundamentalGroupMulEquivDeck` sends `e` to the monodromy of `γ` at `e`. -/
theorem fundamentalGroupMulEquivDeck_smul [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (hsurj : Surjective p) {x : X} (e : p ⁻¹' {x})
    (γ : FundamentalGroup X x) :
    (hp.fundamentalGroupMulEquivDeck hsurj e γ).unop • (e : E) = hp.monodromy γ.asHom e :=
  (hp.isQuotientCoveringMap_deck_of_simplyConnectedSpace hsurj)
    |>.unop_fundamentalGroupToMulOpposite_smul

end IsCoveringMap
