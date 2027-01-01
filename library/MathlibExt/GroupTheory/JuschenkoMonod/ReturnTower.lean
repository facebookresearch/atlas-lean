/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.ShiftSystem
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.InductiveDimension.Functions

/-! # Clopen towers with distinct positive return times

A nonidentity homeomorphism displaces a clopen neighborhood of a point it moves. Two
positive returns of that point under the Thue–Morse shift give three disjoint tower levels
inside that neighborhood. The return times need not be consecutive.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set SymbolicDynamics.FullShift
variable {X : Type*} [TopologicalSpace X] [TotallySeparatedSpace X]

/-- A continuous map that moves a point in a totally separated space displaces a clopen
neighborhood of that point. -/
theorem exists_displaced_clopen {f : X → X} (hf : Continuous f) {x : X} (hm : x ≠ f x) :
    ∃ W : Set X, IsClopen W ∧ x ∈ W ∧ ∀ u ∈ W, f u ∉ W := by
  obtain ⟨C, hC, hxC, hfC⟩ := exists_isClopen_of_totally_separated hm
  exact ⟨C ∩ f ⁻¹' Cᶜ, hC.inter (hC.compl.preimage hf), ⟨hxC, hfC⟩, fun _ hu hv => hu.2 hv.1⟩

private theorem three_neighborhoods {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ A B C : Set X, IsClopen A ∧ IsClopen B ∧ IsClopen C ∧ x ∈ A ∧ y ∈ B ∧ z ∈ C ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  obtain ⟨P, hP, hxP, hyP⟩ := exists_isClopen_of_totally_separated hxy
  obtain ⟨Q, hQ, hxQ, hzQ⟩ := exists_isClopen_of_totally_separated hxz
  obtain ⟨R, hR, hyR, hzR⟩ := exists_isClopen_of_totally_separated hyz
  exact ⟨P ∩ Q, Pᶜ ∩ R, Qᶜ ∩ Rᶜ, hP.inter hQ, hP.compl.inter hR, hQ.compl.inter hR.compl,
    ⟨hxP, hxQ⟩, ⟨hyP, hyR⟩, ⟨hzQ, hzR⟩, Set.disjoint_left.mpr (fun _ ha hb => hb.1 ha.1),
    Set.disjoint_left.mpr (fun _ ha hc => hc.1 ha.2),
    Set.disjoint_left.mpr (fun _ hb hc => hc.2 hb.2)⟩

/-- For homeomorphisms `f` and `g` of a totally separated space, if the three points `x, f x, g x`
are distinct and belong to a clopen `W`, there is a clopen neighborhood `V` of `x` such that
`V`, `f '' V`, and `g '' V` are pairwise disjoint subsets of `W`. -/
theorem clopenTowerOfReturns (f g : X ≃ₜ X) {W : Set X} (hW : IsClopen W) {x : X}
    (hx : x ∈ W) (hfx : f x ∈ W) (hgx : g x ∈ W) (hnf : x ≠ f x) (hng : x ≠ g x)
    (hnfg : f x ≠ g x) : ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ Disjoint V (f '' V) ∧
      Disjoint V (g '' V) ∧ Disjoint (f '' V) (g '' V) ∧ V ∪ f '' V ∪ g '' V ⊆ W := by
  obtain ⟨A, B, C, hA, hB, hC, hxA, hxB, hxC, hAB, hAC, hBC⟩ := three_neighborhoods hnf hng hnfg
  let V := (W ∩ A) ∩ (f ⁻¹' (W ∩ B) ∩ g ⁻¹' (W ∩ C))
  have hfB : f '' V ⊆ B := by rintro _ ⟨y, hy, rfl⟩; exact hy.2.1.2
  have hgC : g '' V ⊆ C := by rintro _ ⟨y, hy, rfl⟩; exact hy.2.2.2
  refine ⟨V, (hW.inter hA).inter (((hW.inter hB).preimage f.continuous).inter
    ((hW.inter hC).preimage g.continuous)), ⟨⟨hx, hxA⟩, ⟨hfx, hxB⟩, hgx, hxC⟩,
    hAB.mono (fun _ hy => hy.1.2) hfB, hAC.mono (fun _ hy => hy.1.2) hgC, hBC.mono hfB hgC, ?_⟩
  rintro _ ((hv | ⟨y, hy, rfl⟩) | ⟨z, hz, rfl⟩)
  · exact hv.1.1
  · exact hy.2.1.1
  · exact hz.2.2.1

/-- Each nonidentity homeomorphism of the Thue–Morse space displaces a nonempty three-level
clopen tower, whose levels occur at strictly increasing integer times `0 < a < b`. -/
theorem exists_displacedReturnTower (h : thueMorseSubshift.carrier ≃ₜ thueMorseSubshift.carrier)
    (hne : h ≠ 1) : ∃ (a b : ℤ) (V : Set thueMorseSubshift.carrier), 0 < a ∧ a < b ∧
    IsClopen V ∧ V.Nonempty ∧ Disjoint V (restrictedShift thueMorseSubshift a '' V) ∧
    Disjoint V (restrictedShift thueMorseSubshift b '' V) ∧
    Disjoint (restrictedShift thueMorseSubshift a '' V) (restrictedShift thueMorseSubshift b '' V) ∧
    let A := V ∪ restrictedShift thueMorseSubshift a '' V ∪ restrictedShift thueMorseSubshift b '' V
    Disjoint A (h '' A) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, x ≠ h x := by
    by_contra! hc
    exact hne (Homeomorph.ext fun x => (hc x).symm)
  obtain ⟨W, hW, hxW, hd⟩ := exists_displaced_clopen h.continuous hx
  obtain ⟨a, ha, hax⟩ := thueMorseSubshift_return x hW.isOpen ⟨x, hxW⟩ 1
  obtain ⟨b, hb, hbx⟩ := thueMorseSubshift_return x hW.isOpen ⟨x, hxW⟩ (a + 1)
  have inj : Function.Injective (fun n : ℤ => restrictedShift thueMorseSubshift n x) := by
    intro i j hij
    apply thueMorseOrbit_injective x
    simpa only [orbitPoint, restrictedShift_zpow] using hij
  have hzero : restrictedShift thueMorseSubshift 0 x = x :=
    Subtype.ext (SymbolicDynamics.FullShift.shift_zero _)
  obtain ⟨V, hc, hxV, d₁, d₂, d₃, hsub⟩ := clopenTowerOfReturns
    (restrictedShift thueMorseSubshift a)
    (restrictedShift thueMorseSubshift b) hW hxW hax hbx
    (by simpa only [hzero] using inj.ne (show (0 : ℤ) ≠ a by omega))
    (by simpa only [hzero] using inj.ne (show (0 : ℤ) ≠ b by omega))
    (inj.ne (show a ≠ b by omega))
  refine ⟨a, b, V, by omega, by omega, hc, ⟨x, hxV⟩, d₁, d₂, d₃, Set.disjoint_left.mpr ?_⟩
  rintro _ hy ⟨z, hz, rfl⟩
  exact hd z (hsub hz) (hsub hy)

end MathlibExt.GroupTheory.JuschenkoMonod
