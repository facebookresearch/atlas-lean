/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Covering.LiftingCriterion
public import MathlibExt.Topology.Homotopy.Contractible
public import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic

/-! # Null maps to a space with a contractible universal cover

The private disk quotient for absolute CW complexes is adapted from ATLAS #31757,
`Topology/CWComplex/LocallyPathConnected.lean`.
-/
noncomputable section
open Set Metric Function Topology ContinuousMap
open scoped unitInterval
namespace NullifyingCover
variable {A E Y : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace Y]
variable (p : C(E, Y)) (hp : IsCoveringMap p) (f : C(A, Y)) (a : A)

private lemma lift_null [ContractibleSpace E] {l : C(A, E)} (h : p.comp l = f) :
    f.Nullhomotopic := by
  subst f
  have hh : l.Nullhomotopic := ⟨(id_nullhomotopic E).choose,
    ContinuousMap.homotopic_of_contractible_codomain _ _⟩
  exact hh.comp_right p

include hp in
private lemma lift_of_null (e : p ⁻¹' {f a}) (hn : f.Nullhomotopic) :
    ∃ l : C(A, E), p.comp l = f := by
  obtain ⟨y, ⟨H⟩⟩ := hn
  let track := H.evalAt a
  let z := hp.liftPath track.toContinuousMap e.val (track.source.trans e.2.symm) 1
  have hz : p z = y := (congrFun (hp.liftPath_lifts ..) 1).trans track.target
  let K := H.symm
  have h₀ (x : A) : K (0, x) = p ((ContinuousMap.const A z) x) := (K.apply_zero x).trans hz.symm
  let L := hp.liftHomotopy K.toContinuousMap (ContinuousMap.const A z) h₀
  let l := L.comp ((ContinuousMap.const A (1 : I)).prodMk (ContinuousMap.id A))
  refine ⟨l, ContinuousMap.ext fun x ↦ ?_⟩
  exact (congrFun (hp.liftHomotopy_lifts K.toContinuousMap (ContinuousMap.const A z) h₀)
    (1, x)).trans (K.apply_one x)

include hp in
/-- **Lifting to a contractible cover detects a free nullhomotopy.**
For any continuous map with a point whose image has a lift, the map is nullhomotopic
if and only if it admits a continuous lift to the contractible covering space. Here the
source need not be locally path-connected; the lift is not required to take a specified
value at the marked point.

Source: Derived here, using the covering homotopy property, Proposition 1.30, p. 60, of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition, PDF
dated 26 October 2022, for the null statement posed as an exercise there in §1.B, Exercise 2, p. 96
(not read; unverified). -/
public theorem null_iff_lift [ContractibleSpace E] (e : p ⁻¹' {f a}) :
    f.Nullhomotopic ↔ ∃ l : C(A, E), p.comp l = f :=
  ⟨lift_of_null p hp f a e, fun ⟨_, h⟩ ↦ lift_null p f h⟩

include hp in
/-- **A map to a space with contractible cover is null exactly when it kills all loops.**
Let a path-connected, locally path-connected space map continuously to the base of a
covering with contractible total space. At a point with a specified lift of its image,
the map is freely nullhomotopic if and only if its induced fundamental-group map is trivial.

Source: Derived here, using the lifting criterion, Proposition 1.33, pp. 61–62, of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition, PDF
dated 26 October 2022, for the null statement posed as an exercise there in §1.B, Exercise 2, p. 96
(not read; unverified). -/
public theorem null_iff [ContractibleSpace E] [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    (e : p ⁻¹' {f a}) : f.Nullhomotopic ↔ FundamentalGroup.map f a = 1 := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := (null_iff_lift p hp f a e).mp h
    have he : p (l a) = f a := DFunLike.congr_fun hl a
    have inc := hp.range_map_le_of_lift he (F := l) rfl (congrArg DFunLike.coe hl)
    apply MonoidHom.range_eq_bot_iff.mp
    refine le_bot_iff.mp (inc.trans ?_)
    rintro _ ⟨γ, rfl⟩; rw [Subsingleton.elim γ 1, map_one]; exact Subgroup.one_mem _
  · intro h
    have s : (FundamentalGroup.map f a).range ≤ (FundamentalGroup.mapOfEq p e.2).range := by
      rw [MonoidHom.range_eq_bot_iff.mpr h]; exact bot_le
    obtain ⟨l, _, hl⟩ := (hp.exists_lift_iff_range_map_le e.2).mpr s
    exact lift_null p f (ContinuousMap.ext (congrFun hl))

private lemma cw_local (X : Type*) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] : LocallyPathConnectedSpace X := by
  let C : Set X := univ
  let D (n : ℕ) := closedBall (0 : Fin n → ℝ) 1
  let φ (n : ℕ) (j : Topology.CWComplex.cell C n) : D n → X :=
    fun z ↦ Topology.CWComplex.map n j z.val
  have cont (n : ℕ) (j : Topology.CWComplex.cell C n) : Continuous (φ n j) :=
    (Topology.CWComplex.continuousOn n j).domRestrict
  let g : (Σ i : (Σ n, Topology.CWComplex.cell C n), D i.1) → X := fun ⟨⟨n, j⟩, z⟩ ↦ φ n j z
  have cover : Surjective g := by
    intro x
    have hx : x ∈ ⋃ n, ⋃ j : Topology.CWComplex.cell C n, Topology.CWComplex.closedCell
      (C := C) n j := by
      exact (congrArg (x ∈ ·) (Topology.CWComplex.union (C := C))).mpr (mem_univ x)
    obtain ⟨n, j, z, hz, eq⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨⟨n, j⟩, ⟨z, hz⟩⟩, eq⟩
  have q : IsQuotientMap g := by
    refine isQuotientMap_iff_isClosed.mpr ⟨cover, fun s ↦ ⟨fun hs ↦ hs.preimage
      (continuous_sigma fun ⟨n, j⟩ ↦ cont n j), fun hs ↦ ?_⟩⟩
    apply (CWComplex.closed C s (subset_univ _)).mpr
    intro n j
    have part : IsClosed ((φ n j) ⁻¹' s) := isClosed_sigma_iff.mp hs ⟨n, j⟩
    have ran : range (φ n j) = Topology.CWComplex.closedCell (C := C) n j := by
      ext x; constructor
      · rintro ⟨z, rfl⟩; exact ⟨z, z.2, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
    rw [← ran, ← image_preimage_eq_inter_range]
    exact (part.isCompact.image (cont n j)).isClosed
  let (i : Σ n, Topology.CWComplex.cell C n) : LocallyPathConnectedSpace (D i.1) :=
    (convex_closedBall (0 : Fin i.1 → ℝ) 1).locallyPathConnectedSpace
  exact q.locallyPathConnectedSpace

include p hp in
/-- **Null maps from a connected CW complex to a geometric K(G, 1).**
Let a connected Hausdorff CW complex have a marked point, and suppose every homomorphism
from its fundamental group to $G$ is trivial. Every map to a path-connected space with a
contractible universal cover and fundamental group $G$ is nullhomotopic.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition, PDF
dated 26 October 2022, §1.B, Exercise 2, p. 96; the geometric definition of $K(G, 1)$ is on p. 87
(not read; unverified). -/
public theorem cw_null [ContractibleSpace E] [T2Space A] [ConnectedSpace A]
    [CWComplex (univ : Set A)] [PathConnectedSpace Y] {G : Type*} [Group G]
    (y : Y) (group : FundamentalGroup Y y ≃* G) (kill : ∀ h : FundamentalGroup A a →* G, h = 1) :
    f.Nullhomotopic := by
  have : LocallyPathConnectedSpace A := cw_local A
  have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨e, he⟩ := hp.comp_subtypeVal_pathComponent_surjective (id_nullhomotopic E).choose (f a)
  let t := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (f a) y)
  let iso := t.trans group
  apply (null_iff p hp f a ⟨e.val, he⟩).mpr
  apply MonoidHom.ext; intro γ; apply iso.injective
  exact (DFunLike.congr_fun (kill (iso.toMonoidHom.comp (FundamentalGroup.map f a))) γ).trans
    iso.map_one.symm

end NullifyingCover
end
