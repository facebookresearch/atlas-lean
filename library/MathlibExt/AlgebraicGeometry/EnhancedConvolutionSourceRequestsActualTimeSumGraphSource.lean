/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BorderedRealTimeModels

/-!
# Properness of the finite time-sum graph projection

For an R1 (preregular) base `M`, the closure of the finite real addition graph over `M` stays
on the closed locus where the target base coordinate specializes to the source one. Properness
of the source projection then follows from the ultrafilter criterion, because the last factor
`EReal` is compact. No extension of addition to opposite infinities is needed. The Hausdorff
base of the cited setting is the special case `[T2Space M]`. Over a Hausdorff base, the fiber
over finite times is the single computed sum.

## References

* Andrea D’Agnolo and Masaki Kashiwara, *Riemann-Hilbert correspondence for holonomic D-modules*,
  Publ. Math. Inst. Hautes Études Sci. **123** (2016), 69–197.
  Definition 3.2.1 gives the graph-properness criterion; the time sum is the map `μ` in (4.1.1)
  following Notation 4.1.1, used in Definition 4.1.2.
  https://doi.org/10.1007/s10240-015-0076-y
-/

set_option autoImplicit false
public section

namespace MathlibExt.AlgebraicGeometry.BorderedRealTimeModels

open Set Topology
open BorderedRealSpaceModels EnhancedIndQuotientModels

/-- **Finite time-sum fiber.** Over two finite real times at a point of a Hausdorff base,
the fiber of the graph closure consists of the same base point with the sum of those times. -/
theorem timeSumGraphClosure_finite_fiber (M : TopCat.{0}) [T2Space M] (m : M) (t₁ t₂ : ℝ) :
    (fun y : M × EReal ↦ ((m, ((t₁ : EReal), (t₂ : EReal))), y)) ⁻¹'
        graphClosure (doubleTimeSpace M) (enhancedSpace M) (timeSumInterior M) =
      {(m, ((t₁ + t₂ : ℝ) : EReal))} := by
  let f : (doubleTimeSpace M).openSet → M × EReal := fun x ↦ (timeSumInterior M x).val
  have hVal : Continuous (Subtype.val : (enhancedSpace M).openSet → (enhancedSpace M).ambient) :=
    continuous_subtype_val
  have hf : Continuous f := hVal.comp (timeSumInterior M).hom.continuous
  let e : (doubleTimeSpace M).openSet × (M × EReal) → (M × (EReal × EReal)) × (M × EReal) :=
    Prod.map Subtype.val id
  have he : IsOpenEmbedding e :=
    (doubleTimeSpace M).openSet.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have hGraph : f.graph = range (fun x ↦ (x, f x)) := by
    ext ⟨x, y⟩
    simp only [Function.mem_graph, mem_range, Prod.mk.injEq, exists_eq_left]
  have hImage : e '' f.graph = range (fun x : (doubleTimeSpace M).openSet ↦ (x.val, f x)) := by
    rw [hGraph, ← range_comp]
    rfl
  have hPullback : e ⁻¹' graphClosure (doubleTimeSpace M) (enhancedSpace M) (timeSumInterior M) =
      f.graph := calc
    _ = e ⁻¹' closure (e '' f.graph) := congrArg (fun s ↦ e ⁻¹' closure s) hImage.symm
    _ = _ := he.isOpenMap.preimage_closure_image he.isEmbedding.injective he.continuous _
      hf.isClosed_graph
  let x : (doubleTimeSpace M).openSet :=
    ⟨(m, ((t₁ : EReal), (t₂ : EReal))), trivial,
      ⟨EReal.bot_lt_coe t₁, EReal.coe_lt_top t₁⟩, ⟨EReal.bot_lt_coe t₂, EReal.coe_lt_top t₂⟩⟩
  have hx : f x = (m, ((t₁ + t₂ : ℝ) : EReal)) := by
    change (m, (↑((t₁ : EReal).toReal + (t₂ : EReal).toReal) : EReal)) = _
    rw [EReal.toReal_coe, EReal.toReal_coe]
  change (fun y : M × EReal ↦ (x, y)) ⁻¹'
    (e ⁻¹' graphClosure (doubleTimeSpace M) (enhancedSpace M) (timeSumInterior M)) = _
  rw [hPullback]
  ext y
  simp only [mem_preimage, Function.mem_graph, mem_singleton_iff, hx, eq_comm]

/-- Graph properness of the computed finite real sum over an actual R1 (preregular) base.
The Hausdorff base of the cited setting is the special case `[T2Space M]`, since every
Hausdorff space is R1. -/
theorem actual_time_sum_graph_source (M : TopCat.{0}) [R1Space M] : TimeSumGraphSource M := by
  constructor
  let B := M × (EReal × EReal)
  let G : Set (B × (M × EReal)) := graphClosure (doubleTimeSpace M) (enhancedSpace M)
    (timeSumInterior M)
  have hClosed : IsClosed G := isClosed_closure
  have hSpecClosed : IsClosed {p : B × (M × EReal) | p.2.1 ⤳ p.1.1} :=
    isClosed_setOfPred_specializes.preimage
      ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))
  have hSpec : G ⊆ {p : B × (M × EReal) | p.2.1 ⤳ p.1.1} := by
    refine closure_minimal ?_ hSpecClosed
    rintro _ ⟨x, rfl⟩
    exact specializes_rfl
  rw [isProperMap_iff_ultrafilter]
  refine ⟨continuous_fst.comp continuous_subtype_val, ?_⟩
  intro 𝒰 b hb
  change Filter.Tendsto (fun p : graphClosure (doubleTimeSpace M) (enhancedSpace M)
    (timeSumInterior M) ↦ p.val.1) 𝒰 (𝓝 b) at hb
  obtain ⟨s, -, hs⟩ := isCompact_univ.ultrafilter_le_nhds
    (𝒰.map (fun p : graphClosure (doubleTimeSpace M) (enhancedSpace M)
      (timeSumInterior M) ↦ p.val.2.2)) (by simp)
  have h3 : Filter.Tendsto (fun p : graphClosure (doubleTimeSpace M) (enhancedSpace M)
      (timeSumInterior M) ↦ p.val.2.2) 𝒰 (𝓝 s) := hs
  have h1 : Filter.Tendsto (fun p : graphClosure (doubleTimeSpace M) (enhancedSpace M)
      (timeSumInterior M) ↦ p.val.1.1) 𝒰 (𝓝 b.1) :=
    (continuous_fst.tendsto b).comp hb
  have h2 : Filter.Tendsto (fun p : graphClosure (doubleTimeSpace M) (enhancedSpace M)
      (timeSumInterior M) ↦ p.val.2.1) 𝒰 (𝓝 b.1) := by
    rw [(nhds_basis_opens b.1).tendsto_right_iff]
    rintro U ⟨hbU, hU⟩
    filter_upwards [h1 (hU.mem_nhds hbU)] with p hp
    exact (hSpec p.property).mem_open hU hp
  have hT : Filter.Tendsto (fun p : graphClosure (doubleTimeSpace M) (enhancedSpace M)
      (timeSumInterior M) ↦ p.val) 𝒰 (𝓝 (b, (b.1, s))) :=
    hb.prodMk_nhds (h2.prodMk_nhds h3)
  have hq : (b, (b.1, s)) ∈ G :=
    hClosed.mem_of_tendsto hT (Filter.Eventually.of_forall fun p ↦ p.property)
  refine ⟨⟨(b, (b.1, s)), hq⟩, rfl, ?_⟩
  exact tendsto_subtype_rng.mpr hT

end MathlibExt.AlgebraicGeometry.BorderedRealTimeModels
