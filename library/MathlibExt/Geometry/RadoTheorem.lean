/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Radó's theorem on Riemann surfaces (Tibor Radó, 1925)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit 38361be884302c7edce1908c4aef8296eb2cb27e,
module `LeanEval.Geometry.RadoTheorem` — rado_riemannSurface
(manifest `manifests/problems/rado_riemannSurface.toml`, rev 1, submitter Junyan Xu,
status archived) — distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted the `@[eval_problem]` theorem via `theorem_wanted`
and placed it in `MathlibExt.Geometry.RadoTheoremWanted`, then proved it here.
Mathematical statements are unchanged. Source: John Hamal Hubbard,
*Teichmüller theory and applications to geometry, topology, and dynamics. Vol. 1*, §1.3.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Connected.LocallyConnected
import MathlibExt.Analysis.Complex.ContinuousSubharmonic
import MathlibExt.Analysis.Complex.NormalFamilies
import MathlibExt.Analysis.Complex.HarmonicConjugateSimplyConnected
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

/-!
# Radó's theorem on Riemann surfaces

`MathlibExt.Geometry.RadoTheoremWanted.Geometry.rado_riemannSurface` states that a connected
Hausdorff surface with complex charts and holomorphic transition maps is second countable.

The proof constructs a nonconstant harmonic function on the complement of a closed chart disk
by Poisson replacement. Local harmonic conjugates give a covering with a map to the complex
plane whose fibers are discrete. A countable basis on one connected component descends to
the complement. The original chart covers the remaining closed disk.

The argument follows Cipriana Anghel and Rareș Stan, *Uniformization of Riemann surfaces
revisited*, §2–§3 (Theorem 7) and Appendices A–C (arXiv:2008.12189v2).
-/

open Set Filter Metric TopologicalSpace Topology InnerProductSpace
open scoped Manifold Laplacian

namespace MathlibExt.Geometry.RadoTheoremWanted.Geometry

private theorem countable_components_meeting {Y : Type*} [TopologicalSpace Y]
    [LocallyConnectedSpace Y] {V U : Set Y} (hU : IsOpen U) [SeparableSpace V] :
    {C : Set Y | (∃ x ∈ U, C = connectedComponentIn U x) ∧ (C ∩ V).Nonempty}.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun C ↦ (Subtype.val : V → Y) ⁻¹' C)
    ?_ ?_ ?_
  · intro C hC D hD hne
    obtain ⟨x, _, rfl⟩ := hC.1
    obtain ⟨y, _, rfl⟩ := hD.1
    refine Set.disjoint_left.mpr fun z hzC hzD ↦ hne ?_
    exact (connectedComponentIn_eq (show z.val ∈ _ from hzC)).trans
      (connectedComponentIn_eq (show z.val ∈ _ from hzD)).symm
  · rintro C ⟨⟨x, _, rfl⟩, _⟩
    exact hU.connectedComponentIn.preimage continuous_subtype_val
  · rintro C ⟨_, z, hzC, hzV⟩
    exact ⟨⟨z, hzV⟩, hzC⟩

private theorem secondCountable_of_isolatedFibers {Y Z : Type*}
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [LocallyConnectedSpace Y]
    [LocallyCompactSpace Y] [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    {f : Y → Z} (hf : Continuous f)
    (h : ∀ x : Y, ∃ V : Set Y, IsOpen V ∧ x ∈ V ∧ SecondCountableTopology V ∧
      ∀ y ∈ V, f y = f x → y = x) : SecondCountableTopology Y := by
  classical
  let B := countableBasis Z
  have hb := isBasis_countableBasis Z
  let G : Set (Set Y) := {C | SecondCountableTopology C ∧
    ∃ U ∈ B, ∃ x ∈ f ⁻¹' U, C = connectedComponentIn (f ⁻¹' U) x}
  have hopen : ∀ C ∈ G, IsOpen C := by
    rintro C ⟨_, U, hU, x, _, rfl⟩
    exact (hb.isOpen hU |>.preimage hf).connectedComponentIn
  have hcover : ∀ x : Y, ∃ C ∈ G, x ∈ C := by
    intro x
    obtain ⟨V, hv, hx, hV, hinj⟩ := h x
    obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_subset hv hx
    have hc : IsCompact (f '' frontier K) :=
      (hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset).image hf
    have hxnot : f x ∈ (f '' frontier K)ᶜ := by
      rintro ⟨y, hy, hyx⟩
      have he := hinj y (hKV (hK.isClosed.frontier_subset hy)) hyx
      exact (hK.isClosed.frontier_eq ▸ hy).2 (he.symm ▸ hxK)
    obtain ⟨U, hUB, hxU, hU⟩ := hb.exists_subset_of_mem_open hxnot hc.isClosed.isOpen_compl
    let C := connectedComponentIn (f ⁻¹' U) x
    have hxC : x ∈ C := mem_connectedComponentIn hxU
    have hCK : C ⊆ interior K :=
      isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
        isOpen_interior ⟨x, hxC, hxK⟩ fun y ⟨hyK, hyC⟩ ↦ by
          by_contra hyI
          have hyB : y ∈ frontier K := hK.isClosed.frontier_eq.symm ▸
            ⟨closure_minimal interior_subset hK.isClosed hyK, hyI⟩
          exact hU (connectedComponentIn_subset (f ⁻¹' U) x hyC) ⟨y, hyB, rfl⟩
    let : SecondCountableTopology V := hV
    have : SecondCountableTopology C :=
      (Topology.IsEmbedding.inclusion
        (hCK.trans (interior_subset.trans hKV))).secondCountableTopology
    exact ⟨C, ⟨this, U, hUB, x, hxU, rfl⟩, hxC⟩
  have hneighbors {C : Set Y} (hC : C ∈ G) :
      {D ∈ G | (D ∩ C).Nonempty}.Countable := by
    let : SecondCountableTopology C := hC.1
    refine ((countable_countableBasis Z).biUnion fun U hU ↦
      countable_components_meeting (V := C) ((hb.isOpen hU).preimage hf)).mono ?_
    rintro D ⟨⟨_, U, hU, x, hx, rfl⟩, hDC⟩
    exact mem_iUnion₂.mpr ⟨U, hU, ⟨⟨x, hx, rfl⟩, hDC⟩⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  obtain ⟨C, hC, hx⟩ := hcover x
  let A : ℕ → Set (Set Y) := Nat.rec {C} (fun _ S ↦ ⋃ D ∈ S, {E ∈ G | (E ∩ D).Nonempty})
  have hA : ∀ n, (A n).Countable ∧ A n ⊆ G := by
    intro n
    induction n with
    | zero => exact ⟨countable_singleton _, singleton_subset_iff.mpr hC⟩
    | succ n ih =>
      refine ⟨ih.1.biUnion (fun D hD ↦ hneighbors (ih.2 hD)), ?_⟩
      intro E hE
      obtain ⟨_, _, hE⟩ := mem_iUnion₂.mp hE
      exact hE.1
  let S := ⋃ n, A n
  have hSG : S ⊆ G := iUnion_subset fun n ↦ (hA n).2
  have hSc : S.Countable := countable_iUnion fun n ↦ (hA n).1
  have hSo : IsOpen (⋃ D ∈ S, D) := isOpen_biUnion fun D hD ↦ hopen D (hSG hD)
  have hSat : ∀ D ∈ S, ∀ E ∈ G, (E ∩ D).Nonempty → E ∈ S := by
    intro D hD E hE hED
    obtain ⟨n, hn⟩ := mem_iUnion.mp hD
    exact mem_iUnion.mpr ⟨n + 1, mem_iUnion₂.mpr ⟨D, hn, ⟨hE, hED⟩⟩⟩
  have hSu : (⋃ D ∈ S, D) = univ := by
    apply IsClopen.eq_univ
    · refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_), hSo⟩
      obtain ⟨D, hD, hyD⟩ := hcover y
      refine mem_of_superset ((hopen D hD).mem_nhds hyD) fun z hzD hzS ↦ hy ?_
      obtain ⟨E, hE, hzE⟩ := mem_iUnion₂.mp hzS
      exact mem_iUnion₂.mpr ⟨D, hSat E hE D hD ⟨z, hzD, hzE⟩, hyD⟩
    · exact ⟨x, mem_iUnion₂.mpr ⟨C, mem_iUnion.mpr ⟨0, rfl⟩, hx⟩⟩
  let : Countable S := hSc.to_subtype
  let (D : S) : SecondCountableTopology D.val := (hSG D.property).1
  exact secondCountableTopology_of_countable_cover (fun D : S ↦ hopen D (hSG D.property))
    (by simpa only [iUnion_subtype] using hSu)

private theorem secondCountable_of_localConjugates {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [ConnectedSpace Y] [LocallyConnectedSpace Y] [LocallyCompactSpace Y]
    (U : Y → Set Y) (u : Y → ℝ) (v : Y → Y → ℝ)
    (ho : ∀ i, IsOpen (U i)) (hm : ∀ i, i ∈ U i) (hc : ∀ i, IsConnected (U i))
    (hsc : ∀ i, SecondCountableTopology (U i))
    (hv : ∀ i, ContinuousOn (fun y ↦ Complex.mk (u y) (v i y)) (U i))
    (hdiff : ∀ i j x, x ∈ U i → x ∈ U j →
      (fun y ↦ v i y - v j y) =ᶠ[𝓝 x] fun _ ↦ v i x - v j x)
    (hi : ∀ i x, x ∈ U i → ∀ᶠ y in 𝓝 x, u y = u x → v i y = v i x → y = x) :
    SecondCountableTopology Y := by
  let E := Y × ℝ
  let ℓ (i : Y) (a : ℝ) (y : Y) : E := (y, v i y + a)
  let B : Set (Set E) := {s | ∃ i a W, IsOpen W ∧ W ⊆ U i ∧ s = ℓ i a '' W}
  let : TopologicalSpace E := generateFrom B
  let L (i : Y) (a : ℝ) (y : U i) := ℓ i a y
  have openGraph (i : Y) (a : ℝ) {W : Set Y} (hW : IsOpen W) (hWU : W ⊆ U i) :
      IsOpen (ℓ i a '' W) := GenerateOpen.basic _ ⟨i, a, W, hW, hWU, rfl⟩
  have hL (i : Y) (a : ℝ) : IsOpenEmbedding (L i a) := by
    refine .of_continuous_injective_isOpenMap ?_ (fun x y h ↦ Subtype.ext (congrArg Prod.fst h)) ?_
    · refine continuous_generateFrom_iff.mpr ?_
      rintro W ⟨j, b, A, hA, hAU, rfl⟩
      refine isOpen_iff_mem_nhds.mpr ?_
      rintro x ⟨y, hyA, hy⟩
      have eq₁ : y = x.val := congrArg Prod.fst hy
      subst y
      have eq₂ : v j x + b = v i x + a := congrArg Prod.snd hy
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hA.mem_nhds hyA),
        continuous_subtype_val.continuousAt.eventually (hdiff i j x x.property (hAU hyA))]
        with z hz hd
      refine ⟨z.val, hz, Prod.ext rfl ?_⟩
      change v j z + b = v i z + a
      change v i z - v j z = v i x - v j x at hd
      linarith
    · intro W hW
      have hs := (ho i).isOpenMap_subtype_val W hW
      rw [← image_image]
      exact openGraph i a hs (by rintro _ ⟨y, _, rfl⟩; exact y.property)
  have reach (p : E) : ∃ (i : Y) (a : ℝ) (x : U i), L i a x = p := by
    refine ⟨p.1, p.2 - v p.1 p.1, ⟨p.1, hm p.1⟩, Prod.ext rfl ?_⟩
    change v p.1 p.1 + (p.2 - v p.1 p.1) = p.2
    abel
  let π : E → Y := Prod.fst
  let F : E → ℂ := fun p ↦ Complex.mk (u p.1) p.2
  have hπ : Continuous π := continuous_iff_continuousAt.mpr fun p ↦ by
    obtain ⟨i, a, x, rfl⟩ := reach p
    change Tendsto π (𝓝 (L i a x)) (𝓝 x.val)
    rw [← (hL i a).map_nhds_eq x, tendsto_map'_iff]
    exact continuous_subtype_val.continuousAt.tendsto
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun p ↦ by
    obtain ⟨i, a, x, rfl⟩ := reach p
    change Tendsto F (𝓝 (L i a x)) (𝓝 (F (L i a x)))
    rw [← (hL i a).map_nhds_eq x, tendsto_map'_iff]
    change ContinuousAt (F ∘ L i a) x
    have hloc := (continuousOn_iff_continuous_domRestrict.mp (hv i)).add
      (continuous_const (y := Complex.mk 0 a))
    refine (hloc.congr (fun y ↦ ?_)).continuousAt
    apply Complex.ext
    · exact add_zero _
    · rfl
  let : T2Space E := T2Space.of_injective_continuous
    (f := fun p ↦ (π p, F p))
    (fun p q h ↦ Prod.ext (congrArg (fun t : Y × ℂ ↦ t.1) h)
      (congrArg (fun t : Y × ℂ ↦ t.2.im) h))
    (hπ.prodMk hF)
  have hop : IsOpenMap π := by
    intro W hW
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨p, hpW, rfl⟩
    obtain ⟨i, a, x, rfl⟩ := reach p
    have h := (ho i).isOpenMap_subtype_val _ (hW.preimage (hL i a).continuous)
    exact mem_of_superset (h.mem_nhds ⟨x, hpW, rfl⟩) (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨L i a y, hy, rfl⟩)
  let : LocallyCompactSpace E := ⟨fun p S hp ↦ by
    obtain ⟨i, a, x, rfl⟩ := reach p
    let : LocallyCompactSpace (U i) := (ho i).locallyCompactSpace
    obtain ⟨K, hK, hKS, hcK⟩ :=
      local_compact_nhds ((hL i a).continuous.continuousAt.preimage_mem_nhds hp)
    exact ⟨L i a '' K, (hL i a).isOpenMap.image_mem_nhds hK, image_subset_iff.mpr hKS,
      hcK.image (hL i a).continuous⟩⟩
  let : LocallyConnectedSpace E := locallyConnectedSpace_iff_connected_subsets.mpr fun p S hp ↦ by
    obtain ⟨i, a, x, rfl⟩ := reach p
    let : LocallyConnectedSpace (U i) := (ho i).locallyConnectedSpace
    obtain ⟨W, hW, hWc, hWS⟩ := locallyConnectedSpace_iff_connected_subsets.mp inferInstance
      x _ ((hL i a).continuous.continuousAt.preimage_mem_nhds hp)
    exact ⟨L i a '' W, (hL i a).isOpenMap.image_mem_nhds hW,
      hWc.image _ (hL i a).continuous.continuousOn, image_subset_iff.mpr hWS⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty Y)
  let C := connectedComponent ((x₀, 0) : E)
  have hCo : IsOpen C := isOpen_connectedComponent
  let : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
  let : LocallyCompactSpace C := hCo.locallyCompactSpace
  let : LocallyConnectedSpace C := hCo.locallyConnectedSpace
  have hC : SecondCountableTopology C := by
    apply secondCountable_of_isolatedFibers (f := F ∘ Subtype.val) (hF.comp continuous_subtype_val)
    intro p
    obtain ⟨i, a, x, hxp⟩ := reach p.val
    let W : Set (U i) := {y | u y = u x → v i y = v i x → y = x}
    have hw : W ∈ 𝓝 x := by
      filter_upwards [continuous_subtype_val.continuousAt.eventually (hi i x x.property)] with y hy
      exact fun h₁ h₂ ↦ Subtype.ext (hy h₁ h₂)
    obtain ⟨A, hAW, hao, hxA⟩ := mem_nhds_iff.mp hw
    let H : Set E := L i a '' A
    let R : Set C := (↑) ⁻¹' H
    have hr : IsOpen R := ((hL i a).isOpenMap A hao).preimage continuous_subtype_val
    let : SecondCountableTopology (U i) := hsc i
    have hH : SecondCountableTopology H :=
      ((hL i a).isEmbedding.homeomorphImage A).symm.isEmbedding.secondCountableTopology
    let : SecondCountableTopology H := hH
    have hrsc : SecondCountableTopology R :=
      let he : IsEmbedding (fun x : R ↦ (x.val : E)) :=
        IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
      (he.codRestrict H fun x ↦ x.property).secondCountableTopology
    refine ⟨R, hr, ⟨x, hxA, hxp⟩, hrsc, ?_⟩
    rintro q ⟨y, hyA, hyq⟩ h
    have hFyx : F (L i a y) = F (L i a x) := by
      rw [hyq, hxp]
      exact h
    have h₁ : u y = u x := congrArg Complex.re hFyx
    have h₂ : v i y + a = v i x + a := congrArg Complex.im hFyx
    apply Subtype.ext
    rw [← hyq, ← hxp, hAW hyA h₁ (add_right_cancel h₂)]
  let : SecondCountableTopology C := hC
  have hcover : π '' C = univ := by
    apply IsClopen.eq_univ
    · refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_), hop _ hCo⟩
      refine mem_of_superset ((ho y).mem_nhds (hm y)) ?_
      rintro z hz ⟨p, hp, rfl⟩
      let a : ℝ := p.2 - v y p.1
      have hset : IsConnected (range (L y a)) := by
        let : ConnectedSpace (U y) := Subtype.connectedSpace (hc y)
        exact isConnected_range (hL y a).continuous
      have hmem : p ∈ range (L y a) := ⟨⟨p.1, hz⟩, Prod.ext rfl (by
        change v y p.1 + (p.2 - v y p.1) = p.2
        abel)⟩
      have hsub : range (L y a) ⊆ C := by
        change range (L y a) ⊆ connectedComponent ((x₀, 0) : E)
        rw [connectedComponent_eq (show p ∈ connectedComponent ((x₀, 0) : E) from hp)]
        exact hset.isPreconnected.subset_connectedComponent hmem
      exact hy ⟨L y a ⟨y, hm y⟩, hsub (mem_range_self _), rfl⟩
    · exact ⟨x₀, ⟨(x₀, 0), mem_connectedComponent, rfl⟩⟩
  have hq : IsOpenQuotientMap (π ∘ ((↑) : C → E)) :=
    ⟨range_eq_univ.mp (by rwa [range_comp, Subtype.range_coe]),
      hπ.comp continuous_subtype_val, hop.comp hCo.isOpenMap_subtype_val⟩
  exact hq.secondCountableTopology

/-- The local comparison property for continuous subharmonic functions. -/
private def SubharmonicAt (u : ℂ → ℝ) (z : ℂ) : Prop :=
  ∀ h : ℂ → ℝ, ContDiffAt ℝ 2 h z → Δ h z < 0 → ¬ IsLocalMax (u - h) z

private theorem SubharmonicAt.of_le {u v : ℂ → ℝ} {z : ℂ} (hu : SubharmonicAt u z)
    (h : u ≤ᶠ[𝓝 z] v) (he : u z = v z) : SubharmonicAt v z := by
  intro g hg hΔ hmax
  apply hu g hg hΔ
  filter_upwards [h, hmax] with y hy hy'
  change u y - g y ≤ u z - g z
  rw [he]
  exact (sub_le_sub_right hy _).trans hy'

private theorem harmonic_subharmonicAt {u : ℂ → ℝ} {z : ℂ} (hu : HarmonicAt u z) :
    SubharmonicAt u z := by
  intro h hh hΔ hmax
  have hn := MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.laplacian_nonpos_of_isLocalMax
    (hu.1.sub hh) hmax
  change Δ (u - h) z ≤ 0 at hn
  rw [hu.1.laplacian_sub hh, hu.2.eq_of_nhds] at hn
  change 0 - Δ h z ≤ 0 at hn
  linarith

private theorem SubharmonicAt.max {u v : ℂ → ℝ} {z : ℂ} (hu : SubharmonicAt u z)
    (hv : SubharmonicAt v z) : SubharmonicAt (fun y ↦ max (u y) (v y)) z := by
  rcases le_total (u z) (v z) with le | le
  · exact hv.of_le (Eventually.of_forall fun _ ↦ le_max_right _ _) (max_eq_right le).symm
  · exact hu.of_le (Eventually.of_forall fun _ ↦ le_max_left _ _) (max_eq_left le).symm

private theorem subharmonic_le_on_disk {u h : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hu : ContinuousOn u (closedBall c r)) (hh : ContinuousOn h (closedBall c r))
    (hus : ∀ z ∈ ball c r, SubharmonicAt u z)
    (hhs : HarmonicOnNhd h (ball c r)) (hb : ∀ z ∈ sphere c r, u z ≤ h z) :
    ∀ z ∈ ball c r, u z ≤ h z := by
  intro p hp
  by_contra! hp'
  let ε := (u p - h p) / (1 + (‖c‖ + r) ^ 2)
  have he : 0 < ε := div_pos (sub_pos.mpr hp') (by positivity)
  let k : ℂ → ℝ := h - ε • fun z ↦ ‖z‖ ^ 2
  have hkc : ContinuousOn k (closedBall c r) :=
    hh.sub (continuousOn_const.smul (by fun_prop))
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall c r).exists_isMaxOn
    ⟨p, ball_subset_closedBall hp⟩ (hu.sub hkc)
  have hzm : z ∈ ball c r := by
    by_contra hz'
    have hzs : z ∈ sphere c r := mem_sphere.mpr
      (le_antisymm (mem_closedBall.mp hz) (not_lt.mp (mt mem_ball.mpr hz')))
    have hnorm : ‖z‖ ≤ ‖c‖ + r := by
      calc
        ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ = ‖c‖ + r := by rw [← dist_eq_norm, mem_sphere.mp hzs, add_comm]
    have h2 : ‖z‖ ^ 2 ≤ (‖c‖ + r) ^ 2 := by gcongr
    have h3 : ε * (‖c‖ + r) ^ 2 < u p - h p := by
      have eq : ε * (1 + (‖c‖ + r) ^ 2) = u p - h p :=
        div_mul_cancel₀ _ (by positivity)
      linarith [mul_add ε 1 ((‖c‖ + r) ^ 2)]
    have h4 := hm (ball_subset_closedBall hp)
    change u p - (h p - ε * ‖p‖ ^ 2) ≤ u z - (h z - ε * ‖z‖ ^ 2) at h4
    linarith [hb z hzs, mul_le_mul_of_nonneg_left h2 he.le, mul_nonneg he.le (sq_nonneg ‖p‖)]
  have hsq : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hd := (hhs z hzm).1
  have hsmul : ContDiffAt ℝ 2 (ε • fun w : ℂ ↦ ‖w‖ ^ 2) z := hsq.const_smul ε
  refine hus z hzm k (hd.sub hsmul) ?_
    (hm.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hzm) ball_subset_closedBall))
  dsimp only [k]
  rw [hd.laplacian_sub hsmul, laplacian_smul ε hsq,
    (hhs z hzm).2.eq_of_nhds,
    MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.laplacian_norm_sq, Complex.finrank_real_complex]
  change 0 - ε * (2 * (2 : ℕ)) < 0
  exact sub_neg.mpr (mul_pos he (by norm_num))

section Charts

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

private theorem analyticAt_chart_change (a b : X) {x : X}
    (ha : x ∈ (chartAt ℂ a).source) (hb : x ∈ (chartAt ℂ b).source) :
    AnalyticAt ℂ (chartAt ℂ b ∘ (chartAt ℂ a).symm) (chartAt ℂ a x) := by
  let e := (chartAt ℂ a).symm.trans (chartAt ℂ b)
  have hs : chartAt ℂ a x ∈ e.source :=
    ⟨(chartAt ℂ a).map_source ha, by simpa [(chartAt ℂ a).left_inv ha] using hb⟩
  have hd := ((contDiffGroupoid 1 (modelWithCornersSelf ℂ ℂ)).compatible
    (chart_mem_atlas ℂ a) (chart_mem_atlas ℂ b)).1
  have h : ContDiffOn ℂ 1 e e.source := by
    change ContDiffOn ℂ 1 ((modelWithCornersSelf ℂ ℂ) ∘ e ∘ (modelWithCornersSelf ℂ ℂ).symm)
      ((modelWithCornersSelf ℂ ℂ).symm ⁻¹' e.source ∩ range (modelWithCornersSelf ℂ ℂ)) at hd
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, preimage_id_eq, range_id, inter_univ, id_eq] using hd
  exact (h.differentiableOn (by simp)).analyticAt (e.open_source.mem_nhds hs)

private theorem harmonicAt_chart_change {u : X → ℝ} {a b x : X}
    (ha : x ∈ (chartAt ℂ a).source) (hb : x ∈ (chartAt ℂ b).source)
    (hu : HarmonicAt (u ∘ (chartAt ℂ a).symm) (chartAt ℂ a x)) :
    HarmonicAt (u ∘ (chartAt ℂ b).symm) (chartAt ℂ b x) := by
  have hc := analyticAt_chart_change b a hb ha
  have he : (chartAt ℂ a ∘ (chartAt ℂ b).symm) (chartAt ℂ b x) = chartAt ℂ a x := by
    simp [(chartAt ℂ b).left_inv hb]
  rw [← he] at hu
  refine (harmonicAt_congr_nhds ?_).mp (hu.comp_analyticAt hc)
  have ht := (chartAt ℂ b).symm.continuousAt ((chartAt ℂ b).map_source hb)
  have hm : (chartAt ℂ a).source ∈ 𝓝 ((chartAt ℂ b).symm (chartAt ℂ b x)) := by
    simpa only [(chartAt ℂ b).left_inv hb] using (chartAt ℂ a).open_source.mem_nhds ha
  filter_upwards [ht.preimage_mem_nhds hm] with z hz
  simp [Function.comp_apply, (chartAt ℂ a).left_inv hz]

private def ChartSubharmonic (V : Set X) (u : X → ℝ) : Prop :=
  Continuous u ∧ ∀ a : X, ∀ x ∈ V, x ∈ (chartAt ℂ a).source →
    SubharmonicAt (u ∘ (chartAt ℂ a).symm) (chartAt ℂ a x)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
private theorem ChartSubharmonic.max {V : Set X} {u v : X → ℝ}
    (hu : ChartSubharmonic V u) (hv : ChartSubharmonic V v) :
    ChartSubharmonic V (fun x ↦ max (u x) (v x)) :=
  ⟨hu.1.max hv.1, fun a x hx ha ↦ (hu.2 a x hx ha).max (hv.2 a x hx ha)⟩

private structure ChartDisk (V : Set X) where
  chart : X
  center : ℂ
  radius : ℝ
  pos : 0 < radius
  subset : closedBall center radius ⊆
    (chartAt ℂ chart).target ∩ (chartAt ℂ chart).symm ⁻¹' V

namespace ChartDisk

variable {V : Set X} (D : ChartDisk V)

section

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

private noncomputable def e : OpenPartialHomeomorph X ℂ := chartAt ℂ D.chart

private noncomputable def disk : Set X := D.e.symm '' ball D.center D.radius

private noncomputable def closedDisk : Set X := D.e.symm '' closedBall D.center D.radius

private theorem closedBall_target : closedBall D.center D.radius ⊆ D.e.target :=
  D.subset.trans inter_subset_left

private theorem ball_target : ball D.center D.radius ⊆ D.e.target :=
  ball_subset_closedBall.trans D.closedBall_target

private theorem disk_subset : D.disk ⊆ D.closedDisk := image_mono ball_subset_closedBall

private theorem isOpen_disk : IsOpen D.disk :=
  D.e.isOpen_image_symm_of_subset_target isOpen_ball D.ball_target

private theorem isClosed_closedDisk [T2Space X] : IsClosed D.closedDisk :=
  ((isCompact_closedBall _ _).image_of_continuousOn
    (D.e.symm.continuousOn.mono D.closedBall_target)).isClosed

private theorem mem_disk {x : X} : x ∈ D.disk ↔ x ∈ D.e.source ∧ D.e x ∈ ball D.center D.radius :=
  Set.ext_iff.mp (D.e.symm_image_eq_source_inter_preimage D.ball_target) x

private theorem mem_closedDisk {x : X} :
    x ∈ D.closedDisk ↔ x ∈ D.e.source ∧ D.e x ∈ closedBall D.center D.radius :=
  Set.ext_iff.mp (D.e.symm_image_eq_source_inter_preimage D.closedBall_target) x

private noncomputable def lift (u : X → ℝ) (x : X) : ℝ :=
  open scoped Classical in
  if x ∈ D.disk then Complex.poissonExtension (u ∘ D.e.symm) D.center D.radius (D.e x) else u x

private theorem lift_off {u : X → ℝ} {x : X} (hx : x ∉ D.disk) : D.lift u x = u x := by
  simp [lift, hx]

private theorem lift_closed {u : X → ℝ} {x : X} (hx : x ∈ D.closedDisk) :
    D.lift u x = Complex.poissonExtension (u ∘ D.e.symm) D.center D.radius (D.e x) := by
  classical
  by_cases hd : x ∈ D.disk
  · simp [lift, hd]
  · obtain ⟨he, hc⟩ := D.mem_closedDisk.mp hx
    have hs : D.e x ∈ sphere D.center D.radius := mem_sphere.mpr
      (le_antisymm (mem_closedBall.mp hc) (not_lt.mp fun h ↦ hd (D.mem_disk.mpr ⟨he, h⟩)))
    rw [D.lift_off hd, Complex.poissonExtension_eq_of_mem_sphere hs, Function.comp_apply,
      D.e.left_inv he]

private theorem in_coords_cont {u : X → ℝ} (hu : Continuous u) :
    ContinuousOn (u ∘ D.e.symm) (closedBall D.center D.radius) :=
  hu.comp_continuousOn (D.e.symm.continuousOn.mono D.closedBall_target)

end

private theorem lift_spec [T2Space X] {u : X → ℝ} (hu : ChartSubharmonic V u) :
    ChartSubharmonic V (D.lift u) ∧ u ≤ D.lift u := by
  classical
  let h := Complex.poissonExtension (u ∘ D.e.symm) D.center D.radius
  have huc := D.in_coords_cont hu.1
  obtain ⟨⟨hh, hhc⟩, hboundary⟩ := Complex.dirichletProblem_poissonExtension D.pos
    (huc.mono sphere_subset_closedBall)
  rw [closure_ball _ D.pos.ne'] at hhc
  have hle : u ≤ D.lift u := by
    intro x
    by_cases hx : x ∈ D.disk
    · have ⟨hxs, hxz⟩ := D.mem_disk.mp hx
      have hsub : ∀ z ∈ ball D.center D.radius, SubharmonicAt (u ∘ D.e.symm) z := by
        intro z hz
        have ⟨ht, hV⟩ := D.subset (ball_subset_closedBall hz)
        have hs := hu.2 D.chart (D.e.symm z) hV (D.e.map_target ht)
        change SubharmonicAt (u ∘ D.e.symm) (D.e (D.e.symm z)) at hs
        rwa [D.e.right_inv ht] at hs
      have hb : ∀ z ∈ sphere D.center D.radius, (u ∘ D.e.symm) z ≤ h z :=
        fun _ hz ↦ (hboundary hz).ge
      have key := subharmonic_le_on_disk D.pos huc hhc hsub hh hb (D.e x) hxz
      simpa only [Function.comp_apply, D.e.left_inv hxs, ← D.lift_closed (D.disk_subset hx)]
        using key
    · exact (D.lift_off hx).ge
  refine ⟨⟨?_, ?_⟩, hle⟩
  · have hcov : D.closedDisk ∪ D.diskᶜ = univ := by
      ext x
      simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hx : x ∈ D.disk
      · exact Or.inl (D.disk_subset hx)
      · exact Or.inr hx
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ D.isClosed_closedDisk D.isOpen_disk.isClosed_compl
    · refine (hhc.comp (D.e.continuousOn.mono fun _ hx ↦ (D.mem_closedDisk.mp hx).1)
        (fun _ hx ↦ (D.mem_closedDisk.mp hx).2)).congr fun _ hx ↦ D.lift_closed hx
    · exact hu.1.continuousOn.congr fun _ hx ↦ D.lift_off hx
  · intro a x hx hxa
    by_cases hd : x ∈ D.disk
    · obtain ⟨hxs, hxz⟩ := D.mem_disk.mp hd
      apply harmonic_subharmonicAt
      apply harmonicAt_chart_change hxs hxa
      apply (harmonicAt_congr_nhds (f₁ := h) ?_).mp (hh _ hxz)
      filter_upwards [isOpen_ball.mem_nhds hxz] with w hw
      have hw' := (D.ball_target hw)
      change h w = D.lift u (D.e.symm w)
      rw [D.lift_closed (D.disk_subset ⟨w, hw, rfl⟩), D.e.right_inv hw']
    · exact (hu.2 a x hx hxa).of_le (Eventually.of_forall fun z ↦ hle ((chartAt ℂ a).symm z))
        (by simp [Function.comp_apply, (chartAt ℂ a).left_inv hxa, D.lift_off hd])

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
private theorem lift_le_barrier {u b : X → ℝ} (hu : Continuous u)
    (hb : ChartSubharmonic V b) (huB : ∀ x, u x ≤ 1 - b x) :
    ∀ x, D.lift u x ≤ 1 - b x := by
  intro x
  by_cases hx : x ∈ D.disk
  · obtain ⟨hxs, hxz⟩ := D.mem_disk.mp hx
    let h := Complex.poissonExtension (u ∘ D.e.symm) D.center D.radius
    obtain ⟨⟨hh, hhc⟩, hhB⟩ := Complex.dirichletProblem_poissonExtension D.pos
      ((D.in_coords_cont hu).mono sphere_subset_closedBall)
    rw [closure_ball _ D.pos.ne'] at hhc
    have hsub : ∀ z ∈ ball D.center D.radius, SubharmonicAt (b ∘ D.e.symm) z := by
      intro z hz
      have ⟨ht, hV⟩ := D.subset (ball_subset_closedBall hz)
      have h := hb.2 D.chart (D.e.symm z) hV (D.e.map_target ht)
      change SubharmonicAt (b ∘ D.e.symm) (D.e (D.e.symm z)) at h
      rwa [D.e.right_inv ht] at h
    have hc : ∀ z ∈ sphere D.center D.radius, (b ∘ D.e.symm) z ≤ 1 - h z := by
      intro z hz
      dsimp only [h]
      rw [hhB hz]
      exact le_sub_comm.mp (huB (D.e.symm z))
    have hconstant : HarmonicOnNhd (fun _ : ℂ ↦ (1 : ℝ)) (ball D.center D.radius) :=
      harmonicOnNhd_const _
    have key := subharmonic_le_on_disk D.pos (D.in_coords_cont hb.1)
      (continuousOn_const.sub hhc) hsub (hconstant.sub hh) hc (D.e x) hxz
    rw [Function.comp_apply, D.e.left_inv hxs, Pi.sub_apply] at key
    rw [D.lift_closed (D.disk_subset hx)]
    exact le_sub_comm.mp key
  · rw [D.lift_off hx]
    exact huB x

end ChartDisk

private theorem harmonic_iSup_on_disk {c : ℂ} {r : ℝ} {u : ℕ → ℂ → ℝ}
    (hu : ∀ n, HarmonicOnNhd (u n) (ball c r))
    (hmono : ∀ z ∈ ball c r, Monotone fun n ↦ u n z)
    (hb : ∀ n, ∀ z ∈ ball c r, u n z ∈ Icc (0 : ℝ) 1) :
    HarmonicOnNhd (fun z ↦ ⨆ n, u n z) (ball c r) := by
  choose F hFa hFr using fun n ↦ (hu n).exists_analyticOnNhd_ball_re_eq
  let G : ℕ → ℂ → ℂ := fun n z ↦ Complex.exp (F n z)
  have hnorm (n : ℕ) (z : ℂ) (hz : z ∈ ball c r) : ‖G n z‖ = Real.exp (u n z) := by
    simp [G, Complex.norm_exp, hFr n hz]
  have hGa : ∀ n, DifferentiableOn ℂ (G n) (ball c r) := fun n z hz ↦
    (analyticAt_cexp.comp (hFa n z hz)).differentiableAt.differentiableWithinAt
  open MathlibExt.Analysis.Complex.NormalFamilies in
  obtain ⟨φ, hφ, f, hfa, hlim⟩ := montel isOpen_ball G hGa
    (isLocallyUniformlyBoundedOn_of_forall_norm_le isOpen_ball (Real.exp_pos 1).le
      (fun n z hz ↦ (hnorm n z hz).trans_le (Real.exp_le_exp.mpr (hb n z hz).2)))
  have heq : EqOn (fun z ↦ Real.log ‖f z‖) (fun z ↦ ⨆ n, u n z) (ball c r) := by
    intro z hz
    have hlim1 := (continuous_norm.continuousAt (x := f z)).tendsto.comp (hlim.tendsto_at hz)
    have hbdd : BddAbove (range fun n ↦ u n z) := ⟨1, forall_mem_range.mpr fun n ↦ (hb n z hz).2⟩
    have hlim2 := (Real.continuous_exp.continuousAt (x := ⨆ n, u n z)).tendsto.comp
      ((tendsto_atTop_ciSup (hmono z hz) hbdd).comp hφ.tendsto_atTop)
    have h : ‖f z‖ = Real.exp (⨆ n, u n z) :=
      tendsto_nhds_unique (hlim1.congr fun n ↦ hnorm (φ n) z hz) hlim2
    change Real.log ‖f z‖ = _
    rw [h, Real.log_exp]
  intro z hz
  have hf0 : f z ≠ 0 := by
    have ht := (continuous_norm.continuousAt (x := f z)).tendsto.comp (hlim.tendsto_at hz)
    have h1 : 1 ≤ ‖f z‖ := ge_of_tendsto' ht fun n ↦ by
      change 1 ≤ ‖G (φ n) z‖
      rw [hnorm (φ n) z hz]
      exact Real.one_le_exp (hb (φ n) z hz).1
    exact fun h ↦ by norm_num [h] at h1
  exact (harmonicAt_congr_nhds (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) heq)).mp
    ((hfa.analyticAt (isOpen_ball.mem_nhds hz)).harmonicAt_log_norm hf0)

section Perron

variable [T2Space X] {V : Set X}

private def PerronCandidate (V : Set X) (b u : X → ℝ) : Prop :=
  ChartSubharmonic V u ∧ ∀ x, 0 ≤ u x ∧ u x ≤ 1 - b x

private noncomputable def perron (V : Set X) (b : X → ℝ) (x : X) : ℝ :=
  ⨆ u : {u // PerronCandidate V b u}, u.val x

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] [T2Space X] in
private theorem lift_mono (D : ChartDisk V) {u v : X → ℝ}
    (hu : Continuous u) (hv : Continuous v) (h : u ≤ v) : D.lift u ≤ D.lift v := by
  intro x
  by_cases hx : x ∈ D.disk
  · rw [D.lift_closed (D.disk_subset hx), D.lift_closed (D.disk_subset hx)]
    exact Complex.poissonExtension_le_poissonExtension_of_le_on_sphere D.pos
      ((D.in_coords_cont hu).mono sphere_subset_closedBall)
      ((D.in_coords_cont hv).mono sphere_subset_closedBall)
      (fun z _ ↦ h (D.e.symm z)) _ (D.mem_disk.mp hx).2
  · rw [D.lift_off hx, D.lift_off hx]
    exact h x

private theorem harmonicOnNhd_perron_disk (D : ChartDisk V) {b : X → ℝ}
    (hb : ChartSubharmonic V b) (hb0 : ∀ x, 0 ≤ b x)
    (hne : Nonempty {u // PerronCandidate V b u}) :
    HarmonicOnNhd (perron V b ∘ D.e.symm) (ball D.center D.radius) := by
  classical
  let P := {u // PerronCandidate V b u}
  have hbound (x : X) : BddAbove (range fun u : P ↦ u.val x) :=
    ⟨1, forall_mem_range.mpr fun u ↦ (u.property.2 x).2.trans (by linarith [hb0 x])⟩
  have hmax (u v : P) : PerronCandidate V b (fun x ↦ max (u.val x) (v.val x)) :=
    ⟨u.property.1.max v.property.1, fun x ↦ ⟨(u.property.2 x).1.trans (le_max_left _ _),
      max_le (u.property.2 x).2 (v.property.2 x).2⟩⟩
  let L : P → P := fun u ↦
    ⟨D.lift u.val, (D.lift_spec u.property.1).1, fun x ↦
      ⟨(u.property.2 x).1.trans ((D.lift_spec u.property.1).2 x),
        D.lift_le_barrier u.property.1.1 hb (fun y ↦ (u.property.2 y).2) x⟩⟩
  have hLle (u : P) : u.val ≤ (L u).val := (D.lift_spec u.property.1).2
  have hLm {u v : P} (h : u.val ≤ v.val) : (L u).val ≤ (L v).val :=
    lift_mono D u.property.1.1 v.property.1.1 h
  have hLh (u : P) : HarmonicOnNhd ((L u).val ∘ D.e.symm) (ball D.center D.radius) := by
    let g := Complex.poissonExtension (u.val ∘ D.e.symm) D.center D.radius
    have hg := (Complex.dirichletProblem_poissonExtension D.pos
      ((D.in_coords_cont u.property.1.1).mono sphere_subset_closedBall)).1.1
    intro z hz
    refine (harmonicAt_congr_nhds
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ?_)).mp (hg z hz)
    intro w hw
    change g w = D.lift u.val (D.e.symm w)
    rw [D.lift_closed (D.disk_subset ⟨w, hw, rfl⟩), D.e.right_inv (D.ball_target hw)]
  let p := D.e.symm D.center
  obtain ⟨s, _, hs, hs_mem⟩ :=
    exists_seq_tendsto_sSup (range_nonempty (fun u : P ↦ u.val p)) (hbound p)
  choose u hu using hs_mem
  let w : ℕ → P := Nat.rec (u 0) fun n v ↦ ⟨_, hmax v (u (n+1))⟩
  have hw (n : ℕ) : (u n).val ≤ (w n).val := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact fun _ ↦ le_max_right _ _
  have hwm (x : X) : Monotone fun n ↦ (w n).val x :=
    monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
  let H (v : ℕ → P) (z : ℂ) := ⨆ n, (L (v n)).val (D.e.symm z)
  have hH (v : ℕ → P) (hv : ∀ x, Monotone fun n ↦ (v n).val x) :
      HarmonicOnNhd (H v) (ball D.center D.radius) :=
    harmonic_iSup_on_disk (fun n ↦ hLh (v n))
      (fun z _ i j hij ↦ hLm (fun x ↦ hv x hij) (D.e.symm z))
      (fun n z _ ↦ ⟨((L (v n)).property.2 _).1,
        ((L (v n)).property.2 _).2.trans (by linarith [hb0 (D.e.symm z)])⟩)
  have hHle (v : ℕ → P) (z : ℂ) : H v z ≤ perron V b (D.e.symm z) :=
    ciSup_le fun n ↦ le_ciSup (hbound (D.e.symm z)) (L (v n))
  have hbase : H w D.center = perron V b p := by
    apply le_antisymm (hHle w D.center)
    change sSup (range fun u : P ↦ u.val p) ≤ H w D.center
    refine le_of_tendsto' hs fun n ↦ ?_
    rw [← hu n]
    refine (hw n p).trans ((hLle (w n) p).trans ?_)
    apply le_ciSup (f := fun m ↦ (L (w m)).val p) _ n
    exact (hbound p).mono (range_subset_iff.mpr fun m ↦ mem_range_self (L (w m)))
  have hdom (v : P) : ∀ z ∈ ball D.center D.radius, v.val (D.e.symm z) ≤ H w z := by
    let w' (n : ℕ) : P := ⟨_, hmax (w n) v⟩
    have hle (z : ℂ) : H w z ≤ H w' z := by
      apply ciSup_mono ((hbound (D.e.symm z)).mono
        (range_subset_iff.mpr fun n ↦ mem_range_self (L (w' n))))
      exact fun n ↦ hLm (fun x ↦ le_max_left _ _) (D.e.symm z)
    have hcenter : H w D.center - H w' D.center = 0 := sub_eq_zero.mpr <|
      (hle _).antisymm ((hHle _ _).trans_eq hbase.symm)
    have hh := MathlibExt.Analysis.PDE.PlanarHarmonicMaximumPrinciple.eqOn_of_isMaxOn_complex
      isOpen_ball (convex_ball D.center D.radius).isPreconnected
      ((hH w hwm).sub (hH w' fun x i j hij ↦ max_le_max (hwm x hij) le_rfl))
      (mem_ball_self D.pos) (fun z _ ↦ by
        change H w z - H w' z ≤ H w D.center - H w' D.center
        rw [hcenter]
        exact sub_nonpos.mpr (hle z))
    intro z hz
    have he : H w z = H w' z := by
      have h := hh hz
      change H w z - H w' z = H w D.center - H w' D.center at h
      exact sub_eq_zero.mp (h.trans hcenter)
    rw [he]
    refine (le_max_right ((w 0).val (D.e.symm z)) (v.val (D.e.symm z))).trans ?_
    exact (hLle (w' 0) (D.e.symm z)).trans (le_ciSup ((hbound (D.e.symm z)).mono
      (range_subset_iff.mpr fun n ↦ mem_range_self (L (w' n)))) 0)
  intro z hz
  have eq : EqOn (H w) (perron V b ∘ D.e.symm) (ball D.center D.radius) :=
    fun y hy ↦ (hHle w y).antisymm (ciSup_le fun v ↦ hdom v y hy)
  exact (harmonicAt_congr_nhds
    (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) eq)).mp (hH w hwm z hz)

end Perron

section Barriers

variable [T2Space X]

private noncomputable def radialBump (r : ℝ) (a z : ℂ) : ℝ :=
  max 0 ((Real.log (2 * r) - Real.log (max r ‖z - a‖)) / Real.log 2)

private theorem radialBump_nonneg (r : ℝ) (a z : ℂ) : 0 ≤ radialBump r a z := le_max_left ..

private theorem radialBump_le_one {r : ℝ} (hr : 0 < r) (a z : ℂ) :
    radialBump r a z ≤ 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply max_le (by norm_num)
  apply (div_le_iff₀ hlog).mpr
  rw [one_mul, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr.ne']
  linarith [Real.log_le_log hr (le_max_left r ‖z - a‖)]

private theorem radialBump_zero {r : ℝ} (hr : 0 < r) {a z : ℂ}
    (hz : 2 * r ≤ ‖z - a‖) : radialBump r a z = 0 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply max_eq_left
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    (Real.log_le_log (by positivity) (hz.trans (le_max_right ..)))) hlog.le

private theorem radialBump_continuous {r : ℝ} (hr : 0 < r) (a : ℂ) :
    Continuous (radialBump r a) := by
  unfold radialBump
  refine continuous_const.max ((continuous_const.sub ?_).div_const _)
  exact (continuous_const.max (by fun_prop)).log fun z ↦
    (hr.trans_le (le_max_left r ‖z - a‖)).ne'

private noncomputable def chartBump (D : ChartDisk (univ : Set X)) (r : ℝ) (a : ℂ) (x : X) : ℝ :=
  open scoped Classical in
  if x ∈ D.e.source then radialBump r a (D.e x) else 0

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] [T2Space X] in
private theorem chartBump_zero {D : ChartDisk (univ : Set X)} {r : ℝ} (hr : 0 < r) {a : ℂ}
    (ha : ‖a - D.center‖ + 2 * r ≤ D.radius) {x : X} (hx : x ∉ D.closedDisk) :
    chartBump D r a x = 0 := by
  classical
  by_cases hs : x ∈ D.e.source
  · rw [chartBump, ite_eq_left hs]
    apply radialBump_zero hr
    apply le_of_not_gt
    intro h
    apply hx
    refine D.mem_closedDisk.mpr ⟨hs, mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    calc
      ‖D.e x - D.center‖ = ‖(D.e x - a) + (a - D.center)‖ := by ring_nf
      _ ≤ ‖D.e x - a‖ + ‖a - D.center‖ := norm_add_le ..
      _ ≤ D.radius := by linarith
  · simp [chartBump, hs]

private theorem chartBump_subharmonic {D : ChartDisk (univ : Set X)} {r : ℝ} (hr : 0 < r)
    {a : ℂ} (ha : ‖a - D.center‖ + 2 * r ≤ D.radius) {V : Set X}
    (hV : ∀ x ∈ V, x ∈ D.e.source → r < ‖D.e x - a‖) :
    ChartSubharmonic V (chartBump D r a) := by
  classical
  have hzero : ∀ x ∈ D.closedDiskᶜ, chartBump D r a x = 0 := fun _ ↦ chartBump_zero hr ha
  refine ⟨continuous_iff_continuousAt.mpr fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ D.e.source
    · apply ((radialBump_continuous hr a).continuousAt.comp (D.e.continuousAt hx)).congr
      filter_upwards [D.e.open_source.mem_nhds hx] with y hy
      simp [chartBump, hy]
    · have hx' : x ∈ D.closedDiskᶜ := fun h ↦ hx (D.mem_closedDisk.mp h).1
      apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [D.isClosed_closedDisk.isOpen_compl.mem_nhds hx'] with y hy
      exact (hzero y hy).symm
  · intro i x hx hxi
    by_cases hs : x ∈ D.e.source
    · let k : ℂ → ℝ := fun z ↦
        (Real.log 2)⁻¹ * (Real.log (2 * r) - Real.log ‖z - a‖)
      have hk : HarmonicAt k (D.e x) := by
        have hn : D.e x - a ≠ 0 := fun h ↦ by
          have := hV x hx hs
          rw [h, norm_zero] at this
          linarith
        exact ((harmonicAt_const (Real.log (2 * r))).sub
          ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm hn)).const_smul
      let h : ℂ → ℝ := k ∘ D.e ∘ (chartAt ℂ i).symm
      have hH : HarmonicAt h (chartAt ℂ i x) := by
        have hc := analyticAt_chart_change i D.chart hxi hs
        change AnalyticAt ℂ (D.e ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) at hc
        have he : (D.e ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) = D.e x := by
          simp [(chartAt ℂ i).left_inv hxi]
        rw [← he] at hk
        exact hk.comp_analyticAt hc
      have hh := (harmonic_subharmonicAt (harmonicAt_const (0 : ℝ))).max
        (harmonic_subharmonicAt hH)
      have ht : ContinuousAt ((chartAt ℂ i).symm) (chartAt ℂ i x) :=
        (chartAt ℂ i).continuousAt_symm ((chartAt ℂ i).map_source hxi)
      have hrad : ∀ᶠ y in 𝓝 x, y ∈ D.e.source ∧ r < ‖D.e y - a‖ :=
        Eventually.and (D.e.open_source.mem_nhds hs)
          (((D.e.continuousAt hs).sub continuousAt_const).norm.eventually
            (Ioi_mem_nhds (hV x hx hs)))
      have hev := ht.eventually (by simpa only [(chartAt ℂ i).left_inv hxi] using hrad)
      have eq : (fun z ↦ max 0 (h z)) =ᶠ[𝓝 (chartAt ℂ i x)]
          chartBump D r a ∘ (chartAt ℂ i).symm := by
        filter_upwards [hev] with z hz
        simp [h, k, chartBump, radialBump, hz.1, max_eq_right hz.2.le, div_eq_inv_mul]
      exact hh.of_le (eq.mono fun _ h ↦ h.le) eq.self_of_nhds
    · have hs' : x ∈ D.closedDiskᶜ := fun hz ↦ hs (D.mem_closedDisk.mp hz).1
      have ht := (chartAt ℂ i).continuousAt_symm ((chartAt ℂ i).map_source hxi)
      have hn : D.closedDiskᶜ ∈ 𝓝 ((chartAt ℂ i).symm (chartAt ℂ i x)) := by
        simpa only [(chartAt ℂ i).left_inv hxi] using
          D.isClosed_closedDisk.isOpen_compl.mem_nhds hs'
      have eq : (fun _ : ℂ ↦ (0 : ℝ)) =ᶠ[𝓝 (chartAt ℂ i x)]
          chartBump D r a ∘ (chartAt ℂ i).symm := by
        filter_upwards [ht.preimage_mem_nhds hn] with z hz
        exact (hzero _ hz).symm
      exact (harmonic_subharmonicAt (harmonicAt_const 0)).of_le
        (eq.mono fun _ h ↦ h.le) eq.self_of_nhds

end Barriers

section Conjugates

variable [T2Space X] {V : Set X}

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] [T2Space X] in
private theorem exists_chartDisk (hV : IsOpen V) (x : V) :
    ∃ D : ChartDisk V, D.chart = x.val ∧ D.center = chartAt ℂ x.val x.val := by
  let e := chartAt ℂ x.val
  have hm : e x.val ∈ e.target ∩ e.symm ⁻¹' V := by
    refine ⟨mem_chart_target ℂ x.val, ?_⟩
    change e.symm (e x.val) ∈ V
    rw [e.left_inv (mem_chart_source ℂ x.val)]
    exact x.property
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp ((e.isOpen_inter_preimage_symm hV).mem_nhds hm)
  exact ⟨⟨x.val, e x.val, r / 2, by positivity,
    (closedBall_subset_ball (by linarith)).trans hsub⟩, rfl, rfl⟩

private theorem secondCountable_of_chartHarmonic (hV : IsOpen V) (hconn : IsConnected V)
    {u : X → ℝ}
    (hh : ∀ D : ChartDisk V, HarmonicOnNhd (u ∘ D.e.symm) (ball D.center D.radius))
    (hnc : ∃ x : V, ∃ y : V, u x.val ≠ u y.val) : SecondCountableTopology V := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  let : ConnectedSpace V := Subtype.connectedSpace hconn
  let : LocallyConnectedSpace V := hV.locallyConnectedSpace
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  choose D hDc hz using exists_chartDisk hV
  let E (i : V) := (D i).e
  let A (i : V) := ball (D i).center (D i).radius
  let U (i : V) : Set V := Subtype.val ⁻¹' (D i).disk
  have hVsub (i : V) : (D i).disk ⊆ V := by
    rintro _ ⟨z, hz', rfl⟩
    exact ((D i).subset (ball_subset_closedBall hz')).2
  have hmem (i : V) : i.val ∈ (D i).disk := by
    apply (D i).mem_disk.mpr
    have he : (D i).e = chartAt ℂ i.val := by simp [ChartDisk.e, hDc i]
    refine ⟨?_, ?_⟩
    · rw [he]; exact mem_chart_source ℂ i.val
    · rw [he, hz i]; exact mem_ball_self (D i).pos
  have ham (i x : V) (hx : x ∈ U i) : x.val ∈ (E i).source ∧ E i x.val ∈ A i :=
    (D i).mem_disk.mp hx
  have hc (i : V) : IsConnected (D i).disk :=
    ((convex_ball _ _).isConnected ⟨_, mem_ball_self (D i).pos⟩).image _
      ((E i).symm.continuousOn.mono (D i).ball_target)
  have hUo (i : V) : IsOpen (U i) := (D i).isOpen_disk.preimage continuous_subtype_val
  have hUconn (i : V) : IsConnected (U i) := by
    refine ⟨⟨i, hmem i⟩, IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    change IsPreconnected (Subtype.val '' (Subtype.val ⁻¹' (D i).disk : Set V))
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_self_of_subset_left (hVsub i)]
    exact (hc i).isPreconnected
  have hUsc (i : V) : SecondCountableTopology (U i) := by
    let : SecondCountableTopology (E i).source := (E i).secondCountableTopology_source
    have he : IsEmbedding (fun x : U i ↦ (x.val : X)) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact (he.codRestrict _ fun x ↦ (ham i x x.property).1).secondCountableTopology
  choose F hFa hFr using fun i ↦ (hh (D i)).exists_analyticOnNhd_ball_re_eq
  have hreal (i x : V) (hx : x ∈ U i) : (F i (E i x.val)).re = u x.val := by
    have H := hFr i (ham i x hx).2
    change (F i (E i x.val)).re = u ((E i).symm (E i x.val)) at H
    rwa [(E i).left_inv (ham i x hx).1] at H
  have htrans (i : V) (x : X) (hx : x ∈ (D i).disk) :
      Tendsto (E i) (𝓝 x) (𝓝 (E i x)) :=
    ((E i).continuousAt ((D i).mem_disk.mp hx).1).tendsto
  have noConst (x : V) : ¬ ∀ᶠ y in 𝓝 x.val, u y = u x.val := by
    let S : Set V := {y | ∀ᶠ z in 𝓝 y.val, u z = u x.val}
    intro hx
    have hSo : IsOpen S :=
      (isOpen_setOfPred_eventually_nhds (p := fun z : X ↦ u z = u x.val)).preimage
        continuous_subtype_val
    have hSc : IsClosed S := isClosed_of_closure_subset fun i hi ↦ by
      obtain ⟨j, hjU, hjS⟩ := mem_closure_iff.mp hi _ (hUo i) (hmem i)
      have hj' : ∀ᶠ y in 𝓝 j.val, u y = u x.val := hjS
      have ht := (E i).continuousAt_symm ((E i).map_source (ham i j hjU).1)
      have hev : (u ∘ (E i).symm) =ᶠ[𝓝 (E i j.val)] fun _ ↦ u x.val :=
        ht.eventually (p := fun y ↦ u y = u x.val) (by
          rw [(E i).left_inv (ham i j hjU).1]
          exact hj')
      have ha : AnalyticOnNhd ℝ (u ∘ (E i).symm) (A i) :=
        fun z hz' ↦ HarmonicAt.analyticAt (hh (D i) z hz')
      have he := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected (ham i j hjU).2 hev
      change ∀ᶠ y in 𝓝 i.val, u y = u x.val
      filter_upwards [(D i).isOpen_disk.mem_nhds (hmem i)] with y hy
      have hy' := (D i).mem_disk.mp hy
      have H := he hy'.2
      change u ((E i).symm (E i y)) = u x.val at H
      rwa [(E i).left_inv hy'.1] at H
    have h := IsClopen.eq_univ ⟨hSc, hSo⟩ (⟨x, hx⟩ : S.Nonempty)
    obtain ⟨p, q, hpq⟩ := hnc
    have hp : p ∈ S := h ▸ mem_univ _
    have hq : q ∈ S := h ▸ mem_univ _
    exact hpq (Eventually.self_of_nhds hp |>.trans (Eventually.self_of_nhds hq).symm)
  let v (i x : V) := (F i (E i x.val)).im
  apply secondCountable_of_localConjugates U (fun x ↦ u x.val) v hUo hmem hUconn hUsc
  · intro i
    have he : ContinuousOn (fun x : V ↦ E i x.val) (U i) :=
      (E i).continuousOn.comp continuous_subtype_val.continuousOn (fun x hx ↦ (ham i x hx).1)
    have hcF := (hFa i).continuousOn.comp he (fun x hx ↦ (ham i x hx).2)
    refine hcF.congr fun x hx ↦ ?_
    apply Complex.ext
    · exact (hreal i x hx).symm
    · rfl
  · intro i j x hxi hxj
    let f : ℂ → ℂ := F i - F j ∘ (E j ∘ (E i).symm)
    have hX : x.val ∈ (D i).disk ∩ (D j).disk := ⟨hxi, hxj⟩
    let W := A i ∩ (E i).symm ⁻¹' (D j).disk
    have hWo : IsOpen W := ((E i).symm.continuousOn.mono (D i).ball_target).isOpen_inter_preimage
      isOpen_ball (D j).isOpen_disk
    have hxW : E i x.val ∈ W :=
      ⟨(ham i x hxi).2, by
        change (E i).symm (E i x.val) ∈ (D j).disk
        rw [(E i).left_inv (ham i x hxi).1]
        exact hxj⟩
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds hxW)
    have hfa : AnalyticOnNhd ℂ f (ball (E i x.val) r) := by
      intro z hz'
      have ⟨ha, hb⟩ := hrW hz'
      have ht := (D i).ball_target ha
      have hs := (D j).mem_disk.mp hb
      have hchange := analyticAt_chart_change (D i).chart (D j).chart
        ((E i).map_target ht) hs.1
      change AnalyticAt ℂ (E j ∘ (E i).symm) (E i ((E i).symm z)) at hchange
      rw [(E i).right_inv ht] at hchange
      exact (hFa i z ha).sub ((hFa j ((E j ∘ (E i).symm) z) hs.2).comp hchange)
    have hfr : ∀ z ∈ ball (E i x.val) r, (f z).re = 0 := by
      intro z hz'
      have ⟨ha, hb⟩ := hrW hz'
      have ht := (D i).ball_target ha
      have hs := (D j).mem_disk.mp hb
      have hi := hFr i ha
      have hj := hFr j hs.2
      change (F i z).re = u ((E i).symm z) at hi
      change (F j (E j ((E i).symm z))).re = u ((E j).symm (E j ((E i).symm z))) at hj
      rw [(E j).left_inv hs.1] at hj
      exact sub_eq_zero.mpr (hi.trans hj.symm)
    obtain ⟨k, hk⟩ := hfa.eq_const_of_re_eq_const hfr isOpen_ball
      ((convex_ball _ _).isConnected ⟨_, mem_ball_self hr⟩)
    have he : ∀ᶠ y in 𝓝 x.val, (f (E i y)).im = (f (E i x.val)).im :=
      (htrans i x hxi).eventually (Filter.mem_of_superset
        (isOpen_ball.mem_nhds (mem_ball_self hr)) fun z hz' ↦ congrArg Complex.im
          ((hk z hz').trans (hk _ (mem_ball_self hr)).symm))
    have he' := continuous_subtype_val.continuousAt.eventually he
    filter_upwards [he', (hUo i).mem_nhds hxi] with y hy hiy
    simpa [f, v, (E i).left_inv (ham i y hiy).1, (E i).left_inv (ham i x hxi).1] using hy
  · intro i x hxi
    have hza := hFa i _ (ham i x hxi).2
    have hncF : ¬ F i =ᶠ[𝓝 (E i x.val)] fun _ ↦ F i (E i x.val) := by
      intro H
      apply noConst x
      filter_upwards [(htrans i x hxi).eventually H, (D i).isOpen_disk.mem_nhds hxi] with y hy hyD
      have hyV : y ∈ V := hVsub i hyD
      exact (hreal i ⟨y, hyV⟩ hyD).symm.trans ((congrArg Complex.re hy).trans (hreal i x hxi))
    have hne : ∀ᶠ z in 𝓝[≠] (E i x.val), F i z ≠ F i (E i x.val) :=
      (hza.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hncF
    have he : ∀ᶠ z in 𝓝 (E i x.val), F i z = F i (E i x.val) → z = E i x.val := by
      have h := eventually_nhdsWithin_iff.mp hne
      exact h.mono fun z hz' h' ↦ by
        by_contra hn
        exact hz' hn h'
    filter_upwards [continuous_subtype_val.continuousAt.eventually ((htrans i x hxi).eventually he),
      (hUo i).mem_nhds hxi] with y hy hyU heq heq'
    apply Subtype.ext
    apply (E i).injOn (ham i y hyU).1 (ham i x hxi).1
    exact hy (Complex.ext ((hreal i y hyU).trans (heq.trans (hreal i x hxi).symm)) heq')

end Conjugates

end Charts

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] [T2Space X] [ConnectedSpace X]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] [T2Space X] in
private theorem isConnected_compl_of_collar {K W : Set X} (hK : IsClosed K) (hW : IsOpen W)
    (hKW : K ⊆ W) (hKne : K.Nonempty) (hAnn : IsConnected (W \ K)) :
    IsConnected Kᶜ := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  obtain ⟨a, haW, haK⟩ := hAnn.nonempty
  have key (x : X) (hx : x ∈ Kᶜ) : (connectedComponentIn Kᶜ x ∩ (W \ K)).Nonempty := by
    let C := connectedComponentIn Kᶜ x
    by_contra H
    have hcW : C ⊆ Wᶜ := by
      intro y hy hyW
      exact H ⟨y, hy, hyW, connectedComponentIn_subset _ _ hy⟩
    have hcl : closure C ⊆ Kᶜ :=
      (closure_minimal hcW hW.isClosed_compl).trans (compl_subset_compl.mpr hKW)
    have hxC : x ∈ C := mem_connectedComponentIn hx
    have ho : IsOpen C := hK.isOpen_compl.connectedComponentIn
    have hc : IsClosed C := isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure hxC) hcl)
    have h := IsClopen.eq_univ ⟨hc, ho⟩ ⟨x, hxC⟩
    obtain ⟨p, hp⟩ := hKne
    have hpC : p ∈ C := h.symm ▸ mem_univ p
    exact connectedComponentIn_subset Kᶜ x hpC hp
  have eq : connectedComponentIn Kᶜ a = Kᶜ := by
    apply (connectedComponentIn_subset _ _).antisymm
    intro x hx
    obtain ⟨y, hy, hyW⟩ := key x hx
    have H : W \ K ⊆ connectedComponentIn Kᶜ y :=
      hAnn.isPreconnected.subset_connectedComponentIn hyW (sdiff_subset_compl W K)
    have hxy := connectedComponentIn_eq hy
    have hya := connectedComponentIn_eq (H (show a ∈ W \ K from ⟨haW, haK⟩))
    rw [← hya, ← hxy]
    exact mem_connectedComponentIn hx
  rw [← eq]
  exact isConnected_connectedComponentIn_iff.mpr haK

private theorem norm_shift_sub_shift (c : ℂ) (a b : ℝ) :
    ‖(c + (a : ℂ)) - (c + (b : ℂ))‖ = |a - b| := by
  rw [add_sub_add_left_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem radialBump_half_lt {r : ℝ} (hr : 0 < r) {z a : ℂ}
    (h : ‖z - a‖ = 5 * r / 4) : 1 / 2 < radialBump r a z := by
  refine lt_of_lt_of_le ?_ (le_max_right 0 _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog, h, max_eq_right (by linarith : r ≤ 5 * r / 4),
    ← Real.log_div (by positivity : 2 * r ≠ 0) (by positivity : 5 * r / 4 ≠ 0)]
  have eq : 2 * r / (5 * r / 4) = 8 / 5 := by field_simp; ring
  rw [eq]
  have hl : Real.log 2 < Real.log ((8 / 5 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith

end Surface

set_option linter.dupNamespace false in
/-- **Radó's theorem.** Every connected Riemann surface is second countable: if $X$ is a
connected Hausdorff topological space with an atlas of charts to $\mathbb{C}$ whose transition
maps are of class $C^1$ over $\mathbb{C}$ (that is, holomorphic), then the topology of $X$ is
second countable.

Source: John Hamal Hubbard, *Teichmüller theory and applications to geometry, topology, and
dynamics. Vol. 1*, §1.3. Via leanprover/lean-eval@38361be, problem `rado_riemannSurface`. -/
public theorem rado_riemannSurface {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] :
    SecondCountableTopology X
    := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let e := chartAt ℂ x
  let c := e x
  obtain ⟨R, hR, hRt⟩ := Metric.mem_nhds_iff.mp (chart_target_mem_nhds ℂ x)
  let r := R / 8
  have hr : 0 < r := by positivity
  have hD6 : closedBall c (6 * r) ⊆ e.target :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hRt
  have hD4 : closedBall c (4 * r) ⊆ e.target :=
    (closedBall_subset_closedBall (by linarith)).trans hD6
  let D : ChartDisk (univ : Set X) :=
    ⟨x, c, 6 * r, by positivity, fun z hz ↦ ⟨hD6 hz, mem_univ _⟩⟩
  let D' : ChartDisk (univ : Set X) :=
    ⟨x, c, 4 * r, by positivity, fun z hz ↦ ⟨hD4 hz, mem_univ _⟩⟩
  let K := D'.closedDisk
  let V := Kᶜ
  have ho : IsOpen V := D'.isClosed_closedDisk.isOpen_compl
  have hc : IsConnected V := by
    apply isConnected_compl_of_collar D'.isClosed_closedDisk D.isOpen_disk
    · exact image_mono (closedBall_subset_ball (by linarith))
    · exact ⟨e.symm c, c, mem_closedBall_self (by positivity), rfl⟩
    · let A := ball c (6 * r) \ closedBall c (4 * r)
      have eq : D.disk \ K = e.symm '' A := by
        ext w
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hn⟩
          exact ⟨z, ⟨hz, fun hzK ↦ hn ⟨z, hzK, rfl⟩⟩, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
          rintro ⟨w, hw, heq⟩
          have he := e.symm.injOn (hD4 hw) (hD6 (ball_subset_closedBall hz.1)) heq
          exact hz.2 (he ▸ hw)
      rw [eq]
      have hA : IsPathConnected A := by
        let p := c + ((5 * r : ℝ) : ℂ)
        have hp : dist p c = 5 * r := by
          rw [dist_eq_norm]
          simpa [p, abs_of_pos (by positivity : 0 < 5 * r)] using norm_shift_sub_shift c (5 * r) 0
        have hpA : p ∈ A := by
          change p ∈ ball c _ ∧ p ∉ closedBall c _
          simp only [mem_ball, mem_closedBall, hp, not_le]
          constructor <;> linarith
        refine ⟨p, hpA, fun z hz ↦ ?_⟩
        have hz₁ : 4 * r < ‖z - c‖ := by
          simpa only [mem_closedBall, dist_eq_norm, not_le] using hz.2
        have hz₂ : ‖z - c‖ < 6 * r := by simpa only [mem_ball, dist_eq_norm] using hz.1
        have hp' : ‖p - c‖ = 5 * r := by rwa [← dist_eq_norm]
        let lo := min (5 * r) ‖z - c‖
        let hi := (max (5 * r) ‖z - c‖ + 6 * r) / 2
        have hlo : 4 * r < lo := lt_min (by linarith) hz₁
        have hm : max (5 * r) ‖z - c‖ < 6 * r := max_lt (by linarith) hz₂
        have hhi : max (5 * r) ‖z - c‖ ≤ hi := by dsimp [hi]; linarith
        have he : lo < hi := by
          dsimp [lo, hi]
          linarith [min_le_left (5 * r) ‖z - c‖, le_max_left (5 * r) ‖z - c‖]
        have hann := Complex.isPathConnected_closedAnnulus (c := c)
          (δ := lo) (r := hi) (by linarith) he
        refine (hann.joinedIn p ?_ z ?_).mono ?_
        · change lo ≤ ‖p - c‖ ∧ ‖p - c‖ ≤ hi
          rw [hp']
          exact ⟨min_le_left .., (le_max_left ..).trans hhi⟩
        · exact ⟨min_le_right .., (le_max_right ..).trans hhi⟩
        · intro w hw
          change w ∈ ball c (6 * r) ∧ w ∉ closedBall c (4 * r)
          simp only [mem_ball, mem_closedBall, dist_eq_norm, not_le]
          exact ⟨lt_of_le_of_lt hw.2 (by dsimp [hi]; linarith), hlo.trans_le hw.1⟩
      exact hA.isConnected.image _ (e.symm.continuousOn.mono
        fun _ hz ↦ hD6 (ball_subset_closedBall hz.1))
  let a := c + ((3 * r : ℝ) : ℂ)
  let b := c + ((-3 * r : ℝ) : ℂ)
  have hca : ‖a - c‖ = 3 * r := by
    simpa [a, abs_of_pos (by positivity : 0 < 3 * r)] using norm_shift_sub_shift c (3 * r) 0
  have hcb : ‖b - c‖ = 3 * r := by
    calc
      ‖b - c‖ = |(-3 * r)| := by
        simpa only [Complex.ofReal_zero, add_zero, sub_zero] using norm_shift_sub_shift c (-3 * r) 0
      _ = 3 * r := by rw [abs_of_neg (by linarith)]; ring
  have hab : ‖a - b‖ = 6 * r := by
    rw [show a = c + ((3 * r : ℝ) : ℂ) from rfl, show b = c + ((-3 * r : ℝ) : ℂ) from rfl,
      norm_shift_sub_shift, abs_of_pos (by linarith)]
    ring
  have hV (q : ℂ) (hq : ‖q - c‖ = 3 * r) :
      ∀ y ∈ V, y ∈ e.source → r < ‖e y - q‖ := by
    intro y hy hys
    have hn : 4 * r < ‖e y - c‖ := by
      by_contra! hn
      exact hy (D'.mem_closedDisk.mpr ⟨hys, mem_closedBall.mpr (by rwa [dist_eq_norm])⟩)
    have h : ‖e y - c‖ ≤ ‖e y - q‖ + ‖q - c‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact dist_triangle _ _ _
    linarith
  let f := chartBump D r a
  let g := chartBump D r b
  have hf : ChartSubharmonic V f :=
    chartBump_subharmonic hr (by change _ ≤ 6 * r; linarith) (hV a hca)
  have hg : ChartSubharmonic V g :=
    chartBump_subharmonic hr (by change _ ≤ 6 * r; linarith) (hV b hcb)
  have hl (q : ℂ) (y : X) : 0 ≤ chartBump D r q y ∧ chartBump D r q y ≤ 1 := by
    unfold chartBump
    split
    · exact ⟨radialBump_nonneg .., radialBump_le_one hr ..⟩
    · norm_num
  have hfg (y : X) : f y ≤ 1 - g y := by
    by_cases hy : y ∈ e.source
    · have hdist : 2 * r ≤ ‖e y - a‖ ∨ 2 * r ≤ ‖e y - b‖ := by
        by_contra! H
        have hd := dist_triangle a (e y) b
        simp only [dist_eq_norm, hab, norm_sub_rev a (e y)] at hd
        linarith [H.1, H.2]
      rcases hdist with ha | hb
      · have hz : f y = 0 := by
          unfold f chartBump
          rw [ite_eq_left (show y ∈ D.e.source from hy)]
          exact radialBump_zero hr ha
        rw [hz]; exact sub_nonneg.mpr (hl b y).2
      · have hz : g y = 0 := by
          unfold g chartBump
          rw [ite_eq_left (show y ∈ D.e.source from hy)]
          exact radialBump_zero hr hb
        rw [hz, sub_zero]; exact (hl a y).2
    · have hz : g y = 0 := by
        unfold g chartBump
        exact ite_eq_right (show y ∉ D.e.source from hy)
      rw [hz, sub_zero]; exact (hl a y).2
  have hfP : PerronCandidate V g f := ⟨hf, fun y ↦ ⟨(hl a y).1, hfg y⟩⟩
  have hnonconst : ∃ p q : V, perron V g p.val ≠ perron V g q.val := by
    let w (t : ℝ) := c + ((t * r : ℝ) : ℂ)
    have hw (t : ℝ) (ht : |t| = 17 / 4) : ‖w t - c‖ = 17 * r / 4 := by
      have h := norm_shift_sub_shift c (t * r) 0
      simp only [Complex.ofReal_zero, add_zero, sub_zero, abs_mul, abs_of_pos hr, ht] at h
      unfold w
      rw [h]
      ring
    have wtarget (t : ℝ) (ht : |t| = 17 / 4) : w t ∈ e.target :=
      hD6 (mem_closedBall.mpr (by rw [dist_eq_norm, hw t ht]; linarith))
    have wV (t : ℝ) (ht : |t| = 17 / 4) : e.symm (w t) ∈ V := by
      intro hh
      have hz := (D'.mem_closedDisk.mp hh).2
      change e (e.symm (w t)) ∈ closedBall c (4 * r) at hz
      rw [e.right_inv (wtarget t ht), mem_closedBall, dist_eq_norm, hw t ht] at hz
      linarith
    let p : V := ⟨e.symm (w (17 / 4)), wV _ (by norm_num)⟩
    let q : V := ⟨e.symm (w (-17 / 4)), wV _ (by norm_num)⟩
    have hp : 1 / 2 < f p.val := by
      change 1 / 2 < chartBump D r a (e.symm (w (17 / 4)))
      unfold chartBump
      rw [ite_eq_left (show e.symm (w (17 / 4)) ∈ D.e.source from
        e.map_target (wtarget _ (by norm_num)))]
      change 1 / 2 < radialBump r a (e (e.symm (w (17 / 4))))
      rw [e.right_inv (wtarget (17 / 4) (by norm_num))]
      apply radialBump_half_lt hr
      change ‖(c + _) - (c + _)‖ = _
      rw [norm_shift_sub_shift, abs_of_pos (by linarith)]
      ring
    have hq : 1 / 2 < g q.val := by
      change 1 / 2 < chartBump D r b (e.symm (w (-17 / 4)))
      unfold chartBump
      rw [ite_eq_left (show e.symm (w (-17 / 4)) ∈ D.e.source from
        e.map_target (wtarget _ (by norm_num)))]
      change 1 / 2 < radialBump r b (e (e.symm (w (-17 / 4))))
      rw [e.right_inv (wtarget (-17 / 4) (by norm_num))]
      apply radialBump_half_lt hr
      change ‖(c + _) - (c + _)‖ = _
      rw [norm_shift_sub_shift, abs_of_neg (by linarith)]
      ring
    have inst : Nonempty {v // PerronCandidate V g v} := ⟨⟨f, hfP⟩⟩
    have hle : f p.val ≤ perron V g p.val :=
      le_ciSup (f := fun v : {v // PerronCandidate V g v} ↦ v.val p.val)
        ⟨1 - g p.val, forall_mem_range.mpr fun v ↦ (v.property.2 p.val).2⟩ ⟨f, hfP⟩
    have hge : perron V g q.val ≤ 1 - g q.val := ciSup_le fun v ↦ (v.property.2 q.val).2
    exact ⟨p, q, by linarith⟩
  let : SecondCountableTopology V :=
    secondCountable_of_chartHarmonic ho hc
      (fun T ↦ harmonicOnNhd_perron_disk T hg (fun y ↦ (hl b y).1) ⟨⟨f, hfP⟩⟩) hnonconst
  let : SecondCountableTopology e.source := e.secondCountableTopology_source
  let cover : Bool → Set X := fun b ↦ if b then e.source else V
  have hcover : (⋃ b, cover b) = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ e.source
    · exact mem_iUnion.mpr ⟨true, hy⟩
    · exact mem_iUnion.mpr ⟨false, fun hK ↦ hy (D'.mem_closedDisk.mp hK).1⟩
  have hs (b : Bool) : SecondCountableTopology (cover b) := by cases b <;> assumption
  exact secondCountableTopology_of_countable_cover
    (fun b ↦ by cases b <;> first | exact ho | exact e.open_source) hcover

end MathlibExt.Geometry.RadoTheoremWanted.Geometry
