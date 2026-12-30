/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014.Radial
import MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014.Diagonal
import MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014.Polygon
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Filling polygonal circles

Induct on the size of a marking. Normalize the source body to a round disk so a diagonal
between any two boundary points splits the disk into two genuine convex bodies. In the
convex case extend radially, and otherwise split at the visible diagonal.
-/

open Set Function Filter Topology Metric

namespace MathlibExt.Geometry.PlanarFilling

variable {s K V : Set ℂ} {f : ℂ → ℂ}

private theorem slit {n : ℕ} (hs : Body s) (hf : Chart (frontier s) f)
    (hm : Marking (f '' frontier s) V) (hn : V.ncard = n) :
    ∃ F, Chart s F ∧ EqOn F f (frontier s) := by
  induction n using Nat.strongRecOn generalizing s f V with
  | ind n ih =>
    obtain ⟨e, hd, he, hc, hc'⟩ := hs.round
    have hmap : MapsTo e.symm (sphere 0 1) (frontier s) := by
      rw [← he]; rintro _ ⟨x, hx, rfl⟩; simpa
    let g := f ∘ e.symm
    have hg := hf.comp (hc'.mono (subset_univ _)) hmap
    have hK : g '' sphere 0 1 = f '' frontier s := by
      rw [show g = f ∘ e.symm from rfl, image_comp, ← he, ← image_comp e.symm e]
      simp
    have hm' : Marking (g '' sphere 0 1) V := hK.symm ▸ hm
    obtain ⟨C, p, a, b, hcor⟩ := hm'.corner hg rfl
    obtain ⟨U, W, hu, hw, hu', hw', hbu, hbw, hdis, hext, hfr, hfr'⟩ := hf.jordan hs
    rw [← hK] at hfr
    rcases hcor.diagonal hm.finite hu hu'.isPreconnected hfr hbu with hcv | ⟨x, hx, y, hy, hne, hop⟩
    · have hi : U ⊆ interior (closure U) := interior_maximal subset_closure hu
      have huW : interior (closure U) ⊆ U := by
        intro x hx
        by_contra hn'
        have hb : x ∈ frontier W := by
          rw [hfr', ← hK, ← hfr, hu.frontier_eq]; exact ⟨interior_subset hx, hn'⟩
        obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hb.1 _ (mem_interior_iff_mem_nhds.mp hx)
        obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp hy _ (hw.mem_nhds hy')
        exact disjoint_left.mp hdis hz' hz
      have ht : Body (closure U) := ⟨hbu.isCompact_closure, hcv.closure, hu'.nonempty.mono hi⟩
      refine convex_fill hs ht hf ?_
      rw [isClosed_closure.frontier_eq, Subset.antisymm huW hi, ← hu.frontier_eq, hfr, hK]
    · have ds : Disjoint W (g '' sphere 0 1) := by
        rw [hK, ← hfr', hw.frontier_eq]; exact disjoint_left.mpr fun _ h h' ↦ h'.2 h
      have dx : Disjoint (g '' sphere 0 1) (openSegment ℝ x y) := by
        rw [← hfr, hu.frontier_eq]; exact disjoint_left.mpr fun _ h h' ↦ h.2 (hop h')
      have recurse : ∀ {s : Set ℂ} {g : ℂ → ℂ} {T : Set ℂ}, Body s → Chart (frontier s) g →
          Marking (g '' frontier s) T → T.ncard < V.ncard →
          ∃ F, Chart s F ∧ EqOn F g (frontier s) := by
        intro s' g' T hs' hg' hm'' hn'
        exact ih T.ncard (hn'.trans_eq hn) hs' hg' hm'' rfl
      obtain ⟨G, hG, eG⟩ := cut_disk hg hm' hw'.isPreconnected hbw (hfr'.trans hK.symm)
        ds hx hy hne dx (hdis.symm.mono_right hop) recurse
      refine ⟨G ∘ e, hG.comp (hc.mono (subset_univ _)) (fun x hx ↦ hd ▸ mem_image_of_mem e hx), ?_⟩
      intro z hz
      have hem : e z ∈ sphere 0 1 := he ▸ mem_image_of_mem e hz
      rw [comp_apply, eG hem]
      simp

private noncomputable def carrier (p : ℂ × ℂ) : Set ℂ := line[ℝ, p.1, p.2]

private theorem marking_lines {S : Set (ℂ × ℂ)} (hs : S.Finite)
    (hk : ∀ z ∈ K, ∃ p ∈ S, z ∈ carrier p) : ∃ V, Marking K V := by
  let T := carrier '' S
  have ht := hs.image carrier
  have closed (L) (hl : L ∈ T) : IsClosed L := by
    obtain ⟨p, _, rfl⟩ := hl
    exact AffineSubspace.isClosed_of_finiteDimensional _
  have small (L) (hl : L ∈ T) (M) (hm : M ∈ T) (hne : M ≠ L) : (L ∩ M).Finite := by
    obtain ⟨p, _, rfl⟩ := hl
    obtain ⟨q, _, rfl⟩ := hm
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra h
    apply hne
    have ep : line[ℝ, x, y] = line[ℝ, p.1, p.2] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hx.1 hy.1 h
    have eq : line[ℝ, x, y] = line[ℝ, q.1, q.2] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hx.2 hy.2 h
    exact congrArg (fun l : AffineSubspace ℝ ℂ ↦ (l : Set ℂ)) (eq.symm.trans ep)
  let V := ⋃ L ∈ T, ⋃ M ∈ T \ {L}, L ∩ M
  have hv : V.Finite := ht.biUnion fun L hL ↦ ht.sdiff.biUnion fun M hM ↦ small L hL M hM.1 hM.2
  refine ⟨V ∩ K, hv.inter_of_left _, inter_subset_right, fun s hsub hc ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact convex_empty
  obtain ⟨p, hp, hxp⟩ := hk _ (hsub hx).1
  let L := carrier p
  have hL : L ∈ T := mem_image_of_mem _ hp
  let R := ⋃ M ∈ T \ {L}, M
  have hR : IsClosed R := ht.sdiff.isClosed_biUnion fun M hM ↦ closed M hM.1
  have clear {y} (hy : y ∈ s) (hyl : y ∈ L) (hyr : y ∈ R) : False := by
    obtain ⟨M, hM, hyM⟩ := mem_iUnion₂.mp hyr
    exact (hsub hy).2 ⟨mem_iUnion₂.mpr ⟨L, hL, mem_iUnion₂.mpr ⟨M, hM, hyl, hyM⟩⟩, (hsub hy).1⟩
  have hcov : s ⊆ L ∪ R := by
    intro y hy
    obtain ⟨q, hq, he⟩ := hk _ (hsub hy).1
    by_cases hq' : carrier q = L
    · exact .inl (hq' ▸ he)
    · exact .inr (mem_iUnion₂.mpr ⟨_, ⟨mem_image_of_mem _ hq, hq'⟩, he⟩)
  have hl : s ⊆ L := (isPreconnected_iff_subset_of_disjoint_closed.mp hc _ _ (closed L hL) hR hcov
    (eq_empty_of_forall_notMem fun _ hy ↦ clear hy.1 hy.2.1 hy.2.2)).resolve_right
      (fun h ↦ clear hx hxp (h hx))
  apply convex_of_line (p := p.1) (v := p.2 - p.1) hc
  intro y hy
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (show y ∈ line[ℝ, p.1, p.2] from hl hy)
  exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]; exact add_comm ..⟩

private theorem selection {S : Set (ℂ × ℂ)} (hs : S.Finite) (hc : ContinuousOn f s)
    (hi : InjOn f s) (hp : ∀ x ∈ s, ∃ p ∈ S, f x = p.1 * x + p.2) : Chart s f := by
  let φ (p : ℂ × ℂ) (x : ℂ) := p.1 * x + p.2
  have : Finite S := hs.to_subtype
  obtain ⟨K, hK⟩ := Finite.exists_le (fun p : S ↦ max ‖p.val.1‖ ‖p.val.1‖⁻¹)
  refine ⟨hc, hi, max K 0, le_max_right .., fun x hx ↦ ?_⟩
  have hnear : ∀ᶠ y in 𝓝[s] x, ∀ p ∈ S, f y = φ p y → f x = φ p x := by
    apply hs.eventually_all.mpr
    intro p _
    by_cases h : f x = φ p x
    · exact Eventually.of_forall fun _ _ ↦ h
    have hg : Continuous (φ p) := by unfold φ; fun_prop
    have hd : Tendsto (fun y ↦ f y - φ p y) (𝓝[s] x) (𝓝 (f x - φ p x)) :=
      (hc x hx).sub hg.continuousWithinAt
    filter_upwards [hd.eventually (eventually_ne_nhds (sub_ne_zero.mpr h))] with y hy using
      fun he ↦ (hy (sub_eq_zero.mpr he)).elim
  filter_upwards [self_mem_nhdsWithin, hnear] with y hy hn
  obtain ⟨p, hps, he⟩ := hp y hy
  have he' : f x = p.1 * x + p.2 := hn p hps he
  by_cases hz : p.1 = 0
  · have eq : x = y := hi hx hy (by rw [he, he', hz, zero_mul, zero_add, zero_mul, zero_add])
    simp [eq]
  have hd := (hK ⟨p, hps⟩).trans (le_max_left K 0)
  rw [he, he', dist_add_right, dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
  exact ⟨mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hd) dist_nonneg,
    le_trans (by rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)] :
      _ ≤ ‖p.1‖⁻¹ * (‖p.1‖ * dist x y))
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hd) (by positivity))⟩

/-- An injective continuous selection of finitely many complex affine maps on a polygonal
convex boundary extends across the body with uniform local two-sided bounds. -/
public theorem fill (hs : Body s) (hc : ContinuousOn f (frontier s)) (hi : InjOn f (frontier s))
    {S : Set (ℂ × ℂ)} (hS : S.Finite) (hp : ∀ x ∈ frontier s, ∃ p ∈ S, f x = p.1 * x + p.2)
    {T : Set (ℂ × ℂ)} (hT : T.Finite)
    (ht : ∀ x ∈ frontier s, ∃ p ∈ T, ∃ t : ℝ, x = p.1 + t • p.2) :
    ∃ F, Chart s F ∧ EqOn F f (frontier s) := by
  let L (p q : ℂ × ℂ) := (p.1 * q.1 + p.2, p.1 * q.1 + p.2 + p.1 * q.2)
  have hline (y) (hy : y ∈ f '' frontier s) : ∃ l ∈ image2 L S T, y ∈ carrier l := by
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨p, hps, he⟩ := hp x hx
    obtain ⟨q, hqt, t, rfl⟩ := ht x hx
    refine ⟨L p q, ⟨p, hps, q, hqt, rfl⟩, ?_⟩
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨t, ?_⟩
    rw [he, AffineMap.lineMap_apply_module]
    simp only [L, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  obtain ⟨V, hm⟩ := marking_lines (hS.image2 L hT) hline
  exact slit hs (selection hS hc hi hp) hm rfl

end MathlibExt.Geometry.PlanarFilling
