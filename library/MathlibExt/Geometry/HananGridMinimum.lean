/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.RectilinearSteinerGrid
import MathlibExt.Probability.SampleMedianInterval

/-!
# Optimal rectilinear Steiner trees on a Hanan grid

The proof rounds a competitor's coordinates onto the grid one axis at a time.

## References

* [M. Hanan, *On Steiner's Problem with Rectilinear Distance*][hanan1966steiner]
  (not read; unverified).
* [T. L. Snyder, *On the Exact Location of Steiner Points in General Dimension*
  (abstract)][snyder1992exact].
* [S. A. Chowdhury et al., *Phylogenetic analysis of multiprobe fluorescence in situ hybridization
  data from tumor cell populations* (§2.3, Theorem 1 and Algorithm 1)][chowdhury2013phylogenetic]
  (not read; unverified).
-/

namespace RectilinearSteiner

open Finset SimpleGraph

-- Enumerate the indices, not their values: repeated observations count separately.
open MathlibExt.Probability.Statistics.Measurement in
private theorem exists_sample_le {ι : Type*} (E : Finset ι) (p : ι → ℝ) (x : ℝ)
    (hE : E.Nonempty) : ∃ j ∈ E, ∑ k ∈ E, |p j - p k| ≤ ∑ k ∈ E, |x - p k| := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hE).ne'
  let e : Fin (n + 1) ≃ E := (E.equivFinOfCardEq hn).symm
  let s (i : Fin (n + 1)) := p (e i)
  have reindex (t : ℝ) : (∑ i, |s i - t|) = ∑ k ∈ E, |t - p k| := calc
    _ = ∑ k : E, |p k - t| := e.sum_comp (fun k : E => |p k - t|)
    _ = ∑ k ∈ E, |p k - t| := sum_coe_sort E (fun k => |p k - t|)
    _ = _ := sum_congr rfl fun _ _ => abs_sub_comm _ _
  have hmed : lowerMedian s ≤ upperMedian s :=
    monotone_orderStatistic s (Fin.mk_le_mk.mpr (by omega))
  have hle := (MetaMathlibExt.forall_sum_abs_sub_le_iff_mem_median_interval s _).mpr
    ⟨le_rfl, hmed⟩ x
  let j := e (Tuple.sort s ⟨n / 2, by omega⟩)
  rw [reindex, reindex] at hle
  exact ⟨j, j.prop, hle⟩

-- Move every occurrence of x together. Only edges with exactly one endpoint at x change.
private theorem exists_slide {ι : Type*} (E : Finset ι) (u v : ι → ℝ) (x : ℝ)
    (A : Finset ℝ) (hA : A.Nonempty) (hu : ∀ e, u e ≠ x → u e ∈ A)
    (hv : ∀ e, v e ≠ x → v e ∈ A) :
    ∃ y ∈ A, ∑ e ∈ E, |(if u e = x then y else u e) - (if v e = x then y else v e)| ≤
      ∑ e ∈ E, |u e - v e| := by
  classical
  let B e := (u e = x ∧ v e ≠ x) ∨ (v e = x ∧ u e ≠ x)
  let other e := if u e = x then v e else u e
  obtain ⟨y, hy, hmed⟩ : ∃ y ∈ A, ∑ e ∈ E.filter B, |y - other e| ≤
      ∑ e ∈ E.filter B, |x - other e| := by
    rcases (E.filter B).eq_empty_or_nonempty with h | h
    · exact ⟨_, hA.choose_spec, by simp [h]⟩
    obtain ⟨j, hj, hle⟩ := exists_sample_le _ other x h
    refine ⟨other j, ?_, hle⟩
    rcases (mem_filter.mp hj).2 with ⟨h₁, h₂⟩ | ⟨_, h₂⟩
    · simpa [other, h₁] using hv j h₂
    · simpa [other, h₂] using hu j h₂
  let cost t e := |(if u e = x then t else u e) - (if v e = x then t else v e)|
  have boundary t : ∑ e ∈ E.filter B, cost t e = ∑ e ∈ E.filter B, |t - other e| := by
    refine sum_congr rfl fun e he => ?_
    rcases (mem_filter.mp he).2 with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩ <;>
      simp [cost, other, h₁, h₂, abs_sub_comm]
  have rest : ∑ e ∈ E.filter (fun e => ¬ B e), cost y e =
      ∑ e ∈ E.filter (fun e => ¬ B e), cost x e := by
    refine sum_congr rfl fun e he => ?_
    have h := (mem_filter.mp he).2
    by_cases h₁ : u e = x <;> by_cases h₂ : v e = x <;> simp_all [B, cost]
  refine ⟨y, hy, ?_⟩
  have stay (t : ℝ) : (if t = x then x else t) = t := by split <;> simp_all
  suffices ∑ e ∈ E, cost y e ≤ ∑ e ∈ E, cost x e by simpa only [cost, stay] using this
  rw [← sum_filter_add_sum_filter_not E B (cost y), ← sum_filter_add_sum_filter_not E B (cost x),
    boundary, boundary, rest]
  exact add_le_add_left hmed _

-- Each slide removes a level from A without ever moving a prescribed level in T.
private theorem round_axis {α ι : Type*} (E : Finset ι) (u v : ι → α)
    (T : Finset ℝ) (hT : T.Nonempty) (A : Finset ℝ) (hTA : T ⊆ A)
    (p : α → ℝ) (hp : ∀ a, p a ∈ A) :
    ∃ q : α → ℝ, (∀ a, q a ∈ T) ∧ (∀ a, p a ∈ T → q a = p a) ∧
      ∑ e ∈ E, |q (u e) - q (v e)| ≤ ∑ e ∈ E, |p (u e) - p (v e)| := by
  classical
  by_cases h : A ⊆ T
  · exact ⟨p, fun a => h (hp a), fun _ _ => rfl, le_rfl⟩
  obtain ⟨x, hx, hxT⟩ := not_subset.mp h
  have hT' : T ⊆ A.erase x := fun a ha =>
    mem_erase.mpr ⟨fun he => hxT (he ▸ ha), hTA ha⟩
  have hm a (hne : p a ≠ x) : p a ∈ A.erase x := mem_erase.mpr ⟨hne, hp a⟩
  obtain ⟨y, hy, hle⟩ := exists_slide E (p ∘ u) (p ∘ v) x (A.erase x) (hT.mono hT')
    (fun e => hm (u e)) (fun e => hm (v e))
  let p' a := if p a = x then y else p a
  have hp' a : p' a ∈ A.erase x := by
    dsimp [p']
    split
    · exact hy
    · exact hm a ‹p a ≠ x›
  obtain ⟨q, hq, hfix, hcost⟩ := round_axis E u v T hT (A.erase x) hT' p' hp'
  refine ⟨q, hq, fun a ha => ?_, hcost.trans hle⟩
  have hne : p a ≠ x := fun he => hxT (he ▸ ha)
  have he : p' a = p a := by simp [p', hne]
  exact (hfix a (he ▸ ha)).trans he
termination_by A.card
decreasing_by exact card_erase_lt_of_mem hx

-- A walk projects to a walk after dropping steps whose endpoints coalesce.
private theorem connected_image {α β : Type*} {G : SimpleGraph α} (hG : G.Connected)
    (f : α → β) (hf : Function.Surjective f) : (G.map f).Connected := by
  have := hG.nonempty.map f
  constructor
  rintro a b
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨b, rfl⟩ := hf b
  obtain ⟨w⟩ := hG a b
  induction w with
  | nil => exact .rfl
  | @cons a b c hab _ ih =>
    by_cases h : f a = f b
    · rwa [h]
    · exact (map_adj_apply' hab h).reachable.trans ih

-- Loops disappear and parallel image edges are counted just once. With nonnegative weights
-- neither operation, nor extracting a spanning tree, can increase the total.
private theorem exists_image_tree {α β : Type*} [Fintype α] [Fintype β] {G : SimpleGraph α}
    (hG : G.Connected) (f : α → β) (hf : Function.Surjective f) (w : Sym2 β → ℝ)
    (hw : ∀ e, 0 ≤ w e) : ∃ H : SimpleGraph β, H.IsTree ∧
      H.edgeWeightSum w ≤ G.edgeWeightSum (w ∘ Sym2.map f) := by
  classical
  obtain ⟨H, hH, ht⟩ := (connected_image hG f hf).exists_isTree_le
  have hsub : H.edgeFinset ⊆ G.edgeFinset.image (Sym2.map f) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨_, a', b', hab, rfl, rfl⟩ := hH (H.mem_edgeFinset.mp he : H.Adj a b)
      exact mem_image.mpr ⟨s(a', b'), G.mem_edgeFinset.mpr hab, rfl⟩
  refine ⟨H, ht, (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hw e)).trans ?_⟩
  exact sum_image_le_of_nonneg fun e _ => hw e

open Classical in
private theorem edgeWeightSum_axes {α : Type*} [Fintype α] (G : SimpleGraph α) {d : ℕ}
    {W : Finset (Fin d → ℝ)} (p : α → W) :
    G.edgeWeightSum (rectilinearWeight W ∘ Sym2.map p) =
      ∑ i, ∑ e ∈ G.edgeFinset, |(p e.out.1).val i - (p e.out.2).val i| := by
  rw [edgeWeightSum, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  change rectilinearWeight W (Sym2.map p e) = _
  conv_lhs => rw [← Sym2.mk_fst_out_snd_out e]
  exact rectilinearWeight_mk _ _

open Classical in
private theorem round_placement {d : ℕ} {S V : Finset (Fin d → ℝ)} (hS : S.Nonempty)
    (hSV : S ⊆ V) (G : SimpleGraph V) :
    ∃ p : V → Fin d → ℝ, (∀ a, p a ∈ hananGrid S) ∧ (∀ a, a.val ∈ S → p a = a.val) ∧
      (∑ i, ∑ e ∈ G.edgeFinset, |p e.out.1 i - p e.out.2 i|) ≤
        G.edgeWeightSum (rectilinearWeight V) := by
  let axis (i : Fin d) (p : Fin d → ℝ) := p i
  choose q hq hfix hcost using fun i => round_axis G.edgeFinset (fun e => e.out.1)
    (fun e => e.out.2) (S.image (axis i)) (hS.image _) (V.image (axis i))
    (image_subset_image hSV) (fun a : V => a.val i) (fun a => mem_image_of_mem _ a.prop)
  refine ⟨fun a i => q i a, fun a => mem_hananGrid.mpr fun i => mem_image.mp (hq i a), ?_, ?_⟩
  · exact fun a ha => funext fun i => hfix i a (mem_image_of_mem _ ha)
  · refine (sum_le_sum fun i _ => hcost i).trans_eq ?_
    simpa using (edgeWeightSum_axes G (id : V → V)).symm

private theorem exhaustiveLength_le_tree {d : ℕ} {S V : Finset (Fin d → ℝ)} (hS : S.Nonempty)
    (hSV : S ⊆ V) {G : SimpleGraph V} (hG : G.IsTree) :
    exhaustiveLength S hS ≤ G.edgeWeightSum (rectilinearWeight V) := by
  classical
  obtain ⟨p, hp, hfix, hcost⟩ := round_placement hS hSV G
  let W := univ.image p
  let f (a : V) : W := ⟨p a, mem_image_of_mem _ (mem_univ _)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    obtain ⟨a, _, rfl⟩ := mem_image.mp hw
    exact ⟨a, rfl⟩
  have hSW : S ⊆ W := fun s hs => mem_image.mpr ⟨⟨s, hSV hs⟩, mem_univ _, hfix _ hs⟩
  have hgrid : W ⊆ hananGrid S := by
    intro w hw
    obtain ⟨a, _, rfl⟩ := mem_image.mp hw
    exact hp a
  obtain ⟨H, hH, hle⟩ := exists_image_tree hG.connected f hsurj (rectilinearWeight W) (fun e => by
    induction e using Sym2.inductionOn with
    | _ a b => exact (rectilinearWeight_mk a b).symm ▸ sum_nonneg fun _ _ => abs_nonneg _)
  have hT : W \ S ∈ candidates S := mem_powerset.mpr (sdiff_subset_sdiff_left S hgrid)
  calc
    exhaustiveLength S hS ≤ mstLength W (hS.mono hSW) := by
      simpa only [union_sdiff_of_subset hSW] using exhaustiveLength_le hS hT
    _ ≤ H.edgeWeightSum (rectilinearWeight W) := min'_le _ _ (mem_spanningCosts.mpr ⟨H, hH, rfl⟩)
    _ ≤ G.edgeWeightSum (rectilinearWeight W ∘ Sym2.map f) := hle
    _ ≤ G.edgeWeightSum (rectilinearWeight V) := (edgeWeightSum_axes G f).le.trans hcost

/-- **Hanan–Snyder grid theorem, in exhaustive-subset form.** For a nonempty finite set of
terminals in real coordinate space with the ℓ¹ metric, taking the least MST length over every
subset of nonterminal grid intersections attains the minimum over *all* finite Steiner trees,
including those with arbitrary off-grid real coordinates. Terminals may be internal vertices.
Equivalently there exists a globally optimal tree all of whose vertices lie on the grid. -/
public theorem hananGrid_minimum {d : ℕ} (S : Finset (Fin d → ℝ)) (hS : S.Nonempty) :
    IsLeast (steinerCosts S) (exhaustiveLength S hS) := by
  classical
  obtain ⟨T, _, G, hG, he⟩ := exists_exhaustive_tree S hS
  refine ⟨⟨S ∪ T, subset_union_left, mem_spanningCosts.mpr ⟨G, hG, he⟩⟩, ?_⟩
  rintro _ ⟨V, hSV, hc⟩
  obtain ⟨H, hH, rfl⟩ := mem_spanningCosts.mp hc
  exact exhaustiveLength_le_tree hS hSV hH

end RectilinearSteiner
