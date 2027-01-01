/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.HorizontalSPR

/-! # Clusters under horizontal subtree prune and regraft -/

@[expose] public section

open Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.RankedGeneTree

namespace Domains.Biology.Phylogenetics.RankedSPR

variable {n : ℕ} {T R : RankedHistory n} {p q i j x u k : ℕ}

variable {b y : ℕ} {a d : Fin n}

/-- A child cluster is contained in its parent's cluster. -/
theorem child_subset (h : x ∈ children T p) : nodeCluster T x ⊆ nodeCluster T p :=
  fun _ ha => (mem_cluster T (bounds h).1 (bounds h).2.1).mpr ⟨x, h, ha⟩

/-- If nodes with increasing identifiers share a leaf, the smaller node has
already merged by the time the larger one appears. -/
theorem parent_le_of_common_leaf (hx : x ∈ children T p) (hk : k < 2 * n - 1)
    (hlt : x < k) (ha : a ∈ nodeCluster T x) (hb : a ∈ nodeCluster T k) : p ≤ k := by
  induction k using Nat.strong_induction_on generalizing x p with
  | _ k ih =>
    by_cases h : k < n
    · rw [nodeCluster_leaf T h] at hb
      rw [nodeCluster_leaf T (hlt.trans h)] at ha
      have := congrArg Fin.val ((mem_singleton.mp ha).symm.trans (mem_singleton.mp hb))
      exact (hlt.ne this).elim
    obtain ⟨y, hy, hd⟩ := (mem_cluster T (by omega) hk).mp hb
    have hyk := (bounds hy).2.2
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact (ih y hyk hx (by omega) hxy ha hd).trans hyk.le
    · exact (parent_unique hx hy).le
    · exact (hlt.not_ge (ih x hlt hy (by omega) hxy hd ha)).elim

/-- Nodes present just after the same merger and sharing a leaf must coincide. -/
theorem cut_unique (hx : x ∈ children T p) (hy : y ∈ children T q)
    (hxp : x < q) (hyp : y < p) (ha : a ∈ nodeCluster T x) (hd : a ∈ nodeCluster T y) :
    x = y := by
  have bx := bounds hx
  have by' := bounds hy
  rcases lt_trichotomy x y with h | h | h
  · exact (hyp.not_ge (parent_le_of_common_leaf hx (by omega) h ha hd)).elim
  · exact h
  · exact (hxp.not_ge (parent_le_of_common_leaf hy (by omega) h hd ha)).elim

namespace Regraft

/-- Below the attachment rank all clusters agree. -/
theorem lower (h : Regraft T R p i x j u) (hk : k < i) :
    nodeCluster R k = nodeCluster T k :=
  cluster_congr (hk.trans (bounds h.stay).2.1) fun _ ha => h.below_eq (ha.trans_lt hk)

/-- The child of i other than x remains a child of i after regrafting. -/
theorem retained (h : Regraft T R p i x j u) (hb : b ∈ children T i) (hne : b ≠ x) :
    b ∈ children R i := (h.at_node b).mpr (.inr ⟨hb, hne⟩)

private theorem at_split (hb : b ∈ children T i) (hx : x ∈ children T i) (hne : b ≠ x) :
    nodeCluster T i = nodeCluster T b ∪ nodeCluster T x := by
  obtain ⟨h₁, h₂, _⟩ := bounds hb
  have he : children T i = {b, x} := by
    apply Eq.symm
    exact eq_of_subset_of_card_le (by intro z hz; simp at hz; grind)
      (by rw [card_children]; simp [hne, h₁, h₂])
  ext z
  rw [mem_cluster T h₁ h₂, he]
  simp

/-- At the attachment rank the new cluster is the union of the pruned cluster and
the cluster below the target edge.

Source: L. Collienne, C. Whidden, A. Gavryushkin, "Ranked subtree prune and regraft",
Bulletin of Mathematical Biology 86 (2024) 24, Section 2, Theorems 2 and 3,
<https://doi.org/10.1007/s11538-023-01244-2> (PMC10830682) (not read; unverified). -/
theorem at_rank (h : Regraft T R p i x j u) (hb : b ∈ children T i) (hne : b ≠ x) :
    nodeCluster R i = nodeCluster T b ∪ nodeCluster T u := by
  have hbu : b ≠ u := by
    rintro rfl
    exact h.above.ne (parent_unique hb h.target)
  rw [at_split (h.retained hb hne) h.attach hbu, h.lower (bounds hb).2.2, h.lower h.below]

private theorem high (h : Regraft T R p i x j u) (hk : i < k) :
    k ∈ children R q ↔ k ∈ children T q :=
  h.fixed _ _ hk.ne' ((bounds h.stay).2.2.trans hk).ne' (h.below.trans hk).ne'

-- Above the cut, ancestry depends only on the parent of a current lineage.
private theorem transfer (h : Regraft T R p i x j u)
    (hx : y ∈ children T q) (hb : b ∈ children R q)
    (hy : y ≤ i) (hq : i < q)
    (ha : a ∈ nodeCluster T y) (hd : d ∈ nodeCluster R b)
    (hk : i < k) (hl : k < 2 * n - 1) (ha' : a ∈ nodeCluster T k) :
    d ∈ nodeCluster R k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have := (bounds h.stay).1
    obtain ⟨z, hz, haz⟩ := (mem_cluster T (by omega) hl).mp ha'
    by_cases hv : i < z
    · have hzk := (bounds hz).2.2
      exact child_subset ((h.high hv).mpr hz) (ih z hzk hv (hzk.trans hl) haz)
    · have he := cut_unique hx hz (by omega) (by omega) ha haz
      subst z
      rw [← parent_unique hx hz]
      exact child_subset hb hd

private theorem outside (h : Regraft T R p i x j u) (hb : b ∈ children T i)
    (hne : b ≠ x) (ha : a ∉ nodeCluster T b)
    (hk : i < k) (hl : k < 2 * n - 1) (ha' : a ∈ nodeCluster T k) :
    a ∈ nodeCluster R k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have := (bounds h.stay).1
    obtain ⟨z, hz, haz⟩ := (mem_cluster T (by omega) hl).mp ha'
    rcases lt_trichotomy i z with hv | rfl | hv
    · have hzk := (bounds hz).2.2
      exact child_subset ((h.high hv).mpr hz) (ih z hzk hv (hzk.trans hl) haz)
    · rw [← parent_unique h.top hz]
      rw [at_split hb h.stay hne, mem_union] at haz
      exact child_subset h.suppress ((h.lower (bounds h.stay).2.2).symm ▸ haz.resolve_left ha)
    · by_cases hu : z = u
      · subst z
        rw [← parent_unique h.target hz]
        exact child_subset h.graft (child_subset h.attach ((h.lower hv).symm ▸ haz))
      have hx : z ≠ x := fun e => hk.ne (parent_unique h.stay (e ▸ hz))
      exact child_subset ((h.fixed k z hv.ne hx hu).mpr hz) ((h.lower hv).symm ▸ haz)

/-- Above the attachment rank, delete the pruned cluster from the old cluster and
add it back exactly when the old cluster contains the target cluster. Thus an ancestor
of both keeps the whole cluster, and an ancestor of neither is unchanged.

Source: L. Collienne, C. Whidden, A. Gavryushkin, "Ranked subtree prune and regraft",
Bulletin of Mathematical Biology 86 (2024) 24, Section 2, Theorems 2 and 3,
<https://doi.org/10.1007/s11538-023-01244-2> (PMC10830682) (not read; unverified). -/
theorem above_rank (h : Regraft T R p i x j u) (hb : b ∈ children T i) (hne : b ≠ x)
    (hk : i < k) (hl : k < 2 * n - 1) :
    nodeCluster R k = (nodeCluster T k \ nodeCluster T b) ∪
      (if nodeCluster T u ⊆ nodeCluster T k then nodeCluster T b else ∅) := by
  have hb' := h.retained hb hne
  have hbu : b ≠ u := fun e => h.above.ne (parent_unique hb (e.symm ▸ h.target))
  have hbi := (bounds hb).2.2
  ext a
  by_cases ha : a ∈ nodeCluster T b
  · have ha' : a ∈ nodeCluster R i := by
      rw [h.at_rank hb hne]
      exact mem_union_left _ ha
    have he : a ∈ nodeCluster R k ↔ nodeCluster T u ⊆ nodeCluster T k := by
      constructor
      · exact fun hr _ hd => h.symm.transfer h.graft h.target le_rfl h.above
          ha' hd hk hl hr
      · intro hu
        obtain ⟨d, hd⟩ := nodeCluster_nonempty T (x := u) (h.below.trans (hk.trans hl))
        exact h.transfer h.target h.graft h.below.le h.above hd ha' hk hl (hu hd)
    split <;> rename_i heq <;> simp [he, ha, heq]
  · have he : a ∈ nodeCluster R k ↔ a ∈ nodeCluster T k :=
      ⟨h.symm.outside hb' hbu (by rwa [h.lower hbi]) hk hl, h.outside hb hne ha hk hl⟩
    split <;> simp [ha, he]

end Regraft

end Domains.Biology.Phylogenetics.RankedSPR
