/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Cherries

/-!
# Trees with a small depth are cherry-good

An unrooted tree with distinct labels, nonnegative branch lengths and `DU T ≤ D` is `3D`-good:
repeatedly delete the farther leaf of a cherry. The cherry's two leaves are within `2D` of each
other, and nearby leaves of the two subtrees next to it are within `3D` of each other.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
/- A rooted tree with at least two leaves contains a cherry. -/
theorem exists_cherry {t : RTree X} (ht : 2 ≤ t.leaves.length) :
    ∃ c, Sub c t ∧ ∃ a u b v, c = .node a (.leaf u) b (.leaf v) := by
  induction t with
  | leaf _ => simp [RTree.leaves] at ht
  | node a l b r ihl ihr =>
    by_cases hl : 2 ≤ l.leaves.length
    · obtain ⟨c, hc, h⟩ := ihl hl
      exact ⟨c, Sub.left hc, h⟩
    by_cases hr : 2 ≤ r.leaves.length
    · obtain ⟨c, hc, h⟩ := ihr hr
      exact ⟨c, Sub.right hc, h⟩
    have hl1 : l.leaves.length = 1 := by have := length_leaves_pos l; omega
    have hr1 : r.leaves.length = 1 := by have := length_leaves_pos r; omega
    cases l with
    | node _ l₁ _ l₂ =>
      have := length_leaves_pos l₁; have := length_leaves_pos l₂
      simp [RTree.leaves] at hl1; omega
    | leaf u =>
      cases r with
      | node _ r₁ _ r₂ =>
        have := length_leaves_pos r₁; have := length_leaves_pos r₂
        simp [RTree.leaves] at hr1; omega
      | leaf v => exact ⟨_, Sub.refl _, a, u, b, v, rfl⟩

omit [DecidableEq X] in
/- A proper subtree has a parent inside the tree. -/
theorem exists_parent {c t : RTree X} (h : Sub c t) (hne : c ≠ t) :
    ∃ a l b r, Sub (.node a l b r) t ∧ (l = c ∨ r = c) := by
  induction h with
  | refl => exact absurd rfl hne
  | left hs ih =>
    rename_i a l b r
    by_cases hcl : c = l
    · exact ⟨a, l, b, r, Sub.refl _, Or.inl hcl.symm⟩
    · obtain ⟨a', l', b', r', hs', h'⟩ := ih hcl
      exact ⟨a', l', b', r', Sub.left hs', h'⟩
  | right hs ih =>
    rename_i a l b r
    by_cases hcr : c = r
    · exact ⟨a, l, b, r, Sub.refl _, Or.inr hcr.symm⟩
    · obtain ⟨a', l', b', r', hs', h'⟩ := ih hcr
      exact ⟨a', l', b', r', Sub.right hs', h'⟩

theorem rtreeLeafset_mono {t s : RTree X} (h : Sub t s) : rtreeLeafset t ⊆ rtreeLeafset s :=
  fun x hx => mem_rtreeLeafset.mpr (h.labels_subset x (mem_rtreeLeafset.mp hx))

theorem rtreeLeafset_leaf (u : X) : rtreeLeafset (RTree.leaf u) = {u} := by
  simp [rtreeLeafset, RTree.leaves]

theorem mem_rtreeLeafset_of_mem_leaves {t : RTree X} {u : X} {d : ℝ} {k : ℕ}
    (h : (u, d, k) ∈ t.leaves) : u ∈ rtreeLeafset t :=
  mem_rtreeLeafset.mpr (List.mem_map.mpr ⟨_, h, rfl⟩)

/- Distances across an internal vertex: a leaf of the left child at depth `du` and a leaf of
the right child at depth `dv` are `du + a + b + dv` apart. -/
theorem edgeDist_cross {T : UTree X} (hnd : T.labels.Nodup) {s : RTree X}
    (hs : s = T.left ∨ s = T.right) {a b : ℝ} {l r : RTree X} (hsub : Sub (.node a l b r) s)
    {u v : X} {du dv : ℝ} {ku kv : ℕ} (hu : (u, du, ku) ∈ l.leaves) (hv : (v, dv, kv) ∈ r.leaves) :
    edgeDist (utreeEdges T) u v = du + a + b + dv := by
  have hp : (u, v, du + a + b + dv, ku + kv + 2) ∈ (RTree.node a l b r).pairs := by
    simp only [RTree.pairs, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨_, hu, _, hv, rfl⟩
  have hp' := hsub.pairs_subset _ hp
  have hpT : (u, v, du + a + b + dv, ku + kv + 2) ∈ T.pairs := by
    simp only [UTree.pairs, List.mem_append]
    rcases hs with rfl | rfl
    · exact Or.inl (Or.inl hp')
    · exact Or.inl (Or.inr hp')
  exact (eq_edgeDist_of_mem_utree_pairs hnd hpT).symm

/- Distances across the root edge. -/
theorem edgeDist_root {T : UTree X} (hnd : T.labels.Nodup) {u v : X} {du dv : ℝ} {ku kv : ℕ}
    (hu : (u, du, ku) ∈ T.left.leaves) (hv : (v, dv, kv) ∈ T.right.leaves) :
    edgeDist (utreeEdges T) u v = du + T.len + dv := by
  have hpT : (u, v, du + T.len + dv, ku + kv + 1) ∈ T.pairs := by
    simp only [UTree.pairs, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨_, hu, _, hv, rfl⟩
  exact (eq_edgeDist_of_mem_utree_pairs hnd hpT).symm

theorem cluster_mem_sideSet {T : UTree X} (hnd : T.labels.Nodup) {s : RTree X}
    (hs : s = T.left ∨ s = T.right) {C : Finset X} (hC : C ∈ rtreeClusters s) :
    C ∈ sideSet T := by
  rw [mem_sideSet_iff_clusters hnd]
  refine ⟨C, ?_, Or.inl rfl⟩
  rcases hs with rfl | rfl
  · exact List.mem_append_left _ hC
  · exact List.mem_append_right _ hC

omit [DecidableEq X] in
theorem nodup_of_sub {t s : RTree X} (h : Sub t s) (hnd : (rlabels s).Nodup) :
    (rlabels t).Nodup := by
  induction h with
  | refl => exact hnd
  | left _ ih =>
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd
    exact ih hnd.1
  | right _ ih =>
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd
    exact ih hnd.2.1

omit [DecidableEq X] in
theorem lengths_of_sub {t s : RTree X} (h : Sub t s) (hl : ∀ w ∈ rtreeEdgeLengths s, 0 ≤ w) :
    ∀ w ∈ rtreeEdgeLengths t, 0 ≤ w := by
  induction h with
  | refl => exact hl
  | left _ ih =>
    exact ih fun w hw => hl w (by simp [rtreeEdgeLengths, hw])
  | right _ ih =>
    exact ih fun w hw => hl w (by simp [rtreeEdgeLengths, hw])

theorem disjoint_children {a b : ℝ} {l r : RTree X} (hnd : (rlabels (.node a l b r)).Nodup) :
    Disjoint (rtreeLeafset l) (rtreeLeafset r) := by
  rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd
  rw [Finset.disjoint_left]
  intro x hl hr
  exact hnd.2.2 _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl

/- The sibling of a child: for an internal vertex `P` of `s` with child `c`, the other child
`w`, with a leaf `c₁` of `w` within `Dn s` of `P`. -/
theorem sibling_facts {s P c : RTree X} {a' b' : ℝ} {l' r' : RTree X}
    (hP : P = .node a' l' b' r') (hPs : Sub P s) (hc : l' = c ∨ r' = c)
    (hnd : (rlabels s).Nodup) :
    ∃ w, Sub w s ∧ rtreeLeafset P = rtreeLeafset c ∪ rtreeLeafset w ∧
      Disjoint (rtreeLeafset c) (rtreeLeafset w) ∧
      ∃ c₁ d₁ k, (c₁, d₁, k) ∈ P.leaves ∧ c₁ ∈ rtreeLeafset w ∧ d₁ ≤ Dn s := by
  subst hP
  have hndP := nodup_of_sub hPs hnd
  have hdisj := disjoint_children hndP
  obtain ⟨hDl, hDr⟩ := le_Dn_of_sub hPs
  rcases hc with rfl | rfl
  · obtain ⟨c₁, k, hc₁⟩ := exists_mem_leaves_md r'
    refine ⟨r', (Sub.right (Sub.refl _)).trans hPs, rtreeLeafset_node _ _ _ _, hdisj,
      c₁, md r' + b', k + 1, ?_, mem_rtreeLeafset_of_mem_leaves hc₁, by linarith⟩
    simp only [RTree.leaves, List.mem_append, List.mem_map]
    exact Or.inr ⟨_, hc₁, rfl⟩
  · obtain ⟨c₁, k, hc₁⟩ := exists_mem_leaves_md l'
    refine ⟨l', (Sub.left (Sub.refl _)).trans hPs, by rw [rtreeLeafset_node, Finset.union_comm],
      hdisj.symm, c₁, md l' + a', k + 1, ?_, mem_rtreeLeafset_of_mem_leaves hc₁, by linarith⟩
    simp only [RTree.leaves, List.mem_append, List.mem_map]
    exact Or.inl ⟨_, hc₁, rfl⟩

/- The uncle: for an internal vertex `P₂` of a side `s` with child `P`, a leaf `c₂` of the other
child, outside `P`, within `d + 2 Dn s` of every leaf of `P` at depth `d` below `P`. -/
theorem uncle_facts {T : UTree X} (hnd : T.labels.Nodup) {s : RTree X}
    (hs : s = T.left ∨ s = T.right) (hlen : ∀ w ∈ rtreeEdgeLengths s, 0 ≤ w)
    {P P₂ : RTree X} {a₂ b₂ : ℝ} {l₂ r₂ : RTree X} (hP₂ : P₂ = .node a₂ l₂ b₂ r₂)
    (hP₂s : Sub P₂ s) (hP : l₂ = P ∨ r₂ = P) (hnds : (rlabels s).Nodup) :
    ∃ c₂, c₂ ∈ rtreeLeafset s ∧ c₂ ∉ rtreeLeafset P ∧
      ∀ c₁ d₁ k, (c₁, d₁, k) ∈ P.leaves → edgeDist (utreeEdges T) c₁ c₂ ≤ d₁ + 2 * Dn s := by
  subst hP₂
  have hndP := nodup_of_sub hP₂s hnds
  have hdisj := disjoint_children hndP
  obtain ⟨hDl, hDr⟩ := le_Dn_of_sub hP₂s
  have hlP₂ := lengths_of_sub hP₂s hlen
  rcases hP with hP | hP <;> subst hP
  · obtain ⟨c₂, k₂, hc₂⟩ := exists_mem_leaves_md r₂
    have hmdP : 0 ≤ md l₂ := md_nonneg (lengths_of_sub (Sub.left (Sub.refl _)) hlP₂)
    have hc₂s : c₂ ∈ rtreeLeafset s := by
      refine rtreeLeafset_mono hP₂s ?_
      rw [rtreeLeafset_node]
      exact Finset.mem_union_right _ (mem_rtreeLeafset_of_mem_leaves hc₂)
    refine ⟨c₂, hc₂s,
      fun h => Finset.disjoint_left.mp hdisj h (mem_rtreeLeafset_of_mem_leaves hc₂), ?_⟩
    intro c₁ d₁ k hc₁
    rw [edgeDist_cross hnd hs hP₂s hc₁ hc₂]
    linarith
  · obtain ⟨c₂, k₂, hc₂⟩ := exists_mem_leaves_md l₂
    have hmdP : 0 ≤ md r₂ := md_nonneg (lengths_of_sub (Sub.right (Sub.refl _)) hlP₂)
    have hc₂s : c₂ ∈ rtreeLeafset s := by
      refine rtreeLeafset_mono hP₂s ?_
      rw [rtreeLeafset_node]
      exact Finset.mem_union_left _ (mem_rtreeLeafset_of_mem_leaves hc₂)
    refine ⟨c₂, hc₂s,
      fun h => Finset.disjoint_left.mp hdisj (mem_rtreeLeafset_of_mem_leaves hc₂) h, ?_⟩
    intro c₁ d₁ k hc₁
    rw [edgeDist_comm, edgeDist_cross hnd hs hP₂s hc₂ hc₁]
    linarith

theorem leafset_cherry (a b : ℝ) (u v : X) :
    rtreeLeafset (RTree.node a (.leaf u) b (.leaf v)) = {u, v} := by
  rw [rtreeLeafset_node, rtreeLeafset_leaf, rtreeLeafset_leaf]; rfl

/- **One cherry step.** Under the hypotheses of the induction, a cherry inside one side of a
tree with at least four leaves gives the step of `CherryGood (3 D)`. -/
theorem cherryGood_step {D : ℝ} (hD : 0 ≤ D) {T : UTree X} (hnd : T.labels.Nodup)
    (hlen : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (hDU : DU T ≤ D) (h4 : 4 ≤ T.labels.length)
    (ih : ∀ T₀ : UTree X, T₀.labels.length < T.labels.length → T₀.labels.Nodup →
      (∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w) → DU T₀ ≤ D → CherryGood (3 * D) T₀)
    {s o : RTree X} (hso : (s = T.left ∧ o = T.right) ∨ (s = T.right ∧ o = T.left))
    {a b : ℝ} {u v : X} (hc : Sub (.node a (.leaf u) b (.leaf v)) s) : CherryGood (3 * D) T := by
  set c : RTree X := .node a (.leaf u) b (.leaf v) with hcdef
  have hs : s = T.left ∨ s = T.right := hso.imp (fun h => h.1) (fun h => h.1)
  have ho : o = T.left ∨ o = T.right := hso.imp_left (fun h => h.2) |>.imp (fun h => h)
    (fun h => h) |> fun h => by rcases hso with h' | h'
                                · exact Or.inr h'.2
                                · exact Or.inl h'.2
  have hndT := hnd
  rw [labels_eq, List.nodup_append] at hndT
  obtain ⟨hndl, hndr, hdisjT⟩ := hndT
  have hLR : Disjoint (rtreeLeafset T.left) (rtreeLeafset T.right) := by
    rw [Finset.disjoint_left]
    intro y hl hr
    exact hdisjT _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
  have hlen' := hlen
  simp only [utreeEdgeLengths, List.mem_cons, List.mem_append] at hlen'
  have hlL : ∀ w ∈ rtreeEdgeLengths T.left, 0 ≤ w := fun w hw => hlen' w (Or.inr (Or.inl hw))
  have hlR : ∀ w ∈ rtreeEdgeLengths T.right, 0 ≤ w := fun w hw => hlen' w (Or.inr (Or.inr hw))
  have hDL : Dn T.left ≤ D := (le_max_of_le_left (le_max_left _ _)).trans hDU
  have hDR : Dn T.right ≤ D := (le_max_of_le_left (le_max_right _ _)).trans hDU
  -- facts about the side `s` and the other side `o`
  have hnds : (rlabels s).Nodup := by rcases hs with rfl | rfl <;> assumption
  have hndo : (rlabels o).Nodup := by rcases ho with rfl | rfl <;> assumption
  have hls : ∀ w ∈ rtreeEdgeLengths s, 0 ≤ w := by rcases hs with rfl | rfl <;> assumption
  have hDs : Dn s ≤ D := by rcases hs with rfl | rfl <;> assumption
  have hDo : Dn o ≤ D := by rcases ho with rfl | rfl <;> assumption
  have hso_disj : Disjoint (rtreeLeafset s) (rtreeLeafset o) := by
    rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hLR
    · exact hLR.symm
  have hLso : labelSet T = rtreeLeafset s ∪ rtreeLeafset o := by
    rw [labelSet_eq_union]
    rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.union_comm _ _
  have hroot : IsNode s → T.len + md o ≤ D := by
    intro hsn
    rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine le_trans ?_ hDU
      refine le_max_of_le_right (le_max_of_le_left ?_)
      rw [ite_eq_left hsn]
    · refine le_trans ?_ hDU
      refine le_max_of_le_right (le_max_of_le_right ?_)
      rw [ite_eq_left hsn]
  have hcross : ∀ {y y' : X} {dy dy' : ℝ} {ky ky' : ℕ}, (y, dy, ky) ∈ s.leaves →
      (y', dy', ky') ∈ o.leaves → edgeDist (utreeEdges T) y y' = dy + T.len + dy' := by
    intro y y' dy dy' ky ky' hy hy'
    rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact edgeDist_root hnd hy hy'
    · rw [edgeDist_comm, edgeDist_root hnd hy' hy]; ring
  have hsL : rtreeLeafset s ⊆ labelSet T := by rw [hLso]; exact Finset.subset_union_left
  have hoL : rtreeLeafset o ⊆ labelSet T := by rw [hLso]; exact Finset.subset_union_right
  -- the cherry
  have hlc := lengths_of_sub hc hls
  have ha : 0 ≤ a := hlc a (by simp [c, rtreeEdgeLengths])
  have hb : 0 ≤ b := hlc b (by simp [c, rtreeEdgeLengths])
  obtain ⟨haD, hbD⟩ := le_Dn_of_sub hc
  simp only [md, add_zero] at haD hbD
  have hndc := nodup_of_sub hc hnds
  have huv : u ≠ v := by
    have hl : rlabels c = [u, v] := by simp [c, rlabels, RTree.leaves]
    rw [hl] at hndc
    simpa using hndc
  have hduv : edgeDist (utreeEdges T) u v = a + b := by
    rw [edgeDist_cross hnd hs hc (u := u) (du := 0) (ku := 0) (by simp [RTree.leaves])
      (v := v) (dv := 0) (kv := 0) (by simp [RTree.leaves])]
    ring
  obtain ⟨x, z, hfar, hxz, hxzset, hdxz⟩ : ∃ x z, IsFarCherry z x c ∧ x ≠ z ∧
      ({x, z} : Finset X) = {u, v} ∧ edgeDist (utreeEdges T) x z ≤ 2 * D := by
    rcases le_total a b with h | h
    · exact ⟨u, v, ⟨a, b, ha, h, Or.inl rfl⟩, huv, rfl, by rw [hduv]; linarith⟩
    · refine ⟨v, u, ⟨b, a, hb, h, Or.inr rfl⟩, huv.symm, Finset.pair_comm _ _, ?_⟩
      rw [edgeDist_comm, hduv]; linarith
  have hcset : rtreeLeafset c = {x, z} := by rw [hxzset]; exact leafset_cherry a b u v
  have hxzS : ({x, z} : Finset X) ∈ sideSet T := by
    rw [← hcset]
    exact cluster_mem_sideSet hnd hs (hc.clusters_subset _ (rtreeLeafset_mem_rtreeClusters c))
  have hxc : x ∈ rtreeLeafset c := by rw [hcset]; simp
  have hzc : z ∈ rtreeLeafset c := by rw [hcset]; simp
  have hxs : x ∈ rtreeLeafset s := rtreeLeafset_mono hc hxc
  have hzs : z ∈ rtreeLeafset s := rtreeLeafset_mono hc hzc
  -- delete `z`
  have hsub : Sub c T.left ∨ Sub c T.right := by
    rcases hs with h | h
    · exact Or.inl (h ▸ hc)
    · exact Or.inr (h ▸ hc)
  obtain ⟨T₀, hdel, hDU₀, hlen₀⟩ := delU_farCherry hxz hfar hsub hnd hlen
  have hzT : z ∈ T.labels := mem_labelSet.mp (hsL hzs)
  obtain ⟨T₀', hdel', hlab⟩ := delU_spec hnd hzT (by omega)
  rw [hdel] at hdel'
  obtain rfl := Option.some.inj hdel'
  have hG₀ : CherryGood (3 * D) T₀ := by
    refine ih T₀ ?_ (hlab ▸ hnd.erase z) hlen₀ (hDU₀.trans hDU)
    rw [hlab, List.length_erase_of_mem hzT]; omega
  have h3D : 2 * D ≤ 3 * D := by linarith
  -- the two subtrees next to the cherry
  by_cases hcs : c = s
  · -- the cherry is a whole side: use the two children of the other side
    have hlen_s : s.leaves.length = 2 := by rw [← hcs]; simp [c, RTree.leaves]
    have hlen_o : 2 ≤ (rlabels o).length := by
      have hn : T.labels.length = s.leaves.length + o.leaves.length := by
        rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [UTree.labels]
        · simp [UTree.labels]; ring
      simp only [rlabels, List.length_map]; omega
    obtain ⟨a₂, o₁, b₂, o₂, ho'⟩ := exists_node_of_two_le hlen_o
    obtain ⟨c₁, k₁, hc₁⟩ := exists_mem_leaves_md o₁
    obtain ⟨c₂, k₂, hc₂⟩ := exists_mem_leaves_md o₂
    have hsubo : Sub (.node a₂ o₁ b₂ o₂) o := ho' ▸ Sub.refl o
    have hd₁₂ := edgeDist_cross hnd ho hsubo hc₁ hc₂
    obtain ⟨h1, h2⟩ := le_Dn_of_sub hsubo
    have hndo' := ho' ▸ hndo
    have hdisj₁₂ := disjoint_children hndo'
    have hoU : rtreeLeafset o = rtreeLeafset o₁ ∪ rtreeLeafset o₂ := by
      rw [ho', rtreeLeafset_node]
    have hxo : x ∉ rtreeLeafset o := fun h => Finset.disjoint_left.mp hso_disj hxs h
    have hzo : z ∉ rtreeLeafset o := fun h => Finset.disjoint_left.mp hso_disj hzs h
    refine CherryGood.step hxz hxzS
      (cluster_mem_sideSet hnd ho (((Sub.left (Sub.refl _)).trans hsubo).clusters_subset _
        (rtreeLeafset_mem_rtreeClusters o₁)))
      (cluster_mem_sideSet hnd ho (((Sub.right (Sub.refl _)).trans hsubo).clusters_subset _
        (rtreeLeafset_mem_rtreeClusters o₂)))
      hdisj₁₂ (fun h => hxo (hoU ▸ Finset.mem_union_left _ h))
      (fun h => hxo (hoU ▸ Finset.mem_union_right _ h))
      (fun h => hzo (hoU ▸ Finset.mem_union_left _ h))
      (fun h => hzo (hoU ▸ Finset.mem_union_right _ h)) ?_
      (mem_rtreeLeafset_of_mem_leaves hc₁) (mem_rtreeLeafset_of_mem_leaves hc₂)
      (hdxz.trans h3D) (by rw [hd₁₂]; linarith) hdel hG₀
    rw [hLso, ← hcs, hcset, hoU]
    ext y; simp [Finset.mem_insert, Finset.mem_union]
  · -- the cherry has a parent `P` inside the side
    obtain ⟨a', l', b', r', hPs, hcP⟩ := exists_parent hc hcs
    set P : RTree X := .node a' l' b' r' with hPdef
    obtain ⟨w, hws, hPset, hcw, c₁, d₁, k₁, hc₁P, hc₁w, hd₁⟩ :=
      sibling_facts hPdef hPs hcP hnds
    have hPclust : rtreeLeafset P ∈ sideSet T :=
      cluster_mem_sideSet hnd hs (hPs.clusters_subset _ (rtreeLeafset_mem_rtreeClusters P))
    have hPL : rtreeLeafset P ⊆ labelSet T := (rtreeLeafset_mono hPs).trans hsL
    have hxP : x ∈ rtreeLeafset P := by rw [hPset]; exact Finset.mem_union_left _ hxc
    have hzP : z ∈ rtreeLeafset P := by rw [hPset]; exact Finset.mem_union_left _ hzc
    -- a leaf `c₂` outside `P` close to `c₁`
    obtain ⟨c₂, hc₂L, hc₂P, hd₁₂⟩ : ∃ c₂, c₂ ∈ labelSet T ∧ c₂ ∉ rtreeLeafset P ∧
        edgeDist (utreeEdges T) c₁ c₂ ≤ 3 * D := by
      by_cases hPeq : P = s
      · obtain ⟨c₂, k₂, hc₂⟩ := exists_mem_leaves_md o
        have hc₁s : (c₁, d₁, k₁) ∈ s.leaves := hPeq ▸ hc₁P
        have hsn : IsNode s := hPeq ▸ trivial
        refine ⟨c₂, hoL (mem_rtreeLeafset_of_mem_leaves hc₂), fun h => ?_, ?_⟩
        · rw [hPeq] at h
          exact Finset.disjoint_left.mp hso_disj h (mem_rtreeLeafset_of_mem_leaves hc₂)
        · rw [hcross hc₁s hc₂]
          linarith [hroot hsn]
      · obtain ⟨a₂, l₂, b₂, r₂, hP₂s, hPP₂⟩ := exists_parent hPs hPeq
        obtain ⟨c₂, hc₂s, hc₂P, hc₂d⟩ := uncle_facts hnd hs hls rfl hP₂s hPP₂ hnds
        exact ⟨c₂, hsL hc₂s, hc₂P, (hc₂d c₁ d₁ k₁ hc₁P).trans (by linarith)⟩
    have hxw : x ∉ rtreeLeafset w := fun h => Finset.disjoint_left.mp hcw hxc h
    have hzw : z ∉ rtreeLeafset w := fun h => Finset.disjoint_left.mp hcw hzc h
    have hwP : rtreeLeafset w ⊆ rtreeLeafset P := by rw [hPset]; exact Finset.subset_union_right
    refine CherryGood.step hxz hxzS
      (cluster_mem_sideSet hnd hs (hws.clusters_subset _ (rtreeLeafset_mem_rtreeClusters w)))
      (sdiff_mem_sideSet hPclust)
      (Finset.disjoint_left.mpr fun y hy hy' => (Finset.mem_sdiff.mp hy').2 (hwP hy))
      hxw (fun h => (Finset.mem_sdiff.mp h).2 hxP) hzw (fun h => (Finset.mem_sdiff.mp h).2 hzP)
      ?_ hc₁w (Finset.mem_sdiff.mpr ⟨hc₂L, hc₂P⟩) (hdxz.trans h3D) hd₁₂ hdel hG₀
    ext y
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hy
      by_cases hyP : y ∈ rtreeLeafset P
      · have hyP' := hyP
        rw [hPset, hcset] at hyP'
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hyP'
        rcases hyP' with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨hy, hyP⟩))
    · rintro (rfl | rfl | hy | ⟨hy, -⟩)
      · exact hPL hxP
      · exact hPL hzP
      · exact hPL (hwP hy)
      · exact hy

/- **Shallow trees are cherry-good.** An unrooted tree with distinct labels, nonnegative
branch lengths and `DU T ≤ D` is `3D`-good. -/
theorem cherryGood_of_DU {D : ℝ} (hD : 0 ≤ D) (T : UTree X) (hnd : T.labels.Nodup)
    (hlen : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (hDU : DU T ≤ D) : CherryGood (3 * D) T := by
  induction hn : T.labels.length using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases h3 : T.labels.length ≤ 3
    · exact CherryGood.small h3
    push Not at h3
    have hsum : T.labels.length = T.left.leaves.length + T.right.leaves.length := by
      simp [UTree.labels]
    have ih' : ∀ T₀ : UTree X, T₀.labels.length < T.labels.length → T₀.labels.Nodup →
        (∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w) → DU T₀ ≤ D → CherryGood (3 * D) T₀ :=
      fun T₀ hlt hnd₀ hlen₀ hDU₀ => ih _ (hn ▸ hlt) T₀ hnd₀ hlen₀ hDU₀ rfl
    by_cases hl : 2 ≤ T.left.leaves.length
    · obtain ⟨c, hc, a, u, b, v, rfl⟩ := exists_cherry hl
      exact cherryGood_step hD hnd hlen hDU (by omega) ih' (Or.inl ⟨rfl, rfl⟩) hc
    · have hr : 2 ≤ T.right.leaves.length := by
        have := length_leaves_pos T.left; omega
      obtain ⟨c, hc, a, u, b, v, rfl⟩ := exists_cherry hr
      exact cherryGood_step hD hnd hlen hDU (by omega) ih' (Or.inr ⟨rfl, rfl⟩) hc

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
