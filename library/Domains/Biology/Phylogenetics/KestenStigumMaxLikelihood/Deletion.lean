/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Sides

/-!
# Deleting a leaf from a binary tree

Deleting the leaf labelled `z` from a binary tree removes its pendant edge and suppresses the
vertex it hung from, merging the two edges there into one whose length is their sum. On the
remaining leaves this preserves the path metric, and the sides of the new tree are the sides of
the old one with `z` removed, discarding those that become empty or everything.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

/- Delete the leaf labelled `z` from a rooted tree: `none` if nothing remains, otherwise the
remaining tree together with the length to add to the edge above its root. -/
def delR (z : X) : RTree X → Option (ℝ × RTree X)
  | .leaf x => if x = z then none else some (0, .leaf x)
  | .node a l b r =>
    match delR z l, delR z r with
    | none, none => none
    | none, some (δ, r') => some (b + δ, r')
    | some (δ, l'), none => some (a + δ, l')
    | some (δl, l'), some (δr, r') => some (0, .node (a + δl) l' (b + δr) r')

/- The leaf labels of a rooted tree, as a list. -/
abbrev rlabels (t : RTree X) : List X := t.leaves.map Prod.fst

theorem delR_of_notMem {z : X} {t : RTree X} (hz : z ∉ rlabels t) : delR z t = some (0, t) := by
  induction t with
  | leaf x =>
    have : x ≠ z := fun h => hz (by simp [RTree.leaves, h])
    simp [delR, this]
  | node a l b r ihl ihr =>
    rw [rlabels, leaves_node_map_fst, List.mem_append] at hz
    push Not at hz
    simp [delR, ihl hz.1, ihr hz.2]

theorem delR_leaf_self (z : X) : delR z (.leaf z) = none := by simp [delR]

/- **Deleting a present leaf.** In a rooted tree with distinct leaf labels containing `z`,
other than the leaf `z` itself, deleting `z` leaves a tree whose labels are the old ones with
`z` erased. -/
theorem delR_spec {z : X} {t : RTree X} (hnd : (rlabels t).Nodup) (hz : z ∈ rlabels t)
    (ht : t ≠ .leaf z) : ∃ δ t', delR z t = some (δ, t') ∧ rlabels t' = (rlabels t).erase z := by
  induction t with
  | leaf x =>
    simp only [rlabels, RTree.leaves, List.map_cons, List.map_nil, List.mem_singleton] at hz
    exact absurd (hz ▸ rfl) ht
  | node a l b r ihl ihr =>
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    rw [rlabels, leaves_node_map_fst, List.mem_append] at hz
    rcases hz with hz | hz
    · have hzr : z ∉ rlabels r := fun h => hdisj _ hz _ h rfl
      have hr := delR_of_notMem hzr
      by_cases hl : l = .leaf z
      · subst hl
        refine ⟨b + 0, r, by simp [delR, hr], ?_⟩
        rw [rlabels, rlabels, leaves_node_map_fst]
        simp [RTree.leaves]
      · obtain ⟨δ, l', hl', hlab⟩ := ihl hndl hz hl
        refine ⟨0, .node (a + δ) l' (b + 0) r, by simp [delR, hl', hr], ?_⟩
        simp only [rlabels, leaves_node_map_fst] at hlab ⊢
        rw [hlab, List.erase_append_left _ hz]
    · have hzl : z ∉ rlabels l := fun h => hdisj _ h _ hz rfl
      have hl := delR_of_notMem hzl
      by_cases hr : r = .leaf z
      · subst hr
        refine ⟨a + 0, l, by simp [delR, hl], ?_⟩
        rw [rlabels, rlabels, leaves_node_map_fst, List.erase_append_right _ hzl]
        simp [RTree.leaves]
      · obtain ⟨δ, r', hr', hlab⟩ := ihr hndr hz hr
        refine ⟨0, .node (a + 0) l (b + δ) r', by simp [delR, hl, hr'], ?_⟩
        simp only [rlabels, leaves_node_map_fst] at hlab ⊢
        rw [hlab, List.erase_append_right _ hzl]

theorem rtreeLeafset_eq_toFinset (t : RTree X) : rtreeLeafset t = (rlabels t).toFinset := rfl

theorem toFinset_erase_of_nodup {l : List X} (hl : l.Nodup) (z : X) :
    (l.erase z).toFinset = l.toFinset.erase z := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_erase, hl.mem_erase_iff]

theorem rtreeLeafset_of_delR {z : X} {t t' : RTree X} (hnd : (rlabels t).Nodup)
    (hlab : rlabels t' = (rlabels t).erase z) : rtreeLeafset t' = (rtreeLeafset t).erase z := by
  rw [rtreeLeafset_eq_toFinset, rtreeLeafset_eq_toFinset, hlab, toFinset_erase_of_nodup hnd]

theorem mem_erase_iff_of_ne {C : Finset X} {x z : X} (hx : x ≠ z) : x ∈ C.erase z ↔ x ∈ C := by
  simp [Finset.mem_erase, hx]

/- The clusters of a rooted tree not containing `z` all avoid `z`. -/
theorem notMem_of_mem_rtreeClusters {z : X} {t : RTree X} (hz : z ∉ rlabels t) {C : Finset X}
    (hC : C ∈ rtreeClusters t) : z ∉ C := by
  rw [mem_rtreeClusters_iff] at hC
  rcases hC with rfl | ⟨e, he, rfl⟩
  · exact fun h => hz (mem_rtreeLeafset.mp h)
  · exact fun h => hz (mem_rtreeLeafset.mp (subset_of_mem_rtreeEdges he h))

theorem nonempty_of_mem_rtreeClusters {t : RTree X} {C : Finset X} (hC : C ∈ rtreeClusters t) :
    C.Nonempty := by
  induction t with
  | leaf x =>
    simp only [rtreeClusters, List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC; exact ⟨x, by simp⟩
  | node a l b r ihl ihr =>
    simp only [rtreeClusters, List.mem_cons, List.mem_append] at hC
    rcases hC with rfl | hC | hC
    · obtain ⟨x, hx⟩ := rtreeLeafset_nonempty l
      exact ⟨x, Finset.mem_union_left _ hx⟩
    · exact ihl hC
    · exact ihr hC

/- **Clusters after deletion.** Deleting a present leaf `z` (not the whole tree) leaves a tree
whose clusters are exactly the nonempty sets `C₀ \ {z}` for clusters `C₀` of the old tree. -/
theorem mem_rtreeClusters_of_delR {z : X} {t : RTree X} (hnd : (rlabels t).Nodup)
    (hz : z ∈ rlabels t) (ht : t ≠ .leaf z) {δ : ℝ} {t' : RTree X}
    (hdel : delR z t = some (δ, t')) (C : Finset X) :
    C ∈ rtreeClusters t' ↔ ∃ C₀ ∈ rtreeClusters t, C = C₀.erase z ∧ C.Nonempty := by
  induction t generalizing δ t' C with
  | leaf x =>
    simp only [rlabels, RTree.leaves, List.map_cons, List.map_nil, List.mem_singleton] at hz
    exact absurd (hz ▸ rfl) ht
  | node a l b r ihl ihr =>
    have hnd' := hnd
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd'
    obtain ⟨hndl, hndr, hdisj⟩ := hnd'
    have hz' := hz
    rw [rlabels, leaves_node_map_fst, List.mem_append] at hz'
    -- clusters of a side without `z` are unchanged by erasing `z`
    have keep : ∀ {s : RTree X}, z ∉ rlabels s → ∀ C₀ ∈ rtreeClusters s, C₀.erase z = C₀ :=
      fun hs C₀ hC₀ => Finset.erase_eq_of_notMem (notMem_of_mem_rtreeClusters hs hC₀)
    obtain ⟨δ', t'', hdel', hlab⟩ := delR_spec hnd hz ht
    rw [hdel] at hdel'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hdel')
    have hLt : rtreeLeafset t' = (rtreeLeafset (.node a l b r)).erase z :=
      rtreeLeafset_of_delR hnd hlab
    rcases hz' with hzl | hzr
    · have hzr : z ∉ rlabels r := fun h => hdisj _ hzl _ h rfl
      have hr := delR_of_notMem hzr
      by_cases hl : l = .leaf z
      · subst hl
        simp only [delR, hr] at hdel
        obtain ⟨-, rfl⟩ := hdel
        constructor
        · intro hC
          exact ⟨C, by simp [rtreeClusters, hC], (keep hzr C hC).symm,
            nonempty_of_mem_rtreeClusters hC⟩
        · rintro ⟨C₀, hC₀, rfl, hne⟩
          simp only [rtreeClusters, List.mem_cons, List.mem_append, List.not_mem_nil,
            or_false] at hC₀
          rcases hC₀ with rfl | rfl | hC₀
          · -- the cluster `{z} ∪ L_r` becomes `L_r`
            rw [mem_rtreeClusters_iff]
            refine Or.inl ?_
            have : z ∉ rtreeLeafset r := fun h => hzr (mem_rtreeLeafset.mp h)
            rw [show rtreeLeafset (RTree.leaf z) = {z} by simp [rtreeLeafset, RTree.leaves]]
            ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
            constructor
            · rintro ⟨hxz, hx | hx⟩
              · exact absurd hx hxz
              · exact hx
            · intro hx; exact ⟨fun h => this (h ▸ hx), Or.inr hx⟩
          · simp at hne
          · rwa [keep hzr C₀ hC₀]
      · obtain ⟨δl, l', hl', hlabl⟩ := delR_spec hndl hzl hl
        simp only [delR, hl', hr, Option.some.injEq, Prod.mk.injEq] at hdel
        obtain ⟨-, rfl⟩ := hdel
        have ihl' := ihl hndl hzl hl hl'
        have hLl' : rtreeLeafset l' = (rtreeLeafset l).erase z := rtreeLeafset_of_delR hndl hlabl
        have hU : rtreeLeafset l' ∪ rtreeLeafset r = (rtreeLeafset l ∪ rtreeLeafset r).erase z := by
          rw [hLl', Finset.erase_union_distrib,
            Finset.erase_eq_of_notMem (fun h' => hzr (mem_rtreeLeafset.mp h'))]
        have e1 : C ∈ rtreeClusters (.node (a + δl) l' (b + 0) r) ↔
            C = rtreeLeafset l' ∪ rtreeLeafset r ∨ C ∈ rtreeClusters l' ∨ C ∈ rtreeClusters r := by
          simp [rtreeClusters]
        rw [e1, ihl']
        constructor
        · rintro (h | ⟨C₀, hC₀, rfl, hne⟩ | h)
          · refine ⟨rtreeLeafset l ∪ rtreeLeafset r, by simp [rtreeClusters], by rw [h, hU], ?_⟩
            rw [h]; obtain ⟨x, hx⟩ := rtreeLeafset_nonempty r
            exact ⟨x, Finset.mem_union_right _ hx⟩
          · exact ⟨C₀, by simp [rtreeClusters, hC₀], rfl, hne⟩
          · exact ⟨C, by simp [rtreeClusters, h], (keep hzr C h).symm,
              nonempty_of_mem_rtreeClusters h⟩
        · rintro ⟨C₀, hC₀, rfl, hne⟩
          simp only [rtreeClusters, List.mem_cons, List.mem_append] at hC₀
          rcases hC₀ with rfl | hC₀ | hC₀
          · exact Or.inl hU.symm
          · exact Or.inr (Or.inl ⟨C₀, hC₀, rfl, hne⟩)
          · right; right; rwa [keep hzr C₀ hC₀]
    · have hzl : z ∉ rlabels l := fun h => hdisj _ h _ hzr rfl
      have hl := delR_of_notMem hzl
      by_cases hr : r = .leaf z
      · subst hr
        simp only [delR, hl] at hdel
        obtain ⟨-, rfl⟩ := hdel
        constructor
        · intro hC
          exact ⟨C, by simp [rtreeClusters, hC], (keep hzl C hC).symm,
            nonempty_of_mem_rtreeClusters hC⟩
        · rintro ⟨C₀, hC₀, rfl, hne⟩
          simp only [rtreeClusters, List.mem_cons, List.mem_append, List.not_mem_nil,
            or_false] at hC₀
          rcases hC₀ with rfl | hC₀ | rfl
          · rw [mem_rtreeClusters_iff]
            refine Or.inl ?_
            have : z ∉ rtreeLeafset l := fun h => hzl (mem_rtreeLeafset.mp h)
            rw [show rtreeLeafset (RTree.leaf z) = {z} by simp [rtreeLeafset, RTree.leaves]]
            ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
            constructor
            · rintro ⟨hxz, hx | hx⟩
              · exact hx
              · exact absurd hx hxz
            · intro hx; exact ⟨fun h => this (h ▸ hx), Or.inl hx⟩
          · rwa [keep hzl C₀ hC₀]
          · simp at hne
      · obtain ⟨δr, r', hr', hlabr⟩ := delR_spec hndr hzr hr
        simp only [delR, hl, hr', Option.some.injEq, Prod.mk.injEq] at hdel
        obtain ⟨-, rfl⟩ := hdel
        have ihr' := ihr hndr hzr hr hr'
        have hLr' : rtreeLeafset r' = (rtreeLeafset r).erase z := rtreeLeafset_of_delR hndr hlabr
        have hU : rtreeLeafset l ∪ rtreeLeafset r' = (rtreeLeafset l ∪ rtreeLeafset r).erase z := by
          rw [hLr', Finset.erase_union_distrib,
            Finset.erase_eq_of_notMem (fun h' => hzl (mem_rtreeLeafset.mp h'))]
        have e1 : C ∈ rtreeClusters (.node (a + 0) l (b + δr) r') ↔
            C = rtreeLeafset l ∪ rtreeLeafset r' ∨ C ∈ rtreeClusters l ∨ C ∈ rtreeClusters r' := by
          simp [rtreeClusters]
        rw [e1, ihr']
        constructor
        · rintro (h | h | ⟨C₀, hC₀, rfl, hne⟩)
          · refine ⟨rtreeLeafset l ∪ rtreeLeafset r, by simp [rtreeClusters], by rw [h, hU], ?_⟩
            rw [h]; obtain ⟨x, hx⟩ := rtreeLeafset_nonempty l
            exact ⟨x, Finset.mem_union_left _ hx⟩
          · exact ⟨C, by simp [rtreeClusters, h], (keep hzl C h).symm,
              nonempty_of_mem_rtreeClusters h⟩
          · exact ⟨C₀, by simp [rtreeClusters, hC₀], rfl, hne⟩
        · rintro ⟨C₀, hC₀, rfl, hne⟩
          simp only [rtreeClusters, List.mem_cons, List.mem_append] at hC₀
          rcases hC₀ with rfl | hC₀ | hC₀
          · exact Or.inl hU.symm
          · right; left; rwa [keep hzl C₀ hC₀]
          · exact Or.inr (Or.inr ⟨C₀, hC₀, rfl, hne⟩)

theorem edgeDist_cons (e : Finset X × ℝ) (E : List (Finset X × ℝ)) (x y : X) :
    edgeDist (e :: E) x y = (if (x ∈ e.1 ↔ y ∈ e.1) then 0 else e.2) + edgeDist E x y := by
  simp [edgeDist]

/- Erasing `z` from a side does not change which pairs of other labels it separates. -/
theorem sep_erase_iff {C : Finset X} {x y z : X} (hx : x ≠ z) (hy : y ≠ z) :
    (x ∈ C.erase z ↔ y ∈ C.erase z) ↔ (x ∈ C ↔ y ∈ C) := by
  rw [mem_erase_iff_of_ne hx, mem_erase_iff_of_ne hy]

/- A side whose labels avoid both `x` and `y` does not separate them. -/
theorem edgeDist_eq_zero_of_notMem {E : List (Finset X × ℝ)} {x y : X}
    (h : ∀ e ∈ E, x ∉ e.1 ∧ y ∉ e.1) : edgeDist E x y = 0 := by
  unfold edgeDist
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  simp [(h e he).1, (h e he).2]

/- **Deletion preserves the path metric (rooted form).** Deleting a present leaf `z` (not the
whole tree) from a rooted tree with distinct labels, and adding the returned length to the edge
above it, does not change the total length of the edges separating any two other labels. -/
theorem edgeDist_of_delR {z : X} {t : RTree X} (hnd : (rlabels t).Nodup) (hz : z ∈ rlabels t)
    (ht : t ≠ .leaf z) {δ : ℝ} {t' : RTree X} (hdel : delR z t = some (δ, t')) (w : ℝ)
    {x y : X} (hx : x ≠ z) (hy : y ≠ z) :
    edgeDist ((rtreeLeafset t', w + δ) :: rtreeEdges t') x y =
      edgeDist ((rtreeLeafset t, w) :: rtreeEdges t) x y := by
  induction t generalizing δ t' w with
  | leaf x' =>
    simp only [rlabels, RTree.leaves, List.map_cons, List.map_nil, List.mem_singleton] at hz
    exact absurd (hz ▸ rfl) ht
  | node a l b r ihl ihr =>
    have hnd' := hnd
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd'
    obtain ⟨hndl, hndr, hdisj⟩ := hnd'
    have hz' := hz
    rw [rlabels, leaves_node_map_fst, List.mem_append] at hz'
    obtain ⟨δ', t'', hdel', hlab⟩ := delR_spec hnd hz ht
    rw [hdel] at hdel'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hdel')
    have hLt : rtreeLeafset t' = (rtreeLeafset (.node a l b r)).erase z :=
      rtreeLeafset_of_delR hnd hlab
    have hroot : ((x ∈ rtreeLeafset t' ↔ y ∈ rtreeLeafset t')) ↔
        (x ∈ rtreeLeafset (.node a l b r) ↔ y ∈ rtreeLeafset (.node a l b r)) := by
      rw [hLt, sep_erase_iff hx hy]
    rcases hz' with hzl | hzr
    · have hzr : z ∉ rlabels r := fun h => hdisj _ hzl _ h rfl
      have hr := delR_of_notMem hzr
      by_cases hl : l = .leaf z
      · subst hl
        simp only [delR, hr] at hdel
        obtain ⟨rfl, rfl⟩ := hdel
        simp only [rtreeEdges, edgeDist_cons, List.nil_append]
        have hzx : (x ∈ rtreeLeafset (RTree.leaf z) ↔ y ∈ rtreeLeafset (RTree.leaf z)) := by
          simp [rtreeLeafset, RTree.leaves, hx, hy]
        have hrl : (x ∈ rtreeLeafset (.node a (.leaf z) b r) ↔
            y ∈ rtreeLeafset (.node a (.leaf z) b r)) ↔
            (x ∈ rtreeLeafset r ↔ y ∈ rtreeLeafset r) := by
          rw [rtreeLeafset_node]
          simp [rtreeLeafset, RTree.leaves, hx, hy]
        simp only [eq_true hzx, ite_true]
        simp only [hrl]
        split_ifs <;> ring
      · obtain ⟨δl, l', hl', hlabl⟩ := delR_spec hndl hzl hl
        simp only [delR, hl', hr] at hdel
        obtain ⟨rfl, rfl⟩ := hdel
        have ih := ihl hndl hzl hl hl' a
        have hLl' : rtreeLeafset l' = (rtreeLeafset l).erase z := rtreeLeafset_of_delR hndl hlabl
        simp only [rtreeEdges, edgeDist_cons, edgeDist_append] at ih ⊢
        simp only [rtreeLeafset_node, hLl', Finset.mem_union, mem_erase_iff_of_ne hx,
          mem_erase_iff_of_ne hy, add_zero] at ih ⊢
        linarith
    · have hzl : z ∉ rlabels l := fun h => hdisj _ h _ hzr rfl
      have hl := delR_of_notMem hzl
      by_cases hr : r = .leaf z
      · subst hr
        simp only [delR, hl] at hdel
        obtain ⟨rfl, rfl⟩ := hdel
        simp only [rtreeEdges, edgeDist_cons, List.append_nil]
        have hzx : (x ∈ rtreeLeafset (RTree.leaf z) ↔ y ∈ rtreeLeafset (RTree.leaf z)) := by
          simp [rtreeLeafset, RTree.leaves, hx, hy]
        have hrl : (x ∈ rtreeLeafset (.node a l b (.leaf z)) ↔
            y ∈ rtreeLeafset (.node a l b (.leaf z))) ↔
            (x ∈ rtreeLeafset l ↔ y ∈ rtreeLeafset l) := by
          rw [rtreeLeafset_node]
          simp [rtreeLeafset, RTree.leaves, hx, hy]
        simp only [eq_true hzx, ite_true]
        simp only [hrl]
        split_ifs <;> ring
      · obtain ⟨δr, r', hr', hlabr⟩ := delR_spec hndr hzr hr
        simp only [delR, hl, hr'] at hdel
        obtain ⟨rfl, rfl⟩ := hdel
        have ih := ihr hndr hzr hr hr' b
        have hLr' : rtreeLeafset r' = (rtreeLeafset r).erase z := rtreeLeafset_of_delR hndr hlabr
        simp only [rtreeEdges, edgeDist_cons, edgeDist_append] at ih ⊢
        simp only [rtreeLeafset_node, hLr', Finset.mem_union, mem_erase_iff_of_ne hx,
          mem_erase_iff_of_ne hy, add_zero] at ih ⊢
        linarith

/-! ### Deleting a leaf from an unrooted tree -/

/- Delete the leaf labelled `z` from an unrooted tree. If `z` is one whole side of the root
edge, the root of the other side is suppressed and its two child edges become the new root
edge. Returns `none` when fewer than two leaves would remain. -/
def delU (z : X) (T : UTree X) : Option (UTree X) :=
  match delR z T.left, delR z T.right with
  | some (δl, l'), some (δr, r') => some ⟨l', T.len + δl + δr, r'⟩
  | none, some (_, .node a s₁ b s₂) => some ⟨s₁, a + b, s₂⟩
  | some (_, .node a s₁ b s₂), none => some ⟨s₁, a + b, s₂⟩
  | _, _ => none

omit [DecidableEq X] in
theorem labels_eq (T : UTree X) : T.labels = rlabels T.left ++ rlabels T.right := rfl

omit [DecidableEq X] in
theorem exists_node_of_two_le {t : RTree X} (h : 2 ≤ (rlabels t).length) :
    ∃ a s₁ b s₂, t = .node a s₁ b s₂ := by
  cases t with
  | leaf x => simp [rlabels, RTree.leaves] at h
  | node a l b r => exact ⟨a, l, b, r, rfl⟩

/- **Deleting a leaf from an unrooted tree.** In an unrooted tree with at least three distinct
leaf labels, one of them `z`, deleting `z` gives a tree whose labels are the old ones with `z`
erased. -/
theorem delU_spec {z : X} {T : UTree X} (hnd : T.labels.Nodup) (hz : z ∈ T.labels)
    (h3 : 3 ≤ T.labels.length) : ∃ T', delU z T = some T' ∧ T'.labels = T.labels.erase z := by
  have hnd' := hnd
  rw [labels_eq, List.nodup_append] at hnd'
  obtain ⟨hndl, hndr, hdisj⟩ := hnd'
  rw [labels_eq, List.mem_append] at hz
  rcases hz with hzl | hzr
  · have hzr : z ∉ rlabels T.right := fun h => hdisj _ hzl _ h rfl
    have hr := delR_of_notMem hzr
    by_cases hl : T.left = .leaf z
    · have h2 : 2 ≤ (rlabels T.right).length := by
        have h3' := h3
        rw [labels_eq, List.length_append, hl] at h3'
        simp only [rlabels, List.length_map, RTree.leaves, List.length_singleton] at h3' ⊢
        omega
      obtain ⟨a, s₁, b, s₂, hR⟩ := exists_node_of_two_le h2
      refine ⟨⟨s₁, a + b, s₂⟩, ?_, ?_⟩
      · rw [delU, hl, delR_leaf_self, hr, hR]
      rw [labels_eq, labels_eq, hl]
      simp [hR, rlabels, RTree.leaves, Function.comp_def]
    · obtain ⟨δl, l', hl', hlab⟩ := delR_spec hndl hzl hl
      refine ⟨⟨l', T.len + δl + 0, T.right⟩, by simp [delU, hl', hr], ?_⟩
      rw [labels_eq, labels_eq, List.erase_append_left _ hzl]
      exact congrArg (· ++ rlabels T.right) hlab
  · have hzl : z ∉ rlabels T.left := fun h => hdisj _ h _ hzr rfl
    have hl := delR_of_notMem hzl
    by_cases hr : T.right = .leaf z
    · have h2 : 2 ≤ (rlabels T.left).length := by
        have h3' := h3
        rw [labels_eq, List.length_append, hr] at h3'
        simp only [rlabels, List.length_map, RTree.leaves, List.length_singleton] at h3' ⊢
        omega
      obtain ⟨a, s₁, b, s₂, hL⟩ := exists_node_of_two_le h2
      refine ⟨⟨s₁, a + b, s₂⟩, ?_, ?_⟩
      · rw [delU, hr, delR_leaf_self, hl, hL]
      rw [labels_eq, labels_eq, hr, List.erase_append_right _ hzl]
      simp [hL, rlabels, RTree.leaves, Function.comp_def]
    · obtain ⟨δr, r', hr', hlab⟩ := delR_spec hndr hzr hr
      refine ⟨⟨T.left, T.len + 0 + δr, r'⟩, by simp [delU, hl, hr'], ?_⟩
      rw [labels_eq, labels_eq, List.erase_append_right _ hzl]
      exact congrArg (rlabels T.left ++ ·) hlab

/-! ### Sides after deletion -/

/- **Sides through clusters.** For an unrooted tree with distinct labels, the sides are the
clusters of its two rooted halves and their complements. -/
theorem mem_sideSet_iff_clusters {T : UTree X} (hnd : T.labels.Nodup) {S : Finset X} :
    S ∈ sideSet T ↔ ∃ C ∈ rtreeClusters T.left ++ rtreeClusters T.right,
      S = C ∨ S = labelSet T \ C := by
  have hnd' := hnd
  rw [labels_eq, List.nodup_append] at hnd'
  obtain ⟨-, -, hdisj⟩ := hnd'
  have hR : rtreeLeafset T.right = labelSet T \ rtreeLeafset T.left := by
    ext x
    simp only [Finset.mem_sdiff, mem_labelSet, labels_eq, List.mem_append, mem_rtreeLeafset]
    constructor
    · intro hr; exact ⟨Or.inr hr, fun hl => hdisj _ hl _ hr rfl⟩
    · rintro ⟨hx | hx, hn⟩
      · exact absurd hx hn
      · exact hx
  rw [mem_sideSet]
  simp only [List.mem_append, mem_rtreeClusters_iff]
  constructor
  · rintro ⟨e, he, hS⟩
    simp only [utreeEdges, List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | he
    · exact ⟨_, Or.inl (Or.inl rfl), hS⟩
    · exact ⟨e.1, Or.inl (Or.inr ⟨e, he, rfl⟩), hS⟩
    · exact ⟨e.1, Or.inr (Or.inr ⟨e, he, rfl⟩), hS⟩
  · rintro ⟨C, (hC | ⟨e, he, hC⟩) | (hC | ⟨e, he, hC⟩), hS⟩
    · exact ⟨_, List.mem_cons_self, by rwa [hC] at hS⟩
    · exact ⟨e, by simp [utreeEdges, he], by rwa [hC] at hS⟩
    · refine ⟨_, List.mem_cons_self, ?_⟩
      rw [hC, hR] at hS
      rcases hS with h | h
      · exact Or.inr h
      · left
        rw [h, Finset.sdiff_sdiff_eq_self (rtreeLeafset_subset_labelSet_left T)]
    · exact ⟨e, by simp [utreeEdges, he], by rwa [hC] at hS⟩

/- Set algebra behind deletion: if every cluster of the new family is a nonempty proper subset
of `L \ {z}` coming from an old cluster by erasing `z`, and every old cluster erases to `∅`, to
`L \ {z}` or to a new cluster, then the new sides are the nonempty old sides with `z` erased,
other than `L \ {z}` itself. -/
theorem closure_erase_iff {K K' : List (Finset X)} {L : Finset X} {z : X}
    (h₁ : ∀ C ∈ K', (∃ C₀ ∈ K, C = C₀.erase z) ∧ C.Nonempty ∧ C ⊆ L.erase z ∧ C ≠ L.erase z)
    (h₂ : ∀ C₀ ∈ K, C₀.erase z = ∅ ∨ C₀.erase z = L.erase z ∨ C₀.erase z ∈ K') (S : Finset X) :
    (∃ C ∈ K', S = C ∨ S = L.erase z \ C) ↔
      ∃ S₀, (∃ C₀ ∈ K, S₀ = C₀ ∨ S₀ = L \ C₀) ∧ S = S₀.erase z ∧ S.Nonempty ∧
        S ≠ L.erase z := by
  have hcomp : ∀ C₀ : Finset X, (L \ C₀).erase z = L.erase z \ C₀.erase z := by
    intro C₀; ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff]
    tauto
  constructor
  · rintro ⟨C, hC, hS⟩
    obtain ⟨⟨C₀, hC₀, hCC⟩, hne, hsub, hneq⟩ := h₁ C hC
    rcases hS with hS | hS
    · exact ⟨C₀, ⟨C₀, hC₀, Or.inl rfl⟩, hS.trans hCC, hS ▸ hne, hS ▸ hneq⟩
    · refine ⟨L \ C₀, ⟨C₀, hC₀, Or.inr rfl⟩, by rw [hS, hcomp, ← hCC], ?_, ?_⟩
      · rw [hS]
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        exact hneq (Finset.Subset.antisymm hsub h)
      · rw [hS]
        intro h
        obtain ⟨x, hx⟩ := hne
        have hx' : x ∈ L.erase z := hsub hx
        rw [← h] at hx'
        exact (Finset.mem_sdiff.mp hx').2 hx
  · rintro ⟨S₀, ⟨C₀, hC₀, hS₀⟩, hSS, hne, hneq⟩
    rcases hS₀ with hS₀ | hS₀ <;> rw [hS₀] at hSS
    · rcases h₂ C₀ hC₀ with h | h | h
      · rw [hSS, h] at hne; exact absurd hne (by simp)
      · exact absurd (hSS.trans h) hneq
      · exact ⟨_, h, Or.inl hSS⟩
    · rw [hcomp] at hSS
      rcases h₂ C₀ hC₀ with h | h | h
      · rw [hSS, h, Finset.sdiff_empty] at hneq; exact absurd rfl hneq
      · rw [hSS, h, Finset.sdiff_self] at hne; exact absurd hne (by simp)
      · exact ⟨_, h, Or.inr hSS⟩

theorem labelSet_of_labels {T T' : UTree X} {z : X} (hnd : T.labels.Nodup)
    (h : T'.labels = T.labels.erase z) : labelSet T' = (labelSet T).erase z := by
  rw [labelSet, labelSet, h, toFinset_erase_of_nodup hnd]

theorem subset_rtreeLeafset_of_mem_rtreeClusters {t : RTree X} {C : Finset X}
    (hC : C ∈ rtreeClusters t) : C ⊆ rtreeLeafset t := by
  rw [mem_rtreeClusters_iff] at hC
  rcases hC with rfl | ⟨e, he, rfl⟩
  · exact subset_rfl
  · exact subset_of_mem_rtreeEdges he

omit [DecidableEq X] in
theorem ne_of_subset_disjoint {C P N M : Finset X} (hC : C ⊆ P) (hN : N.Nonempty) (hNM : N ⊆ M)
    (hPN : Disjoint P N) : C ≠ M := by
  rintro rfl
  obtain ⟨x, hx⟩ := hN
  exact Finset.disjoint_left.mp hPN (hC (hNM hx)) hx

/- **Sides after deleting a leaf.** For an unrooted tree with at least three distinct labels,
one of them `z`, the sides of the tree obtained by deleting `z` are exactly the nonempty sets
`S₀ \ {z}` for sides `S₀` of the old tree, other than the whole new label set. -/
theorem mem_sideSet_delU {z : X} {T T' : UTree X} (hnd : T.labels.Nodup) (hz : z ∈ T.labels)
    (h3 : 3 ≤ T.labels.length) (hdel : delU z T = some T') (S : Finset X) :
    S ∈ sideSet T' ↔ ∃ S₀ ∈ sideSet T, S = S₀.erase z ∧ S.Nonempty ∧ S ≠ labelSet T' := by
  obtain ⟨T'', hdel', hlab⟩ := delU_spec hnd hz h3
  rw [hdel] at hdel'
  obtain rfl := Option.some.inj hdel'
  have hnd' : T'.labels.Nodup := hlab ▸ hnd.erase z
  have hL' : labelSet T' = (labelSet T).erase z := labelSet_of_labels hnd hlab
  have hndT := hnd
  rw [labels_eq, List.nodup_append] at hndT
  obtain ⟨hndl, hndr, hdisj⟩ := hndT
  have hLR : Disjoint (rtreeLeafset T.left) (rtreeLeafset T.right) := by
    rw [Finset.disjoint_left]
    intro x hl hr
    exact hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
  have hL := labelSet_eq_union T
  rw [mem_sideSet_iff_clusters hnd', hL']
  simp only [mem_sideSet_iff_clusters hnd]
  refine closure_erase_iff ?_ ?_ S
  all_goals rw [labels_eq, List.mem_append] at hz
  · -- `h₁`
    intro C hC
    rcases hz with hzl | hzr
    · have hzr : z ∉ rlabels T.right := fun h => hdisj _ hzl _ h rfl
      have hr := delR_of_notMem hzr
      have hzR : z ∉ rtreeLeafset T.right := fun h => hzr (mem_rtreeLeafset.mp h)
      by_cases hl : T.left = .leaf z
      · obtain ⟨a, s₁, b, s₂, hR⟩ := exists_node_of_two_le (t := T.right) (by
          have h3' := h3
          rw [labels_eq, List.length_append, hl] at h3'
          simp only [rlabels, List.length_map, RTree.leaves, List.length_singleton] at h3' ⊢
          omega)
        rw [delU, hl, delR_leaf_self, hr, hR] at hdel
        obtain rfl := Option.some.inj hdel
        have hs := hR ▸ hndr
        rw [rlabels, leaves_node_map_fst, List.nodup_append] at hs
        obtain ⟨-, -, hdisj₂⟩ := hs
        have h12 : Disjoint (rtreeLeafset s₁) (rtreeLeafset s₂) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact hdisj₂ _ (mem_rtreeLeafset.mp h1) _ (mem_rtreeLeafset.mp h2) rfl
        have hRu : rtreeLeafset T.right = rtreeLeafset s₁ ∪ rtreeLeafset s₂ := by
          rw [hR, rtreeLeafset_node]
        have hLe : (labelSet T).erase z = rtreeLeafset T.right := by
          rw [hL, hl, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hzR]
          simp [rtreeLeafset, RTree.leaves]
        have hzC : z ∉ C := fun h => hzR (by
          rw [hRu]
          simp only [List.mem_append] at hC
          rcases hC with hC | hC
          · exact Finset.mem_union_left _ (subset_rtreeLeafset_of_mem_rtreeClusters hC h)
          · exact Finset.mem_union_right _ (subset_rtreeLeafset_of_mem_rtreeClusters hC h))
        refine ⟨⟨C, ?_, (Finset.erase_eq_of_notMem hzC).symm⟩, ?_, ?_, ?_⟩
        · simp only [List.mem_append] at hC ⊢
          right; rw [hR]; simp [rtreeClusters, hC]
        · simp only [List.mem_append] at hC
          rcases hC with hC | hC <;> exact nonempty_of_mem_rtreeClusters hC
        · rw [hLe, hRu]
          simp only [List.mem_append] at hC
          rcases hC with hC | hC
          · exact (subset_rtreeLeafset_of_mem_rtreeClusters hC).trans Finset.subset_union_left
          · exact (subset_rtreeLeafset_of_mem_rtreeClusters hC).trans Finset.subset_union_right
        · rw [hLe, hRu]
          simp only [List.mem_append] at hC
          rcases hC with hC | hC
          · exact ne_of_subset_disjoint (subset_rtreeLeafset_of_mem_rtreeClusters hC)
              (rtreeLeafset_nonempty s₂) Finset.subset_union_right h12
          · exact ne_of_subset_disjoint (subset_rtreeLeafset_of_mem_rtreeClusters hC)
              (rtreeLeafset_nonempty s₁) Finset.subset_union_left h12.symm
      · obtain ⟨δl, l', hl', hlabl⟩ := delR_spec hndl hzl hl
        rw [delU, hl', hr] at hdel
        obtain rfl := Option.some.inj hdel
        have hLl' : rtreeLeafset l' = (rtreeLeafset T.left).erase z :=
          rtreeLeafset_of_delR hndl hlabl
        have hLe : (labelSet T).erase z = rtreeLeafset l' ∪ rtreeLeafset T.right := by
          rw [hL, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hzR, hLl']
        have hl'R : Disjoint (rtreeLeafset l') (rtreeLeafset T.right) :=
          Finset.disjoint_of_subset_left (hLl' ▸ Finset.erase_subset _ _) hLR
        simp only [List.mem_append] at hC
        rcases hC with hC | hC
        · obtain ⟨C₀, hC₀, hCC, hne⟩ := (mem_rtreeClusters_of_delR hndl hzl hl hl' C).mp hC
          refine ⟨⟨C₀, by simp [hC₀], hCC⟩, hne, ?_, ?_⟩
          · rw [hLe]
            exact (subset_rtreeLeafset_of_mem_rtreeClusters hC).trans Finset.subset_union_left
          · rw [hLe]
            exact ne_of_subset_disjoint (subset_rtreeLeafset_of_mem_rtreeClusters hC)
              (rtreeLeafset_nonempty _) Finset.subset_union_right hl'R
        · have hzC : z ∉ C := notMem_of_mem_rtreeClusters hzr hC
          refine ⟨⟨C, by simp [hC], (Finset.erase_eq_of_notMem hzC).symm⟩,
            nonempty_of_mem_rtreeClusters hC, ?_, ?_⟩
          · rw [hLe]
            exact (subset_rtreeLeafset_of_mem_rtreeClusters hC).trans Finset.subset_union_right
          · rw [hLe]
            exact ne_of_subset_disjoint (subset_rtreeLeafset_of_mem_rtreeClusters hC)
              (rtreeLeafset_nonempty _) Finset.subset_union_left hl'R.symm
    · have hzl : z ∉ rlabels T.left := fun h => hdisj _ h _ hzr rfl
      have hl := delR_of_notMem hzl
      have hzL : z ∉ rtreeLeafset T.left := fun h => hzl (mem_rtreeLeafset.mp h)
      by_cases hr : T.right = .leaf z
      · obtain ⟨a, s₁, b, s₂, hLn⟩ := exists_node_of_two_le (t := T.left) (by
          have h3' := h3
          rw [labels_eq, List.length_append, hr] at h3'
          simp only [rlabels, List.length_map, RTree.leaves, List.length_singleton] at h3' ⊢
          omega)
        rw [delU, hr, delR_leaf_self, hl, hLn] at hdel
        obtain rfl := Option.some.inj hdel
        have hs := hLn ▸ hndl
        rw [rlabels, leaves_node_map_fst, List.nodup_append] at hs
        obtain ⟨-, -, hdisj₂⟩ := hs
        have h12 : Disjoint (rtreeLeafset s₁) (rtreeLeafset s₂) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact hdisj₂ _ (mem_rtreeLeafset.mp h1) _ (mem_rtreeLeafset.mp h2) rfl
        have hLu : rtreeLeafset T.left = rtreeLeafset s₁ ∪ rtreeLeafset s₂ := by
          rw [hLn, rtreeLeafset_node]
        have hLe : (labelSet T).erase z = rtreeLeafset T.left := by
          rw [hL, hr, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hzL]
          simp [rtreeLeafset, RTree.leaves]
        have hzC : z ∉ C := fun h => hzL (by
          rw [hLu]
          simp only [List.mem_append] at hC
          rcases hC with hC | hC
          · exact Finset.mem_union_left _ (subset_rtreeLeafset_of_mem_rtreeClusters hC h)
          · exact Finset.mem_union_right _ (subset_rtreeLeafset_of_mem_rtreeClusters hC h))
        refine ⟨⟨C, ?_, (Finset.erase_eq_of_notMem hzC).symm⟩, ?_, ?_, ?_⟩
        · simp only [List.mem_append] at hC ⊢
          left; rw [hLn]; simp [rtreeClusters, hC]
        · simp only [List.mem_append] at hC
          rcases hC with hC | hC <;> exact nonempty_of_mem_rtreeClusters hC
        · rw [hLe, hLu]
          simp only [List.mem_append] at hC
          rcases hC with hC | hC
          · exact (subset_rtreeLeafset_of_mem_rtreeClusters hC).trans Finset.subset_union_left
          · exact (subset_rtreeLeafset_of_mem_rtreeClusters hC).trans Finset.subset_union_right
        · rw [hLe, hLu]
          simp only [List.mem_append] at hC
          rcases hC with hC | hC
          · exact ne_of_subset_disjoint (subset_rtreeLeafset_of_mem_rtreeClusters hC)
              (rtreeLeafset_nonempty s₂) Finset.subset_union_right h12
          · exact ne_of_subset_disjoint (subset_rtreeLeafset_of_mem_rtreeClusters hC)
              (rtreeLeafset_nonempty s₁) Finset.subset_union_left h12.symm
      · obtain ⟨δr, r', hr', hlabr⟩ := delR_spec hndr hzr hr
        rw [delU, hl, hr'] at hdel
        obtain rfl := Option.some.inj hdel
        have hLr' : rtreeLeafset r' = (rtreeLeafset T.right).erase z :=
          rtreeLeafset_of_delR hndr hlabr
        have hLe : (labelSet T).erase z = rtreeLeafset T.left ∪ rtreeLeafset r' := by
          rw [hL, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hzL, hLr']
        have hLr'' : Disjoint (rtreeLeafset T.left) (rtreeLeafset r') :=
          Finset.disjoint_of_subset_right (hLr' ▸ Finset.erase_subset _ _) hLR
        simp only [List.mem_append] at hC
        rcases hC with hC | hC
        · have hzC : z ∉ C := notMem_of_mem_rtreeClusters hzl hC
          refine ⟨⟨C, by simp [hC], (Finset.erase_eq_of_notMem hzC).symm⟩,
            nonempty_of_mem_rtreeClusters hC, ?_, ?_⟩
          · rw [hLe]
            exact (subset_rtreeLeafset_of_mem_rtreeClusters hC).trans Finset.subset_union_left
          · rw [hLe]
            exact ne_of_subset_disjoint (subset_rtreeLeafset_of_mem_rtreeClusters hC)
              (rtreeLeafset_nonempty _) Finset.subset_union_right hLr''
        · obtain ⟨C₀, hC₀, hCC, hne⟩ := (mem_rtreeClusters_of_delR hndr hzr hr hr' C).mp hC
          refine ⟨⟨C₀, by simp [hC₀], hCC⟩, hne, ?_, ?_⟩
          · rw [hLe]
            exact (subset_rtreeLeafset_of_mem_rtreeClusters hC).trans Finset.subset_union_right
          · rw [hLe]
            exact ne_of_subset_disjoint (subset_rtreeLeafset_of_mem_rtreeClusters hC)
              (rtreeLeafset_nonempty _) Finset.subset_union_left hLr''.symm
  · -- `h₂`
    intro C₀ hC₀
    rcases hz with hzl | hzr
    · have hzr : z ∉ rlabels T.right := fun h => hdisj _ hzl _ h rfl
      have hr := delR_of_notMem hzr
      have hzR : z ∉ rtreeLeafset T.right := fun h => hzr (mem_rtreeLeafset.mp h)
      by_cases hl : T.left = .leaf z
      · obtain ⟨a, s₁, b, s₂, hR⟩ := exists_node_of_two_le (t := T.right) (by
          have h3' := h3
          rw [labels_eq, List.length_append, hl] at h3'
          simp only [rlabels, List.length_map, RTree.leaves, List.length_singleton] at h3' ⊢
          omega)
        rw [delU, hl, delR_leaf_self, hr, hR] at hdel
        obtain rfl := Option.some.inj hdel
        have hLe : (labelSet T).erase z = rtreeLeafset T.right := by
          rw [hL, hl, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hzR]
          simp [rtreeLeafset, RTree.leaves]
        simp only [List.mem_append] at hC₀
        rcases hC₀ with hC₀ | hC₀
        · rw [hl] at hC₀
          simp only [rtreeClusters, List.mem_singleton] at hC₀
          subst hC₀; left; simp
        · rw [hR] at hC₀
          simp only [rtreeClusters, List.mem_cons, List.mem_append] at hC₀
          rcases hC₀ with rfl | hC₀ | hC₀
          · right; left
            rw [hLe, hR, rtreeLeafset_node, Finset.erase_eq_of_notMem]
            rw [hR, rtreeLeafset_node] at hzR; exact hzR
          · right; right
            rw [Finset.erase_eq_of_notMem (notMem_of_mem_rtreeClusters
              (fun h => hzr (by
                rw [hR, rlabels, leaves_node_map_fst]; exact List.mem_append_left _ h)) hC₀)]
            simp [hC₀]
          · right; right
            rw [Finset.erase_eq_of_notMem (notMem_of_mem_rtreeClusters
              (fun h => hzr (by
                rw [hR, rlabels, leaves_node_map_fst]; exact List.mem_append_right _ h)) hC₀)]
            simp [hC₀]
      · obtain ⟨δl, l', hl', hlabl⟩ := delR_spec hndl hzl hl
        rw [delU, hl', hr] at hdel
        obtain rfl := Option.some.inj hdel
        simp only [List.mem_append] at hC₀
        rcases hC₀ with hC₀ | hC₀
        · by_cases hne : (C₀.erase z).Nonempty
          · right; right
            simp only [List.mem_append]
            exact Or.inl ((mem_rtreeClusters_of_delR hndl hzl hl hl' _).mpr ⟨C₀, hC₀, rfl, hne⟩)
          · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
        · right; right
          rw [Finset.erase_eq_of_notMem (notMem_of_mem_rtreeClusters hzr hC₀)]
          simp [hC₀]
    · have hzl : z ∉ rlabels T.left := fun h => hdisj _ h _ hzr rfl
      have hl := delR_of_notMem hzl
      have hzL : z ∉ rtreeLeafset T.left := fun h => hzl (mem_rtreeLeafset.mp h)
      by_cases hr : T.right = .leaf z
      · obtain ⟨a, s₁, b, s₂, hLn⟩ := exists_node_of_two_le (t := T.left) (by
          have h3' := h3
          rw [labels_eq, List.length_append, hr] at h3'
          simp only [rlabels, List.length_map, RTree.leaves, List.length_singleton] at h3' ⊢
          omega)
        rw [delU, hr, delR_leaf_self, hl, hLn] at hdel
        obtain rfl := Option.some.inj hdel
        have hLe : (labelSet T).erase z = rtreeLeafset T.left := by
          rw [hL, hr, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hzL]
          simp [rtreeLeafset, RTree.leaves]
        simp only [List.mem_append] at hC₀
        rcases hC₀ with hC₀ | hC₀
        · rw [hLn] at hC₀
          simp only [rtreeClusters, List.mem_cons, List.mem_append] at hC₀
          rcases hC₀ with rfl | hC₀ | hC₀
          · right; left
            rw [hLe, hLn, rtreeLeafset_node, Finset.erase_eq_of_notMem]
            rw [hLn, rtreeLeafset_node] at hzL; exact hzL
          · right; right
            rw [Finset.erase_eq_of_notMem (notMem_of_mem_rtreeClusters
              (fun h => hzl (by
                rw [hLn, rlabels, leaves_node_map_fst]; exact List.mem_append_left _ h)) hC₀)]
            simp [hC₀]
          · right; right
            rw [Finset.erase_eq_of_notMem (notMem_of_mem_rtreeClusters
              (fun h => hzl (by
                rw [hLn, rlabels, leaves_node_map_fst]; exact List.mem_append_right _ h)) hC₀)]
            simp [hC₀]
        · rw [hr] at hC₀
          simp only [rtreeClusters, List.mem_singleton] at hC₀
          subst hC₀; left; simp
      · obtain ⟨δr, r', hr', hlabr⟩ := delR_spec hndr hzr hr
        rw [delU, hl, hr'] at hdel
        obtain rfl := Option.some.inj hdel
        simp only [List.mem_append] at hC₀
        rcases hC₀ with hC₀ | hC₀
        · right; right
          rw [Finset.erase_eq_of_notMem (notMem_of_mem_rtreeClusters hzl hC₀)]
          simp [hC₀]
        · by_cases hne : (C₀.erase z).Nonempty
          · right; right
            simp only [List.mem_append]
            exact Or.inr ((mem_rtreeClusters_of_delR hndr hzr hr hr' _).mpr ⟨C₀, hC₀, rfl, hne⟩)
          · left; exact Finset.not_nonempty_iff_eq_empty.mp hne

/-! ### Distances after deletion -/

theorem edgeDist_cons_append (e : Finset X × ℝ) (E F : List (Finset X × ℝ)) (x y : X) :
    edgeDist (e :: E ++ F) x y = edgeDist (e :: E) x y + edgeDist F x y := by
  rw [List.cons_append, edgeDist_cons, edgeDist_cons, edgeDist_append]; ring

/- Two labels of `s₁ ∪ s₂`, with `s₁` and `s₂` disjoint, are separated by `s₁` exactly when
they are separated by `s₂`. -/
theorem sep_iff_of_union {A B : Finset X} (hAB : Disjoint A B) {x y : X} (hx : x ∈ A ∪ B)
    (hy : y ∈ A ∪ B) : (x ∈ A ↔ y ∈ A) ↔ (x ∈ B ↔ y ∈ B) := by
  rw [Finset.mem_union] at hx hy
  have hxB : x ∈ B ↔ x ∉ A := ⟨fun h hA => Finset.disjoint_left.mp hAB hA h,
    fun h => hx.resolve_left h⟩
  have hyB : y ∈ B ↔ y ∉ A := ⟨fun h hA => Finset.disjoint_left.mp hAB hA h,
    fun h => hy.resolve_left h⟩
  rw [hxB, hyB]; tauto

/- **Deletion preserves the path metric.** Deleting a leaf `z` from an unrooted tree with at
least three distinct labels does not change the total length of the edges separating any two
other labels. -/
theorem edgeDist_delU {z : X} {T T' : UTree X} (hnd : T.labels.Nodup) (hz : z ∈ T.labels)
    (h3 : 3 ≤ T.labels.length) (hdel : delU z T = some T') {x y : X} (hx : x ∈ T.labels)
    (hy : y ∈ T.labels) (hxz : x ≠ z) (hyz : y ≠ z) :
    edgeDist (utreeEdges T') x y = edgeDist (utreeEdges T) x y := by
  have hndT := hnd
  rw [labels_eq, List.nodup_append] at hndT
  obtain ⟨hndl, hndr, hdisj⟩ := hndT
  have hLR : Disjoint (rtreeLeafset T.left) (rtreeLeafset T.right) := by
    rw [Finset.disjoint_left]
    intro w hl hr
    exact hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
  have hxL : x ∈ rtreeLeafset T.left ∪ rtreeLeafset T.right := by
    rw [← labelSet_eq_union]; exact mem_labelSet.mpr hx
  have hyL : y ∈ rtreeLeafset T.left ∪ rtreeLeafset T.right := by
    rw [← labelSet_eq_union]; exact mem_labelSet.mpr hy
  have hroot := sep_iff_of_union hLR hxL hyL
  rw [labels_eq, List.mem_append] at hz
  rcases hz with hzl | hzr
  · have hzr : z ∉ rlabels T.right := fun h => hdisj _ hzl _ h rfl
    have hr := delR_of_notMem hzr
    by_cases hl : T.left = .leaf z
    · obtain ⟨a, s₁, b, s₂, hR⟩ := exists_node_of_two_le (t := T.right) (by
        have h3' := h3
        rw [labels_eq, List.length_append, hl] at h3'
        simp only [rlabels, List.length_map, RTree.leaves, List.length_singleton] at h3' ⊢
        omega)
      rw [delU, hl, delR_leaf_self, hr, hR] at hdel
      obtain rfl := Option.some.inj hdel
      have hs := hR ▸ hndr
      rw [rlabels, leaves_node_map_fst, List.nodup_append] at hs
      obtain ⟨-, -, hdisj₂⟩ := hs
      have h12 : Disjoint (rtreeLeafset s₁) (rtreeLeafset s₂) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact hdisj₂ _ (mem_rtreeLeafset.mp h1) _ (mem_rtreeLeafset.mp h2) rfl
      have hin : ∀ {w : X}, w ∈ rtreeLeafset T.left ∪ rtreeLeafset T.right → w ≠ z →
          w ∈ rtreeLeafset s₁ ∪ rtreeLeafset s₂ := by
        intro w hw hwz
        rcases Finset.mem_union.mp hw with h | h
        · rw [hl] at h
          have : w = z := by simpa [rtreeLeafset, RTree.leaves] using h
          exact absurd this hwz
        · rwa [hR, rtreeLeafset_node] at h
      have h21 := sep_iff_of_union h12 (hin hxL hxz) (hin hyL hyz)
      have hzx : (x ∈ rtreeLeafset T.left ↔ y ∈ rtreeLeafset T.left) := by
        rw [hl]; simp [rtreeLeafset, RTree.leaves, hxz, hyz]
      simp only [utreeEdges, hl, hR, rtreeEdges, edgeDist_cons, edgeDist_append, List.nil_append]
      rw [hl] at hzx
      simp only [eq_true hzx, ite_true, h21.symm]
      split_ifs <;> ring
    · obtain ⟨δl, l', hl', hlabl⟩ := delR_spec hndl hzl hl
      rw [delU, hl', hr] at hdel
      obtain rfl := Option.some.inj hdel
      have key := edgeDist_of_delR hndl hzl hl hl' T.len hxz hyz
      simp only [utreeEdges, edgeDist_cons, edgeDist_append] at key ⊢
      rw [add_zero]
      linarith
  · have hzl : z ∉ rlabels T.left := fun h => hdisj _ h _ hzr rfl
    have hl := delR_of_notMem hzl
    by_cases hr : T.right = .leaf z
    · obtain ⟨a, s₁, b, s₂, hLn⟩ := exists_node_of_two_le (t := T.left) (by
        have h3' := h3
        rw [labels_eq, List.length_append, hr] at h3'
        simp only [rlabels, List.length_map, RTree.leaves, List.length_singleton] at h3' ⊢
        omega)
      rw [delU, hr, delR_leaf_self, hl, hLn] at hdel
      obtain rfl := Option.some.inj hdel
      have hs := hLn ▸ hndl
      rw [rlabels, leaves_node_map_fst, List.nodup_append] at hs
      obtain ⟨-, -, hdisj₂⟩ := hs
      have h12 : Disjoint (rtreeLeafset s₁) (rtreeLeafset s₂) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact hdisj₂ _ (mem_rtreeLeafset.mp h1) _ (mem_rtreeLeafset.mp h2) rfl
      have hin : ∀ {w : X}, w ∈ rtreeLeafset T.left ∪ rtreeLeafset T.right → w ≠ z →
          w ∈ rtreeLeafset s₁ ∪ rtreeLeafset s₂ := by
        intro w hw hwz
        rcases Finset.mem_union.mp hw with h | h
        · rwa [hLn, rtreeLeafset_node] at h
        · rw [hr] at h
          have : w = z := by simpa [rtreeLeafset, RTree.leaves] using h
          exact absurd this hwz
      have hxl : x ∈ rtreeLeafset T.left := by
        rw [hLn, rtreeLeafset_node]; exact hin hxL hxz
      have hyl : y ∈ rtreeLeafset T.left := by
        rw [hLn, rtreeLeafset_node]; exact hin hyL hyz
      have h21 := sep_iff_of_union h12 (hin hxL hxz) (hin hyL hyz)
      rw [hLn] at hxl hyl
      have hzx : (x ∈ rtreeLeafset (RTree.node a s₁ b s₂) ↔
          y ∈ rtreeLeafset (RTree.node a s₁ b s₂)) := iff_of_true hxl hyl
      simp only [utreeEdges, hr, hLn, rtreeEdges, edgeDist_cons, edgeDist_append, List.append_nil]
      simp only [eq_true hzx, ite_true, h21.symm]
      split_ifs <;> ring
    · obtain ⟨δr, r', hr', hlabr⟩ := delR_spec hndr hzr hr
      rw [delU, hl, hr'] at hdel
      obtain rfl := Option.some.inj hdel
      have key := edgeDist_of_delR hndr hzr hr hr' T.len hxz hyz
      have hLr' : rtreeLeafset r' = (rtreeLeafset T.right).erase z :=
        rtreeLeafset_of_delR hndr hlabr
      have hroot' : (x ∈ rtreeLeafset r' ↔ y ∈ rtreeLeafset r') ↔
          (x ∈ rtreeLeafset T.right ↔ y ∈ rtreeLeafset T.right) := by
        rw [hLr', mem_erase_iff_of_ne hxz, mem_erase_iff_of_ne hyz]
      simp only [utreeEdges, edgeDist_cons, edgeDist_append] at key ⊢
      simp only [hroot', ← hroot] at key
      rw [add_zero]
      linarith

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
