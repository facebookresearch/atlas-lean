/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.CaseTwoBattery
public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.PolynomialRegime
public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Moments

/-!
# Trees with matching distances

Two trees whose leaf distances all agree have the same sides, by the four-point condition. With
no red vertex, no `ℓ`-vertex is pruned, so the green-pruned tree at the root keeps every leaf and
all leaf distances match.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

/- The distance between two leaves along addresses is the side distance. -/
theorem edgeDist_eq_edist {T : UTree X} (hnd : T.labels.Nodup) {x y : X} (hx : x ∈ T.labels)
    (hy : y ∈ T.labels) (hxy : x ≠ y) :
    edgeDist (utreeEdges T) x y = edist T (uaddr T x) (uaddr T y) := by
  classical
  have hA : ({x, y} : Finset X) ⊆ labelSet T := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact mem_labelSet.mpr hx
    · rw [Finset.mem_singleton.mp hz]; exact mem_labelSet.mpr hy
  have hev : Even ({x, y} : Finset X).card := by rw [Finset.card_pair hxy]; exact even_two
  have h1 := oddW_utreeEdges_eq hnd hA hev
  have odd_iff : ∀ s : Finset X, (Odd (({x, y} : Finset X) ∩ s).card ↔ ¬(x ∈ s ↔ y ∈ s)) := by
    intro s
    by_cases h1 : x ∈ s <;> by_cases h2 : y ∈ s
    · rw [Finset.inter_eq_left.mpr (by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
        · exact h1
        · rw [Finset.mem_singleton.mp hz]; exact h2), Finset.card_pair hxy]
      simp [h1, h2]
    · have : ({x, y} : Finset X) ∩ s = {x} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hz⟩
          · rfl
          · exact absurd hz h2
        · rintro rfl; exact ⟨Or.inl rfl, h1⟩
      rw [this]; simp [h1, h2]
    · have : ({x, y} : Finset X) ∩ s = {y} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hz⟩
          · exact absurd hz h1
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, h2⟩
      rw [this]; simp [h1, h2]
    · have : ({x, y} : Finset X) ∩ s = ∅ := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> assumption
      rw [this]; simp [h1, h2]
  have L : oddW (utreeEdges T) {x, y} = edgeDist (utreeEdges T) x y := by
    unfold oddW edgeDist
    congr 1
    refine List.map_congr_left fun e _ => ?_
    by_cases h : x ∈ e.1 ↔ y ∈ e.1
    · rw [ite_eq_right (fun k => (odd_iff e.1).mp k h), ite_eq_left h]
    · rw [ite_eq_left ((odd_iff e.1).mpr h), ite_eq_right h]
  have hx0 : uaddr T x ≠ [] := ne_nil_of_usub (usub_uaddr hx)
  have hy0 : uaddr T y ≠ [] := ne_nil_of_usub (usub_uaddr hy)
  have R : ((uaddrs T).map fun e => if Odd (({x, y} : Finset X) ∩ ubelow T e).card
      then uw T e else 0).sum = edist T (uaddr T x) (uaddr T y) := by
    have hcongr : ((uaddrs T).map fun e => if Odd (({x, y} : Finset X) ∩ ubelow T e).card
        then uw T e else 0) = (uaddrs T).map fun e =>
          if e ∈ pathE (uaddr T x) (uaddr T y) then uw T e else 0 := by
      refine List.map_congr_left fun e he => ?_
      obtain ⟨he0, he1, -⟩ := (mem_uaddrs_iff T e).mp he
      have k : Odd (({x, y} : Finset X) ∩ ubelow T e).card ↔
          e ∈ pathE (uaddr T x) (uaddr T y) := by
        rw [odd_iff, mem_ubelow_iff hnd hx he0, mem_ubelow_iff hnd hy he0,
          ← mem_ancE_iff_prefix he0 he1 hx0, ← mem_ancE_iff_prefix he0 he1 hy0]
        unfold pathE
        rw [Finset.mem_symmDiff]
        tauto
      by_cases k' : e ∈ pathE (uaddr T x) (uaddr T y)
      · rw [ite_eq_left (k.mpr k'), ite_eq_left k']
      · rw [ite_eq_right (fun h => k' (k.mp h)), ite_eq_right k']
    rw [hcongr, ← List.sum_toFinset _ (uaddrs_nodup T), ← Finset.sum_filter]
    unfold edist
    congr 1
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
    intro he
    have hmem : ∀ {u : List Bool} {t : RTree X}, usub T u = some t → e ∈ ancE u → e ∈ uaddrs T :=
      fun hu h => by
        obtain ⟨hp, h0, h1⟩ := (mem_ancE_iff (ne_nil_of_usub hu)).mp h
        exact (mem_uaddrs_iff T e).mpr ⟨h0, h1, usub_isSome_of_prefix hp h0 (by rw [hu]; rfl)⟩
    rcases Finset.mem_symmDiff.mp he with ⟨h, -⟩ | ⟨h, -⟩
    · exact hmem (usub_uaddr hx) h
    · exact hmem (usub_uaddr hy) h
  rw [← L, h1, R]

/-- **Trees with the same leaf distances have the same sides.** Two unrooted trees with distinct
labels, the same label set and positive branch lengths, whose distances between any two labels
agree, have the same sides. The source notes, after its four-point condition (8), that a tree
metric determines its phylogeny; the proof here is derived from the four-point identity.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (§3.1, the remark after (8))][roch2017phase]. -/
theorem sideSet_eq_of_dist {T₀ T₁ : UTree X} (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup)
    (hL : labelSet T₁ = labelSet T₀) (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w)
    (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
    (hd : ∀ x y, x ∈ labelSet T₀ → y ∈ labelSet T₀ →
      edgeDist (utreeEdges T₀) x y = edgeDist (utreeEdges T₁) x y) :
    sideSet T₁ = sideSet T₀ := by
  have hG := cherryGood_of_DU (le_max_right (DU T₀) 0) T₀ hnd₀ (fun w hw => (hpos₀ w hw).le)
    (le_max_left _ _)
  refine sideSet_eq_of_cherryGood hG hnd₀ hnd₁ hL ?_
  intro a b c d ha hb hc hd' hD₀ _ _
  have w₀ : ∀ e ∈ utreeEdges T₀, 0 < e.2 := fun e he =>
    hpos₀ _ (mem_edgeLengths_of_mem_utreeEdges he)
  have w₁ : ∀ e ∈ utreeEdges T₁, 0 < e.2 := fun e he =>
    hpos₁ _ (mem_edgeLengths_of_mem_utreeEdges he)
  obtain ⟨S, hS, hsep⟩ := hD₀
  obtain ⟨e₀, he₀, hS'⟩ := mem_sideSet.mp hS
  have hsep₀ : SepQuartet e₀.1 a b c d := by
    rcases hS' with rfl | rfl
    · exact hsep
    · exact (sepQuartet_sdiff_iff ha hb hc hd').mp hsep
  obtain ⟨hab', hcd', hac'⟩ := hsep
  have hac : a ≠ c := fun h => hac' (by rw [h])
  have had : a ≠ d := fun h => hac' (by rw [h]; exact hcd'.symm)
  have hbc : b ≠ c := fun h => hac' (by rw [hab', h])
  have hbd : b ≠ d := fun h => hac' (by rw [hab', h]; exact hcd'.symm)
  have hL₁ : ∀ {z}, z ∈ labelSet T₀ → z ∈ labelSet T₁ := fun h => hL ▸ h
  by_cases hab₂ : a = b
  · subst hab₂
    exact ⟨{a}, singleton_mem_sideSet hnd₁ (hL₁ ha), Iff.rfl, by simp [hac.symm, had.symm],
      by simp [hac.symm]⟩
  by_cases hcd₂ : c = d
  · subst hcd₂
    exact ⟨{c}, singleton_mem_sideSet hnd₁ (hL₁ hc), by simp [hac, hbc], Iff.rfl, by simp [hac]⟩
  have hm : ∀ {z}, z ∈ labelSet T₀ → z ∈ T₁.labels := fun h => mem_labelSet.mp (hL₁ h)
  obtain ⟨e₁, he₁, hsep₁⟩ := exists_sepQuartet hnd₁ (hm ha) (hm hb) (hm hc) (hm hd') hab₂ hac
    had hbc hbd hcd₂
  have nn : ∀ {E : List (Finset X × ℝ)}, (∀ e ∈ E, 0 < e.2) → ∀ e ∈ E, 0 ≤ e.2 :=
    fun h e he => (h e he).le
  rcases hsep₁ with h | h | h
  · exact ⟨e₁.1, mem_sideSet.mpr ⟨e₁, he₁, Or.inl rfl⟩, h⟩
  · exfalso
    have F0 := fourPoint (utreeEdges T₀) a b c d
    have F1 := fourPoint (utreeEdges T₁) a b c d
    have z0 : sepLen (utreeEdges T₀) a c b d = 0 := sepLen_eq_zero fun e he =>
      not_sepQuartet_of_nestedOrDisjoint hsep₀ (nestedOrDisjoint_utreeEdges hnd₀ e₀ he₀ e he)
    have z1 : sepLen (utreeEdges T₁) a b c d = 0 := sepLen_eq_zero fun e he =>
      not_sepQuartet_of_nestedOrDisjoint h (nestedOrDisjoint_utreeEdges hnd₁ e₁ he₁ e he)
    have p0 := sepLen_ge (nn w₀) he₀ hsep₀
    have p1 := sepLen_ge (nn w₁) he₁ h
    have q0 := w₀ e₀ he₀
    have q1 := w₁ e₁ he₁
    rw [hd a c ha hc, hd b d hb hd', hd a b ha hb, hd c d hc hd'] at F0
    linarith
  · exfalso
    have hsep₀' : SepQuartet e₀.1 a b d c :=
      ⟨hsep₀.1, hsep₀.2.1.symm, fun k => hsep₀.2.2 (k.trans hsep₀.2.1.symm)⟩
    have F0 := fourPoint (utreeEdges T₀) a b d c
    have F1 := fourPoint (utreeEdges T₁) a b d c
    have z0 : sepLen (utreeEdges T₀) a d b c = 0 := sepLen_eq_zero fun e he =>
      not_sepQuartet_of_nestedOrDisjoint hsep₀' (nestedOrDisjoint_utreeEdges hnd₀ e₀ he₀ e he)
    have z1 : sepLen (utreeEdges T₁) a b d c = 0 := sepLen_eq_zero fun e he =>
      not_sepQuartet_of_nestedOrDisjoint h (nestedOrDisjoint_utreeEdges hnd₁ e₁ he₁ e he)
    have p0 := sepLen_ge (nn w₀) he₀ hsep₀'
    have p1 := sepLen_ge (nn w₁) he₁ h
    have q0 := w₀ e₀ he₀
    have q1 := w₁ e₁ he₁
    rw [hd a d ha hd', hd b c hb hc, hd a b ha hb, hd d c hd' hc] at F0
    linarith

section cover

variable (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]

/- **Without red or yellow vertices nothing is pruned.** -/
theorem gp_cover (hℓ : 1 ≤ ℓ) (t : RTree X) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ ℓ) :
    (∃ p, gp ℓ M r t = some p ∧ rtreeLeafset t ⊆ p.labels.toFinset) ∨
      1 ≤ nR ℓ M r t + nY ℓ M r t := by
  classical
  induction t generalizing r with
  | leaf x =>
    left
    exact ⟨.leaf x, by simp [gp], by simp [rtreeLeafset, RTree.leaves, RTreeU.labels,
      RTreeU.leaves]⟩
  | node a l b t ihl ihr =>
    obtain ⟨n1, n2⟩ := nextR_mem hℓ h1 h2
    have cR : nR ℓ M (nextR ℓ r) l + nR ℓ M (nextR ℓ r) t ≤ nR ℓ M r (.node a l b t) := by
      simp only [nR]; omega
    have cY : nY ℓ M (nextR ℓ r) l + nY ℓ M (nextR ℓ r) t ≤ nY ℓ M r (.node a l b t) := by
      simp only [nY]; omega
    rcases ihl n1 n2 with ⟨pl, hpl, hcl⟩ | hl
    · rcases ihr n1 n2 with ⟨pr, hpr, hcr⟩ | hr
      · have hcomb : comb a (gp ℓ M (nextR ℓ r) l) b (gp ℓ M (nextR ℓ r) t) =
            some (.node a pl b pr) := by rw [hpl, hpr]; rfl
        have hcov : rtreeLeafset (.node a l b t) ⊆ (RTreeU.node a pl b pr).labels.toFinset := by
          rw [rtreeLeafset_node, RTreeU.labels_node, List.toFinset_append]
          exact Finset.union_subset_union hcl hcr
        by_cases hr : r = ℓ
        · subst hr
          by_cases hc : 2 ^ r - 1 ≤ cnt (.node a pl b pr) r ∧
              M (RTreeU.node a pl b pr).labels.toFinset
          · left
            refine ⟨_, ?_, hcov⟩
            simp only [gp, ite_true]
            rw [hcomb]
            simp [Option.filter, hc]
          · right
            have : isRed r M r a l b t ∨ isYellow r M r a l b t := by
              by_cases hf : 2 ^ r - 1 ≤ cnt (.node a pl b pr) r
              · left
                exact ⟨rfl, _, hcomb, hf, fun hM => hc ⟨hf, hM⟩⟩
              · right
                refine ⟨rfl, ?_⟩
                rintro ⟨p, hp, hp'⟩
                rw [wb, hcomb] at hp
                cases hp
                exact hf hp'
            rcases this with k | k
            · have : 1 ≤ nR r M r (.node a l b t) := by
                simp only [nR]; rw [ite_eq_left k]; omega
              omega
            · have : 1 ≤ nY r M r (.node a l b t) := by
                simp only [nY]; rw [ite_eq_left k]; omega
              omega
        · left
          refine ⟨_, ?_, hcov⟩
          simp only [gp, hr, ite_false]
          exact hcomb
      · right; omega
    · right; omega

end cover

/- **With no red vertex the trees have the same splits.** -/
theorem splitSet_eq_of_noRed {n : ℕ} (ℓ : ℕ) (M : Finset (Fin n) → Prop) [DecidablePred M]
    (hℓ : 1 ≤ ℓ) {T₀ T₁ : UTree (Fin n)} (h₀ : IsPhylogeny T₀) (h₁ : IsPhylogeny T₁)
    (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hR : (RedSet ℓ M T₀).card = 0) : utreeSplitSet T₁ = utreeSplitSet T₀ := by
  classical
  rw [card_redSet] at hR
  have hY := nY_add_ngTop_le (ℓ := ℓ) (M := M) hℓ hℓ le_rfl (root0 T₀)
  rcases gp_cover ℓ M hℓ (root0 T₀) hℓ le_rfl with ⟨P, hP, hcov⟩ | h
  · have hM := (gp_match (ℓ := ℓ) (M := M) hP).1
    have hall : ∀ x : Fin n, x ∈ P.labels.toFinset := fun x => by
      apply hcov
      unfold root0
      rw [rtreeLeafset_node, Finset.mem_union, mem_rtreeLeafset, mem_rtreeLeafset]
      have := h₀.2 x
      rw [UTree.labels, List.mem_append] at this
      exact this
    have hd : ∀ x y, x ∈ labelSet T₀ → y ∈ labelSet T₀ →
        edgeDist (utreeEdges T₀) x y = edgeDist (utreeEdges T₁) x y := by
      intro x y _ _
      by_cases hxy : x = y
      · subst hxy; rw [edgeDist_self, edgeDist_self]
      · rw [edgeDist_eq_edist h₀.1 (h₀.2 x) (h₀.2 y) hxy,
          edgeDist_eq_edist h₁.1 (h₁.2 x) (h₁.2 y) hxy]
        exact hMM _ hM x (hall x) y (hall y)
    have hL : labelSet T₁ = labelSet T₀ := by
      rw [labelSet_eq_univ h₁, labelSet_eq_univ h₀]
    rw [utreeSplitSet_eq_sideSet h₁, utreeSplitSet_eq_sideSet h₀]
    exact sideSet_eq_of_dist h₀.1 h₁.1 hL hpos₀ hpos₁ hd
  · omega

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
