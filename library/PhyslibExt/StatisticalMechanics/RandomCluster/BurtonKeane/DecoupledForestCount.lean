/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.CanonForestCount

/-!
# Counts against the boundary of the next box

Forests whose leaves lie on the boundary of the next box bound the trifurcation count by that
boundary; canonical trifurcations always give such a forest.

## i. Overview

The conditions `dfc_BoxOpenForestSucc`, `dfc_ArmForestReachingSucc` and `dfc_SpanForestArmsSucc` are
the box open forest, arm forest reaching and spanning-forest arms with leaves on the boundary of the
box of radius `n + 1`. Each gives the next, and the box open forest bounds `Tcount d ω n` by
`boxSV_boundaryCard d (n + 1)`. When every trifurcation of the box is an encounter point
(`IsEncounterPoint`), arm forest reaching holds. The versions restricted to encounter points hold
for every configuration, so `ctc2_canonTcount d ω n ≤ boxSV_boundaryCard d (n + 1)` with no
hypothesis (`dfc_canonTcount_le_boundary_succ`).

## ii. Key results

- `dfc_Tcount_le_boundary_succ_of_canonical` : the count when all trifurcations are
  encounter points.
- `dfc_canonTcount_le_boundary_succ` : the count of encounter points against the next
  boundary, unconditional.

## iii. Table of contents

- A. Forests for the next box
- B. Forests for encounter points

## iv. References

- R. M. Burton and M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989),
  501–505.
-/

@[expose] public section

namespace StatMech.Percolation

open Set SimpleGraph Finset
open StatMech.Lattice StatMech.ConfigSpace
open MathlibExt.Probability.Percolation.BurtonKeaneWanted (IsEncounterPoint)

variable {d : ℕ}

/-! ## A. Forests for the next box -/

/-- Box open forest with leaves on the boundary of the box of radius `n + 1`: a forest on a finite
nonempty set of sites whose edges are open and with no isolated vertex, containing each trifurcation
`x` of the box of radius `n` together with three other vertices in the tree of `x` that are pairwise
disconnected in `ω` once `x` is removed. -/
def dfc_BoxOpenForestSucc (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) : Prop :=
  ∃ (Vset : Finset (Site d)) (_ : Nonempty (↑Vset : Type)) (F : SimpleGraph (↑Vset : Type))
    (_ : DecidableRel F.Adj) (vx : Site d → (↑Vset : Type)) (b : Site d → Fin 3 → (↑Vset : Type)),
    (∀ u v, F.Adj u v → (openSubgraph d ω).Adj (u : Site d) (v : Site d)) ∧
    F.IsAcyclic ∧
    (∀ v : (↑Vset : Type), 1 ≤ F.degree v) ∧
    (∀ x, x ∈ box d n → IsTrifurcation d ω x →
      ((vx x : Site d) = x ∧
       (∀ i, F.Reachable (vx x) (b x i) ∧ b x i ≠ vx x) ∧
       (¬ Connected d (removeSite x ω) (b x 0 : Site d) (b x 1 : Site d) ∧
        ¬ Connected d (removeSite x ω) (b x 0 : Site d) (b x 2 : Site d) ∧
        ¬ Connected d (removeSite x ω) (b x 1 : Site d) (b x 2 : Site d)))) ∧
    (∀ v : (↑Vset : Type), F.degree v = 1 → (v : Site d) ∈ vertexBoundary d (n + 1))

/-- In a nonempty finite forest of sites without isolated vertices, any set of branch sites
is bounded in size by a box boundary containing all the leaves. -/
private lemma dfc_card_le_boundary_of_branch_vertices (r : ℕ) {Vset : Finset (Site d)}
    [hVne : Nonempty ↥Vset] (F : SimpleGraph ↥Vset) [hdec : DecidableRel F.Adj]
    (hacyc : F.IsAcyclic) (hmin : ∀ v, 1 ≤ F.degree v)
    (hleaf : ∀ v, F.degree v = 1 → (v : Site d) ∈ vertexBoundary d r)
    (s : Finset (Site d)) (vx : Site d → ↥Vset)
    (hbranch : ∀ x ∈ s, (vx x : Site d) = x ∧ 3 ≤ F.degree (vx x)) :
    s.card ≤ boxSV_boundaryCard d r := by
  have hleft : Set.LeftInvOn Subtype.val vx s := fun x hx => (hbranch x hx).1
  calc
    s.card ≤ (univ.filter (fun v => 3 ≤ F.degree v)).card :=
      Finset.card_le_card_of_injOn vx
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbranch x hx).2⟩) hleft.injOn
    _ ≤ (univ.filter (fun v => F.degree v = 1)).card :=
      flc2_forest_internal_le_leaves F hacyc hmin
    _ ≤ boxSV_boundaryCard d r :=
      flc2_leaf_card_le_boundary F r Subtype.val hleaf Subtype.val_injective.injOn

open Classical in
lemma dfc_Tcount_le_boundary_succ_of_boxOpenForestSucc (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (h : dfc_BoxOpenForestSucc ω n) :
    Tcount d ω n ≤ boxSV_boundaryCard d (n + 1) := by
  classical
  obtain ⟨Vset, hVne, F, _, vx, b, hπ, hacyc, hmin, htriData, hleaf⟩ := h
  rw [← tfc_trifFinset_card]
  refine dfc_card_le_boundary_of_branch_vertices (n + 1) F hacyc hmin hleaf _ vx ?_
  intro x hx
  rw [tfc_mem_trifFinset] at hx
  obtain ⟨hvx, hreach, hcut⟩ := htriData x hx.1 hx.2
  exact ⟨hvx, bst_deg_ge_three_of_boxOpenForest hπ hvx hreach hcut⟩

/-- Arm forest reaching (`sfa_ArmForestReaching`) for the trifurcations of the box of radius `n`,
with the boundary set `B` on the boundary of the box of radius `n + 1`. -/
def dfc_ArmForestReachingSucc (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) : Prop :=
  ∃ (Vall : Finset (Site d)) (T : SimpleGraph (Site d)) (_ : DecidableRel T.Adj)
    (B : Set (Site d)) (c : Site d → Fin 3 → Site d) (zr : Site d → Fin 3 → Site d),
    T.IsAcyclic ∧
    (∀ u v, T.Adj u v → (openSubgraph d ω).Adj u v) ∧
    (∀ u v, T.Adj u v → u ∈ Vall) ∧
    (B ⊆ vertexBoundary d (n + 1)) ∧
    (∃ v, spc_OnBPath T B v) ∧
    (∀ x, x ∈ box d n → IsTrifurcation d ω x →
      (∀ i, T.Adj x (c x i)) ∧
      (¬ Connected d (removeSite x ω) (c x 0) (c x 1) ∧
       ¬ Connected d (removeSite x ω) (c x 0) (c x 2) ∧
       ¬ Connected d (removeSite x ω) (c x 1) (c x 2)) ∧
      (∀ i, zr x i ∈ B ∧ ∃ w : T.Walk (c x i) (zr x i), x ∉ w.support))

/-- Spanning-forest arms (`spc_SpanForestArms`) for the trifurcations of the box of radius `n`, with
the boundary set `B` on the boundary of the box of radius `n + 1`. -/
def dfc_SpanForestArmsSucc (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) : Prop :=
  ∃ (Vall : Finset (Site d)) (T : SimpleGraph (Site d)) (_ : DecidableRel T.Adj)
    (B : Set (Site d)) (m : Site d → Fin 3 → Site d),
    T.IsAcyclic ∧
    (∀ u v, T.Adj u v → (openSubgraph d ω).Adj u v) ∧
    (∀ u v, T.Adj u v → u ∈ Vall) ∧
    (B ⊆ vertexBoundary d (n + 1)) ∧
    (∃ v, spc_OnBPath T B v) ∧
    (∀ x, x ∈ box d n → IsTrifurcation d ω x →
      spc_OnBPath T B x ∧
      ((m x 0 ≠ m x 1 ∧ m x 0 ≠ m x 2 ∧ m x 1 ≠ m x 2) ∧
       (∀ i, T.Adj x (m x i) ∧ spc_OnBPath T B (m x i)) ∧
       (¬ Connected d (removeSite x ω) (m x 0) (m x 1) ∧
        ¬ Connected d (removeSite x ω) (m x 0) (m x 2) ∧
        ¬ Connected d (removeSite x ω) (m x 1) (m x 2))))

/-- Three open arms at `x` in a graph `T` of open edges, pairwise disconnected once `x` is removed
and each reaching `B` by a walk avoiding `x`, are distinct, and `x` and the arms all lie on
`B`-paths of `T`. -/
private lemma dfc_spanArms_of_reachingArms (ω : ConfigSpace (Sym2 (Site d)))
    {T : SimpleGraph (Site d)} (hTopen : ∀ u v, T.Adj u v → (openSubgraph d ω).Adj u v)
    (B : Set (Site d)) {x : Site d} {c zr : Fin 3 → Site d} (hadj : ∀ i, T.Adj x (c i))
    (hcut : ¬ Connected d (removeSite x ω) (c 0) (c 1) ∧
      ¬ Connected d (removeSite x ω) (c 0) (c 2) ∧
      ¬ Connected d (removeSite x ω) (c 1) (c 2))
    (hreach : ∀ i, zr i ∈ B ∧ ∃ w : T.Walk (c i) (zr i), x ∉ w.support) :
    spc_OnBPath T B x ∧
      ((c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 1 ≠ c 2) ∧
       (∀ i, T.Adj x (c i) ∧ spc_OnBPath T B (c i)) ∧
       (¬ Connected d (removeSite x ω) (c 0) (c 1) ∧
        ¬ Connected d (removeSite x ω) (c 0) (c 2) ∧
        ¬ Connected d (removeSite x ω) (c 1) (c 2))) := by
  obtain ⟨hcut01, hcut02, hcut12⟩ := hcut
  have hne01 : c 0 ≠ c 1 := fun h => hcut01 (h ▸ connected_refl _ _)
  have hne02 : c 0 ≠ c 2 := fun h => hcut02 (h ▸ connected_refl _ _)
  have hne12 : c 1 ≠ c 2 := fun h => hcut12 (h ▸ connected_refl _ _)
  obtain ⟨hz0, w0, hw0x⟩ := hreach 0
  obtain ⟨hz1, w1, hw1x⟩ := hreach 1
  obtain ⟨hz2, w2, hw2x⟩ := hreach 2
  obtain ⟨hxsurv, hc0surv, hc1surv⟩ :=
    sfa_onBPath_of_arms ω T hTopen B (hadj 0) (hadj 1) w0 hw0x hz0 w1 hw1x hz1 hcut01
  obtain ⟨_, _, hc2surv⟩ :=
    sfa_onBPath_of_arms ω T hTopen B (hadj 0) (hadj 2) w0 hw0x hz0 w2 hw2x hz2 hcut02
  refine ⟨hxsurv, ⟨hne01, hne02, hne12⟩, ?_, hcut01, hcut02, hcut12⟩
  intro i
  refine ⟨hadj i, ?_⟩
  fin_cases i
  · exact hc0surv
  · exact hc1surv
  · exact hc2surv

lemma dfc_spanForestArmsSucc_of_armForestReaching (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (h : dfc_ArmForestReachingSucc ω n) : dfc_SpanForestArmsSucc ω n := by
  classical
  obtain ⟨Vall, T, hTdec, B, c, zr, hTac, hTopen, hTsupp, hBbd, hRne, hData⟩ := h
  refine ⟨Vall, T, hTdec, B, c, hTac, hTopen, hTsupp, hBbd, hRne, ?_⟩
  intro x hxbox htri
  obtain ⟨hadj, hcut, hreach⟩ := hData x hxbox htri
  exact dfc_spanArms_of_reachingArms ω hTopen B hadj hcut hreach

/-- Spanning-forest arms give a box open forest with leaves on the boundary of the box of radius
`n + 1`, for the sites of the box of radius `n` satisfying any guard `P`. -/
private lemma dfc_boxOpenForest_of_spanForestArms_guard (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (P : Site d → Prop)
    (h : ∃ (Vall : Finset (Site d)) (T : SimpleGraph (Site d)) (_ : DecidableRel T.Adj)
      (B : Set (Site d)) (m : Site d → Fin 3 → Site d),
      T.IsAcyclic ∧
      (∀ u v, T.Adj u v → (openSubgraph d ω).Adj u v) ∧
      (∀ u v, T.Adj u v → u ∈ Vall) ∧
      (B ⊆ vertexBoundary d (n + 1)) ∧
      (∃ v, spc_OnBPath T B v) ∧
      (∀ x, x ∈ box d n → P x →
        spc_OnBPath T B x ∧
        ((m x 0 ≠ m x 1 ∧ m x 0 ≠ m x 2 ∧ m x 1 ≠ m x 2) ∧
         (∀ i, T.Adj x (m x i) ∧ spc_OnBPath T B (m x i)) ∧
         (¬ Connected d (removeSite x ω) (m x 0) (m x 1) ∧
          ¬ Connected d (removeSite x ω) (m x 0) (m x 2) ∧
          ¬ Connected d (removeSite x ω) (m x 1) (m x 2))))) :
    ∃ (Vset : Finset (Site d)) (_ : Nonempty (↑Vset : Type)) (F : SimpleGraph (↑Vset : Type))
      (_ : DecidableRel F.Adj) (vx : Site d → (↑Vset : Type)) (b : Site d → Fin 3 → (↑Vset : Type)),
      (∀ u v, F.Adj u v → (openSubgraph d ω).Adj (u : Site d) (v : Site d)) ∧
      F.IsAcyclic ∧
      (∀ v : (↑Vset : Type), 1 ≤ F.degree v) ∧
      (∀ x, x ∈ box d n → P x →
        ((vx x : Site d) = x ∧
         (∀ i, F.Reachable (vx x) (b x i) ∧ b x i ≠ vx x) ∧
         (¬ Connected d (removeSite x ω) (b x 0 : Site d) (b x 1 : Site d) ∧
          ¬ Connected d (removeSite x ω) (b x 0 : Site d) (b x 2 : Site d) ∧
          ¬ Connected d (removeSite x ω) (b x 1 : Site d) (b x 2 : Site d)))) ∧
      (∀ v : (↑Vset : Type), F.degree v = 1 → (v : Site d) ∈ vertexBoundary d (n + 1)) := by
  classical
  obtain ⟨Vall, T, hTdec, B, m, hTac, hTopen, hTsupp, hBbd, hRne, hData⟩ := h
  have hRfin : {v | spc_OnBPath T B v}.Finite := by
    apply Set.Finite.subset (Vall.finite_toSet)
    intro v hv
    obtain ⟨w, hadj, _⟩ := spc_survivor_has_neighbor T B v hv
    exact hTsupp v w hadj
  set Vset : Finset (Site d) := hRfin.toFinset with hVset
  have hmemVset : ∀ v, v ∈ Vset ↔ spc_OnBPath T B v := by
    intro v; rw [hVset, Set.Finite.mem_toFinset]; rfl
  have hVne : Nonempty (↥Vset) := by
    obtain ⟨v, hv⟩ := hRne; exact ⟨⟨v, (hmemVset v).mpr hv⟩⟩
  set F₀ : SimpleGraph (↥Vset) := T.comap (fun (u : ↥Vset) => (u : Site d)) with hF₀
  have hF₀dec : DecidableRel F₀.Adj := fun a b => by rw [hF₀, comap_adj]; infer_instance
  have hF₀adj : ∀ u v : ↥Vset, F₀.Adj u v ↔ T.Adj (u : Site d) (v : Site d) := by
    intro u v; rw [hF₀, comap_adj]
  have hF₀ac : F₀.IsAcyclic :=
    hTac.comap ⟨(fun (u : ↥Vset) => (u : Site d)), fun {a b} h => h⟩ (fun a b h => Subtype.ext h)
  have hlift : ∀ v, spc_OnBPath T B v → v ∈ Vset := fun v hv => (hmemVset v).mpr hv
  let dflt : ↥Vset := hVne.some
  set vx : Site d → ↥Vset := fun x =>
    if hx : spc_OnBPath T B x then ⟨x, hlift x hx⟩ else dflt with hvxdef
  set bb : Site d → Fin 3 → ↥Vset := fun x i =>
    if hx : spc_OnBPath T B (m x i) then ⟨m x i, hlift _ hx⟩ else dflt with hbbdef
  refine ⟨Vset, hVne, F₀, hF₀dec, vx, bb, ?_, hF₀ac, ?_, ?_, ?_⟩
  · intro u v huv
    rw [hF₀adj] at huv; exact hTopen _ _ huv
  · intro v
    have hvR : spc_OnBPath T B (v : Site d) := (hmemVset (v : Site d)).mp v.2
    obtain ⟨w, hadjw, hwR⟩ := spc_survivor_has_neighbor T B (v : Site d) hvR
    exact spc_deg_ge_one F₀ v ⟨w, hlift w hwR⟩ (by rw [hF₀adj]; exact hadjw)
  · intro x hxbox htri
    obtain ⟨hxR, hmne, hmadj, hmsep⟩ := hData x hxbox htri
    have hvxval : (vx x : Site d) = x := by simp only [hvxdef, dite_eq_left hxR]
    refine ⟨hvxval, ?_, ?_⟩
    · intro i
      have hmi := hmadj i
      have hbbval : (bb x i : Site d) = m x i := by simp only [hbbdef, dite_eq_left hmi.2]
      refine ⟨?_, ?_⟩
      · refine Adj.reachable ?_
        rw [hF₀adj, hvxval, hbbval]; exact hmi.1
      · intro hh
        have hval : (bb x i : Site d) = (vx x : Site d) :=
          congrArg (fun (u : ↥Vset) => (u : Site d)) hh
        rw [hbbval, hvxval] at hval
        exact (T.ne_of_adj hmi.1) hval.symm
    · have h0 : (bb x 0 : Site d) = m x 0 := by simp only [hbbdef, dite_eq_left (hmadj 0).2]
      have h1 : (bb x 1 : Site d) = m x 1 := by simp only [hbbdef, dite_eq_left (hmadj 1).2]
      have h2 : (bb x 2 : Site d) = m x 2 := by simp only [hbbdef, dite_eq_left (hmadj 2).2]
      rw [h0, h1, h2]; exact hmsep
  · intro v hv
    have hvR : spc_OnBPath T B (v : Site d) := (hmemVset (v : Site d)).mp v.2
    by_cases hvB : (v : Site d) ∈ B
    · exact hBbd hvB
    · exfalso
      obtain ⟨w₁, w₂, hw12, ha1, ha2, hr1, hr2⟩ :=
        spc_interior_two_neighbors T B (v : Site d) hvR hvB
      have hdeg2 : 2 ≤ F₀.degree v :=
        spc_deg_ge_two F₀ v ⟨w₁, hlift w₁ hr1⟩ ⟨w₂, hlift w₂ hr2⟩
          (fun hh => hw12 (Subtype.ext_iff.mp hh))
          (by rw [hF₀adj]; exact ha1) (by rw [hF₀adj]; exact ha2)
      omega

open Classical in
lemma dfc_boxOpenForestSucc_of_spanForestArms (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (h : dfc_SpanForestArmsSucc ω n) : dfc_BoxOpenForestSucc ω n := by
  classical
  exact dfc_boxOpenForest_of_spanForestArms_guard ω n (IsTrifurcation d ω) h

/-- If the sites satisfying `P` in the box of radius `n ≥ 1` form a nonempty set of encounter
points, they have an arm forest reaching the boundary of the next box. -/
private lemma dfc_armForestReachingSucc_of_encounters (ω : ConfigSpace (Sym2 (Site d)))
    (n : ℕ) (hn : 1 ≤ n) (P : Site d → Prop)
    (hcanon : ∀ x, x ∈ box d n → P x → IsEncounterPoint d ω x)
    (hexists : ∃ x, x ∈ box d n ∧ P x) :
    ∃ (Vall : Finset (Site d)) (T : SimpleGraph (Site d)) (_ : DecidableRel T.Adj)
      (B : Set (Site d)) (c zr : Site d → Fin 3 → Site d),
      T.IsAcyclic ∧
      (∀ u v, T.Adj u v → (openSubgraph d ω).Adj u v) ∧
      (∀ u v, T.Adj u v → u ∈ Vall) ∧
      (B ⊆ vertexBoundary d (n + 1)) ∧
      (∃ v, spc_OnBPath T B v) ∧
      (∀ x, x ∈ box d n → P x →
        (∀ i, T.Adj x (c x i)) ∧
        (¬ Connected d (removeSite x ω) (c x 0) (c x 1) ∧
         ¬ Connected d (removeSite x ω) (c x 0) (c x 2) ∧
         ¬ Connected d (removeSite x ω) (c x 1) (c x 2)) ∧
        (∀ i, zr x i ∈ B ∧ ∃ w : T.Walk (c x i) (zr x i), x ∉ w.support)) := by
  classical
  have hdata : ∀ x, x ∈ box d n → P x →
      ∃ (c zr : Fin 3 → Site d),
        (∀ i, (cfc_T ω (n + 1)).Adj x (c i)) ∧
        (¬ Connected d (removeSite x ω) (c 0) (c 1) ∧
         ¬ Connected d (removeSite x ω) (c 0) (c 2) ∧
         ¬ Connected d (removeSite x ω) (c 1) (c 2)) ∧
        (∀ i, zr i ∈ vertexBoundary d (n + 1) ∧
          ∃ w : (cfc_T ω (n + 1)).Walk (c i) (zr i), x ∉ w.support) := by
    intro x hxbox hx
    obtain ⟨a₁, a₂, a₃, _, hadj, hinf, hsep⟩ := hcanon x hxbox hx
    let a := ![a₁, a₂, a₃]
    have ha : ∀ i, (openSubgraph d ω).Adj x (a i) := by
      intro i; fin_cases i
      · exact hadj.1
      · exact hadj.2.1
      · exact hadj.2.2
    refine cfc_trif_data ω (n + 1) (hn.trans (Nat.le_succ n)) (box_subset_succ d n hxbox)
      a ha (fun i => (ha i).ne.symm) (fun i => ctc2_arm_in_box_succ hxbox (ha i)) hsep ?_
    intro i; fin_cases i
    · exact hinf.1
    · exact hinf.2.1
    · exact hinf.2.2
  choose! c zr harms using hdata
  obtain ⟨x, hxbox, hx⟩ := hexists
  obtain ⟨hadj, hcut, hreach⟩ := harms x hxbox hx
  have hpath := dfc_spanArms_of_reachingArms ω (cfc_T_open ω (n + 1))
    (vertexBoundary d (n + 1)) hadj hcut hreach
  refine ⟨boxFinsetBK d (n + 2), cfc_T ω (n + 1), Classical.decRel _, vertexBoundary d (n + 1),
    c, zr, cfc_T_acyclic ω (n + 1), cfc_T_open ω (n + 1), ?_, le_refl _, ⟨x, hpath.1⟩, harms⟩
  intro u v huv
  rw [boxFinsetBK, Set.Finite.mem_toFinset]
  exact cfc_T_support ω (n + 1) u v huv

lemma dfc_armForestReachingSucc_of_canonical (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) (hn : 1 ≤ n)
    (hcanon : ∀ x, x ∈ box d n → IsTrifurcation d ω x → IsEncounterPoint d ω x)
    (hexists : ∃ x, x ∈ box d n ∧ IsTrifurcation d ω x) :
    dfc_ArmForestReachingSucc ω n := by
  exact dfc_armForestReachingSucc_of_encounters ω n hn (IsTrifurcation d ω) hcanon hexists

lemma dfc_Tcount_le_boundary_succ_of_canonical (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (hn : 1 ≤ n)
    (hcanon : ∀ x, x ∈ box d n → IsTrifurcation d ω x → IsEncounterPoint d ω x) :
    Tcount d ω n ≤ boxSV_boundaryCard d (n + 1) := by
  classical
  by_cases hexists : ∃ x, x ∈ box d n ∧ IsTrifurcation d ω x
  · exact dfc_Tcount_le_boundary_succ_of_boxOpenForestSucc ω n
      (dfc_boxOpenForestSucc_of_spanForestArms ω n
        (dfc_spanForestArmsSucc_of_armForestReaching ω n
          (dfc_armForestReachingSucc_of_canonical ω n hn hcanon hexists)))
  · have h0 : Tcount d ω n = 0 := by
      unfold Tcount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      rw [boxFinsetBK, Set.Finite.mem_toFinset] at hx
      exact fun htri => hexists ⟨x, hx, htri⟩
    rw [h0]; exact Nat.zero_le _

/-! ## B. Forests for encounter points -/

/-- The box open forest for the next box, restricted to encounter points. -/
def dfc_CanonBoxOpenForestSucc (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) : Prop :=
  ∃ (Vset : Finset (Site d)) (_ : Nonempty (↑Vset : Type)) (F : SimpleGraph (↑Vset : Type))
    (_ : DecidableRel F.Adj) (vx : Site d → (↑Vset : Type)) (b : Site d → Fin 3 → (↑Vset : Type)),
    (∀ u v, F.Adj u v → (openSubgraph d ω).Adj (u : Site d) (v : Site d)) ∧
    F.IsAcyclic ∧
    (∀ v : (↑Vset : Type), 1 ≤ F.degree v) ∧
    (∀ x, x ∈ box d n → IsEncounterPoint d ω x →
      ((vx x : Site d) = x ∧
       (∀ i, F.Reachable (vx x) (b x i) ∧ b x i ≠ vx x) ∧
       (¬ Connected d (removeSite x ω) (b x 0 : Site d) (b x 1 : Site d) ∧
        ¬ Connected d (removeSite x ω) (b x 0 : Site d) (b x 2 : Site d) ∧
        ¬ Connected d (removeSite x ω) (b x 1 : Site d) (b x 2 : Site d)))) ∧
    (∀ v : (↑Vset : Type), F.degree v = 1 → (v : Site d) ∈ vertexBoundary d (n + 1))

open Classical in
lemma dfc_canonTcount_le_boundary_succ_of_canonBoxOpenForestSucc
    (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) (h : dfc_CanonBoxOpenForestSucc ω n) :
    ctc2_canonTcount d ω n ≤ boxSV_boundaryCard d (n + 1) := by
  classical
  obtain ⟨Vset, hVne, F, _, vx, b, hπ, hacyc, hmin, htriData, hleaf⟩ := h
  unfold ctc2_canonTcount
  refine dfc_card_le_boundary_of_branch_vertices (n + 1) F hacyc hmin hleaf _ vx ?_
  intro x hx
  rw [Finset.mem_filter, boxFinsetBK, Set.Finite.mem_toFinset] at hx
  obtain ⟨hvx, hreach, hcut⟩ := htriData x hx.1 hx.2
  exact ⟨hvx, bst_deg_ge_three_of_boxOpenForest hπ hvx hreach hcut⟩

/-- Arm forest reaching for the next box, restricted to encounter points. -/
def dfc_CanonArmForestReachingSucc (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) : Prop :=
  ∃ (Vall : Finset (Site d)) (T : SimpleGraph (Site d)) (_ : DecidableRel T.Adj)
    (B : Set (Site d)) (c : Site d → Fin 3 → Site d) (zr : Site d → Fin 3 → Site d),
    T.IsAcyclic ∧
    (∀ u v, T.Adj u v → (openSubgraph d ω).Adj u v) ∧
    (∀ u v, T.Adj u v → u ∈ Vall) ∧
    (B ⊆ vertexBoundary d (n + 1)) ∧
    (∃ v, spc_OnBPath T B v) ∧
    (∀ x, x ∈ box d n → IsEncounterPoint d ω x →
      (∀ i, T.Adj x (c x i)) ∧
      (¬ Connected d (removeSite x ω) (c x 0) (c x 1) ∧
       ¬ Connected d (removeSite x ω) (c x 0) (c x 2) ∧
       ¬ Connected d (removeSite x ω) (c x 1) (c x 2)) ∧
      (∀ i, zr x i ∈ B ∧ ∃ w : T.Walk (c x i) (zr x i), x ∉ w.support))

/-- Spanning-forest arms for the next box, restricted to encounter points. -/
def dfc_CanonSpanForestArmsSucc (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) : Prop :=
  ∃ (Vall : Finset (Site d)) (T : SimpleGraph (Site d)) (_ : DecidableRel T.Adj)
    (B : Set (Site d)) (m : Site d → Fin 3 → Site d),
    T.IsAcyclic ∧
    (∀ u v, T.Adj u v → (openSubgraph d ω).Adj u v) ∧
    (∀ u v, T.Adj u v → u ∈ Vall) ∧
    (B ⊆ vertexBoundary d (n + 1)) ∧
    (∃ v, spc_OnBPath T B v) ∧
    (∀ x, x ∈ box d n → IsEncounterPoint d ω x →
      spc_OnBPath T B x ∧
      ((m x 0 ≠ m x 1 ∧ m x 0 ≠ m x 2 ∧ m x 1 ≠ m x 2) ∧
       (∀ i, T.Adj x (m x i) ∧ spc_OnBPath T B (m x i)) ∧
       (¬ Connected d (removeSite x ω) (m x 0) (m x 1) ∧
        ¬ Connected d (removeSite x ω) (m x 0) (m x 2) ∧
        ¬ Connected d (removeSite x ω) (m x 1) (m x 2))))

lemma dfc_canonSpanForestArmsSucc_of_armForestReaching (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (h : dfc_CanonArmForestReachingSucc ω n) : dfc_CanonSpanForestArmsSucc ω n := by
  classical
  obtain ⟨Vall, T, hTdec, B, c, zr, hTac, hTopen, hTsupp, hBbd, hRne, hData⟩ := h
  refine ⟨Vall, T, hTdec, B, c, hTac, hTopen, hTsupp, hBbd, hRne, ?_⟩
  intro x hxbox htri
  obtain ⟨hadj, hcut, hreach⟩ := hData x hxbox htri
  exact dfc_spanArms_of_reachingArms ω hTopen B hadj hcut hreach

open Classical in
lemma dfc_canonBoxOpenForestSucc_of_spanForestArms (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ)
    (h : dfc_CanonSpanForestArmsSucc ω n) : dfc_CanonBoxOpenForestSucc ω n := by
  classical
  exact dfc_boxOpenForest_of_spanForestArms_guard ω n (IsEncounterPoint d ω) h

lemma dfc_canonArmForestReachingSucc (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) (hn : 1 ≤ n)
    (hexists : ∃ x, x ∈ box d n ∧ IsEncounterPoint d ω x) :
    dfc_CanonArmForestReachingSucc ω n := by
  exact dfc_armForestReachingSucc_of_encounters ω n hn (IsEncounterPoint d ω)
    (fun _ _ hx => hx) hexists

lemma dfc_canonTcount_le_boundary_succ (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) (hn : 1 ≤ n) :
    ctc2_canonTcount d ω n ≤ boxSV_boundaryCard d (n + 1) := by
  classical
  by_cases hexists : ∃ x, x ∈ box d n ∧ IsEncounterPoint d ω x
  · exact dfc_canonTcount_le_boundary_succ_of_canonBoxOpenForestSucc ω n
      (dfc_canonBoxOpenForestSucc_of_spanForestArms ω n
        (dfc_canonSpanForestArmsSucc_of_armForestReaching ω n
          (dfc_canonArmForestReachingSucc ω n hn hexists)))
  · have h0 : ctc2_canonTcount d ω n = 0 := by
      unfold ctc2_canonTcount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      rw [boxFinsetBK, Set.Finite.mem_toFinset] at hx
      exact fun htri => hexists ⟨x, hx, htri⟩
    rw [h0]; exact Nat.zero_le _

end StatMech.Percolation
