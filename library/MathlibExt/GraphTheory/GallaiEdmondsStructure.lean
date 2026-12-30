/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matching.GallaiLemma
public import MathlibExt.GraphTheory.TutteDeficiency
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The Gallai–Edmonds structure theorem

Delete the neighbors of the exposable region one at a time. The exchange property for two
missed vertices gives stability of the remaining exposable vertices. In the final graph no
walk can leave the exposable region for a covered component. Counting separately inside those
components gives the structure for every maximum matching, not just a chosen one.
-/

public section

namespace MathlibExt.Combinatorics.Matching.GallaiEdmonds

open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V}

private theorem max_size {M : G.Subgraph} (hm : M.IsMatching)
    (hc : M.edgeSet.ncard = matchingNum G) :
    IsMaximumMatching G M := ⟨hm, fun _ hP ↦ hc ▸ ncard_le_matchingNum hP⟩

-- Keep the vertex type fixed, leaving a deleted vertex isolated. Only this private stability
-- argument uses isolated placeholders; the public component counts use induced subgraphs.
private abbrev up {a : V} (P : (G.deleteIncidenceSet a).Subgraph) : G.Subgraph :=
  P.map (Hom.ofLE (G.deleteIncidenceSet_le _))

omit [Finite V] in
private theorem up_verts {a : V} (P : (G.deleteIncidenceSet a).Subgraph) : (up P).verts = P.verts :=
  Set.image_id _

omit [Finite V] in
private theorem up_count {a : V} (P : (G.deleteIncidenceSet a).Subgraph) :
    (up P).edgeSet.ncard = P.edgeSet.ncard := by
  let f : G.deleteIncidenceSet a →g G := Hom.ofLE (G.deleteIncidenceSet_le _)
  exact (congrArg Set.ncard (Subgraph.edgeSet_map f P)).trans
    (Set.ncard_image_of_injective _ (Sym2.map.injective Function.injective_id))

omit [Finite V] in
private theorem erase_free {a : V} {P : (G.deleteIncidenceSet a).Subgraph} (hp : P.IsMatching) :
    a ∉ P.verts := by
  intro ha; obtain ⟨z, h, _⟩ := hp ha; exact (deleteIncidenceSet_adj.mp (P.adj_sub h)).2.1 rfl

private theorem cut_edge {M : G.Subgraph} (hm : M.IsMatching) {a z : V} (he : M.Adj a z) :
    ∃ R : (G.deleteIncidenceSet a).Subgraph, R.IsMatching ∧ R.verts = M.verts \ {a, z} ∧
      R.edgeSet.ncard + 1 = M.edgeSet.ncard ∧
      ∀ x y, R.Adj x y ↔ M.Adj x y ∧ x ≠ a ∧ y ≠ a := by
  let R : (G.deleteIncidenceSet a).Subgraph := {
    verts := M.verts \ {a, z}
    Adj := fun x y ↦ M.Adj x y ∧ x ≠ a ∧ y ≠ a
    adj_sub := fun h ↦ deleteIncidenceSet_adj.mpr ⟨M.adj_sub h.1, h.2⟩
    edge_vert := by
      intro x y h
      refine ⟨h.1.fst_mem, ?_⟩
      rintro (rfl | eq)
      · exact h.2.1 rfl
      · have yz := hm.eq_of_adj_left (eq ▸ h.1) he.symm
        exact h.2.2 yz
    symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩ }
  have hr : R.IsMatching := by
    rintro x ⟨hx, hs⟩
    obtain ⟨y, h, _⟩ := hm hx
    refine ⟨y, ⟨h, fun e ↦ hs (.inl e), ?_⟩, fun w hw ↦ hm.eq_of_adj_left hw.1 h⟩
    rintro rfl; exact hs (.inr (hm.eq_of_adj_left h.symm he))
  refine ⟨R, hr, rfl, ?_, fun _ _ ↦ Iff.rfl⟩
  have pair : ({a, z} : Set V) ⊆ M.verts :=
    Set.insert_subset he.fst_mem (Set.singleton_subset_iff.mpr he.snd_mem)
  have size := Set.ncard_sdiff_add_ncard_of_subset pair
  rw [Set.ncard_pair (M.adj_sub he).ne, matching_verts_ncard_eq G hm] at size
  have loc := matching_verts_ncard_eq (G.deleteIncidenceSet a) hr
  change (M.verts \ {a, z}).ncard = _ at loc; omega

private theorem drop_at {a : V} (ha : a ∉ gallaiD G) :
    matchingNum (G.deleteIncidenceSet a) + 1 = matchingNum G := by
  obtain ⟨M, hm⟩ := exists_maximum_matching G
  obtain ⟨z, haz, _⟩ := hm.1 (covered_of_notMem_gallaiD G hm ha)
  obtain ⟨R, hr, _, size, _⟩ := cut_edge hm.1 haz
  obtain ⟨Q, hq⟩ := exists_maximum_matching (G.deleteIncidenceSet a)
  have upM := hq.1.map_ofLE (G.deleteIncidenceSet_le _)
  have upsize := up_count Q
  have low := ncard_le_matchingNum hr
  have high := ncard_le_matchingNum (M := up Q) upM
  rw [hm.ncard_eq_matchingNum] at size
  rw [hq.ncard_eq_matchingNum] at upsize
  have ne : (up Q).edgeSet.ncard ≠ matchingNum G := fun eq ↦
    ha ⟨up Q, max_size upM eq, up_verts Q ▸ erase_free hq.1⟩
  omega

private theorem add_free_pair {a x : V} (ha : a ∉ gallaiD G) (e : G.Adj a x)
    {P : (G.deleteIncidenceSet a).Subgraph} (hp : IsMaximumMatching _ P) (hx : x ∉ P.verts) :
    ∃ N : G.Subgraph, IsMaximumMatching G N ∧ N.verts = insert a (insert x P.verts) := by
  let Q := up P
  let F := G.subgraphOfAdj e
  have hQ : Q.IsMatching := hp.1.map_ofLE _
  have hF := Subgraph.IsMatching.subgraphOfAdj e
  have dis : Disjoint F.verts Q.verts := by
    rw [up_verts, subgraphOfAdj_verts, Set.disjoint_left]; rintro _ (rfl | eq)
    · exact erase_free hp.1
    · exact (Set.mem_singleton_iff.mp eq).symm ▸ hx
  let N := F ⊔ Q
  have hm := hF.sup hQ (dis.mono F.support_subset_verts Q.support_subset_verts)
  have vcount := Set.ncard_union_eq dis
  change N.verts.ncard = _ at vcount
  rw [matching_verts_ncard_eq _ hm, subgraphOfAdj_verts, Set.ncard_pair e.ne, up_verts,
    matching_verts_ncard_eq _ hp.1, hp.ncard_eq_matchingNum] at vcount
  change 2 * N.edgeSet.ncard = 2 + 2 * matchingNum (G.deleteIncidenceSet a) at vcount
  have d := drop_at ha
  refine ⟨N, max_size hm (by omega), ?_⟩
  change F.verts ∪ Q.verts = _; rw [subgraphOfAdj_verts, up_verts]; ext; simp [or_assoc]

-- In a matching missing a neighbor d of a, removing a exposes its old partner z as well.
-- Given any exposable y in the smaller graph, exchange to keep d or z free together with y;
-- that unused neighbor lets us restore a without covering y.
private theorem one_stable {a : V} (ha : a ∈ gallaiA G) :
    gallaiD (G.deleteIncidenceSet a) = insert a (gallaiD G) := by
  classical
  obtain ⟨haD, d, hd, edge⟩ := (mem_gallaiA G a).mp ha
  have drop := drop_at haD
  have cut {M : G.Subgraph} (hm : IsMaximumMatching G M) :
      ∃ (z : V) (R : (G.deleteIncidenceSet a).Subgraph), M.Adj a z ∧ IsMaximumMatching _ R ∧
        R.verts = M.verts \ {a, z} := by
    obtain ⟨z, haz, _⟩ := hm.1 (covered_of_notMem_gallaiD G hm haD)
    obtain ⟨R, hr, hv, hs, _⟩ := cut_edge hm.1 haz
    rw [hm.ncard_eq_matchingNum] at hs
    exact ⟨z, R, haz, max_size hr (by omega), hv⟩
  ext y; constructor
  · rintro ⟨T, ht, hy⟩; by_cases hya : y = a
    · exact .inl hya
    apply Or.inr
    obtain ⟨M, hm, hdM⟩ := (mem_gallaiD G d).mp hd
    obtain ⟨z, R, az, hr, hv⟩ := cut hm
    have rd : d ∉ R.verts := hv ▸ fun h ↦ hdM h.1
    have rz : z ∉ R.verts := hv ▸ fun h ↦ h.2 (.inr rfl)
    have dz : d ≠ z := fun h ↦ hdM (h.symm ▸ az.snd_mem)
    have extend {w : V} (hw : G.Adj a w) {P : (G.deleteIncidenceSet a).Subgraph}
        (hp : IsMaximumMatching _ P) (hfree : w ∉ P.verts) (hyf : y ∉ P.verts) (ne : y ≠ w) :
        y ∈ gallaiD G := by
      obtain ⟨N, hn, vN⟩ := add_free_pair haD hw hp hfree
      exact ⟨N, hn, by rw [vN]; simp [hya, ne, hyf]⟩
    by_cases yd : y = d
    · exact yd.symm ▸ (show d ∈ gallaiD G from ⟨M, hm, hdM⟩)
    by_cases yz : y = z
    · exact extend edge.symm hr rd (yz ▸ rz) yd
    obtain ⟨P, hp, free, h | h⟩ := exchange_missed_vertices hr ht rd rz dz hy
    · exact extend edge.symm hp h free yd
    · exact extend (M.adj_sub az) hp h free yz
  · rintro (eq | ⟨M, hm, hy⟩)
    · subst y; obtain ⟨P, hp⟩ := exists_maximum_matching (G.deleteIncidenceSet a)
      exact ⟨P, hp, erase_free hp.1⟩
    · obtain ⟨_, R, _, hr, hv⟩ := cut hm
      exact ⟨R, hr, hv ▸ fun h ↦ hy h.1⟩


private structure Residue (M : G.Subgraph) (S : Set V) where
  H : SimpleGraph V
  R : H.Subgraph
  maximum : IsMaximumMatching H R
  edges : ∀ x y, H.Adj x y ↔ G.Adj x y ∧ x ∉ S ∧ y ∉ S
  exposable : gallaiD H = S ∪ gallaiD G
  restrict : ∀ x y, R.Adj x y ↔ M.Adj x y ∧ x ∉ S ∧ y ∉ S

-- Maintain a maximum matching of the smaller graph with exactly the original edges avoiding S.
-- All vertices of S are isolated placeholders, hence the S term in the exposable set.
private theorem peel {M : G.Subgraph} (hm : IsMaximumMatching G M) (S : Finset V) :
    (↑S : Set V) ⊆ gallaiA G → Nonempty (Residue M S) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨⟨G, M, hm, by simp, by simp, by simp⟩⟩
  | @insert a S fresh ih =>
    intro sub
    have ha := sub (Finset.mem_insert_self a S)
    obtain ⟨T⟩ := ih fun x hx ↦ sub (Finset.mem_insert_of_mem hx)
    have stable : a ∈ gallaiA T.H := by
      obtain ⟨hess, d, hd, hadj⟩ := (mem_gallaiA G a).mp ha
      have df : d ∉ S := fun h ↦ ((mem_gallaiA G d).mp (sub (Finset.mem_insert_of_mem h))).1 hd
      rw [mem_gallaiA, T.exposable]; exact ⟨fun h ↦ h.elim fresh hess, d, .inr hd,
        (T.edges d a).mpr ⟨hadj, df, fresh⟩⟩
    have ess := ((mem_gallaiA _ _).mp stable).1
    obtain ⟨z, haz, _⟩ := T.maximum.1 (covered_of_notMem_gallaiD _ T.maximum ess)
    obtain ⟨Q, hq, _, size, hr⟩ := cut_edge T.maximum.1 haz
    have loss := drop_at ess
    rw [T.maximum.ncard_eq_matchingNum] at size
    refine ⟨⟨T.H.deleteIncidenceSet a, Q, max_size hq (by omega), ?_, ?_, ?_⟩⟩
    · intro x y; rw [deleteIncidenceSet_adj, T.edges]
      simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]; tauto
    · rw [one_stable stable, T.exposable, Finset.coe_insert, Set.insert_union]
    · intro x y; rw [hr, T.restrict]
      simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]; tauto

private abbrev Dv (G : SimpleGraph V) := ((⊤ : G.Subgraph).deleteVerts (gallaiD G)ᶜ).verts
private abbrev Cv (G : SimpleGraph V) := ((⊤ : G.Subgraph).deleteVerts (gallaiC G)ᶜ).verts
private abbrev Comp (G : SimpleGraph V) := (gallaiGraphD G).ConnectedComponent

private theorem dmem {v : V} : v ∈ Dv G ↔ v ∈ gallaiD G := by simp [Dv]
private theorem cmem {v : V} : v ∈ Cv G ↔ v ∈ gallaiC G := by simp [Cv]

private theorem dadj {u v : Dv G} : (gallaiGraphD G).Adj u v ↔ G.Adj u v := by
  change ((⊤ : G.Subgraph).deleteVerts _).Adj _ _ ↔ _
  have hu := dmem.mp u.property; have hv := dmem.mp v.property
  simp [hu, hv]

private abbrev point {c : Comp G} (x : c.supp) : V := x.val.val
private theorem pointD {c : Comp G} (x : c.supp) : point x ∈ gallaiD G := dmem.mp x.val.property
private theorem point_notA {c : Comp G} (x : c.supp) : point x ∉ gallaiA G := fun h ↦ h.1 (pointD x)
private theorem comp_point {c : Comp G} (x : c.supp) : gallaiCompOf G (point x) (pointD x) = c :=
  (c.mem_supp_iff _).mp x.property
private theorem point_inj {c : Comp G} : Function.Injective (point (c := c)) :=
  Subtype.val_injective.comp Subtype.val_injective

private def inRegion {W : Type*} {L : SimpleGraph W} {H : SimpleGraph V} (R : H.Subgraph)
    (f : W → V) (adj : ∀ ⦃x y⦄, R.Adj (f x) (f y) → L.Adj x y) : L.Subgraph where
  verts := f ⁻¹' R.verts
  Adj x y := R.Adj (f x) (f y)
  adj_sub := fun h ↦ adj h
  edge_vert := fun h ↦ h.fst_mem
  symm := ⟨fun _ _ h ↦ h.symm⟩

omit [Finite V] in
private theorem inRegion_match {W : Type*} {L : SimpleGraph W} {H : SimpleGraph V}
    {R : H.Subgraph} (hm : R.IsMatching) {f : W → V} (inj : Function.Injective f)
    (adj : ∀ ⦃x y⦄, R.Adj (f x) (f y) → L.Adj x y)
    (closed : ∀ x y, R.Adj (f x) y → ∃ z, f z = y) : (inRegion R f adj).IsMatching := by
  intro x hx; obtain ⟨y, hy, unique⟩ := hm hx
  obtain ⟨z, rfl⟩ := closed x y hy
  exact ⟨z, hy, fun w hw ↦ inj (unique _ hw)⟩

private theorem mateA {M : G.Subgraph} (hm : IsMaximumMatching G M) {a : V} (ha : a ∈ gallaiA G) :
    ∃ d ∈ gallaiD G, M.Adj a d := by
  have ess := ha.1
  obtain ⟨d, he, _⟩ := hm.1 (covered_of_notMem_gallaiD G hm ess)
  obtain ⟨R, hr, hv, hc, _⟩ := cut_edge hm.1 he
  rw [hm.ncard_eq_matchingNum] at hc
  have loss := drop_at ess
  have hd : d ∈ gallaiD (G.deleteIncidenceSet a) :=
    ⟨R, max_size hr (by omega), hv ▸ fun h ↦ h.2 (.inr rfl)⟩
  rw [one_stable ha] at hd
  exact ⟨d, hd.resolve_left (M.adj_sub he).ne.symm, he⟩

private theorem localRegion {M : G.Subgraph} (T : Residue M (gallaiA G)) (c : Comp G)
    {N : T.H.Subgraph} (hn : N.IsMatching) :
    ∃ P : c.toSimpleGraph.Subgraph, P.IsMatching ∧ P.verts = point ⁻¹' N.verts ∧
      ∀ x y, P.Adj x y ↔ N.Adj (point x) (point y) := by
  have adj {x y : c.supp} (h : N.Adj (point x) (point y)) : c.toSimpleGraph.Adj x y :=
    dadj.mpr ((T.edges _ _).mp (N.adj_sub h)).1
  refine ⟨inRegion N point (@adj), inRegion_match hn (point_inj (c := c)) (@adj) ?_,
    rfl, fun _ _ ↦ Iff.rfl⟩
  intro x y he
  obtain ⟨edge, _, outside⟩ := (T.edges _ _).mp (N.adj_sub he)
  have hd : y ∈ gallaiD G := by by_contra h; exact outside ⟨h, _, pointD x, edge⟩
  let z : Dv G := ⟨y, dmem.mpr hd⟩
  exact ⟨⟨z, c.mem_supp_of_adj_mem_supp x.property (dadj.mpr edge)⟩, rfl⟩

private theorem local_unique {M : G.Subgraph} (T : Residue M (gallaiA G)) (c : Comp G)
    {N : T.H.Subgraph} (hn : IsMaximumMatching _ N) {u v : c.supp}
    (hu : point u ∉ N.verts) (hv : point v ∉ N.verts) : u = v := by
  let f : c.toSimpleGraph →g T.H := {
    toFun := point
    map_rel' := fun {x y} he ↦ (T.edges _ _).mpr ⟨dadj.mp he, point_notA x, point_notA y⟩ }
  let p := (c.connected_toSimpleGraph u v).some
  apply point_inj; by_contra ne
  apply not_missed_pair_on_walk (p.map f) _ N hn hu hv ne
  intro w hw; rw [Walk.support_map, List.mem_map] at hw
  obtain ⟨x, _, rfl⟩ := hw
  rw [T.exposable]; exact .inr (pointD x)

private theorem component_fc {M : G.Subgraph} (T : Residue M (gallaiA G)) (c : Comp G) :
    IsFactorCritical c.toSimpleGraph := by
  intro x
  have exposable : point x ∈ gallaiD T.H := T.exposable ▸ Or.inr (pointD x)
  obtain ⟨N, hn, free⟩ := exposable
  obtain ⟨P, hp, verts, _⟩ := localRegion T c hn.1
  have miss (v : c.supp) : v ∉ P.verts ↔ v = x := by
    rw [verts]; exact ⟨fun h ↦ local_unique T c hn h free, fun eq ↦ eq ▸ free⟩
  let f := (Embedding.induce (G := c.toSimpleGraph) {x}ᶜ).toHom
  refine ⟨P.comap f, Subgraph.isPerfectMatching_iff.mpr ?_⟩
  intro v
  have hv : v.val ∈ P.verts := by by_contra h; exact v.property ((miss _).mp h)
  obtain ⟨w, he, uni⟩ := hp hv
  have hw : w ≠ x := fun e ↦ (miss w).mpr e he.snd_mem
  exact ⟨⟨w, hw⟩, ⟨P.adj_sub he, he⟩, fun z hz ↦ Subtype.ext (uni _ hz.2)⟩

-- A matching in an odd block cannot cover the entire block; the walk exchange argument
-- prevents two misses. This applies to every maximum matching of the residual graph.
private theorem local_near {M : G.Subgraph} (T : Residue M (gallaiA G)) (c : Comp G) :
    ∃! x : c.supp, point x ∉ T.R.verts := by
  obtain ⟨P, hp, verts, _⟩ := localRegion T c T.maximum.1
  have : Nonempty c.supp := c.nonempty_supp.to_subtype
  have odd := (component_fc T c).odd_card
  have eq := matching_exposed_add _ hp
  have pos : 0 < P.vertsᶜ.ncard := by obtain ⟨k, hk⟩ := odd; omega
  obtain ⟨x, hx⟩ := (Set.ncard_pos (s := P.vertsᶜ)).mp pos
  have miss : point x ∉ T.R.verts := fun h ↦ hx (verts ▸ h)
  exact ⟨x, miss, fun v hv ↦ local_unique T c T.maximum hv miss⟩

private theorem residue_full {M : G.Subgraph} (hm : IsMaximumMatching G M) :
    Nonempty (Residue M (gallaiA G)) := by
  classical
  let _ := Fintype.ofFinite V
  simpa using peel hm (gallaiA G).toFinset (by simp)

private theorem c_perfect {M : G.Subgraph} (T : Residue M (gallaiA G)) :
    ∃ P : (gallaiGraphC G).Subgraph, P.IsPerfectMatching ∧
      ∀ x y, P.Adj x y ↔ M.Adj x.val y.val := by
  have adj {x y : Cv G} (he : T.R.Adj x.val y.val) : (gallaiGraphC G).Adj x y :=
    (gallaiGraphC_adj G).mpr ((T.edges _ _).mp (T.R.adj_sub he)).1
  let P := inRegion T.R (Subtype.val : Cv G → V) (@adj)
  have closed (x : Cv G) (y : V) (he : T.R.Adj x.val y) : ∃ z : Cv G, z.val = y := by
    obtain ⟨edge, _, hna⟩ := (T.edges _ _).mp (T.R.adj_sub he)
    exact ⟨⟨y, cmem.mpr ((mem_gallaiC G y).mpr ⟨fun hd ↦ no_adj_gallaiC_gallaiD G
      (cmem.mp x.property) hd edge, hna⟩)⟩, rfl⟩
  have pm : P.IsMatching := inRegion_match T.maximum.1 Subtype.val_injective (@adj) closed
  refine ⟨P, ⟨pm, ?_⟩, ?_⟩
  · intro x
    apply covered_of_notMem_gallaiD T.H T.maximum
    rw [T.exposable]
    have h := (mem_gallaiC G _).mp (cmem.mp x.property); exact fun hp ↦ hp.elim h.2 h.1
  · intro x y; change T.R.Adj _ _ ↔ _
    rw [T.restrict]; simp [(mem_gallaiC G _).mp (cmem.mp x.property),
      (mem_gallaiC G _).mp (cmem.mp y.property)]

private abbrev Tag (M : G.Subgraph) := ↥(gallaiA G) ⊕ ↥(M.vertsᶜ : Set V)

private noncomputable def anchor {M : G.Subgraph} (hm : IsMaximumMatching G M) : Tag M → V
  | .inl a => (mateA hm a.property).choose
  | .inr x => x.val

private theorem anchor_adj {M : G.Subgraph} (hm : IsMaximumMatching G M) (a : gallaiA G) :
    M.Adj a.val (anchor hm (.inl a)) := (mateA hm a.property).choose_spec.2

private theorem anchor_D {M : G.Subgraph} (hm : IsMaximumMatching G M) (t : Tag M) :
    anchor hm t ∈ gallaiD G := by
  cases t with
  | inl a => exact (mateA hm a.property).choose_spec.1
  | inr x => exact ⟨M, hm, x.property⟩

private theorem anchor_inj {M : G.Subgraph} (hm : IsMaximumMatching G M) :
    Function.Injective (anchor hm) := by
  rintro (a | u) (b | v) h
  · exact congrArg Sum.inl
      (Subtype.ext (hm.1.eq_of_adj_right (h ▸ anchor_adj hm a) (anchor_adj hm b)))
  · change anchor hm (.inl a) = v.val at h; exact (v.property (h ▸ (anchor_adj hm a).snd_mem)).elim
  · change u.val = anchor hm (.inl b) at h
    exact (u.property (h.symm ▸ (anchor_adj hm b).snd_mem)).elim
  · exact congrArg Sum.inr (Subtype.ext h)

private noncomputable abbrev label {M : G.Subgraph} (hm : IsMaximumMatching G M)
    (t : Tag M) : Comp G :=
  gallaiCompOf G _ (anchor_D hm t)

private theorem anchor_miss {M : G.Subgraph} (T : Residue M (gallaiA G))
    (hm : IsMaximumMatching G M)
    (t : Tag M) : anchor hm t ∉ T.R.verts := by
  intro covered; obtain ⟨y, hy, _⟩ := T.maximum.1 covered
  obtain ⟨edge, _, out⟩ := (T.restrict _ _).mp hy
  cases t with
  | inr x => exact x.property edge.fst_mem
  | inl a => exact out ((hm.1.eq_of_adj_left edge (anchor_adj hm a).symm).symm ▸ a.property)

-- Label each D-component by its unique residual miss: either the original matching misses
-- that vertex as well, or it was matched to exactly one vertex of A.
private theorem label_bijective {M : G.Subgraph} (hm : IsMaximumMatching G M)
    (T : Residue M (gallaiA G)) : Function.Bijective (label hm) := by
  constructor
  · intro t u eq
    let c := label hm u
    let x : c.supp := ⟨⟨anchor hm t, dmem.mpr (anchor_D hm t)⟩, eq⟩
    let y : c.supp := ⟨⟨anchor hm u, dmem.mpr (anchor_D hm u)⟩, rfl⟩
    have same : x = y := local_unique T c T.maximum (anchor_miss T hm t) (anchor_miss T hm u)
    exact anchor_inj hm (congrArg point same)
  · intro c
    obtain ⟨x, hx, _⟩ := local_near T c
    by_cases h : point x ∈ M.verts
    · obtain ⟨a, edge, _⟩ := hm.1 h
      have ina : a ∈ gallaiA G := by
        by_contra out
        exact hx (((T.restrict _ _).mpr ⟨edge, point_notA x, out⟩).fst_mem)
      let t : gallaiA G := ⟨a, ina⟩
      have eq : anchor hm (.inl t) = point x := hm.1.eq_of_adj_left (anchor_adj hm t) edge.symm
      refine ⟨.inl t, ?_⟩; change gallaiCompOf G _ _ = _
      simpa only [eq] using comp_point x
    · exact ⟨.inr ⟨point x, h⟩, comp_point x⟩

/-- **Gallai–Edmonds structure of every maximum matching.** In a finite simple graph every
component of $G[D]$ is factor-critical. Each maximum matching restricts to a perfect matching
on $G[C]$ and to a near-perfect matching on each component of $G[D]$. It matches all vertices
of $A$ into distinct components of $G[D]$: the components not used in this way are precisely
those containing a missed vertex, one per such component.

Source: D. B. West, *A short proof of the Berge–Tutte Formula and the Gallai–Edmonds Structure
Theorem*, [Theorem 5(a,b), pp. 3–4](https://dwest.web.illinois.edu/pubs/galledm.pdf#page=3). -/
theorem gallaiEdmonds_maximum_matchings (G : SimpleGraph V) (M : G.Subgraph)
    (hm : IsMaximumMatching G M) :
    (∃ P : (gallaiGraphC G).Subgraph, P.IsPerfectMatching ∧ ∀ x y, P.Adj x y ↔ M.Adj x.val y.val) ∧
    (∀ c : (gallaiGraphD G).ConnectedComponent, IsFactorCritical c.toSimpleGraph ∧
      ∃ P : c.toSimpleGraph.Subgraph, P.IsMatching ∧ (∃! x, x ∉ P.verts) ∧
        ∀ x y, P.Adj x y ↔ M.Adj x.val.val y.val.val) ∧
    ∃ f : ↥(gallaiA G) → ↥(gallaiD G), (∀ a, M.Adj a.val (f a).val) ∧
      ∃ e : (↥(gallaiA G) ⊕ ↥(M.vertsᶜ : Set V)) ≃ (gallaiGraphD G).ConnectedComponent,
        (∀ a, e (.inl a) = gallaiCompOf G _ (f a).property) ∧
        ∀ x, e (.inr x) =
          gallaiCompOf G x.val (show x.val ∈ gallaiD G from ⟨M, hm, x.property⟩) := by
  obtain ⟨T⟩ := residue_full hm
  refine ⟨c_perfect T, ?_, fun a ↦ ⟨anchor hm (.inl a), anchor_D hm _⟩, anchor_adj hm,
    Equiv.ofBijective (label hm) (label_bijective hm T), fun _ ↦ rfl, fun _ ↦ rfl⟩
  intro c; obtain ⟨P, pm, verts, adj⟩ := localRegion T c T.maximum.1
  refine ⟨component_fc T c, P, pm, ?_, ?_⟩
  · rw [verts]; exact local_near T c
  · intro x y; rw [adj, T.restrict]
    exact ⟨And.left, fun h ↦ ⟨h, point_notA x, point_notA y⟩⟩

/-- **The Gallai–Edmonds decomposition exists.** Every finite simple graph admits the
factor-critical $D$-components, perfect matching of $C$, and matching from $A$ into distinct
$D$-components specified by the Gallai–Edmonds decomposition.

Source: D. B. West, *A short proof of the Berge–Tutte Formula and the Gallai–Edmonds Structure
Theorem*, [Theorem 5(a,b), pp. 3–4](https://dwest.web.illinois.edu/pubs/galledm.pdf#page=3). -/
theorem isGallaiEdmondsDecomp (G : SimpleGraph V) : IsGallaiEdmondsDecomp G := by
  obtain ⟨M, hm⟩ := exists_maximum_matching G
  obtain ⟨⟨P, pm, _⟩, localData, f, adj, e, assignment, _⟩ := gallaiEdmonds_maximum_matchings G M hm
  refine ⟨fun c ↦ (localData c).1, ⟨P, pm⟩, M, hm.1, fun a ha ↦ ⟨_, (f ⟨a, ha⟩).2, adj ⟨a, ha⟩⟩, ?_⟩
  intro x hx y hy u hu v hv hxu hyv same
  let a : gallaiA G := ⟨x, hx⟩; let b : gallaiA G := ⟨y, hy⟩
  have h1 : (f a).val = u := hm.1.eq_of_adj_left (adj a) hxu
  have h2 : (f b).val = v := hm.1.eq_of_adj_left (adj b) hyv
  have eq : e (.inl a) = e (.inl b) := by
    rw [assignment, assignment]; simpa only [h1, h2] using same
  exact congrArg Subtype.val (Sum.inl.inj (e.injective eq))

/-- **Strict Hall surplus for the Gallai–Edmonds neighbor set.** Let $G$ be a finite simple graph
with Gallai–Edmonds partition $D,A,C$. For every nonempty subset $S$ of $A$, its neighbors meet
at least $|S|+1$ different components of $G[D]$.

Source: D. B. West, *A short proof of the Berge–Tutte Formula and the Gallai–Edmonds Structure
Theorem*, [Theorem 5(c), pp. 3–4](https://dwest.web.illinois.edu/pubs/galledm.pdf#page=3). -/
theorem gallaiEdmonds_strict_surplus (G : SimpleGraph V) (S : Set V) (ha : S ⊆ gallaiA G)
    (hs : S.Nonempty) : S.ncard + 1 ≤
    {c : (gallaiGraphD G).ConnectedComponent | ∃ a ∈ S, ∃ (d : V) (hd : d ∈ gallaiD G),
      G.Adj a d ∧ gallaiCompOf G d hd = c}.ncard := by
  obtain ⟨a, has⟩ := hs
  obtain ⟨_, d, hd, had⟩ := (mem_gallaiA G a).mp (ha has)
  obtain ⟨M, hm, free⟩ := (mem_gallaiD G d).mp hd
  obtain ⟨T⟩ := residue_full hm
  let J := {c : Comp G | ∃ a ∈ S, ∃ (d : V) (hd : d ∈ gallaiD G),
    G.Adj a d ∧ gallaiCompOf G d hd = c}
  let f : Option S → J := fun t ↦ match t with
    | none => ⟨label hm (.inr ⟨d, free⟩), a, has, d, hd, had.symm, rfl⟩
    | some x => ⟨label hm (.inl ⟨x.val, ha x.property⟩), x.val, x.property, _,
      anchor_D hm _, M.adj_sub (anchor_adj hm ⟨x.val, ha x.property⟩), rfl⟩
  have inj := (label_bijective hm T).injective
  have injF : Function.Injective f := by
    rintro (_ | x) (_ | y) h
    · rfl
    · cases inj (congrArg Subtype.val h)
    · cases inj (congrArg Subtype.val h)
    · have e := Sum.inl.inj (inj (congrArg Subtype.val h))
      exact congrArg some (Subtype.ext (congrArg (fun z : gallaiA G ↦ z.val) e))
  simpa only [Finite.card_option, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f injF

private abbrev rest (G : SimpleGraph V) := ((⊤ : G.Subgraph).deleteVerts (gallaiA G)).coe

-- D-components survive as separate odd components after A is removed. The opposite count
-- follows from the odd-component bound for any matching.
private theorem odd_lower (G : SimpleGraph V) :
    Nat.card (Comp G) ≤ (rest G).oddComponents.ncard := by
  obtain ⟨M, hm⟩ := exists_maximum_matching G
  obtain ⟨T⟩ := residue_full hm
  let f : gallaiGraphD G →g rest G := {
    toFun := fun d ↦ ⟨d.val, by simp [show d.val ∉ gallaiA G from fun h ↦ h.1 (dmem.mp d.property)]⟩
    map_rel' := by
      intro x y edge
      exact Subgraph.deleteVerts_adj.mpr ⟨Set.mem_univ _, fun h ↦ h.1 (dmem.mp x.property),
        Set.mem_univ _, fun h ↦ h.1 (dmem.mp y.property), dadj.mp edge⟩ }
  have finj : Function.Injective f := by
    intro x y h; apply Subtype.ext
    exact congrArg (fun z : ((⊤ : G.Subgraph).deleteVerts (gallaiA G)).verts ↦ z.val) h
  have image (c : Comp G) : (c.map f).supp = f '' c.supp := by
    have sub : f '' c.supp ⊆ (c.map f).supp := by
      rintro _ ⟨x, hx, rfl⟩; rw [← (c.mem_supp_iff _).mp hx, ConnectedComponent.map_mk]
      exact ConnectedComponent.connectedComponentMk_mem
    have closed {x y} (edge : (rest G).Adj x y) (hx : x ∈ f '' c.supp) : y ∈ f '' c.supp := by
      obtain ⟨d, hd, rfl⟩ := hx
      have ed : G.Adj d.val y.val := ((⊤ : G.Subgraph).deleteVerts (gallaiA G)).adj_sub edge
      have ny : y.val ∉ gallaiA G := (Subgraph.deleteVerts_adj.mp edge).2.2.2.1
      have dy : y.val ∈ gallaiD G := by by_contra h; exact ny ⟨h, d.val, dmem.mp d.property, ed⟩
      let z : Dv G := ⟨y.val, dmem.mpr dy⟩
      exact ⟨z, c.mem_supp_of_adj_mem_supp hd (dadj.mpr ed), Subtype.ext rfl⟩
    apply Set.Subset.antisymm _ sub
    intro y hy
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have start : f x ∈ f '' c.supp := ⟨x, hx, rfl⟩
    have hr := (c.map f).reachable_of_mem_supp (sub start) hy
    rw [reachable_iff_reflTransGen] at hr
    exact hr.head_induction_on (motive := fun a _ ↦ a ∈ f '' c.supp → y ∈ f '' c.supp)
      id (fun he _ ih hv ↦ ih (closed he hv)) start
  have odd (c : Comp G) : c.map f ∈ (rest G).oddComponents := by
    have : Nonempty c.supp := c.nonempty_supp.to_subtype
    change Odd (c.map f).supp.ncard
    rw [image, Set.ncard_image_of_injective _ finj, ← Nat.card_coe_set_eq]
    exact (component_fc T c).odd_card
  let j (c : Comp G) : (rest G).oddComponents := ⟨c.map f, odd c⟩
  have inj : Function.Injective j := by
    intro c d h
    have eq := congrArg (fun z : (rest G).oddComponents ↦ z.val.supp) h
    change (c.map f).supp = (d.map f).supp at eq
    rw [image, image] at eq
    exact ConnectedComponent.supp_injective ((Set.image_injective.mpr finj) eq)
  exact Nat.card_le_card_of_injective j inj

/-- **The canonical Tutte–Berge witness.** Let $G$ be a finite simple graph with Gallai–Edmonds
partition $D,A,C$, and let $k$ be the number of components of $G[D]$. Then $G-A$ has exactly $k$
odd components, $2\nu(G)+k=|V|+|A|$, and every maximum matching misses $k-|A|$ vertices. The set
$A$ attains the Tutte–Berge optimum: its odd-component surplus is the graph deficiency and its
Tutte–Berge matching-size bound is a minimum.

Source: D. B. West, *A short proof of the Berge–Tutte Formula and the Gallai–Edmonds Structure
Theorem*, [Theorems 4 and 5(d), pp. 3–4](https://dwest.web.illinois.edu/pubs/galledm.pdf#page=3). -/
theorem gallaiEdmonds_canonical_witness (G : SimpleGraph V) :
    let k := Nat.card (gallaiGraphD G).ConnectedComponent
    let A := gallaiA G
    (((⊤ : G.Subgraph).deleteVerts A).coe).oddComponents.ncard = k ∧
      2 * matchingNum G + k = Nat.card V + A.ncard ∧ matchingDeficiency G + A.ncard = k ∧
      (MathlibExt.GraphTheory.TutteDeficiencyWanted.vertexSetDeficiency G A =
        MathlibExt.GraphTheory.TutteDeficiencyWanted.tutteDeficiency G) ∧
      (let value := fun X : Set V ↦
        (Nat.card V + X.ncard - (((⊤ : G.Subgraph).deleteVerts X).coe).oddComponents.ncard) / 2
       value A = matchingNum G ∧ IsLeast (Set.range value) (value A)) := by
  intro k A
  obtain ⟨M, hm⟩ := exists_maximum_matching G
  obtain ⟨T⟩ := residue_full hm
  have count := Nat.card_congr (Equiv.ofBijective (label hm) (label_bijective hm T))
  change Nat.card (↥A ⊕ ↥(M.vertsᶜ : Set V)) = k at count
  rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at count
  have near := matching_exposed_add G hm.1
  rw [hm.ncard_eq_matchingNum] at near
  have lo := odd_lower G
  have hi := tutteBerge_odd_le G M hm.1 A
  change (rest G).oddComponents.ncard ≤ M.vertsᶜ.ncard + A.ncard at hi
  have odd : (rest G).oddComponents.ncard = k := le_antisymm (by omega) lo
  have dominates (X : Set V) :
      MathlibExt.GraphTheory.TutteDeficiencyWanted.vertexSetDeficiency G X ≤
      MathlibExt.GraphTheory.TutteDeficiencyWanted.vertexSetDeficiency G A := by
    have other := tutteBerge_odd_le G M hm.1 X
    unfold MathlibExt.GraphTheory.TutteDeficiencyWanted.vertexSetDeficiency
    change _ ≤ ((rest G).oddComponents.ncard : ℤ) - (A.ncard : ℤ)
    rw [odd]; omega
  refine ⟨odd, by omega, by rw [deficiency_eq_exposed_of_isMaximum G hm]; omega, ?_, ?_⟩
  · classical
    let _ := Fintype.ofFinite V
    unfold MathlibExt.GraphTheory.TutteDeficiencyWanted.tutteDeficiency
    apply le_antisymm (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    apply Finset.max'_le; intro z hz; obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hz
    exact dominates X
  · intro value
    have eq : value A = matchingNum G := by
      change (Nat.card V + A.ncard - (rest G).oddComponents.ncard) / 2 = matchingNum G
      rw [odd]; omega
    refine ⟨eq, ⟨⟨A, rfl⟩, ?_⟩⟩
    rintro _ ⟨X, rfl⟩; rw [eq]
    have := tutteBerge_odd_le G M hm.1 X
    dsimp [value]; omega

end MathlibExt.Combinatorics.Matching.GallaiEdmonds
