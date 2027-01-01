/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EptChordalGraphRecognitionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import MathlibExt.Combinatorics.SimpleGraph.Lattice.CycleRank
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# Membership of chordal EPT graph recognition in NP

We prove `eptChordalGraphRecognition_mem_NP`. The certificate describes a host tree and
the endpoints of paths for the vertices incident to input edges. Contracting all but one
witness edge per required intersection bounds the host tree. Cuts of the host tree certify
which edges lie on each path. Separators between nonadjacent neighbors of a vertex certify
the absence of induced cycles of length at least four.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EptChordalGraphRecognition

open EptGraphRecognition
  (EptGraphRecognitionInstance Graph WellFormed EptGraphRecognitionFeasible)

open SimpleGraph

private abbrev Component {V : Type*} (T : SimpleGraph V) (S : Set (Sym2 V)) :=
  (T.deleteEdges S).ConnectedComponent

private abbrev project {V : Type*} (T : SimpleGraph V) (S : Set (Sym2 V)) :=
  (T.deleteEdges S).connectedComponentMk

private def contracted {V : Type*} (T : SimpleGraph V) (S : Set (Sym2 V)) :
    SimpleGraph (Component T S) where
  Adj p q := p ≠ q ∧ ∃ u v, T.Adj u v ∧ s(u, v) ∈ S ∧ project T S u = p ∧ project T S v = q
  symm := ⟨by
    rintro p q ⟨hn, u, v, h, hm, rfl, rfl⟩
    exact ⟨hn.symm, v, u, h.symm, Sym2.eq_swap ▸ hm, rfl, rfl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem bridge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (h : T.Adj u v) :
    ¬ (T.deleteEdges {s(u, v)}).Reachable u v :=
  isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h)

private theorem liftProjectEq {V : Type*} {T : SimpleGraph V} {S : Set (Sym2 V)}
    {e : Sym2 V} (he : e ∈ S) {u v : V} (h : project T S u = project T S v) :
    (T.deleteEdges {e}).Reachable u v :=
  (ConnectedComponent.eq.mp h).mono (deleteEdges_anti (Set.singleton_subset_iff.mpr he))

private theorem projectAdj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set (Sym2 V)} {u v : V} (h : T.Adj u v) (hm : s(u, v) ∈ S) :
    (contracted T S).Adj (project T S u) (project T S v) :=
  ⟨fun eq => bridge hT h (liftProjectEq hm eq), u, v, h, hm, rfl, rfl⟩

private theorem liftPath {V : Type*} {T : SimpleGraph V} {S : Set (Sym2 V)}
    {e : Sym2 V} (he : e ∈ S) {p q : Component T S}
    (w : ((contracted T S).deleteEdges {Sym2.map (project T S) e}).Walk p q) :
    ∀ {u v : V}, project T S u = p → project T S v = q →
      (T.deleteEdges {e}).Reachable u v := by
  induction w with
  | nil =>
    intro u v hu hv
    exact liftProjectEq he (hu.trans hv.symm)
  | @cons p r q h w ih =>
    intro u v hu hv
    obtain ⟨⟨_, a, b, hab, _, ha, hb⟩, hne⟩ := deleteEdges_adj.mp h
    have hab' : (T.deleteEdges {e}).Adj a b := by
      refine deleteEdges_adj.mpr ⟨hab, ?_⟩
      intro eq
      apply hne
      have hh := congrArg (Sym2.map (project T S)) (Set.mem_singleton_iff.mp eq)
      simpa [ha, hb] using hh
    exact (liftProjectEq he (hu.trans ha.symm)).trans (hab'.reachable.trans (ih hb hv))

private noncomputable def projectWalk {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (S : Set (Sym2 V)) {u v : V} (w : T.Walk u v) :
    (contracted T S).Walk (project T S u) (project T S v) := by
  classical
  induction w with
  | nil => exact .nil
  | @cons a b c h w ih =>
    by_cases hm : s(a, b) ∈ S
    · exact .cons (projectAdj hT h hm) ih
    · exact ih.copy (ConnectedComponent.eq.mpr (deleteEdges_adj.mpr ⟨h, hm⟩).reachable.symm) rfl

private theorem contracted_isTree {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (S : Set (Sym2 V)) : (contracted T S).IsTree := by
  have := hT.connected.nonempty
  refine ⟨⟨?_⟩, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  · refine ConnectedComponent.ind₂ ?_
    intro u v
    obtain ⟨w⟩ := hT.connected u v
    exact (projectWalk hT S w).reachable
  · rintro p q ⟨_, u, v, h, hm, rfl, rfl⟩
    rw [isBridge_iff]
    rintro ⟨w⟩
    exact bridge hT h (liftPath hm w rfl rfl)

private theorem edgeSet_contracted {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (S : Set (Sym2 V)) :
    (contracted T S).edgeSet = Sym2.map (project T S) '' (T.edgeSet ∩ S) := by
  apply Set.Subset.antisymm
  · intro e he
    induction e using Sym2.ind with
    | h p q =>
      obtain ⟨_, u, v, h, hm, rfl, rfl⟩ := (contracted T S).mem_edgeSet.mp he
      exact ⟨s(u, v), ⟨T.mem_edgeSet.mpr h, hm⟩, rfl⟩
  · rintro _ ⟨e, ⟨he, hm⟩, rfl⟩
    induction e using Sym2.ind with
    | h u v => exact (contracted T S).mem_edgeSet.mpr (projectAdj hT (T.mem_edgeSet.mp he) hm)

private theorem contracted_card {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (S : Finset (Sym2 V)) :
    Nat.card (Component T S) ≤ S.card + 1 := by
  have h := (isTree_iff_connected_and_card.mp (contracted_isTree hT (S : Set (Sym2 V)))).2
  rw [edgeSet_contracted hT] at h
  rw [← h]
  exact Nat.add_le_add_right (by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard Set.inter_subset_right)) _

private theorem path_uses_edge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (w : T.Path u v) (e : Sym2 V) :
    e ∈ w.val.edges ↔ ¬ (T.deleteEdges {e}).Reachable u v := by
  classical
  induction e using Sym2.ind with
  | h a b =>
    rw [reachable_deleteEdges_iff_exists_walk]
    constructor
    · intro he ⟨q, hq⟩
      have := hT.isAcyclic.subsingleton_path u v
      have eq : w = q.toPath := Subsingleton.elim _ _
      exact hq (Walk.edges_toPath_subset_edges q (eq ▸ he))
    · intro hn
      by_contra he
      exact hn ⟨w.val, he⟩

private def allowed {V : Type*} (G : SimpleGraph V) (c x y : V) : Set V :=
  {v | v ≠ c ∧ (v = x ∨ v = y ∨ ¬ G.Adj c v)}

private theorem cycle_adj_indices {k : ℕ} (hk : 4 ≤ k) (i j : Fin k) :
    (cycleGraph k).Adj i j ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  have step (u v : Fin (n + 3)) :
      (v - u).val = 1 ↔ u.val + 1 = v.val ∨ u.val + 1 = n + 3 ∧ v.val = 0 := by
    have hu := u.isLt
    have hv := v.isLt
    by_cases h : u ≤ v
    · rw [Fin.sub_val_of_le h]
      change u.val ≤ v.val at h
      omega
    · have h' : v < u := lt_of_not_ge h
      rw [Fin.coe_sub_iff_lt.mpr h']
      change v.val < u.val at h'
      omega
  rw [cycleGraph_adj', step, step]
  omega

private theorem shortest_indices {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hp : p.length = G.dist x y) {i j : ℕ} (hij : i < j)
    (hj : j ≤ p.length) :
    p.getVert i ≠ p.getVert j ∧ (G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j) := by
  have shorten (q : G.Walk (p.getVert i) (p.getVert j)) : j - i ≤ q.length := by
    have h := dist_le (((p.take i).append q).append (p.drop j))
    simp only [Walk.length_append, Walk.take_length, Walk.drop_length,
      Nat.min_eq_left (show i ≤ p.length by omega), ← hp] at h
    omega
  refine ⟨fun h => ?_, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hlen := shorten (Walk.nil.copy rfl h)
    simp at hlen
    omega
  · have hlen := shorten h.toWalk
    simp at hlen
    omega
  · subst j
    exact p.adj_getVert_succ (by omega)

private theorem hole_of_reachable {V : Type*} {G : SimpleGraph V} {c x y : V}
    (hx : G.Adj c x) (hy : G.Adj c y) (hne : x ≠ y) (hn : ¬ G.Adj x y)
    (hr : (G.induce (allowed G c x y)).Reachable
      ⟨x, hx.ne.symm, Or.inl rfl⟩ ⟨y, hy.ne.symm, Or.inr (Or.inl rfl)⟩) :
    ∃ k, 4 ≤ k ∧ (cycleGraph k).IsIndContained G := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hlen : 2 ≤ p.length := by
    by_contra! h
    cases p with
    | nil => exact hne rfl
    | cons ha q =>
      have hl : q.length = 0 := by simp only [Walk.length_cons] at h; omega
      cases q with
      | nil => exact hn ha
      | cons _ _ => simp at hl
  let f (i : Fin (p.length + 2)) : V :=
    if i.val = 0 then c else (p.getVert (i.val - 1)).val
  have hne_center (i : ℕ) : (p.getVert i).val ≠ c := (p.getVert i).property.1
  have hstart : (p.getVert 0).val = x := by simp
  have hend : (p.getVert p.length).val = y := by simp
  have inj {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) :
      (p.getVert i).val ≠ (p.getVert j).val :=
    fun h => (shortest_indices p hp hij hj).1 (Subtype.ext h)
  have center (i : ℕ) (hi : i ≤ p.length) :
      G.Adj c (p.getVert i).val ↔ i = 0 ∨ i = p.length := by
    constructor
    · intro ha
      rcases (p.getVert i).property.2 with h | h | h
      · left
        by_contra! hn
        exact inj (by omega : 0 < i) hi (hstart.trans h.symm)
      · right
        by_contra! hn
        exact inj (by omega : i < p.length) le_rfl (h.trans hend.symm)
      · exact (h ha).elim
    · rintro (rfl | rfl)
      · simpa only [hstart] using hx
      · simpa only [hend] using hy
  have ordered {i j : Fin (p.length + 2)} (hij : i.val < j.val) :
      f i ≠ f j ∧
        (G.Adj (f i) (f j) ↔ (cycleGraph (p.length + 2)).Adj i j) := by
    have hi := i.isLt
    have hj := j.isLt
    rw [cycle_adj_indices (by omega)]
    by_cases hz : i.val = 0
    · simp only [f, ite_eq_left hz, ite_eq_right (show j.val ≠ 0 by omega)]
      refine ⟨(hne_center _).symm, ?_⟩
      rw [center (j.val - 1) (by omega)]
      omega
    · simp only [f, ite_eq_right hz, ite_eq_right (show j.val ≠ 0 by omega)]
      refine ⟨inj (by omega) (by omega), ?_⟩
      change (G.induce (allowed G c x y)).Adj (p.getVert (i.val - 1))
        (p.getVert (j.val - 1)) ↔ _
      rw [(shortest_indices p hp (show i.val - 1 < j.val - 1 by omega)
        (show j.val - 1 ≤ p.length by omega)).2]
      omega
  refine ⟨p.length + 2, by omega, ⟨⟨⟨f, ?_⟩, ?_⟩⟩⟩
  · intro i j h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · exact ((ordered hlt).1 h).elim
    · exact he
    · exact ((ordered hgt).1 h.symm).elim
  · intro i j
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · exact (ordered hlt).2
    · have eq : i = j := Fin.ext he
      subst j
      simp
    · exact ⟨fun h => ((ordered hgt).2.mp h.symm).symm,
        fun h => ((ordered hgt).2.mpr h.symm).symm⟩

private theorem no_holes_of_separation {V : Type*} {G : SimpleGraph V}
    (sep : ∀ c x y, (G.Adj c x) → (G.Adj c y) → x ≠ y → ¬ G.Adj x y →
      ∃ side : Set V, x ∈ side ∧ y ∉ side ∧
        ∀ u v, u ∈ allowed G c x y → v ∈ allowed G c x y → G.Adj u v →
          (u ∈ side ↔ v ∈ side)) :
    ∀ k, 4 ≤ k → ¬ (cycleGraph k).IsIndContained G := by
  intro k hk h
  obtain ⟨emb⟩ := h
  let point (i : ℕ) (hi : i < k) := emb ⟨i, hi⟩
  let c := point 0 (by omega)
  let x := point 1 (by omega)
  let y := point (k - 1) (by omega)
  have edge (i j : ℕ) (hi : i < k) (hj : j < k) :
      G.Adj (point i hi) (point j hj) ↔
        i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = k) ∨ (j = 0 ∧ i + 1 = k) := by
    rw [← cycle_adj_indices hk (⟨i, hi⟩ : Fin k) (⟨j, hj⟩ : Fin k)]
    exact emb.map_rel_iff
  have distinct {i j : ℕ} {hi : i < k} {hj : j < k} (hne : i ≠ j) :
      point i hi ≠ point j hj :=
    fun h => hne (congrArg Fin.val (emb.injective h))
  have hx : G.Adj c x := (edge 0 1 (by omega) (by omega)).2 (by omega)
  have hy : G.Adj c y := (edge 0 (k - 1) (by omega) (by omega)).2 (by omega)
  have hn : ¬ G.Adj x y := fun h => by
    have := (edge 1 (k - 1) (by omega) (by omega)).1 h
    omega
  obtain ⟨side, hxS, hyS, closed⟩ := sep c x y hx hy (distinct (by omega)) hn
  have permit (i : ℕ) (hi : i < k) (hp : 1 ≤ i) : point i hi ∈ allowed G c x y := by
    refine ⟨distinct (by omega), ?_⟩
    by_cases he : i = 1
    · subst i
      exact Or.inl rfl
    by_cases he' : i = k - 1
    · subst i
      exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr fun h => by
      have := (edge 0 i (by omega) hi).1 h
      omega)
  have advance (i : ℕ) (hi : i + 1 < k) : point (i + 1) hi ∈ side := by
    induction i with
    | zero => exact hxS
    | succ i ih =>
      exact (closed _ _ (permit _ (by omega) (by omega)) (permit _ hi (by omega))
        ((edge (i + 1) (i + 2) (by omega) hi).2 (Or.inl rfl))).1 (ih (by omega))
  apply hyS
  have step := advance (k - 2) (by omega)
  simpa only [y, show k - 2 + 1 = k - 1 by omega] using step

private theorem project_edge_injective {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set (Sym2 V)} {e f : Sym2 V} (he : e ∈ T.edgeSet ∩ S) (hf : f ∈ T.edgeSet ∩ S)
    (eq : Sym2.map (project T S) e = Sym2.map (project T S) f) : e = f := by
  classical
  induction e using Sym2.ind with
  | h a b =>
    induction f using Sym2.ind with
    | h u v =>
      by_contra hne
      have huv : (T.deleteEdges {s(a, b)}).Adj u v :=
        deleteEdges_adj.mpr ⟨T.mem_edgeSet.mp hf.1, by simpa using Ne.symm hne⟩
      have h := bridge hT (T.mem_edgeSet.mp he.1)
      apply h
      rcases Sym2.eq_iff.mp eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact (liftProjectEq he.2 ha).trans (huv.reachable.trans (liftProjectEq he.2 hb.symm))
      · exact (liftProjectEq he.2 ha).trans (huv.symm.reachable.trans (liftProjectEq he.2 hb.symm))

private theorem projectWalk_edges {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (S : Set (Sym2 V)) {u v : V} (w : T.Walk u v) {f : Sym2 (Component T S)}
    (hf : f ∈ (projectWalk hT S w).edges) :
    ∃ e, e ∈ w.edges ∧ e ∈ S ∧ Sym2.map (project T S) e = f := by
  classical
  induction w with
  | nil => simp [projectWalk] at hf
  | @cons a b c h w ih =>
    by_cases hm : s(a, b) ∈ S
    · simp only [projectWalk, dite_eq_left hm, Walk.edges_cons, List.mem_cons] at hf
      rcases hf with hf | hf
      · exact ⟨s(a, b), by simp, hm, hf.symm⟩
      · obtain ⟨e, he, heS, rfl⟩ := ih hf
        exact ⟨e, by simp [he], heS, rfl⟩
    · simp only [projectWalk, dite_eq_right hm, Walk.edges_copy] at hf
      obtain ⟨e, he, heS, rfl⟩ := ih hf
      exact ⟨e, by simp [he], heS, rfl⟩

open scoped Classical in
private theorem projectPath_keeps {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set (Sym2 V)} {u v : V} (w : T.Path u v) {e : Sym2 V}
    (he : e ∈ w.val.edges) (hm : e ∈ S) :
    Sym2.map (project T S) e ∈ (projectWalk hT S w.val).toPath.val.edges := by
  classical
  apply (path_uses_edge (contracted_isTree hT S) _ _).2
  rintro ⟨p⟩
  exact (path_uses_edge hT w e).1 he (liftPath hm p rfl rfl)

open scoped Classical in
private theorem projectPath_shares {V I : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set (Sym2 V)} {a b : I → V} (P : ∀ i, T.Path (a i) (b i))
    {i j : I}
    (h : ∃ f, f ∈ (projectWalk hT S (P i).val).toPath.val.edges ∧
      f ∈ (projectWalk hT S (P j).val).toPath.val.edges) :
    ∃ e, e ∈ (P i).val.edges ∧ e ∈ (P j).val.edges := by
  classical
  obtain ⟨f, hi, hj⟩ := h
  obtain ⟨e, hei, heS, hir⟩ := projectWalk_edges hT S _ (Walk.edges_toPath_subset_edges _ hi)
  obtain ⟨e', hej, he'S, hjr⟩ := projectWalk_edges hT S _ (Walk.edges_toPath_subset_edges _ hj)
  have eq := project_edge_injective hT ⟨(P i).val.edges_subset_edgeSet hei, heS⟩
    ⟨(P j).val.edges_subset_edgeSet hej, he'S⟩ (hir.trans hjr.symm)
  exact ⟨e, hei, eq ▸ hej⟩

private theorem small_host {i : EptGraphRecognitionInstance}
    (hw : WellFormed i) (h : EptGraphRecognitionFeasible i) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (a b : Fin i.1 → Fin m)
      (P : ∀ v, T.Walk (a v) (b v)), m ≤ i.2.length + 1 ∧
        EptGraphRecognition.IsEPTRepresentation (Graph i) T a b P := by
  classical
  obtain ⟨m, T, a, b, P, hT, hp, hG⟩ := h
  let W (v : Fin i.1) : T.Path (a v) (b v) := ⟨P v, hp v⟩
  have labeled (e : {e // e ∈ i.2.toFinset}) :
      ∃ f : Sym2 (Fin m),
        ∀ (u v : Fin i.1), (u.val, v.val) = e.val → f ∈ (P u).edges ∧ f ∈ (P v).edges := by
    have he := List.mem_toFinset.mp e.property
    obtain ⟨h₁, h₂, hn, _⟩ := hw.2 _ he
    let u : Fin i.1 := ⟨e.val.1, h₁⟩
    let v : Fin i.1 := ⟨e.val.2, h₂⟩
    have huv : u ≠ v := fun eq => hn (congrArg Fin.val eq)
    have hadj : (Graph i).Adj u v := ⟨huv, Or.inl he⟩
    obtain ⟨f, hf, hf'⟩ := (hG u v huv).1 hadj
    refine ⟨f, fun x y eq => ?_⟩
    have hxu : x = u := Fin.ext (congrArg Prod.fst eq)
    have hyv : y = v := Fin.ext (congrArg Prod.snd eq)
    exact ⟨hxu ▸ hf, hyv ▸ hf'⟩
  let S : Finset (Sym2 (Fin m)) := i.2.toFinset.attach.image fun e => (labeled e).choose
  let C := contracted T (S : Set (Sym2 (Fin m)))
  have hC : C.IsTree := contracted_isTree hT _
  let Q (v : Fin i.1) : C.Path (project T S (a v)) (project T S (b v)) :=
    (projectWalk hT (S : Set (Sym2 (Fin m))) (W v).val).toPath
  have covers (u v : Fin i.1) (he : (u.val, v.val) ∈ i.2) :
      ∃ f, f ∈ (Q u).val.edges ∧ f ∈ (Q v).val.edges := by
    let e : {e // e ∈ i.2.toFinset} := ⟨(u.val, v.val), List.mem_toFinset.mpr he⟩
    have hf := (labeled e).choose_spec u v rfl
    have hm : (labeled e).choose ∈ S := Finset.mem_image.mpr ⟨e, Finset.mem_attach _ _, rfl⟩
    exact ⟨_, projectPath_keeps hT (W u) hf.1 hm, projectPath_keeps hT (W v) hf.2 hm⟩
  have intersection (u v : Fin i.1) (hn : u ≠ v) :
      (Graph i).Adj u v ↔ ∃ f, f ∈ (Q u).val.edges ∧ f ∈ (Q v).val.edges := by
    constructor
    · rintro ⟨_, h | h⟩
      · exact covers u v h
      · obtain ⟨f, hv, hu⟩ := covers v u h
        exact ⟨f, hu, hv⟩
    · intro h
      exact (hG u v hn).2 (projectPath_shares hT W h)
  let r := Nat.card (Component T (S : Set (Sym2 (Fin m))))
  let e : Component T (S : Set (Sym2 (Fin m))) ≃ Fin r := (Finite.equivFin _)
  let iso := Iso.map e C
  have hs : S.card ≤ i.2.length := by
    have h₁ := Finset.card_image_le (s := i.2.toFinset.attach) (f := fun e => (labeled e).choose)
    simp only [Finset.card_attach] at h₁
    exact h₁.trans (List.toFinset_card_le _)
  refine ⟨r, _, _, _, fun v => (Q v).val.map iso.toHom, ?_,
    iso.isTree_iff.mp hC, fun v => (Q v).property.map iso.injective, ?_⟩
  · exact (contracted_card hT S).trans (Nat.add_le_add_right hs _)
  · intro u v hn
    rw [intersection u v hn]
    constructor
    · rintro ⟨f, hu, hv⟩
      exact ⟨Sym2.map iso.toHom f, by simpa only [Walk.edges_map] using List.mem_map_of_mem hu,
        by simpa only [Walk.edges_map] using List.mem_map_of_mem hv⟩
    · rintro ⟨f, hu, hv⟩
      simp only [Walk.edges_map, List.mem_map] at hu hv
      obtain ⟨g, hg, eqg⟩ := hu
      obtain ⟨k, hk, eqk⟩ := hv
      have eq : g = k := e.toEmbedding.sym2Map.injective (eqg.trans eqk.symm)
      exact ⟨g, hg, eq ▸ hk⟩

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit

private abbrev Arc := ℕ × ℕ
-- A child and its parent, with the list of labels on the child's side of the cut.
private abbrev HostRow := Arc × List ℕ
-- An input vertex and the labels of its two path endpoints.
private abbrev PathRow := ℕ × Arc
-- A center and two of its neighbors, with the side containing the first neighbor.
private abbrev SepRow := (ℕ × ℕ × ℕ) × List ℕ
private abbrev Certificate := List HostRow × List PathRow × List SepRow

private def linked (E : List Arc) (u v : ℕ) : Prop :=
  (u, v) ∈ E ∨ (v, u) ∈ E

private def node (H : List HostRow) (v : ℕ) : Prop :=
  v = 0 ∨ ∃ e ∈ H, e.1.1 = v

private def crosses (S : List ℕ) (p : Arc) : Prop :=
  ¬ (p.1 ∈ S ↔ p.2 ∈ S)

private def permitted (E : List Arc) (c x y v : ℕ) : Prop :=
  v ≠ c ∧ (v = x ∨ v = y ∨ ¬ linked E c v)

private def validHost (H : List HostRow) : Prop :=
  ∀ e ∈ H, e.1.2 < e.1.1 ∧ node H e.1.2 ∧ e.1.1 ∈ e.2 ∧ e.1.2 ∉ e.2 ∧
    ∀ d ∈ H, d.1 ≠ e.1 → (d.1.1 ∈ e.2 ↔ d.1.2 ∈ e.2)

private def validPaths (i : EptGraphRecognitionInstance) (H : List HostRow)
    (P : List PathRow) : Prop :=
  (∀ p ∈ P, p.1 < i.1 ∧ node H p.2.1 ∧ node H p.2.2) ∧
  (∀ e ∈ i.2, (∃ p ∈ P, p.1 = e.1) ∧ ∃ p ∈ P, p.1 = e.2) ∧
  ∀ p ∈ P, ∀ q ∈ P, p.1 ≠ q.1 →
    (linked i.2 p.1 q.1 ↔ ∃ e ∈ H, crosses e.2 p.2 ∧ crosses e.2 q.2)

private def separates (E : List Arc) (c x y : ℕ) (S : List ℕ) : Prop :=
  x ∈ S ∧ y ∉ S ∧ ∀ e ∈ E, permitted E c x y e.1 → permitted E c x y e.2 →
    (e.1 ∈ S ↔ e.2 ∈ S)

private def validSeparators (E : List Arc) (P : List PathRow) (C : List SepRow) : Prop :=
  ∀ t ∈ P, ∀ p ∈ P, ∀ q ∈ P,
    linked E t.1 p.1 → linked E t.1 q.1 → p.1 ≠ q.1 → ¬ linked E p.1 q.1 →
      ∃ r ∈ C, r.1 = (t.1, p.1, q.1) ∧ separates E t.1 p.1 q.1 r.2

private def check (i : EptGraphRecognitionInstance) (c : Certificate) : Prop :=
  WellFormed i ∧ validHost c.1 ∧ validPaths i c.1 c.2.1 ∧ validSeparators i.2 c.2.1 c.2.2

open scoped Classical in
private theorem polyCheck :
    PolyRaw (fun z : EptGraphRecognitionInstance × Certificate => decide (check z.1 z.2)) := by
  have imp (p q : Prop) [Decidable (p → q)] [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  simp only [check, WellFormed, validHost, validPaths, validSeparators, separates, permitted,
    linked, crosses, node, ← List.dedup_eq_self, ne_eq, List.decide_forall_mem,
    List.decide_exists_mem, Bool.decide_and, Bool.decide_or, imp, Bool.decide_iff_dist,
    Bool.beq_eq_decide_eq, decide_false, Bool.or_false, Bool.not_not]
  fun_prop

private theorem reach_agrees {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : ∀ {u v}, G.Adj u v → (u ∈ S ↔ v ∈ S)) {u v : V} (h : G.Reachable u v) :
    u ∈ S ↔ v ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons ha _ ih => exact (hS ha).trans ih

private def hostVertices (H : List HostRow) : Finset ℕ :=
  insert 0 (H.map fun e => e.1.1).toFinset

private theorem mem_hostVertices {H : List HostRow} {v : ℕ} :
    v ∈ hostVertices H ↔ node H v := by
  simp [hostVertices, node]

private abbrev HostVertex (H : List HostRow) := {v // v ∈ hostVertices H}

private def hostGraph (H : List HostRow) : SimpleGraph (HostVertex H) :=
  SimpleGraph.fromRel fun u v => ∃ e ∈ H, e.1 = (u.val, v.val)

private def hostSource {H : List HostRow} (e : HostRow) (h : e ∈ H) : HostVertex H :=
  ⟨e.1.1, mem_hostVertices.mpr (.inr ⟨e, h, rfl⟩)⟩

private def hostParent {H : List HostRow} (hH : validHost H) (e : HostRow) (h : e ∈ H) :
    HostVertex H :=
  ⟨e.1.2, mem_hostVertices.mpr (hH e h).2.1⟩

private theorem listed_host_edge {H : List HostRow} (hH : validHost H) (e : HostRow) (h : e ∈ H) :
    (hostGraph H).Adj (hostSource e h) (hostParent hH e h) :=
  ⟨fun eq => (Nat.ne_of_gt (hH e h).1) (congrArg Subtype.val eq), .inl ⟨e, h, rfl⟩⟩

private theorem host_adj_lifts {H : List HostRow} (hH : validHost H)
    {u v : HostVertex H} (h : (hostGraph H).Adj u v) :
    ∃ e, ∃ he : e ∈ H,
      s(u, v) = s(hostSource e he, hostParent hH e he) := by
  rcases h.2 with ⟨e, he, h⟩ | ⟨e, he, h⟩
  · exact ⟨e, he, Sym2.eq_iff.mpr (.inl
      ⟨Subtype.ext (congrArg Prod.fst h).symm, Subtype.ext (congrArg Prod.snd h).symm⟩)⟩
  · exact ⟨e, he, Sym2.eq_iff.mpr (.inr
      ⟨Subtype.ext (congrArg Prod.snd h).symm, Subtype.ext (congrArg Prod.fst h).symm⟩)⟩

private theorem host_cut_closed {H : List HostRow} (hH : validHost H)
    {e : HostRow} (he : e ∈ H) {u v : HostVertex H}
    (h : ((hostGraph H).deleteEdges {s(hostSource e he, hostParent hH e he)}).Adj u v) :
    u.val ∈ e.2 ↔ v.val ∈ e.2 := by
  obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp h
  obtain ⟨d, hd, hdEq⟩ := host_adj_lifts hH hadj
  have different : d.1 ≠ e.1 := by
    intro eq
    apply hne
    apply Set.mem_singleton_iff.mpr
    exact hdEq.trans (Sym2.eq_iff.mpr (.inl
      ⟨Subtype.ext (congrArg Prod.fst eq), Subtype.ext (congrArg Prod.snd eq)⟩))
  have hs := (hH e he).2.2.2.2 d hd different
  rcases Sym2.eq_iff.mp hdEq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
    exact hs
  · rw [h₁, h₂]
    exact hs.symm

private theorem host_isTree {H : List HostRow} (hH : validHost H) : (hostGraph H).IsTree := by
  let root : HostVertex H := ⟨0, mem_hostVertices.mpr (.inl rfl)⟩
  have reach (v : HostVertex H) : (hostGraph H).Reachable v root := by
    generalize hn : v.val = n
    induction n using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      rcases mem_hostVertices.mp v.property with hzero | ⟨e, he, eq⟩
      · have hv : v = root := Subtype.ext hzero
        exact hv.symm ▸ Reachable.refl root
      · have hv : hostSource e he = v := Subtype.ext eq
        have hstep := (listed_host_edge hH e he).reachable
        rw [hv] at hstep
        exact hstep.trans (ih e.1.2 (by rw [← hn, ← eq]; exact (hH e he).1) _ rfl)
  have : Nonempty (HostVertex H) := ⟨root⟩
  refine ⟨⟨fun u v => (reach u).trans (reach v).symm⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro u v h
  obtain ⟨e, he, eq⟩ := host_adj_lifts hH h
  rw [eq, isBridge_iff]
  intro hr
  have hcut := reach_agrees (S := {v : HostVertex H | v.val ∈ e.2})
    (fun edge => host_cut_closed hH he edge) hr
  exact (hH e he).2.2.2.1 (hcut.mp (hH e he).2.2.1)

private theorem cut_exact {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} {S : Set V} (hu : u ∈ S) (hv : v ∉ S)
    (closed : ∀ {a b}, (G.deleteEdges {s(u, v)}).Adj a b → (a ∈ S ↔ b ∈ S))
    (x y : V) : (G.deleteEdges {s(u, v)}).Reachable x y ↔ (x ∈ S ↔ y ∈ S) := by
  refine ⟨reach_agrees closed, fun heq => ?_⟩
  have hle : G ≤ G.deleteEdges {s(u, v)} ⊔ SimpleGraph.edge u v := by
    intro a b hab
    rw [sup_adj]
    by_cases hkeep : s(a, b) ∈ ({s(u, v)} : Set (Sym2 V))
    · right
      rw [edge_adj]
      exact ⟨Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hkeep), hab.ne⟩
    · exact .inl (deleteEdges_adj.mpr ⟨hab, hkeep⟩)
  have h := (StatMech.Lattice.reachable_sup_edge _ u v x y).mp ((hG x y).mono hle)
  rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h
  · exact (hv ((reach_agrees closed h₂).mpr (heq.mp ((reach_agrees closed h₁).mpr hu)))).elim
  · exact (hv ((reach_agrees closed h₁).mp (heq.mpr ((reach_agrees closed h₂).mp hu)))).elim

private theorem host_path_intersects {H : List HostRow} (hH : validHost H)
    {a b x y : HostVertex H} (p : (hostGraph H).Path a b) (q : (hostGraph H).Path x y) :
    (∃ f, f ∈ p.val.edges ∧ f ∈ q.val.edges) ↔
      ∃ e ∈ H, crosses e.2 (a.val, b.val) ∧ crosses e.2 (x.val, y.val) := by
  have cut (e : HostRow) (he : e ∈ H) {u v} (w : (hostGraph H).Path u v) :
      s(hostSource e he, hostParent hH e he) ∈ w.val.edges ↔ crosses e.2 (u.val, v.val) := by
    rw [path_uses_edge (host_isTree hH), crosses]
    rw [cut_exact (host_isTree hH).connected
      (S := {v : HostVertex H | v.val ∈ e.2}) (hH e he).2.2.1 (hH e he).2.2.2.1
      (fun h => host_cut_closed hH he h)]
    rfl
  constructor
  · rintro ⟨f, hp, hq⟩
    induction f using Sym2.ind with
    | h u v =>
      have h := (hostGraph H).mem_edgeSet.mp (p.val.edges_subset_edgeSet hp)
      obtain ⟨e, he, eq⟩ := host_adj_lifts hH h
      exact ⟨e, he, (cut e he p).mp (eq ▸ hp), (cut e he q).mp (eq ▸ hq)⟩
  · rintro ⟨e, he, hp, hq⟩
    exact ⟨_, (cut e he p).mpr hp, (cut e he q).mpr hq⟩

private theorem adj_iff_linked {i : EptGraphRecognitionInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ linked i.2 u.val v.val := Iff.rfl

private theorem linked_ne {i : EptGraphRecognitionInstance} (hw : WellFormed i)
    {u v : ℕ} (h : linked i.2 u v) : u ≠ v := by
  rcases h with h | h
  · exact (hw.2 _ h).2.2.1
  · exact (hw.2 _ h).2.2.1.symm

private theorem permitted_iff {i : EptGraphRecognitionInstance} (hw : WellFormed i)
    (c x y v : Fin i.1) :
    permitted i.2 c.val x.val y.val v.val ↔ v ∈ allowed (Graph i) c x y := by
  have adj (a b : Fin i.1) : linked i.2 a.val b.val ↔ (Graph i).Adj a b :=
    ⟨fun h => ⟨fun eq => linked_ne hw h (congrArg Fin.val eq), h⟩, fun h => h.2⟩
  simp only [permitted, allowed, Set.mem_ofPred_eq, adj, ne_eq, Fin.ext_iff]

private theorem paths_sound {i : EptGraphRecognitionInstance} {H : List HostRow}
    {P : List PathRow} (hH : validHost H) (hP : validPaths i H P) :
    EptGraphRecognitionFeasible i := by
  classical
  have row (v : Fin i.1) : ∃ p : Arc, node H p.1 ∧ node H p.2 ∧
      ((∃ r ∈ P, r.1 = v.val) → (v.val, p) ∈ P) ∧
      ((¬ ∃ r ∈ P, r.1 = v.val) → p.1 = p.2) := by
    by_cases h : ∃ r ∈ P, r.1 = v.val
    · obtain ⟨r, hr, hrv⟩ := h
      refine ⟨r.2, (hP.1 r hr).2.1, (hP.1 r hr).2.2, fun _ => ?_, fun hn => ?_⟩
      · simpa only [← hrv, Prod.mk.eta] using hr
      · exact (hn ⟨r, hr, hrv⟩).elim
    · exact ⟨(0, 0), .inl rfl, .inl rfl, fun hh => (h hh).elim, fun _ => rfl⟩
  let R (v : Fin i.1) := (row v).choose
  let a (v : Fin i.1) : HostVertex H := ⟨(R v).1, mem_hostVertices.mpr (row v).choose_spec.1⟩
  let b (v : Fin i.1) : HostVertex H := ⟨(R v).2, mem_hostVertices.mpr (row v).choose_spec.2.1⟩
  let W (v : Fin i.1) : (hostGraph H).Path (a v) (b v) :=
    (Classical.choice ((host_isTree hH).connected (a v) (b v))).toPath
  have intersection (u v : Fin i.1) (hn : u ≠ v) :
      (Graph i).Adj u v ↔ ∃ f, f ∈ (W u).val.edges ∧ f ∈ (W v).val.edges := by
    rw [host_path_intersects hH, adj_iff_linked, and_iff_right hn]
    change linked i.2 u.val v.val ↔ ∃ e ∈ H, crosses e.2 (R u) ∧ crosses e.2 (R v)
    constructor
    · intro hl
      have hr : (∃ r ∈ P, r.1 = u.val) ∧ (∃ r ∈ P, r.1 = v.val) := by
        rcases hl with he | he
        · exact hP.2.1 _ he
        · exact (hP.2.1 _ he).symm
      exact (hP.2.2 _ ((row u).choose_spec.2.2.1 hr.1) _
        ((row v).choose_spec.2.2.1 hr.2) (Fin.val_injective.ne hn)).mp hl
    · intro hr
      obtain ⟨e, he, hu, hv⟩ := hr
      have belongs (w : Fin i.1) (hc : crosses e.2 (R w)) : (w.val, R w) ∈ P := by
        apply (row w).choose_spec.2.2.1
        by_contra heq
        exact hc (by rw [(row w).choose_spec.2.2.2 heq])
      exact (hP.2.2 _ (belongs u hu) _ (belongs v hv) (Fin.val_injective.ne hn)).mpr
        ⟨e, he, hu, hv⟩
  let r := Nat.card (HostVertex H)
  let e : HostVertex H ≃ Fin r := Finite.equivFin _
  let iso := Iso.map e (hostGraph H)
  refine ⟨r, _, _, _, fun v => (W v).val.map iso.toHom, iso.isTree_iff.mp (host_isTree hH),
    fun v => (W v).property.map iso.injective, ?_⟩
  intro u v hn
  rw [intersection u v hn]
  simp only [Walk.edges_map]
  constructor
  · rintro ⟨f, hu, hv⟩
    exact ⟨_, List.mem_map_of_mem hu, List.mem_map_of_mem hv⟩
  · rintro ⟨f, hu, hv⟩
    obtain ⟨e', he', eqe⟩ := List.mem_map.mp hu
    obtain ⟨g', hg', eqg⟩ := List.mem_map.mp hv
    have eq : e' = g' := e.toEmbedding.sym2Map.injective (eqe.trans eqg.symm)
    exact ⟨e', he', eq ▸ hg'⟩

private theorem separators_sound {i : EptGraphRecognitionInstance} {H : List HostRow}
    {P : List PathRow} {C : List SepRow} (hw : WellFormed i) (hP : validPaths i H P)
    (hC : validSeparators i.2 P C) :
    ∀ k, 4 ≤ k → ¬ (cycleGraph k).IsIndContained (Graph i) := by
  apply no_holes_of_separation
  intro c x y hx hy hn hxy
  have rows {u v : Fin i.1} (h : (Graph i).Adj u v) :
      (∃ p ∈ P, p.1 = u.val) ∧ (∃ p ∈ P, p.1 = v.val) := by
    rcases h.2 with h | h
    · exact hP.2.1 _ h
    · exact (hP.2.1 _ h).symm
  obtain ⟨⟨t, ht, htc⟩, ⟨p, hp, hpx⟩⟩ := rows hx
  obtain ⟨q, hq, hqy⟩ := (rows hy).2
  have hn' : ¬ linked i.2 x.val y.val := fun h => hxy ⟨hn, h⟩
  have he := hC t ht p hp q hq
  rw [htc, hpx, hqy] at he
  obtain ⟨r, _, _, hleft, hright, hc⟩ := he hx.2 hy.2 (Fin.val_injective.ne hn) hn'
  refine ⟨{v | v.val ∈ r.2}, hleft, hright, ?_⟩
  intro u v hu hv huv
  have hu' := (permitted_iff hw c x y u).mpr hu
  have hv' := (permitted_iff hw c x y v).mpr hv
  rcases huv.2 with h | h
  · exact hc _ h hu' hv'
  · exact (hc _ h hv' hu').symm

private theorem host_complete {m B : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (hm : m ≤ B) :
    ∃ H : List HostRow, ∃ label : Fin m → ℕ,
      validHost H ∧ (∀ u, node H (label u)) ∧ (∀ u, (bitEncode (label u)).length ≤ B * (B + 1)) ∧
      (bitEncode H).length ≤ B * (20 * (B + 1) ^ 3) ∧
      ∀ {a b x y} (p : T.Path a b) (q : T.Path x y),
        (∃ f, f ∈ p.val.edges ∧ f ∈ q.val.edges) ↔
          ∃ e ∈ H, crosses e.2 (label a, label b) ∧ crosses e.2 (label x, label y) := by
  classical
  have mpos := Fin.pos_iff_nonempty.mpr hT.connected.nonempty
  let root : Fin m := ⟨0, mpos⟩
  let depth := T.dist root
  have chooseParent (x : Fin m) : ∃ y : Fin m,
      x ≠ root → T.Adj x y ∧ depth y + 1 = depth x := by
    by_cases hx : x = root
    · exact ⟨root, fun h => (h hx).elim⟩
    obtain ⟨y, hy⟩ := exists_parent hT.connected hx
    exact ⟨y, fun _ => hy⟩
  let parent (x : Fin m) := (chooseParent x).choose
  have hp (x : Fin m) (hx : x ≠ root) : T.Adj x (parent x) ∧ depth (parent x) + 1 = depth x :=
    (chooseParent x).choose_spec hx
  let span : SimpleGraph (Fin m) := SimpleGraph.fromRel fun x y => x ≠ root ∧ parent x = y
  have step (x : Fin m) (hx : x ≠ root) : span.Adj x (parent x) :=
    ⟨(hp x hx).1.ne, .inl ⟨hx, rfl⟩⟩
  have span_eq : span = T := by
    have connected (x : Fin m) : span.Reachable x root := by
      generalize hh : depth x = n
      induction n using Nat.strong_induction_on generalizing x with
      | ind n ih =>
        by_cases hx : x = root
        · exact hx ▸ Reachable.refl _
        exact (step x hx).reachable.trans (ih _ (by have := (hp x hx).2; omega) _ rfl)
    have : Nonempty (Fin m) := ⟨root⟩
    refine (isTree_iff_minimal_connected.mp hT).eq_of_le
      ⟨fun x y => (connected x).trans (connected y).symm⟩ ?_
    intro u v h
    rcases h.2 with ⟨hn, rfl⟩ | ⟨hn, rfl⟩
    · exact (hp u hn).1
    · exact (hp v hn).1.symm
  let label (x : Fin m) := depth x * m + x.val
  have root_label : label root = 0 := by simp [label, depth, root]
  have order {a b : Fin m} (h : depth a < depth b) : label a < label b := by
    have hh := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
    have ha := a.isLt
    simp only [Nat.succ_mul] at hh
    dsimp [label]
    omega
  have label_inj : Function.Injective label := by
    intro a b h
    rcases lt_trichotomy (depth a) (depth b) with hlt | he | hgt
    · exact ((order hlt).ne h).elim
    · apply Fin.ext
      dsimp [label] at h
      rw [he] at h
      omega
    · exact ((order hgt).ne h.symm).elim
  have depth_le (x : Fin m) : depth x ≤ m := by
    obtain ⟨w, hw⟩ := (hT.connected root x).exists_walk_length_eq_dist
    have hh := (w.isPath_of_length_eq_dist hw).support_nodup.length_le_card
    rw [Walk.length_support, Fintype.card_fin, hw] at hh
    exact (Nat.le_succ _).trans hh
  have label_size (x : Fin m) : (bitEncode (label x)).length ≤ B * (B + 1) := by
    rw [BinaryNatEncoding.length_bitEncode]
    refine (size_le_self _).trans ?_
    have h₁ := Nat.mul_le_mul (depth_le x) (le_refl m)
    have h₂ := Nat.mul_le_mul hm (Nat.succ_le_succ hm)
    have hx := x.isLt
    simp only [Nat.mul_succ] at h₂ ⊢
    dsimp [label]
    omega
  let cut (x : Fin m) := T.deleteEdges {s(x, parent x)}
  let side (x : Fin m) : List ℕ :=
    ((Finset.univ.filter fun u => (cut x).Reachable x u).toList.map label)
  have side_iff (x u : Fin m) : label u ∈ side x ↔ (cut x).Reachable x u := by
    simp [side, label_inj.eq_iff]
  let row (x : Fin m) : HostRow := ((label x, label (parent x)), side x)
  let H := ((Finset.univ.erase root).toList.map row)
  have mem_row (x : Fin m) (hx : x ≠ root) : row x ∈ H :=
    List.mem_map.mpr ⟨x, by simpa using hx, rfl⟩
  have represented : ∀ x, node H (label x) := by
    intro x
    by_cases hx : x = root
    · exact .inl (hx ▸ root_label)
    · exact .inr ⟨row x, mem_row x hx, rfl⟩
  have closed (x : Fin m) {u v : Fin m} (h : (cut x).Adj u v) :
      (cut x).Reachable x u ↔ (cut x).Reachable x v :=
    ⟨fun hu => hu.trans h.reachable, fun hv => hv.trans h.symm.reachable⟩
  refine ⟨H, label, ?_, represented, label_size, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    have hx' : x ≠ root := by simpa using hx
    have hpx : label (parent x) < label x := order (by have := (hp x hx').2; omega)
    refine ⟨hpx, represented _, (side_iff x x).mpr (Reachable.refl _),
      fun h => bridge hT (hp x hx').1 ((side_iff x _).mp h), ?_⟩
    intro d hd hne
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
    have hy' : y ≠ root := by simpa using hy
    have hpy : label (parent y) < label y := order (by have := (hp y hy').2; omega)
    have hd' : (cut x).Adj y (parent y) := by
      refine deleteEdges_adj.mpr ⟨(hp y hy').1, ?_⟩
      intro heq
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact hne (Prod.ext (congrArg label e₁) (congrArg label e₂))
      · rw [e₂, e₁] at hpy
        exact hpx.asymm hpy
    exact (side_iff x y).trans ((closed x hd').trans (side_iff x _).symm)
  · have hH : H.length ≤ B := by
      simpa [H, Finset.length_toList] using
        (Finset.card_le_univ (s := Finset.univ.erase root)).trans (by simpa using hm)
    have hside (x : Fin m) : (side x).length ≤ B := by
      simpa [side, Finset.length_toList] using
        (Finset.card_le_univ (s := Finset.univ.filter fun u => (cut x).Reachable x u)).trans
          (by simpa using hm)
    have payload (e : HostRow) (he : e ∈ H) :
        (bitEncode e).length ≤ 8 * (B + 1) ^ 3 := by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
      have hs := length_bitEncode_list_le (l := side x) (m := B * (B + 1)) (by
        intro u hu
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
        exact label_size v)
      have hl := hs.trans (Nat.mul_le_mul_right _ (hside x))
      have ha := label_size x
      have hb := label_size (parent x)
      simp only [row, length_bitEncode_prod]
      nlinarith
    have h := (length_bitEncode_list_le payload).trans (Nat.mul_le_mul_right _ hH)
    refine h.trans (Nat.mul_le_mul_left _ ?_)
    have := Nat.one_le_pow 3 (B + 1) (by omega)
    omega
  · intro a b u v p q
    have cross (x : Fin m) (hx : x ≠ root) {a b : Fin m} (w : T.Path a b) :
        s(x, parent x) ∈ w.val.edges ↔ crosses (side x) (label a, label b) := by
      rw [path_uses_edge hT, crosses]
      change ¬ (cut x).Reachable a b ↔ _
      rw [cut_exact hT.connected (S := {z | (cut x).Reachable x z}) (Reachable.refl _)
        (bridge hT (hp x hx).1) (fun h => closed x h) a b]
      simp only [Set.mem_ofPred_eq, side_iff]
    constructor
    · rintro ⟨e, he, he'⟩
      induction e using Sym2.ind with
      | h r s =>
        have hadj := T.mem_edgeSet.mp (p.val.edges_subset_edgeSet he)
        rw [← span_eq] at hadj
        rcases hadj.2 with ⟨hr, hrs⟩ | ⟨hs, hsr⟩
        · exact ⟨row r, mem_row r hr, (cross r hr p).mp (hrs.symm ▸ he),
            (cross r hr q).mp (hrs.symm ▸ he')⟩
        · rw [Sym2.eq_swap] at he he'
          exact ⟨row s, mem_row s hs, (cross s hs p).mp (hsr.symm ▸ he),
            (cross s hs q).mp (hsr.symm ▸ he')⟩
    · rintro ⟨e, he, hpe, hqe⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      have hx' : x ≠ root := by simpa using hx
      exact ⟨s(x, parent x), (cross x hx' p).mpr hpe, (cross x hx' q).mpr hqe⟩

private def reachedSide {V : Type*} (G : SimpleGraph V) (c x y v : V) : Prop :=
  ∃ (hx : x ∈ allowed G c x y) (hv : v ∈ allowed G c x y),
    (G.induce (allowed G c x y)).Reachable ⟨x, hx⟩ ⟨v, hv⟩

private theorem reachedSide_congr {V : Type*} {G : SimpleGraph V} {c x y u v : V}
    (hu : u ∈ allowed G c x y) (hv : v ∈ allowed G c x y) (hadj : G.Adj u v) :
    reachedSide G c x y u ↔ reachedSide G c x y v := by
  have h : (G.induce (allowed G c x y)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
  exact ⟨fun ⟨hx, _, hr⟩ => ⟨hx, hv, hr.trans h.reachable⟩,
    fun ⟨hx, _, hr⟩ => ⟨hx, hu, hr.trans h.symm.reachable⟩⟩

private theorem certificates {i : EptGraphRecognitionInstance} (hw : WellFormed i)
    (hf : EptChordalGraphRecognitionFeasible i) :
    ∃ H : List HostRow, ∃ P : List PathRow, ∃ C : List SepRow,
      validHost H ∧ validPaths i H P ∧ validSeparators i.2 P C ∧
      (bitEncode H).length ≤ 20 * ((bitEncode i).length + 2) ^ 4 ∧
      (bitEncode P).length ≤ 40 * ((bitEncode i).length + 2) ^ 4 ∧
      (bitEncode C).length ≤ 800 * ((bitEncode i).length + 2) ^ 6 := by
  classical
  obtain ⟨m, T, a, b, W, hm, hTree, hW, hEpt⟩ := small_host hw hf.2
  have hinput := length_bitEncode_prod i
  rw [BinaryNatEncoding.length_bitEncode] at hinput
  have hlen := length_le_length_bitEncode i.2
  let B := (bitEncode i).length + 1
  have hmB : m ≤ B := by omega
  obtain ⟨H, label, hH, hnode, hlabel, hHlen, hshare⟩ := host_complete hTree hmB
  let raw := i.2.flatMap fun e => [e.1, e.2]
  have rawLen : raw.length = 2 * i.2.length := by
    simp [raw, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
  have occurs (u : ℕ) : u ∈ raw ↔ ∃ e ∈ i.2, u = e.1 ∨ u = e.2 := by
    simp [raw, List.mem_flatMap]
  have rawRange (u : {u // u ∈ raw}) : u.val < i.1 := by
    obtain ⟨e, he', heq | heq⟩ := (occurs u.val).mp u.property
    · exact heq ▸ (hw.2 _ he').1
    · exact heq ▸ (hw.2 _ he').2.1
  let U : List (Fin i.1) := raw.attach.map fun u => ⟨u.val, rawRange u⟩
  have memU (u : Fin i.1) : u ∈ U ↔ u.val ∈ raw := by
    constructor
    · intro hu
      obtain ⟨v, _, eq⟩ := List.mem_map.mp hu
      exact (congrArg Fin.val eq) ▸ v.property
    · intro hu
      exact List.mem_map.mpr ⟨⟨u.val, hu⟩, List.mem_attach _ _, Fin.ext rfl⟩
  have uLen : U.length ≤ 2 * B := by
    simp only [U, List.length_map, List.length_attach, rawLen]
    omega
  have labelLen (u : Fin i.1) : (bitEncode u.val).length ≤ B := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size u.isLt.le).trans (by omega)
  let pRow (v : Fin i.1) : PathRow := (v.val, (label (a v), label (b v)))
  let P := U.map pRow
  let side (r : Fin i.1 × Fin i.1 × Fin i.1) : List ℕ :=
    (U.filter fun v => decide (reachedSide (Graph i) r.1 r.2.1 r.2.2 v)).map Fin.val
  have inSide (r : Fin i.1 × Fin i.1 × Fin i.1) (v : Fin i.1) :
      v.val ∈ side r ↔ v ∈ U ∧ reachedSide (Graph i) r.1 r.2.1 r.2.2 v := by
    simp [side, Fin.val_injective.eq_iff]
  let sRow (r : Fin i.1 × Fin i.1 × Fin i.1) : SepRow :=
    ((r.1.val, r.2.1.val, r.2.2.val), side r)
  let triples := U.flatMap fun u => U.flatMap fun v => U.map fun w => (u, v, w)
  let C := triples.map sRow
  have tuple_mem {r : Fin i.1 × Fin i.1 × Fin i.1} :
      r ∈ triples ↔ r.1 ∈ U ∧ r.2.1 ∈ U ∧ r.2.2 ∈ U := by
    rcases r with ⟨u, v, w⟩
    simp [triples, List.mem_flatMap, Prod.mk.injEq]
  refine ⟨H, P, C, hH, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨v.isLt, hnode _, hnode _⟩
    · intro e he'
      have h := hw.2 _ he'
      let u : Fin i.1 := ⟨e.1, h.1⟩
      let v : Fin i.1 := ⟨e.2, h.2.1⟩
      exact ⟨⟨pRow u, List.mem_map_of_mem ((memU u).mpr
        ((occurs _).mpr ⟨e, he', .inl rfl⟩)), rfl⟩,
        ⟨pRow v, List.mem_map_of_mem ((memU v).mpr
          ((occurs _).mpr ⟨e, he', .inr rfl⟩)), rfl⟩⟩
    · intro p hp q hq hn
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
      have huv : u ≠ v := fun eq => hn (congrArg Fin.val eq)
      exact (Iff.symm (and_iff_right huv)).trans
        ((hEpt u v huv).trans (hshare (⟨W u, hW u⟩ : T.Path (a u) (b u))
          (⟨W v, hW v⟩ : T.Path (a v) (b v))))
  · intro t ht p hp q hq hl hr hn hxy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    let r := (c, u, v)
    have hl' : (Graph i).Adj c u :=
      ⟨fun eq => linked_ne hw hl (congrArg Fin.val eq), hl⟩
    have hr' : (Graph i).Adj c v :=
      ⟨fun eq => linked_ne hw hr (congrArg Fin.val eq), hr⟩
    refine ⟨sRow r, List.mem_map_of_mem (tuple_mem.mpr ⟨hc, hu, hv⟩), rfl, ?_, ?_, ?_⟩
    · exact (inSide r u).mpr ⟨hu, ⟨⟨hl'.ne.symm, .inl rfl⟩, _, Reachable.refl _⟩⟩
    · intro h
      obtain ⟨_, _, _, hr⟩ := (inSide r v).mp h
      obtain ⟨k, hk, hh⟩ := hole_of_reachable hl' hr'
        (fun eq => hn (congrArg Fin.val eq)) (fun h => hxy h.2) hr
      exact hf.1 k hk hh
    · intro e he' ha hb
      have hh := hw.2 _ he'
      let x : Fin i.1 := ⟨e.1, hh.1⟩
      let y : Fin i.1 := ⟨e.2, hh.2.1⟩
      have hxU : x ∈ U := (memU x).mpr ((occurs _).mpr ⟨e, he', .inl rfl⟩)
      have hyU : y ∈ U := (memU y).mpr ((occurs _).mpr ⟨e, he', .inr rfl⟩)
      have hAdj : (Graph i).Adj x y := ⟨fun eq => hh.2.2.1 (congrArg Fin.val eq), .inl he'⟩
      change x.val ∈ side r ↔ y.val ∈ side r
      simp only [inSide, hxU, hyU, true_and]
      exact reachedSide_congr ((permitted_iff hw c u v x).mp ha)
        ((permitted_iff hw c u v y).mp hb) hAdj
  · change (bitEncode H).length ≤ 20 * (B + 1) ^ 4
    calc
      _ ≤ B * (20 * (B + 1) ^ 3) := hHlen
      _ ≤ (B + 1) * (20 * (B + 1) ^ 3) := Nat.mul_le_mul_right _ (Nat.le_succ B)
      _ = _ := by ring
  · have hpLen : P.length ≤ 2 * B := by simpa [P] using uLen
    have rowLen (p : PathRow) (hp : p ∈ P) : (bitEncode p).length ≤ 8 * (B + 1) ^ 2 := by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
      have hs := labelLen v
      have ha := hlabel (a v)
      have hb := hlabel (b v)
      simp only [pRow, length_bitEncode_prod]
      nlinarith
    have h := (length_bitEncode_list_le rowLen).trans (Nat.mul_le_mul_right _ hpLen)
    change (bitEncode P).length ≤ 40 * (B + 1) ^ 4
    exact h.trans (by nlinarith)
  · have hcLen : C.length ≤ (2 * B) ^ 3 := by
      have heq : C.length = U.length ^ 3 := by
        simp [C, triples, List.length_flatMap, List.map_const', List.sum_replicate,
          pow_succ, Nat.mul_comm]
      rw [heq]
      exact Nat.pow_le_pow_left uLen _
    have rowLen (p : SepRow) (hp : p ∈ C) : (bitEncode p).length ≤ 40 * (B + 1) ^ 2 := by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
      have hb₁ := labelLen r.1
      have hb₂ := labelLen r.2.1
      have hb₃ := labelLen r.2.2
      have hsLen : (side r).length ≤ 2 * B := by
        dsimp only [side]
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans uLen
      have hs := length_bitEncode_list_le (l := side r) (m := B) (by
        intro u hu
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
        exact labelLen v)
      have hb := hs.trans (Nat.mul_le_mul_right _ hsLen)
      simp only [sRow, length_bitEncode_prod]
      nlinarith
    have h := (length_bitEncode_list_le rowLen).trans (Nat.mul_le_mul_right _ hcLen)
    change (bitEncode C).length ≤ 800 * (B + 1) ^ 6
    exact h.trans (by nlinarith)

open FrameLoop in
/-- **RECOGNITION OF EPT ∩ CHORDAL GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem eptChordalGraphRecognition_mem_NP :
    eptChordalGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ EptChordalGraphRecognitionFeasible i)
    ?_ ?_ ?_ ?_ ?_ polyCheck ?_ (Polynomial.C 1024 * (Polynomial.X + Polynomial.C 2) ^ 6) ?_
  · exact polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  · exact polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  · repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  · repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  · intro x
    cases hx : bitDecode (α := EptGraphRecognitionInstance) x <;>
      simp [eptChordalGraphRecognitionDec, hx]
  · intro i c h
    obtain ⟨hw, hH, hP, hC⟩ := of_decide_eq_true h
    exact ⟨hw, separators_sound hw hP hC, paths_sound hH hP⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨H, P, C, hH, hP, hC, lenH, lenP, lenC⟩ := certificates hw hf
    refine ⟨(H, P, C), decide_eq_true ⟨hw, hH, hP, hC⟩, ?_⟩
    generalize (bitEncode i).length = n at lenH lenP lenC ⊢
    have hpow : (n + 2) ^ 4 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hpos : 1 ≤ (n + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
    simp only [length_bitEncode_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    omega

end MetaMathlibExt.Complexity.NPComplete.EptChordalGraphRecognition
