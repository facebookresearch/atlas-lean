/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EptGraphRecognitionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to EPT graph recognition

Starting with the three-color instances of `GraphColoring.Hardness`, make a clique of
edge witnesses and an independent set of endpoint markers. A coloring gives a tree with
three spokes. Conversely, subtree Helly gives a common vertex of the clique paths. The
sets of incident edges they use either share an edge or are pairs from three spokes.
Private witnesses force the markers of adjacent input vertices onto different arms of
their shared witness path, giving a proper coloring.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EptGraphRecognition

open SimpleGraph Cslib.Complexity.Karp

private def Meet {α : Type} (L M : List α) : Prop := ∃ e ∈ L, e ∈ M

private theorem Meet.symm {α : Type} {L M : List α} (h : Meet L M) : Meet M L := by
  obtain ⟨e, he, he'⟩ := h
  exact ⟨e, he', he⟩

section Tree

variable {V : Type} {T : SimpleGraph V} {r : V}

private structure Route (T : SimpleGraph V) where
  a : V
  b : V
  walk : T.Walk a b
  path : walk.IsPath

private abbrev Route.edges (p : Route T) := p.walk.edges

private structure Arm (T : SimpleGraph V) (r : V) where
  tip : V
  walk : T.Walk r tip
  path : walk.IsPath

private abbrev Arm.edges (p : Arm T r) := p.walk.edges
private def Arm.spoke (p : Arm T r) := s(r, p.walk.snd)

-- The part of a path up to an edge ends at one of its two endpoints.
private theorem edge_prefix {a b : V} (p : T.Walk a b) {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ x ∈ e, ∃ (q : T.Walk a x) (w : T.Walk x b), p = q.append w ∧ e ∈ q.edges := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj := p.adj_of_mem_edges he
    rcases (Walk.isSubwalk_toWalk_iff_mem_edges hadj).mpr he with
      ⟨q, w, h⟩ | ⟨q, w, h⟩
    · exact ⟨v, Sym2.mem_mk_right .., _, w, h, by simp⟩
    · exact ⟨u, Sym2.mem_mk_left .., _, w, h, by simp⟩

-- Reach any vertex of a walk from any other without introducing new edges.
private theorem within {a b x y : V} (p : T.Walk a b) (hx : x ∈ p.support) (hy : y ∈ p.support) :
    ∃ q : T.Walk x y, q.edges ⊆ p.edges := by
  classical
  refine ⟨(p.takeUntil x hx).reverse.append (p.takeUntil y hy), ?_⟩
  intro e he
  simp only [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he
  exact he.elim (fun h => p.edges_takeUntil_subset_edges hx h)
    (fun h => p.edges_takeUntil_subset_edges hy h)

-- A route through the root followed by an intersecting route can reach all of the latter.
private theorem via {a b : V} (p : T.Walk a b) (hr : r ∈ p.support) (s : Route T)
    (h : Meet p.edges s.edges) {e : Sym2 V} (he : e ∈ s.edges) (x : V) (hx : x ∈ e) :
    ∃ q : T.Walk r x, q.edges ⊆ p.edges ++ s.edges := by
  obtain ⟨f, hf, hf'⟩ := h
  obtain ⟨z, hz⟩ : ∃ z, z ∈ f := by
    induction f using Sym2.ind with | _ u v => exact ⟨u, Sym2.mem_mk_left ..⟩
  obtain ⟨q, hq⟩ := within p hr (Walk.mem_support_of_mem_edges hf hz)
  obtain ⟨w, hw⟩ := within s.walk (Walk.mem_support_of_mem_edges hf' hz)
    (Walk.mem_support_of_mem_edges he hx)
  refine ⟨q.append w, ?_⟩
  rw [Walk.edges_append]
  exact fun _ h => List.mem_append.mpr ((List.mem_append.mp h).imp (fun h => hq h) (fun h => hw h))

-- Tree uniqueness forces the entire prefix up to the meeting edge into the two routes.
private theorem Arm.prefix (p : Arm T r) (ht : T.IsTree) {e : Sym2 V} (he : e ∈ p.edges)
    {L : List (Sym2 V)} (h : ∀ x ∈ e, ∃ w : T.Walk r x, w.edges ⊆ L) :
    ∃ l, l <+: p.edges ∧ e ∈ l ∧ l ⊆ L := by
  classical
  obtain ⟨x, hx, q, t, hq, hmem⟩ := edge_prefix p.walk he
  obtain ⟨w, hw⟩ := h x hx
  have hp := p.path
  rw [hq] at hp
  have hqw : q = w.toPath.val := congrArg Subtype.val
    ((ht.isAcyclic.subsingleton_path r x).elim ⟨q, hp.of_append_left⟩ w.toPath)
  refine ⟨q.edges, ?_, hmem, ?_⟩
  · rw [Arm.edges, hq, Walk.edges_append]
    exact List.prefix_append ..
  · rw [hqw]
    exact fun _ h => hw (w.edges_toPath_subset_edges h)

private theorem Arm.first (p : Arm T r) {e : Sym2 V} {l : List (Sym2 V)}
    (h : l <+: p.edges) (he : e ∈ l) : p.spoke ∈ l := by
  obtain ⟨x, p, _⟩ := p
  cases p with
  | nil => exact absurd (h.subset he) (by simp [edges])
  | cons h' p =>
    change l <+: _ :: p.edges at h
    cases l with
    | nil => simp at he
    | cons a l =>
      obtain ⟨w, hw⟩ := h
      simp only [List.cons_append, List.cons.injEq] at hw
      apply List.mem_cons.mpr
      left
      simpa [spoke, Walk.snd, Dart.edge] using hw.1.symm

private theorem Arm.spoke_mem (p : Arm T r) {e : Sym2 V} (he : e ∈ p.edges) :
    p.spoke ∈ p.edges := p.first (List.prefix_refl _) he

private theorem Arm.same_spoke (p q : Arm T r) (ht : T.IsTree) (h : Meet p.edges q.edges) :
    p.spoke = q.spoke := by
  obtain ⟨e, he, hf⟩ := h
  obtain ⟨l, hl, hel, hsub⟩ := p.prefix ht he fun x hx =>
    within q.walk q.walk.start_mem_support (Walk.mem_support_of_mem_edges hf hx)
  exact congrArg (fun t => s(r, t)) (q.path.eq_snd_of_mem_edges (hsub (p.first hl hel)))

private theorem Arm.spoke_in (p q : Arm T r) (ht : T.IsTree) (s : Route T)
    (hp : Meet p.edges s.edges) (hq : Meet q.edges s.edges) (hne : p.spoke ≠ q.spoke) :
    p.spoke ∈ s.edges := by
  obtain ⟨e, he, hf⟩ := hp
  obtain ⟨l, hl, hel, hsub⟩ := p.prefix ht he (via q.walk q.walk.start_mem_support s hq hf)
  refine (List.mem_append.mp (hsub (p.first hl hel))).resolve_left fun hm => hne ?_
  exact p.same_spoke q ht ⟨_, p.spoke_mem he, hm⟩

-- A single arm cannot reach two disjoint markers with separate private witnesses:
-- whichever meeting comes first would also lie on the route to the other marker.
private theorem Arm.separate (p : Arm T r) (ht : T.IsTree) (s t i j : Route T)
    (hi : r ∈ i.walk.support) (hj : r ∈ j.walk.support)
    (his : Meet i.edges s.edges) (hjt : Meet j.edges t.edges)
    (hit : ¬Meet i.edges t.edges) (hjs : ¬Meet j.edges s.edges) (hst : ¬Meet s.edges t.edges)
    (hs : Meet p.edges s.edges) (ht' : Meet p.edges t.edges) : False := by
  obtain ⟨e, he, hes⟩ := hs
  obtain ⟨f, hf, hft⟩ := ht'
  obtain ⟨l, hl, hel, hsub⟩ := p.prefix ht he (via i.walk hi s his hes)
  obtain ⟨m, hm, hfm, hsub'⟩ := p.prefix ht hf (via j.walk hj t hjt hft)
  rcases List.prefix_or_prefix_of_prefix hl hm with h | h
  · rcases List.mem_append.mp (hsub' (h.subset hel)) with h' | h'
    · exact hjs ⟨_, h', hes⟩
    · exact hst ⟨_, hes, h'⟩
  · rcases List.mem_append.mp (hsub (h.subset hfm)) with h' | h'
    · exact hit ⟨_, h', hft⟩
    · exact hst ⟨_, h', hft⟩

private theorem Route.split (k : Route T) (hr : r ∈ k.walk.support) :
    ∃ A : Bool → Arm T r, (∀ e, e ∈ k.edges ↔ ∃ b, e ∈ (A b).edges) ∧
      (∀ b c e, e ∈ (A b).edges → e ∈ (A c).edges → b = c) := by
  obtain ⟨p, q, hp, hq, h⟩ := k.path.mem_support_iff_exists_append.mp hr
  have nd := k.path.isTrail.edges_nodup
  rw [h, Walk.edges_append, List.nodup_append] at nd
  refine ⟨fun b => if b then ⟨_, p.reverse, hp.reverse⟩ else ⟨_, q, hq⟩, ?_, ?_⟩
  · intro e
    simp [Route.edges, h, Arm.edges, Bool.exists_bool, or_comm]
  · intro b c e he he'
    cases b <;> cases c
    · rfl
    · have hp : e ∈ p.reverse.edges := he'
      rw [Walk.edges_reverse, List.mem_reverse] at hp
      exact (nd.2.2 _ hp _ he rfl).elim
    · have hp : e ∈ p.reverse.edges := he
      rw [Walk.edges_reverse, List.mem_reverse] at hp
      exact (nd.2.2 _ hp _ he' rfl).elim
    · rfl

-- Color a pairwise intersecting family of sets of size at most two. Differently colored
-- spokes together hit every member, even if the two spokes never occur as a pair.
private theorem spoke_colors {I E : Type} (F : I → E → Prop)
    (rank : ∀ i a b c, F i a → F i b → F i c → a = b ∨ a = c ∨ b = c)
    (meet : ∀ i j, ∃ a, F i a ∧ F j a) :
    ∃ g : E → Fin 3, (∀ i a b, F i a → F i b → g a = g b → a = b) ∧
      ∀ i j a b, F i a → F j b → g a ≠ g b → ∀ k, F k a ∨ F k b := by
  classical
  by_cases h : ∃ x, ∀ i, F i x
  · obtain ⟨x, hx⟩ := h
    refine ⟨fun a => if a = x then 0 else 1, ?_, ?_⟩
    · intro i a b ha hb
      have := rank i a b x ha hb (hx i)
      grind only
    · intro i j a b _ _ h k
      by_cases ha : a = x
      · exact Or.inl (ha ▸ hx k)
      by_cases hb : b = x
      · exact Or.inr (hb ▸ hx k)
      exact (h (by simp [ha, hb])).elim
  push Not at h
  cases isEmpty_or_nonempty I with
  | inl hI => exact ⟨fun _ => 0, fun i => (hI.false i).elim, fun i => (hI.false i).elim⟩
  | inr hI =>
    obtain ⟨i⟩ := hI
    obtain ⟨x, hx, -⟩ := meet i i
    obtain ⟨j, hj⟩ := h x
    obtain ⟨y, hy, hy'⟩ := meet i j
    obtain ⟨k, hk⟩ := h y
    obtain ⟨z, hz, hz'⟩ := meet j k
    obtain ⟨t, ht, ht'⟩ := meet i k
    have hxy : x ≠ y := fun e => hj (e ▸ hy')
    have hyz : y ≠ z := fun e => hk (e ▸ hz')
    have hxz : x ≠ z := fun e => hj (e ▸ hz)
    have hx' : F k x := by have := rank i x y t hx hy ht; grind only
    have pair (l : I) : (F l x ∨ F l y) ∧ (F l y ∨ F l z) ∧ (F l x ∨ F l z) := by
      obtain ⟨a, ha, ha'⟩ := meet i l
      obtain ⟨b, hb, hb'⟩ := meet j l
      obtain ⟨c, hc, hc'⟩ := meet k l
      have := rank i x y a hx hy ha
      have := rank j y z b hy' hz hb
      have := rank k x z c hx' hz' hc
      grind only
    have mem (l : I) (a : E) (ha : F l a) : a = x ∨ a = y ∨ a = z := by
      have := pair l
      have := rank l a x y ha
      have := rank l a x z ha
      have := rank l a y z ha
      grind only
    refine ⟨fun a => if a = x then 0 else if a = y then 1 else 2, ?_, ?_⟩
    · intro l a b ha hb
      have := mem l a ha
      have := mem l b hb
      grind only
    · intro l m a b ha hb hab n
      have hne : a ≠ b := fun e => hab (by rw [e])
      have := mem l a ha
      have := mem m b hb
      have := pair n
      grind only

-- A clique of paths through a common vertex gives two arms per path. Color each marker
-- by any arm that meets it. Two choices giving different colors would force the marker
-- to contain both spokes and hence meet the whole clique.
private theorem color_routes {I : Type} [Finite I] (ht : T.IsTree) (K : I → Route T)
    (hm : ∀ i j, Meet (K i).edges (K j).edges) :
    ∃ g : Route T → Fin 3, ∀ s t : Route T, ∀ i j k : I,
      Meet (K i).edges s.edges → Meet (K i).edges t.edges →
      Meet (K j).edges s.edges → Meet (K k).edges t.edges →
      ¬Meet (K j).edges t.edges → ¬Meet (K k).edges s.edges →
      ¬Meet s.edges t.edges → g s ≠ g t := by
  classical
  let := Fintype.ofFinite I
  let sets (i : I) := {v | v ∈ (K i).walk.support}
  obtain ⟨r, hr⟩ := ht.exists_forall_mem_of_pairwise_inter_nonempty (Finset.univ.image sets)
    (by
      intro S hS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      exact (K i).walk.connected_induce_support)
    (by
      intro S hS U hU
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨e, he, he'⟩ := hm i j
      induction e using Sym2.ind with
      | _ x y => exact ⟨x, (K i).walk.fst_mem_support_of_mem_edges he,
          (K j).walk.fst_mem_support_of_mem_edges he'⟩)
  have root (i : I) : r ∈ (K i).walk.support := hr _ (Finset.mem_image_of_mem sets (by simp))
  choose A cover disj using fun i => (K i).split (root i)
  let F (i : I) (e : Sym2 V) := ∃ b, (A i b).spoke = e ∧ e ∈ (A i b).edges
  have used (i : I) (b : Bool) {e} (he : e ∈ (A i b).edges) : F i (A i b).spoke :=
    ⟨b, rfl, (A i b).spoke_mem he⟩
  have inside (i : I) (e) (h : F i e) : e ∈ (K i).edges := by
    obtain ⟨b, -, he⟩ := h
    exact (cover i _).mpr ⟨b, he⟩
  obtain ⟨c, inj, hit⟩ := spoke_colors F (by
    rintro i _ _ _ ⟨a, rfl, -⟩ ⟨b, rfl, -⟩ ⟨d, rfl, -⟩
    cases a <;> cases b <;> cases d <;> simp) (by
    intro i j
    obtain ⟨e, he, he'⟩ := hm i j
    obtain ⟨a, ha⟩ := (cover i e).mp he
    obtain ⟨b, hb⟩ := (cover j e).mp he'
    refine ⟨_, used i a ha, ?_⟩
    rw [(A i a).same_spoke (A j b) ht ⟨e, ha, hb⟩]
    exact used j b hb)
  let sees (s : Route T) (d : Fin 3) :=
    ∃ i b, Meet (A i b).edges s.edges ∧ c (A i b).spoke = d
  let g (s : Route T) := if h : ∃ d, sees s d then h.choose else 0
  have color (s : Route T) (k i : I) (b : Bool) (hk : ¬Meet (K k).edges s.edges)
      (hb : Meet (A i b).edges s.edges) : g s = c (A i b).spoke := by
    have h : ∃ d, sees s d := ⟨_, i, b, hb, rfl⟩
    rw [show g s = h.choose by simp [g, h]]
    obtain ⟨j, a, ha, hd⟩ := h.choose_spec
    rw [← hd]
    by_contra hne
    have diff : (A j a).spoke ≠ (A i b).spoke := fun e => hne (congrArg c e)
    rcases hit j i _ _ (used j a ha.choose_spec.1) (used i b hb.choose_spec.1) hne k with h' | h'
    · exact hk ⟨_, inside k _ h', (A j a).spoke_in (A i b) ht s ha hb diff⟩
    · exact hk ⟨_, inside k _ h', (A i b).spoke_in (A j a) ht s hb ha diff.symm⟩
  refine ⟨g, ?_⟩
  rintro s t i j k ⟨e, he, hes⟩ ⟨f, hf, hft⟩ hjs hkt hjt hks hst heq
  obtain ⟨a, ha⟩ := (cover i e).mp he
  obtain ⟨b, hb⟩ := (cover i f).mp hf
  rw [color s k i a hks ⟨e, ha, hes⟩, color t j i b hjt ⟨f, hb, hft⟩] at heq
  have eq := inj i _ _ (used i a ha) (used i b hb) heq
  have hab := disj i a b _ ((A i a).spoke_mem ha) (eq.symm ▸ (A i b).spoke_mem hb)
  subst b
  exact (A i a).separate ht s t (K j) (K k) (root j) (root k) hjs hkt hjt hks hst
    ⟨e, ha, hes⟩ ⟨f, hb, hft⟩

end Tree

/-! ### The split graph of a list of endpoint pairs -/

private abbrev Pairs := List (ℕ × ℕ)

private def Good (n : ℕ) (L : Pairs) : Prop :=
  ∀ e ∈ L, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

-- Rows are indexed by occurrences, not by the values of the pairs. Repeated pairs thus
-- give different clique vertices, each joined to its two markers and all later rows.
private def row (m : ℕ) (p : (ℕ × ℕ) × ℕ) : Pairs :=
  ((m + p.1.1) :: (m + p.1.2) :: (List.range m).filter (fun j => decide (p.2 < j))).map
    (fun j => (p.2, j))

private abbrev splitGraph (n : ℕ) (L : Pairs) : EptGraphRecognitionInstance :=
  (L.length + n, L.zipIdx.flatMap (row L.length))

private theorem mem_split {n u v : ℕ} {L : Pairs} :
    (u, v) ∈ (splitGraph n L).2 ↔ ∃ i : Fin L.length, u = i.val ∧
      (v = L.length + (L.get i).1 ∨ v = L.length + (L.get i).2 ∨ v < L.length ∧ i.val < v) := by
  simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?, row, List.mem_map,
    Prod.mk.injEq, List.mem_cons, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e, j⟩, hj, w, hw, h, rfl⟩
    change L[j]? = some e at hj
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
    exact ⟨⟨j, hlt⟩, h.symm, hw⟩
  · rintro ⟨i, rfl, h⟩
    exact ⟨(L.get i, i.val), List.getElem?_eq_getElem i.isLt, v, h, rfl, rfl⟩

private theorem split_wellFormed {n : ℕ} {L : Pairs} (h : Good n L) :
    WellFormed (splitGraph n L) := by
  have bound (u v : ℕ) (he : (u, v) ∈ (splitGraph n L).2) : u < v ∧ v < L.length + n := by
    obtain ⟨i, rfl, hv⟩ := mem_split.mp he
    have := h _ (List.get_mem L i)
    omega
  refine ⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    have ne := (h p.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp))).2.2
    apply List.Nodup.map (fun _ _ he => (Prod.mk.inj he).2)
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.nodup_range.filter _⟩ <;>
      simp only [List.mem_cons, List.mem_filter, List.mem_range] <;> omega
  · have nd : (L.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd, ← List.range_eq_range']
      exact List.nodup_range
    apply (List.pairwise_map.mp nd).imp
    intro a b hab e ha hb
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, -, hk⟩ := List.mem_map.mp hb
    exact hab (Prod.mk.inj hk).1.symm
  · rintro ⟨u, v⟩ he
    obtain ⟨hlt, hv⟩ := bound u v he
    exact ⟨hlt.trans hv, hv, hlt.ne, fun hr => hlt.asymm (bound v u hr).1⟩

variable {n : ℕ} {L : Pairs}

private theorem clique_adj (i j : Fin L.length) (hne : i ≠ j) :
    (Graph (splitGraph n L)).Adj (i.castAdd n) (j.castAdd n) := by
  refine ⟨fun h => hne (Fin.ext (congrArg (@Fin.val (L.length + n)) h)), ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (mem_split.mpr ⟨i, rfl, Or.inr (Or.inr ⟨j.isLt, h⟩)⟩)
  · exact Or.inr (mem_split.mpr ⟨j, rfl, Or.inr (Or.inr ⟨i.isLt, h⟩)⟩)

private theorem cross_adj (i : Fin L.length) (u : Fin n) :
    (Graph (splitGraph n L)).Adj (i.castAdd n) (u.natAdd L.length) ↔
      u.val = (L.get i).1 ∨ u.val = (L.get i).2 := by
  change (i.castAdd n ≠ u.natAdd L.length ∧ ((i.val, L.length + u.val) ∈ (splitGraph n L).2 ∨
    (L.length + u.val, i.val) ∈ (splitGraph n L).2)) ↔ _
  rw [mem_split, mem_split]
  constructor
  · rintro ⟨_, ⟨j, hj, h⟩ | ⟨j, hj, -⟩⟩
    · have : i = j := Fin.ext hj
      subst j
      omega
    · omega
  · intro h
    refine ⟨?_, Or.inl ⟨i, rfl, by omega⟩⟩
    simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    omega

private theorem independent (u v : Fin n) :
    ¬(Graph (splitGraph n L)).Adj (u.natAdd L.length) (v.natAdd L.length) := by
  rintro ⟨-, h | h⟩ <;> obtain ⟨i, hi, -⟩ := mem_split.mp h <;>
    simp only [Fin.val_natAdd] at hi <;> omega

-- Separate the labels of the split graph from the geometry of the representation.
private theorem split_feasible (h : Good n L) : EptGraphRecognitionFeasible (splitGraph n L) ↔
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (K : Fin L.length → Route T) (S : Fin n → Route T),
      T.IsTree ∧ (∀ i j, Meet (K i).edges (K j).edges) ∧
      (∀ i u, Meet (K i).edges (S u).edges ↔ u.val = (L.get i).1 ∨ u.val = (L.get i).2) ∧
      ∀ u v, u ≠ v → ¬Meet (S u).edges (S v).edges := by
  constructor
  · rintro ⟨m, T, a, b, P, ht, hp, hadj⟩
    let R (x : Fin (L.length + n)) : Route T := ⟨_, _, P x, hp x⟩
    let K (i : Fin L.length) := R (i.castAdd n)
    let S (u : Fin n) := R (u.natAdd L.length)
    have cross (i u) : Meet (K i).edges (S u).edges ↔
        u.val = (L.get i).1 ∨ u.val = (L.get i).2 := by
      refine (hadj _ _ ?_).symm.trans (cross_adj i u)
      simp [Fin.ext_iff]
      omega
    refine ⟨m, T, K, S, ht, fun i j => ?_, cross, fun u v hne hmeet => ?_⟩
    · by_cases hij : i = j
      · subst j
        let u : Fin n := ⟨(L.get i).1, (h _ (L.get_mem i)).1⟩
        obtain ⟨e, he, -⟩ := (cross i u).mpr (Or.inl rfl)
        exact ⟨e, he, he⟩
      · have adj := clique_adj (n := n) i j hij
        exact (hadj _ _ adj.ne).mp adj
    · apply independent (L := L) u v
      exact (hadj _ _ (by simpa [Fin.ext_iff] using hne)).mpr hmeet
  · rintro ⟨m, T, K, S, ht, clique, cross, indep⟩
    let R : Fin (L.length + n) → Route T := Sum.elim K S ∘ finSumFinEquiv.symm
    refine ⟨m, T, fun x => (R x).a, fun x => (R x).b, fun x => (R x).walk, ht,
      fun x => (R x).path, ?_⟩
    intro x y hne
    change (Graph (splitGraph n L)).Adj x y ↔ Meet (R x).edges (R y).edges
    obtain ⟨i | u, rfl⟩ := (finSumFinEquiv (m := L.length) (n := n)).surjective x <;>
      obtain ⟨j | v, rfl⟩ := (finSumFinEquiv (m := L.length) (n := n)).surjective y <;>
      simp only [R, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    · exact iff_of_true (clique_adj i j (fun e => hne (e ▸ rfl))) (clique i j)
    · exact (cross_adj i v).trans (cross i v).symm
    · rw [adj_comm]
      exact ((cross_adj j u).trans (cross j u).symm).trans ⟨Meet.symm, Meet.symm⟩
    · exact iff_of_false (independent u v) (indep u v (fun e => hne (e ▸ rfl)))

-- The center has three neighbors, one per color. Each marker is a single pendant
-- edge at its color. A clique path joins the two leaves specified by its row.
private theorem star_representation (h : Good n L) (c : ℕ → Fin 3) (hc : ColProper c L) :
    EptGraphRecognitionFeasible (splitGraph n L) := by
  let hub (d : Fin 3) : Fin (n + 4) := ⟨d.val + 1, by omega⟩
  let leaf (u : Fin n) : Fin (n + 4) := ⟨u.val + 4, by omega⟩
  let parent (x : Fin (n + 4)) : Fin (n + 4) :=
    if x.val < 4 then 0 else hub (c (x.val - 4))
  let F : TreewidthDuality.ParentTree := {
    Node := Fin (n + 4)
    root := 0
    parent := parent
    depth := Fin.val
    fixed := rfl
    down := by
      intro x hx
      simp only [parent, hub, ne_eq, Fin.ext_iff, Fin.val_zero] at hx ⊢
      split <;> simp only [Fin.val_zero] <;> omega }
  let T : SimpleGraph (Fin (n + 4)) := F.graph
  let H (u : Fin n) := hub (c u.val)
  have spoke (u : Fin n) : T.Adj (H u) 0 := by
    have hz : H u ≠ 0 := by simp only [H, hub, ne_eq, Fin.ext_iff, Fin.val_zero]; omega
    have a : T.Adj (H u) (parent (H u)) := F.adj_parent hz
    have p : parent (H u) = 0 := by
      have hlt : (H u).val < 4 := by simp only [H, hub]; omega
      simp only [parent, hlt, ↓reduceIte]
    exact p ▸ a
  have pendant (u : Fin n) : T.Adj (leaf u) (H u) := by
    have hz : leaf u ≠ 0 := by simp [leaf, Fin.ext_iff]
    have a : T.Adj (leaf u) (parent (leaf u)) := F.adj_parent hz
    have p : parent (leaf u) = H u := by simp [parent, leaf, H]
    exact p ▸ a
  let S (u : Fin n) : Route T := ⟨_, _, (pendant u).toWalk, (pendant u).isPath_toWalk⟩
  let U (i : Fin L.length) : Fin n := ⟨(L.get i).1, (h _ (L.get_mem i)).1⟩
  let W (i : Fin L.length) : Fin n := ⟨(L.get i).2, (h _ (L.get_mem i)).2.1⟩
  have diff (i : Fin L.length) : c (U i) ≠ c (W i) := hc _ (L.get_mem i)
  let K (i : Fin L.length) : Route T :=
    ⟨_, _, .cons (pendant (U i)) (.cons (spoke (U i)) (.cons (spoke (W i)).symm
      (.cons (pendant (W i)).symm .nil))), by
        have hne := diff i
        have hdiff : U i ≠ W i := fun he => hne (by rw [he])
        simp only [Walk.cons_isPath_iff, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, H, leaf, hub, ne_eq, Fin.ext_iff, Fin.val_zero, Walk.IsPath.nil,
          true_and, or_false] at hne hdiff ⊢
        omega⟩
  let tail (u : Fin n) := s(leaf u, H u)
  let ray (d : Fin 3) := s(hub d, (0 : Fin (n + 4)))
  have se (u) : (S u).edges = [tail u] := by simp [S, Route.edges, tail]
  have ke (i) : (K i).edges = [tail (U i), ray (c (U i)), ray (c (W i)), tail (W i)] := by
    simp [K, Route.edges, ray, tail, H]
  have inj : Function.Injective tail := by
    intro u v he
    simp only [tail, Sym2.eq_iff, leaf, H, hub, Fin.ext_iff] at he ⊢
    omega
  have ne (u d) : tail u ≠ ray d := by
    simp only [ne_eq, tail, ray, Sym2.eq_iff, leaf, H, hub, Fin.ext_iff, Fin.val_zero]
    omega
  refine (split_feasible h).mpr ⟨_, F.graph, K, S, F.isTree, ?_, ?_, ?_⟩
  · intro i j
    have common : ∀ a b d e : Fin 3, a ≠ b → d ≠ e → a = d ∨ a = e ∨ b = d ∨ b = e := by decide
    rw [ke, ke]
    rcases common _ _ _ _ (diff i) (diff j) with eq | eq | eq | eq
    · exact ⟨ray (c (U i)), by simp, by simp [eq]⟩
    · exact ⟨ray (c (U i)), by simp, by simp [eq]⟩
    · exact ⟨ray (c (W i)), by simp, by simp [eq]⟩
    · exact ⟨ray (c (W i)), by simp, by simp [eq]⟩
  · intro i u
    rw [se, ke]
    simp [Meet, ne, inj.eq_iff, U, W, Fin.ext_iff]
  · intro u v hne
    rw [se, se]
    simp [Meet, inj.eq_iff, hne]

/-! ### Reduction from three-colorability -/

-- For every listed edge, include a private witness for each endpoint, paired with
-- a leaf in the second copy of the vertex set. No loop over the binary order is needed.
private def witnesses (n : ℕ) (L : Pairs) : Pairs :=
  L.flatMap fun e => [e, (e.1, n + e.1), (e.2, n + e.2)]

private theorem witnesses_good (h : Good n L) : Good (n + n) (witnesses n L) := by
  intro e he
  obtain ⟨f, hf, hmem⟩ := List.mem_flatMap.mp he
  have := h _ hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> omega

private theorem reduction_iff (h : Good n L) :
    EptGraphRecognitionFeasible (splitGraph (n + n) (witnesses n L)) ↔
      (edgeGraph n L).Colorable 3 := by
  rw [colorable_iff_exists_colProper h]
  constructor
  · intro feasible
    obtain ⟨m, T, K, S, ht, clique, cross, indep⟩ :=
      (split_feasible (witnesses_good h)).mp feasible
    obtain ⟨g, hg⟩ := color_routes ht K clique
    refine ⟨fun x => if hx : x < n + n then g (S ⟨x, hx⟩) else 0, ?_⟩
    rintro ⟨u, v⟩ huv
    obtain ⟨hu, hv, hne⟩ := h _ huv
    dsimp only at hu hv hne ⊢
    have hu' : u < n + n := by omega
    have hv' : v < n + n := by omega
    simp only [hu', hv', ↓reduceDIte]
    have rows (e) (he : e ∈ [(u, v), (u, n + u), (v, n + v)]) :
        ∃ i, (witnesses n L).get i = e :=
      List.mem_iff_get.mp (List.mem_flatMap.mpr ⟨(u, v), huv, he⟩)
    obtain ⟨i, hi⟩ := rows (u, v) (by simp)
    obtain ⟨j, hj⟩ := rows (u, n + u) (by simp)
    obtain ⟨k, hk⟩ := rows (v, n + v) (by simp)
    apply hg _ _ i j k
    · rw [cross, hi]; exact Or.inl rfl
    · rw [cross, hi]; exact Or.inr rfl
    · rw [cross, hj]; exact Or.inl rfl
    · rw [cross, hk]; exact Or.inl rfl
    · rw [cross, hj]; dsimp only; omega
    · rw [cross, hk]; dsimp only; omega
    · exact indep _ _ (fun e => hne (congrArg Fin.val e))
  · rintro ⟨c, hc⟩
    let d (x : ℕ) := if x < n then c x else c (x - n) + 1
    have other (u : ℕ) (hu : u < n) : d u ≠ d (n + u) := by
      simp [d, hu]
    apply star_representation (witnesses_good h) d
    intro e he
    obtain ⟨f, hf, hmem⟩ := List.mem_flatMap.mp he
    obtain ⟨h₁, h₂, -⟩ := h f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · simpa [d, h₁, h₂] using hc _ hf
    · exact other _ h₁
    · exact other _ h₂

/-! ### Polynomial time on the canonical encoding -/

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open GraphColoring (GraphColoringInstance)
open GraphColoring.Hardness GraphColoring.Transducer

private def build (p : GraphColoringInstance) : EptGraphRecognitionInstance :=
  splitGraph (p.1 + p.1) (witnesses p.1 p.2.1)

private theorem poly_rows : PolyRaw (fun L : Pairs => L.zipIdx.flatMap (row L.length)) := by
  let C := Pairs × ((ℕ × ℕ) × ℕ)
  have hm : PolyRaw (fun p : C => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hi : PolyRaw (fun p : C => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hu : PolyRaw (fun p : C => p.2.1.1) := PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)
  have hv : PolyRaw (fun p : C => p.2.1.2) := PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)
  have later : PolyRaw (fun p : C =>
      (List.range p.1.length).filter (fun j => decide (p.2.2 < j))) := by
    have hr : PolyRaw (fun p : C => List.range p.1.length) := PolyRaw.fst.comp PolyRaw.rangeLength
    apply (hr.listFlatMap (f := fun p j => if decide (p.2.2 < j) then [j] else [])
      (PolyRaw.ite (((PolyRaw.fst.comp hi).pair PolyRaw.snd).comp PolyRaw.natLt)
        (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr
    intro p
    induction List.range p.1.length with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons, List.filter_cons, ih]; split <;> simp
  have rows : PolyRaw (fun p : C => row p.1.length p.2) :=
    PolyRaw.listMap (f := fun (p : C) (j : ℕ) => (p.2.2, j))
      ((hm.natAdd hu).cons ((hm.natAdd hv).cons later)) ((PolyRaw.fst.comp hi).pair PolyRaw.snd)
  exact PolyRaw.listFlatMapIdx (h := fun L : Pairs => L) (f := fun L p => row L.length p)
    PolyRaw.id rows

private theorem poly_build : PolyRaw build := by
  have hE : PolyRaw (fun p : GraphColoringInstance => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hn : PolyRaw (fun p : GraphColoringInstance => p.1) := PolyRaw.fst
  have hw : PolyRaw (fun p : GraphColoringInstance => witnesses p.1 p.2.1) := by
    have hu : PolyRaw (fun p : GraphColoringInstance × (ℕ × ℕ) => p.2.1) :=
      PolyRaw.snd.comp PolyRaw.fst
    have hv : PolyRaw (fun p : GraphColoringInstance × (ℕ × ℕ) => p.2.2) :=
      PolyRaw.snd.comp PolyRaw.snd
    have hm : PolyRaw (fun p : GraphColoringInstance × (ℕ × ℕ) => p.1.1) := PolyRaw.fst.comp hn
    have he : PolyRaw (fun p : GraphColoringInstance × (ℕ × ℕ) => p.2) := PolyRaw.snd
    exact hE.listFlatMap (f := fun (p : GraphColoringInstance) (e : ℕ × ℕ) =>
      [e, (e.1, p.1 + e.1), (e.2, p.1 + e.2)])
      (he.cons ((hu.pair (hm.natAdd hu)).cons (hv.pair (hm.natAdd hv)).singleton))
  exact ((hw.comp PolyRaw.length).natAdd (hn.natAdd hn)).pair (hw.comp poly_rows)

private def toBits (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := GraphColoringInstance) x).elim (0, []) build)

private theorem poly_toBits : IsPolyTime toBits := by
  have hc : PolyCanonical GraphColoringInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable GraphColoringInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        FrameLoop.polyDecodable_nat)) FrameLoop.polyDecodable_nat)
  exact (PolyRaw.decodeElim hc hd poly_build _).comp KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to EPT GRAPH RECOGNITION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Golumbic and Jamison (1985); Boyacı, Ekim, Shalom and Zaks,
Section 1.2. -/
public theorem satDec_polyManyOneRed_eptGraphRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec eptGraphRecognitionDec := by
  refine ⟨toBits ∘ convF ∘ reduceCol, (isPolyTime_reduceCol.comp isPolyTime_convF).comp poly_toBits,
    fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    ← graphColoringDec_target hb]
  have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have h : Good (target n es).1 (target n es).2.1 := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  apply Bool.eq_iff_iff.mpr
  simp only [GraphColoring.graphColoringDec, toBits, eptGraphRecognitionDec, bitDecode_bitEncode,
    Option.elim_some, decide_eq_true_eq, hw, build, split_wellFormed (witnesses_good h), true_and]
  exact (reduction_iff h).symm

end MetaMathlibExt.Complexity.NPComplete.EptGraphRecognition
