/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET
(not read; unverified);
C. Wang, T. Liu, W. Jiang and K. Xu, "Feedback vertex sets on tree convex bipartite graphs",
Combinatorial Optimization and Applications (COCOA 2012), Lecture Notes in Computer Science 7402
(2012), 95-102, doi:10.1007/978-3-642-31770-5_9 (not read; unverified);
W. Jiang, T. Liu, T. Ren and K. Xu, "Two hardness results on feedback vertex sets", Frontiers in
Algorithmics and Algorithmic Aspects in Information and Management (FAW-AAIM 2011), Lecture Notes
in Computer Science 6681 (2011), 233-243, doi:10.1007/978-3-642-21204-8_26 (not read; unverified);
ISGCI (Information System on Graph Classes and their Inclusions), class tree convex (gc_1150),
problem Feedback vertex set: NP-complete [Wang et al. 2012], NP-complete on star convex
[Jiang et al. 2011] (not read; unverified).
-/
module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Tree convexity by a sparse forest certificate

Alongside the bipartite feedback vertex set certificate, list one row `(y,x,p,d)` per edge,
with `x` on the tree side. The row points from `x` to a shallower neighbour `p` in the tree
inside the neighbourhood of `y`, or to itself at that neighbourhood's unique root. Nontrivial
pointers must agree globally. They give a forest which extends to a tree, so even exponentially
many isolated vertices need no rows. We check separately that the vertex count is positive.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvex

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet (FeedbackVertexSetInstance Graph)

@[expose] public section

/-- `G` is a tree convex bipartite graph: for some vertex set `X` with every edge joining `X` to
its complement, there is a tree `T` on `X` in which the neighbourhood of every vertex outside `X`
induces a connected subgraph (a subtree). -/
def IsTreeConvex {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ X : Set (Fin n), G.IsBipartiteWith X Xᶜ ∧
    ∃ T : SimpleGraph X, T.IsTree ∧ ∀ y ∉ X, (T.induce {x : X | G.Adj y x}).Connected

/-- Well-formedness of an instance: a well-formed FEEDBACK VERTEX SET instance whose graph is
tree convex bipartite. -/
def WellFormed (i : FeedbackVertexSetInstance) : Prop :=
  FeedbackVertexSet.WellFormed i ∧ IsTreeConvex (Graph i)

open Classical in
/-- FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS as a decision problem over bitstrings. -/
noncomputable def feedbackVertexSetTreeConvexDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := FeedbackVertexSetInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackVertexSet.FeedbackVertexSetFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open FeedbackVertexSetBipartite (Arc represents agree forest_of_arcs forest_depth)

private abbrev Row := ℕ × Arc
private abbrev Edge := ℕ × ℕ

private def covers (e : Edge) (r : Row) : Bool :=
  represents e (r.1, r.2.1, r.2.2.2)

private def root (r : Row) : Bool := decide (r.2.1 = r.2.2.1)

private def step (r s : Row) : Bool :=
  root r || (decide (r.1 = s.1) && decide (r.2.2.1 = s.2.1) && decide (s.2.2.2 < r.2.2.2))

private def compatible (r s : Row) : Bool :=
  !decide (r.1 = s.2.1) &&
    (!(root r && root s && decide (r.1 = s.1)) || decide (r.2.1 = s.2.1)) &&
    (root r || root s || agree r.2 s.2)

private def check (n : ℕ) (es : List Edge) (R : List Row) : Bool :=
  decide (0 < n) && (es.all fun e => R.any (covers e)) &&
    (R.all fun r => es.any fun e => covers e r) &&
    (R.all fun r => R.any (step r)) && (R.all fun r => R.all (compatible r))

private lemma covers_iff (e : Edge) (r : Row) : covers e r = true ↔
    e.1 = r.1 ∧ e.2 = r.2.1 ∨ e.2 = r.1 ∧ e.1 = r.2.1 := by simp [covers, represents]

private lemma step_iff (r s : Row) : step r s = true ↔
    r.2.1 = r.2.2.1 ∨ r.1 = s.1 ∧ r.2.2.1 = s.2.1 ∧ s.2.2.2 < r.2.2.2 := by
  simp [step, root, and_assoc]

private lemma compatible_iff (r s : Row) : compatible r s = true ↔
    r.1 ≠ s.2.1 ∧ (r.2.1 = r.2.2.1 → s.2.1 = s.2.2.1 → r.1 = s.1 → r.2.1 = s.2.1) ∧
    (r.2.1 ≠ r.2.2.1 → s.2.1 ≠ s.2.2.1 → agree r.2 s.2 = true) := by
  simp only [compatible, root, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_false_iff]
  tauto

/-! ## Recovering the tree from the certificate -/

private lemma connected_of_rows {V : Type} [Nonempty V] (G : SimpleGraph V)
    (f : V → ℕ) (hf : Function.Injective f) (y : ℕ) (R : List Row)
    (rows : ∀ v, ∃ r ∈ R, r.1 = y ∧ r.2.1 = f v)
    (vertices : ∀ r ∈ R, r.1 = y → ∃ v, r.2.1 = f v)
    (edges : ∀ r ∈ R, ∀ u v, r.2.1 = f u → r.2.2.1 = f v → f u ≠ f v → G.Adj u v)
    (hs : ∀ r ∈ R, ∃ s ∈ R, step r s = true)
    (hc : ∀ r ∈ R, ∀ s ∈ R, compatible r s = true) : G.Connected := by
  have reach (k : ℕ) (r : Row) (hr : r ∈ R) (hy : r.1 = y) (u : V)
      (hu : r.2.1 = f u) (hk : r.2.2.2 = k) :
      ∃ a ∈ R, a.1 = y ∧ a.2.1 = a.2.2.1 ∧ ∃ v, a.2.1 = f v ∧ G.Reachable u v := by
    induction k using Nat.strong_induction_on generalizing r u with
    | ind k ih =>
      obtain ⟨s, hs', h⟩ := hs r hr
      rcases (step_iff r s).1 h with h | ⟨h₁, h₂, h₃⟩
      · exact ⟨r, hr, hy, h, u, hu, .refl _⟩
      have sy := h₁.symm.trans hy
      obtain ⟨v, hv⟩ := vertices s hs' sy
      obtain ⟨a, ha, ay, ar, w, hw, hp⟩ := ih _ (h₃.trans_eq hk) s hs' sy v hv rfl
      refine ⟨a, ha, ay, ar, w, hw, SimpleGraph.Reachable.trans ?_ hp⟩
      by_cases he : f u = f v
      · rw [hf he]
      exact (edges r hr u v hu (h₂.trans hv) he).reachable
  refine ⟨fun u v => ?_⟩
  obtain ⟨r, hr, ry, ru⟩ := rows u
  obtain ⟨s, hs', sy, sv⟩ := rows v
  obtain ⟨a, ha, ay, ar, z, hz, p⟩ := reach _ r hr ry u ru rfl
  obtain ⟨b, hb, by', br, w, hw, q⟩ := reach _ s hs' sy v sv rfl
  have e := ((compatible_iff a b).1 (hc a ha b hb)).2.1 ar br (ay.trans by'.symm)
  have : z = w := hf (hz.symm.trans (e.trans hw))
  exact p.trans (this.symm ▸ q.symm)

private lemma extend_forest {X : Type} [Nonempty X] (f : X → ℕ) (hf : Function.Injective f)
    (R : List Row) (hc : ∀ r ∈ R, ∀ s ∈ R, compatible r s = true) :
    ∃ T : SimpleGraph X, T.IsTree ∧ ∀ r ∈ R, ∀ u v, r.2.1 = f u → r.2.2.1 = f v →
      f u ≠ f v → T.Adj u v := by
  let F := SimpleGraph.fromRel fun u v => ∃ r ∈ R, r.2.1 = f u ∧ r.2.2.1 = f v
  let A := (R.filter fun r => !root r).map Prod.snd
  have mem (r : Row) (hr : r ∈ R) (h : r.2.1 ≠ r.2.2.1) : r.2 ∈ A :=
    List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [root, h]⟩, rfl⟩
  have ac : F.IsAcyclic := by
    refine forest_of_arcs f hf A ?_ ?_
    · intro u v h
      simp only [F, SimpleGraph.fromRel_adj] at h
      have ne := hf.ne h.1
      rcases h.2 with ⟨r, hr, hu, hv⟩ | ⟨r, hr, hv, hu⟩
      · exact ⟨r.2, mem r hr (by rw [hu, hv]; exact ne), by simp [represents, hu, hv]⟩
      · exact ⟨r.2, mem r hr (by rw [hv, hu]; exact Ne.symm ne), by simp [represents, hu, hv]⟩
    · intro a ha b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb
      simp only [List.mem_filter, Bool.not_eq_true', root, decide_eq_false_iff_not] at hr hs
      exact ((compatible_iff r s).1 (hc r hr.1 s hs.1)).2.2 hr.2 hs.2
  obtain ⟨T, hFT, -, hT⟩ := SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic
    (show F ≤ ⊤ from le_top) ac
  refine ⟨T, hT, fun r hr u v hu hv hn => hFT ?_⟩
  simp only [F, SimpleGraph.fromRel_adj]
  exact ⟨ne_of_apply_ne f hn, .inl ⟨r, hr, hu, hv⟩⟩

private lemma adj_iff {n K : ℕ} {es : List Edge} (hw : FeedbackVertexSet.WellFormed (n, es, K))
    (u v : Fin n) : (Graph (n, es, K)).Adj u v ↔ (u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es := by
  change (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine and_iff_right_of_imp fun h e => ?_
  subst v
  exact (hw.2 _ (h.elim id id)).2.2.1 rfl

private lemma check_sound {n K : ℕ} {es : List Edge} {R : List Row}
    (hw : FeedbackVertexSet.WellFormed (n, es, K)) (h : check n es R = true) :
    IsTreeConvex (Graph (n, es, K)) := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    covers_iff] at h
  obtain ⟨⟨⟨⟨hn, he⟩, hr⟩, hs⟩, hc⟩ := h
  let G := Graph (n, es, K)
  let X : Set (Fin n) := {v | ¬∃ r ∈ R, r.1 = v.val}
  have inX {r : Row} (h : r ∈ R) {v : Fin n} (hv : r.2.1 = v.val) : v ∈ X := by
    rintro ⟨s, h', e⟩
    exact ((compatible_iff s r).1 (hc s h' r h)).1 (e.trans hv.symm)
  have other {v : Fin n} (hv : v ∉ X) : ∃ r ∈ R, r.1 = v.val := not_not.mp hv
  have incident (r : Row) (h : r ∈ R) (y : Fin n) (hy : r.1 = y.val) :
      ∃ x : X, G.Adj y x ∧ r.2.1 = x.val.val := by
    obtain ⟨⟨a, b⟩, hab, heq⟩ := hr r h
    obtain ⟨ha, hb, -⟩ := hw.2 _ hab
    rcases heq with ⟨ea, eb⟩ | ⟨eb, ea⟩
    · refine ⟨⟨⟨b, hb⟩, inX h eb.symm⟩, (adj_iff hw _ _).2 (.inl ?_), eb.symm⟩
      rwa [← hy, ← ea]
    · refine ⟨⟨⟨a, ha⟩, inX h ea.symm⟩, (adj_iff hw _ _).2 (.inr ?_), ea.symm⟩
      rwa [← hy, ← eb]
  have cover (u v : Fin n) (h : G.Adj u v) : ∃ r ∈ R,
      r.1 = u.val ∧ r.2.1 = v.val ∨ r.1 = v.val ∧ r.2.1 = u.val := by
    rcases (adj_iff hw u v).1 h with h | h
    · obtain ⟨r, hr, e⟩ := he _ h
      exact ⟨r, hr, by simpa only [eq_comm] using e⟩
    · obtain ⟨r, hr, e⟩ := he _ h
      exact ⟨r, hr, by simpa only [eq_comm] using e.symm⟩
  have bip : G.IsBipartiteWith X Xᶜ := by
    refine ⟨disjoint_compl_right, fun u v h => ?_⟩
    obtain ⟨r, hr, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := cover u v h
    · exact .inr ⟨fun h => h ⟨r, hr, hu⟩, inX hr hv⟩
    · exact .inl ⟨inX hr hu, fun h => h ⟨r, hr, hv⟩⟩
  have : Nonempty X := by
    let u : Fin n := ⟨0, hn⟩
    by_cases hu : u ∈ X
    · exact ⟨u, hu⟩
    obtain ⟨r, hr, hy⟩ := other hu
    obtain ⟨x, -⟩ := incident r hr u hy
    exact ⟨x⟩
  obtain ⟨T, ht, edges⟩ := extend_forest (fun x : X => x.val.val)
    (Fin.val_injective.comp Subtype.val_injective) R hc
  refine ⟨X, bip, T, ht, fun y hy => ?_⟩
  let N := {x : X | G.Adj y x}
  have verts (r : Row) (hr : r ∈ R) (e : r.1 = y.val) : ∃ v : N, r.2.1 = v.val.val.val := by
    obtain ⟨x, hx, h⟩ := incident r hr y e
    exact ⟨⟨x, hx⟩, h⟩
  obtain ⟨r, hr, e⟩ := other hy
  obtain ⟨v, -⟩ := verts r hr e
  have : Nonempty N := ⟨v⟩
  refine connected_of_rows (T.induce N) (fun z => z.val.val.val)
    (Fin.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)) y.val R ?_ verts
    (fun r hr u v => edges r hr u.val v.val) hs hc
  intro z
  obtain ⟨s, hs, h | h⟩ := cover y z.val.val z.property
  · exact ⟨s, hs, h⟩
  exact (hy (inX hs h.2)).elim

/-! ## Choosing the parent within each neighbourhood -/

/-- On a simple path from a local minimum, depths must keep increasing: the previous
vertex already accounts for the unique shallower neighbour. -/
private lemma unique_minimum {V : Type} {G : SimpleGraph V} (d : V → ℕ)
    (hne : ∀ u v, G.Adj u v → d u ≠ d v)
    (hu : ∀ u v w, G.Adj u v → G.Adj u w → d v < d u → d w < d u → v = w)
    {a b : V} (h : G.Reachable a b)
    (ha : ∀ v, G.Adj a v → ¬ d v < d a) (hb : ∀ v, G.Adj b v → ¬ d v < d b) : a = b := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  have aux {x z : V} (q : G.Walk x z) (hq : q.IsPath)
      (hx : ∀ v ∈ q.support, G.Adj x v → ¬ d v < d x)
      (hz : ∀ v, G.Adj z v → ¬ d v < d z) : x = z := by
    induction q with
    | nil => rfl
    | @cons u v w e q ih =>
      obtain ⟨hq, hn⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hq
      have lt : d u < d v := lt_of_le_of_ne
        (not_lt.mp (hx v (List.mem_cons_of_mem _ q.start_mem_support) e)) (hne u v e)
      have eq := ih hq (fun t ht et l => hn (hu v u t e.symm et lt l ▸ ht)) hz
      subst w
      exact (hz u e.symm lt).elim
  exact aux p hp (fun v _ => ha v) hb

private lemma choose_rows (es : List Edge) (good : Row → Prop)
    (h : ∀ e ∈ es, ∃ r, good r ∧ covers e r = true) :
    ∃ R : List Row, R.length = es.length ∧ (∀ r ∈ R, good r) ∧
      (∀ e ∈ es, ∃ r ∈ R, covers e r = true) ∧ (∀ r ∈ R, ∃ e ∈ es, covers e r = true) := by
  choose f hf using (fun e : {e // e ∈ es} => h e.val e.property)
  refine ⟨es.attach.map f, by simp, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hr
    exact (hf e).1
  · intro e he
    exact ⟨f ⟨e, he⟩, List.mem_map.2 ⟨_, List.mem_attach _ _, rfl⟩, (hf ⟨e, he⟩).2⟩
  · intro r hr
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hr
    exact ⟨e.val, e.property, (hf e).2⟩

private lemma check_complete {n K : ℕ} {es : List Edge} (hw : WellFormed (n, es, K)) :
    ∃ R : List Row, check n es R = true ∧ R.length = es.length ∧
      ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n := by
  classical
  obtain ⟨wf, X, bip, T, ht, conn⟩ := hw
  let G := Graph (n, es, K)
  obtain ⟨d, hd, hne, hu⟩ := forest_depth ht.isAcyclic
  let low (y : Fin n) (x : X) := ∀ z : X, G.Adj y z → T.Adj x z → ¬ d z < d x
  let good (r : Row) := ∃ (y : Fin n) (x p : X), y ∉ X ∧ G.Adj y x ∧ G.Adj y p ∧
    (x = p ∧ low y x ∨ T.Adj x p ∧ d p < d x) ∧ r = (y.val, x.val.val, p.val.val, d x)
  have make (y : Fin n) (x : X) (hy : y ∉ X) (h : G.Adj y x) :
      ∃ r, good r ∧ r.1 = y.val ∧ r.2.1 = x.val.val := by
    by_cases l : low y x
    · exact ⟨_, ⟨y, x, x, hy, h, h, .inl ⟨rfl, l⟩, rfl⟩, rfl, rfl⟩
    unfold low at l
    push Not at l
    obtain ⟨p, hp, e, lt⟩ := l
    exact ⟨_, ⟨y, x, p, hy, h, hp, .inr ⟨e, lt⟩, rfl⟩, rfl, rfl⟩
  have existsRow (e : Edge) (he : e ∈ es) : ∃ r, good r ∧ covers e r = true := by
    let u : Fin n := ⟨e.1, (wf.2 e he).1⟩
    let v : Fin n := ⟨e.2, (wf.2 e he).2.1⟩
    have adj := (adj_iff wf u v).2 (.inl he)
    rcases bip.mem_of_adj adj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · obtain ⟨r, hr, h₁, h₂⟩ := make v ⟨u, hu⟩ hv adj.symm
      exact ⟨r, hr, (covers_iff e r).2 (.inr ⟨h₁.symm, h₂.symm⟩)⟩
    · obtain ⟨r, hr, h₁, h₂⟩ := make u ⟨v, hv⟩ hu adj
      exact ⟨r, hr, (covers_iff e r).2 (.inl ⟨h₁.symm, h₂.symm⟩)⟩
  obtain ⟨R, len, hg, cover, back⟩ := choose_rows es good existsRow
  have lookup (y : Fin n) (x : X) (h : G.Adj y x) :
      ∃ r ∈ R, r.1 = y.val ∧ r.2.1 = x.val.val ∧ r.2.2.2 = d x := by
    have aux (e : Edge) (he : e ∈ es) (heq : e = (y.val, x.val.val) ∨ e = (x.val.val, y.val)) :
        ∃ r ∈ R, r.1 = y.val ∧ r.2.1 = x.val.val ∧ r.2.2.2 = d x := by
      obtain ⟨r, hr, hc⟩ := cover e he
      obtain ⟨z, a, p, hz, -, -, -, rfl⟩ := hg r hr
      have h' : y.val = z.val ∧ x.val.val = a.val.val ∨ x.val.val = z.val ∧ y.val = a.val.val := by
        rcases heq with rfl | rfl
        · exact (covers_iff _ _).1 hc
        · exact ((covers_iff _ _).1 hc).symm
      rcases h' with ⟨hy, hx⟩ | ⟨hx, -⟩
      · have eq : x = a := Subtype.ext (Fin.ext hx)
        exact ⟨_, hr, hy.symm, hx.symm, congrArg d eq.symm⟩
      · exact (hz ((Fin.ext hx : x.val = z) ▸ x.property)).elim
    rcases (adj_iff wf y x.val).1 h with he | he
    · exact aux _ he (.inl rfl)
    · exact aux _ he (.inr rfl)
  have hpos : 0 < n := by
    obtain ⟨x⟩ := ht.connected.nonempty
    exact Nat.zero_lt_of_lt x.val.isLt
  refine ⟨R, ?_, len, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨⟨⟨hpos, cover⟩, back⟩, ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨y, x, p, -, -, hp, h, rfl⟩ := hg r hr
      obtain ⟨s, hs, sy, sp, sd⟩ := lookup y p hp
      refine ⟨s, hs, (step_iff _ _).2 ?_⟩
      rcases h with ⟨rfl, -⟩ | ⟨-, lt⟩
      · exact .inl rfl
      · exact .inr ⟨sy.symm, sp.symm, sd.trans_lt lt⟩
    · intro r hr s hs
      obtain ⟨y, x, p, hy, hx, -, h, rfl⟩ := hg r hr
      obtain ⟨z, a, b, hz, ha, -, h', rfl⟩ := hg s hs
      apply (compatible_iff _ _).2
      dsimp only
      refine ⟨fun e => hy ((Fin.ext e : y = a.val).symm ▸ a.property), ?_, ?_⟩
      · intro ex ea ey
        have eq : y = z := Fin.ext ey
        subst z
        have ep : x = p := Subtype.ext (Fin.ext ex)
        have eb : a = b := Subtype.ext (Fin.ext ea)
        subst p b
        have l := (h.resolve_right fun e => lt_irrefl _ e.2).2
        have l' := (h'.resolve_right fun e => lt_irrefl _ e.2).2
        let N := {v : X | G.Adj y v}
        have eq := unique_minimum (G := T.induce N) (fun v => d v.val)
          (fun u v => hne u.val v.val)
          (fun u v w e e' lt lt' => Subtype.ext (hu _ _ _ e e' lt lt'))
          ((conn y hy).preconnected ⟨x, hx⟩ ⟨a, ha⟩)
          (fun v => l v.val v.property) (fun v => l' v.val v.property)
        exact congrArg (fun v : N => v.val.val.val) eq
      · intro ex ea
        obtain ⟨hp, lp⟩ := h.resolve_left fun e => ex (congrArg (fun v : X => v.val.val) e.1)
        obtain ⟨hb, lb⟩ := h'.resolve_left fun e => ea (congrArg (fun v : X => v.val.val) e.1)
        simp only [agree, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq, or_iff_not_imp_left, not_not]
        constructor
        · intro e
          have eq : x = a := Subtype.ext (Fin.ext e)
          subst a
          exact congrArg (fun v : X => v.val.val) (hu x p b hp hb lp lb)
        · intro e
          have eq : p = a := Subtype.ext (Fin.ext e)
          exact eq ▸ lp
  · intro r hr
    obtain ⟨y, x, p, -, -, -, -, rfl⟩ := hg r hr
    have card : Fintype.card X ≤ n := by
      simpa using Fintype.card_le_of_injective (fun a : X => a.val) Subtype.val_injective
    exact ⟨y.isLt, x.val.isLt, p.val.isLt, (hd x).trans_le card⟩

/-! ## Polynomial-time checks on framed bit strings -/

private def edge (s : List Bool) : Edge := (decodeNat (firstFrame s), decodeNat (afterFrame s))

private def row (s : List Bool) : Row :=
  (decodeNat (firstFrame s), decodeNat (firstFrame (afterFrame s)),
    edge (afterFrame (afterFrame s)))

private lemma edge_eq {s : List Bool} {e : Edge} (h : bitDecode s = some e) : edge s = e := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private lemma row_eq {s : List Bool} {r : Row} (h : bitDecode s = some r) : row s = r := by
  obtain ⟨hy, h'⟩ := decode_pair_fields h
  obtain ⟨hx, hp⟩ := decode_pair_fields h'
  exact Prod.ext (Option.some.inj hy) (Prod.ext (Option.some.inj hx) (edge_eq hp))

private def raw (x R : List Bool) : Bool :=
  let E := firstFrame (afterFrame x)
  decide (0 < decodeNat (firstFrame x)) &&
    allF (fun rs e => anyF (fun a r => covers (edge a) (row r)) e rs) R E &&
    allF (fun es r => anyF (fun a e => covers (edge e) (row a)) r es) E R &&
    allF (fun rs r => anyF (fun a s => step (row a) (row s)) r rs) R R &&
    allF (fun rs r => allF (fun a s => compatible (row a) (row s)) r rs) R R

private lemma raw_eq {x w : List Bool} {n K : ℕ} {es : List Edge} {R : List Row}
    (hx : bitDecode x = some (n, es, K)) (hw : bitDecode w = some R) : raw x w = check n es R := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, -⟩ := decode_pair_fields ht
  simp only [raw, check, Option.some.inj hn]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        refine allF_decode he fun a e ha => anyF_decode hw fun b r hb => ?_
        rw [edge_eq ha, row_eq hb]
      · refine allF_decode hw fun a r ha => anyF_decode he fun b e hb => ?_
        rw [row_eq ha, edge_eq hb]
    · refine allF_decode hw fun a r ha => anyF_decode hw fun b s hb => ?_
      rw [row_eq ha, row_eq hb]
  · refine allF_decode hw fun a r ha => allF_decode hw fun b s hb => ?_
    rw [row_eq ha, row_eq hb]

private lemma polyRaw {X R : List Bool → List Bool} (hx : IsPolyTime X) (hr : IsPolyTime R) :
    IsPolyTime fun s => raw (X s) (R s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have y := F.comp F
  have x := (F.comp A).comp F
  have p := ((F.comp A).comp A).comp F
  have d := ((F.comp A).comp A).comp A
  have y' := A.comp F
  have x' := (A.comp A).comp F
  have p' := ((A.comp A).comp A).comp F
  have d' := ((A.comp A).comp A).comp A
  have hr₁ := polyNatEq x p
  have hr₂ := polyNatEq x' p'
  have forward : IsPolyTime fun s => covers (edge (firstFrame s)) (row (afterFrame s)) :=
    combine Bool.or (combine Bool.and (polyNatEq y y') (polyNatEq (F.comp A) x'))
      (combine Bool.and (polyNatEq (F.comp A) y') (polyNatEq y x'))
  have backward : IsPolyTime fun s => covers (edge (afterFrame s)) (row (firstFrame s)) :=
    combine Bool.or (combine Bool.and (polyNatEq y' y) (polyNatEq (A.comp A) x))
      (combine Bool.and (polyNatEq (A.comp A) y) (polyNatEq y' x))
  have next : IsPolyTime fun s => step (row (firstFrame s)) (row (afterFrame s)) :=
    combine Bool.or hr₁ (combine Bool.and (combine Bool.and (polyNatEq y y') (polyNatEq p x'))
      (polyNatLt d' d))
  have pair : IsPolyTime fun s => compatible (row (firstFrame s)) (row (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyNotB (polyNatEq y x'))
      (combine Bool.or (polyNotB (combine Bool.and (combine Bool.and hr₁ hr₂) (polyNatEq y y')))
        (polyNatEq x x')))
      (combine Bool.or (combine Bool.or hr₁ hr₂)
        (combine Bool.and (combine Bool.or (polyNotB (polyNatEq x x')) (polyNatEq p p'))
          (combine Bool.or (polyNotB (polyNatEq p x')) (polyNatLt d' d))))
  have E := (hx.comp A).comp F
  have pos : IsPolyTime fun s => decide (0 < decodeNat (firstFrame (X s))) :=
    polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) (hx.comp F)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and pos
    (polyAllF (P := fun rs e => anyF (fun a r => covers (edge a) (row r)) e rs)
      (polyAnyF forward A F) hr E))
    (polyAllF (P := fun es r => anyF (fun a e => covers (edge e) (row a)) r es)
      (polyAnyF backward A F) E hr))
    (polyAllF (P := fun rs r => anyF (fun a s => step (row a) (row s)) r rs)
      (polyAnyF next A F) hr hr))
    (polyAllF (P := fun rs r => allF (fun a s => compatible (row a) (row s)) r rs)
      (polyAllF pair A F) hr hr)

/-- Split off the bipartite verifier's witness. A successful first check guarantees the
instance decodes, but we must also validate the encoding of the rows. -/
private def verify (V : List Bool × List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  V (q.1, firstFrame q.2) && (bitDecode (α := List Row) (afterFrame q.2)).isSome &&
    raw q.1 (afterFrame q.2)

private lemma polyVerify {V : List Bool × List Bool → Bool} (hv : IsPolyTime V) :
    IsPolyTime (verify V) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have X := polyFirstFrame.comp hu
  have W := polyAfterFrame.comp hu
  have R := W.comp polyAfterFrame
  have dec : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and ((StreamScan.polyPair X
    (W.comp polyFirstFrame)).comp hv) (dec _ R)) (polyRaw X R)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

private lemma short_rows {x : List Bool} {n K : ℕ} {es : List Edge} {R : List Row}
    (hx : bitDecode x = some (n, es, K)) (hl : R.length = es.length)
    (hb : ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n) :
    (bitEncode R).length ≤ 16 * (x.length + 1) ^ 2 := by
  have hs : n.size ≤ x.length := by
    obtain ⟨p, t, rfl, h, -⟩ := decoded_pair_parts hx
    rw [← (show decodeNat p = n from Option.some.inj h), List.length_append, length_delimit]
    have := MinimumEquivalentDigraph.size_decodeNat_le p
    omega
  have hrow (r : Row) (hr : r ∈ R) : (bitEncode r).length ≤ 7 * n.size + 3 := by
    obtain ⟨hy, hx, hp, hd⟩ := hb r hr
    have := Nat.size_le_size hy.le
    have := Nat.size_le_size hx.le
    have := Nat.size_le_size hp.le
    have := Nat.size_le_size hd.le
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  refine (MinimumEquivalentDigraph.length_encode_list_le R _ hrow).trans ?_
  have bound := Nat.mul_le_mul (hl.trans_le (decoded_middle_list_length_le hx))
    (show 2 * (7 * n.size + 3) + 1 ≤ 14 * x.length + 7 by omega)
  nlinarith

/-- **FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetTreeConvex_mem_NP :
    feedbackVertexSetTreeConvexDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hp, hc, hs⟩ := FeedbackVertexSetBipartite.exists_verifier
  refine ⟨Polynomial.C 145 * (Polynomial.X + 1) ^ 2, verify V, polyVerify hp, fun x => ⟨?_, ?_⟩⟩
  · intro h
    cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [feedbackVertexSetTreeConvexDec, hx] at h
    | some i =>
      obtain ⟨n, es, K⟩ := i
      simp only [feedbackVertexSetTreeConvexDec, hx, decide_eq_true_eq] at h
      have hb : FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec x := by
        simp only [FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec, hx, decide_eq_true_eq]
        obtain ⟨X, bip, -⟩ := h.1.2
        exact ⟨⟨h.1.1, bip.isBipartite⟩, h.2⟩
      obtain ⟨w, hw, hv⟩ := hc x hb
      obtain ⟨R, hr, hl, hsize⟩ := check_complete h.1
      refine ⟨delimit w ++ bitEncode R, ?_, ?_⟩
      · have := short_rows hx hl hsize
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have hpos : 0 < (x.length + 1) ^ 2 := by positivity
        omega
      · simp only [verify, firstFrame_delimit, afterFrame_delimit, hv, bitDecode_bitEncode,
          Option.isSome_some, Bool.true_and, raw_eq hx (bitDecode_bitEncode R), hr]
  · rintro ⟨w, -, h⟩
    simp only [verify, Bool.and_eq_true] at h
    obtain ⟨⟨hv, hw⟩, hr⟩ := h
    have hb := hs x _ hv
    cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec, hx] at hb
    | some i =>
      obtain ⟨n, es, K⟩ := i
      simp only [FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec, hx,
        decide_eq_true_eq] at hb
      obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hw
      simp only [feedbackVertexSetTreeConvexDec, hx, decide_eq_true_eq]
      exact ⟨⟨hb.1.1, check_sound hb.1.1 ((raw_eq hx hR).symm.trans hr)⟩, hb.2⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvex
