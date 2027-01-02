/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanEvenBiconditional
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.ContourLinksExits
import Mathlib.Combinatorics.SimpleGraph.Trails
import MathlibExt.Combinatorics.SimpleGraph.Lattice.DartInjective
import MathlibExt.Combinatorics.SimpleGraph.Lattice.EdgeFlipClosedContour
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.Tuple.Reflection

/-!
# Noninterleaving exits of a square lattice tree

Cutting along a tree leaves an ordered list of outgoing steps, with the left face of
one step equal to the right face of the next. An edge omitted by the tree closes a
trail with its tree path. Between a second exit and its reverse, the boundary cannot
cross that closed trail exactly once.
-/

@[expose] public section

namespace StatMech.Lattice

open SimpleGraph (Walk)

private lemma degree_eq_count_edges {u v : Site 2} {p : (hypercubicLattice 2).Walk u v}
    (hp : p.IsTrail) (x : Site 2) :
    jce_degree p.edges.toFinset x = p.edges.countP (fun e => x ∈ e) := by
  induction p with
  | nil => simp [jce_degree]
  | @cons a b c hab p ih =>
    obtain ⟨ht, hn⟩ := (Walk.isTrail_cons hab p).mp hp
    have he : s(a, b) ∉ (p.edges.toFinset : Set (Sym2 (Site 2))) := by simpa using hn
    rw [Walk.edges_cons, List.toFinset_cons, Finset.coe_insert, List.countP_cons, ← ih ht]
    simp only [decide_eq_true_eq, Sym2.mem_iff]
    by_cases ha : x = a
    · subst x
      rw [jeb_jce_degree_insert_endpoint _ a b hab he, ite_eq_left (Or.inl rfl)]
    by_cases hb : x = b
    · subst x
      rw [Sym2.eq_swap, jeb_jce_degree_insert_endpoint _ b a hab.symm (by
        rw [Sym2.eq_swap]; exact he), ite_eq_left (Or.inr rfl)]
    rw [jeb_jce_degree_insert_other _ a b x ha hb, ite_eq_right (not_or.mpr ⟨ha, hb⟩), add_zero]

/-- The undirected edge set of a closed square lattice trail is an even contour. -/
theorem closedContour_of_isTrail {u : Site 2} {p : (hypercubicLattice 2).Walk u u}
    (hp : p.IsTrail) : jce_ClosedContour p.edges.toFinset := by
  intro x
  rw [degree_eq_count_edges hp, hp.even_countP_edges_iff]
  exact fun h => (h rfl).elim

private lemma face_flip {E : Finset (Sym2 (Site 2))} (hE : jce_ClosedContour E) (d : Dart) :
    s(d.tail, d.head) ∈ E ↔ (jce_phi E (dartFace d.rev) ↔ ¬jce_phi E (dartFace d)) := by
  obtain ⟨p, q, hd⟩ := d
  obtain ⟨i, rfl⟩ := jeb_exists_jce_nbr p q hd
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℤ, p = ![x, y] := ⟨p 0, p 1, (FinVec.etaExpand_eq p).symm⟩
  have key := jce_phi_compat jce_horizStepResidue_holds E hE
  have e := key _ _ (jwc_faceAdj_SE_NE x y)
  have n := key _ _ (jwc_faceAdj_NE_NW x y)
  have w := key _ _ (jwc_faceAdj_NW_SW x y)
  have s := key _ _ (jwc_faceAdj_SW_SE x y)
  rw [jwc_shared_SE_NE, Finset.mem_coe] at e
  rw [jwc_shared_NE_NW, Finset.mem_coe] at n
  rw [jwc_shared_NW_SW, Sym2.eq_swap, Finset.mem_coe] at w
  rw [jwc_shared_SW_SE, Sym2.eq_swap, Finset.mem_coe] at s
  fin_cases i
  · simpa [dartFace, Dart.rev, jce_nbr, negPart, rot90Fun, sub_eq_add_neg] using e
  · simpa [dartFace, Dart.rev, jce_nbr, negPart, rot90Fun, sub_eq_add_neg] using w
  · simpa [dartFace, Dart.rev, jce_nbr, negPart, rot90Fun, sub_eq_add_neg] using n
  · simpa [dartFace, Dart.rev, jce_nbr, negPart, rot90Fun, sub_eq_add_neg] using s

private lemma same_color {E : Finset (Sym2 (Site 2))} (hE : jce_ClosedContour E)
    {a b : Dart} {l : List Dart}
    (hc : (a :: (l ++ [b])).IsChain (fun d e => dartFace d = dartFace e.rev))
    (hl : ∀ d ∈ l, s(d.tail, d.head) ∉ E) :
    jce_phi E (dartFace a) ↔ jce_phi E (dartFace b.rev) := by
  induction l generalizing a with
  | nil => rw [List.isChain_pair.mp hc]
  | cons d l ih =>
    obtain ⟨had, hdb⟩ := List.isChain_cons_cons.mp hc
    rw [had, ← ih hdb (fun e he => hl e (List.mem_cons_of_mem _ he))]
    have h := mt (face_flip hE d).mpr (hl d (by simp))
    tauto

/-- In a boundary chain from `f` to its reverse, suppose `e` occurs once in between.
If a trail joins the ends of `e` without using `e` or any intervening edge, the reverse
of `e` must occur in between as well. In particular two omitted tree edges cannot
alternate around the tree. -/
theorem rev_mem_between_exits {f e : Dart} {l r : List Dart}
    (hc : (f :: (l ++ e :: (r ++ [f.rev]))).IsChain (fun d g => dartFace d = dartFace g.rev))
    (he : e ∉ l ++ r) {p : (hypercubicLattice 2).Walk e.head e.tail} (hp : p.IsTrail)
    (hp' : s(e.tail, e.head) ∉ p.edges) (hd : ∀ d ∈ l ++ r, s(d.tail, d.head) ∉ p.edges) :
    e.rev ∈ l ++ r := by
  by_contra hn
  have hE := closedContour_of_isTrail ((Walk.isTrail_cons e.adj p).mpr ⟨hp, hp'⟩)
  have ho (d : Dart) (hm : d ∈ l ++ r) :
      s(d.tail, d.head) ∉ (Walk.cons e.adj p).edges.toFinset := by
    rw [List.mem_toFinset, Walk.edges_cons, List.mem_cons, Sym2.eq_iff]
    rintro ((⟨ht, hh⟩ | ⟨ht, hh⟩) | h)
    · exact he ((Dart.ext ht hh : d = e) ▸ hm)
    · exact hn ((Dart.ext ht hh : d = e.rev) ▸ hm)
    · exact hd d hm h
  obtain ⟨hl, hr⟩ := List.isChain_cons_split.mp hc
  have h₁ := same_color hE hl (fun d h => ho d (List.mem_append_left _ h))
  have h₂ := same_color hE hr (fun d h => ho d (List.mem_append_right _ h))
  rw [Dart.rev_rev] at h₂
  have h₃ := (face_flip hE e).mp (by simp)
  exact iff_not_self ((h₂.trans h₁).trans h₃)

private lemma star_faces (p : Site 2) (a b c f : Dart) (ha : a.tail = p) (hb : b.tail = p)
    (hc : c.tail = p) (hf : f.tail = p) (da : a.dir = ![1, 0]) (db : b.dir = ![0, 1])
    (dc : c.dir = ![-1, 0]) (df : f.dir = ![0, -1]) :
    [a, b, c, f, a].IsChain (fun e g => dartFace e = dartFace g.rev) := by
  have ra : a.rev.dir = ![-1, 0] := by rw [Dart.dir_rev, da]; decide
  have rb : b.rev.dir = ![0, -1] := by rw [Dart.dir_rev, db]; decide
  have rc : c.rev.dir = ![1, 0] := by rw [Dart.dir_rev, dc]; decide
  have rf : f.rev.dir = ![0, 1] := by rw [Dart.dir_rev, df]; decide
  have hx (e : Dart) : e.head = e.tail + e.dir := by rw [Dart.dir_def, add_sub_cancel]
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
    dartFace_of_dir_right a da, dartFace_of_dir_up b db, dartFace_of_dir_left c dc,
    dartFace_of_dir_down f df, dartFace_of_dir_right c.rev rc, dartFace_of_dir_up f.rev rf,
    dartFace_of_dir_left a.rev ra, dartFace_of_dir_down b.rev rb, Dart.rev_tail, hx,
    ha, hb, hc, hf, da, db, dc, df]
  simp [sub_eq_add_neg]

/-- The outgoing darts at a site, listed in face order beginning with `d`. -/
theorem exists_exit_order (d : Dart) : ∃ a b c : Dart,
    [d, a, b, c].Nodup ∧ (∀ e : Dart, e ∈ [d, a, b, c] ↔ e.tail = d.tail) ∧
    [d, a, b, c, d].IsChain (fun e f => dartFace e = dartFace f.rev) := by
  generalize hp : d.tail = p
  let a := mkDart p ![1, 0] (by simp [unitWt, Fin.sum_univ_two])
  let b := mkDart p ![0, 1] (by simp [unitWt, Fin.sum_univ_two])
  let c := mkDart p ![-1, 0] (by simp [unitWt, Fin.sum_univ_two])
  let f := mkDart p ![0, -1] (by simp [unitWt, Fin.sum_univ_two])
  have hm (e : Dart) : e ∈ [a, b, c, f] ↔ e.tail = p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> rfl
    intro he
    rcases dartDir_cases e with h | h | h | h
    · exact Or.inl (dart_eq_of_tail_dir he (h.trans (mkDart_dir ..).symm))
    · exact Or.inr (.inr (.inl (dart_eq_of_tail_dir he (h.trans (mkDart_dir ..).symm))))
    · exact Or.inr (.inl (dart_eq_of_tail_dir he (h.trans (mkDart_dir ..).symm)))
    · exact Or.inr (.inr (.inr (dart_eq_of_tail_dir he (h.trans (mkDart_dir ..).symm))))
  have hn : [a, b, c, f].Nodup := by
    apply List.Nodup.of_map Dart.dir
    simp only [List.map_cons, List.map_nil, a, b, c, f, mkDart_dir]
    decide
  have hc := star_faces p a b c f rfl rfl rfl rfl (mkDart_dir ..) (mkDart_dir ..)
    (mkDart_dir ..) (mkDart_dir ..)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
  have hd := (hm d).mpr hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨b, c, f, hn, hm, by simpa using hc⟩
  · refine ⟨c, f, a, ?_, ?_, by simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]⟩
    · exact List.nodup_append_comm.mp (show ([a] ++ [b, c, f]).Nodup from hn)
    · intro e; rw [← hm]; simp only [List.mem_cons, List.not_mem_nil]; tauto
  · refine ⟨f, a, b, ?_, ?_, by simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]⟩
    · exact List.nodup_append_comm.mp (show ([a, b] ++ [c, f]).Nodup from hn)
    · intro e; rw [← hm]; simp only [List.mem_cons, List.not_mem_nil]; tauto
  · refine ⟨a, b, c, ?_, ?_, by simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]⟩
    · exact List.nodup_append_comm.mp (show ([a, b, c] ++ [f]).Nodup from hn)
    · intro e; rw [← hm]; simp only [List.mem_cons, List.not_mem_nil]; tauto

/-- Replace an exit by the three new exits at its head. The other endpoint of each
splice still sees the same face, even at the beginning or end of the list. -/
theorem splice_exit_order {l r : List Dart} {d a b c : Dart}
    (hc : (l ++ d :: r).IsChain (fun e f => dartFace e = dartFace f.rev))
    (ho : [d.rev, a, b, c, d.rev].IsChain (fun e f => dartFace e = dartFace f.rev)) :
    (l ++ a :: b :: c :: r).IsChain (fun e f => dartFace e = dartFace f.rev) := by
  obtain ⟨hl, hr⟩ := List.isChain_split.mp hc
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Dart.rev_rev] at ho
  refine List.isChain_split.mpr ⟨?_, .cons_cons ho.2.1 (.cons_cons ho.2.2.1 ?_)⟩
  · simpa [List.isChain_append, ho.1] using hl
  · simpa only [List.isChain_cons, ho.2.2.2] using hr

/-- A trail through `S` that avoids all the undirected edges represented in `l`. -/
def ExitRoute (S : Finset (Site 2)) (l : List Dart) (x y : Site 2) : Prop :=
  ∃ p : (hypercubicLattice 2).Walk x y, p.IsTrail ∧ (∀ z ∈ p.support, z ∈ S) ∧
    ∀ e ∈ l, s(e.tail, e.head) ∉ p.edges

/-- An ordered boundary of a connected set of lattice sites. It lists all exits from
`S` and may retain both orientations of internal edges, provided that the remaining
edges still connect `S`. -/
structure ExitBoundary (S : Finset (Site 2)) (l : List Dart) : Prop where
  nodup : l.Nodup
  chain : l.IsChain (fun e f => dartFace e = dartFace f.rev)
  source : ∀ d ∈ l, d.tail ∈ S
  outside : ∀ d : Dart, d.tail ∈ S → d.head ∉ S → d ∈ l
  inside : ∀ d ∈ l, d.head ∈ S → d.rev ∈ l
  join : ∀ x ∈ S, ∀ y ∈ S, ExitRoute S l x y

variable {S : Finset (Site 2)} {L l r : List Dart} {d : Dart}

private lemma route_self {x : Site 2} (hx : x ∈ S) : ExitRoute S L x x :=
  ⟨.nil, .nil, by simpa using hx, by simp⟩

private lemma route_reverse {x y : Site 2} (h : ExitRoute S L x y) : ExitRoute S L y x := by
  obtain ⟨p, hp, hs, he⟩ := h
  exact ⟨p.reverse, hp.reverse, by simpa using hs, by simpa using he⟩

/-- At the root all four directions are exits. -/
theorem exists_singleton_exitBoundary (x : Site 2) :
    ∃ L : List Dart, ExitBoundary {x} L ∧ L.length = 4 := by
  let d := mkDart x ![1, 0] (by simp [unitWt, Fin.sum_univ_two])
  obtain ⟨a, b, c, hn, hm, hc⟩ := exists_exit_order d
  refine ⟨[d, a, b, c], ⟨hn, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact List.IsChain.left_of_append (l₂ := [d]) hc
  · intro e he; exact Finset.mem_singleton.mpr ((hm e).mp he)
  · intro e he _; exact (hm e).mpr (Finset.mem_singleton.mp he)
  · intro e _ he; exact (hm e.rev).mpr (Finset.mem_singleton.mp he)
  · intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact route_self (by simp)

private lemma route_enlarge {x y : Site 2} (hp : ExitRoute S (l ++ d :: r) x y)
    {t : List Dart} (ht : ∀ e ∈ t, e.tail = d.head) (hd : d.head ∉ S) :
    ExitRoute (insert d.head S) (l ++ t ++ r) x y := by
  obtain ⟨p, h, hs, he⟩ := hp
  refine ⟨p, h, fun z hz => Finset.mem_insert_of_mem (hs z hz), ?_⟩
  intro e hem
  simp only [List.mem_append] at hem
  rcases hem with (hm | hm) | hm
  · exact he e (by simp [hm])
  · intro hbad
    exact hd (ht e hm ▸ hs e.tail (p.fst_mem_support_of_mem_edges hbad))
  · exact he e (by simp [hm])

private lemma route_from_leaf (h : ExitBoundary S (l ++ d :: r)) (hd : d.head ∉ S)
    {t : List Dart} (ht : ∀ e ∈ t, e.tail = d.head) (hn : d.rev ∉ t) {y : Site 2} (hy : y ∈ S) :
    ExitRoute (insert d.head S) (l ++ t ++ r) d.head y := by
  have hu := h.source d (by simp)
  have hr := h.join _ hu y hy
  obtain ⟨p, hp, hs, he⟩ := hr
  have he' : s(d.head, d.tail) ∉ p.edges := by rw [Sym2.eq_swap]; exact he d (by simp)
  refine ⟨.cons d.adj.symm p, (Walk.isTrail_cons _ _).mpr ⟨hp, he'⟩, ?_, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (hs z hz)
  intro e hem
  have hnd : d ∉ l ++ r := by
    have hno := h.nodup
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hno
    exact fun hmem => (List.mem_append.mp hmem).elim
      (fun hm => hno.2.2 _ hm _ (Or.inl rfl) rfl) hno.2.1.1
  have htail : e ∈ l ++ r → e.tail ∈ S := fun hm => h.source e (by
    simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto)
  have hh : e ∈ l ++ r ∨ e ∈ t := by simp only [List.mem_append] at hem ⊢; tauto
  rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff]
  rintro ((⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | hbad)
  · rcases hh with hm | hm
    · exact hd (h₁ ▸ htail hm)
    · exact hn ((Dart.ext h₁ h₂ : e = d.rev) ▸ hm)
  · have hEq : e = d := Dart.ext h₁ h₂
    subst e
    exact hh.elim hnd fun hm => hd (ht d hm ▸ hu)
  · rcases hh with hm | hm
    · exact he e (by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto) hbad
    · exact hd (ht e hm ▸ hs e.tail (p.fst_mem_support_of_mem_edges hbad))

/-- Grow the boundary by one fresh site along an exit `d`. The three entries
inserted in its place are precisely the remaining directions at the new site. -/
theorem ExitBoundary.attach (h : ExitBoundary S (l ++ d :: r)) (hd : d.head ∉ S) :
    ∃ t : List Dart, t.length = 3 ∧ (∀ e, e ∈ t ↔ e.tail = d.head ∧ e ≠ d.rev) ∧
      ExitBoundary (insert d.head S) (l ++ t ++ r) := by
  obtain ⟨a, b, c, hn, hm, hc⟩ := exists_exit_order d.rev
  let t := [a, b, c]
  obtain ⟨hrev, htn⟩ := List.nodup_cons.mp hn
  have ht (e : Dart) : e ∈ t ↔ e.tail = d.head ∧ e ≠ d.rev := by
    rw [← Dart.rev_tail, ← hm, List.mem_cons (b := d.rev)]
    change e ∈ t ↔ (e = d.rev ∨ e ∈ t) ∧ e ≠ d.rev
    exact ⟨fun he => ⟨.inr he, fun heq => hrev (heq ▸ he)⟩,
      fun he => he.1.resolve_left he.2⟩
  have htail : ∀ e ∈ t, e.tail = d.head := fun e he => ((ht e).mp he).1
  have hu : d.tail ∈ S := h.source _ (by simp)
  have hno := h.nodup
  rw [List.nodup_append, List.nodup_cons] at hno
  have hdisj (e : Dart) (he : e ∈ l ++ r) : e.tail ∈ S ∧ e ≠ d := by
    constructor
    · exact h.source _ (by simp only [List.mem_append, List.mem_cons] at he ⊢; tauto)
    · rintro rfl
      exact (List.mem_append.mp he).elim
        (fun hh => hno.2.2 _ hh _ (by simp) rfl) hno.2.1.1
  have hm' (e : Dart) : e ∈ l ++ t ++ r ↔
      (e ∈ l ++ d :: r ∧ e ≠ d) ∨ (e.tail = d.head ∧ e ≠ d.rev) := by
    rw [← ht]
    have hne : e ∈ l ++ r → e ≠ d := fun he => (hdisj e he).2
    simp only [List.mem_append, List.mem_cons] at hne ⊢
    tauto
  refine ⟨t, rfl, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hno.1, htn, ?_⟩, hno.2.1.2, ?_⟩
    · rintro e he f hf rfl
      exact hd (htail e hf ▸ (hdisj e (List.mem_append_left _ he)).1)
    · rintro e he f hf rfl
      rcases List.mem_append.mp he with he | he
      · exact hno.2.2 _ he _ (List.mem_cons_of_mem _ hf) rfl
      · exact hd (htail e he ▸ (hdisj e (List.mem_append_right _ hf)).1)
  · rw [List.append_assoc]
    exact splice_exit_order h.chain hc
  · intro e he
    rcases (hm' e).mp he with h₁ | h₂
    · exact Finset.mem_insert_of_mem (h.source _ h₁.1)
    · exact Finset.mem_insert.mpr (.inl h₂.1)
  · intro e he hx
    rw [Finset.mem_insert, not_or] at hx
    rw [hm']
    rcases Finset.mem_insert.mp he with ht' | ht'
    · exact .inr ⟨ht', fun heq => hx.2 (heq.symm ▸ hu)⟩
    · exact .inl ⟨h.outside e ht' hx.2, fun heq => hx.1 (congrArg Dart.head heq)⟩
  · intro e he hx
    rw [hm']
    rcases Finset.mem_insert.mp hx with heq | hold
    · refine .inr ⟨heq, fun hrev' => ?_⟩
      have heq' : e = d := congrArg Dart.rev hrev'
      subst e
      exact ((hm' d).mp he).elim (fun a => a.2 rfl) (fun a => hd (a.1 ▸ hu))
    · have hne : e.rev ≠ d := fun hrd => hd (congrArg Dart.head hrd ▸ h.source e (by
        rcases (hm' e).mp he with hh | hh
        · exact hh.1
        · exact (hh.2 (congrArg Dart.rev hrd)).elim))
      refine .inl ⟨?_, hne⟩
      rcases (hm' e).mp he with hh | hh
      · exact h.inside _ hh.1 hold
      · exact h.outside _ hold (by rw [Dart.rev_head, hh.1]; exact hd)
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · exact route_self (by simp)
    · exact route_from_leaf h hd htail hrev hy
    · exact route_reverse (route_from_leaf h hd htail hrev hx)
    · exact route_enlarge (h.join _ hx _ hy) htail hd

/-- Every internal exit strictly between two reverse darts has its own reverse
in the same interval. Thus the pairs of internal exits do not alternate. -/
theorem ExitBoundary.nested (h : ExitBoundary S L) {f e : Dart} {m : List Dart}
    (hi : f :: (m ++ [f.rev]) <:+: L) (he : e ∈ m) (hx : e.head ∈ S) : e.rev ∈ m := by
  have sub : ∀ d ∈ m, d ∈ L := fun d hd => hi.sublist.subset (by simp [hd])
  obtain ⟨p, hp, _, havoid⟩ := h.join _ hx _ (h.source e (sub e he))
  have hno := (h.nodup.sublist hi.sublist).of_cons.of_append_left
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp he
  rw [List.nodup_append, List.nodup_cons] at hno
  have he' : e ∉ l ++ r := fun hem => (List.mem_append.mp hem).elim
    (fun hh => hno.2.2 _ hh _ (by simp) rfl) hno.2.1.1
  have hc := h.chain.infix hi
  rw [List.append_assoc, List.cons_append] at hc
  have hm := rev_mem_between_exits hc he' hp (havoid _ (sub e (by simp)))
    (fun d hd => havoid _ (sub d (by simp only [List.mem_append, List.mem_cons] at hd ⊢; tauto)))
  simp only [List.mem_append, List.mem_cons] at hm ⊢
  tauto

end StatMech.Lattice
