/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Cographs: connectedness, complementation, and twins

We use induced containment of the four-vertex path directly. A cut vertex in a connected
graph either is universal or reveals an induced four-vertex path. This gives the recursive
decomposition into disjoint unions and joins, and lets twins be lifted from a smaller part.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private def p4Compl : pathGraph 4 ↪g (pathGraph 4)ᶜ where
  toFun := ![1, 3, 0, 2]
  inj' := by decide
  map_rel_iff' := by decide

private lemma p4_transfer {H : SimpleGraph V} (p : pathGraph 4 ⊴ Hᶜ) : pathGraph 4 ⊴ H := by
  exact (show pathGraph 4 ⊴ _ from ⟨p4Compl⟩).trans (by simpa using p.compl)

private lemma four {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : ¬G.Adj a c) (bd : ¬G.Adj b d) (ad : ¬G.Adj a d) : pathGraph 4 ⊴ G := by
  have ha : a ≠ c := fun eq => ad (eq ▸ cd)
  have hb : b ≠ d := fun eq => ad (eq ▸ ab)
  have hd : a ≠ d := fun eq => ac (eq ▸ cd.symm)
  let f : Fin 4 → V := ![a, b, c, d]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [f, ab.ne, bc.ne, cd.ne, ha, hb, hd, ne_comm]
  · intro i j; change G.Adj (f i) (f j) ↔ _
    fin_cases i <;> fin_cases j <;> simp [f, pathGraph_adj] <;> grind [G.adj_comm]

private abbrev deleted (G : SimpleGraph V) (v : V) := G.induce ({v}ᶜ : Set V)

-- Each component left by deleting v has a neighbor of v.
private lemma touches (con : G.Connected) (v : V) (c : (deleted G v).ConnectedComponent) :
    ∃ x : c, G.Adj x.val.val v := by
  let S : Set V := {w | ∃ h : w ≠ v, (⟨w, h⟩ : ↥({v}ᶜ : Set V)) ∈ c.supp}
  have mem : c.out.val ∈ S := ⟨c.out.property, c.out_eq⟩
  obtain ⟨d, _, left, right⟩ := (con.preconnected c.out.val v).some.exists_boundary_dart S mem
    (by rintro ⟨h, _⟩; exact h rfl)
  obtain ⟨h, hc⟩ := left
  have dst : d.snd = v := by
    by_contra h'
    exact right ⟨h', c.mem_supp_of_adj_mem_supp hc
      (show (deleted G v).Adj ⟨d.fst, h⟩ ⟨d.snd, h'⟩ from d.adj)⟩
  exact ⟨⟨⟨_, h⟩, hc⟩, dst ▸ d.adj⟩

private lemma cut_path (con : G.Connected) {v z : V} (zv : z ≠ v) (miss : ¬G.Adj z v)
    (disc : ¬(deleted G v).Connected) : pathGraph 4 ⊴ G := by
  classical
  let H := deleted G v
  let z' : ↥({v}ᶜ : Set V) := ⟨z, zv⟩
  let C := H.connectedComponentMk z'
  have someV : Nonempty ↥({v}ᶜ : Set V) := ⟨z'⟩
  have nt : Nontrivial H.ConnectedComponent := by
    apply not_subsingleton_iff_nontrivial.mp
    intro h; exact disc ⟨subsingleton_connectedComponent_iff.mp h⟩
  obtain ⟨D, diff⟩ := exists_ne C
  obtain ⟨w, wv⟩ := touches con v C
  obtain ⟨y, yv⟩ := touches con v D
  let start : C := ⟨z', rfl⟩
  let S : Set C := {u | ¬G.Adj u.val.val v}
  obtain ⟨e, _, left, right⟩ :=
    (C.connected_toSimpleGraph.preconnected start w).some.exists_boundary_dart
      S miss (fun h => h wv)
  -- The boundary edge in C goes from a nonneighbor of v to a neighbor. A neighbor
  -- in the different component D closes the four-vertex path, without a chord.
  have apart (a : C) : ¬G.Adj a.val.val y.val.val := fun adj =>
    diff (D.mem_supp_iff _ |>.mp y.property |>.symm.trans (C.mem_supp_of_adj_mem_supp a.property
      (show H.Adj a.val y.val from adj)))
  exact four (show G.Adj e.fst.val.val e.snd.val.val from e.adj) (not_not.mp right) yv.symm
    left (apart _) (apart _)

private lemma connected_obstruction [Finite V] [Nontrivial V] (cg : G.Connected)
    (cc : Gᶜ.Connected) : pathGraph 4 ⊴ G := by
  classical
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    obtain ⟨v, det⟩ := cg.exists_connected_induce_compl_singleton_of_finite_nontrivial
    obtain ⟨a, va⟩ := cg.preconnected.exists_adj_of_nontrivial v
    obtain ⟨b, vb⟩ := cc.preconnected.exists_adj_of_nontrivial v
    let S := ({v}ᶜ : Set V)
    let A : S := ⟨a, va.ne.symm⟩
    let B : S := ⟨b, vb.1.symm⟩
    have nt : Nontrivial S := ⟨A, B, fun eq => by
      have ab : a = b := congrArg Subtype.val eq
      exact vb.2 (ab ▸ va)⟩
    have comp : (G.induce S)ᶜ = Gᶜ.induce S := by ext x y; simp [compl_adj, Subtype.ext_iff]
    by_cases both : (Gᶜ.induce S).Connected
    · have small : Nat.card S < n := by
        let := Fintype.ofFinite V
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (show v ∉ S from by simp [S])
      obtain ⟨p⟩ := ih _ small (G := G.induce S) det (comp ▸ both) rfl
      exact ⟨(Embedding.induce S).comp p⟩
    · apply p4_transfer; exact cut_path cc va.ne.symm (fun e => e.2 va.symm) both

private lemma complConnected : (pathGraph 4)ᶜ.Connected :=
  (connected_pathGraph_add_one 3).map p4Compl.toHom
    (Finite.surjective_of_injective p4Compl.injective)

/-- **Cograph decomposition by connectedness and complementation.** A finite simple graph has
no induced four-vertex path if and only if every induced subgraph on at least two vertices
is disconnected or has disconnected complement.

Source: L. Eroh, C. X. Kang and E. Yi, *On Zero Forcing Number of Graphs and Their Complements*,
[Remark 2.7, p. 4](https://arxiv.org/pdf/1402.1962#page=4), citing Theorem 2 of D. G. Corneil,
H. Lerchs and L. Stewart Burlingham, *Complement reducible graphs*. -/
public theorem p4_free_iff_induced_disconnected_or_compl [Finite V] : ¬pathGraph 4 ⊴ G ↔
    ∀ S : Set V, 2 ≤ Nat.card S → ¬(G.induce S).Connected ∨ ¬(G.induce S)ᶜ.Connected := by
  constructor
  · intro free S card; rw [or_iff_not_imp_left, Classical.not_not]; intro con cc
    have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    exact free ((connected_obstruction con cc).trans (Embedding.induce S).isIndContained)
  · rintro rule ⟨p⟩
    let e := p.isoInduceRange
    have size : Nat.card (Set.range p) = 4 := by rw [← Nat.card_congr e.toEquiv]; simp
    have con := e.connected_iff.mp (connected_pathGraph_add_one 3)
    have cc := complConnected.map (Embedding.complEquiv e.toEmbedding).toHom e.surjective
    exact ((rule _ (by omega : 2 ≤ Nat.card (Set.range p))).resolve_left (not_not.mpr con)) cc

/-- **Twins in a simple graph.** Distinct vertices are twins when every other vertex is
adjacent to both or to neither. The twins themselves may or may not be adjacent.

Source: M. Chudnovsky, A. Scott, P. Seymour and S. Spirkl, *Twisted cographs*,
[§1, p. 1](https://people.maths.ox.ac.uk/scott/Papers/antitwins.pdf#page=3), definition of twins. -/
@[expose] public def AreTwins (G : SimpleGraph V) (a b : V) : Prop :=
  a ≠ b ∧ ∀ x, x ≠ a → x ≠ b → (G.Adj a x ↔ G.Adj b x)

private lemma twins_compl {a b : V} (h : Gᶜ.AreTwins a b) : G.AreTwins a b := by
  refine ⟨h.1, fun x xa xb => ?_⟩
  classical
  simpa [compl_adj, xa.symm, xb.symm] using not_congr (h.2 x xa xb)

private lemma twins_of_disconnected [Finite V] [Nontrivial V] (disc : ¬G.Connected)
    (smaller : ∀ c : G.ConnectedComponent, Nontrivial c → Nat.card c < Nat.card V →
      ∃ a b : c, c.toSimpleGraph.AreTwins a b) : ∃ a b, G.AreTwins a b := by
  classical
  by_cases no : G = ⊥
  · obtain ⟨a, b, ne⟩ := exists_pair_ne V; exact ⟨a, b, ne, by simp [no]⟩
  obtain ⟨x, y, xy⟩ := ne_bot_iff_exists_adj.mp no
  let c := G.connectedComponentMk x
  have hx : x ∈ c.supp := rfl
  have hy := c.mem_supp_of_adj_mem_supp hx xy
  have nt : Nontrivial c := ⟨⟨x, hx⟩, ⟨y, hy⟩, fun e => xy.ne (congrArg Subtype.val e)⟩
  obtain ⟨w, hw⟩ : ∃ w, w ∉ c.supp := by
    by_contra! every; exact disc ⟨fun i j => c.reachable_of_mem_supp (every i) (every j)⟩
  have lt : Nat.card c < Nat.card V := by
    let := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt hw
  obtain ⟨a, b, ne, same⟩ := smaller c nt lt
  refine ⟨a.val, b.val,Subtype.coe_ne_coe.mpr ne, fun z za zb => ?_⟩
  by_cases hz : z ∈ c.supp
  · exact same ⟨z, hz⟩ (fun eq => za (congrArg Subtype.val eq))
      (fun eq => zb (congrArg Subtype.val eq))
  · exact ⟨fun adj => (hz (c.mem_supp_of_adj_mem_supp a.property adj)).elim,
      fun adj => (hz (c.mem_supp_of_adj_mem_supp b.property adj)).elim⟩

private lemma find_twins [Finite V] [Nontrivial V] (free : ¬pathGraph 4 ⊴ G) :
    ∃ a b, G.AreTwins a b := by
  classical
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    have recurse {J : SimpleGraph V} (disc : ¬J.Connected) (no : ¬pathGraph 4 ⊴ J) :=
      twins_of_disconnected disc (fun c nt lt => ih _ (lt.trans_eq hn) (G := c.toSimpleGraph)
        (fun path => no (path.trans (Embedding.induce c.supp).isIndContained)) rfl)
    by_cases con : G.Connected
    · have disc : ¬Gᶜ.Connected := fun cc => free (connected_obstruction con cc)
      obtain ⟨a, b, h⟩ := recurse disc (fun path => free (p4_transfer path))
      exact ⟨a, b, twins_compl h⟩
    · exact recurse con free

private lemma no_p4_twins : ∀ a b, ¬(pathGraph 4).AreTwins a b := by unfold AreTwins; decide

/-- **Twin characterization of cographs.** A finite simple graph is induced-four-path-free
if and only if each induced subgraph on at least two vertices contains a pair of twins.
Their neighborhoods are compared inside the induced subgraph, not in the ambient graph.

Source: M. Chudnovsky, A. Scott, P. Seymour and S. Spirkl, *Twisted cographs*,
[§1, p. 1](https://people.maths.ox.ac.uk/scott/Papers/antitwins.pdf#page=3), for the equivalence
of excluding an induced four-vertex path and construction by repeated twin additions in
nonempty graphs. The hereditary formulation and the vacuous empty case are proved here. -/
public theorem p4_free_iff_induced_has_twins [Finite V] : ¬pathGraph 4 ⊴ G ↔
    ∀ S : Set V, 2 ≤ Nat.card S → ∃ a b : S, (G.induce S).AreTwins a b := by
  constructor
  · intro free S card
    have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    exact find_twins fun p => free (p.trans (Embedding.induce S).isIndContained)
  · rintro rule ⟨p⟩
    let e := p.isoInduceRange
    have size : Nat.card (Set.range p) = 4 := by rw [← Nat.card_congr e.toEquiv]; simp
    obtain ⟨a, b, ne, same⟩ := rule _ (by omega : 2 ≤ Nat.card (Set.range p))
    apply no_p4_twins (e.symm a) (e.symm b)
    refine ⟨e.symm.injective.ne ne, fun z za zb => ?_⟩
    rw [← e.map_adj_iff, ← e.map_adj_iff (v := e.symm b), e.apply_symm_apply, e.apply_symm_apply]
    exact same _ (fun eq => za (e.toEquiv.eq_symm_apply.mpr eq))
      (fun eq => zb (e.toEquiv.eq_symm_apply.mpr eq))

private def twinSwap [DecidableEq V] {a b : V} (h : G.AreTwins a b) : G ≃g G where
  toEquiv := Equiv.swap a b
  map_rel_iff' := by
    intro x y; change G.Adj (Equiv.swap a b x) (Equiv.swap a b y) ↔ G.Adj x y
    by_cases xa : x = a <;> by_cases xb : x = b <;> by_cases ya : y = a <;> by_cases yb : y = b <;>
      simp_all [Equiv.swap_apply_def, G.adj_comm] <;> grind [h.2, G.adj_comm]

private lemma remove_twin {a b : V} (h : G.AreTwins a b) :
    ¬pathGraph 4 ⊴ G ↔ ¬pathGraph 4 ⊴ deleted G a := by
  classical
  constructor
  · exact fun free p => free (p.trans (Embedding.induce _).isIndContained)
  · rintro free ⟨p⟩
    -- An induced P₄ cannot use both twins. If it uses just the deleted twin, swap it.
    have restrict (q : pathGraph 4 ↪g G) (out : ∀ i, q i ≠ a) : False :=
      free ⟨⟨⟨fun i => ⟨q i, out i⟩, fun _ _ eq => q.injective (congrArg Subtype.val eq)⟩,
        fun {_ _} => q.map_rel_iff⟩⟩
    by_cases pa : ∃ i, p i = a
    · obtain ⟨i, rfl⟩ := pa
      by_cases pb : ∃ j, p j = b
      · obtain ⟨j, rfl⟩ := pb
        exact no_p4_twins i j ⟨fun eq => h.1 (congrArg p eq), fun k ki kj => by
          simpa only [p.map_adj_iff] using h.2 (p k) (p.injective.ne ki) (p.injective.ne kj)⟩
      · apply restrict ((twinSwap h).toEmbedding.comp p); intro k eq
        have eq' : Equiv.swap (p i) b (p k) = Equiv.swap (p i) b b := by
          rw [Equiv.swap_apply_right]; exact eq
        exact pb ⟨k, (Equiv.swap _ _).injective eq'⟩
    · exact restrict p (by simpa using pa)

-- A label orders the deletions. At x only higher-labelled vertices survive.
private def orderOK (G : SimpleGraph V) (f : V ↪ ℕ) : Prop :=
  ∀ x, (∃ z, f x < f z) → ∃ y, f x < f y ∧ ∀ z, f x < f z → z ≠ y → (G.Adj x z ↔ G.Adj y z)

private lemma elimination [Finite V] : (¬pathGraph 4 ⊴ G) ↔ ∃ f : V ↪ ℕ, orderOK G f := by
  classical
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    cases subsingleton_or_nontrivial V with
    | inl small =>
      constructor
      · exact fun _ => ⟨⟨fun _ => 0, fun _ _ _ => Subsingleton.elim ..⟩, by simp [orderOK]⟩
      · rintro _ ⟨p⟩; exact (by decide : (0 : Fin 4) ≠ 1) (p.injective (Subsingleton.elim _ _))
    | inr many =>
      let := Fintype.ofFinite V
      have step (x : V) := @ih (Nat.card ↥({x}ᶜ : Set V)) (by
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (show x ∉ ({x}ᶜ : Set V) by simp))
        ↥({x}ᶜ : Set V) (deleted G x) inferInstance rfl
      constructor
      · intro free
        obtain ⟨x, y, twins⟩ := find_twins free
        obtain ⟨g, ok⟩ := (step x).mp ((remove_twin twins).mp free)
        let f (v : V) := if h : v = x then 0 else g ⟨v, h⟩ + 1
        have inj : Function.Injective f := by
          intro i j eq
          by_cases ix : i = x <;> by_cases jx : j = x <;> simp [f, ix, jx] at eq <;> grind
        refine ⟨⟨f, inj⟩, ?_⟩; intro v later; change (∃ z, f v < f z) at later
        by_cases vx : v = x
        · subst v; refine ⟨y, by simp [f, twins.1.symm], fun z hz zy => twins.2 z ?_ zy⟩
          exact fun eq => (lt_irrefl _ (eq ▸ hz))
        · obtain ⟨z, vz⟩ := later
          have zx : z ≠ x := by rintro rfl; simp [f] at vz
          obtain ⟨w, vw, hw⟩ := ok ⟨v, vx⟩ ⟨⟨z, zx⟩, by simpa [f, vx, zx] using vz⟩
          have wx : w.val ≠ x := w.property
          refine ⟨w.val, by simpa [f, vx, wx] using vw, fun u hu uw => ?_⟩
          have ux : u ≠ x := by intro eq; subst u; change f v < f x at hu; simp [f] at hu
          exact hw ⟨u, ux⟩ (by change f v < f u at hu; simpa [f, vx, ux] using hu)
            (fun eq => uw (congrArg Subtype.val eq))
      · rintro ⟨f, ok⟩
        obtain ⟨x, _, least⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
        have later {u} (ne : u ≠ x) : f x < f u :=
          (least u (Finset.mem_univ _)).lt_of_ne (f.injective.ne ne.symm)
        obtain ⟨z, zx⟩ := exists_ne x
        obtain ⟨y, xy, same⟩ := ok x ⟨z, later zx⟩
        have twins : G.AreTwins x y :=
          ⟨fun e => xy.ne (congrArg f e), fun u ux => same u (later ux)⟩
        apply (remove_twin twins).mpr; apply (step x).mpr
        refine ⟨(Function.Embedding.subtype _).trans f, ?_⟩
        intro v later'
        obtain ⟨t, ht⟩ := later'
        obtain ⟨w, vw, wlike⟩ := ok v.val ⟨t.val, ht⟩
        have wx : w ≠ x := fun e => (later v.property).not_gt (e ▸ vw)
        exact ⟨⟨w, wx⟩, vw, fun t ht ne => wlike t.val ht (fun eq => ne (Subtype.ext eq))⟩

/-- **Twin elimination ordering for cographs.** A finite simple graph has no induced
four-vertex path if and only if its vertices can be assigned distinct natural-number labels with the
following property. At every vertex except the last, there is a later vertex that agrees
with it on adjacency to every other later vertex. Deletion proceeds in increasing label order.

Source: M. Chudnovsky, A. Scott, P. Seymour and S. Spirkl, *Twisted cographs*,
[§1, p. 1](https://people.maths.ox.ac.uk/scott/Papers/antitwins.pdf#page=3), for construction
of non-null cographs by twin addition. The labels record that construction in reverse; the
empty graph is included here with the empty order. -/
public theorem p4_free_iff_twin_elimination_order [Finite V] : ¬pathGraph 4 ⊴ G ↔
    ∃ f : V ↪ ℕ, ∀ x, (∃ z, f x < f z) → ∃ y, f x < f y ∧
      ∀ z, f x < f z → z ≠ y → (G.Adj x z ↔ G.Adj y z) := elimination

end SimpleGraph
