/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitDirectedPathGraphsDefs
import CSLibExt.Bioinformatics.Phylogenetics.TreeBridge
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.GraphTheory.CrossingBipartitions

/-!
# Hamiltonian circuit on directed path graphs belongs to NP

The certificate gives a cyclic order of the graph vertices and a family of compatible tree cuts
on the path endpoints. Orienting a cut toward one shore prevents a directed path from leaving
that shore. Two paths are disjoint exactly when some edge separates their endpoint pairs.
One cut for each nonadjacent pair suffices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitDirectedPathGraphs

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open SimpleGraph
open MathlibExt.GraphTheory.CrossingBipartitionsWanted
open Cslib.Bioinformatics.Phylogenetics.NeighborJoining (side side_swap side_compat)
open Cslib.Bioinformatics.Phylogenetics.TreeBridge (reachable_deleteEdges_iff_dist_lt)

/-! ### Oriented cuts of a tree -/

private def shore {V : Type} (T : SimpleGraph V) (a b : V) : Set V :=
  {z | (T.deleteEdges {s(a, b)}).Reachable z b}

private theorem shore_flip {V : Type} {T : SimpleGraph V} (ht : T.IsTree) {a b z : V}
    (h : T.Adj a b) : z ∈ shore T b a ↔ z ∉ shore T a b := by
  change (T.deleteEdges {s(b, a)}).Reachable z a ↔
    ¬ (T.deleteEdges {s(a, b)}).Reachable z b
  have hb := reachable_deleteEdges_iff_dist_lt ht h.symm z
  rw [Sym2.eq_swap (a := b) (b := a)] at hb ⊢
  rw [reachable_deleteEdges_iff_dist_lt ht h z, hb]
  rcases ht.dist_eq_dist_add_one_of_adj z h with hz | hz <;> omega

private theorem shore_endpoints {V : Type} {T : SimpleGraph V} (ht : T.IsTree) {a b : V}
    (h : T.Adj a b) : a ∉ shore T a b ∧ b ∈ shore T a b :=
  ⟨(shore_flip ht h).mp (.refl _), .refl _⟩

private theorem shore_agree {V : Type} {T : SimpleGraph V} {a b x y : V}
    (h : (T.deleteEdges {s(a, b)}).Reachable x y) :
    x ∈ shore T a b ↔ y ∈ shore T a b :=
  ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩

private theorem shore_constant {V : Type} {T : SimpleGraph V} {a b x y z : V}
    (p : T.Walk x y) (hz : z ∈ p.support) (he : s(a, b) ∉ p.edges) :
    z ∈ shore T a b ↔ x ∈ shore T a b := by
  classical
  let q := p.toDeleteEdge s(a, b) he
  have hs : q.support = p.support := by
    rw [← q.support_mapLe_eq_support (T.deleteEdges_le {s(a, b)}), Walk.mapLe_toDeleteEdges_eq]
  exact shore_agree (q.reachable_of_mem_support (hs ▸ hz) q.start_mem_support)

-- A path using a dart starts and ends on its respective sides of that edge.
private theorem dart_shores {V : Type} {T : SimpleGraph V} (ht : T.IsTree)
    {x y : V} {p : T.Walk x y} (hp : p.IsPath) {d : T.Dart} (hd : d ∈ p.darts) :
    x ∉ shore T d.fst d.snd ∧ y ∈ shore T d.fst d.snd := by
  induction p with
  | nil => simp at hd
  | @cons u v w huv q ih =>
    rw [Walk.darts_cons, List.mem_cons] at hd
    have htrail := hp.isTrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at htrail
    rcases hd with rfl | hd
    · exact ⟨(shore_endpoints ht huv).1,
        (shore_constant q q.end_mem_support htrail.1).mpr (.refl _)⟩
    · have he : d.edge ≠ s(u, v) := fun eq =>
        htrail.1 (eq ▸ (List.mem_map_of_mem (f := Dart.edge) hd : d.edge ∈ q.edges))
      have ha : (T.deleteEdges {s(d.fst, d.snd)}).Adj u v :=
        deleteEdges_adj.mpr ⟨huv, fun h => he (Set.mem_singleton_iff.mp h).symm⟩
      have hq := ih ((Walk.cons_isPath_iff _ _).mp hp).1 hd
      exact ⟨fun hu => hq.1 ((shore_agree ha.reachable).mp hu), hq.2⟩

private theorem exists_dart_crossing {V : Type} {T : SimpleGraph V} {x y : V}
    (p : T.Walk x y) (S : Set V) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ d ∈ p.darts, d.fst ∈ S ∧ d.snd ∉ S := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons u v w h q ih =>
    by_cases hv : v ∈ S
    · obtain ⟨d, hd, ha, hb⟩ := ih hv hy
      exact ⟨d, List.mem_cons_of_mem _ hd, ha, hb⟩
    · exact ⟨⟨(u, v), h⟩, List.mem_cons_self, hx, hv⟩

private def separates {V : Type} (S : Set V) (a b c d : V) : Prop :=
  (a ∈ S ∧ b ∈ S ∧ c ∉ S ∧ d ∉ S) ∨ (a ∉ S ∧ b ∉ S ∧ c ∈ S ∧ d ∈ S)

private theorem separates_compl {V : Type} (S : Set V) (a b c d : V) :
    separates Sᶜ a b c d ↔ separates S a b c d := by
  simp only [separates, Set.mem_compl_iff, not_not]
  exact or_comm

private theorem shore_on_path {V : Type} {T : SimpleGraph V} (ht : T.IsTree)
    {a b x y : V} (p : T.Walk x y) (hp : p.IsPath) (h : T.Adj a b)
    (hs : x ∈ shore T a b ↔ y ∈ shore T a b) :
    ∀ z ∈ p.support, z ∈ shore T a b ↔ x ∈ shore T a b := by
  intro z hz
  refine shore_constant p hz ?_
  rw [Walk.edges_eq_map_darts]
  rintro hm
  obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
  have hh := dart_shores ht hp hd
  change s(d.fst, d.snd) = s(a, b) at he
  rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb] at hh
    exact hh.1 (hs.mpr hh.2)
  · rw [ha, hb, shore_flip ht h, shore_flip ht h, not_not] at hh
    exact hh.2 (hs.mp hh.1)

private theorem disjoint_paths_iff_cut {V : Type} {T : SimpleGraph V} (ht : T.IsTree)
    {x y z w : V} (p : T.Walk x y) (q : T.Walk z w) (hp : p.IsPath) (hq : q.IsPath) :
    (¬ ∃ v, v ∈ p.support ∧ v ∈ q.support) ↔
      ∃ a b, T.Adj a b ∧ separates (shore T a b) x y z w := by
  classical
  constructor
  · intro h
    obtain ⟨r, hr, _⟩ := ht.existsUnique_path x z
    obtain ⟨d, hd, ha, hb⟩ := exists_dart_crossing r {v | v ∈ p.support}
      p.start_mem_support (fun hz => h ⟨z, hz, q.start_mem_support⟩)
    have heP : d.edge ∉ p.edges := fun he => hb (p.snd_mem_support_of_mem_edges he)
    have heQ : d.edge ∉ q.edges := fun he => h ⟨d.fst, ha, q.fst_mem_support_of_mem_edges he⟩
    have ha' := (shore_constant p ha heP).not.mp (shore_endpoints ht d.adj).1
    have hx' := (shore_constant p p.end_mem_support heP).not.mpr ha'
    have hz' := (dart_shores ht hr hd).2
    exact ⟨d.fst, d.snd, d.adj, .inr
      ⟨ha', hx', hz', (shore_constant q q.end_mem_support heQ).mpr hz'⟩⟩
  · rintro ⟨a, b, hab, hsep⟩ ⟨v, hvp, hvq⟩
    have heqP : x ∈ shore T a b ↔ y ∈ shore T a b := by
      unfold separates at hsep
      tauto
    have heqQ : z ∈ shore T a b ↔ w ∈ shore T a b := by
      unfold separates at hsep
      tauto
    have hvP := shore_on_path ht p hp hab heqP v hvp
    have hvQ := shore_on_path ht q hq hab heqQ v hvq
    unfold separates at hsep
    tauto

private theorem same_shore {V : Type} {T : SimpleGraph V} (ht : T.IsTree)
    {a b x y : V} (hab : T.Adj a b) :
    (T.deleteEdges {s(a, b)}).Reachable x y ↔
      (x ∈ shore T a b ↔ y ∈ shore T a b) := by
  refine ⟨shore_agree, fun h => ?_⟩
  by_cases hx : x ∈ shore T a b
  · exact hx.trans (h.mp hx).symm
  · have xa := (shore_flip ht hab).mpr hx
    have ya := (shore_flip ht hab).mpr (fun hy => hx (h.mpr hy))
    rw [Sym2.eq_swap]
    exact xa.trans ya.symm

/-! ### Realizing cut families and bounding their size -/

private def cutSet {n : ℕ} (c : List ℕ × List ℕ) : Set (Fin n × Bool) :=
  {x | x.1.val ∈ if x.2 then c.2 else c.1}

private def CutsFit {n : ℕ} (G : SimpleGraph (Fin n)) (F : Set (Set (Fin n × Bool))) : Prop :=
  (crossingBipartitions (Fin n × Bool)).CrossingFree F ∧
  (∀ S ∈ F, S.Nonempty ∧ Sᶜ.Nonempty) ∧
  (∀ S ∈ F, ∀ v : Fin n, (v, false) ∈ S → (v, true) ∈ S) ∧
  ∀ u v : Fin n, u ≠ v →
    (¬ G.Adj u v ↔ ∃ S ∈ F, separates S (u, false) (u, true) (v, false) (v, true))

private theorem realize_cuts {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    {F : Set (Set (Fin n × Bool))} (hf : CutsFit G F) : IsDirectedPathGraph G := by
  classical
  let r : Fin n × Bool := (⟨0, hn⟩, false)
  obtain ⟨W, inst, T, φ, ht, he, _⟩ :=
    (crossingFree_iff_structural_tree r F hf.2.1).mp hf.1
  change Set.BijOn (fun e : Sym2 W =>
    {x | ¬ (T.deleteEdges {e}).Reachable (φ r) (φ x)}) T.edgeSet (awayShore r '' F) at he
  have pull {a b : W} (hab : T.Adj a b) : ∃ S ∈ F,
      φ ⁻¹' shore T a b = S ∨ φ ⁻¹' shore T b a = S := by
    have hab' : s(a, b) ∈ T.edgeSet := hab
    obtain ⟨S, hs, eq⟩ := he.mapsTo hab'
    have eq' : awayShore r S = awayShore r (φ ⁻¹' shore T a b) := by
      rw [eq]
      ext x
      change (¬ (T.deleteEdges {s(a, b)}).Reachable (φ r) (φ x)) ↔ _
      rw [same_shore ht hab]
      by_cases hr : φ r ∈ shore T a b <;> simp [awayShore, hr]
    have flip : φ ⁻¹' shore T b a = (φ ⁻¹' shore T a b)ᶜ := by
      ext x
      exact shore_flip ht hab
    refine ⟨S, hs, ?_⟩
    rw [flip]
    by_cases hS : r ∈ S <;> by_cases hr : φ r ∈ shore T a b
    · left
      have e : Sᶜ = (φ ⁻¹' shore T a b)ᶜ := by simpa [awayShore, hS, hr] using eq'
      simpa only [compl_compl] using congrArg (fun A : Set (Fin n × Bool) => Aᶜ) e.symm
    · right
      have e : Sᶜ = φ ⁻¹' shore T a b := by simpa [awayShore, hS, hr] using eq'
      simpa only [compl_compl] using congrArg (fun A : Set (Fin n × Bool) => Aᶜ) e.symm
    · right
      simpa [awayShore, hS, hr] using eq'.symm
    · left
      simpa [awayShore, hS, hr] using eq'.symm
  have orient (e : T.edgeSet) : ∃ a b : W, e.val = s(a, b) ∧ T.Adj a b ∧
      (φ ⁻¹' shore T a b) ∈ F := by
    obtain ⟨e, he⟩ := e
    obtain ⟨a, b⟩ := e
    have hab : T.Adj a b := he
    obtain ⟨S, hS, h | h⟩ := pull hab
    · exact ⟨a, b, rfl, hab, h ▸ hS⟩
    · exact ⟨b, a, Sym2.eq_swap, hab.symm, h ▸ hS⟩
  choose src dst hEdge hAdj hCut using orient
  let D (a b : W) : Prop := ∃ e, src e = a ∧ dst e = b
  have dAdj (a b : W) : D a b → T.Adj a b := by
    rintro ⟨e, rfl, rfl⟩
    exact hAdj e
  have dOne (a b : W) (h : T.Adj a b) : (D a b ∧ ¬ D b a) ∨ (D b a ∧ ¬ D a b) := by
    have impossible : ¬ (D a b ∧ D b a) := by
      rintro ⟨⟨e, hae, hbe⟩, ⟨f, haf, hbf⟩⟩
      have hef : e = f := Subtype.ext (by rw [hEdge e, hEdge f, hae, hbe, haf, hbf, Sym2.eq_swap])
      exact h.ne (hae.symm.trans (hef ▸ haf))
    let e : T.edgeSet := ⟨s(a, b), h⟩
    rcases Sym2.eq_iff.mp (hEdge e).symm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact .inl ⟨⟨e, ha, hb⟩, fun hd => impossible ⟨⟨e, ha, hb⟩, hd⟩⟩
    · exact .inr ⟨⟨e, ha, hb⟩, fun hd => impossible ⟨hd, ⟨e, ha, hb⟩⟩⟩
  let a (v : Fin n) := φ (v, false)
  let b (v : Fin n) := φ (v, true)
  choose p hp _ using fun v : Fin n => ht.existsUnique_path (a v) (b v)
  have directed (v : Fin n) (d) (hd : d ∈ (p v).darts) : D d.fst d.snd := by
    rcases dOne d.fst d.snd d.adj with h | ⟨⟨e, h₁, h₂⟩, _⟩
    · exact h.1
    · have hc := hCut e
      rw [h₁, h₂] at hc
      have hsh := dart_shores ht (hp v) hd
      have hbad := hf.2.2.1 _ hc v ((shore_flip ht d.adj).mpr hsh.1)
      exact False.elim ((shore_flip ht d.adj).mp hbad hsh.2)
  have intersect (u v : Fin n) (huv : u ≠ v) :
      G.Adj u v ↔ ∃ x, x ∈ (p u).support ∧ x ∈ (p v).support := by
    rw [← not_iff_not, hf.2.2.2 u v huv, disjoint_paths_iff_cut ht _ _ (hp u) (hp v)]
    constructor
    · rintro ⟨S, hS, hsep⟩
      obtain ⟨e, he', heq⟩ := he.surjOn ⟨S, hS, rfl⟩
      obtain ⟨x, y⟩ := e
      have hxy : T.Adj x y := he'
      have heq' : awayShore r (φ ⁻¹' shore T x y) = awayShore r S := by
        rw [← heq]
        ext t
        change _ ↔ ¬ (T.deleteEdges {s(x, y)}).Reachable (φ r) (φ t)
        rw [same_shore ht hxy]
        by_cases hr : φ r ∈ shore T x y <;> simp [awayShore, hr]
      have norm (R : Set (Fin n × Bool)) :
          separates (awayShore r R) (u, false) (u, true) (v, false) (v, true) ↔
            separates R (u, false) (u, true) (v, false) (v, true) := by
        by_cases h : r ∈ R <;> simp [awayShore, h, separates_compl]
      have hs := (norm (φ ⁻¹' shore T x y)).mp (heq'.symm ▸ (norm S).mpr hsep)
      exact ⟨x, y, hxy, hs⟩
    · rintro ⟨x, y, hxy, hsep⟩
      obtain ⟨S, hS, h | h⟩ := pull hxy
      · exact ⟨S, hS, h ▸ hsep⟩
      · have hcompl : φ ⁻¹' shore T y x = (φ ⁻¹' shore T x y)ᶜ := by
          ext t
          exact shore_flip ht hxy
        exact ⟨S, hS, h ▸ hcompl.symm ▸ (separates_compl _ _ _ _ _).mpr hsep⟩
  let instFintypeW : Fintype W := Fintype.ofFinite W
  let g := Iso.map (Fintype.equivFin W) T
  let f : T →g _ := g.toHom
  refine ⟨_, _, fun x y => D (g.symm x) (g.symm y), g.isTree_iff.mp ht, ?_,
    fun v => ((p v).map f).support.toFinset, ?_, ?_⟩
  · exact ⟨fun x y h => g.symm.map_rel_iff.mp (dAdj _ _ h),
      fun x y h => dOne _ _ (g.symm.map_rel_iff.mpr h)⟩
  · intro v
    refine ⟨_, _, (p v).map f, (hp v).map g.injective, ?_, rfl⟩
    intro d hd
    rw [Walk.darts_map] at hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    simpa [f] using directed v d' hd'
  · intro u v huv
    rw [intersect u v huv]
    simp only [Finset.Nonempty, Finset.mem_inter, List.mem_toFinset, Walk.support_map, List.mem_map]
    constructor
    · rintro ⟨x, hx, hy⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, x, hy, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, hyx⟩
      have hyx' : y = x := g.injective hyx
      subst y
      exact ⟨x, hx, hy⟩

private def cutFamily {n : ℕ} (cs : List (List ℕ × List ℕ)) : Set (Set (Fin n × Bool)) :=
  {S | ∃ c ∈ cs, cutSet c = S}

private theorem small_cuts {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDirectedPathGraph G) :
    ∃ cs : List (List ℕ × List ℕ), CutsFit G (cutFamily cs) ∧ cs.length ≤ n * n ∧
      ∀ c ∈ cs, c.1.length ≤ n ∧ c.2.length ≤ n ∧
        (∀ v ∈ c.1, v < n) ∧ ∀ v ∈ c.2, v < n := by
  classical
  obtain ⟨m, T, D, ht, hD, P, hp, hG⟩ := h
  choose a b p hp hd hs using hp
  let φ (t : Fin n × Bool) := if t.2 then b t.1 else a t.1
  let I := {q : Fin n × Fin n // q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2}
  have pick (q : I) : ∃ x y, D x y ∧
      separates (shore T x y) (a q.val.1) (b q.val.1) (a q.val.2) (b q.val.2) := by
    have hn : ¬ ∃ v, v ∈ (p q.val.1).support ∧ v ∈ (p q.val.2).support := by
      rintro ⟨v, hu, hv⟩
      apply q.property.2 ((hG _ _ q.property.1).mpr ⟨v, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩)
      · rw [← hs q.val.1]; exact List.mem_toFinset.mpr hu
      · rw [← hs q.val.2]; exact List.mem_toFinset.mpr hv
    obtain ⟨x, y, hxy, hsep⟩ :=
      (disjoint_paths_iff_cut ht _ _ (hp _) (hp _)).mp hn
    rcases hD.2 _ _ hxy with h | h
    · exact ⟨x, y, h.1, hsep⟩
    · have flip : shore T y x = (shore T x y)ᶜ := by
        ext v
        exact shore_flip ht hxy
      exact ⟨y, x, h.1, flip ▸ (separates_compl _ _ _ _ _).mpr hsep⟩
  choose x y hxy hsep using pick
  let sh (q : I) (t : Bool) :=
    (List.finRange n).filter fun v => decide (φ (v, t) ∈ shore T (x q) (y q))
  let row (q : I) : List ℕ × List ℕ := ((sh q false).map Fin.val, (sh q true).map Fin.val)
  let cs := (Finset.univ : Finset I).toList.map row
  have eqRow (q : I) : cutSet (row q) = φ ⁻¹' shore T (x q) (y q) := by
    ext ⟨v, t⟩
    have mem (t : Bool) :
        v.val ∈ (sh q t).map Fin.val ↔ φ (v, t) ∈ shore T (x q) (y q) := by
      rw [List.mem_map]
      constructor
      · rintro ⟨w, hw, h⟩
        have h' := (List.mem_filter.mp hw).2
        exact Fin.ext h ▸ of_decide_eq_true h'
      · intro h
        exact ⟨v, List.mem_filter.mpr ⟨by simp, decide_eq_true h⟩, rfl⟩
    cases t
    · exact mem false
    · exact mem true
  have memRow (q : I) : cutSet (row q) ∈ cutFamily (n := n) cs :=
    ⟨row q, List.mem_map_of_mem (by simp), rfl⟩
  have reachSet (a b : Fin m) : (side T φ b a : Set (Fin n × Bool)) = φ ⁻¹' shore T a b := by
    ext t
    simp [side, shore, Sym2.eq_swap]
  refine ⟨cs, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro S hS R hR cross
    obtain ⟨c, hc, rfl⟩ := hS
    obtain ⟨d, hd', rfl⟩ := hR
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd'
    have hc' := ((crossingBipartitions _).crosses_iff _ _).mp cross
    rw [eqRow, eqRow, ← reachSet, ← reachSet] at hc'
    rcases hc' with ⟨⟨s, hs₁, hs₂⟩, ⟨t, ht₁, ht₂⟩, ⟨u, hu₁, hu₂⟩, ⟨v, _, hv⟩⟩
    change ¬ (v ∈ side T φ (y i) (x i) ∨ v ∈ side T φ (y j) (x j)) at hv
    have ei := hD.1 _ _ (hxy i)
    have ej := hD.1 _ _ (hxy j)
    have h := side_compat (ι := φ) ht ei.symm ej.symm
    rw [side_swap ht ei.symm, side_swap ht ej.symm] at h
    simp only [Finset.mem_coe] at hs₁ hs₂ ht₁ ht₂ hu₁ hu₂
    rcases h with h | h | h | h
    · exact hv (.inr (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hv' => hv (.inl hv')⟩)))
    · exact (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₂⟩))).2 hu₁
    · exact ht₂ (h ht₁)
    · exact (Finset.mem_sdiff.mp (h hs₁)).2 hs₂
  · rintro S ⟨c, hc, rfl⟩
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
    rw [eqRow]
    have sep := hsep q
    unfold separates at sep
    rcases sep with h | h
    · exact ⟨⟨(q.val.1, false), h.1⟩, ⟨(q.val.2, false), h.2.2.1⟩⟩
    · exact ⟨⟨(q.val.2, false), h.2.2.1⟩, ⟨(q.val.1, false), h.1⟩⟩
  · rintro S ⟨c, hc, rfl⟩ v
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
    rw [eqRow]
    change a v ∈ shore T (x q) (y q) → b v ∈ shore T (x q) (y q)
    intro ha
    by_contra hb
    obtain ⟨d, hm, hs', ht'⟩ := exists_dart_crossing (p v) (shore T (x q) (y q)) ha hb
    have e : s(d.fst, d.snd) = s(x q, y q) := by
      by_contra hne
      have e' : (T.deleteEdges {s(x q, y q)}).Adj d.fst d.snd :=
        deleteEdges_adj.mpr ⟨d.adj, fun hh => hne (Set.mem_singleton_iff.mp hh)⟩
      exact ht' ((shore_agree e'.reachable).mp hs')
    rcases Sym2.eq_iff.mp e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact (shore_endpoints ht (hD.1 _ _ (hxy q))).1 (e₁ ▸ hs')
    · have hrev := hd v d hm
      rw [e₁, e₂] at hrev
      rcases hD.2 _ _ (hD.1 _ _ (hxy q)) with h | h
      · exact h.2 hrev
      · exact h.2 (hxy q)
  · intro u v huv
    refine ⟨fun hn => ?_, ?_⟩
    · let q : I := ⟨(u, v), huv, hn⟩
      exact ⟨_, memRow q, (eqRow q).symm ▸ hsep q⟩
    · rintro ⟨S, ⟨c, hc, rfl⟩, hsep'⟩ hadj
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
      rw [eqRow] at hsep'
      have hdis := (disjoint_paths_iff_cut ht _ _ (hp u) (hp v)).mpr
        ⟨x q, y q, hD.1 _ _ (hxy q), hsep'⟩
      obtain ⟨z, hz⟩ := (hG u v huv).mp hadj
      obtain ⟨hu, hv⟩ := Finset.mem_inter.mp hz
      rw [← hs u, List.mem_toFinset] at hu
      rw [← hs v, List.mem_toFinset] at hv
      exact hdis ⟨z, hu, hv⟩
  · have hcard := Fintype.card_le_of_injective (f := Subtype.val (p := fun q : Fin n × Fin n =>
      q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2)) Subtype.val_injective
    simpa [cs, Fintype.card_prod] using hcard
  · intro c hc
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
    have len (t : Bool) : (sh q t).length ≤ n := by
      simpa [sh] using List.length_filter_le
        (p := fun v => decide (φ (v, t) ∈ shore T (x q) (y q))) (List.finRange n)
    have bound (t : Bool) : ∀ v ∈ (sh q t).map Fin.val, v < n := by
      intro v hv
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hv
      exact f.isLt
    exact ⟨by simpa [row] using len false, by simpa [row] using len true, bound false, bound true⟩

/-! ### Polynomial-time checks on framed fields -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

private abbrev Witness := List ℕ × List (List ℕ × List ℕ)

-- Each expression comes with its polynomial bound and its meaning on successful decodings.
private structure Field (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) where
  run : Bits → Bits
  poly : IsPolyTime run
  decode : ∀ {s a}, bitDecode s = some a → bitDecode (run s) = some (f a)

private structure Test (α : Type) [BitstringEncoding α] (P : α → Prop) where
  run : Bits → Bool
  poly : IsPolyTime run
  correct : ∀ {s a}, bitDecode s = some a → (run s = true ↔ P a)

private def Field.input {α : Type} [BitstringEncoding α] : Field α α id :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, id⟩

private def Field.fixed {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (b : β) : Field α β (fun _ => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode b⟩

private def Field.left {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (F : Field α (β × γ) f) :
    Field α β (fun a => (f a).1) :=
  ⟨firstFrame ∘ F.run, F.poly.comp polyFirstFrame,
    fun h => (decode_pair_fields (F.decode h)).1⟩

private def Field.right {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (F : Field α (β × γ) f) :
    Field α γ (fun a => (f a).2) :=
  ⟨afterFrame ∘ F.run, F.poly.comp polyAfterFrame,
    fun h => (decode_pair_fields (F.decode h)).2⟩

private def Test.and {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (p : Test α P) (q : Test α Q) : Test α (fun a => P a ∧ Q a) :=
  ⟨fun s => p.run s && q.run s, combine Bool.and p.poly q.poly,
    fun h => by simp only [Bool.and_eq_true, p.correct h, q.correct h]⟩

private def Test.not {α : Type} [BitstringEncoding α] {P : α → Prop}
    (p : Test α P) : Test α (fun a => ¬ P a) :=
  ⟨fun s => !p.run s, polyNotB p.poly, fun h => by rw [Bool.not_eq_true', ← Bool.not_eq_true,
    p.correct h]⟩

private def Test.or {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (p : Test α P) (q : Test α Q) : Test α (fun a => P a ∨ Q a) :=
  ⟨fun s => p.run s || q.run s, combine Bool.or p.poly q.poly,
    fun h => by simp only [Bool.or_eq_true, p.correct h, q.correct h]⟩

private def Test.imp {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (p : Test α P) (q : Test α Q) : Test α (fun a => P a → Q a) := by
  classical
  let t := p.not.or q
  exact ⟨t.run, t.poly, fun h => (t.correct h).trans (by tauto)⟩

private def Test.iff {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (p : Test α P) (q : Test α Q) : Test α (fun a => P a ↔ Q a) := by
  let t := (p.imp q).and (q.imp p)
  exact ⟨t.run, t.poly, fun h => (t.correct h).trans (by tauto)⟩

private def Field.eqNat {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (F : Field α ℕ f) (G : Field α ℕ g) : Test α (fun a => f a = g a) :=
  ⟨fun s => decide (decodeNat (F.run s) = decodeNat (G.run s)), polyNatEq F.poly G.poly,
    fun h => by simp [Option.some.inj (F.decode h), Option.some.inj (G.decode h)]⟩

private def Field.ltNat {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (F : Field α ℕ f) (G : Field α ℕ g) : Test α (fun a => f a < g a) :=
  ⟨fun s => decide (decodeNat (F.run s) < decodeNat (G.run s)), polyNatLt F.poly G.poly,
    fun h => by simp [Option.some.inj (F.decode h), Option.some.inj (G.decode h)]⟩

private def Field.count {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → ℕ} {l : α → List β} (F : Field α ℕ f) (L : Field α (List β) l) :
    Test α (fun a => f a = (l a).length) :=
  ⟨fun s => frameCountEq (F.run s) (L.run s), polyFrameCountEq F.poly L.poly,
    fun h => by rw [frameCountEq_decode (L.decode h), Option.some.inj (F.decode h),
      decide_eq_true_eq, eq_comm]⟩

private def Field.on {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (F : Field α β f) {P : β → Prop} (t : Test β P) :
    Test α (fun a => P (f a)) :=
  ⟨t.run ∘ F.run, F.poly.comp t.poly, fun h => t.correct (F.decode h)⟩

private def Test.congr {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (t : Test α P) (h : ∀ a, P a ↔ Q a) : Test α Q :=
  ⟨t.run, t.poly, fun hs => (t.correct hs).trans (h _)⟩

private theorem decode_packed {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {s t : Bits} {a : α} {b : β} (h : bitDecode s = some a) (k : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  simp [bitDecode_prod_eq, h, k]

private def Field.all {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {P : α × β → Prop} (L : Field α (List β) l) (t : Test (α × β) P) :
    Test α (fun a => ∀ b ∈ l a, P (a, b)) := by
  classical
  let test (c b : Bits) := t.run (delimit c ++ b)
  have poly : IsPolyTime (fun s => test (firstFrame s) (afterFrame s)) := by
    have h := polyPack polyFirstFrame polyAfterFrame
    exact h.comp t.poly
  refine ⟨fun s => allF test s (L.run s), polyAllF poly ((Field.input (α := Bits)).poly) L.poly, ?_⟩
  intro s a h
  rw [allF_decode (Q := fun b => decide (P (a, b))) (L.decode h)]
  · simp
  · intro raw b hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact t.correct (decode_packed h hb)

private def Field.pair {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : α → γ}
    (F : Field α β f) (G : Field α γ g) : Field α (β × γ) (fun a => (f a, g a)) :=
  ⟨fun s => delimit (F.run s) ++ G.run s, polyPack F.poly G.poly,
    fun h => decode_packed (F.decode h) (G.decode h)⟩

private def Field.any {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {P : α × β → Prop} (L : Field α (List β) l) (t : Test (α × β) P) :
    Test α (fun a => ∃ b ∈ l a, P (a, b)) := by
  classical
  let k := (Field.input (α := α × β)).left.pair (Field.input (α := α × β)).right
  refine ⟨fun s => anyF (fun c b => t.run (delimit c ++ b)) s (L.run s),
    polyAnyF (k.poly.comp t.poly) ((Field.input (α := Bits)).poly) L.poly, ?_⟩
  intro s a h
  rw [anyF_decode (Q := fun b => decide (P (a, b))) (L.decode h)]
  · simp
  · intro raw b hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact t.correct (decode_packed h hb)

private def Field.tail {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} (L : Field α (List β) l) :
    Field α (List β) (fun a => (l a).tail) := by
  refine ⟨afterFrame ∘ L.run, L.poly.comp polyAfterFrame, ?_⟩
  intro s a hd
  have h := L.decode hd
  by_cases e : L.run s = []
  · rw [e] at h
    have ea : l a = [] := (Option.some.inj h).symm
    change bitDecode (afterFrame (L.run s)) = some (l a).tail
    rw [e, afterFrame_nil, ea]
    rfl
  · cases hu : undelimit (L.run s) with
    | none =>
      rw [decode_list_none_of_undelimit_none e hu] at h
      contradiction
    | some q =>
      obtain ⟨p, r⟩ := q
      have eq := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      rw [eq, decode_list_delimit] at h
      obtain ⟨b, hb, ht⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bs, hbs, he⟩ := Option.map_eq_some_iff.mp ht
      simp [Function.comp_apply, eq, he.symm, hbs]

private def Field.headNat {α : Type} [BitstringEncoding α] {l : α → List ℕ}
    (L : Field α (List ℕ) l) : Field α ℕ (fun a => (l a).headD 0) := by
  refine ⟨firstFrame ∘ L.run, L.poly.comp polyFirstFrame, ?_⟩
  intro s a hd
  have h := L.decode hd
  by_cases e : L.run s = []
  · rw [e] at h
    have ea : l a = [] := (Option.some.inj h).symm
    simp only [Function.comp_apply, e, firstFrame_nil, ea, List.headD_nil]
    rfl
  · cases hu : undelimit (L.run s) with
    | none =>
      rw [decode_list_none_of_undelimit_none e hu] at h
      contradiction
    | some q =>
      obtain ⟨p, r⟩ := q
      have eq := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      rw [eq, decode_list_delimit] at h
      obtain ⟨b, hb, ht⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bs, hbs, he⟩ := Option.map_eq_some_iff.mp ht
      simp [Function.comp_apply, eq, he.symm, hb]

private def Field.empty {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} (L : Field α (List β) l) : Test α (fun a => l a = []) :=
  (Field.count (Field.fixed 0) L).congr (fun _ =>
    ⟨fun h => List.length_eq_zero_iff.mp h.symm, fun h => by rw [h]; rfl⟩)

private def EveryStep {β : Type} (P : β → List β → Prop) : List β → Prop
  | [] => True
  | x :: xs => P x xs ∧ EveryStep P xs

private def Test.steps {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : α × (β × List β) → Prop} (t : Test (α × (β × List β)) P) :
    Test (α × List β) (fun a => EveryStep (fun b bs => P (a.1, b, bs)) a.2) := by
  classical
  let step (s : Bits) :=
    if t.run s then delimit (firstFrame s) ++ afterFrame (afterFrame s) else s
  have idPoly := (Field.input (α := Bits)).poly
  have poly : IsPolyTime step := polyIte t.poly (polyPack polyFirstFrame
    (polyAfterFrame.comp polyAfterFrame)) idPoly
  have bound (s : Bits) : (bitEncode (step s)).length ≤ (bitEncode s).length + 3 := by
    simp only [step, length_bitEncode_bits]
    split
    · have h₁ := length_frames s
      have h₂ := length_afterFrame_le (afterFrame s)
      simp only [List.length_append, length_delimit]
      omega
    · omega
  let run (s : Bits) := (afterFrame (step^[(bitEncode s).length + 1] s)).isEmpty
  refine ⟨run, ((poly.iterate 3 bound).comp polyAfterFrame).comp polyIsEmpty, ?_⟩
  intro s ab h
  obtain ⟨a, bs⟩ := ab
  obtain ⟨c, w, rfl, hc, hw⟩ := decoded_pair_parts h
  have enough : bs.length ≤ (bitEncode (delimit c ++ w)).length + 1 := by
    have := decoded_list_length_le hw
    simp only [length_bitEncode_bits, List.length_append]
    omega
  change (afterFrame (step^[_] _)).isEmpty = true ↔ _
  clear h
  generalize (bitEncode (delimit c ++ w)).length + 1 = fuel at enough ⊢
  induction fuel generalizing bs w with
  | zero =>
    have e : bs = [] := List.length_eq_zero_iff.mp (by omega)
    subst bs
    have ew : w = [] := by
      change (undelimitBlocks w).bind (List.mapM bitDecode) = some ([] : List β) at hw
      obtain ⟨blocks, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
      have eq : blocks = [] := List.length_eq_zero_iff.mp
        ((length_eq_of_mapM_eq_some _ hm).symm.trans List.length_nil)
      rw [blocks_decode_sound hb, eq]
      rfl
    rw [ew, Function.iterate_zero_apply, afterFrame_delimit]
    simp [EveryStep]
  | succ fuel ih =>
    by_cases ew : w = []
    · subst w
      have eb : bs = [] := (Option.some.inj hw).symm
      subst bs
      have fixed : step (delimit c ++ []) = delimit c ++ [] := by
        simp only [step, firstFrame_delimit, afterFrame_delimit, afterFrame_nil, ite_self]
      rw [Function.iterate_fixed fixed, afterFrame_delimit]
      simp [EveryStep]
    · cases hu : undelimit w with
      | none =>
        rw [decode_list_none_of_undelimit_none ew hu] at hw
        contradiction
      | some pr =>
        obtain ⟨p, r⟩ := pr
        have eq := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        subst w
        rw [decode_list_delimit] at hw
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp hw
        obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
        have test := t.correct (decode_packed hc (decode_packed hb hy))
        by_cases pass : t.run (delimit c ++ (delimit p ++ r)) = true
        · have go : step (delimit c ++ (delimit p ++ r)) = delimit c ++ r := by
            simp [step, pass]
          rw [Function.iterate_succ_apply, go, ih ys r hy (by simpa using enough)]
          simp [EveryStep, test.mp pass]
        · have fixed : step (delimit c ++ (delimit p ++ r)) =
              delimit c ++ (delimit p ++ r) := by simp [step, pass]
          have nev := fun hp => pass (test.mpr hp)
          have he : delimit p ++ r ≠ [] := by
            intro eq
            have := congrArg List.length eq
            simp [length_delimit] at this
          rw [Function.iterate_fixed fixed, afterFrame_delimit]
          simp only [List.isEmpty_iff, EveryStep]
          exact ⟨fun hc => (he hc).elim, fun hc => (nev hc.1).elim⟩

private def Field.allOn {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {l : α → List γ} {P : β × γ → Prop}
    (F : Field α β f) (L : Field α (List γ) l) (t : Test (β × γ) P) :
    Test α (fun a => ∀ x ∈ l a, P (f a, x)) :=
  (F.pair L).on ((Field.input (α := β × List γ)).right.all
    ((Field.input (α := (β × List γ) × γ)).left.left.pair
      (Field.input (α := (β × List γ) × γ)).right |>.on t))

private def Field.anyOn {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {l : α → List γ} {P : β × γ → Prop}
    (F : Field α β f) (L : Field α (List γ) l) (t : Test (β × γ) P) :
    Test α (fun a => ∃ x ∈ l a, P (f a, x)) :=
  (F.pair L).on ((Field.input (α := β × List γ)).right.any
    ((Field.input (α := (β × List γ) × γ)).left.left.pair
      (Field.input (α := (β × List γ) × γ)).right |>.on t))

private def Field.memNat {α : Type} [BitstringEncoding α] {f : α → ℕ} {l : α → List ℕ}
    (F : Field α ℕ f) (L : Field α (List ℕ) l) : Test α (fun a => f a ∈ l a) :=
  (F.anyOn L ((Field.input (α := ℕ × ℕ)).left.eqNat Field.input.right)).congr (by simp)

private def Field.memEdge {α : Type} [BitstringEncoding α] {f g : α → ℕ} {l : α → List (ℕ × ℕ)}
    (F : Field α ℕ f) (G : Field α ℕ g) (L : Field α (List (ℕ × ℕ)) l) :
    Test α (fun a => (f a, g a) ∈ l a) :=
  let p := Field.input (α := (ℕ × ℕ) × (ℕ × ℕ))
  ((F.pair G).anyOn L ((p.left.left.eqNat p.right.left).and
    (p.left.right.eqNat p.right.right))).congr (fun _ => by
      simp)

/-! ### Checking the input graph and the cyclic order -/

private theorem everyStep_nodup {β : Type} (l : List β) :
    EveryStep (fun b bs => b ∉ bs) l ↔ l.Nodup := by
  induction l with
  | nil => simp [EveryStep]
  | cons x xs ih => simp [EveryStep, List.nodup_cons, ih]

private def natNodup : Test (List ℕ) List.Nodup := by
  let p := Field.input (α := ℕ × (ℕ × List ℕ))
  let t := (p.right.left.memNat p.right.right).not
  exact ((Field.fixed (0 : ℕ)).pair (Field.input (α := List ℕ))).on t.steps |>.congr
    everyStep_nodup

private def edgeNodup : Test (List (ℕ × ℕ)) List.Nodup := by
  let p := Field.input (α := ℕ × ((ℕ × ℕ) × List (ℕ × ℕ)))
  let t := (p.right.left.left.memEdge p.right.left.right p.right.right).not
  exact ((Field.fixed (0 : ℕ)).pair (Field.input (α := List (ℕ × ℕ)))).on t.steps |>.congr
    everyStep_nodup

private def inputOK :
    Test HamiltonianCycleUndirectedInstance
      (fun i => 3 ≤ i.1 ∧ HamiltonianCycleUndirected.WellFormed i) := by
  let i := Field.input (α := HamiltonianCycleUndirectedInstance)
  let p := Field.input (α := HamiltonianCycleUndirectedInstance × (ℕ × ℕ))
  let u := p.right.left
  let v := p.right.right
  let proper := (u.ltNat p.left.left).and ((v.ltNat p.left.left).and
    ((u.eqNat v).not.and (v.memEdge u p.left.right).not))
  refine (((Field.fixed 2).ltNat i.left).and
    ((i.right.on edgeNodup).and (i.allOn i.right proper))).congr ?_
  intro i
  simp only [HamiltonianCycleUndirected.WellFormed, id_eq]
  constructor
  · rintro ⟨hn, hd, he⟩
    exact ⟨hn, by omega, hd, he⟩
  · rintro ⟨hn, _, hd, he⟩
    exact ⟨hn, hd, he⟩

private def listedGraph (edges : List (ℕ × ℕ)) : SimpleGraph ℕ :=
  fromRel fun u v => (u, v) ∈ edges

private def Field.linked {α : Type} [BitstringEncoding α] {a b : α → ℕ} {E : α → List (ℕ × ℕ)}
    (A : Field α ℕ a) (B : Field α ℕ b) (L : Field α (List (ℕ × ℕ)) E) :
    Test α (fun t => (listedGraph (E t)).Adj (a t) (b t)) :=
  (A.eqNat B).not.and ((A.memEdge B L).or (B.memEdge A L))

private theorem linked_adj (i : HamiltonianCycleUndirectedInstance) (a b : Fin i.1) :
    (listedGraph i.2).Adj a.val b.val ↔ (Graph i).Adj a b := by
  simp [listedGraph, Graph, Cslib.Complexity.Karp.edgeGraph, Fin.ext_iff]

private def CycleFits (i : HamiltonianCycleUndirectedInstance) (l : List ℕ) : Prop :=
  i.1 = l.tail.length ∧ l.tail.Nodup ∧ (∀ v ∈ l, v < i.1) ∧
  EveryStep (fun u us => (us = [] → u = l.headD 0) ∧
    (us ≠ [] → (listedGraph i.2).Adj u (us.headD 0))) l

private def testCycle : Test (HamiltonianCycleUndirectedInstance × List ℕ)
    (fun a => CycleFits a.1 a.2) := by
  let p := Field.input (α := HamiltonianCycleUndirectedInstance × List ℕ)
  let t := Field.input (α := (List (ℕ × ℕ) × ℕ) × (ℕ × List ℕ))
  let first := t.left.right
  let u := t.right.left
  let us := t.right.right
  let next := (us.empty.imp (u.eqNat first)).and
    (us.empty.not.imp (u.linked us.headNat t.left.left))
  exact (p.left.left.count p.right.tail).and ((p.right.tail.on natNodup).and
    ((p.left.left.allOn p.right
      ((Field.input (α := ℕ × ℕ)).right.ltNat
        (Field.input (α := ℕ × ℕ)).left)).and
      (((p.left.right.pair p.right.headNat).pair p.right).on next.steps)))

private theorem cycle_steps (E : List (ℕ × ℕ)) (a : ℕ) (l : List ℕ) :
    EveryStep (fun u us => (us = [] → u = a) ∧ (us ≠ [] → (listedGraph E).Adj u (us.headD 0))) l ↔
      l.IsChain ((listedGraph E).Adj) ∧ ∀ v, l.getLast? = some v → v = a := by
  induction l with
  | nil => simp [EveryStep]
  | cons x xs ih =>
    cases xs with
    | nil => simp [EveryStep]
    | cons y ys =>
      simp only [EveryStep, List.cons_ne_nil, false_implies, true_and,
        List.headD_cons, List.isChain_cons_cons, List.getLast?_cons_cons] at ih ⊢
      tauto

private theorem cycle_sound {i : HamiltonianCycleUndirectedInstance} (hn : 3 ≤ i.1)
    {l : List ℕ} (h : CycleFits i l) :
    (Graph i).IsHamiltonian ∧ ∀ v : Fin i.1, v.val ∈ l.tail := by
  classical
  obtain ⟨hcount, hdup, hbound, hsteps⟩ := h
  have hall (v : Fin i.1) : v.val ∈ l.tail := by
    have sub : l.tail.Subperm (List.range i.1) :=
      hdup.subperm (fun u hu => List.mem_range.mpr (hbound u (List.mem_of_mem_tail hu)))
    exact (sub.perm_of_length_le (by simp [hcount])).mem_iff.mpr (List.mem_range.mpr v.isLt)
  refine ⟨?_, hall⟩
  let a : List (Fin i.1) := l.pmap (fun u hu => ⟨u, hu⟩) hbound
  have ha : a.map Fin.val = l := by simp [a, List.map_pmap]
  have htail : a.tail.map Fin.val = l.tail := by rw [List.map_tail, ha]
  have hlen : a.tail.length = i.1 := by
    rw [← List.length_map (f := Fin.val), htail, ← hcount]
  have hne : a ≠ [] := by rintro h; simp [h] at hlen; omega
  obtain ⟨hc, he⟩ := (cycle_steps i.2 (l.headD 0) l).mp hsteps
  apply IsHamiltonian.of_cyclic_list _ a hne
  · apply Fin.ext
    have hlast : l.getLast? = some (a.getLast hne).val := by
      rw [← ha, List.getLast?_map, List.getLast?_eq_some_getLast hne]
      rfl
    have hhead : l.headD 0 = (a.head hne).val := by
      have hh := congrArg List.head? ha
      rw [List.head?_map, List.head?_eq_some_head hne, Option.map_some] at hh
      rw [List.headD_eq_head?_getD, ← hh]
      rfl
    exact hhead.symm.trans (he _ hlast).symm
  · exact List.isChain_of_isChain_map Fin.val (fun x y => (linked_adj i x y).mp) (ha ▸ hc)
  · exact List.Nodup.of_map Fin.val (htail ▸ hdup)
  · intro v
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp (htail ▸ hall v)
    exact Fin.ext eq ▸ hu
  · rw [← List.length_tail, hlen]
    exact hn

private theorem cycle_complete {i : HamiltonianCycleUndirectedInstance}
    (hf : HamiltonianCycleUndirectedFeasible i) :
    ∃ l, CycleFits i l ∧ l.length = i.1 + 1 ∧ (∀ v : Fin i.1, v.val ∈ l.tail) := by
  classical
  obtain ⟨hn, h⟩ := hf
  let z : Fin i.1 := ⟨0, by omega⟩
  let instNontrivialFin : Nontrivial (Fin i.1) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨p, hp⟩ := h.exists_isHamiltonianCycle z
  let l := p.support.map Fin.val
  have hm : l.tail = p.tail.support.map Fin.val := by
    change (p.support.map Fin.val).tail = _
    rw [← List.map_tail, p.support_tail_of_not_nil hp.isCycle.not_nil]
  have hl : l.length = i.1 + 1 := by
    simp [l, Walk.length_support, hp.length_eq]
  refine ⟨l, ⟨?_, ?_, ?_, ?_⟩, hl, ?_⟩
  · simp [hm, hp.isHamiltonian_tail.length_support]
  · rw [hm]
    exact hp.isHamiltonian_tail.isPath.support_nodup.map Fin.val_injective
  · intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact v.isLt
  · rw [cycle_steps]
    refine ⟨List.isChain_map_of_isChain Fin.val
      (fun u v => (linked_adj i u v).mpr) p.isChain_adj_support, ?_⟩
    intro v hv
    have he : v = z.val := by
      change (p.support.map Fin.val).getLast? = some v at hv
      rw [List.getLast?_map, List.getLast?_eq_some_getLast p.support_ne_nil,
        Walk.getLast_support, Option.map_some] at hv
      exact (Option.some.inj hv).symm
    change v = (p.support.map Fin.val).headD 0
    rw [he, List.headD_eq_head?_getD, List.head?_map,
      List.head?_eq_some_head p.support_ne_nil, Walk.head_support]
    rfl
  · intro v
    rw [hm]
    exact List.mem_map_of_mem (hp.isHamiltonian_tail.mem_support v)

/-! ### Checking compatibility, orientations and intersections -/

private def inCut (c : List ℕ × List ℕ) (v : ℕ) (finish : Bool) : Prop :=
  v ∈ if finish then c.2 else c.1

private def Field.inCut {α : Type} [BitstringEncoding α] {v : α → ℕ} {c : α → List ℕ × List ℕ}
    (V : Field α ℕ v) (C : Field α (List ℕ × List ℕ) c) (finish : Bool) :
    Test α (fun a => inCut (c a) (v a) finish) :=
  match finish with
  | false => V.memNat C.left
  | true => V.memNat C.right

private def polarity (positive : Bool) (p : Prop) : Prop := if positive then p else ¬ p

private def Test.polarity {α : Type} [BitstringEncoding α] {P : α → Prop}
    (t : Test α P) (positive : Bool) : Test α (fun a => polarity positive (P a)) :=
  match positive with
  | false => t.not
  | true => t

private def Corner (V : List ℕ) (c d : List ℕ × List ℕ) (r s : Bool) : Prop :=
  ∃ v ∈ V, ∃ t : Bool, polarity r (inCut c v t) ∧ polarity s (inCut d v t)

private def testCorner (r s : Bool) :
    Test (List ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))
      (fun a => Corner a.1 a.2.1 a.2.2 r s) := by
  let p := Field.input (α := List ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))
  let t := Field.input (α := ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ)
  let f (b : Bool) := ((t.right.inCut t.left.left b).polarity r).and
    ((t.right.inCut t.left.right b).polarity s)
  refine (p.right.anyOn p.left ((f false).or (f true))).congr ?_
  intro a
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  constructor
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨b, h⟩
    cases b
    · exact .inl h
    · exact .inr h

private def Compatible (V : List ℕ) (c d : List ℕ × List ℕ) : Prop :=
  ¬ (Corner V c d true true ∧ Corner V c d true false ∧
    Corner V c d false true ∧ Corner V c d false false)

private def testCompatible :
    Test (List ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) (fun a => Compatible a.1 a.2.1 a.2.2) :=
  ((testCorner true true).and ((testCorner true false).and
    ((testCorner false true).and (testCorner false false)))).not

private def Opposite (c : List ℕ × List ℕ) (u v : ℕ) : Prop :=
  (inCut c u false ∧ inCut c u true ∧ ¬ inCut c v false ∧ ¬ inCut c v true) ∨
  (¬ inCut c u false ∧ ¬ inCut c u true ∧ inCut c v false ∧ inCut c v true)

private def testOpposite : Test ((ℕ × ℕ) × List ℕ × List ℕ) (fun a => Opposite a.2 a.1.1 a.1.2) :=
  let p := Field.input (α := (ℕ × ℕ) × List ℕ × List ℕ)
  let u (b : Bool) := p.left.left.inCut p.right b
  let v (b : Bool) := p.left.right.inCut p.right b
  ((u false).and ((u true).and ((v false).not.and (v true).not))).or
    ((u false).not.and ((u true).not.and ((v false).and (v true))))

private def ListCutsFit (E : List (ℕ × ℕ)) (V : List ℕ) (cs : List (List ℕ × List ℕ)) : Prop :=
  (∀ c ∈ cs, Corner V c c true true ∧ Corner V c c false false ∧
    (∀ v ∈ V, inCut c v false → inCut c v true) ∧ ∀ d ∈ cs, Compatible V c d) ∧
  ∀ u ∈ V, ∀ v ∈ V, u ≠ v → (¬ (listedGraph E).Adj u v ↔ ∃ c ∈ cs, Opposite c u v)

private def testCuts :
    Test (List (ℕ × ℕ) × Witness) (fun a => ListCutsFit a.1 a.2.1 a.2.2) := by
  let p := Field.input (α := List (ℕ × ℕ) × Witness)
  let q := Field.input (α := Witness × List ℕ × List ℕ)
  let corners := q.left.left.pair (q.right.pair q.right)
  let qc := Field.input (α := (List ℕ × List ℕ) × ℕ)
  let dir := (qc.right.inCut qc.left false).imp (qc.right.inCut qc.left true)
  let r := Field.input (α := (List ℕ × List ℕ × List ℕ) × List ℕ × List ℕ)
  let compat := (r.left.left.pair (r.left.right.pair r.right)).on testCompatible
  let individually := (corners.on (testCorner true true)).and
    ((corners.on (testCorner false false)).and
      ((q.right.allOn q.left.left dir).and
        ((q.left.left.pair q.right).allOn q.left.right compat)))
  let a := Field.input (α := (List (ℕ × ℕ) × Witness) × ℕ)
  let b := Field.input (α := ((List (ℕ × ℕ) × List (List ℕ × List ℕ)) × ℕ) × ℕ)
  let u := b.left.right
  let v := b.right
  let adj := u.linked v b.left.left.left
  let opposite := (u.pair v).anyOn b.left.left.right testOpposite
  let both := (u.eqNat v).not.imp (adj.not.iff opposite)
  let pairwise := ((a.left.left.pair a.left.right.right).pair a.right).allOn a.left.right.left both
  exact (p.right.allOn p.right.right individually).and (p.allOn p.right.left pairwise)

private theorem corner_eq {n : ℕ} {V : List ℕ}
    (hb : ∀ u ∈ V, u < n) (hall : ∀ v : Fin n, v.val ∈ V)
    (c d : List ℕ × List ℕ) (r s : Bool) :
    Corner V c d r s ↔
      ∃ x : Fin n × Bool, polarity r (x ∈ cutSet c) ∧ polarity s (x ∈ cutSet d) := by
  constructor
  · rintro ⟨v, hv, b, h⟩
    exact ⟨(⟨v, hb _ hv⟩, b), h⟩
  · rintro ⟨⟨v, b⟩, h⟩
    exact ⟨v, hall v, b, h⟩

private theorem listCutsFit_iff {i : HamiltonianCycleUndirectedInstance} {V : List ℕ}
    (hb : ∀ u ∈ V, u < i.1) (hall : ∀ v : Fin i.1, v.val ∈ V) (cs : List (List ℕ × List ℕ)) :
    ListCutsFit i.2 V cs ↔ CutsFit (Graph i) (cutFamily cs) := by
  have cpt (c d : List ℕ × List ℕ) : Compatible V c d ↔
      ¬ (crossingBipartitions (Fin i.1 × Bool)).Crosses (cutSet c) (cutSet d) := by
    simp only [Compatible, corner_eq hb hall, polarity, Bool.false_eq_true, ite_false, ite_true,
      (crossingBipartitions _).crosses_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_univ, true_and, Set.mem_union, not_or]
    rw [show (∃ x, x ∉ cutSet (n := i.1) c ∧ x ∈ cutSet d) ↔
        (∃ x, x ∈ cutSet (n := i.1) d ∧ x ∉ cutSet c) from
      exists_congr (fun _ => and_comm)]
  have proper (c : List ℕ × List ℕ) :
      (Corner V c c true true ∧ Corner V c c false false) ↔
        (cutSet (n := i.1) c).Nonempty ∧ (cutSet (n := i.1) c)ᶜ.Nonempty := by
    simp [corner_eq hb hall, polarity, Set.Nonempty]
  constructor
  · rintro ⟨h, hadj⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
      exact (cpt c d).mp ((h c hc).2.2.2 d hd)
    · rintro _ ⟨c, hc, rfl⟩
      exact (proper c).mp ⟨(h c hc).1, (h c hc).2.1⟩
    · rintro _ ⟨c, hc, rfl⟩ v
      exact (h c hc).2.2.1 v (hall v)
    · intro u v huv
      rw [← linked_adj]
      exact (hadj u (hall u) v (hall v) (fun e => huv (Fin.ext e))).trans
        ⟨fun ⟨c, hc, hs⟩ => ⟨_, ⟨c, hc, rfl⟩, hs⟩,
          fun ⟨_, ⟨c, hc, rfl⟩, hs⟩ => ⟨c, hc, hs⟩⟩
  · intro h
    constructor
    · intro c hc
      have hmem : cutSet c ∈ cutFamily (n := i.1) cs := ⟨c, hc, rfl⟩
      obtain ⟨hl, hr⟩ := (proper c).mpr (h.2.1 _ hmem)
      refine ⟨hl, hr, ?_, fun d hd => (cpt c d).mpr (h.1 _ hmem _ ⟨d, hd, rfl⟩)⟩
      intro v hv
      exact h.2.2.1 _ hmem ⟨v, hb v hv⟩
    · intro u hu v hv huv
      let a : Fin i.1 := ⟨u, hb u hu⟩
      let b : Fin i.1 := ⟨v, hb v hv⟩
      change (¬ (listedGraph i.2).Adj a.val b.val) ↔ _
      rw [linked_adj]
      exact (h.2.2.2 a b (fun e => huv (congrArg Fin.val e))).trans
        ⟨fun ⟨_, ⟨c, hc, rfl⟩, hs⟩ => ⟨c, hc, hs⟩,
          fun ⟨c, hc, hs⟩ => ⟨_, ⟨c, hc, rfl⟩, hs⟩⟩

/-! ### Certificate verification and length -/

private abbrev Input := HamiltonianCycleUndirectedInstance × Witness

private def Accepts (a : Input) : Prop :=
  (3 ≤ a.1.1 ∧ HamiltonianCycleUndirected.WellFormed a.1) ∧
  CycleFits a.1 a.2.1 ∧ ListCutsFit a.1.2 a.2.1.tail a.2.2

private def testInput : Test Input Accepts :=
  let p := Field.input (α := Input)
  let cycle := p.left.pair p.right.left
  let cuts := p.left.right.pair (p.right.left.tail.pair p.right.right)
  (p.left.on inputOK).and ((cycle.on testCycle).and (cuts.on testCuts))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := HamiltonianCycleUndirectedInstance) q.1).isSome &&
    ((bitDecode (α := Witness) q.2).isSome && testInput.run (delimit q.1 ++ q.2))

private theorem poly_verify : IsPolyTime verify := by
  have numbers := polyDecodable_list polyDecodable_nat
  have edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have graphOK : PolyDecodable HamiltonianCycleUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat edges
  have witnessOK : PolyDecodable Witness :=
    polyDecodable_prod numbers (polyDecodable_list (polyDecodable_prod numbers numbers))
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have graphBits := polyFirstFrame.comp unframe
  have witnessBits := polyAfterFrame.comp unframe
  apply polyFromRaw (combine Bool.and (graphOK _ graphBits)
    (combine Bool.and (witnessOK _ witnessBits) ((polyPack graphBits witnessBits).comp
      testInput.poly)))
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [Function.comp_apply, enc, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem decode_verify {x w : Bits} :
    verify (x, w) = true ↔ ∃ i c,
      bitDecode x = some i ∧ bitDecode w = some c ∧ Accepts (i, c) := by
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [verify, hx]
  | some i =>
    cases hw : bitDecode (α := Witness) w with
    | none => simp [verify, hx, hw]
    | some c => simp [verify, hx, hw, testInput.correct (decode_packed hx hw)]

private theorem vertex_bound {x : Bits} {i : HamiltonianCycleUndirectedInstance}
    (hd : bitDecode x = some i) (hf : HamiltonianCycleUndirectedFeasible i) :
    i.1 ≤ 2 * x.length := by
  classical
  have hthree := hf.1
  let instNontrivialFin : Nontrivial (Fin i.1) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let endpoints := i.2.map Prod.fst ++ i.2.map Prod.snd
  have cover : List.range i.1 ⊆ endpoints := by
    intro a ha
    let v : Fin i.1 := ⟨a, List.mem_range.mp ha⟩
    obtain ⟨p, hp⟩ := hf.2.exists_isHamiltonianCycle v
    rcases ((linked_adj i _ _).mpr (p.adj_snd hp.not_nil)).2 with forward | backward
    · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) forward)
    · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) backward)
  have h := (List.nodup_range.subperm cover).length_le
  simp only [List.length_range, endpoints, List.length_append, List.length_map] at h
  have e := decoded_snd_list_length_le hd
  omega

private theorem length_cuts_bound (cs : List (List ℕ × List ℕ)) (B : ℕ)
    (h : ∀ c ∈ cs, (bitEncode c).length ≤ B) :
    (bitEncode cs).length ≤ cs.length * (2 * B + 1) := by
  induction cs with
  | nil => simp; rfl
  | cons c cs ih =>
    change (delimit (bitEncode c) ++ bitEncode cs).length ≤ (cs.length + 1) * (2 * B + 1)
    have hc := h c (List.mem_cons_self)
    have hcs := ih (fun d hd => h d (List.mem_cons_of_mem c hd))
    rw [List.length_append, length_delimit, Nat.add_mul]
    omega

private theorem witness_bound (n k : ℕ) (hn : n ≤ 2 * k) (l : List ℕ) (cs : List (List ℕ × List ℕ))
    (hl : l.length = n + 1) (hval : ∀ u ∈ l, u < n)
    (hcs : cs.length ≤ n * n)
    (hb : ∀ c ∈ cs, c.1.length ≤ n ∧ c.2.length ≤ n ∧
      (∀ v ∈ c.1, v < n) ∧ ∀ v ∈ c.2, v < n) :
    (bitEncode (l, cs)).length ≤ 512 * (k + 1) ^ 4 := by
  let N := 2 * (k + 1)
  have nN : n + 1 ≤ N := by dsimp [N]; omega
  have N₂ : 2 ≤ N := by dsimp [N]; omega
  have listBound (as : List ℕ) (h₁ : as.length ≤ n + 1) (h₂ : ∀ a ∈ as, a < n) :
      (bitEncode as).length ≤ 3 * N ^ 2 := by
    have h := bounded_nat_list_encode_length_le as N (h₁.trans nN)
      (fun a ha => (h₂ a ha).trans_le (by omega))
    calc
      _ ≤ N * (2 * N + 1) := h
      _ ≤ N * (3 * N) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hcut (c : List ℕ × List ℕ) (hc : c ∈ cs) : (bitEncode c).length ≤ 10 * N ^ 2 := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hb c hc
    have A := listBound c.1 (by omega) h₃
    have B := listBound c.2 (by omega) h₄
    change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ _
    rw [List.length_append, length_delimit]
    nlinarith
  have hcs' : cs.length ≤ N ^ 2 := by
    rw [pow_two]
    exact hcs.trans (Nat.mul_le_mul (by omega) (by omega))
  have C := length_cuts_bound cs _ hcut
  have C' := C.trans (Nat.mul_le_mul hcs' (show 2 * (10 * N ^ 2) + 1 ≤ 21 * N ^ 2 by
    nlinarith))
  have A := listBound l (by omega) hval
  change (delimit (bitEncode l) ++ bitEncode cs).length ≤ _
  rw [List.length_append, length_delimit]
  calc
    _ ≤ 28 * N ^ 4 := by
      have hN : N ^ 2 ≤ N ^ 4 := by
        rw [show 4 = 2 + 2 by decide, pow_add]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      nlinarith
    _ = 448 * (k + 1) ^ 4 := by dsimp [N]; ring
    _ ≤ 512 * (k + 1) ^ 4 := Nat.mul_le_mul_right _ (by decide)

/-- **HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitDirectedPathGraphs_mem_NP :
    hamiltonianCircuitDirectedPathGraphsDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 512 * (Polynomial.X + 1) ^ 4, verify, poly_verify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [hamiltonianCircuitDirectedPathGraphsDec, hx, decode_verify]
  | some i =>
    simp only [hamiltonianCircuitDirectedPathGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw, ht⟩, hf⟩
      obtain ⟨l, hl, hlen, hall⟩ := cycle_complete hf
      obtain ⟨cs, hcs, hsize, hb⟩ := small_cuts ht
      have hcuts := (listCutsFit_iff
        (fun u hu => hl.2.2.1 u (List.mem_of_mem_tail hu)) hall cs).mpr hcs
      refine ⟨bitEncode (l, cs), ?_,
        decode_verify.mpr ⟨i, (l, cs), hx, bitDecode_bitEncode _, ⟨hf.1, hw⟩, hl, hcuts⟩⟩
      simpa using witness_bound i.1 x.length (vertex_bound hx hf)
        l cs hlen hl.2.2.1 hsize hb
    · rintro ⟨w, _, hv⟩
      obtain ⟨j, ⟨l, cs⟩, hj, _, ⟨hn, hw⟩, hc, hcs⟩ := decode_verify.mp hv
      obtain rfl : i = j := Option.some.inj (hx.symm.trans hj)
      obtain ⟨hh, hall⟩ := cycle_sound hn hc
      have hfit := (listCutsFit_iff
        (fun u hu => hc.2.2.1 u (List.mem_of_mem_tail hu)) hall cs).mp hcs
      exact ⟨⟨hw, realize_cuts (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn) hfit⟩, hn, hh⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitDirectedPathGraphs
