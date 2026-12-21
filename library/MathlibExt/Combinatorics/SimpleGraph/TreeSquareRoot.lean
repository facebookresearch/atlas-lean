/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Square
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Reconstructing a tree from its square

The closed neighborhoods of internal vertices are precisely the maximal cliques of the square.
The intersections between those cliques recover the internal tree. Their sizes determine how
many leaves to attach. The reconstructed tree need not respect the original vertex labels.
-/
namespace SimpleGraph.TreeSquareRoot
open Set Function
variable {V W : Type*}

/-- **Closed neighborhood of a prospective center.** This includes the center itself.
In the square of a tree every two distinct vertices of such a set are adjacent.

Source: A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1](https://arxiv.org/pdf/0912.2291v1#page=1), closed neighborhoods. -/
@[expose] public def ball (T : SimpleGraph V) (c : V) : Set V := insert c (T.neighborSet c)

/-- **Internal vertex of a tree.** The vertex has two distinct neighbors. In a finite tree
of order at least three, the vertices not satisfying this condition are exactly its leaves.

Source: A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1](https://arxiv.org/pdf/0912.2291v1#page=1), maximal cliques and neighborhoods of root vertices; leaf distinction derived here. -/
@[expose] public def Internal (T : SimpleGraph V) (c : V) := ∃ x y, x ≠ y ∧ T.Adj c x ∧ T.Adj c y

private lemma mb {T : SimpleGraph V} {c x : V} : x ∈ ball T c ↔ x = c ∨ T.Adj c x := Iff.rfl

private lemma inball (T : SimpleGraph V) (v : V) : v ∈ ball T v := mb.mpr (.inl rfl)

private lemma ball_clique (T : SimpleGraph V) (c : V) : T.square.IsClique (ball T c) := by
  intro x hx y hy ne
  refine ⟨ne, ?_⟩; rcases mb.mp hx with rfl | cx <;> rcases mb.mp hy with rfl | cy
  · exact (ne rfl).elim
  · exact Or.inl cy
  · exact Or.inl cx.symm
  · exact Or.inr ⟨c, cx.symm, cy⟩

private lemma separated {T : SimpleGraph V} (acy : T.IsAcyclic) {c x y : V} (cx : T.Adj c x)
    (cy : T.Adj c y) (ne : x ≠ y) : ¬(T.deleteEdges {s(c, x)}).Reachable x y := by
  intro path; have bridge := isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp acy) cx)
  apply bridge
  exact (deleteEdges_adj.mpr ⟨cy, by simp [Ne.symm ne, cx.ne]⟩).reachable.trans path.symm

private lemma no_triangle {T : SimpleGraph V} (acy : T.IsAcyclic) {c x y : V} (cx : T.Adj c x)
    (cy : T.Adj c y) : ¬T.Adj x y := by
  intro xy
  apply separated acy cx cy xy.ne
  apply Adj.reachable; exact deleteEdges_adj.mpr ⟨xy, by simp [cx.ne.symm, cy.ne.symm]⟩
-- A square step to a vertex outside the center's closed neighborhood can be made without
-- passing through the center. Thus no such vertex sees two branches of a tree in its square.

private lemma avoid {T : SimpleGraph V} {c x z a : V} (xc : x ≠ c) (out : z ∉ ball T c) (step :
    z = x ∨ T.square.Adj x z) : (T.deleteEdges {s(c, a)}).Reachable x z := by
  have zc : z ≠ c := fun eq => out (mb.mpr (.inl eq))
  have no : ¬T.Adj c z := fun e => out (mb.mpr (.inr e))
  have keep {u v : V} (uv : T.Adj u v) (hu : u ≠ c) (hv : v ≠ c) : (T.deleteEdges {s(c,
    a)}).Adj u v := deleteEdges_adj.mpr ⟨uv, by simp [hu, hv]⟩
  rcases step with rfl | sq; · exact Reachable.rfl
  rcases sq.2 with xz | ⟨w, xw, wz⟩; · exact (keep xz xc zc).reachable
  have wc : w ≠ c := fun eq => no (eq ▸ wz)
  exact (keep xw xc wc).reachable.trans (keep wz wc zc).reachable

private lemma center_forced {T : SimpleGraph V} (acy : T.IsAcyclic) {c x y z : V} (cx :
    T.Adj c x) (cy : T.Adj c y) (ne : x ≠ y) (sx : z = x ∨ T.square.Adj x z) (sy : z =
      y ∨ T.square.Adj y z) : z ∈ ball T c := by
  by_contra out
  exact separated acy cx cy ne ((avoid (a := x) cx.ne.symm out sx).trans
    (avoid cy.ne.symm out sy).symm)

private lemma extend {T : SimpleGraph V} (acy : T.IsAcyclic) {K : Set V} (hk :
    T.square.IsClique K) (non : K.Nonempty) : ∃ c, K ⊆ ball T c := by
  by_cases all : T.IsClique K
  · obtain ⟨c, hc⟩ := non
    exact ⟨c, fun x hx => mb.mpr (or_iff_not_imp_left.mpr (fun ne => all hc hx (Ne.symm ne)))⟩
  · change ¬(∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x ≠ y → T.Adj x y) at all
    push Not at all; obtain ⟨x, hx, y, hy, ne, no⟩ := all
    obtain ⟨c, xc, cy⟩ := (hk hx hy ne).2.resolve_left no; refine ⟨c, ?_⟩; intro z hz
    exact center_forced acy xc.symm cy ne (or_iff_not_imp_left.mpr (fun h => hk hx hz
      (Ne.symm h))) (or_iff_not_imp_left.mpr (fun h => hk hy hz (Ne.symm h)))

private lemma unique_nbr {T : SimpleGraph V} {v x y : V} (leaf : ¬Internal T v) (xv :
    T.Adj v x) (yv : T.Adj v y) : x = y := by
  by_contra ne; exact leaf ⟨x, y, ne, xv, yv⟩

private lemma leaves_pair {T : SimpleGraph V} (conn : T.Connected) {c x : V} (cx : T.Adj c x)
    (lc : ¬Internal T c) (lx : ¬Internal T x) (z : V) : z = c ∨ z = x := by
  obtain ⟨p⟩ := conn.preconnected c z
  have close {a b : V} (p : T.Walk a b) (h : a = c ∨ a = x) : b = c ∨ b = x := by
    induction p with
    | nil => exact h
    | cons e _ ih =>
      apply ih; rcases h with rfl | rfl
      · exact Or.inr (unique_nbr lc e cx)
      · exact Or.inl (unique_nbr lx e cx.symm)
  exact close p (.inl rfl)

private lemma sec_internal [Finite V] {T : SimpleGraph V} (conn : T.Connected) (big :
    2 < Nat.card V) {c x : V} (cx : T.Adj c x) (lc : ¬Internal T c) : Internal T x := by
  classical
  let _ := Fintype.ofFinite V; by_contra lx; have eq : ({c, x} : Finset V) = Finset.univ := by
    ext z; simp [leaves_pair conn cx lc lx z]
  have cap := Finset.card_le_two (a := c) (b := x)
  rw [eq, Finset.card_univ, ← Nat.card_eq_fintype_card] at cap; omega

private lemma has_neighbor [Finite V] {T : SimpleGraph V} (conn : T.Connected) (big :
    2 < Nat.card V) (v : V) : ∃ x, T.Adj v x := by
  let _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact conn.preconnected.exists_adj_of_nontrivial v

private lemma max_center {T : SimpleGraph V} (acy : T.IsAcyclic) {c : V} (h : Internal T c) :
    Maximal T.square.IsClique (ball T c) := by
  obtain ⟨x, y, ne, cx, cy⟩ := h; refine ⟨ball_clique T c, ?_⟩; intro S clique sub z hz
  exact center_forced acy cx cy ne (or_iff_not_imp_left.mpr (fun n => clique (sub (mb.mpr
    (.inr cx))) hz (Ne.symm n))) (or_iff_not_imp_left.mpr (fun n => clique (sub (mb.mpr
      (.inr cy))) hz (Ne.symm n)))

/-- **Maximal cliques in the square of a tree.** On at least three vertices these cliques
are exactly the closed neighborhoods of the internal vertices. Maximal means inclusion-maximal,
not necessarily of largest cardinality.

Source: D. J. Ross and F. Harary, *The square of a tree*, Bell System Tech. J. 39 (1960), 641–647 (not read; unverified); A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1, observation after (3)](https://arxiv.org/pdf/0912.2291v1#page=1). -/
public theorem maximal_iff [Finite V] {T : SimpleGraph V} (tree : T.IsTree) (big :
    2 < Nat.card V) (K : Set V) : Maximal T.square.IsClique K ↔ ∃ c, Internal T c ∧ K =
      ball T c := by
  constructor
  · intro max; have non : K.Nonempty := by
      obtain ⟨v⟩ := tree.connected.nonempty; by_contra h
      have eq := Set.not_nonempty_iff_eq_empty.mp h
      have incl := max.2 (ball_clique T v) (eq ▸ empty_subset _)
      exact h ⟨v, incl (inball T v)⟩
    obtain ⟨c, sub⟩ := extend tree.isAcyclic max.1 non
    have e := sub.antisymm (max.2 (ball_clique T c) sub)
    by_cases ic : Internal T c; · exact ⟨c, ic, e⟩
    obtain ⟨x, cx⟩ := has_neighbor tree.connected big c; have step : ball T c ⊆ ball T x := by
      intro y hy; rcases mb.mp hy with rfl | cy; · exact mb.mpr (.inr cx.symm)
      exact mb.mpr (.inl (unique_nbr ic cy cx))
    exact ⟨x, sec_internal tree.connected big cx ic, (sub.trans step).antisymm (max.2
      (ball_clique T x) (sub.trans step))⟩
  · rintro ⟨c, h, rfl⟩; exact max_center tree.isAcyclic h

private lemma int_inj {T : SimpleGraph V} (acy : T.IsAcyclic) {c d : V} (ic : Internal T c) (eq :
    ball T c = ball T d) : c = d := by
  by_contra ne
  have dc := (mb.mp (eq ▸ inball T c)).resolve_left ne; obtain ⟨x, y, xy, cx, cy⟩ := ic
  have only {z : V} (cz : T.Adj c z) : z = d := by
    by_contra zd
    have dz := (mb.mp (eq ▸ mb.mpr (Or.inr cz))).resolve_left zd
    exact no_triangle acy dc.symm cz dz
  exact xy ((only cx).trans (only cy).symm)
/-- **Intersection of adjacent closed neighborhoods in a tree.** For adjacent vertices
in an acyclic graph the only vertices in both closed neighborhoods are the two centers.
This explains why the core uses a two-label intersection rather than mere nonemptiness.

Source: A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1–2, pp. 1–2](https://arxiv.org/pdf/0912.2291v1#page=1); intersection calculation derived here. -/
public theorem intersection_eq_pair {T : SimpleGraph V} (acy : T.IsAcyclic) {c d : V} (edge :
    T.Adj c d) : ball T c ∩ ball T d = {c, d} := by
  ext z; constructor
  · rintro ⟨hc, hd⟩; rcases mb.mp hc with eq | cz; · exact Or.inl eq
    rcases mb.mp hd with eq | dz; · exact Or.inr eq
    exact (no_triangle acy edge cz dz).elim
  · rintro (rfl | h); · exact ⟨inball T _, mb.mpr (.inr edge.symm)⟩
    change z = d at h; subst z; exact ⟨mb.mpr (.inr edge), inball T _⟩

private lemma two_inter {T : SimpleGraph V} (acy : T.IsAcyclic) {c d : V} (ne : c ≠ d) :
    (ball T c ∩ ball T d).Nontrivial ↔ T.Adj c d := by
  constructor
  · rintro ⟨x, hx, y, hy, xy⟩; by_contra no
    have get {z : V} (h : z ∈ ball T c ∩ ball T d) : T.Adj c z ∧ T.Adj d z := by
      rcases mb.mp h.1 with eq | cz
      · subst z; exact (no ((mb.mp h.2).resolve_left ne).symm).elim
      · exact ⟨cz, (mb.mp h.2).resolve_left (fun e => no (e ▸ cz))⟩
    have p := get hx
    have q := get hy
    have forced := center_forced acy p.1 q.1 xy (z :=
      d) (.inr ⟨p.2.ne.symm, .inl p.2.symm⟩) (.inr ⟨q.2.ne.symm, .inl q.2.symm⟩)
    exact no ((mb.mp forced).resolve_left ne.symm)
  · intro h; rw [intersection_eq_pair acy h]; exact ⟨c, Or.inl rfl, d, Or.inr rfl, ne⟩

/-- **Clique intersection core of the square.** Use the inclusion-maximal cliques as
vertices. Two *distinct* cliques are joined when they have at least two common labels.
Meeting at just one label does not create a core edge.

Source: D. J. Ross and F. Harary, *The square of a tree*, Bell System Tech. J. 39 (1960), 641–647 (not read; unverified); A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1](https://arxiv.org/pdf/0912.2291v1#page=1); core recovery from clique intersections derived here. -/
@[expose] public def core (G : SimpleGraph V) : SimpleGraph {K :
    Set V // Maximal G.IsClique K} where
  Adj K L := K ≠ L ∧ (K.val ∩ L.val).Nontrivial
  symm := ⟨fun _ _ ⟨ne, h⟩ => ⟨ne.symm, inter_comm _ _ ▸ h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private abbrev C (G : SimpleGraph V) := {K : Set V // Maximal G.IsClique K}

private abbrev I (T : SimpleGraph V) := {v : V // Internal T v}

/-- **Recover the internal tree.** Sending each internal vertex to its closed neighborhood
is a graph isomorphism onto the intersection core of the square. Adjacent centers have
exactly the two centers in their intersection; nonadjacent distinct centers share at most one.

Source: A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1, after (3)](https://arxiv.org/pdf/0912.2291v1#page=1); core isomorphism derived from the neighborhood description. -/
public noncomputable def coreIso [Finite V] {T : SimpleGraph V} (tree : T.IsTree) (big :
    2 < Nat.card V) : T.induce {c | Internal T c} ≃g core T.square where
  toEquiv := Equiv.ofBijective (fun c => ⟨ball T c.val, max_center tree.isAcyclic c.property⟩) (by
    constructor
    · intro c d e
      exact Subtype.ext (int_inj tree.isAcyclic c.property (congrArg Subtype.val e))
    · intro K
      obtain ⟨c, h, e⟩ := (maximal_iff tree big K.val).mp K.property
      exact ⟨⟨c, h⟩, Subtype.ext e.symm⟩)
  map_rel_iff' := by
    intro c d
    change (_ ∧ (ball T c.val ∩ ball T d.val).Nontrivial) ↔ T.Adj c.val d.val; constructor
    · rintro ⟨diff, h⟩
      apply (two_inter tree.isAcyclic _).mp h
      intro eq; exact diff (congrArg _ (Subtype.ext eq : c = d))
    · intro h
      exact ⟨fun eq => h.ne (int_inj tree.isAcyclic c.property (congrArg Subtype.val eq)),
        (two_inter tree.isAcyclic h.ne).mpr h⟩

/-- **Number of leaves attached at a recovered clique.** From the clique size subtract one
for its center and one for each adjacent core vertex. For a tree square of order at least
three, precisely the leaves attached to that center remain.

Source: A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1](https://arxiv.org/pdf/0912.2291v1#page=1); leaf multiplicity derived here. -/
@[expose] public noncomputable def slots (G : SimpleGraph V) (K : {S :
    Set V // Maximal G.IsClique S}) := K.val.ncard - 1 - ((core G).neighborSet K).ncard

private abbrev leaves (T : SimpleGraph V) (v : V) : Set V := {w | T.Adj v w ∧ ¬Internal T w}

/-- **Leaf multiplicity formula.** At each internal vertex of the root, the multiplicity
computed from the square alone is equal to the cardinality of its actual set of leaf neighbors.

Source: A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1](https://arxiv.org/pdf/0912.2291v1#page=1); finite cardinal form of the reconstruction. -/
public theorem slots_eq [Finite V] {T : SimpleGraph V} (tree : T.IsTree) (big : 2 < Nat.card V)
    (c : {v // Internal T v}) : slots T.square (coreIso tree big c) = {w | T.Adj c.val w ∧
      ¬Internal T w}.ncard := by
  classical
  let J : Set V := {x | T.Adj c.val x ∧ Internal T x}; let L := leaves T c.val
  let iso := coreIso tree big
  have eq : T.neighborSet c.val = J ∪ L := by
    ext x; change T.Adj c.val x ↔ _; simp only [J, L, leaves, mem_union, mem_ofPred_eq]; tauto
  have dis : Disjoint J L := Set.disjoint_left.mpr (fun {x} (h : x ∈ J) (k : x ∈ L) => k.2 h.2)
  have snd : (T.neighborSet c.val).ncard = J.ncard + L.ncard := by rw [eq, ncard_union_eq dis]
  let jIso : ((T.induce {v | Internal T v}).neighborSet c) ≃ J :=
    { toFun := fun w => ⟨w.val.val, w.property, w.val.property⟩
      invFun := fun w => ⟨⟨w.val, w.property.2⟩, w.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have val : ((core T.square).neighborSet (iso c)).ncard = J.ncard :=
    Nat.card_congr ((iso.mapNeighborSet c).symm.trans jIso)
  change (ball T c.val).ncard - 1 - ((core T.square).neighborSet (iso c)).ncard = L.ncard
  rw [val]
  have first : (ball T c.val).ncard = (T.neighborSet c.val).ncard + 1 :=
    ncard_insert_of_notMem (by simp)
  omega

/-- **Attach pendant vertices to a core.** A vertex is either a core label or one of the
specified leaf slots at a particular label. Only the latter's own core vertex is adjacent
to it; on core vertices the original adjacency is unchanged.

Source: A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1](https://arxiv.org/pdf/0912.2291v1#page=1); canonical tree construction from the square. -/
@[expose] public def attach (H : SimpleGraph W) (k : W → ℕ) : SimpleGraph (W ⊕ (Σ w, Fin
    (k w))) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr p => u = p.1
    | .inr p, .inl u => u = p.1
    | .inr _, .inr _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> first | exact fun e => Adj.symm e | exact id⟩
  loopless := ⟨by intro x; cases x <;> first | exact H.loopless.irrefl _ | exact id⟩

/-- **Candidate tree computed from maximal cliques.** On a graph of order at least three,
construct its clique intersection core, then attach the prescribed number of leaves at each
clique. This is a candidate, not a claim that every input graph has a tree square root.

Source: D. J. Ross and F. Harary, *The square of a tree*, Bell System Tech. J. 39 (1960), 641–647 (not read; unverified); A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1, (1)](https://arxiv.org/pdf/0912.2291v1#page=1); reconstruction by maximal cliques. -/
@[expose] public noncomputable def candidate (G : SimpleGraph V) := attach (core G) (slots G)

private lemma buildIso [Finite V] {T : SimpleGraph V} (tree : T.IsTree) (big : 2 < Nat.card V) :
    Nonempty (candidate T.square ≃g T) := by
  classical
  let G := T.square; let iso := coreIso tree big; let ctr (K : C G) : I T := iso.symm K
  have center (K : C G) : Internal T (ctr K) := (ctr K).property
  have inj : Injective (fun K => (ctr K).val) := Subtype.val_injective.comp iso.symm.injective
  let fibers (K : C G) := leaves T (ctr K).val
  let _ := Fintype.ofFinite V
  have card (K : C G) : Fintype.card (fibers K) = slots G K := by
    have h := slots_eq tree big (ctr K)
    change slots G (iso (iso.symm K)) = (fibers K).ncard at h
    rw [iso.apply_symm_apply] at h; exact (Set.fintypeCard_eq_ncard _).trans h.symm
  let pick (K : C G) : Fin (slots G K) ≃ fibers K := (Fintype.equivFinOfCardEq (card K)).symm
  let f : (C G ⊕ (Σ K, Fin (slots G K))) → V := Sum.elim (fun K => (ctr K).val) (fun p =>
    (pick p.1 p.2).val)
  have left {K L : C G} (q : Fin (slots G L)) : T.Adj (ctr K).val (pick L q).val ↔ K = L := by
    refine ⟨fun e => inj (unique_nbr (pick L q).property.2 e.symm (pick L q).property.1.symm), ?_⟩
    rintro rfl; exact (pick K q).property.1
  have mis {K L : C G} (p : Fin (slots G K)) (q : Fin (slots G L)) : ¬T.Adj (pick K p).val
    (pick L q).val := by
    intro e; exact (pick L q).property.2 (sec_internal tree.connected big e (pick K p).property.2)
  have bij : Bijective f := by
    constructor
    · intro a b h; cases a with
      | inl i => cases b with
        | inl j => exact congrArg Sum.inl (inj h)
        | inr p =>
          change (ctr i).val = (pick p.1 p.2).val at h
          exact ((pick p.1 p.2).property.2 (h ▸ center i)).elim
      | inr p => cases b with
        | inl j =>
          change (pick p.1 p.2).val = (ctr j).val at h
          exact ((pick p.1 p.2).property.2 (h.symm ▸ center j)).elim
        | inr q =>
          obtain ⟨i, p⟩ := p; obtain ⟨j, q⟩ := q; change (pick i p).val = (pick j q).val at h
          have ij : i = j := (left q).mp (h ▸ (pick i p).property.1); subst j
          exact congrArg (fun a => Sum.inr (Sigma.mk i a)) ((pick i).injective (Subtype.ext h))
    · intro v; by_cases iv : Internal T v
      · exact ⟨.inl (iso ⟨v, iv⟩), congrArg Subtype.val (iso.symm_apply_apply ⟨v, iv⟩)⟩
      · obtain ⟨c, vc⟩ := has_neighbor tree.connected big v
        let i : I T := ⟨c, sec_internal tree.connected big vc iv⟩; let K := iso i
        have ck : (ctr K).val = c := congrArg Subtype.val (iso.symm_apply_apply i)
        have mem : v ∈ fibers K := ⟨ck.symm ▸ vc.symm, iv⟩
        exact ⟨.inr ⟨K, (pick K).symm ⟨v, mem⟩⟩, congrArg Subtype.val ((pick K).apply_symm_apply
          ⟨v, mem⟩)⟩
  refine ⟨{toEquiv := Equiv.ofBijective f bij, map_rel_iff' := ?_}⟩
  intro a b; cases a with
  | inl i => cases b with
    | inl j => exact iso.symm.map_rel_iff
    | inr p => exact left p.2
  | inr p => cases b with
    | inl j => exact (T.adj_comm ..).trans (left p.2)
    | inr q => exact iff_false_intro (mis p.2 q.2)

/-- **Large tree reconstruction.** If the supplied graph is the square of a tree with
at least three vertices, the clique-and-leaf candidate constructed from that square alone
is isomorphic to the original tree. Only the names of indistinguishable leaf slots are chosen.

Source: D. J. Ross and F. Harary, *The square of a tree*, Bell System Tech. J. 39 (1960), 641–647 (not read; unverified); A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1, (1) and the observation after (3)](https://arxiv.org/pdf/0912.2291v1#page=1). -/
public theorem reconstructs [Finite V] {T : SimpleGraph V} (tree : T.IsTree) (big :
    2 < Nat.card V) : Nonempty (candidate T.square ≃g T) := buildIso tree big

private def lift_square {T : SimpleGraph V} {U : SimpleGraph W} (f : T ≃g U) :
    T.square ≃g U.square where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro x y
    simp only [square_adj]
    refine and_congr (not_congr f.injective.eq_iff) ?_; apply or_congr f.map_rel_iff; constructor
    · rintro ⟨w, p, q⟩; refine ⟨f.symm w, ?_, ?_⟩
      · apply f.map_rel_iff.mp; simpa using p
      · apply f.map_rel_iff.mp; simpa using q
    · rintro ⟨w, p, q⟩; exact ⟨f w, f.map_rel_iff.mpr p, f.map_rel_iff.mpr q⟩

private lemma small_top [Finite V] {T : SimpleGraph V} (conn : T.Connected) (small :
    Nat.card V ≤ 2) : T = ⊤ := by
  classical
  let _ := Fintype.ofFinite V; ext x y; change T.Adj x y ↔ x ≠ y; refine ⟨Adj.ne, ?_⟩; intro ne
  obtain ⟨w, hw⟩ := (conn.preconnected x y).nonempty_neighborSet_left ne
  change T.Adj x w at hw; by_contra no
  have wy : w ≠ y := fun eq => no (eq ▸ hw)
  have large := Fintype.two_lt_card_iff.mpr ⟨x, y, w, ne, hw.ne, wy.symm⟩
  rw [← Nat.card_eq_fintype_card] at large; omega

private lemma same_square [Finite V] {T U : SimpleGraph V} (t : T.IsTree) (u : U.IsTree) (sq :
    T.square = U.square) : Nonempty (T ≃g U) := by
  by_cases big : 2 < Nat.card V
  · obtain ⟨e⟩ := reconstructs t big
    obtain ⟨f⟩ := reconstructs u big; exact ⟨e.symm.trans (sq.symm ▸ f)⟩
  · have eq := (small_top t.connected (by omega)).trans (small_top u.connected (by omega)).symm
    subst U; exact ⟨Iso.refl⟩

/-- **Ross–Harary uniqueness of tree square roots.** If two finite trees have isomorphic
squares, then the trees are isomorphic. The converse follows by squaring a tree isomorphism.
The two vertex types may differ. This does not assert that the given isomorphism of the
squares preserves the original edges, even when the vertex labels are the same.

Source: D. J. Ross and F. Harary, *The square of a tree*, Bell System Tech. J. 39 (1960), 641–647 (not read; unverified); A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, statement (1), p. 1](https://arxiv.org/pdf/0912.2291v1#page=1). -/
public theorem square_iso_iff [Finite V] {T : SimpleGraph V} {U : SimpleGraph W} (t : T.IsTree)
    (u : U.IsTree) : Nonempty (T.square ≃g U.square) ↔ Nonempty (T ≃g U) := by
  refine ⟨?_, fun ⟨f⟩ => ⟨lift_square f⟩⟩
  rintro ⟨e⟩; let H := U.comap e.toEquiv; let f : H ≃g U := Iso.comap e.toEquiv U
  have hs : H.IsTree := f.isTree_iff.mpr u; have sq : T.square = H.square := by
    ext x y; exact (e.map_rel_iff).symm.trans ((lift_square f).map_rel_iff (a := x) (b := y))
  obtain ⟨h⟩ := same_square t hs sq; exact ⟨h.trans f⟩

/-- **Recognition by rebuilding and checking.** For at least three vertices a graph has a
tree square root on its own labels exactly when its reconstructed candidate is a tree and
the square of that candidate is isomorphic to the input. Requiring the final square check
prevents a non-square with plausible clique sizes from being accepted.

Source: D. J. Ross and F. Harary, *The square of a tree*, Bell System Tech. J. 39 (1960), 641–647 (not read; unverified); A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1, (1)](https://arxiv.org/pdf/0912.2291v1#page=1); recognition certificate derived here. -/
public theorem root_iff_candidate [Finite V] (G : SimpleGraph V) (big : 2 < Nat.card V) : (∃ T :
    SimpleGraph V, T.IsTree ∧ T.square = G) ↔ (candidate G).IsTree ∧
      Nonempty ((candidate G).square ≃g G) := by
  constructor
  · rintro ⟨T, t, rfl⟩
    obtain ⟨e⟩ := reconstructs t big; exact ⟨e.isTree_iff.mpr t, ⟨lift_square e⟩⟩
  · rintro ⟨ht, ⟨e⟩⟩
    let f := Iso.comap e.symm.toEquiv (candidate G)
    refine ⟨_, f.isTree_iff.mpr ht, ?_⟩
    ext x y; exact (lift_square f).map_rel_iff.symm.trans e.symm.map_rel_iff

section Table
variable [Fintype V] [DecidableEq V]

private def cliques (G : SimpleGraph V) [DecidableRel G.Adj] := Finset.univ.filter (fun K :
    Finset V => ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b)

/-- **Finite inventory of maximal cliques.** Enumerate vertex subsets, keep the cliques,
then remove each clique properly contained in another clique. The resulting labels do not
use a supplied root or a labeling of its centers.

Source: A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1](https://arxiv.org/pdf/0912.2291v1#page=1), neighborhood correspondence; exhaustive inventory. -/
@[expose] public def inventory (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  let all := Finset.univ.filter (fun K : Finset V => ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b)
  all.filter (fun K => ∀ L ∈ all, K ⊆ L → L ⊆ K)

private lemma in_cliques (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    S ∈ cliques G ↔ G.IsClique (S : Set V) := by
  simp [cliques, IsClique, Set.Pairwise]

private lemma in_inventory (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    S ∈ inventory G ↔ Maximal G.IsClique (S : Set V) := by
  classical
  change S ∈ (cliques G).filter _ ↔ _
  rw [Finset.mem_filter, in_cliques, isMaximalClique_iff]
  refine and_congr_right (fun _ => ?_); constructor
  · intro h L hl sub
    have coe : (L.toFinset : Set V) = L := Set.coe_toFinset L
    have k := h L.toFinset ((in_cliques _ _).mpr (coe.symm ▸ hl))
    have incl : (S : Set V) ⊆ (L.toFinset : Set V) := coe.symm ▸ sub
    exact coe ▸ (show (L.toFinset : Set V) ⊆ (S : Set V) from k incl)
  · intro h K mem sub; exact h K ((in_cliques _ K).mp mem) sub

private abbrev TableK (G : SimpleGraph V) [DecidableRel G.Adj] := {K // K ∈ inventory G}

/-- **Computable core on the clique inventory.** Two distinct rows of the inventory are
adjacent if and only if their finite intersection has more than one element. For actual
tree squares every such intersection has exactly two elements.

Source: A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1](https://arxiv.org/pdf/0912.2291v1#page=1); finite realization of the reconstructed core. -/
@[expose] public def tableCore (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph
    {K // K ∈ inventory G} where
  Adj a b := a ≠ b ∧ 1 < (a.val ∩ b.val).card
  symm := ⟨fun a b ⟨ne, h⟩ => ⟨ne.symm, Finset.inter_comm a.val b.val ▸ h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private noncomputable def tableIso (G : SimpleGraph V) [DecidableRel G.Adj] :
    tableCore G ≃g core G where
  toEquiv := by
    classical
    exact
      { toFun := fun K => ⟨K.val, (in_inventory G _).mp K.property⟩
        invFun := fun K => ⟨K.val.toFinset, (in_inventory G _).mpr (by simpa using K.property)⟩
        left_inv := by intro K; apply Subtype.ext; simp
        right_inv := by intro K; apply Subtype.ext; simp }
  map_rel_iff' := by
    intro K L
    change (_ ∧ ((K.val : Set V) ∩ L.val).Nontrivial) ↔ K ≠ L ∧ _
    rw [← Set.one_lt_ncard_iff_nontrivial, ← Finset.coe_inter, Set.ncard_coe_finset]
    apply and_congr_left; intro _; constructor
    · intro ne eq; exact ne (congrArg _ eq)
    · intro ne eq; exact ne (Subtype.ext (Finset.coe_injective (congrArg Subtype.val eq)))

/-- **Computable leaf-slot count.** For a maximal clique `K` subtract one and the number
of its core neighbors from its size. This is a candidate count even for an input that fails
the final test; only for a tree square does it assert a number of actual leaves.

Source: A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1](https://arxiv.org/pdf/0912.2291v1#page=1); finite leaf assignment derived here. -/
@[expose] public def leafCount (G : SimpleGraph V) [DecidableRel G.Adj] (K :
    {S // S ∈ inventory G}) := K.val.card - 1 - ((inventory G).filter (fun L => L ≠ K.val ∧
      1 < (K.val ∩ L).card)).card

private lemma leafCount_eq (G : SimpleGraph V) [DecidableRel G.Adj] (K : TableK G) :
    leafCount G K = slots G (tableIso G K) := by
  classical
  let F := (inventory G).filter (fun L => L ≠ K.val ∧ 1 < (K.val ∩ L).card)
  let e : F ≃ (tableCore G).neighborSet K :=
    { toFun := fun l => ⟨⟨l.val, (Finset.mem_filter.mp l.property).1⟩,
        fun eq => (Finset.mem_filter.mp l.property).2.1 (congrArg Subtype.val eq.symm),
        (Finset.mem_filter.mp l.property).2.2⟩
      invFun := fun l => ⟨l.val.val, Finset.mem_filter.mpr ⟨l.val.property,
        fun eq => l.property.1 (Subtype.ext eq.symm), l.property.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have count := Nat.card_congr (e.trans ((tableIso G).mapNeighborSet K))
  change K.val.card - 1 - F.card = (K.val : Set V).ncard - 1 - _
  rw [Set.ncard_coe_finset]
  congr 1
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, Set.fintypeCard_eq_ncard] using count

private def liftAttach {X Y : Type*} {H : SimpleGraph X} {J : SimpleGraph Y} (f : H ≃g J) (k :
    X → ℕ) (l : Y → ℕ) (same : ∀ i, k i = l (f i)) : attach H k ≃g attach J l where
  toEquiv := Equiv.sumCongr f.toEquiv (Equiv.sigmaCongr f.toEquiv (fun i => finCongr (same i)))
  map_rel_iff' := by
    intro a b; cases a <;> cases b <;> first | exact f.map_rel_iff | exact f.injective.eq_iff | rfl

/-- **Finite reconstructed graph.** Attach the computed leaves to the computed core. The
vertex labels are maximal finite cliques and numbered slots, so no vertex identification
with the original input is assumed.

Source: D. J. Ross and F. Harary, *The square of a tree*, Bell System Tech. J. 39 (1960), 641–647 (not read; unverified); A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1](https://arxiv.org/pdf/0912.2291v1#page=1); finite candidate derived here. -/
@[expose] public def rebuild (G : SimpleGraph V) [DecidableRel G.Adj] := attach (tableCore G)
    (leafCount G)

private noncomputable def rebuildIso (G : SimpleGraph V) [DecidableRel G.Adj] :
    rebuild G ≃g candidate G := liftAttach (tableIso G) _ _ (leafCount_eq G)

/-- **Correctness of the finite reconstructed graph.** For a finite tree of order at least
three, the graph built from the enumerated cliques of its square is isomorphic to the tree.
In particular the slot multiplicities recover all vertices, not just the internal skeleton.

Source: D. J. Ross and F. Harary, *The square of a tree*, Bell System Tech. J. 39 (1960), 641–647 (not read; unverified); A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1, (1)](https://arxiv.org/pdf/0912.2291v1#page=1); finite reconstruction derived here. -/
public theorem rebuild_correct {T : SimpleGraph V} [DecidableRel T.square.Adj]
    (tree : T.IsTree) (big : 2 < Fintype.card V) : Nonempty (rebuild T.square ≃g T) := by
  obtain ⟨e⟩ := reconstructs tree (by simpa using big)
  exact ⟨(rebuildIso T.square).trans e⟩

/-- **Finite tree check.** Test connectivity and the edge count `m+1=n`. In particular the
empty graph on no vertices is not accepted as a tree.

Source: Mathlib, `SimpleGraph.isTree_iff_connected_and_card`; used in the recognition test for Ross–Harary as stated in A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1](https://arxiv.org/pdf/0912.2291v1#page=1). -/
@[expose] public def treeCheck (G : SimpleGraph V) [DecidableRel G.Adj] : Bool := decide
    (G.Connected ∧ G.edgeFinset.card + 1 = Fintype.card V)

private lemma tree_ok (G : SimpleGraph V) [DecidableRel G.Adj] : treeCheck G = true ↔ G.IsTree := by
  unfold treeCheck
  rw [decide_eq_true_eq, isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, G.edgeFinset_card]

/-- **Finite labeling test for a square.** Exhaustively search for a bijection from the
candidate labels to the input labels carrying adjacency-or-a-common-neighbor between
distinct vertices to input adjacency, in both directions. This is not a complexity bound.

Source: A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [definition of graph square, §1, p. 1](https://arxiv.org/pdf/0912.2291v1#page=1); finite certificate check. -/
@[expose] public def squareFits [Fintype W] [DecidableEq W] (H : SimpleGraph V) (G :
    SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] : Bool := decide (∃ f : V →
      W, (∀ a b, f a = f b → a = b) ∧ (∀ w, ∃ v, f v = w) ∧ ∀ a b, G.Adj (f a) (f b) ↔ a ≠ b ∧
        (H.Adj a b ∨ ∃ w, H.Adj a w ∧ H.Adj w b))

private lemma fits_ok [Fintype W] [DecidableEq W] (H : SimpleGraph V) (G :
    SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] : squareFits H G = true ↔
      Nonempty (H.square ≃g G) := by
  unfold squareFits; rw [decide_eq_true_eq]; constructor
  · rintro ⟨f, inj, onto, adj⟩
    exact ⟨{toEquiv := Equiv.ofBijective f ⟨fun _ _ => inj _ _, onto⟩, map_rel_iff' :=
      fun {a b} => adj a b}⟩
  · rintro ⟨f⟩; exact ⟨f, fun _ _ h => f.injective h, f.surjective, fun _ _ => f.map_rel_iff⟩

/-- **Recognize squares of finite trees.** At orders zero, one and two, test the input
itself for being a tree. At larger orders rebuild from the maximal-clique inventory and
check both treeness and the square against the input up to a bijection.

Source: D. J. Ross and F. Harary, *The square of a tree*, Bell System Tech. J. 39 (1960), 641–647 (not read; unverified); A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, p. 1, (1)](https://arxiv.org/pdf/0912.2291v1#page=1); exhaustive finite recognition derived here. -/
@[expose] public def recognize (G : SimpleGraph V) [DecidableRel G.Adj] : Bool := by
  let _ : DecidableRel (rebuild G).Adj := fun a b => by
    cases a <;> cases b <;> first
      | exact inferInstanceAs (Decidable (_ ≠ _ ∧ 1 < Finset.card (_ ∩ _)))
      | exact inferInstanceAs (Decidable (_ = _))
      | exact isFalse id
  exact if Fintype.card V ≤ 2 then treeCheck G else treeCheck (rebuild G) && squareFits
    (rebuild G) G

omit [Fintype V] [DecidableEq V] in
private lemma small_square [Finite V] {T : SimpleGraph V} (tree : T.IsTree) (small :
    Nat.card V ≤ 2) : T.square = T := by
  rw [small_top tree.connected small]
  ext x y
  change ((⊤ : SimpleGraph V).square.Adj x y) ↔ x ≠ y; exact ⟨fun h => h.1, fun h => ⟨h, Or.inl h⟩⟩

/-- **Correctness of tree-square recognition.** The Boolean test succeeds if and only if
there is an actual tree on the input vertex labels whose square equals the given graph.
The constructed core and multiplicities do not assume such a tree in advance.

Source: D. J. Ross and F. Harary, *The square of a tree*, Bell System Tech. J. 39 (1960), 641–647 (not read; unverified); A. Adamaszek and M. Adamaszek, *Uniqueness of graph square roots of girth six*, arXiv:0912.2291v1 (2009), [§1, statement (1), p. 1](https://arxiv.org/pdf/0912.2291v1#page=1); certificate equivalence derived here. -/
public theorem recognize_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    recognize G = true ↔ ∃ T : SimpleGraph V, T.IsTree ∧ T.square = G := by
  unfold recognize; dsimp only; split
  · rename_i size; rw [tree_ok]; have small : Nat.card V ≤ 2 := by simpa using size
    exact ⟨fun t => ⟨G, t, small_square t small⟩, fun ⟨T, t, eq⟩ =>
      ((small_square t small).symm.trans eq) ▸ t⟩
  · rename_i size
    have big : 2 < Nat.card V := by simpa using Nat.lt_of_not_ge size
    rw [Bool.and_eq_true, tree_ok, fits_ok, root_iff_candidate G big]
    let e := rebuildIso G; refine and_congr e.isTree_iff ?_; constructor
    · rintro ⟨f⟩; exact ⟨(lift_square e).symm.trans f⟩
    · rintro ⟨f⟩; exact ⟨(lift_square e).trans f⟩

end Table
end SimpleGraph.TreeSquareRoot
