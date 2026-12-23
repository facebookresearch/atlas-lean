/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

/-!
# Cutting the incoming edges of reticulations

Numbering the reticulations and ordering their two parents gives a marked forest. Reachability is
tested in the cut forest and on its restored edges. Forgetting the marks has multiplicity $k!2^k$.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation

namespace NormalForest

open Relation
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Digraph.SecondNeighborhood

variable {V M : Type*}

/-- Restore the named edges to the cut graph. -/
def restore (F : Digraph V) (src dst : M → V) : Digraph V where
  Adj a b := F.Adj a b ∨ ∃ i, a = src i ∧ b = dst i

/-- Two restored edges may be used in succession if the intervening segment is in `F`. -/
def follows (F : Digraph V) (src dst : M → V) (i j : M) : Prop :=
  ReflTransGen F.Adj (dst i) (src j)

private theorem purePath {F : Digraph V} {src dst : M → V} {a b : V}
    (h : ReflTransGen F.Adj a b) : ReflTransGen (restore F src dst).Adj a b :=
  ReflTransGen.mono (fun _ _ e => Or.inl e) _ _ h

private theorem markChain {F : Digraph V} {src dst : M → V} {i j : M}
    (h : ReflTransGen (follows F src dst) i j) :
    TransGen (restore F src dst).Adj (src i) (dst j) := by
  induction h with
  | refl => exact .single (.inr ⟨i, rfl, rfl⟩)
  | @tail u v _ huv ih => exact (ih.trans_left (purePath huv)).tail (.inr ⟨v, rfl, rfl⟩)

/-- A positive walk either stays in the forest, or has a first and last restored edge. -/
theorem restoredPath {F : Digraph V} {src dst : M → V} {a b : V} :
    TransGen (restore F src dst).Adj a b ↔ TransGen F.Adj a b ∨
      ∃ i j, ReflTransGen F.Adj a (src i) ∧ ReflTransGen (follows F src dst) i j ∧
        ReflTransGen F.Adj (dst j) b := by
  constructor
  · intro h
    induction h with
    | single e =>
      rcases e with f | ⟨i, rfl, rfl⟩
      · exact .inl (.single f)
      · exact .inr ⟨i, i, .refl, .refl, .refl⟩
    | tail _ e ih =>
      rcases ih with f | ⟨i, j, hi, hij, hj⟩
      · rcases e with g | ⟨j, rfl, rfl⟩
        · exact .inl (f.tail g)
        · exact .inr ⟨j, j, f.to_reflTransGen, .refl, .refl⟩
      · rcases e with g | ⟨t, rfl, rfl⟩
        · exact .inr ⟨i, j, hi, hij, hj.tail g⟩
        · exact .inr ⟨i, t, hi, hij.tail hj, .refl⟩
  · rintro (f | ⟨i, j, hi, hij, hj⟩)
    · exact TransGen.mono (fun _ _ e => Or.inl e) _ _ f
    · exact ((markChain hij).trans_right (purePath hi)).trans_left (purePath hj)

/-- All new cycles are visible in the finite relation on restored edges. -/
theorem restoredAcyclic {F : Digraph V} {src dst : M → V} :
    (restore F src dst).IsAcyclic ↔ F.IsAcyclic ∧ ∀ i, ¬ TransGen (follows F src dst) i i := by
  constructor
  · intro h
    refine ⟨Digraph.isAcyclic_of_le (fun _ _ e => Or.inl e) h, ?_⟩
    intro i cycle
    obtain ⟨j, before, last⟩ := TransGen.tail'_iff.mp cycle
    exact h _ ((markChain before).trans_left (purePath last))
  · rintro ⟨forest, noCycle⟩ a ha
    rcases restoredPath.mp ha with pure | ⟨i, j, hi, hij, hj⟩
    · exact forest _ pure
    · exact noCycle i (TransGen.trans_right hij (.single (hj.trans hi)))

/-- In a network all targets with distinct parents have in-degree two. -/
theorem reticulation_of_parents [Finite V] {G : Digraph V} {r u v w : V}
    (h : IsNetwork G r) (hu : G.Adj u v) (hw : G.Adj w v) (hne : u ≠ w) :
    IsReticulation G v := by
  have hcard : 2 ≤ inDegree G v := by
    let e : Fin 2 ↪ {a : V // G.Adj a v} :=
      ⟨![⟨u, hu⟩, ⟨w, hw⟩], by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all⟩
    simpa [inDegree] using Nat.card_le_card_of_injective _ e.injective
  by_cases hr : v = r
  · subst v
    rw [h.2.2.1] at hcard
    omega
  · rcases h.2.2.2.2 v hr with ⟨h1, -⟩ | ⟨h2, -⟩
    · omega
    · exact h2

/-- In a tree-child network it suffices to test reachability between the two
parents of each reticulation. -/
theorem normal_iff_parents [Finite V] {G : Digraph V} {r : V} :
    IsNormal G r ↔ IsTreeChild G r ∧ ∀ u v w, IsReticulation G v → G.Adj u v → G.Adj w v →
      u ≠ w → ¬ TransGen G.Adj u w := by
  constructor
  · rintro ⟨tc, normal⟩
    refine ⟨tc, ?_⟩
    intro u v w _ huv hwv _ path
    obtain ⟨t, hut, htw⟩ := TransGen.head'_iff.mp path
    exact normal u v t huv hut (TransGen.trans_right htw (.single hwv))
  · rintro ⟨tc, parents⟩
    refine ⟨tc, ?_⟩
    intro u v t huv hut htv
    obtain ⟨w, htw, hwv⟩ := TransGen.tail'_iff.mp htv
    have huw : TransGen G.Adj u w := (TransGen.single hut).trans_left htw
    by_cases heq : u = w
    · exact tc.1.1 u (heq ▸ huw)
    · exact parents u v w (reticulation_of_parents tc.1 huv hwv heq) huv hwv heq huw

/-- The ordinary edges, after cutting all incoming edges of reticulations. -/
def cut [Finite V] (G : Digraph V) : Digraph V where
  Adj a b := G.Adj a b ∧ ¬ IsReticulation G b

/-- A numbering of the reticulations and an ordering of the two parents of each. -/
abbrev Marking [Finite V] (G : Digraph V) (k : ℕ) :=
  Σ e : Fin k ≃ {v : V // IsReticulation G v},
    ∀ i : Fin k, Fin 2 ≃ {v : V // G.Adj v (e i).1}

private theorem orderings [Finite V] (n : ℕ) (hn : Nat.card V = n) :
    Nat.card (Fin n ≃ V) = n.factorial := by
  classical
  let fintypeV := Fintype.ofFinite V
  have hv : Fintype.card V = n := by simpa only [Nat.card_eq_fintype_card] using hn
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivFinOfCardEq hv).symm,
    Fintype.card_fin]

/-- The multiplicity lost on forgetting the parent marks. -/
theorem card_marking [Finite V] (G : Digraph V) {k : ℕ} (hk : reticulationCount G = k) :
    Nat.card (Marking G k) = k.factorial * 2 ^ k := by
  classical
  let labels := Fintype.ofFinite (Fin k ≃ {v : V // IsReticulation G v})
  rw [Nat.card_sigma]
  have h (e : Fin k ≃ {v : V // IsReticulation G v}) :
      Nat.card (∀ i : Fin k, Fin 2 ≃ {v : V // G.Adj v (e i).1}) = 2 ^ k := by
    rw [Nat.card_pi]
    simp_rw [fun i => orderings 2 (show inDegree G (e i).1 = 2 from (e i).2)]
    simp
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, orderings k hk, Nat.cast_id]

/-- Restored edges run from a numbered parent to its numbered reticulation. -/
def src [Finite V] {G : Digraph V} {k : ℕ} (m : Marking G k) (i : Fin k × Fin 2) : V :=
  (m.2 i.1 i.2).1

/-- Target of a restored edge. -/
def dst [Finite V] {G : Digraph V} {k : ℕ} (m : Marking G k) (i : Fin k × Fin 2) : V :=
  (m.1 i.1).1

/-- Cutting and reattaching at the marked parents recovers the original adjacency relation. -/
theorem restore_cut [Finite V] (G : Digraph V) {k : ℕ} (m : Marking G k) :
    restore (cut G) (src m) (dst m) = G := by
  ext a b
  constructor
  · rintro (⟨hab, -⟩ | ⟨⟨i, j⟩, rfl, rfl⟩)
    · exact hab
    · exact (m.2 i j).2
  · intro hab
    by_cases h : IsReticulation G b
    · obtain ⟨i, hi⟩ := m.1.surjective ⟨b, h⟩
      have hbi := congrArg Subtype.val hi
      obtain ⟨j, hj⟩ := (m.2 i).surjective ⟨a, hbi.symm ▸ hab⟩
      exact .inr ⟨(i, j), (congrArg Subtype.val hj).symm, hbi.symm⟩
    · exact .inl ⟨hab, h⟩

/-- Positive reachability between parents, computed solely from the cut forest and its marks. -/
def between (F : Digraph V) (p d : M → V) (a b : V) : Prop :=
  TransGen F.Adj a b ∨ ∃ i j, ReflTransGen F.Adj a (p i) ∧
    ReflTransGen (follows F p d) i j ∧ ReflTransGen F.Adj (d j) b

/-- A tree-child network is normal exactly when no pair of its marked parents is comparable. -/
theorem normal_iff_cut [Finite V] {G : Digraph V} {r : V} {k : ℕ} (m : Marking G k)
    (ht : IsTreeChild G r) : IsNormal G r ↔ ∀ i s t, s ≠ t →
      ¬ between (cut G) (src m) (dst m) (src m (i, s)) (src m (i, t)) := by
  have path (a b : V) : between (cut G) (src m) (dst m) a b ↔ TransGen G.Adj a b := by
    calc
      _ ↔ TransGen (restore (cut G) (src m) (dst m)).Adj a b := restoredPath.symm
      _ ↔ _ := by rw [restore_cut]
  rw [normal_iff_parents, and_iff_right ht]
  simp only [path]
  constructor
  · intro h i s t hst
    exact h _ _ _ (m.1 i).2 (m.2 i s).2 (m.2 i t).2
      (fun e => hst ((m.2 i).injective (Subtype.ext e)))
  · intro h u v w hv huv hwv hne
    obtain ⟨i, hi⟩ := m.1.surjective ⟨v, hv⟩
    have hvi := congrArg Subtype.val hi
    obtain ⟨s, hs⟩ := (m.2 i).surjective ⟨u, hvi.symm ▸ huv⟩
    obtain ⟨t, ht'⟩ := (m.2 i).surjective ⟨w, hvi.symm ▸ hwv⟩
    have hsu : src m (i, s) = u := congrArg Subtype.val hs
    have htw : src m (i, t) = w := congrArg Subtype.val ht'
    rw [← hsu, ← htw] at hne ⊢
    exact h i s t (fun eq => hne (eq ▸ rfl))

/-- Each vertex belongs to exactly one tree left by the cuts. Its root is the network root
or one of the reticulations. -/
theorem unique_cut_root [Finite V] {G : Digraph V} {r : V} (h : IsNetwork G r) (v : V) :
    ∃! q : {x // x = r ∨ IsReticulation G x}, ReflTransGen (cut G).Adj q.val v := by
  have noPar (q : {x // x = r ∨ IsReticulation G x}) (u : V) : ¬ (cut G).Adj u q := by
    rintro ⟨e, hn⟩
    rcases q.2 with eq | hr
    · have inhabit : Nonempty {a : V // G.Adj a r} := ⟨⟨u, eq ▸ e⟩⟩
      exact Nat.ne_of_gt (Nat.card_pos (α := {a : V // G.Adj a r})) h.2.2.1
    · exact hn hr
  induction v using (Digraph.isAcyclic_iff_wellFounded.mp h.1).induction with
  | h v ih =>
    by_cases hv : v = r ∨ IsReticulation G v
    · refine ⟨⟨v, hv⟩, .refl, ?_⟩
      intro q reach
      rcases reflTransGen_iff_eq_or_transGen.mp reach with eq | strict
      · exact Subtype.ext eq.symm
      · obtain ⟨p, -, e⟩ := TransGen.tail'_iff.mp strict
        exact (noPar ⟨v, hv⟩ p e).elim
    · have hnr : v ≠ r := fun eq => hv (.inl eq)
      have hn : ¬ IsReticulation G v := fun hr => hv (.inr hr)
      have h1 : inDegree G v = 1 := by
        rcases h.2.2.2.2 v hnr with ⟨hd, -⟩ | ⟨hd, -⟩
        · exact hd
        · exact (hn hd).elim
      obtain ⟨⟨p, ep⟩, only⟩ := Nat.card_eq_one_iff_exists.mp h1
      obtain ⟨q, hq, uq⟩ := ih p ep
      refine ⟨q, hq.tail ⟨ep, hn⟩, ?_⟩
      intro t ht
      rcases reflTransGen_iff_eq_or_transGen.mp ht with heq | strict
      · exact (hv (heq ▸ t.2)).elim
      · obtain ⟨w, htw, e⟩ := TransGen.tail'_iff.mp strict
        have hw : w = p := congrArg Subtype.val (only ⟨w, e.1⟩)
        exact uq t (hw ▸ htw)

/-- The normal networks on `Fin n` together with auxiliary edge names. -/
abbrev Marked (k n : ℕ) :=
  Σ q : {p : Digraph (Fin n) × Fin n // IsNormal p.1 p.2 ∧ reticulationCount p.1 = k},
    Marking q.1.1 k

/-- Marking does not change the count except for the explicit finite multiplicity. -/
theorem card_marked (k n : ℕ) :
    Nat.card (Marked k n) = vertexLabelledNormalCount k n * (k.factorial * 2 ^ k) := by
  classical
  let graphs : Finite (Digraph (Fin n)) := Finite.of_injective Digraph.Adj Digraph.adj_injective
  let base := {p : Digraph (Fin n) × Fin n // IsNormal p.1 p.2 ∧ reticulationCount p.1 = k}
  let elements := Fintype.ofFinite base
  change Nat.card ((q : base) × Marking q.1.1 k) = Nat.card base * _
  rw [Nat.card_sigma]
  simp only [fun q : base => card_marking q.1.1 q.2.2, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, Nat.card_eq_fintype_card]

/-- Data retained after cutting the two incoming reticulation edges. -/
@[ext] structure Code (V : Type*) (k : ℕ) where
  /-- Ordinary edges, with the two incoming edges of each reticulation removed. -/
  forest : Digraph V
  /-- Original root of the network. -/
  root : V
  /-- Vertex carrying each reticulation index. -/
  ret : Fin k → V
  /-- The two ordered parents assigned to each reticulation index. -/
  par : Fin k → Fin 2 → V

/-- Two codes agree if all forest, root and marking data agree. -/
add_decl_doc Code.ext

/-- Equality of codes is equivalent to equality of the four fields. -/
add_decl_doc Code.ext_iff

/-- Read the data of a marked normal network. -/
def encode {k n : ℕ} (q : Marked k n) : Code (Fin n) k where
  forest := cut q.1.1.1
  root := q.1.1.2
  ret i := (q.2.1 i).1
  par i j := (q.2.2 i j).1

/-- Assemble all edges of a code. -/
def Code.graph {k : ℕ} (c : Code V k) : Digraph V :=
  restore c.forest (fun i : Fin k × Fin 2 => c.par i.1 i.2) (fun i => c.ret i.1)

private theorem graph_encode {k n : ℕ} (q : Marked k n) : (encode q).graph = q.1.1.1 :=
  restore_cut _ _

/-- The forest with its marks determines the complete labelled network and the marking. -/
theorem encode_injective {k n : ℕ} : Function.Injective (@encode k n) := by
  rintro ⟨⟨⟨G, r⟩, h⟩, e, ps⟩ ⟨⟨⟨G', r'⟩, h'⟩, e', ps'⟩ eq
  have hg := congrArg Code.graph eq
  simp only [graph_encode] at hg
  have hr := congrArg Code.root eq
  change G = G' at hg
  change r = r' at hr
  subst G' r'
  have he : e = e' := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact congrFun (congrArg Code.ret eq) i
  subst e'
  have hp : ps = ps' := by
    funext i
    apply Equiv.ext
    intro j
    apply Subtype.ext
    exact congrFun (congrFun (congrArg Code.par eq) i) j
  subst ps'
  rfl

/-- Local degrees in the restored adjacency table; no reachability tests are needed here. -/
structure Code.Degrees [Finite V] {k : ℕ} (c : Code V k) : Prop where
  /-- Nothing enters the root. -/
  rootIn : inDegree c.graph c.root = 0
  /-- Exactly two edges leave the root. -/
  rootOut : outDegree c.graph c.root = 2
  /-- Each other vertex is a leaf, an ordinary tree vertex or a reticulation. -/
  ordinary (v : V) (h : v ≠ c.root) :
    (inDegree c.graph v = 1 ∧ (outDegree c.graph v = 0 ∨ outDegree c.graph v = 2)) ∨
      (inDegree c.graph v = 2 ∧ outDegree c.graph v = 1)

/-- A finite acyclic graph obeying the local degree conditions is automatically rooted. -/
theorem network_of_degrees [Finite V] {k : ℕ} {c : Code V k}
    (h : c.Degrees) (acyclic : c.graph.IsAcyclic) : IsNetwork c.graph c.root := by
  refine ⟨acyclic, ?_, h.rootIn, h.rootOut, h.ordinary⟩
  intro v
  induction v using (Digraph.isAcyclic_iff_wellFounded.mp acyclic).induction with
  | h v ih =>
    by_cases hr : v = c.root
    · subst v
      exact .refl
    · have hd : 0 < inDegree c.graph v := by
        rcases h.ordinary v hr with ⟨d, -⟩ | ⟨d, -⟩ <;> omega
      obtain ⟨⟨p, ep⟩⟩ := (Nat.card_pos_iff.mp hd).1
      exact (ih p ep).tail ep

/-- Forest admissibility. The only reachability tests are in the forest and on the edge indices;
all remaining tests use the local degrees or adjacency of a single vertex. -/
structure Code.Candidate [Finite V] {k : ℕ} (c : Code V k) : Prop where
  /-- Different reticulation names denote different vertices. -/
  retInj : Function.Injective c.ret
  /-- Each reticulation has distinct left and right parents. -/
  parInj (i : Fin k) : Function.Injective (c.par i)
  /-- All incoming reticulation edges have been cut. -/
  removed (u : V) (i : Fin k) : ¬ c.forest.Adj u (c.ret i)
  /-- Exactly the numbered vertices have two incoming edges after restoration. -/
  two {v : V} : IsReticulation c.graph v ↔ ∃ i, c.ret i = v
  /-- The restored graph has the prescribed degrees. -/
  degrees : c.Degrees
  /-- Each vertex that has children retains a child after the cuts. -/
  ordinaryChild (v : V) (hv : outDegree c.graph v ≠ 0) : ∃ w, c.forest.Adj v w
  /-- The cut graph has no directed cycle. -/
  forestDAG : c.forest.IsAcyclic
  /-- No cycle uses a restored edge. -/
  indexDAG (i : Fin k × Fin 2) :
    ¬ TransGen (follows c.forest (fun j => c.par j.1 j.2) (fun j => c.ret j.1)) i i

/-- A candidate with no shortcuts when the edges are restored. -/
structure Code.Feasible [Finite V] {k : ℕ} (c : Code V k) : Prop extends Code.Candidate c where
  /-- The parents of each reticulation are incomparable after the marked edges are restored. -/
  separate (i : Fin k) (s t : Fin 2) (hst : s ≠ t) :
    ¬ between c.forest (fun j : Fin k × Fin 2 => c.par j.1 j.2) (fun j => c.ret j.1)
      (c.par i s) (c.par i t)

/-- The cut forest of a marked normal network satisfies the restoration tests. -/
theorem feasible_encode {k n : ℕ} (q : Marked k n) : (encode q).Feasible := by
  have hn := q.1.2.1
  have nw := hn.1.1
  have dag : (encode q).graph.IsAcyclic := graph_encode q ▸ nw.1
  refine ⟨⟨fun _ _ e => q.2.1.injective (Subtype.ext e),
    fun i _ _ e => (q.2.2 i).injective (Subtype.ext e),
    fun _ i e => e.2 (q.2.1 i).2, ?_, ?_, ?_,
    (restoredAcyclic.mp dag).1, (restoredAcyclic.mp dag).2⟩, ?_⟩
  · intro v
    rw [graph_encode]
    constructor
    · intro hv
      obtain ⟨i, hi⟩ := q.2.1.surjective ⟨v, hv⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (q.2.1 i).2
  · have rootEq : (encode q).root = q.1.1.2 := rfl
    constructor
    · simpa only [graph_encode, rootEq] using nw.2.2.1
    · simpa only [graph_encode, rootEq] using nw.2.2.2.1
    · simpa only [graph_encode, rootEq] using nw.2.2.2.2
  · intro v hv
    rw [graph_encode] at hv
    exact hn.1.2 v hv
  · exact (normal_iff_cut q.2 hn.1).mp hn

/-- Cutting a restored candidate recovers the stored forest without adding an edge. -/
theorem cut_graph [Finite V] {k : ℕ} {c : Code V k} (ok : c.Candidate) :
    cut c.graph = c.forest := by
  ext u v
  constructor
  · rintro ⟨huv | ⟨⟨i, j⟩, -, rfl⟩, hn⟩
    · exact huv
    · exact (hn (ok.two.2 ⟨i, rfl⟩)).elim
  · intro huv
    refine ⟨Or.inl huv, ?_⟩
    intro hv
    obtain ⟨i, rfl⟩ := ok.two.1 hv
    exact ok.removed _ _ huv

/-- The parents of a restored reticulation are exactly its two named parents. -/
theorem parent_iff [Finite V] {k : ℕ} {c : Code V k} (ok : c.Feasible) {u : V}
    {i : Fin k} : c.graph.Adj u (c.ret i) ↔ ∃ j, c.par i j = u := by
  constructor
  · rintro (h | ⟨⟨i', j⟩, rfl, eq⟩)
    · exact (ok.removed _ _ h).elim
    · exact ⟨j, ok.retInj eq ▸ rfl⟩
  · rintro ⟨j, rfl⟩
    exact Or.inr ⟨(i, j), rfl, rfl⟩

/-- Recover the reticulation and parent numberings from a feasible code. -/
noncomputable def markingOf [Finite V] {k : ℕ} {c : Code V k} (ok : c.Feasible) :
    Marking c.graph k := by
  let e : Fin k ≃ {v // IsReticulation c.graph v} := Equiv.ofBijective
    (fun i => ⟨c.ret i, ok.two.2 ⟨i, rfl⟩⟩)
    ⟨fun _ _ eq => ok.retInj (congrArg Subtype.val eq), fun ⟨v, hv⟩ => by
      obtain ⟨i, hi⟩ := ok.two.mp hv
      exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨e, fun i => Equiv.ofBijective
    (fun j => (⟨c.par i j, (parent_iff ok (i := i)).2 ⟨j, rfl⟩⟩ : {v // c.graph.Adj v (e i).1}))
    ⟨fun _ _ eq => ok.parInj i (congrArg Subtype.val eq), ?_⟩⟩
  rintro ⟨v, hv⟩
  obtain ⟨j, hj⟩ := (parent_iff ok (i := i)).1 hv
  exact ⟨j, Subtype.ext hj⟩

/-- Restore a feasible marked forest to its marked normal network. -/
noncomputable def decode {k n : ℕ} (c : Code (Fin n) k) (ok : c.Feasible) :
    Marked k n := by
  have ac : c.graph.IsAcyclic := restoredAcyclic.mpr ⟨ok.forestDAG, ok.indexDAG⟩
  have tc : IsTreeChild c.graph c.root := by
    refine ⟨network_of_degrees ok.degrees ac, ?_⟩
    intro v hv
    obtain ⟨w, hw⟩ := ok.ordinaryChild v hv
    rw [← cut_graph ok.toCandidate] at hw
    exact ⟨w, hw⟩
  have norm : IsNormal c.graph c.root := by
    apply (normal_iff_cut (markingOf ok) tc).2
    intro i s t hst
    change ¬ between (cut c.graph) (fun j : Fin k × Fin 2 => c.par j.1 j.2)
      (fun j => c.ret j.1) (c.par i s) (c.par i t)
    rw [cut_graph ok.toCandidate]
    exact ok.separate i s t hst
  have num : reticulationCount c.graph = k :=
    (Nat.card_congr (markingOf ok).1.symm).trans (Nat.card_fin k)
  exact ⟨⟨(c.graph, c.root), norm, num⟩, markingOf ok⟩

/-- Cutting the incoming edges gives a bijection onto the admissible marked forests. -/
noncomputable def markedForestEquiv (k n : ℕ) : Marked k n ≃ {c : Code (Fin n) k // c.Feasible} :=
  Equiv.ofBijective (fun q => ⟨encode q, feasible_encode q⟩)
    ⟨fun _ _ e => encode_injective (congrArg Subtype.val e), by
      rintro ⟨c, ok⟩
      refine ⟨decode c ok, Subtype.ext ?_⟩
      apply Code.ext
      · exact cut_graph ok.toCandidate
      · rfl
      · rfl
      · rfl⟩

/-- The labelled forest count with ordered marks. -/
theorem card_feasible (k n : ℕ) :
    Nat.card {c : Code (Fin n) k // c.Feasible} =
      vertexLabelledNormalCount k n * (k.factorial * 2 ^ k) :=
  (Nat.card_congr (markedForestEquiv k n).symm).trans (card_marked k n)

/-- Restoration of an admissible code satisfies the rooted binary network laws. -/
theorem Code.Candidate.network [Finite V] {k : ℕ} {c : Code V k} (h : c.Candidate) :
    IsNetwork c.graph c.root :=
  network_of_degrees h.degrees (restoredAcyclic.mpr ⟨h.forestDAG, h.indexDAG⟩)

/-- Cutting the restored graph recovers exactly the original forest edges. -/
theorem Code.Candidate.cut_eq [Finite V] {k : ℕ} {c : Code V k} (h : c.Candidate) :
    cut c.graph = c.forest := cut_graph h

end NormalForest

end Domains.Biology.Phylogenetics.FewReticulation
