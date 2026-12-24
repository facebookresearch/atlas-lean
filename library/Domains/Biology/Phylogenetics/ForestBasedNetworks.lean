/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.Branching
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Forest-based phylogenetic networks

All spanning subgraphs have the same vertex type. A subdivision forest has at least two
components, including isolated leaves; discarded arcs must cross between them. Degrees are not
implicitly reduced: in particular a tree vertex of a semi-binary network may have one child.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.ForestBasedNetworks

open SimpleGraph Relation

variable {V : Type*}

/-- For a directed graph `D`, a root has no incoming arc.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §2,
https://doi.org/10.1007/s11538-022-01081-9. -/
def IsRoot (D : Digraph V) (v : V) : Prop := ∀ u, ¬ D.Adj u v

/-- For a directed graph `D`, a sink has no outgoing arc. In a semi-binary network these are
its leaves; in a directed forest this includes each isolated one-vertex component.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §§2–3,
https://doi.org/10.1007/s11538-022-01081-9. -/
def IsSink (D : Digraph V) (v : V) : Prop := ∀ w, ¬ D.Adj v w

/-- A hybrid vertex has at least two distinct parents; in a semi-binary network it has exactly
two parents and exactly one child.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §2,
https://doi.org/10.1007/s11538-022-01081-9. -/
def IsHybrid (D : Digraph V) (v : V) : Prop :=
  ∃ a b, a ≠ b ∧ D.Adj a v ∧ D.Adj b v

/-- On a finite vertex type, a network on its sink set is a connected directed acyclic graph
with at least one root. Except in the isolated one-vertex tree, each root has at least two
distinct children. Each hybrid has exactly two parents and exactly one child. Adjacency is a
relation, so there are no parallel arcs. The isolated taxon is both a root and a leaf.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §2,
https://doi.org/10.1007/s11538-022-01081-9. -/
structure IsNetwork (N : Digraph V) : Prop where
  finite : Finite V
  acyclic : N.IsAcyclic
  connected : (fromRel N.Adj).Connected
  root : ∃ r, IsRoot N r
  rootBranches : ∀ r, IsRoot N r → (∀ v, v = r) ∨ ∃ a b, a ≠ b ∧ N.Adj r a ∧ N.Adj r b
  semiBinary : ∀ v, IsHybrid N v →
    (∃ a b, a ≠ b ∧ ∀ u, N.Adj u v ↔ u = a ∨ u = b) ∧ ∃! w, N.Adj v w

/-- A network on a specified leaf set `X` is a finite network whose sinks are exactly the
members of `X`. It can have multiple roots; the source reserves “phylogenetic network” for a
single-root network, including the isolated singleton tree.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §2,
https://doi.org/10.1007/s11538-022-01081-9. -/
structure NetworkOn (X : Set V) extends Digraph V where
  valid : IsNetwork toDigraph
  leafSet : ∀ v, IsSink toDigraph v ↔ v ∈ X

/-- In a binary network, each non-hybrid non-leaf (root or tree vertex) has exactly two children.
The semi-binary conditions are included, not inferred from this degree condition.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §2,
https://doi.org/10.1007/s11538-022-01081-9. -/
structure IsBinaryNetwork (N : Digraph V) : Prop extends IsNetwork N where
  binary : ∀ v, ¬ IsHybrid N v → ¬ IsSink N v →
    ∃ a b, a ≠ b ∧ ∀ w, N.Adj v w ↔ w = a ∨ w = b

/-- A directed forest has no directed cycle, its underlying simple graph has no cycle, each vertex
has at most one parent, and there are vertices in different components. On a finite vertex type
these conditions say that there are at least two components, each a tree directed from its root.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §2,
https://doi.org/10.1007/s11538-022-01081-9. -/
structure IsDirectedForest (F : Digraph V) : Prop where
  acyclic : F.IsAcyclic
  undirected : (fromRel F.Adj).IsAcyclic
  parent : ∀ ⦃a b v⦄, F.Adj a v → F.Adj b v → a = b
  separated : ∃ u v, ¬ (fromRel F.Adj).Reachable u v

/-- A subdivision forest `F` of a network `N` is a spanning directed forest contained in `N`,
with the same leaves, such that every omitted arc joins different components of `F`.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §3,
https://doi.org/10.1007/s11538-022-01081-9. -/
structure IsSubdivisionForest (N F : Digraph V) : Prop extends IsDirectedForest F where
  sub : F ≤ N
  leaves : ∀ v, IsSink F v ↔ IsSink N v
  contact : ∀ ⦃u v⦄, N.Adj u v → ¬ F.Adj u v → ¬ (fromRel F.Adj).Reachable u v

/-- A network is forest-based when it has a subdivision forest on the same vertices.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §3,
https://doi.org/10.1007/s11538-022-01081-9. -/
def IsForestBased (N : Digraph V) : Prop := ∃ F, IsSubdivisionForest N F

/-- A finite network is proper forest-based if it has at least two roots and has a subdivision
forest with exactly as many roots as the network. Suppression does not change the component count.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §3,
https://doi.org/10.1007/s11538-022-01081-9. -/
def IsProperForestBased (N : Digraph V) : Prop :=
  2 ≤ Nat.card {r // IsRoot N r} ∧ ∃ F, IsSubdivisionForest N F ∧
    Nat.card {r // IsRoot F r} = Nat.card {r // IsRoot N r}

private theorem not_sink_iff {D : Digraph V} {v : V} : ¬ IsSink D v ↔ ∃ w, D.Adj v w := by
  classical
  simp [IsSink]

private theorem leaves_iff {F N : Digraph V} (h : F ≤ N) :
    (∀ v, IsSink F v ↔ IsSink N v) ↔ (∀ v, ¬ IsSink N v → ∃ w, F.Adj v w) := by
  constructor
  · exact fun hs v hv => not_sink_iff.mp fun hf => hv ((hs v).mp hf)
  · intro hs v
    exact ⟨fun hf => Classical.byContradiction fun hn => (not_sink_iff.mpr (hs v hn)) hf,
      fun hn w hw => hn w (h hw)⟩

private theorem contact_criterion (N : Digraph V) :
    IsForestBased N ↔ ∃ I ≤ N, IsDirectedForest (N \ I) ∧
      (∀ ⦃u v⦄, I.Adj u v → ¬ (fromRel (N \ I).Adj).Reachable u v) ∧
      ∀ v, ¬ IsSink N v → ∃ w, (N \ I).Adj v w := by
  classical
  constructor
  · rintro ⟨F, h⟩
    have he : N \ (N \ F) = F := by
      ext u v
      simp only [Digraph.sdiff_adj]
      exact ⟨fun ⟨hn, hc⟩ => Classical.byContradiction fun hf => hc ⟨hn, hf⟩,
        fun hf => ⟨h.sub hf, fun hh => hh.2 hf⟩⟩
    refine ⟨N \ F, sdiff_le, ?_⟩
    rw [he]
    exact ⟨h.toIsDirectedForest, fun _ _ ha => h.contact ha.1 ha.2,
      (leaves_iff h.sub).mp h.leaves⟩
  · rintro ⟨I, _, hf, hc, hl⟩
    exact ⟨N \ I, hf, sdiff_le, (leaves_iff sdiff_le).mpr hl, fun _ _ hn hneg =>
      hc (Classical.byContradiction fun hi => hneg ⟨hn, hi⟩)⟩

private theorem shadow_mono {P F : Digraph V} (hp : P ≤ F) : fromRel P.Adj ≤ fromRel F.Adj :=
  fun _ _ h => ⟨h.1, h.2.imp (fun e => hp e) (fun e => hp e)⟩

private theorem downward_wf [Finite V] {D : Digraph V} (hd : D.IsAcyclic) :
    WellFounded (fun a b => D.Adj b a) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := hd.exists_isTopologicalOrder
  exact Subrelation.wf (r := fun a b => Fintype.card V - (σ a).val < Fintype.card V - (σ b).val)
    (fun {a b} h => by have hh : (σ b).val < (σ a).val := hσ h; have := (σ a).isLt; omega)
    (measure (fun a => Fintype.card V - (σ a).val)).wf

private theorem terminal_exists [Finite V] {P : Digraph V} (hP : P.IsAcyclic) (u : V) :
    ∃ x, IsSink P x ∧ ReflTransGen P.Adj u x := by
  induction u using (downward_wf hP).induction with
  | h u ih =>
    by_cases hu : IsSink P u
    · exact ⟨u, hu, .refl⟩
    obtain ⟨v, huv⟩ := not_sink_iff.mp hu
    obtain ⟨x, hx, hvx⟩ := ih v huv
    exact ⟨x, hx, .head huv hvx⟩

private theorem pathForest_exists {N F : Digraph V} (hf : IsSubdivisionForest N F) :
    ∃ P, IsSubdivisionForest N P ∧ N.IsBranching P := by
  classical
  let P : Digraph V := ⟨fun u v => ∃ hv : ∃ w, F.Adj u w, v = hv.choose⟩
  have hPF : P ≤ F := by rintro u v ⟨h, rfl⟩; exact h.choose_spec
  have hPN := hPF.trans hf.sub
  have hle := shadow_mono hPF
  have hl : ∀ v, IsSink P v ↔ IsSink N v := (leaves_iff hPN).mpr (by
    intro v hv
    have h := (leaves_iff hf.sub).mp hf.leaves v hv
    exact ⟨h.choose, h, rfl⟩)
  obtain ⟨u, v, huv⟩ := hf.separated
  refine ⟨P, ⟨⟨Digraph.isAcyclic_of_le (fun _ _ h => hPF h) hf.acyclic,
    hf.undirected.anti hle, fun _ _ _ h₁ h₂ => hf.parent (hPF h₁) (hPF h₂),
    u, v, fun h => huv (h.mono hle)⟩, hPN, hl, ?_⟩, hPN, ?_⟩
  · intro a b hn hnP hr
    by_cases hab : F.Adj a b
    · have hne : a ≠ b := fun h => hf.acyclic.irrefl b (h ▸ hab)
      have hs : (fromRel F.Adj).Adj a b := ⟨hne, Or.inl hab⟩
      have hb := (isAcyclic_iff_forall_adj_isBridge.mp hf.undirected hs).anti hle
      rcases (hb.reachable_iff_adj.mp hr).2 with h | h
      · exact hnP h
      · exact hf.acyclic a ((TransGen.single hab).tail (hPF h))
    · exact hf.contact hn hab (hr.mono hle)
  · rintro a b c ⟨h, rfl⟩ ⟨_, rfl⟩
    rfl

private theorem unique_sink_in_component [Finite V] {P N : Digraph V}
    (hf : IsSubdivisionForest N P) (hb : N.IsBranching P) (u : V) :
    ∃! x, (fromRel P.Adj).Reachable u x ∧ IsSink P x := by
  classical
  choose t ht hr using terminal_exists hf.acyclic
  have same : ∀ a b, P.Adj a b → t a = t b := by
    intro a b hab
    rcases ReflTransGen.total_of_right_unique hb.rightUnique (hr a) (.head hab (hr b)) with h | h
    · exact ((reflTransGen_iff_eq (ht a)).mp h).symm
    · exact (reflTransGen_iff_eq (ht b)).mp h
  have const : ∀ {v w}, (fromRel P.Adj).Reachable v w → t v = t w := by
    intro v w h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ edge ih =>
      rcases edge.2 with h | h
      · exact ih.trans (same _ _ h)
      · exact ih.trans (same _ _ h).symm
  have directed {v w} (h : ReflTransGen P.Adj v w) : (fromRel P.Adj).Reachable v w := by
    induction h with
    | refl => exact .refl _
    | tail _ edge ih =>
      have adj : (fromRel P.Adj).Adj _ _ :=
        ⟨fun e => hf.acyclic.irrefl _ (e ▸ edge), Or.inl edge⟩
      exact ih.trans adj.reachable
  refine ⟨t u, ⟨directed (hr u), ht u⟩, ?_⟩
  rintro x ⟨hx, hs⟩
  exact ((reflTransGen_iff_eq hs).mp (hr x)).symm.trans (const hx).symm

private theorem trivial_criterion [Finite V] (N : Digraph V) :
    (IsForestBased N ↔ ∃ F, IsSubdivisionForest N F ∧
      ∀ u, ∃! x, (fromRel F.Adj).Reachable u x ∧ IsSink F x) ∧
    (IsForestBased N ↔ ∃ P, IsSubdivisionForest N P ∧ N.IsBranching P) := by
  have paths : IsForestBased N ↔ ∃ P, IsSubdivisionForest N P ∧ N.IsBranching P :=
    ⟨fun ⟨_, hf⟩ => pathForest_exists hf, fun ⟨P, hf, _⟩ => ⟨P, hf⟩⟩
  refine ⟨⟨fun h => ?_, fun ⟨F, hf, _⟩ => ⟨F, hf⟩⟩, paths⟩
  obtain ⟨P, hf, hb⟩ := paths.mp h
  exact ⟨P, hf, hb |> unique_sink_in_component hf⟩

private theorem support_tree [Finite V] {N : Digraph V} (hN : N.IsAcyclic) {r : V}
    (hroot : ∀ v, IsRoot N v ↔ v = r) (h : IsForestBased N) :
    ∃ T ≤ N, T.IsRootedTree r ∧ ∀ v, IsSink T v ↔ IsSink N v := by
  classical
  obtain ⟨F, hf⟩ := h
  let T : Digraph V := ⟨fun u v => F.Adj u v ∨ (IsRoot F v ∧
    ∃ hp : ∃ p, N.Adj p v, u = hp.choose)⟩
  have hTN : T ≤ N := by
    rintro u v (huv | ⟨_, hp, rfl⟩)
    · exact hf.sub huv
    · exact hp.choose_spec
  have hu : ∀ v, v ≠ r → ∃! u, T.Adj u v := by
    intro v hv
    by_cases hs : IsRoot F v
    · have hp : ∃ p, N.Adj p v := by
        by_contra! hnone
        exact hv ((hroot v).mp hnone)
      refine ⟨hp.choose, Or.inr ⟨hs, hp, rfl⟩, ?_⟩
      rintro u (huv | ⟨_, _, rfl⟩)
      · exact (hs _ huv).elim
      · rfl
    · have hp : ∃ p, F.Adj p v := by simpa [IsRoot] using hs
      obtain ⟨p, hp⟩ := hp
      refine ⟨p, Or.inl hp, ?_⟩
      rintro u (huv | ⟨hs', _⟩)
      · exact hf.parent huv hp
      · exact (hs hs').elim
  have ht : T.IsAcyclic := Digraph.isAcyclic_of_le (fun _ _ e => hTN e) hN
  refine ⟨T, hTN, ⟨ht, fun u e => (hroot r).mpr rfl u (hTN e), hu, ?_⟩,
    (leaves_iff hTN).mpr fun v hv => ?_⟩
  · intro v
    induction v using (Digraph.isAcyclic_iff_wellFounded.mp ht).induction with
    | h v ih =>
      by_cases hvr : v = r
      · exact hvr ▸ ReflTransGen.refl
      obtain ⟨u, huv, _⟩ := hu v hvr
      exact (ih u huv).tail huv
  · obtain ⟨w, hw⟩ := (leaves_iff hf.sub).mp hf.leaves v hv
    exact ⟨w, Or.inl hw⟩

private theorem cut_pair_iff {N I : Digraph V} (hb : IsBinaryNetwork N) (hi : I ≤ N)
    (hf : IsDirectedForest (N \ I)) :
    (∀ v, ¬ IsSink N v → ∃ w, (N \ I).Adj v w) ↔
      (∀ a b c d v, I.Adj a b → I.Adj c d → (a ≠ c ∨ b ≠ d) →
        (v = a ∨ v = b) → (v = c ∨ v = d) → IsRoot (N \ I) v ∧ ¬ IsSink (N \ I) v) := by
  classical
  constructor
  · intro keep a b c d v hab hcd hne h₁ h₂
    have nab := hi hab
    have ncd := hi hcd
    have hns : ¬ IsSink N v := by
      intro hs
      have hbv : b = v := by
        rcases h₁ with rfl | rfl
        · exact (hs _ nab).elim
        · rfl
      have hdv : d = v := by
        rcases h₂ with rfl | rfl
        · exact (hs _ ncd).elim
        · rfl
      subst b; subst d
      obtain ⟨w, hw, _⟩ := (hb.semiBinary v ⟨a, c, hne.resolve_right (not_not_intro rfl),
        nab, ncd⟩).2
      exact hs w hw
    obtain ⟨w, hw⟩ := keep v hns
    refine ⟨?_, not_sink_iff.mpr ⟨w, hw⟩⟩
    intro x hx
    change N.Adj x v ∧ ¬ I.Adj x v at hx
    change N.Adj v w ∧ ¬ I.Adj v w at hw
    by_cases hh : IsHybrid N v
    · obtain ⟨⟨p, q, _, hpq⟩, t, ht, hut⟩ := hb.semiBinary v hh
      have vb : v = b := by grind
      have vd : v = d := by grind
      subst b; subst d
      have ha := (hpq a).mp nab
      have hc := (hpq c).mp ncd
      have hxx := (hpq x).mp hx.1
      grind
    · have up : ∀ i j, N.Adj i v → N.Adj j v → i = j := fun i j h₁ h₂ =>
        Classical.byContradiction fun hn => hh ⟨i, j, hn, h₁, h₂⟩
      have va : v = a := by grind
      have vc : v = c := by grind
      subst a; subst c
      obtain ⟨p, q, _, hpq⟩ := hb.binary v hh hns
      have ha := (hpq b).mp nab
      have hc := (hpq d).mp ncd
      have hww := (hpq w).mp hw.1
      grind
  · intro pairs v hns
    by_contra! hs
    have hk : IsSink (N \ I) v := hs
    have cut : ∀ w, N.Adj v w → I.Adj v w := fun w hw =>
      Classical.byContradiction fun hn => hk w ⟨hw, hn⟩
    by_cases hh : IsHybrid N v
    · obtain ⟨p, q, hne, hp, hq⟩ := hh
      obtain ⟨w, hw⟩ := not_sink_iff.mp hns
      have missing : I.Adj p v ∨ I.Adj q v := by
        by_contra! h
        exact hne (hf.parent ⟨hp, h.1⟩ ⟨hq, h.2⟩)
      have aux (x : V) (hx : I.Adj x v) : False := by
        have hne' : x ≠ v := by
          rintro rfl
          exact hb.acyclic.irrefl x (hi hx)
        exact (pairs x v v w v hx (cut w hw) (Or.inl hne') (Or.inr rfl) (Or.inl rfl)).2 hk
      exact missing.elim (aux p) (aux q)
    · obtain ⟨a, b, hab, hs'⟩ := hb.binary v hh hns
      exact (pairs v a v b v (cut a ((hs' a).mpr (Or.inl rfl)))
        (cut b ((hs' b).mpr (Or.inr rfl))) (Or.inr hab) (Or.inl rfl) (Or.inl rfl)).2 hk

/-- **Contact-arc criterion.** For a finite network on a leaf set `X` with at least two elements,
forest-basedness is equivalent to deleting a set of arcs `I` to obtain a directed forest in which
all deleted arcs cross between trees and every vertex outside `X` retains an outgoing arc.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), Lemma 1,
https://doi.org/10.1007/s11538-022-01081-9. -/
theorem forestBased_iff_contactArcs {X : {s : Set V // s.Nontrivial}} (N : NetworkOn X.val) :
    IsForestBased N.toDigraph ↔ ∃ I ≤ N.toDigraph, IsDirectedForest (N.toDigraph \ I) ∧
      (∀ ⦃u v⦄, I.Adj u v → ¬ (fromRel (N.toDigraph \ I).Adj).Reachable u v) ∧
      ∀ v, v ∉ X.val → ∃ w, (N.toDigraph \ I).Adj v w := by
  simpa only [N.leafSet] using contact_criterion N.toDigraph

/-- **Binary contact-arc criterion.** For a binary network on at least two leaves, forest-basedness
is equivalent to deleting arcs `I` to obtain a directed forest, every deleted arc crossing
components, such that the common endpoint of any two distinct deleted arcs is a root in a
non-singleton component of the remaining forest (a root with a child).
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), Lemma 1, binary case,
https://doi.org/10.1007/s11538-022-01081-9. -/
theorem binary_forestBased_iff_contactArcs {X : {s : Set V // s.Nontrivial}} (N : NetworkOn X.val)
    (hb : IsBinaryNetwork N.toDigraph) :
    IsForestBased N.toDigraph ↔ ∃ I ≤ N.toDigraph, IsDirectedForest (N.toDigraph \ I) ∧
      (∀ ⦃u v⦄, I.Adj u v → ¬ (fromRel (N.toDigraph \ I).Adj).Reachable u v) ∧
      ∀ a b c d v, I.Adj a b → I.Adj c d → (a ≠ c ∨ b ≠ d) →
        (v = a ∨ v = b) → (v = c ∨ v = d) →
          IsRoot (N.toDigraph \ I) v ∧ ¬ IsSink (N.toDigraph \ I) v := by
  rw [contact_criterion]
  constructor <;> rintro ⟨I, hi, hf, hc, hl⟩
  · exact ⟨I, hi, hf, hc, (cut_pair_iff hb hi hf).mp hl⟩
  · exact ⟨I, hi, hf, hc, (cut_pair_iff hb hi hf).mpr hl⟩

/-- **Trivial-forest characterization.** For a finite network `N` on `X`, the following are
equivalent: (i) `N` is forest-based; (ii) some subdivision forest has exactly one taxon per
component, hence its base forest is the singleton forest on `X`; (iii) `N` has a spanning
subdivision forest of chordless directed paths, including paths of length zero, ending at exactly
`X`. In (iii) the forest bounds indegrees by one, `IsBranching` bounds outdegrees by one, and
the subdivision forest's contact condition forbids arcs between nonconsecutive vertices.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), Theorem 1,
https://doi.org/10.1007/s11538-022-01081-9. -/
theorem trivialForest_iff {X : Set V} (N : NetworkOn X) :
    (IsForestBased N.toDigraph ↔ ∃ F, IsSubdivisionForest N.toDigraph F ∧
      ∀ u, ∃! x, (fromRel F.Adj).Reachable u x ∧ x ∈ X) ∧
    (IsForestBased N.toDigraph ↔ ∃ P, IsSubdivisionForest N.toDigraph P ∧
      N.toDigraph.IsBranching P) := by
  let := N.valid.finite
  obtain ⟨h₁, h₂⟩ := trivial_criterion N.toDigraph
  refine ⟨h₁.trans ⟨?_, ?_⟩, h₂⟩ <;> rintro ⟨F, hf, h⟩ <;> refine ⟨F, hf, ?_⟩
  · simpa only [hf.leaves, N.leafSet] using h
  · simpa only [hf.leaves, N.leafSet] using h

/-- **Forest-based implies tree-based.** A binary phylogenetic network on a leaf set `X` of size
at least two with unique root `r` and a subdivision forest has a spanning directed tree rooted at
`r` whose leaves are exactly `X`, i.e. a support tree for the network.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), Proposition 1,
https://doi.org/10.1007/s11538-022-01081-9. -/
theorem exists_supportTree {X : {s : Set V // s.Nontrivial}} (N : NetworkOn X.val)
    (hb : IsBinaryNetwork N.toDigraph) {r : V} (hr : ∀ v, IsRoot N.toDigraph v ↔ v = r)
    (h : IsForestBased N.toDigraph) :
    ∃ T ≤ N.toDigraph, T.IsRootedTree r ∧ ∀ v, IsSink T v ↔ v ∈ X.val := by
  let := N.valid.finite
  simpa only [N.leafSet] using support_tree hb.acyclic hr h

/-- Given a network `N` and a bijection from taxa `X` to its sinks, the cluster of each vertex
is the set of taxa whose labeled sinks it reaches, including by a path of length zero. The cluster
system is the set of these clusters; repeated clusters count only once.
Sources: Huber, Moulton & Scholz, *Forest-Based Networks* (2022), §6,
https://doi.org/10.1007/s11538-022-01081-9. -/
def clusterSystem {X : Type*} (N : Digraph V) (leaf : X ≃ {v // IsSink N v}) :
    Set (Set X) :=
  Set.range fun v => {x | ReflTransGen N.Adj v (leaf x).val}

end Domains.Biology.Phylogenetics.ForestBasedNetworks
