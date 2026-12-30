/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.StablePhylogeneticNetworks
public import Mathlib.Data.List.Chain

/-!
# Paths selected in an unfolded network

A leaf copy in the unfolding is a root path to the corresponding taxon. We split a selection
at its last common vertex. The part above the split is shared. Below it, two occurrences of a
tree vertex are distinct when the histories leading to them differ. The histories retain the
hybrid vertices of the original paths, even though these are suppressed in the unfolding.

The descendant taxa determine the clusters of a rooted tree. Repeating a cluster along a
unary chain does not change that tree.

## References

* Katharina T. Huber and Guillaume E. Scholz, "Phylogenetic networks that are their own
  fold-ups", arXiv (2018), Section 3 (Lemma 3.1), Section 4 (Lemma 4.1, Theorem 4.2) and
  Section 5 (Theorem 5.1), <https://doi.org/10.48550/arXiv.1804.01841>
  Published version: Advances in Applied Mathematics 113 (2020) 101959,
  <https://doi.org/10.1016/j.aam.2019.101959> (not read; unverified).
-/

@[expose] public noncomputable section

namespace StablePhylogenetics.Network

open DAGUnfolding

variable {V X : Type*} {N : Network V X}

/-- A family of paths from a common tree vertex to the labelled leaves. Two paths depart
by different first arcs, so the common vertex is the root of the subtree they span.
The paths run through the expanded network, not just its reduced graph. -/
structure Fan (N : Network V X) where
  /-- First vertex of every path. -/
  top : V
  /-- Path to taxon `x`, including both endpoints. -/
  route : X → List N.Vertex
  /-- Successive vertices follow actual network arcs. -/
  chain : ∀ x, (route x).IsChain N.Adj
  /-- Each path starts at `top`. -/
  start : ∀ x, (route x).head? = some (.inl top)
  /-- Each path ends at the tree vertex labelled by the requested taxon. -/
  finish : ∀ x, ∃ t, (route x).getLast? = some (.inl t) ∧ N.dag.label t = some x
  /-- The common prefix ends at `top`, before the first divergence. -/
  fork : ∃ x y a b, a ≠ b ∧ [.inl top, a] <+: route x ∧ [.inl top, b] <+: route y

/-- One root path per taxon, with the longest common prefix split off. The path for `x` is
`stem ++ fan.route x`; `stem` excludes the last common vertex. -/
structure XSet (N : Network V X) where
  /-- Selected paths from the last common vertex onwards. -/
  fan : N.Fan
  /-- Vertices strictly above that vertex on the common prefix. -/
  stem : List N.Vertex
  /-- The prefix starts at the network root. -/
  start : (stem ++ [(Sum.inl fan.top : N.Vertex)]).head? = some (.inl N.root)
  /-- The prefix follows network arcs up to the last common vertex. -/
  chain : (stem ++ [(Sum.inl fan.top : N.Vertex)]).IsChain N.Adj

/-- In a stable network there is one tree vertex per pendant type. The map sends each tree
vertex to its own unfolding, not an arbitrary choice of representative. -/
def kappa (h : N.SemiResolved) (hs : N.Stable h) : V ≃ {s // N.unfolding.Below s} := by
  let f : V → {s // N.unfolding.Below s} := fun v ↦
    ⟨N.dag.unfold v, (N.dag.below_unfold_iff _ _).mpr ⟨v, h.rooted v, rfl⟩⟩
  have onto : Function.Surjective f := by
    rintro ⟨s, hmem⟩
    obtain ⟨v, _, e⟩ := (N.dag.below_unfold_iff _ _).mp hmem
    exact ⟨v, Subtype.ext e⟩
  have hinj : Function.Injective f := by
    let _ := h.finiteTree
    obtain ⟨e, _⟩ := hs
    exact (Finite.injective_iff_surjective_of_equiv e).mpr onto
  exact Equiv.ofBijective f ⟨hinj, onto⟩

/-- In a stable semi-resolved phylogenetic network, the pendant trees at the ends of
any two root paths are isomorphic exactly when the tree endpoints coincide. -/
theorem pendant_isomorphic_iff (h : N.SemiResolved) (hs : N.Stable h) (v w : V) :
    (N.dag.unfold v).Isomorphic (N.dag.unfold w) ↔ v = w := by
  rw [Shape.isomorphic_iff_normalize_eq, Branching.normalize_unfold, Branching.normalize_unfold]
  exact (Subtype.ext_iff (a1 := kappa h hs v) (a2 := kappa h hs w)).symm.trans
    (kappa h hs).injective.eq_iff

namespace Fan

variable (F : N.Fan)

/-- `u` is the history strictly before a visit to `v` on a selected path. -/
def Visits (u : List N.Vertex) (v : N.Vertex) : Prop :=
  ∃ x tail, F.route x = u ++ v :: tail

/-- The vertices of the selected subtree before unary suppression, indexed by the path
prefix and its final tree vertex. -/
abbrev Occurrence := {q : List N.Vertex × V // F.Visits q.1 (.inl q.2)}

/-- The path union is embedded if each vertex in it has just one history, including at
hybrid vertices. In particular two paths cannot merge after they diverge. -/
def Embedded : Prop := ∀ u v a, F.Visits u a → F.Visits v a → u = v

/-- Every network vertex, including every hybrid, lies on one of the paths. -/
def Spanning : Prop := ∀ v : N.Vertex, ∃ x, v ∈ F.route x

/-- A selected occurrence projects to the unordered pendant shape rooted at its endpoint.
The codomain is the set of pendant types of the entire unfolding. -/
def projection (h : N.SemiResolved) (a : F.Occurrence) : {s // N.unfolding.Below s} :=
  ⟨N.dag.unfold a.val.2, (N.dag.below_unfold_iff _ _).mpr ⟨_, h.rooted a.val.2, rfl⟩⟩

/-- On a stable network, two selected occurrences have the same pendant type precisely
when their tree endpoints coincide, by injectivity of `kappa`. -/
theorem projection_eq_iff (h : N.SemiResolved) (hs : N.Stable h) (a b : F.Occurrence) :
    F.projection h a = F.projection h b ↔ a.val.2 = b.val.2 :=
  (kappa h hs).injective.eq_iff

private theorem next_of_visit {u : List N.Vertex} {k} (hv : F.Visits u (.inr k)) :
    ∃ a, N.Adj (.inr k) a ∧ F.Visits (u ++ [.inr k]) a := by
  obtain ⟨x, tail, eq⟩ := hv
  cases tail with
  | nil =>
    obtain ⟨t, he, _⟩ := F.finish x
    simp [eq] at he
  | cons v vs =>
    have hc := F.chain x
    rw [eq] at hc
    exact ⟨v, hc.right_of_append.rel, x, vs, by simpa using eq⟩

/-- For a stable network, the projection is injective exactly when the selected paths form
an embedded subtree. A repeated visit to a hybrid forces a repeated visit to its tree child. -/
theorem projection_injective_iff (h : N.SemiResolved) (hs : N.Stable h) :
    Function.Injective (F.projection h) ↔ F.Embedded := by
  constructor
  · intro hinj
    have tree (u v : List N.Vertex) (t : V) (hu : F.Visits u (.inl t))
        (hv : F.Visits v (.inl t)) : u = v := by
      let a : F.Occurrence := ⟨(u, t), hu⟩
      let b : F.Occurrence := ⟨(v, t), hv⟩
      exact congrArg (fun z : F.Occurrence ↦ z.val.1)
        (hinj ((F.projection_eq_iff h hs a b).mpr rfl))
    rintro u v (t | t | ⟨t, k⟩) hu hv
    · exact tree u v t hu hv
    · obtain ⟨a, ha, h₁⟩ := F.next_of_visit hu
      obtain ⟨b, hb, h₂⟩ := F.next_of_visit hv
      change a = .inl t.val at ha
      change b = .inl t.val at hb
      subst a b
      exact List.append_cancel_right (tree _ _ t.val h₁ h₂)
    · exact (((N.stable_iff_compressed_irreducible h).mp hs).1 t).false k |>.elim
  · intro he a b hab
    have ht := (F.projection_eq_iff h hs a b).mp hab
    apply Subtype.ext
    exact Prod.ext (he _ _ _ a.property (by rw [ht]; exact b.property)) ht

/-- Every visited vertex other than the branching root has an incoming arc on its path. -/
theorem predecessor (x : X) (v : N.Vertex) (hv : v ∈ F.route x) :
    v = .inl F.top ∨ ∃ w ∈ F.route x, N.Adj w v := by
  obtain ⟨u, l, he⟩ := List.mem_iff_append.mp hv
  by_cases hu : u = []
  · left
    have hs := F.start x
    simpa [he, hu] using hs
  have hc := F.chain x
  rw [he] at hc ⊢
  exact .inr ⟨u.getLast hu, List.mem_append_left _ (List.getLast_mem hu),
    hc.rel_getLast_head_of_append hu (by simp)⟩

private theorem parent_tree (hc : N.Compressed) {u t : V} (ha : N.Adj (.inl u) (.inl t)) :
    t ∈ N.dag.next u ∧ ¬ N.HasTerminal t := by
  classical
  obtain ⟨a, i, he⟩ := ha
  have he' : N.entry u a i = none := by
    cases h : N.entry u a i with
    | none => rfl
    | some b => exact ((hc a).false b).elim
  by_cases ht : N.HasTerminal a
  · simp [he', portVertex, ht] at he
  simp only [he', portVertex, ht, dite_false, Sum.inl.injEq] at he
  subst t
  exact ⟨Multiset.count_pos.mp (Nat.zero_lt_of_lt i.isLt), ht⟩

private theorem root_free (h : N.SemiResolved) (hc : N.Compressed) (a : N.Vertex) :
    ¬ N.Adj a (.inl N.root) := by
  rintro ha
  rcases a with u | t | ⟨v, k⟩
  · exact h.rootSource u (parent_tree hc ha).1
  · have eq : N.root = t.val := Sum.inl.inj ha
    have ht : N.HasTerminal N.root := eq.symm ▸ t.property
    unfold HasTerminal at ht
    rcases ht with hk | ⟨u, w, _, e, _⟩ | ⟨u, e⟩
    · exact hk.elim (hc N.root).false
    · exact h.rootSource u e
    exact h.rootSource u (Multiset.mem_of_le e (by simp))
  exact (hc _).false k

/-- A stable network has no stacked hybrids. Surjectivity on pendant types therefore
forces every expanded vertex to occur: the path to each multiply entered tree vertex
must pass through its terminal hybrid. Conversely a spanning family visits every type. -/
theorem projection_surjective_iff (h : N.SemiResolved) (hs : N.Stable h) :
    Function.Surjective (F.projection h) ↔ F.Spanning := by
  have hc := ((N.stable_iff_compressed_irreducible h).mp hs).1
  constructor
  · intro onto
    have hit (v : V) : ∃ x, (.inl v : N.Vertex) ∈ F.route x := by
      obtain ⟨a, he⟩ := onto (kappa h hs v)
      have eq : a.val.2 = v := (kappa h hs).injective he
      obtain ⟨x, tail, hx⟩ := a.property
      exact ⟨x, List.mem_iff_append.mpr ⟨a.val.1, tail, by rwa [← eq]⟩⟩
    obtain ⟨x, hx⟩ := hit N.root
    have top : N.root = F.top := by
      rcases F.predecessor x _ hx with he | ⟨u, _, he⟩
      · exact Sum.inl.inj he
      exact (root_free h hc u he).elim
    rintro (v | t | ⟨v, k⟩)
    · exact hit v
    · obtain ⟨y, hy⟩ := hit t.val
      rcases F.predecessor y _ hy with he | ⟨u, hu, ha⟩
      · have e : t.val = N.root := (Sum.inl.inj he).trans top.symm
        exact (root_free h hc (.inr (.inl t)) (congrArg Sum.inl e.symm)).elim
      rcases u with a | a | ⟨v, k⟩
      · exact ((parent_tree hc ha).2 t.property).elim
      · have e : t = a := Subtype.ext (Sum.inl.inj ha)
        exact ⟨y, e.symm ▸ hu⟩
      exact ((hc _).false k).elim
    exact ((hc _).false k).elim
  · intro span q
    obtain ⟨v, rfl⟩ := (kappa h hs).surjective q
    obtain ⟨x, hx⟩ := span (.inl v)
    obtain ⟨u, l, e⟩ := List.mem_iff_append.mp hx
    exact ⟨⟨(u, v), x, l, e⟩, rfl⟩

end Fan

end StablePhylogenetics.Network
