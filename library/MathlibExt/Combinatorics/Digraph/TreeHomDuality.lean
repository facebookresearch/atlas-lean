/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.RelIso.Basic
public import Mathlib.Data.Nat.Find

/-!
# Homomorphism duals of oriented trees

At each tree vertex, select one incident edge. These independent choices form a dual
vertex. Adjacency in the dual forbids the two ends of any tree arc choosing it together.
The main theorem is `hom_duality`. `images_exact` computes pinned images for finite inputs,
and `rejection_certificate` recovers a checkable table on inputs that reject the tree.
-/
universe u v
namespace Digraph.TreeDuality
open SimpleGraph Finset Function
variable {V X : Type*} (T : Digraph V) (G : Digraph X)

/-- **An arbitrarily oriented tree.** Forgetting arc directions gives a connected acyclic
simple graph. Asymmetry also excludes loops and opposite arcs; neither would be detected
by merely requiring the inclusive underlying graph to be a tree.

Source: Jan Foniok, [*Homomorphisms and Structural Properties of Relational Systems*, §1.7, p. 21](https://arxiv.org/pdf/0710.4477v1#page=21), trees of a binary relation. -/
@[expose] public def OrientedTree :=
  T.toSimpleGraphInclusive.IsTree ∧ ∀ ⦃u v⦄, T.Adj u v → ¬T.Adj v u

/-- **Existence of a homomorphism.** A Mathlib relation homomorphism sends each arc to
an arc in the same direction. The map need not be injective or surjective.

Source: Foniok, [§1.3, Definitions 1.3.1–1.3.2, p. 9](https://arxiv.org/pdf/0710.4477v1#page=9), relation-preserving maps; the definition here does not require finite carriers. -/
@[expose] public def Maps := Nonempty (T.Adj →r G.Adj)

/-- **Incident-edge choices.** At each vertex choose one neighbor in the underlying
simple graph. For oriented trees the neighbor uniquely specifies the incident arc.

Source: Foniok, [§2.2, Definition 2.2.5, p. 33](https://arxiv.org/pdf/0710.4477v1#page=33), the Nešetřil–Tardif bear construction specialized to oriented graphs. -/
public abbrev Choices := ∀ v : V, T.toSimpleGraphInclusive.neighborSet v

/-- **The explicit dual digraph.** There is an arc from `f` to `g` unless some tree arc
`u → v` is selected at its tail by `f` and at its head by `g`. No minimization to a core
is part of the construction.

Source: Foniok, [§2.2, Definition 2.2.5 and Theorem 2.2.6, p. 33](https://arxiv.org/pdf/0710.4477v1#page=33). -/
@[expose] public def dual : Digraph (Choices T) where
  Adj f g := ∀ ⦃u v⦄, T.Adj u v → ¬((f u).val = v ∧ (g v).val = u)

/-- **The dual has the product of the tree degrees many vertices.** This counts the
actual, unreduced dual, so even a branching tree with many interchangeable leaves is
covered. A one-vertex tree has zero choices: its sole neighbor set is empty.

Source: Foniok, [§2.2, Definition 2.2.5, p. 33](https://arxiv.org/pdf/0710.4477v1#page=33); the product count, including the empty carrier for a singleton tree, is derived here. -/
public theorem card_choices [Fintype V] [DecidableRel T.toSimpleGraphInclusive.Adj] :
    Nat.card (Choices T) = ∏ v, T.toSimpleGraphInclusive.degree v := by
  classical
  simp only [Choices, Nat.card_eq_fintype_card, Fintype.card_pi, card_neighborSet_eq_degree]

/-- **The tree does not map to its own dual.** For a finite oriented tree,
no function into its incident-edge choice digraph preserves every directed arc. The claim is
about arbitrary homomorphisms, even when distinct vertices are allowed to share an image.

Source: Foniok, [§§2.1–2.2, Lemma 2.1.3 and Theorem 2.2.6, pp. 26, 33](https://arxiv.org/pdf/0710.4477v1#page=33); the counting argument is given here for graphs. -/
public theorem avoids [Finite V] (tree : OrientedTree T) : ¬Maps T (dual T) := by
  classical
  rintro ⟨f⟩; let H := T.toSimpleGraphInclusive
  let z (i : V) := (f i i).val
  let edge (i : V) : H.edgeSet := ⟨s(i, z i), (f i i).prop⟩
  have inj : Injective edge := by
    intro u v eq; have h : s(u, z u) = s(v, z v) := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp h with ⟨e, _⟩ | ⟨e, j⟩; · exact e
    have adj : H.Adj u v := j ▸ (f u u).prop
    rcases adj.2 with p | p
    · exact ((f.map_rel' p) p ⟨j, e.symm⟩).elim
    · exact ((f.map_rel' p) p ⟨e.symm, j⟩).elim
  have le := Nat.card_le_card_of_injective edge inj
  have count := tree.1.ncard_edgeSet_add_one; rw [← Nat.card_coe_set_eq] at count
  change Nat.card H.edgeSet + 1 = Nat.card V at count; omega

/-- **Compatibility across a tree edge.** An assignment `u ↦ x`, `v ↦ y` preserves
both possible directions. In an oriented tree exactly one direction needs checking.

Source: Foniok, [§2.1, pp. 26–27](https://arxiv.org/pdf/0710.4477v1#page=26), homomorphisms; the local compatibility predicate is derived here. -/
@[expose] public def Compatible (u v : V) (x y : X) :=
  (T.Adj u v → G.Adj x y) ∧ (T.Adj v u → G.Adj y x)

/-- **Survival under local neighbor tests.** At round zero all assignments are possible.
To survive one more round, each tree neighbor must have some compatible image surviving
the previous round. Different tree vertices may be assigned the same image.

Source: Foniok, [§2.2, Theorem 2.2.6, p. 33](https://arxiv.org/pdf/0710.4477v1#page=33), for the target duality; the round formulation below is derived here. -/
@[expose] public def Survives : ℕ → V → X → Prop
  | 0, _, _ => True
  | k + 1, u, x => ∀ v, T.toSimpleGraphInclusive.Adj u v →
      ∃ y, Compatible T G u v x y ∧ Survives k v y

private lemma survives_map (f : T.Adj →r G.Adj) (k : ℕ) (v : V) : Survives T G k v (f v) := by
  induction k generalizing v with
  | zero => trivial
  | succ k ih => intro w _; exact ⟨f w, ⟨fun e => f.map_rel' e, fun e => f.map_rel' e⟩, ih w⟩

-- Choose a neighbor one step nearer the root. Distances strictly decrease, and there
-- are exactly as many nonroot vertices as edges, so these parent edges cover the tree.
private lemma parent_data [Finite V] {H : SimpleGraph V} (tree : H.IsTree) (r : V) :
    ∃ p : V → V, (∀ v, v ≠ r → H.Adj v (p v) ∧ H.dist (p v) r + 1 = H.dist v r) ∧
      ∀ u v, H.Adj u v → (u ≠ r ∧ p u = v) ∨ (v ≠ r ∧ p v = u) := by
  classical
  let _ := Fintype.ofFinite V
  have step (v : V) (ne : v ≠ r) : ∃ w, H.Adj v w ∧ H.dist w r + 1 = H.dist v r := by
    obtain ⟨q, _, len⟩ := tree.connected.exists_path_of_dist v r
    cases q with
    | nil => contradiction
    | @cons _ w _ e q =>
      refine ⟨w, e, ?_⟩; have le := dist_le q; rw [Walk.length_cons] at len
      have dl := e.reachable.dist_triangle_left r
      rw [dist_eq_one_iff_adj.mpr e] at dl; omega
  let p (v : V) := if ne : v ≠ r then (step v ne).choose else r
  have spec (v) (ne : v ≠ r) : H.Adj v (p v) ∧ H.dist (p v) r + 1 = H.dist v r := by
    simpa only [p, dite_eq_left ne] using (step v ne).choose_spec
  refine ⟨p, spec, ?_⟩
  let E (i : {v : V // v ≠ r}) : H.edgeSet := ⟨s(i.val, p i.val), (spec i i.prop).1⟩
  have inj : Injective E := by
    intro i j eq; have h : s(i.val, p i.val) = s(j.val, p j.val) := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp h with ⟨e, _⟩ | ⟨e, l⟩; · exact Subtype.ext e
    have a := (spec i i.prop).2; have b := (spec j j.prop).2; rw [← e] at b; rw [l] at a; omega
  have count := tree.ncard_edgeSet_add_one
  have card : Fintype.card {v : V // v ≠ r} = Fintype.card H.edgeSet := by
    rw [← Nat.card_eq_fintype_card (α := H.edgeSet), Nat.card_coe_set_eq]
    rw [Fintype.card_subtype_compl (fun v => v = r)]; simp
    rw [Nat.card_eq_fintype_card] at count; omega
  have onto := ((Fintype.bijective_iff_injective_and_card E).mpr ⟨inj, card⟩).2
  intro u v e; obtain ⟨i, eq⟩ := onto ⟨s(u, v), e⟩
  have eq' : s(i.val, p i.val) = s(u, v) := congrArg Subtype.val eq
  rcases Sym2.eq_iff.mp eq' with ⟨l, j⟩ | ⟨l, j⟩
  · exact Or.inl (l ▸ ⟨i.prop, j⟩)
  · exact Or.inr (l ▸ ⟨i.prop, j⟩)

private noncomputable def grow {A : V → Type*} (root : V) (p : V → V) (d : V → ℕ)
    (dec : ∀ v, v ≠ root → d (p v) < d v) (seed : A root)
    (step : ∀ v, v ≠ root → A (p v) → A v) (v : V) : A v := by
  classical
  exact if h : v = root then h.symm ▸ seed else step v h (grow root p d dec seed step (p v))
termination_by d v
decreasing_by exact dec _ h

private lemma depth_lt [Fintype V] {H : SimpleGraph V} (tree : H.IsTree) (v r : V) :
    H.dist v r < Fintype.card V := by
  obtain ⟨q, path, len⟩ := tree.connected.exists_path_of_dist v r
  have le := path.support_nodup.length_le_card; rw [Walk.length_support, len] at le; omega

-- Starting with a surviving assignment to the root, choose an image for each child.
-- Keep the number of rounds left in its type. The *same* parent image is used for
-- all its children; each edge is one of the parent edges proved above.
private lemma realize_root [Finite V] (tree : OrientedTree T) {r : V} {x : X} {N : ℕ}
    (height : ∀ v, T.toSimpleGraphInclusive.dist v r ≤ N) (h : Survives T G N r x) :
    ∃ f : T.Adj →r G.Adj, f r = x := by
  classical
  let H := T.toSimpleGraphInclusive; let d (v : V) := H.dist v r
  obtain ⟨p, near, covers⟩ := parent_data tree.1 r
  have lower (v) (ne : v ≠ r) : d (p v) < d v := by have h := (near v ne).2; dsimp [d, H]; omega
  let A (v : V) := {y : X // Survives T G (N - d v) v y}
  let seed : A r := ⟨x, by simpa [d] using h⟩
  have child (v : V) (ne : v ≠ r) (q : A (p v)) :
      ∃ y, Compatible T G (p v) v q.val y ∧ Survives T G (N - d v) v y := by
    obtain ⟨z, old⟩ := q; have eq : N - d (p v) = (N - d v) + 1 := by
      have l : d (p v) + 1 = d v := (near v ne).2
      have lim := height v; change d v ≤ N at lim; omega
    rw [eq] at old; exact old v (near v ne).1.symm
  let step (v) (ne : v ≠ r) (q : A (p v)) : A v :=
    ⟨(child v ne q).choose, (child v ne q).choose_spec.2⟩
  let pick := grow r p d lower seed step
  have coherent (v) (ne : v ≠ r) : Compatible T G (p v) v (pick (p v)).val (pick v).val := by
    have eq : pick v = step v ne (pick (p v)) := by
      dsimp only [pick]; rw [grow, dite_eq_right ne]
    rw [eq]; exact (child v ne (pick (p v))).choose_spec.1
  have arc {u v : V} (e : T.Adj u v) : H.Adj u v :=
    ⟨fun eq => tree.2 e (eq ▸ e), Or.inl e⟩
  refine ⟨⟨fun v => (pick v).val, fun {u v} e => ?_⟩, ?_⟩
  · rcases covers u v (arc e) with ⟨ne, l⟩ | ⟨ne, l⟩
    · have link := coherent u ne; rw [l] at link; exact link.2 e
    · have link := coherent v ne; rw [l] at link; exact link.1 e
  · change (pick r).val = x; have eq : pick r = seed := by
      dsimp only [pick]; rw [grow, dite_eq_left rfl]
    rw [eq]

/-- **Exact local test for a pinned image.** For a finite oriented tree, a map
sending `r` to `x` exists exactly when this assignment survives `N` rounds, for any `N`
bounding all tree distances from `r`. The target may be infinite, and branches may share images.

Source: Foniok, [§2.2, Theorem 2.2.6, p. 33](https://arxiv.org/pdf/0710.4477v1#page=33), for tree duality; the pinned round bound is proved here using the undirected tree paths. -/
public theorem pinned_iff [Finite V] (tree : OrientedTree T) (r : V) (x : X) (N : ℕ)
    (height : ∀ v, T.toSimpleGraphInclusive.dist v r ≤ N) :
    (∃ f : T.Adj →r G.Adj, f r = x) ↔ Survives T G N r x := by
  constructor
  · rintro ⟨f, rfl⟩; exact survives_map T G f N r
  · exact realize_root T G tree height

private lemma fail_map [Finite V] (tree : OrientedTree T) (no : ¬Maps T G) : Maps G (dual T) := by
  classical
  let _ := Fintype.ofFinite V
  have fails (u : V) (x : X) : ∃ k, ¬Survives T G k u x := by
    refine ⟨Fintype.card V, fun live => ?_⟩
    obtain ⟨f, _⟩ := realize_root T G tree (fun v => (depth_lt tree.1 v u).le) live
    exact no ⟨f⟩
  let time (u : V) (x : X) := Nat.find (fails u x)
  have pick (u : V) (x : X) : ∃ w, T.toSimpleGraphInclusive.Adj u w ∧
      ∀ y, Compatible T G u w x y → time w y < time u x := by
    have bad : ¬Survives T G (time u x) u x := Nat.find_spec (fails u x)
    cases eq : time u x with
    | zero => rw [eq] at bad; exact (bad trivial).elim
    | succ k =>
      rw [eq] at bad; change ¬∀ w, T.toSimpleGraphInclusive.Adj u w →
        ∃ y, Compatible T G u w x y ∧ Survives T G k w y at bad
      push Not at bad; obtain ⟨w, edge, h⟩ := bad; refine ⟨w, edge, ?_⟩
      intro y comp; exact Nat.lt_succ_of_le (Nat.find_min' (fails w y) (h y comp))
  let choices (x : X) : Choices T := fun u => ⟨(pick u x).choose, (pick u x).choose_spec.1⟩
  have decrease {u v : V} {x y : X} (sel : (choices x u).val = v) (ok : Compatible T G u v x y) :
      time v y < time u x := by subst v; exact (pick u x).choose_spec.2 y ok
  refine ⟨⟨choices, ?_⟩⟩; intro x y xy u v uv both
  have ok : Compatible T G u v x y := ⟨fun _ => xy, fun back => (tree.2 uv back).elim⟩
  exact (decrease both.1 ok).not_gt (decrease both.2 ⟨ok.2, ok.1⟩)

/-- **Finite homomorphism duality for oriented trees.** For a finite oriented tree `T`,
a digraph `G` maps to the finite choice digraph precisely when `T` does not map to `G`. This is a
single forbidden homomorphism, not a comparison of integer or modular counts. The
quantified digraph may even have an infinite vertex type, loops or opposite arcs.

Source: J. Nešetřil and C. Tardif, *Duality theorems for finite structures* (not read; unverified); Jan Foniok, [§2.2, Definition 2.2.5 and Theorem 2.2.6, p. 33](https://arxiv.org/pdf/0710.4477v1#page=33). Foniok uses finite nonempty carriers ([§1.2, Definition 1.2.1, p. 8](https://arxiv.org/pdf/0710.4477v1#page=8)). The arbitrary input carrier, the singleton tree with empty dual, and the bounded-round argument are proved here. -/
public theorem hom_duality [Finite V] (tree : OrientedTree T) : Maps G (dual T) ↔ ¬Maps T G := by
  constructor
  · rintro ⟨g⟩ ⟨f⟩; exact avoids T tree ⟨g.comp f⟩
  · exact fail_map T G tree

/-- **Exactly one side has a map.** For a finite oriented tree and any input digraph,
either the tree maps to the input or the input maps to the dual, but not both. Both alternatives
concern direction-preserving functions.

Source: Foniok, [§2.1, Definition 2.1.1 and Lemma 2.1.3, p. 26](https://arxiv.org/pdf/0710.4477v1#page=26), for finite nonempty structures; arbitrary input carriers are covered here. -/
public theorem exclusive [Finite V] (tree : OrientedTree T) :
    (Maps T G ∨ Maps G (dual T)) ∧ ¬(Maps T G ∧ Maps G (dual T)) := by
  rw [hom_duality T G tree]; tauto

/-- **The dual is unique up to maps both ways, not necessarily isomorphism.** Two finite
targets admitting maps from exactly the finite digraphs that exclude the same obstruction map
to one another. Neither target needs to be the choice digraph or a core.

Source: Foniok, [§2.1, Proposition 2.1.6, p. 27](https://arxiv.org/pdf/0710.4477v1#page=27). -/
public theorem equivalent_targets {U W : Type u} (A : Digraph U) (B : Digraph W)
    [Finite U] [Finite W]
    (hA : ∀ {Y : Type u} [Finite Y] (K : Digraph Y), Maps K A ↔ ¬Maps T K)
    (hB : ∀ {Y : Type u} [Finite Y] (K : Digraph Y), Maps K B ↔ ¬Maps T K) :
    Maps A B ∧ Maps B A :=
  ⟨(hB A).mpr ((hA A).mp ⟨RelHom.id _⟩), (hA B).mpr ((hB B).mp ⟨RelHom.id _⟩)⟩

private lemma survives_earlier {u : V} {x : X} {n m : ℕ} (le : m ≤ n) :
    Survives T G n u x → Survives T G m u x := by
  induction n generalizing m u x with
  | zero => have := Nat.eq_zero_of_le_zero le; subst m; exact id
  | succ n ih =>
    cases m with
    | zero => intro _; trivial
    | succ m =>
      intro h w adj; obtain ⟨y, c, ok⟩ := h w adj; exact ⟨y, c, ih (by omega) ok⟩

section Tables
variable [Fintype V] [Fintype X] [DecidableRel T.Adj]
  [DecidableRel T.toSimpleGraphInclusive.Adj] [DecidableRel G.Adj]

/-- **Finite image table for one round bound.** Row `v` lists the surviving images of
`v`. The next table is obtained by testing each neighbor against the previous table,
without enumerating tree-to-input functions or vertices of the exponential dual.

Source: Foniok, [§2.2, Theorem 2.2.6, p. 33](https://arxiv.org/pdf/0710.4477v1#page=33), for duality; this finite local computation is derived here. -/
@[expose] public def images : ℕ → V → Finset X
  | 0 => fun _ => univ
  | k + 1 => let prev := images k
           fun u => univ.filter fun x => ∀ v, T.toSimpleGraphInclusive.Adj u v →
             ∃ y ∈ prev v, (T.Adj u v → G.Adj x y) ∧ (T.Adj v u → G.Adj y x)

/-- **Each computed row equals the surviving assignments.** The invariant holds for
every round, including on a template that is not a tree; exactness for homomorphisms is
the separate tree theorem below.

Source: Foniok, [§2.2, pp. 33–36](https://arxiv.org/pdf/0710.4477v1#page=33); verification of the local table is derived here. -/
public theorem mem_images (k : ℕ) (v : V) (x : X) : x ∈ images T G k v ↔ Survives T G k v x := by
  induction k generalizing v x with
  | zero => simp [images, Survives]
  | succ k ih =>
    simp only [images, Survives, mem_filter, mem_univ, true_and, ih, Compatible, and_comm]

/-- **All pinned homomorphism images in a single row.** After `|V(T)|−1` rounds, a
row contains exactly the images attainable at that vertex by a homomorphism of the
whole tree. This bound depends only on the template, not on the size of the input graph.

Source: Foniok, [§2.2, Theorem 2.2.6, p. 33](https://arxiv.org/pdf/0710.4477v1#page=33); the explicit round bound is derived here. -/
public theorem images_exact (tree : OrientedTree T) (u : V) (x : X) :
    x ∈ images T G (Fintype.card V - 1) u ↔ ∃ f : T.Adj →r G.Adj, f u = x := by
  rw [mem_images]
  exact (pinned_iff T G tree u x _ (fun v => by have := depth_lt tree.1 v u; omega)).symm

/-- **Decision at any root.** Test whether the final image row is nonempty. The root
is only a choice of where to read the answer; it need not be a source or sink.

Source: Foniok, [§2.2, p. 33](https://arxiv.org/pdf/0710.4477v1#page=33); the finite decision procedure is derived here. -/
@[expose] public def accepts (r : V) := decide ((images T G (Fintype.card V - 1) r).Nonempty)

/-- **Correctness of the root decision.** The finite computation accepts precisely when
there is an arc-preserving map of the oriented tree into the input.

Source: Foniok, [§2.1, Lemma 2.1.3, p. 26](https://arxiv.org/pdf/0710.4477v1#page=26); the root test is verified here. -/
public theorem accepts_iff (tree : OrientedTree T) (r : V) : accepts T G r = true ↔ Maps T G := by
  change decide ((images T G _ r).Nonempty) = true ↔ _
  rw [decide_eq_true_eq]; constructor
  · rintro ⟨x, h⟩; obtain ⟨f, _⟩ := (images_exact T G tree r x).mp h; exact ⟨f⟩
  · rintro ⟨f⟩; exact ⟨f r, (images_exact T G tree ..).mpr ⟨f, rfl⟩⟩

variable [DecidableEq X]

-- Use an explicit bounded maximum, including the successful round zero. This provides
-- numeric ranks for the negative certificate without searching all possible homomorphisms.
/-- **Last surviving round, capped by a supplied budget.** This number records how long
one tentative image remains available. Once a pair disappears it cannot reappear.

Source: Foniok, [§2.2, p. 36](https://arxiv.org/pdf/0710.4477v1#page=36), the obstruction-to-dual direction; these numerical ranks are derived here. -/
@[expose] public def life (N : ℕ) (u : V) (x : X) :=
  Nat.findGreatest (fun k => x ∈ images T G k u) N

private lemma live_life (N : ℕ) (u : V) (x : X) : x ∈ images T G (life T G N u x) u := by
  rw [life]; exact Nat.findGreatest_spec (P := fun k => x ∈ images T G k u)
    (Nat.zero_le N) (by simp [images])
private lemma life_le (N : ℕ) (u : V) (x : X) : life T G N u x ≤ N := by
  rw [life]; apply Nat.findGreatest_le

/-- **The candidate blocking neighbors of an assignment.** Across any such tree edge,
no compatible input neighbor survived the last successful round of the assignment.

Source: Foniok, [§2.2, p. 36](https://arxiv.org/pdf/0710.4477v1#page=36), obstruction choices; this finite local description is derived here. -/
@[expose] public def blockers (N : ℕ) (u : V) (x : X) := univ.filter fun w =>
  T.toSimpleGraphInclusive.Adj u w ∧ ¬∃ y ∈ images T G (life T G N u x) w,
    (T.Adj u w → G.Adj x y) ∧ (T.Adj w u → G.Adj y x)

private lemma has_blocker {N : ℕ} {u : V} {x : X} (dead : x ∉ images T G N u) :
    (blockers T G N u x).Nonempty := by
  have good := live_life T G N u x; have le := life_le T G N u x
  have strict : life T G N u x < N := lt_of_le_of_ne le (fun e => dead (e ▸ good))
  have later : x ∉ images T G (life T G N u x + 1) u := by
    rw [life] at strict ⊢; exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) strict
  simp only [images, mem_filter, mem_univ, true_and] at later; push Not at later
  obtain ⟨w, e, h⟩ := later
  exact ⟨w, mem_filter.mpr ⟨mem_univ _, e, fun ⟨y, m, c⟩ => (h y m c.1).2 (c.2 (h y m c.1).1)⟩⟩

/-- **A directed negative certificate on the original labels.** For a supplied round
budget, return the least blocking neighbor, or `none` if there is no blocker. For a finite
oriented tree and a rejected input, the entries at budget `|V(T)|−1` form a map to the dual.
No enumeration of dual vertices is needed.

Source: Foniok, [§2.2, Definition 2.2.5 and Theorem 2.2.6, p. 33](https://arxiv.org/pdf/0710.4477v1#page=33); the rank-based certificate algorithm is derived here. -/
@[expose] public def rejectionValue [LinearOrder V] (N : ℕ) (u : V) (x : X) : Option V :=
  let s := blockers T G N u x; if h : s.Nonempty then some (s.min' h) else none

private lemma decreases {N : ℕ} {u w : V} {x y : X} (member : w ∈ blockers T G N u x)
    (ok : Compatible T G u w x y) : life T G N w y < life T G N u x := by
  by_contra! le
  have live := (mem_images T G ..).mp (live_life T G N w y)
  have earlier := (mem_images T G ..).mpr (survives_earlier T G le live)
  exact (mem_filter.mp member).2.2 ⟨y, earlier, ok⟩

/-- **A rejection table encodes a homomorphism to the dual.** For every input vertex
and every tree vertex, the computed entry exists and is exactly the neighbor stored in
the associated dual map. Thus a failed root test supplies a checkable direction-preserving
assignment at budget `|V(T)|−1` for a finite oriented tree and finite input.

Source: Foniok, [§2.2, Theorems 2.2.6 and 2.2.13, pp. 33, 36–37](https://arxiv.org/pdf/0710.4477v1#page=33); the round-rank certificate is derived here. -/
public theorem rejection_certificate [LinearOrder V] (tree : OrientedTree T) {r : V}
    (no : accepts T G r = false) : ∃ f : G.Adj →r (dual T).Adj, ∀ x u,
      rejectionValue T G (Fintype.card V - 1) u x = some (f x u).val := by
  let N := Fintype.card V - 1
  have dead (u : V) (x : X) : x ∉ images T G N u := by
    intro m; obtain ⟨g, _⟩ := (images_exact T G tree u x).mp m
    have ok := (accepts_iff T G tree r).mpr ⟨g⟩; simp [no] at ok
  let B (u : V) (x : X) := blockers T G N u x
  have non (u x) : (B u x).Nonempty := has_blocker T G (dead u x)
  let pick (u x) := (B u x).min' (non u x)
  have mem (u x) : pick u x ∈ blockers T G N u x := (B u x).min'_mem _
  let f (x : X) : Choices T := fun u => ⟨pick u x, (mem_filter.mp (mem u x)).2.1⟩
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro x y xy u v uv both
    have m := mem u x; have m' := mem v y
    change pick u x = v ∧ pick v y = u at both; rw [both.1] at m; rw [both.2] at m'
    have ok : Compatible T G u v x y := ⟨fun _ => xy, fun back => (tree.2 uv back).elim⟩
    exact (decreases T G m ok).not_gt (decreases T G m' ⟨ok.2, ok.1⟩)
  · intro x u
    change (if h : (B u x).Nonempty then some ((B u x).min' h) else none) = some (pick u x)
    rw [dite_eq_left (non u x)]

end Tables

/-- **A finite dual exists on an explicit carrier.** One finite target works uniformly
for all finite input digraphs in the test universe. Finiteness follows because each
of the finitely many tree vertices chooses from its finite neighbor set. The theorem
`hom_duality` also applies to an infinite input.

Source: Nešetřil and Tardif, *Duality theorems for finite structures* (not read; unverified); Foniok, [§2.2, Theorem 2.2.6, p. 33](https://arxiv.org/pdf/0710.4477v1#page=33), for finite nonempty structures. Empty carriers, including the singleton tree’s empty dual, are allowed here. -/
public theorem exists_finite_dual {A : Type u} (F : Digraph A) [Finite A] (tree : OrientedTree F) :
    ∃ (B : Type u) (D : Digraph B), Finite B ∧ ∀ {Y : Type v} [Finite Y] (K : Digraph Y),
      Maps K D ↔ ¬Maps F K :=
  ⟨Choices F, dual F, inferInstance, fun K => hom_duality F K tree⟩

/-- **A loop in the input admits every tree obstruction.** The constant map to a loop
is a homomorphism, so such an input cannot map to the dual of a finite oriented tree. Input graphs
are not assumed simple or asymmetric.

Source: Foniok, [§2.1, Lemma 2.1.3, p. 26](https://arxiv.org/pdf/0710.4477v1#page=26), exclusivity; the loop case is derived here. -/
public theorem no_dual_of_loop [Finite V] (tree : OrientedTree T) {x : X} (loop : G.Adj x x) :
    ¬Maps G (dual T) := fun h => (hom_duality T G tree).mp h ⟨⟨fun _ => x, fun _ => loop⟩⟩

section Verify
variable [Fintype V] [Fintype X] [DecidableEq V] [DecidableRel T.Adj]
  [DecidableRel T.toSimpleGraphInclusive.Adj] [DecidableRel G.Adj]

/-- **Check a proposed dual homomorphism without constructing its codomain.** Each
entry must select an incident edge. On each input arc, no tree arc may be selected at
both ends by the corresponding rows. A table failing either condition is rejected.

Source: Foniok, [§2.2, Definition 2.2.5, p. 33](https://arxiv.org/pdf/0710.4477v1#page=33), the two defining conditions; the finite verifier is derived here. -/
@[expose] public def checkTable (s : X → V → V) := decide
  ((∀ x u, T.toSimpleGraphInclusive.Adj u (s x u)) ∧
    ∀ x y, G.Adj x y → ∀ u v, T.Adj u v → ¬(s x u = v ∧ s y v = u))

/-- **Exactness of the independent certificate verifier.** A table passes precisely
when it is the underlying choice data of an actual homomorphism into the dual. The
verifier does not need distances, iteration counts or the history of the solver.

Source: Foniok, [§2.2, Definition 2.2.5, p. 33](https://arxiv.org/pdf/0710.4477v1#page=33); verification is derived here. -/
public theorem checkTable_iff (s : X → V → V) : checkTable T G s = true ↔
    ∃ f : G.Adj →r (dual T).Adj, ∀ x u, (f x u).val = s x u := by
  rw [checkTable, decide_eq_true_eq]; constructor
  · rintro ⟨incident, arcs⟩
    exact ⟨⟨fun x u => ⟨s x u, incident x u⟩, fun {x y} xy {u v} uv => arcs x y xy u v uv⟩,
      fun _ _ => rfl⟩
  · rintro ⟨f, eq⟩; constructor
    · intro x u; rw [← eq]; exact (f x u).prop
    · intro x y xy u v uv; rw [← eq, ← eq]; exact (f.map_rel' xy) uv

end Verify

/-- **One target for a family of forbidden oriented trees.** A vertex is a tuple of
dual states and an arc is coordinatewise. For finitely many finite trees this carrier
is finite. With no obstructions the empty product has a single looped vertex.

Source: Foniok, [§2.4, Theorem 2.4.4, p. 42](https://arxiv.org/pdf/0710.4477v1#page=42), products of tree duals for finite families; the arbitrary indexed product, including the empty family, is defined here. -/
@[expose] public def familyDual {ι : Type*} {A : ι → Type*} (F : ∀ i, Digraph (A i)) :
    Digraph (∀ i, Choices (F i)) := ⟨fun s t => ∀ i, (dual (F i)).Adj (s i) (t i)⟩

/-- **A homomorphism to a product certifies all exclusions.** For a family of finite oriented trees,
a digraph maps to the product of the choice duals exactly when none of the individual trees maps to
it. For finite families this is a finite list of obstructions for one finite target.

Source: Foniok, [§2.4, Theorem 2.4.4, p. 42](https://arxiv.org/pdf/0710.4477v1#page=42); the finite-family product consequence. The arbitrary indexed family of finite oriented trees and unrestricted input carrier are handled here by projections and tuples of maps; an infinite product need not be finite. -/
public theorem family_duality {ι : Type*} {A : ι → Type*} [∀ i, Finite (A i)]
    (F : ∀ i, Digraph (A i)) (trees : ∀ i, OrientedTree (F i)) :
    Maps G (familyDual F) ↔ ∀ i, ¬Maps (F i) G := by
  constructor
  · rintro ⟨f⟩ i; apply (hom_duality (F i) G (trees i)).mp
    exact ⟨⟨fun x => f x i, fun e => f.map_rel' e i⟩⟩
  · intro no; let f (i : ι) := ((hom_duality (F i) G (trees i)).mpr (no i)).some
    exact ⟨⟨fun x i => f i x, fun e i => (f i).map_rel' e⟩⟩

end Digraph.TreeDuality
