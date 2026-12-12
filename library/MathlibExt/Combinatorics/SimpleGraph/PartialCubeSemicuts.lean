/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.InformationTheory.Hamming
public import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal
import Mathlib.Data.Fintype.EquivFin

/-!
# Partial cubes recognized by their semicubes

Use the ordinary graph distance on connected graphs. In Djoković’s characterization,
as proved by Ovchinnikov, *Partial cubes: structures, characterizations, and constructions*,
Theorem 3.4, the coordinates are sides of edge cuts. Choose the side omitting the root
and discard repetitions before counting.
-/
namespace SimpleGraph
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- **Finite-dimensional partial cube.** An injective Boolean labeling preserves all graph
distances as Hamming distances. The characterization below treats finite connected inputs;
injectivity is explicit so that the zero convention for unreachable vertices is harmless.

Source: S. Ovchinnikov, [*Partial cubes: structures, characterizations, and constructions*, §2, Definition 2.2, p. 3](https://arxiv.org/pdf/0704.0010#page=3), for isometric subgraphs of cubes. -/
public def IsPartialCube : Prop :=
  ∃ (n : ℕ) (f : V ↪ (Fin n → Bool)), ∀ x y, hammingDist (f x) (f y) = G.dist x y

namespace Semicube
/-- **Oriented semicube.** The side of an edge $ab$ at $a$ consists of vertices strictly
closer to $a$ than to $b$. The definition does not itself require adjacency.

Source: Ovchinnikov, [§3, Definition 3.1, p. 6](https://arxiv.org/pdf/0704.0010#page=6). -/
public def side (a b : V) : Set V := {x | G.dist x a < G.dist x b}

/-- **Geodesic convexity in a connected graph.** For $x,y$ in the set, include every $z$ satisfying
$d(x,z)+d(z,y)=d(x,y)$. In a connected graph this includes every vertex on every shortest
path between $x$ and $y$. Without connectedness the distance convention matters: the
natural-valued distance between unreachable vertices is zero.

Source: Ovchinnikov, [§§1–2, pp. 2–4](https://arxiv.org/pdf/0704.0010#page=3), for metric intervals and convex semicubes. -/
local macro "Convex" : term =>
  `(fun {X : Type _} (H : SimpleGraph X) (S : Set X) =>
    ∀ ⦃x y z⦄, x ∈ S → y ∈ S → H.dist x z + H.dist z y = H.dist x y → z ∈ S)

-- The paired test imports this shorthand; public statements expand it locally.
private abbrev «Convex» (S : Set V) : Prop := Convex G S

private lemma gap (conn : G.Connected) (bip : G.IsBipartite) {a b} (ab : G.Adj a b) (x : V) :
    G.dist x a + 1 = G.dist x b ∨ G.dist x b + 1 = G.dist x a := by
  obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist x a
  obtain ⟨q, hq⟩ := conn.exists_walk_length_eq_dist x b
  have ev := (isBipartite_iff_forall_walk_even_length.mp bip) x ((p.concat ab).append q.reverse)
  rw [Walk.length_append, Walk.length_concat, Walk.length_reverse, hp, hq, Nat.even_iff] at ev
  have ax := conn.dist_triangle (u := x) (v := a) (w := b)
  have bx := conn.dist_triangle (u := x) (v := b) (w := a)
  rw [dist_eq_one_iff_adj.mpr ab] at ax; rw [dist_eq_one_iff_adj.mpr ab.symm] at bx; omega

/-- **Complementary semicubes in bipartite graphs.** Every vertex of a connected bipartite
graph is on exactly one of the two sides of an edge. In fact the distances differ by one.

Source: Ovchinnikov, [§3, Lemma 3.1 and Theorem 3.1, p. 6](https://arxiv.org/pdf/0704.0010#page=6). -/
public theorem opposite (conn : G.Connected) (bip : G.IsBipartite) {a b} (ab : G.Adj a b) :
    side G b a = (side G a b)ᶜ := by
  ext x; have h := gap G conn bip ab x
  change G.dist x b < G.dist x a ↔ ¬ G.dist x a < G.dist x b; omega

private lemma endpoint {x y : V} (h : G.Adj x y) : x ∈ side G x y := by
  change G.dist x x < _; rw [dist_self, dist_eq_one_iff_adj.mpr h]; decide

/-- **Cut determined by any crossing edge.** In a connected bipartite graph, if both sides
of a bipartition are convex and an edge goes from $x$ inside to $y$ outside, its oriented
semicube at $x$ equals the whole inside set. Thus different edges across the same cut do not
give different coordinates.

Source: Ovchinnikov, [§3, Lemma 3.4, p. 8](https://arxiv.org/pdf/0704.0010#page=8), for equality of opposite semicube partitions. -/
public theorem crossing (conn : G.Connected) (bip : G.IsBipartite) {S : Set V} (cv : Convex G S)
    (cc : Convex G Sᶜ) {x y} (xy : G.Adj x y) (hx : x ∈ S) (hy : y ∉ S) : S = side G x y := by
  ext z; have h := gap G conn bip xy z; have d := dist_eq_one_iff_adj.mpr xy
  have d' := dist_eq_one_iff_adj.mpr xy.symm
  change z ∈ S ↔ G.dist z x < G.dist z y
  constructor
  · intro hz; by_contra bad; exact hy (cv hz hx (by omega))
  · intro lt; by_contra hz; exact (cc hz hy (by omega)) hx

private abbrev AllConvex := ∀ ⦃a b⦄, G.Adj a b → Convex G (side G a b)

/-- **Root-oriented semicubes.** Retain precisely the edge semicubes which omit a chosen
root. On a connected bipartite graph this chooses exactly one orientation of every cut.
The coordinate type is a subtype of the power set, not one index per oriented edge.

Source: Ovchinnikov, [§3, Theorem 3.4, pp. 9–10](https://arxiv.org/pdf/0704.0010#page=10), orienting the semicube partitions. -/
public abbrev Walls (o : V) := {S : Set V // o ∉ S ∧ ∃ a b, G.Adj a b ∧ S = side G a b}

/-- **Canonical Boolean code.** For each distinct rooted semicube record the bit of membership
of a vertex. The root has all bits false.

Source: Ovchinnikov, [§3, proof of Theorem 3.4, p. 10](https://arxiv.org/pdf/0704.0010#page=10). -/
public noncomputable def code (o x : V) (s : Walls G o) : Bool := by
  classical exact decide (x ∈ s.val)

private lemma split (conn : G.Connected) (bip : G.IsBipartite) (o : V) {x y} (xy : G.Adj x y) :
    ∃ s : Walls G o, (x ∈ s.val ∧ y ∉ s.val) ∨ (y ∈ s.val ∧ x ∉ s.val) := by
  have comp := opposite G conn bip xy
  have X := endpoint G xy; have Y := endpoint G xy.symm
  by_cases root : o ∈ side G x y
  · have ro : o ∉ side G y x := by rw [comp]; exact fun n => n root
    have xo : x ∉ side G y x := by rw [comp]; exact fun n => n X
    exact ⟨⟨_, ro, y, x, xy.symm, rfl⟩, Or.inr ⟨Y, xo⟩⟩
  · refine ⟨⟨side G x y, root, x, y, xy, rfl⟩, Or.inl ⟨X, ?_⟩⟩; rw [comp] at Y; exact Y

private lemma wall_convex (conn : G.Connected) (bip : G.IsBipartite) (all : AllConvex G) {o}
    (s : Walls G o) : Convex G s.val ∧ Convex G s.valᶜ := by
  obtain ⟨a, b, ab, eq⟩ := s.prop.2; rw [eq, ← opposite G conn bip ab]; exact ⟨all ab, all ab.symm⟩
open Classical in
private lemma canonical_wall (conn : G.Connected) (bip : G.IsBipartite) (all : AllConvex G) {o}
    (s : Walls G o) {x y} (xy : G.Adj x y) (ne : ¬(x ∈ s.val ↔ y ∈ s.val)) :
    s.val = if o ∈ side G x y then side G y x else side G x y := by
  classical
  obtain ⟨cv, cc⟩ := wall_convex G conn bip all s
  by_cases hx : x ∈ s.val
  · have hy : y ∉ s.val := fun h => ne (iff_of_true hx h)
    have eq := crossing G conn bip cv cc xy hx hy; have out := s.prop.1
    rw [eq] at out; simp [out, eq]
  · have hy : y ∈ s.val := by by_contra h; exact ne (iff_of_false hx h)
    have eq := crossing G conn bip cv cc xy.symm hy hx; have out := s.prop.1
    rw [eq, opposite G conn bip xy] at out
    simp [eq, show o ∈ side G x y from Classical.not_not.mp out]

private lemma different {o x y : V} {s : Walls G o} :
    code G o x s ≠ code G o y s ↔ ¬(x ∈ s.val ↔ y ∈ s.val) := by
  classical simp [code]

/-- **Unique cut crossed by an edge.** In a bipartite graph with convex semicubes, adjacent
vertices have different membership bits at exactly one root-oriented cut.

Source: Ovchinnikov, [§3, Theorem 3.4(v), pp. 9–10](https://arxiv.org/pdf/0704.0010#page=10). -/
public theorem edge_coordinate (conn : G.Connected) (bip : G.IsBipartite)
    (all : ∀ ⦃a b⦄, G.Adj a b → Convex G (side G a b)) (o : V) {x y} (xy : G.Adj x y) :
    ∃! s : Walls G o, code G o x s ≠ code G o y s := by
  classical
  obtain ⟨s, hs⟩ := split G conn bip o xy
  have dif : ¬(x ∈ s.val ↔ y ∈ s.val) := by rcases hs with h | h <;> tauto
  exact ⟨s, (different G).mpr dif, fun t ht => Subtype.ext
    ((canonical_wall G conn bip all t xy ((different G).mp ht)).trans
      (canonical_wall G conn bip all s xy dif).symm)⟩

private def tally {I : Type*} (x y : I → Bool) (i : I) : ℕ := if x i = y i then 0 else 1
private lemma ham_sum {I : Type*} [Fintype I] (x y : I → Bool) :
    hammingDist x y = ∑ i, tally x y i := by
  classical simp [hammingDist, tally, Finset.card_filter, ite_not]
private lemma ham_step {I : Type*} [Fintype I] {x y : I → Bool} {i} (flip : x i ≠ y i)
    (rest : ∀ j, x j ≠ y j → j = i) (z : I → Bool) (hz : z i = y i) :
    hammingDist x z = hammingDist y z + 1 := by
  classical
  rw [ham_sum, ham_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (tally y z) (Finset.mem_univ i)]
  have eq : ∀ j ∈ Finset.univ.erase i, tally x z j = tally y z j := by
    intro j hj; have same : x j = y j := by by_contra k; exact (Finset.mem_erase.mp hj).1 (rest _ k)
    simp only [tally, same]
  have one : tally x z i = 1 := by simp [tally, hz, flip]
  have zero : tally y z i = 0 := by simp [tally, hz]
  rw [Finset.sum_congr rfl eq, one, zero, Nat.add_zero]

/-- **The semicube embedding is isometric.** For a connected bipartite graph with convex
semicubes and finitely many rooted walls, the Hamming distance between the canonical codes
counts the distinct cuts separating the two vertices, exactly their graph distance. On each
step of a geodesic to the target the single differing bit moves toward the target.

Source: Ovchinnikov, [§3, proof of Theorem 3.4(iii)⇒(i), p. 10](https://arxiv.org/pdf/0704.0010#page=10). -/
public theorem distance (conn : G.Connected) (bip : G.IsBipartite)
    (all : ∀ ⦃a b⦄, G.Adj a b → Convex G (side G a b))
    (o : V) [Fintype (Walls G o)] (x y : V) :
    hammingDist (code G o x) (code G o y) = G.dist x y := by
  classical
  obtain ⟨p, geod⟩ := conn.exists_walk_length_eq_dist x y
  induction p with
  | nil => simp
  | @cons a b z ab q ih =>
    have g := geod; rw [Walk.length_cons] at g
    have tri := conn.dist_triangle (u := a) (v := b) (w := z)
    rw [dist_eq_one_iff_adj.mpr ab] at tri
    have lo := dist_le q; have short : q.length = G.dist b z := by omega
    obtain ⟨s, flip, rest⟩ := edge_coordinate G conn bip all o ab
    have kz : code G o z s = code G o b s := by
      obtain ⟨cv, cc⟩ := wall_convex G conn bip all s
      have between : G.dist a b + G.dist b z = G.dist a z := by
        rw [dist_eq_one_iff_adj.mpr ab]; omega
      have nf := (different G).mp flip
      by_cases ha : a ∈ s.val
      · have hb : b ∉ s.val := fun h => nf (iff_of_true ha h)
        have hz : z ∉ s.val := fun h => hb (cv ha h between); simp [code, hz, hb]
      · have hb : b ∈ s.val := by by_contra h; exact nf (iff_of_false ha h)
        have hz : z ∈ s.val := by by_contra h; exact (cc ha h between) hb
        simp [code, hz, hb]
    rw [ham_step flip rest _ kz, ih short, ← short, g]

private lemma ham_one {I : Type*} [Fintype I] (x y : I → Bool) :
    hammingDist x y = 1 ↔ ∃! i, x i ≠ y i := by
  classical
  simp only [hammingDist, Finset.card_eq_one_iff_existsUnique, Finset.mem_filter,
    Finset.mem_univ, true_and]
private lemma bits {I : Type*} {x y z : I → Bool} {i} (ne : x i ≠ y i) : z i = x i ∨ z i = y i := by
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all
private lemma ham_side {I : Type*} [Fintype I] {x y : I → Bool} {i} (hi : x i ≠ y i)
    (uniq : ∀ j, x j ≠ y j → j = i) (z : I → Bool) :
    hammingDist z x < hammingDist z y ↔ z i = x i := by
  rw [hammingDist_comm z x, hammingDist_comm z y]; rcases bits (z := z) hi with hz | hz
  · have eq := ham_step hi.symm (fun j h => uniq j h.symm) z hz
    exact ⟨fun _ => hz, fun _ => by omega⟩
  · have eq := ham_step hi uniq z hz; exact ⟨by omega, fun h => (hi (h.symm.trans hz)).elim⟩
private lemma ham_interval {I : Type*} [Fintype I] (x y z : I → Bool) {i} (same : x i = y i)
    (eq : hammingDist x z + hammingDist z y = hammingDist x y) : z i = x i := by
  classical
  by_contra bad
  have tri (j) : tally x y j ≤ tally x z j + tally z y j := by
    unfold tally; split_ifs <;> grind
  have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ => tri j)).mp
    (by simpa only [Finset.sum_add_distrib, ← ham_sum] using eq.symm)
  have diff : z i ≠ y i := same ▸ bad
  simpa [tally, same, bad, diff] using h i (Finset.mem_univ i)

private lemma reindex {I J : Type*} [Fintype I] [Fintype J] (e : J ≃ I) (x y : I → Bool) :
    hammingDist (x ∘ e) (y ∘ e) = hammingDist x y := by
  rw [ham_sum, ham_sum]; exact Fintype.sum_equiv e _ _ (fun _ => rfl)
private lemma bit_of_edge {I : Type*} [Fintype I] {f : V → I → Bool}
    (iso : ∀ x y, hammingDist (f x) (f y) = G.dist x y) {a b} (ab : G.Adj a b) :
    ∃! i, f a i ≠ f b i :=
  (ham_one _ _).mp ((iso _ _).trans (dist_eq_one_iff_adj.mpr ab))
private lemma fiber_side {I : Type*} [Fintype I] {f : V → I → Bool}
    (iso : ∀ x y, hammingDist (f x) (f y) = G.dist x y) {a b} (ab : G.Adj a b) {i}
    (flip : f a i ≠ f b i) (z) : z ∈ side G a b ↔ f z i = f a i := by
  obtain ⟨j, hj, one⟩ := bit_of_edge G iso ab; obtain rfl := one _ flip
  exact (show G.dist z a < G.dist z b ↔ _ by rw [← iso, ← iso]; exact ham_side hj one _)
private lemma embedding_bip {I : Type*} [Fintype I] {f : V → I → Bool} (o : V)
    (iso : ∀ x y, hammingDist (f x) (f y) = G.dist x y) : G.IsBipartite := by
  refine ⟨fun x => Fin.ofNat 2 (hammingDist (f x) (f o)), fun {x y} xy eq => ?_⟩
  have mod : hammingDist (f x) (f o) % 2 = hammingDist (f y) (f o) % 2 := congrArg Fin.val eq
  obtain ⟨i, ne, one⟩ := bit_of_edge G iso xy; rcases bits (z := f o) ne with hx | hy
  · have k := ham_step ne.symm (fun j h => one j h.symm) (f o) hx; omega
  · have k := ham_step ne one (f o) hy; omega
private lemma embedding_convex {I : Type*} [Fintype I] {f : V → I → Bool}
    (iso : ∀ x y, hammingDist (f x) (f y) = G.dist x y) : AllConvex G := by
  intro a b ab x y z hx hy meet; obtain ⟨i, flip, _⟩ := bit_of_edge G iso ab
  have bit := fiber_side G iso ab flip
  rw [← iso, ← iso, ← iso] at meet
  exact (bit _).mpr ((ham_interval _ _ _ (((bit _).mp hx).trans ((bit _).mp hy).symm) meet).trans
    ((bit _).mp hx))
private lemma walls_finite [Finite V] (o : V) : Finite (Walls G o) := by
  classical let _ := Fintype.ofFinite V; exact inferInstanceAs (Finite {s : Set V // _})

private lemma number_axes (conn : G.Connected) (bip : G.IsBipartite) (all : AllConvex G) (o : V)
    [Fintype (Walls G o)] : ∃ f : V ↪ (Fin (Fintype.card (Walls G o)) → Bool),
      ∀ x y, hammingDist (f x) (f y) = G.dist x y := by
  let e := (Fintype.equivFin (Walls G o)).symm
  let f (x : V) := code G o x ∘ e
  have iso (x y : V) : hammingDist (f x) (f y) = G.dist x y :=
    (reindex e _ _).trans (distance G conn bip all o x y)
  exact ⟨⟨f, fun x y eq => conn.dist_eq_zero_iff.mp (by rw [← iso, eq, hammingDist_self])⟩, iso⟩

/-- **Djoković's partial-cube characterization.** A finite connected simple graph is an
isometric subgraph of a finite Boolean cube if and only if it is bipartite and every oriented
edge semicube is geodesically convex. The embedding uses precisely the distinct rooted cuts.

Source: Djoković's characterization in Ovchinnikov, [§3, Theorem 3.4(i–ii), pp. 9–10](https://arxiv.org/pdf/0704.0010#page=10). -/
public theorem characterization [Finite V] (conn : G.Connected) : G.IsPartialCube ↔
    G.IsBipartite ∧ ∀ ⦃a b⦄, G.Adj a b → Convex G (side G a b) := by
  classical
  let o := conn.nonempty.some
  constructor
  · rintro ⟨n, f, iso⟩; exact ⟨embedding_bip G o iso, embedding_convex G iso⟩
  · rintro ⟨bip, all⟩; have := walls_finite G o; let _ := Fintype.ofFinite (Walls G o)
    exact ⟨_, number_axes G conn bip all o⟩

private lemma walk_bit {I : Type*} {f : V → I → Bool} {i x y} (p : G.Walk x y)
    (ne : f x i ≠ f y i) :
    ∃ a b, G.Adj a b ∧ f a i ≠ f b i := by
  induction p with
  | nil => exact (ne rfl).elim
  | @cons a b z ab q ih =>
    by_cases same : f a i = f b i
    · exact ih (same ▸ ne)
    · exact ⟨a, b, ab, same⟩

/-- **Active coordinate classes of any embedding.** With the root bit as reference, each
nonconstant coordinate cuts out the vertices with the opposite bit. These cuts are in
bijection with intrinsic rooted semicubes, independently of the chosen cube or extra constant
coordinates. On an edge the corresponding semicube is exactly one coordinate fiber.

Source: Ovchinnikov, [§5, Theorem 5.1 and Lemma 5.1, p. 14](https://arxiv.org/pdf/0704.0010#page=14), for essential coordinates, semicubes and isometric dimension. -/
public theorem active_axes {I : Type*} [Fintype I] (conn : G.Connected) (o : V) (f : V → I → Bool)
    (iso : ∀ x y, hammingDist (f x) (f y) = G.dist x y) :
    ∃ e : {i : I // ∃ x, f x i ≠ f o i} ≃ Walls G o, ∀ i, (e i).val = {x | f x i ≠ f o i} := by
  classical
  let A := {i : I // ∃ x, f x i ≠ f o i}
  have cut (i : A) : ∃ a b, G.Adj a b ∧ {x | f x i.val ≠ f o i.val} = side G a b := by
    obtain ⟨x, hx⟩ := i.prop; obtain ⟨a, b, ab, ne⟩ := walk_bit G (conn x o).some hx
    rcases bits (z := f o) ne with eq | eq
    · refine ⟨b, a, ab.symm, ?_⟩; ext z; rw [fiber_side G iso ab.symm ne.symm]; change _ ≠ _ ↔ _
      rcases bits (z := f z) ne with k | k <;> grind
    · refine ⟨a, b, ab, ?_⟩; ext z; rw [fiber_side G iso ab ne]; change _ ≠ _ ↔ _
      rcases bits (z := f z) ne with k | k <;> grind
  let wall (i : A) : Walls G o := ⟨{x | f x i.val ≠ f o i.val}, fun h => h rfl, cut i⟩
  have inj : Function.Injective wall := by
    intro i j eq; obtain ⟨x, hx⟩ := i.prop; obtain ⟨a, b, ab, ne⟩ := walk_bit G (conn x o).some hx
    have same (v : V) : (f v i.val ≠ f o i.val) ↔ (f v j.val ≠ f o j.val) :=
      Set.ext_iff.mp (congrArg Subtype.val eq) v
    have nj : f a j.val ≠ f b j.val := by
      intro bad; have both : (f a i.val ≠ f o i.val) ↔ (f b i.val ≠ f o i.val) :=
        (same a).trans (by rw [bad]; exact (same b).symm)
      rcases bits (z := f o) ne with h | h <;> grind
    obtain ⟨c, _, one⟩ := bit_of_edge G iso ab; exact Subtype.ext ((one _ ne).trans (one _ nj).symm)
  have surj : Function.Surjective wall := by
    intro s; obtain ⟨a, b, ab, eq⟩ := s.prop.2
    obtain ⟨i, ne, _⟩ := bit_of_edge G iso ab
    have sideBit := fiber_side G iso ab ne
    have root := s.prop.1; rw [eq, sideBit] at root
    refine ⟨⟨i, a, Ne.symm root⟩, Subtype.ext ?_⟩
    ext z; change (f z i ≠ f o i) ↔ z ∈ s.val; rw [eq, sideBit]
    cases ha : f a i <;> cases hz : f z i <;> cases ho : f o i <;> simp_all
  exact ⟨Equiv.ofBijective wall ⟨inj, surj⟩, fun _ => rfl⟩

/-- **Exact isometric dimension.** For a finite connected partial cube, the number of distinct
rooted semicubes is the least number of Boolean coordinates in a distance-preserving embedding.
It is attained, including with dimension zero for a single vertex; unused cube coordinates do
not lower this minimum.

Source: Ovchinnikov, [§5, Theorem 5.1, p. 14](https://arxiv.org/pdf/0704.0010#page=14), on the number of edge classes and isometric dimension. -/
public theorem dimension [Finite V] (conn : G.Connected) (pc : G.IsPartialCube) (o : V) :
    IsLeast {n : ℕ | ∃ f : V ↪ (Fin n → Bool), ∀ x y, hammingDist (f x) (f y) = G.dist x y}
      (Nat.card (Walls G o)) := by
  classical
  have := walls_finite G o; let _ := Fintype.ofFinite (Walls G o)
  obtain ⟨bip, all⟩ := (characterization G conn).mp pc
  constructor
  · rw [Nat.card_eq_fintype_card]; exact number_axes G conn bip all o
  · rintro n ⟨f, iso⟩; obtain ⟨e, _⟩ := active_axes G conn o f iso
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    simpa using Fintype.card_subtype_le (fun i => ∃ x, f x i ≠ f o i)

/-- **Djoković edge classes as coordinate changes.** In a partial cube, a pair $x,y$ crosses
the $ab$ partition precisely when the same Hamming coordinate changes between both pairs in any
isometric labeling. This is an intrinsic test independent of how the cube was labeled.

Source: Ovchinnikov, [§3, relation θ and Theorems 3.3–3.4, pp. 6–10](https://arxiv.org/pdf/0704.0010#page=9), and [§5, Lemma 5.1, p. 14](https://arxiv.org/pdf/0704.0010#page=14). -/
public theorem theta {I : Type*} [Fintype I] (f : V → I → Bool)
    (iso : ∀ x y, hammingDist (f x) (f y) = G.dist x y)
    {a b x y : V} (ab : G.Adj a b) :
    (¬(x ∈ side G a b ↔ y ∈ side G a b)) ↔ ∃ i, f a i ≠ f b i ∧ f x i ≠ f y i := by
  obtain ⟨i, hi, one⟩ := bit_of_edge G iso ab
  rw [fiber_side G iso ab hi, fiber_side G iso ab hi]; constructor
  · intro h; exact ⟨i, hi, fun e => h (by rw [e])⟩
  · rintro ⟨j, hj, ne⟩ eq; obtain rfl := one _ hj
    rcases bits (z := f a) ne with k | k <;> grind

private lemma parity_coloring (conn : G.Connected) (o : V)
    (different : ∀ ⦃a b⦄, G.Adj a b → G.dist o a ≠ G.dist o b) : G.IsBipartite := by
  refine ⟨fun x => Fin.ofNat 2 (G.dist o x), fun {a b} ab eq => ?_⟩
  have m : G.dist o a % 2 = G.dist o b % 2 := congrArg Fin.val eq
  have t := conn.dist_triangle (u := o) (v := a) (w := b); rw [dist_eq_one_iff_adj.mpr ab] at t
  have u := conn.dist_triangle (u := o) (v := b) (w := a); rw [dist_eq_one_iff_adj.mpr ab.symm] at u
  have ne := different ab; omega

/-- **Distance-table certificate.** A natural-valued table vanishes exactly on the diagonal,
increases by at most one along any edge (in either direction), and admits a decreasing step
from each vertex other than the destination. These finite local conditions certify all graph
distances and connectedness when a vertex exists.

Source: Ovchinnikov, [§2, pp. 3–4](https://arxiv.org/pdf/0704.0010#page=3), for shortest-path distances; this local certificate verifies the input to the semicube test. -/
public def Table (d : V → V → ℕ) : Prop := (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x a b, G.Adj a b → d x b ≤ d x a + 1) ∧ ∀ x b, x ≠ b → ∃ a, G.Adj b a ∧ d x a + 1 = d x b

/-- **Soundness and completeness of the distance certificate.** With a nonempty vertex type,
a table passes precisely when the graph is connected and its entries are the actual graph
distances. A decreasing walk gives the upper bound and the edge inequalities the lower bound.

Source: Ovchinnikov, [§2, pp. 3–4](https://arxiv.org/pdf/0704.0010#page=3), for graph distance. This certificate is an implementation consequence. -/
public theorem table_spec [Nonempty V] (d : V → V → ℕ) : Table G d ↔ G.Connected ∧ d = G.dist := by
  constructor
  · rintro ⟨zero, lip, down⟩
    have path (x b : V) : ∃ p : G.Walk b x, p.length = d x b := by
      generalize h : d x b = n; induction n using Nat.strong_induction_on generalizing b with
      | ind n ih =>
        by_cases same : x = b
        · subst b; exact ⟨.nil, (zero _ _).mpr rfl |>.symm.trans h⟩
        · obtain ⟨a, ba, dec⟩ := down x b same; obtain ⟨q, hq⟩ := ih (d x a) (by omega) a rfl
          exact ⟨.cons ba q, by rw [Walk.length_cons, hq, dec, h]⟩
    have conn : G.Connected := ⟨fun x y => ⟨(path y x).choose⟩⟩
    have bound (x a b : V) (p : G.Walk a b) : d x a ≤ d x b + p.length := by
      induction p with
      | nil => simp
      | cons ab q ih => have t := lip x _ _ ab.symm; rw [Walk.length_cons]; omega
    refine ⟨conn, ?_⟩; funext x b
    obtain ⟨q, hq⟩ := path x b; have low := dist_le q
    obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist b x; have high := bound x b x p
    rw [(zero x x).mpr rfl, hp, dist_comm (u := b) (v := x)] at high
    rw [hq, dist_comm (u := b) (v := x)] at low; omega
  · rintro ⟨conn, rfl⟩; refine ⟨fun _ _ => conn.dist_eq_zero_iff, ?_, ?_⟩
    · intro x a b ab; have h := conn.dist_triangle (u := x) (v := a) (w := b)
      rwa [dist_eq_one_iff_adj.mpr ab] at h
    · intro x b ne; obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist b x
      cases p with
      | nil => exact (ne rfl).elim
      | @cons _ a _ ba q =>
        refine ⟨a, ba, ?_⟩; rw [Walk.length_cons] at hp; have h := dist_le q
        have tri := conn.dist_triangle (u := x) (v := a) (w := b)
        rw [dist_eq_one_iff_adj.mpr ba.symm] at tri
        rw [dist_comm (u := b) (v := x)] at hp
        rw [dist_comm (u := a) (v := x)] at h; omega

/-- **Executable table and semicube test.** First verify the table, then test the parity
bipartition from the given root and the full metric-interval condition on every oriented
semicube. A malformed table is not a certificate of a partial cube.

Source: Ovchinnikov, [§3, Theorems 3.1 and 3.4, pp. 6, 9–10](https://arxiv.org/pdf/0704.0010#page=10), for bipartiteness and the semicube test. -/
@[expose] public def check [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (o : V) (d : V → V → ℕ) : Bool :=
  decide ((∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x a b, G.Adj a b → d x b ≤ d x a + 1) ∧
    (∀ x b, x ≠ b → ∃ a, G.Adj b a ∧ d x a + 1 = d x b) ∧
    (∀ a b, G.Adj a b → d o a ≠ d o b) ∧ ∀ a b, G.Adj a b → ∀ x y z,
      d x a < d x b → d y a < d y b → d x z + d z y = d x y → d z a < d z b)

/-- **Correctness of finite partial-cube recognition.** Success certifies the actual distance
table and connectedness as well as an isometric hypercube embedding; conversely all three
properties guarantee success, independently of the root used for the check.

Source: Ovchinnikov, [§3, Theorem 3.4, pp. 9–10](https://arxiv.org/pdf/0704.0010#page=10), on the intrinsic recognition condition. -/
public theorem check_spec [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (o : V) (d : V → V → ℕ) :
    check G o d = true ↔ G.Connected ∧ d = G.dist ∧ G.IsPartialCube := by
  let _ : Nonempty V := ⟨o⟩
  simp only [check, decide_eq_true_eq]; constructor
  · rintro ⟨z, l, p, par, cv⟩; obtain ⟨conn, rfl⟩ := (table_spec G d).mp ⟨z, l, p⟩
    exact ⟨conn, rfl, (characterization G conn).mpr
      ⟨parity_coloring G conn o (fun {a b} => par a b), fun {a b} => cv a b⟩⟩
  · rintro ⟨conn, rfl, pc⟩; obtain ⟨z, l, p⟩ := (table_spec G G.dist).mpr ⟨conn, rfl⟩
    obtain ⟨bip, all⟩ := (characterization G conn).mp pc
    refine ⟨z, l, p, ?_, fun a b => all (a := a) (b := b)⟩
    intro a b ab; have v := gap G conn bip ab o; omega

/-- **Distance in the Boolean hypercube graph.** The shortest-walk distance in the
existing hypercube graph is the Hamming distance on its Boolean vertices, including the
zero-dimensional cube. Correcting a differing bit gives a decreasing edge at each step.

Source: Ovchinnikov, [§2, pp. 2–3](https://arxiv.org/pdf/0704.0010#page=3), for symmetric-difference distance on cube vertices. -/
public theorem cube_metric (n : ℕ) : (hypercubeGraph n).Connected ∧
    (hypercubeGraph n).dist = fun x y => hammingDist x y := by
  classical
  have tab : Table (hypercubeGraph n) (fun x y => hammingDist x y) := by
    refine ⟨fun _ _ => hammingDist_eq_zero, ?_, ?_⟩
    · intro x a b ab; have one := (ham_one a b).mpr ((hypercubeGraph_adj ..).mp ab)
      exact one ▸ hammingDist_triangle x a b
    · intro x b ne; obtain ⟨i, hi⟩ : ∃ i, x i ≠ b i := by simpa [funext_iff] using ne
      let a := Function.update b i (x i); have ai : a i = x i := by simp [a]
      have flip : b i ≠ a i := ai ▸ hi.symm
      have uniq (j) (h : b j ≠ a j) : j = i := by by_contra k; exact h (by simp [a, k])
      exact ⟨a, (hypercubeGraph_adj ..).mpr ⟨i, flip, uniq⟩, by
        change hammingDist x a + 1 = hammingDist x b
        rw [hammingDist_comm x a, hammingDist_comm x b]; exact (ham_step flip uniq x ai.symm).symm⟩
  obtain ⟨conn, eq⟩ := (table_spec _ _).mp tab; exact ⟨conn, eq.symm⟩

/-- **Partial cubes as actual isometric graph embeddings.** The Hamming-label definition
agrees with admitting a graph embedding into the hypercube graph which preserves all shortest
path distances. In particular adjacency is reflected as well as preserved.

Source: Ovchinnikov, [§3, Theorem 3.4(i), pp. 9–10](https://arxiv.org/pdf/0704.0010#page=9). -/
public theorem graph_embedding : G.IsPartialCube ↔ ∃ (n : ℕ) (f : G ↪g hypercubeGraph n),
    ∀ x y, (hypercubeGraph n).dist (f x) (f y) = G.dist x y := by
  constructor
  · rintro ⟨n, f, iso⟩
    let g : G ↪g hypercubeGraph n := ⟨f, by
      intro a b; rw [hypercubeGraph_adj, ← ham_one, iso, dist_eq_one_iff_adj]⟩
    exact ⟨n, g, fun x y => (congrFun (congrFun (cube_metric n).2 (f x)) (f y)).trans (iso x y)⟩
  · rintro ⟨n, g, iso⟩
    exact ⟨n, g.toEmbedding, fun x y =>
      (congrFun (congrFun (cube_metric n).2 (g x)) (g y)).symm.trans (iso x y)⟩

/-- **Finite list of cut coordinates from a table.** For each oriented edge take the vertices
strictly closer to its first end, retain sides omitting the root and deduplicate equal sets.
These finite sets can be inspected directly, even before certifying the table.

Source: Ovchinnikov, [§3, Theorem 3.4, p. 10](https://arxiv.org/pdf/0704.0010#page=10), for orienting the distinct semicube partitions. -/
@[expose] public def masks [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (o : V) (d : V → V → ℕ) :
    Finset (Finset V) :=
  ((Finset.univ : Finset (V × V)).filter (fun e => G.Adj e.1 e.2 ∧ ¬ d o e.1 < d o e.2)).image
      fun e => Finset.univ.filter (fun x => d x e.1 < d x e.2)
private lemma masks_mem [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (o : V) (d : V → V → ℕ) (S : Finset V) :
    S ∈ masks G o d ↔ o ∉ S ∧ ∃ a b, G.Adj a b ∧ ∀ z, z ∈ S ↔ d z a < d z b := by
  constructor
  · intro h; obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_, ab, notLt⟩ := Finset.mem_filter.mp hab
    exact ⟨by simpa using notLt, a, b, ab, fun _ => by simp⟩
  · rintro ⟨out, a, b, ab, mem⟩
    refine Finset.mem_image.mpr ⟨(a, b),
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, ab, fun h => out ((mem o).mpr h)⟩, ?_⟩
    ext z; simpa using (mem z).symm
private noncomputable def maskEquiv [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (o : V) :
    ↥(masks G o G.dist) ≃ Walls G o := by
  classical
  let wall (m : ↥(masks G o G.dist)) : Walls G o := ⟨(m.val : Set V), by
    obtain ⟨out, a, b, ab, mem⟩ := (masks_mem G o _ _).mp m.prop
    exact ⟨out, a, b, ab, Set.ext mem⟩⟩
  refine Equiv.ofBijective wall ⟨fun _ _ eq =>
    Subtype.ext (Finset.coe_injective (congrArg Subtype.val eq)), ?_⟩
  intro s; obtain ⟨a, b, ab, hs⟩ := s.prop.2
  have m : s.val.toFinset ∈ masks G o G.dist :=
    (masks_mem G o _ _).mpr ⟨by simpa using s.prop.1, a, b, ab, fun z => by simp [hs, side]⟩
  exact ⟨⟨_, m⟩, Subtype.ext (by simp [wall])⟩

/-- **Verified coordinate extraction.** A passing table computes a minimum-size embedding:
label each vertex by membership in the computed masks. Its Hamming distances are the input
distances, and the number of returned masks is exactly the isometric dimension.

Source: Ovchinnikov, [§3, Theorem 3.4, p. 10](https://arxiv.org/pdf/0704.0010#page=10), and [§5, Theorem 5.1, p. 14](https://arxiv.org/pdf/0704.0010#page=14). -/
public theorem extract [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {o : V} {d : V → V → ℕ}
    (ok : check G o d = true) : (∀ x y, hammingDist (fun s : ↥(masks G o d) => decide (x ∈ s.val))
      (fun s : ↥(masks G o d) => decide (y ∈ s.val)) = d x y) ∧
    IsLeast {n : ℕ | ∃ f : V ↪ (Fin n → Bool), ∀ x y, hammingDist (f x) (f y) = G.dist x y}
      (masks G o d).card := by
  classical
  obtain ⟨conn, rfl, pc⟩ := (check_spec G o d).mp ok
  obtain ⟨bip, all⟩ := (characterization G conn).mp pc
  let e := maskEquiv G o; let _ := Fintype.ofEquiv _ e
  have bits' (x) : (fun s : ↥(masks G o G.dist) => decide (x ∈ s.val)) = code G o x ∘ e := by
    funext s; simp [code, maskEquiv, e, Equiv.ofBijective]
  constructor
  · intro x y; rw [bits', bits', reindex]; exact distance G conn bip all o x y
  · have eq := Nat.card_congr e; rw [Nat.card_eq_fintype_card, Fintype.card_coe] at eq
    rw [eq]; exact dimension G conn pc o

/-- **Rigidity of cube coordinates.** Two distance-preserving Boolean labelings of a connected
graph have the same nonconstant coordinate system, up to a bijection of the active indices
and independent bit flips. Comparing with the value at a fixed root cancels each flip.
Constant coordinates in either labeling are discarded, not assumed absent.

Source: Ovchinnikov, [§5, Theorem 5.1, Proposition 5.1 and Lemma 5.1, p. 14](https://arxiv.org/pdf/0704.0010#page=14); this compares the two embeddings via their intrinsic cuts. -/
public theorem rigidity {I J : Type*} [Fintype I] [Fintype J] (conn : G.Connected) (o : V)
    (f : V → I → Bool) (g : V → J → Bool) (hf : ∀ x y, hammingDist (f x) (f y) = G.dist x y)
    (hg : ∀ x y, hammingDist (g x) (g y) = G.dist x y) :
    ∃ e : {i : I // ∃ x, f x i ≠ f o i} ≃ {j : J // ∃ x, g x j ≠ g o j},
      ∀ i x, (f x i.val != f o i.val) = (g x (e i).val != g o (e i).val) := by
  obtain ⟨p, hp⟩ := active_axes G conn o f hf; obtain ⟨q, hq⟩ := active_axes G conn o g hg
  let e := p.trans q.symm; refine ⟨e, ?_⟩; intro i x
  have eq : (p i).val = (q (e i)).val := by simp [e]
  rw [hp, hq] at eq; have bit := Set.ext_iff.mp eq x
  change (f x i.val ≠ f o i.val ↔ g x (e i).val ≠ g o (e i).val) at bit
  apply Bool.eq_iff_iff.mpr; simpa only [bne_iff_ne] using bit

/-- **Distance-sum test for two edges.** On a connected bipartite graph a pair $x,y$ crosses
the cut of $ab$ exactly when the sum of the parallel endpoint distances differs from the sum
of the crossed distances. In particular the test is symmetric for two edges, even before
assuming a hypercube embedding.

Source: Ovchinnikov, [§3, Definition 3.2 and Theorem 3.2, pp. 6–7](https://arxiv.org/pdf/0704.0010#page=7), identifying the Djoković and Winkler relations on bipartite graphs. -/
public theorem distance_sum (conn : G.Connected) (bip : G.IsBipartite) {a b} (ab : G.Adj a b)
    (x y : V) :
    (¬(x ∈ side G a b ↔ y ∈ side G a b)) ↔ G.dist x a + G.dist y b ≠ G.dist x b + G.dist y a := by
  have h := gap G conn bip ab x; have k := gap G conn bip ab y
  change (¬(G.dist x a < G.dist x b ↔ G.dist y a < G.dist y b)) ↔ _; omega

end Semicube
end SimpleGraph
