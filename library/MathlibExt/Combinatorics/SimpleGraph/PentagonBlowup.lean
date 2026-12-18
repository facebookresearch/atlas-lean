/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Pentagon blow-ups at the triangle-free minimum-degree boundary

Saturate the graph inside the triangle-free graphs. A five-wheel structure of parameter
one supplies a pentagon there. Counting incidences with its five vertices recovers the
parts; counting the available neighbors in the original graph forces every permitted edge.
-/
namespace SimpleGraph.PentagonBlowup
open Finset

private abbrev P := cycleGraph 5
variable {V : Type*} {G H : SimpleGraph V}

/-- **Complete blow-up of the pentagon.** Two vertices are adjacent precisely when their
first labels are adjacent on the five-cycle. Each label carries `t` independent twins.

Source: Chen, Li and Wang, [*On the structure of graphs with given odd girth and large algebraic connectivity*, §2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=4). -/
@[expose] public def model (t : ℕ) : SimpleGraph (Fin 5 × Fin t) := (cycleGraph 5).comap Prod.fst

/-- **A balanced pentagon partition on the given vertex set.** A labelling $c:V\to\mathrm{Fin}\,5$
is a balanced pentagon partition of $G$ of width $t$ when $t>0$, each fiber
$\{x \mid c(x)=i\}$ has exactly $t$ elements, and two vertices $x,y$ are adjacent in $G$
exactly when $c(x)$ and $c(y)$ are adjacent on the five-cycle.

Source: Chen, Li and Wang, [§1, p. 1 and §2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=1), balanced odd-cycle blow-ups. -/
@[expose] public def Partition (G : SimpleGraph V) (t : ℕ) (c : V → Fin 5) : Prop := 0 < t ∧
    (∀ i, Nat.card {x // c x = i}=t) ∧ ∀ x y, G.Adj x y ↔ (cycleGraph 5).Adj (c x) (c y)

private lemma not_triangle (free : G.CliqueFree 3) {x y z : V} (xy : G.Adj x y) (xz :
    G.Adj x z) : ¬ G.Adj y z := by
  classical
  intro yz; exact free {x, y, z} (is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)

private lemma pentagon {H : SimpleGraph V} (sat : Maximal (fun J :
    SimpleGraph V => J.CliqueFree 3) H) (non : ¬ H.Colorable 2) : Nonempty (P →g H) := by
  classical
  have nc : ¬H.IsCompleteMultipartite := fun h => non
    ((colorable_iff_isCompleteMultipartite_of_maximal_cliqueFree (r := 2) sat).mpr h)
  obtain ⟨v, w, z, s, t, hw⟩ :=
    exists_isFiveWheelLike_of_maximal_cliqueFree_not_isCompleteMultipartite (r := 1) sat nc
  obtain ⟨a, ha⟩ := card_pos.mp (hw.card_left ▸ Nat.zero_lt_one)
  obtain ⟨b, hb⟩ := card_pos.mp (hw.card_right ▸ Nat.zero_lt_one)
  have va := hw.isNClique_left.1 (mem_insert_self ..) (mem_insert_of_mem ha)
    (fun h => hw.notMem_left (h ▸ ha))
  have wa := hw.isNClique_fst_left.1 (mem_insert_self ..) (mem_insert_of_mem ha)
    (fun h => hw.fst_notMem (h ▸ ha))
  have vb := hw.isNClique_right.1 (mem_insert_self ..) (mem_insert_of_mem hb)
    (fun h => hw.notMem_right (h ▸ hb))
  have zb := hw.isNClique_snd_right.1 (mem_insert_self ..) (mem_insert_of_mem hb)
    (fun h => hw.snd_notMem (h ▸ hb))
  have wz := hw.isPathGraph3Compl.adj
  -- The singleton clique extensions give the two length-two arms v-a-w and v-b-z.
  let f : Fin 5 → V := ![v, a, w, z, b]
  refine ⟨⟨f, ?_⟩⟩; intro i j e
  fin_cases i <;> fin_cases j <;> first
    | exact va | exact va.symm | exact wa | exact wa.symm
    | exact wz | exact wz.symm | exact zb | exact zb.symm | exact vb | exact vb.symm
    | exact False.elim ((by decide : ¬P.Adj _ _) e)

private def Good (s : Finset (Fin 5)) := ∀ i ∈ s, ∀ j ∈ s, ¬P.Adj i j

private instance (s : Finset (Fin 5)) : Decidable (Good s) := inferInstanceAs (Decidable
    (∀ i ∈ s, ∀ j ∈ s, ¬P.Adj i j))

private lemma small : ∀ s : Finset (Fin 5), Good s → s.card ≤ 2 := by decide +kernel

private lemma classify : ∀ s : Finset
    (Fin 5), Good s → s.card = 2 → ∃ i, s = P.neighborFinset i := by
  decide +kernel

private lemma faithful : ∀ i j : Fin 5, P.neighborFinset i = P.neighborFinset j → i = j := by
  decide +kernel

private lemma separate : ∀ i j : Fin 5, Disjoint (P.neighborFinset i)
    (P.neighborFinset j) → P.Adj i j := by
  intro i j dis; have h := Finset.disjoint_left.mp dis
  exact (by decide +kernel : ∀ i j : Fin 5, (∀ k ∈ P.neighborFinset i, k ∉ P.neighborFinset j) →
    P.Adj i j) i j h

private lemma project [Fintype V] [DecidableRel H.Adj] (free : H.CliqueFree 3) (dense :
    2 * Fintype.card V ≤ 5 * H.minDegree) (f : P →g H) : ∃ c : V → Fin 5, Function.Surjective c ∧
      ∀ ⦃x y⦄, H.Adj x y → P.Adj (c x) (c y) := by
  classical
  -- Count positions, so no unproved injectivity of the pentagon map is needed.
  let hit (x : V) := univ.filter fun i : Fin 5 => H.Adj x (f i)
  have good (x) : Good (hit x) := by
    intro i hi j hj ij
    exact not_triangle free (mem_filter.mp hi).2 (mem_filter.mp hj).2 (f.map_rel ij)
  have cap (x) := small (hit x) (good x)
  have eq : (∑ x, (hit x).card) = ∑ i : Fin 5, H.degree (f i) := by
    simp only [hit, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
    apply sum_congr rfl; intro v _; simp [adj_comm]
  have low : (∑ _ : Fin 5, H.minDegree) ≤ ∑ i : Fin 5, H.degree (f i) :=
    sum_le_sum (fun i _ => H.minDegree_le_degree (f i))
  -- The five lower bounds already exhaust the two-incidences-per-vertex upper bound.
  have exactSize (v : V) : (hit v).card = 2 := by
    by_contra bad
    have less := sum_lt_sum (s := (univ : Finset V)) (f := fun x => (hit x).card) (g :=
      fun _ => 2) (fun i _ => cap i) ⟨v, mem_univ _, by have := cap v; omega⟩
    rw [eq] at less
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at less low; omega
  choose c hc using fun v => classify (hit v) (good v) (exactSize v)
  have back (i : Fin 5) : c (f i) = i := by
    apply faithful
    rw [← hc]
    have deg : ∀ j : Fin 5, 2 ≤ (P.neighborFinset j).card := by decide +kernel
    symm; apply eq_of_subset_of_card_le _ (by rw [exactSize]; exact deg i)
    intro j m; exact mem_filter.mpr ⟨mem_univ _, f.map_rel ((P.mem_neighborFinset ..).mp m)⟩
  refine ⟨c, fun i => ⟨f i, back i⟩, ?_⟩
  intro x y xy; apply separate; apply Finset.disjoint_left.mpr
  intro i hx hy
  rw [← hc] at hx hy; exact not_triangle free (mem_filter.mp hx).2.symm (mem_filter.mp hy).2.symm xy

section Counting
variable [Fintype V] [DecidableRel G.Adj]

private def part (c : V → Fin 5) (i) := univ.filter fun v => c v = i

private def allowed (c : V → Fin 5) (i) := univ.filter fun v => P.Adj i (c v)

private lemma total (c : V → Fin 5) : (∑ i, (part c i).card) = Fintype.card V := by
  exact (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f :=
    c) (fun _ _ => mem_univ _)).symm.trans card_univ

private lemma two_parts (c : V → Fin 5) (i : Fin 5) : (allowed c i).card = (part c
    (i - 1)).card + (part c (i + 1)).card := by
  classical
  have nbr := (by decide +kernel : ∀ i j : Fin 5, P.Adj i j ↔ j = i - 1 ∨ j = i + 1) i
  have ne := (by decide +kernel : ∀ i : Fin 5, i - 1 ≠ i + 1) i
  have un : allowed c i = part c (i - 1) ∪ part c (i + 1) := by ext v; simp [allowed, part, nbr]
  rw [un, card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro v a b; exact ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

private lemma total_allowed (c : V → Fin 5) : (∑ i, (allowed c i).card) = 2 * Fintype.card V := by
  rw [← total c]; simp_rw [two_parts]; rw [sum_add_distrib]
  have perm (a : Fin 5) : (∑ i : Fin 5, (part c (i + a)).card) = ∑ i, (part c i).card :=
    Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
  simp only [sub_eq_add_neg, perm, two_mul]

/-- **Rigidity of a surjective pentagon homomorphism.** Let $G$ be a finite graph and let
$c:V\to\mathrm{Fin}\,5$ be surjective and send every edge of $G$ to an edge of the five-cycle.
If $2|V|\le 5\delta(G)$, then $c$ is a balanced pentagon partition of $G$ of some width.

Source: equality argument derived using the blow-up degree formula in Chen et al., [§2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=4). -/
public theorem rigid_of_map (c : V → Fin 5) (onto : Function.Surjective c) (hom :
    ∀ ⦃x y⦄, G.Adj x y → (cycleGraph 5).Adj (c x) (c y)) (dense : 2 * Fintype.card V ≤
      5 * G.minDegree) : ∃ t, Partition G t c := by
  classical
  have sub (x) : G.neighborFinset x ⊆ allowed c (c x) := by
    intro y m; exact mem_filter.mpr ⟨mem_univ _, hom ((G.mem_neighborFinset ..).mp m)⟩
  have cap (i) : G.minDegree ≤ (allowed c i).card := by
    obtain ⟨x, rfl⟩ := onto i; exact (G.minDegree_le_degree x).trans (card_le_card (sub x))
  have sat (i : Fin 5) : (allowed c i).card = G.minDegree := by
    by_contra miss
    have lt := sum_lt_sum (s := (univ : Finset (Fin 5))) (f := fun _ => G.minDegree) (g :=
      fun j => (allowed c j).card) (fun j _ => cap j) ⟨i, mem_univ _, by have := cap i; omega⟩
    rw [total_allowed] at lt
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at lt; omega
  have all (x) : G.neighborFinset x = allowed c (c x) :=
    eq_of_subset_of_card_le (sub x) (by rw [sat]; exact G.minDegree_le_degree x)
  -- The five consecutive capacity equations determine all five part sizes.
  let s (i) := (part c i).card
  have eq (i : Fin 5) : s (i - 1) + s (i + 1) = G.minDegree := (two_parts c i).symm.trans (sat i)
  have h0 : s 4 + s 1 = G.minDegree := eq 0; have h1 : s 0 + s 2 = G.minDegree := eq 1
  have h2 : s 1 + s 3 = G.minDegree := eq 2
  have h3 : s 2 + s 4 = G.minDegree := eq 3; have h4 : s 3 + s 0 = G.minDegree := eq 4
  have same (i : Fin 5) : s i = s 0 := by
    fin_cases i
    · rfl
    · change s 1 = s 0; omega
    · change s 2 = s 0; omega
    · change s 3 = s 0; omega
    · change s 4 = s 0; omega
  obtain ⟨x, hx⟩ := onto 0
  refine ⟨s 0, card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩, ?_, ?_⟩
  · intro i; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact same i
  · intro v w; rw [← G.mem_neighborFinset, all]; simp [allowed]

/-- **Boundary classification on the original labels.** If a finite graph $G$ is
triangle-free, is not bipartite and satisfies $2|V|\le 5\delta(G)$, then $G$ has a balanced
pentagon partition of some width.

Source: Chen et al., [Theorem 1.1 and the balanced odd-cycle example, p. 1; §2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=1),
state the strict bound and the blow-ups attaining it; the equality characterization is derived
here. -/
public theorem exists_partition (free : G.CliqueFree 3) (non : ¬G.IsBipartite) (dense :
    2 * Fintype.card V ≤ 5 * G.minDegree) : ∃ t c, Partition G t c := by
  classical
  obtain ⟨H, inc, sat⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun J : SimpleGraph V => J.CliqueFree 3) G free
  have hn : ¬H.IsBipartite := fun h => non (Colorable.mono_left inc h)
  obtain ⟨f⟩ := pentagon sat hn
  have hd : 2 * Fintype.card V ≤ 5 * H.minDegree :=
    dense.trans (Nat.mul_le_mul_left 5 (minDegree_le_minDegree inc))
  obtain ⟨c, onto, hom⟩ := project sat.1 hd f
  obtain ⟨t, h⟩ := rigid_of_map c onto (fun {x y} xy => hom (inc xy)) dense; exact ⟨t, c, h⟩
end Counting

-- Each vertex is sent to its label and its position inside its fiber; the choice of fiber
-- enumerations does not affect the edge relation, which depends only on the labels.
/-- **An isomorphism to the standard balanced blow-up.** On a finite vertex set, if $c$ is a
balanced pentagon partition of $G$ of width $t$, this is an isomorphism from $G$ to `model t`
whose first coordinate is the label $c$.

Source: labeled form of Chen et al., [§2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=4). -/
public noncomputable def isoOfPartition [Finite V] {c : V → Fin 5} {t : ℕ} (h :
    Partition G t c) : G ≃g model t := by
  classical
  let idx (i : Fin 5) : {x // c x = i} ≃ Fin t := Finite.equivFinOfCardEq (h.2.1 i)
  let f (x : V) : Fin 5 × Fin t := (c x, idx (c x) ⟨x, rfl⟩)
  let g (p : Fin 5 × Fin t) : V := ((idx p.1).symm p.2).val
  have gf (x : V) : g (f x) = x := by simp [f, g]
  have fg (p : Fin 5 × Fin t) : f (g p) = p := by
    obtain ⟨i, j⟩ := p; obtain ⟨⟨x, hx⟩, rfl⟩ := (idx i).surjective j; subst i; simp [f, g]
  exact { toEquiv := ⟨f, g, gf, fg⟩, map_rel_iff' := fun {a b} => (h.2.2 a b).symm }

/-- **Decidable adjacency of the balanced model.** The edge test is just adjacency of the
first coordinates on the five-cycle; the second coordinates do not enter.

Source: Chen et al., [§2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=4), complete blow-ups. -/
public instance modelDecidable (t : ℕ) : DecidableRel (model t).Adj :=
    fun x y => inferInstanceAs (Decidable ((cycleGraph 5).Adj x.1 y.1))

-- At width zero the model is empty and isomorphic to itself, but cannot supply a `Partition`,
-- which requires positive width.
/-- **Read a partition from a labeled model of positive width.** If $t>0$ and $e$ is an
isomorphism from $G$ to `model t`, then the labelling that sends $x$ to the first coordinate of
$e(x)$ is a balanced pentagon partition of $G$ of width $t$.

Source: Chen et al., [§2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=4). -/
public theorem partition_of_iso {t : ℕ} (ht : 0 < t) (e : G ≃g model t) : Partition G t
    (fun x => (e x).1) := by
  refine ⟨ht, fun i => ?_, fun x y => e.map_rel_iff.symm⟩
  let idx : {x : V // (e x).1 = i} ≃ Fin t := {
    toFun := fun x => (e x.val).2
    invFun := fun j => ⟨e.symm (i, j), by simp⟩
    left_inv := fun x => Subtype.ext (e.injective (by simp [← x.property]))
    right_inv := fun _ => by simp }
  exact (Nat.card_congr idx).trans (Nat.card_fin _)

private lemma surj [Finite V] {c : V → Fin 5} {t} (h : Partition G t c) : Function.Surjective c :=
    by
  intro i; have pos : 0 < Nat.card {x // c x = i} := (h.2.1 i).symm ▸ h.1
  obtain ⟨x, hx⟩ := (Finite.card_pos_iff.mp pos).some; exact ⟨x, hx⟩

/-- **Order and regular degree in the original graph.** If $c$ is a balanced pentagon
partition of the finite graph $G$ of width $t$, then $G$ has $5t$ vertices and every vertex
has degree $2t$.

Source: Chen et al., [§1, p. 1 and §2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=1), order and blow-up degrees. -/
public theorem parameters [Fintype V] [DecidableRel G.Adj] {c : V → Fin 5} {t} (h :
    Partition G t c) : Fintype.card V = 5 * t ∧ G.IsRegularOfDegree (2 * t) := by
  classical
  have size (i) : (part c i).card = t := by
    have m := h.2.1 i; rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at m
  refine ⟨by rw [← total c]; simp [size], fun x => ?_⟩
  have eq : G.neighborFinset x = allowed c (c x) := by
    ext v; simp [allowed, mem_neighborFinset, h.2.2]
  rw [← card_neighborFinset_eq_degree, eq, two_parts, size, size, two_mul]

-- A triangle would project to a triangle in the five-cycle; one vertex per class embeds a
-- five-cycle, which excludes a two-coloring.
/-- **Triangle-free and nonbipartite witnesses.** On a finite vertex set, if $c$ is a
balanced pentagon partition of $G$ of width $t$, then $G$ is triangle-free and not bipartite.

Source: Chen et al., [§1, p. 1](https://arxiv.org/pdf/2608.30799v1#page=1), sharp odd-cycle blow-ups. -/
public theorem obstruction [Finite V] {c : V → Fin 5} {t} (h : Partition G t c) :
    G.CliqueFree 3 ∧ ¬G.IsBipartite := by
  classical
  choose f hf using surj h
  let back : P →g G := ⟨f, fun {i j} m => (h.2.2 _ _).mpr (by simpa only [hf] using m)⟩
  refine ⟨?_, fun bi => ?_⟩
  · intro S hs; obtain ⟨x, y, z, xy, xz, yz, _⟩ := is3Clique_iff.mp hs
    have no := (by decide +kernel : ∀ i j k : Fin 5, P.Adj i j → P.Adj i k → ¬P.Adj j k)
    exact no _ _ _ ((h.2.2 ..).mp xy) ((h.2.2 ..).mp xz) ((h.2.2 ..).mp yz)
  · have impossible := chromaticNumber_le_iff_colorable.mpr (Colorable.of_hom back bi)
    rw [chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)] at impossible
    exact (by decide : ¬(3 : ℕ∞) ≤ 2) impossible

-- No connectedness or maximality of the input is assumed.
/-- **Rigidity at the inclusive two-fifths threshold.** A finite graph $G$ on $n$ vertices with
minimum degree $\delta$ is triangle-free, is not bipartite and satisfies $5\delta\ge2n$ if and
only if $G$ is isomorphic to `model t` for some $t>0$, the balanced complete blow-up of the
pentagon with parts of size $t$.

Source: Chen et al., [Theorem 1.1 and preceding example, p. 1](https://arxiv.org/pdf/2608.30799v1#page=1),
state the strict bound and the blow-ups attaining it; the equality characterization is derived
here. -/
public theorem rigidity [Fintype V] [DecidableRel G.Adj] :
    (G.CliqueFree 3 ∧ ¬G.IsBipartite ∧ 2 * Fintype.card V ≤ 5 * G.minDegree) ↔ ∃ t : ℕ, 0 < t ∧
      Nonempty (G ≃g model t) := by
  constructor
  · rintro ⟨free, non, dense⟩
    obtain ⟨t, c, h⟩ := exists_partition free non dense; exact ⟨t, h.1, ⟨isoOfPartition h⟩⟩
  · rintro ⟨t, pos, ⟨e⟩⟩; have h := partition_of_iso pos e; have ⟨n, reg⟩ := parameters h
    have : Nonempty V := ⟨e.symm (0, ⟨0, pos⟩)⟩
    refine ⟨(obstruction h).1, (obstruction h).2, ?_⟩; rw [n, reg.minDegree_eq]; omega

/-- **Twin classes are exactly the five parts.** On a finite vertex set, if $c$ is a
balanced pentagon partition of $G$ of width $t$, then two vertices have the same open
neighborhood exactly when they have the same label.

Source: structural consequence of complete blow-up adjacency in Chen et al., [§2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=4). -/
public theorem twins [Finite V] {c : V → Fin 5} {t} (h : Partition G t c) (x y : V) :
    G.neighborSet x = G.neighborSet y ↔ c x = c y := by
  constructor
  · intro eq; apply faithful; ext i; obtain ⟨v, rfl⟩ := surj h i
    rw [P.mem_neighborFinset, P.mem_neighborFinset, ← h.2.2, ← h.2.2]; exact Set.ext_iff.mp eq v
  · intro eq; ext v; change G.Adj x v ↔ G.Adj y v; rw [h.2.2, h.2.2, eq]

/-- **Finite verification of five labeled parts.** For a finite graph $G$, `check G t c` is
`true` exactly when $t>0$, each fiber $\{x \mid c(x)=i\}$ has exactly $t$ elements, and two
vertices $x,y$ are adjacent in $G$ exactly when $c(x)$ and $c(y)$ are adjacent on the five-cycle.

Source: certificate form of the example in Chen et al., [§§1–2.1, pp. 1, 4](https://arxiv.org/pdf/2608.30799v1#page=1). -/
@[expose] public def check [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (c :
    V → Fin 5) : Bool := decide (0 < t ∧ (∀ i : Fin 5, (univ.filter fun x => c x = i).card = t) ∧
      ∀ x y, G.Adj x y ↔ (cycleGraph 5).Adj (c x) (c y))

/-- **Correctness of the partition test.** For a finite graph $G$, `check G t c = true` if
and only if $c$ is a balanced pentagon partition of $G$ of width $t$.

Source: certificate form of the blow-up definition in Chen et al., [§2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=4). -/
public theorem check_iff [Fintype V] [DecidableRel G.Adj] (t : ℕ) (c : V → Fin 5) :
    check G t c = true ↔ Partition G t c := by
  simp [check, Partition, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Numerical rigidity at the boundary.** Let $G$ be a finite triangle-free, nonbipartite
graph on $n$ vertices with minimum degree $\delta$. If $5\delta\ge2n$, then $5\delta=2n$, and
there is $t>0$ with $n=5t$, $\delta=2t$ and every vertex of degree $2t$.

Source: the extremal parameters in Chen et al., [§1, p. 1](https://arxiv.org/pdf/2608.30799v1#page=1); necessity follows here from the partition classification. -/
public theorem boundary [Fintype V] [DecidableRel G.Adj] (free : G.CliqueFree 3) (non :
    ¬G.IsBipartite) (dense : 2 * Fintype.card V ≤ 5 * G.minDegree) : 5 * G.minDegree =
      2 * Fintype.card V ∧ ∃ t : ℕ, 0 < t ∧ Fintype.card V = 5 * t ∧ G.minDegree = 2 * t ∧
        G.IsRegularOfDegree (2 * t) := by
  obtain ⟨t, c, h⟩ := exists_partition free non dense; obtain ⟨n, reg⟩ := parameters h
  obtain ⟨x, _⟩ := surj h 0; have : Nonempty V := ⟨x⟩; have d := reg.minDegree_eq
  exact ⟨by omega, t, h.1, n, d, reg⟩

/-- **Five representatives recover every class.** On a finite vertex set, if $c$ is a
balanced pentagon partition of $G$ of width $t$, then there is an induced embedding $e$ of the
five-cycle into $G$ with $c(e(i))=i$ for every $i$, such that a vertex $v$ is adjacent to
$e(i)$ exactly when $c(v)$ and $i$ are adjacent on the five-cycle.

Source: derived from the complete blow-up definition in Chen et al., [§2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=4). -/
public theorem representatives [Finite V] {t c} (h : Partition G t c) : ∃ e :
    cycleGraph 5 ↪g G, (∀ i, c (e i) = i) ∧ ∀ v i, G.Adj v (e i) ↔ (cycleGraph 5).Adj (c v) i := by
  choose f hf using surj h
  let e : cycleGraph 5 ↪g G := {
    toFun := f
    inj' := Function.LeftInverse.injective hf
    map_rel_iff' := by intro i j; change G.Adj (f i) (f j) ↔ _; rw [h.2.2, hf, hf] }
  exact ⟨e, hf, fun v i => (h.2.2 v (f i)).trans (by rw [hf])⟩

-- Projection to the pentagon and an induced copy of it give matching chromatic bounds.
/-- **A balanced pentagon blow-up has chromatic number three.** On a finite vertex set, if
$c$ is a balanced pentagon partition of $G$ of width $t$, then $G$ has chromatic number three.

Source: consequence of Chen et al., [§1, p. 1 and §2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=1), balanced pentagon blow-ups. -/
public theorem chromatic [Finite V] {t c} (h : Partition G t c) : G.chromaticNumber = 3 := by
  obtain ⟨e, _, _⟩ := representatives h; let proj : G →g P := ⟨c, fun {x y} xy => (h.2.2 x y).mp xy⟩
  have eq := le_antisymm (chromaticNumber_mono_of_hom proj) (chromaticNumber_mono_of_hom e.toHom)
  exact eq.trans (chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide))

-- Every missing edge between distinct vertices already has a common neighbor.
/-- **A balanced pentagon blow-up is edge-maximal triangle-free.** On a finite vertex set,
if $c$ is a balanced pentagon partition of $G$ of width $t$, then $G$ is triangle-free and no
triangle-free graph on the same vertices strictly contains it.

Source: derived structural consequence of the complete pentagon blow-up in Chen et al., [§§1–2.1, pp. 1, 4](https://arxiv.org/pdf/2608.30799v1#page=4). -/
public theorem maximal_triangleFree [Finite V] {t c} (h : Partition G t c) : Maximal (fun J :
    SimpleGraph V => J.CliqueFree 3) G := by
  have free := (obstruction h).1; refine ⟨free, ?_⟩; intro J safe inc x y edge
  by_contra no; have miss := mt (h.2.2 x y).mpr no
  have common := (by decide +kernel : ∀ i j : Fin 5, ¬P.Adj i j → ∃ k, P.Adj i k ∧ P.Adj j k)
  obtain ⟨k, xk, yk⟩ := common _ _ miss; obtain ⟨z, hz⟩ := surj h k
  exact not_triangle safe edge (inc ((h.2.2 x z).mpr (hz ▸ xk))) (inc ((h.2.2 y z).mpr (hz ▸ yk)))

/-- **Part labels are unique up to a pentagon automorphism.** On a finite vertex set, if
$c$ and $d$ are balanced pentagon partitions of $G$ of widths $s$ and $t$, then $s=t$ and
there is an automorphism $e$ of the five-cycle with $e(c(v))=d(v)$ for every vertex $v$.

Source: twin-class consequence of Chen et al., [§2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=4), specialized to the pentagon. -/
public theorem labels_unique [Finite V] {s t : ℕ} {c d : V → Fin 5} (hc : Partition G s c) (hd :
    Partition G t d) : s = t ∧ ∃ e : cycleGraph 5 ≃g cycleGraph 5, ∀ v, e (c v) = d v := by
  classical
  let _ := Fintype.ofFinite V; have ns := (parameters hc).1; have nt := (parameters hd).1
  choose pick sectionC using surj hc
  let f (i) := d (pick i)
  have label (x : V) : f (c x) = d x := (twins hd _ _).mp ((twins hc _ _).mpr (sectionC _))
  have inj : Function.Injective f := by
    intro i j eq
    have same := (twins hc _ _).mp ((twins hd (pick i) (pick j)).mpr eq)
    simpa only [sectionC] using same
  have onto : Function.Surjective f := by
    intro i; obtain ⟨x, hx⟩ := surj hd i; exact ⟨c x, (label x).trans hx⟩
  let e : P ≃g P := {
    toEquiv := Equiv.ofBijective f ⟨inj, onto⟩
    map_rel_iff' := by
      intro i j; change P.Adj (d (pick i)) (d (pick j)) ↔ _
      rw [← hd.2.2, hc.2.2, sectionC, sectionC] }
  exact ⟨by omega, e, label⟩

-- Each of the five consecutive pairs of parts supplies $t^2$ edges.
/-- **Edge count of a balanced pentagon blow-up.** On a finite vertex set, if $c$ is a
balanced pentagon partition of $G$ of width $t$, then $G$ has exactly $5t^2$ edges.

Source: consequence of the blow-up degree formula in Chen et al., [§2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=4). -/
public theorem edge_count [Finite V] {t c} (h : Partition G t c) : G.edgeSet.ncard = 5 * t ^ 2 := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨n, reg⟩ := parameters h; have hand := G.sum_degrees_eq_twice_card_edges
  simp only [reg.degree_eq, sum_const, card_univ, smul_eq_mul, n] at hand
  rw [Set.ncard_eq_toFinset_card']; change G.edgeFinset.card = 5 * t ^ 2
  have eq : 5 * t * (2 * t) = 2 * (5 * t ^ 2) := by ring
  omega

-- A subsequent complete partition check rejects bad data.
/-- **Read one part label from five representatives.** Compare a vertex's five incident
bits with the five possible pentagon neighborhoods. Return the minimum matching label,
or zero if there is no match.

Source: finite decoding derived from the complete blow-up construction in Chen et al., [§2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=4). -/
@[expose] public def decode (G : SimpleGraph V) [DecidableRel G.Adj] (r : Fin 5 → V) (x : V) :
    Fin 5 :=
  let S := univ.filter fun j : Fin 5 => ∀ i : Fin 5, G.Adj x (r i) ↔ (cycleGraph 5).Adj j i
  if h : S.Nonempty then S.min' h else 0

/-- **Representatives recover the original labeling.** If $c$ is a balanced pentagon
partition of $G$ of width $t$ and $c(r(i))=i$ for every $i$, then decoding any vertex $x$ from
the representatives $r$ returns $c(x)$.

Source: complete blow-up adjacency in Chen et al., [§2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=4), specialized to the distinct neighborhoods of the pentagon. -/
public theorem decode_correct [DecidableRel G.Adj] {t c} (h : Partition G t c) (r : Fin 5 → V)
    (right : ∀ i, c (r i) = i) (x : V) : decode G r x = c x := by
  unfold decode; dsimp only; split_ifs with ne
  · apply faithful
    ext i
    simp only [mem_neighborFinset]
    have m := (mem_filter.mp (min'_mem _ ne)).2 i; rw [h.2.2, right] at m; exact m.symm
  · exfalso
    have yes : c x ∈ univ.filter (fun j : Fin 5 => ∀ i : Fin 5, G.Adj x (r i) ↔ P.Adj j i) :=
      mem_filter.mpr ⟨mem_univ _, fun i => (h.2.2 x (r i)).trans (by rw [right])⟩
    exact ne ⟨_, yes⟩

/-- **Equality form of the two-fifths dichotomy.** A finite graph $G$ on $n$ vertices with
minimum degree $\delta$ is triangle-free, is not bipartite and satisfies $5\delta=2n$ if and only
if $G$ is isomorphic to `model t` for some $t>0$, that is, to the balanced complete blow-up of
the five-cycle with parts of size $t$.

Source: Chen et al., [Theorem 1.1 and preceding paragraph, p. 1](https://arxiv.org/pdf/2608.30799v1#page=1),
state the strict bound and the blow-ups attaining it; the equality characterization is derived
here. -/
public theorem equality_iff [Fintype V] [DecidableRel G.Adj] :
    (G.CliqueFree 3 ∧ ¬G.IsBipartite ∧ 5 * G.minDegree = 2 * Fintype.card V) ↔ ∃ t : ℕ, 0 < t ∧
      Nonempty (G ≃g model t) := by
  constructor
  · rintro ⟨free, non, eq⟩; exact rigidity.mp ⟨free, non, eq.ge⟩
  · intro h
    obtain ⟨free, non, dense⟩ := rigidity.mpr h; exact ⟨free, non, (boundary free non dense).1⟩

-- The labels are computed from the five incidences, then sizes and every edge are verified.
/-- **Five-vertex certificate of extremality.** For a finite graph $G$ on $n$ vertices with
minimum degree $\delta$, there are $t$ and $r:\mathrm{Fin}\,5\to V$ with
`check G t (decode G r) = true` if and only if $G$ is triangle-free, is not bipartite and
satisfies $5\delta=2n$.

Source: finite certificate derived from the boundary example and complete blow-up definition in Chen et al., [§1, p. 1 and §2.1, p. 4](https://arxiv.org/pdf/2608.30799v1#page=1). -/
public theorem certificate_iff [Fintype V] [DecidableRel G.Adj] : (∃ t : ℕ, ∃ r :
    Fin 5 → V, check G t (decode G r) = true) ↔ G.CliqueFree 3 ∧ ¬G.IsBipartite ∧
      5 * G.minDegree = 2 * Fintype.card V := by
  rw [equality_iff]; constructor
  · rintro ⟨t, r, ok⟩; have h := (check_iff t _).mp ok; exact ⟨t, h.1, ⟨isoOfPartition h⟩⟩
  · rintro ⟨t, ht, ⟨e⟩⟩; have h := partition_of_iso ht e; obtain ⟨r, right, _⟩ := representatives h
    refine ⟨t, r, (check_iff t _).mpr ?_⟩
    rwa [show decode G r = (fun x => (e x).1) from funext (decode_correct h r right)]

end SimpleGraph.PentagonBlowup
