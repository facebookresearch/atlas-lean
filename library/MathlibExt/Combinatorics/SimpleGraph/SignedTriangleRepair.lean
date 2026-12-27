/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.SignedStructuralBalance
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Quantitative repair of a complete signed graph

Count each edge and triangle as an unordered vertex set. The existing pivot assignment
makes a mistake exactly opposite its pivot in an unbalanced triangle. Double counting gives
a sharp repair bound; counting incidences with a general repair gives the reverse estimate.
-/

namespace SimpleGraph.TopEdgeLabeling

open Finset

variable {V : Type*} [DecidableEq V] (σ : TopEdgeLabeling V Bool)

private abbrev m := σ.pivotSide
private abbrev wrong (s : V → Bool) (i j : V) := m σ i j ≠ (s i ^^ s j)
private abbrev parity (i j k : V) := (m σ i j ^^ m σ i k) ^^ m σ j k

private lemma sym (i j : V) : m σ i j = m σ j i := by
  by_cases h : i = j
  · subst j; rfl
  · simp [m, pivotSide, h, Ne.symm h, EdgeLabeling.get_comm (C := σ) i j (Ne.symm h)]

private lemma diag (i : V) : m σ i i = false := by simp [m, pivotSide]

private lemma wrong_sym (s : V → Bool) (i j : V) : wrong σ s i j ↔ wrong σ s j i := by
  rw [wrong, wrong, sym σ i j, Bool.xor_comm (s i) (s j)]

private lemma repeat₁ (i j : V) : parity σ i i j = false := by simp [parity, diag]
private lemma repeat₂ (i j : V) : parity σ i j i = false := by simp [parity, diag, sym σ j i]
private lemma repeat₃ (i j : V) : parity σ i j j = false := by simp [parity, diag]
private lemma swap₁ (i j k : V) : parity σ i j k = parity σ j i k := by
  dsimp only [parity]; rw [sym σ j i]; cases m σ i j <;> cases m σ i k <;> cases m σ j k <;> rfl
private lemma swap₂ (i j k : V) : parity σ i j k = parity σ i k j := by
  dsimp only [parity]; rw [sym σ k j, Bool.xor_comm (m σ i j) (m σ i k)]

variable [Fintype V]

/-- **Disagreement edges of a two-side assignment.**
In a finite complete signed graph, use `true` for a negative edge. Count a pair as a
disagreement when its sign differs from the prediction that exactly the edges between the two
sides are negative. Pairs are unordered.

Source: S. Aref, A. J. Mason and M. C. Wilson, *A modelling and computational study of the
frustration index in signed networks*, [§2.2, pp. 5–6](https://arxiv.org/pdf/1611.09030v4#page=5),
for frustrated edges of a two-colouring. -/
@[expose] public def disagreementEdges (s : V → Bool) : Finset (Finset V) :=
  (univ.powersetCard 2).filter (fun e => ∃ i ∈ e, ∃ j ∈ e, σ.pivotSide i j ≠ (s i ^^ s j))

/-- **Unbalanced triples of a complete signed graph.**
An unordered triple is unbalanced when it contains an odd number of negative edges. Each
three-element vertex set occurs at most once, independent of which of its vertices is named
first.

Source: T. Kaufman and A. Lubotzky, *High dimensional expanders and property testing*,
[§3.1, Proposition 10, pp. 9–10](https://arxiv.org/pdf/1312.2367v1#page=10), for the parity test on a
uniformly chosen unordered triple. -/
@[expose] public def unbalancedTriples : Finset (Finset V) :=
  (univ.powersetCard 3).filter fun t => ∃ i ∈ t, ∃ j ∈ t, ∃ k ∈ t,
    ((σ.pivotSide i j ^^ σ.pivotSide i k) ^^ σ.pivotSide j k) = true

/-- **Frustration index of a complete signed graph.**
This is the minimum number of unordered disagreement edges over all Boolean vertex assignments;
the minimum is attained also when the vertex set is empty. Equivalently it is the fewest signs
to change to obtain a signing induced by two sides.

Source: Aref, Mason and Wilson, *A modelling and computational study of the frustration
index in signed networks*, [§1, p. 2](https://arxiv.org/pdf/1611.09030v4#page=2), for the
minimum sign changes, and for Harary’s earlier line index of balance. -/
@[expose] public def frustrationIndex : ℕ :=
  ((univ : Finset (V → Bool)).image (fun s => (σ.disagreementEdges s).card)).min'
    (univ_nonempty.image _)

private lemma cost_le (s : V → Bool) : σ.frustrationIndex ≤ (σ.disagreementEdges s).card :=
  min'_le _ _ (mem_image.mpr ⟨s, mem_univ _, rfl⟩)

private lemma optimal : ∃ s : V → Bool, (σ.disagreementEdges s).card = σ.frustrationIndex := by
  obtain ⟨s, _, h⟩ := mem_image.mp (min'_mem _
    (univ_nonempty.image (fun s => (σ.disagreementEdges s).card)))
  exact ⟨s, h⟩

private lemma pair (s : V → Bool) (i j : V) : {i, j} ∈ σ.disagreementEdges s ↔ wrong σ s i j := by
  have self (v : V) : ¬wrong σ s v v := by simp [wrong, diag]
  by_cases ne : i = j
  · subst j; simp [disagreementEdges, wrong, diag]
  · simp only [disagreementEdges, mem_filter, mem_powersetCard, subset_univ, true_and, card_pair ne,
      mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, or_assoc]
    change (wrong σ s i i ∨ wrong σ s i j ∨ wrong σ s j i ∨ wrong σ s j j) ↔ _
    rw [wrong_sym σ s j i]; simp [self]

private lemma triple {i j k : V} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    {i, j, k} ∈ σ.unbalancedTriples ↔ parity σ i j k = true := by
  have card : ({i, j, k} : Finset V).card = 3 := by simp [a, b, c]
  change (_ ∈ (univ.powersetCard 3).filter
    (fun t => ∃ x ∈ t, ∃ y ∈ t, ∃ z ∈ t, parity σ x y z = true)) ↔ _
  rw [mem_filter, mem_powersetCard, card]
  simp only [subset_univ, and_self, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, h⟩
    have cyclic (x y z : V) : parity σ x y z = parity σ y z x := (swap₁ ..).trans (swap₂ ..)
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      first | exact h | (simp only [repeat₁, repeat₂, repeat₃] at h; contradiction) |
        exact (swap₁ ..).trans h |
        exact (swap₂ ..).trans h | exact (cyclic ..).trans h | exact (cyclic ..).symm.trans h |
        exact ((cyclic ..).trans (swap₁ ..)).trans h
  · intro h; exact ⟨i, Or.inl rfl, j, Or.inr (.inl rfl), k, Or.inr (.inr rfl), h⟩

omit [Fintype V] in
private lemma pivot_wrong (p i j : V) : wrong σ (σ.pivotSide p) i j ↔ parity σ p i j = true := by
  change m σ i j ≠ (m σ p i ^^ m σ p j) ↔ _
  dsimp only [parity]; cases m σ p i <;> cases m σ p j <;> cases m σ i j <;> decide

private lemma pivot_card (p : V) : (σ.disagreementEdges (σ.pivotSide p)).card =
    (σ.unbalancedTriples.filter (p ∈ ·)).card := by
  let edges := σ.disagreementEdges (σ.pivotSide p)
  have unpack (e) (he : e ∈ edges) :
      ∃ i j, i ≠ j ∧ p ≠ i ∧ p ≠ j ∧ e = {i, j} ∧ parity σ p i j = true := by
    obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp ((mem_powersetCard.mp (mem_filter.mp he).1).2)
    have odd := (pivot_wrong σ p i j).mp ((pair σ _ i j).mp he)
    refine ⟨i, j, ne, fun eq => ?_, fun eq => ?_, rfl, odd⟩
    · subst i; rw [repeat₁] at odd; contradiction
    · subst j; rw [repeat₂] at odd; contradiction
  apply card_bij (fun e _ => insert p e)
  · intro e he; obtain ⟨i, j, n, a, b, rfl, h⟩ := unpack e he
    exact mem_filter.mpr ⟨(triple σ a b n).mpr h, mem_insert_self ..⟩
  · intro e he f hf eq
    obtain ⟨i, j, _, a, b, rfl, _⟩ := unpack e he; obtain ⟨y, z, _, c, d, rfl, _⟩ := unpack f hf
    simpa [erase_insert (show p ∉ ({i, j} : Finset V) by simp [a, b]),
      erase_insert (show p ∉ ({y, z} : Finset V) by simp [c, d])] using
      congrArg (fun t => t.erase p) eq
  · intro t ht; obtain ⟨bad, mem⟩ := mem_filter.mp ht
    have three := (mem_powersetCard.mp (mem_filter.mp bad).1).2
    have two : (t.erase p).card = 2 := by rw [card_erase_of_mem mem, three]
    obtain ⟨i, j, ne, eq⟩ := card_eq_two.mp two
    have tEq : {p, i, j} = t := by rw [← eq, insert_erase mem]
    have miss := notMem_erase p t
    have a : p ≠ i := by intro h; apply miss; rw [eq, h]; simp
    have b : p ≠ j := by intro h; apply miss; rw [eq, h]; simp
    have odd := (triple σ a b ne).mp (tEq.symm ▸ bad)
    exact ⟨{i, j},(pair σ _ ..).mpr ((pivot_wrong σ ..).mpr odd), tEq⟩

private lemma sum_pivots :
    (∑ p, (σ.disagreementEdges (σ.pivotSide p)).card) = 3 * σ.unbalancedTriples.card := by
  simp_rw [pivot_card, card_filter]; rw [sum_comm]
  simp only [sum_boole, filter_mem_eq_inter, univ_inter]
  change (∑ t ∈ σ.unbalancedTriples, t.card) = _
  have three (t) (ht : t ∈ σ.unbalancedTriples) : t.card = 3 :=
    (mem_powersetCard.mp (mem_filter.mp ht).1).2
  rw [sum_congr rfl three]; simp [mul_comm]


private lemma errors_zero (s : V → Bool) : σ.disagreementEdges s = ∅ ↔ σ.IsInducedBy s := by
  constructor
  · intro eq i j h
    have ok : ¬wrong σ s i j := by rw [← pair, eq]; simp
    change i ≠ j at h; simpa [wrong, m, pivotSide, h] using ok
  · intro induced; apply eq_empty_iff_forall_notMem.mpr; intro e he
    obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp ((mem_powersetCard.mp (mem_filter.mp he).1).2)
    exact (pair σ s i j).mp he (by simp [m, pivotSide, ne, induced ne])

/-- **Zero frustration and exact structural balance.**
On a finite complete signed graph, a minimum two-side repair always exists. Its cost is zero
exactly when all triangles satisfy the balance condition, including on an empty vertex set.

Sources:
- Aref, Mason and Wilson, [§2.2, (2)–(3), pp. 5–6](https://arxiv.org/pdf/1611.09030v4#page=5), for minimization over two-colourings.
- T. Kaufman and A. Lubotzky, [§3.1, Remark 3, p. 10](https://arxiv.org/pdf/1312.2367v1#page=10), for the zero-defect triangle characterization on a complete graph. -/
public theorem frustrationIndex_spec :
    (∃ s : V → Bool, (σ.disagreementEdges s).card = σ.frustrationIndex) ∧
      (σ.frustrationIndex = 0 ↔ σ.IsTriangleBalanced) := by
  refine ⟨optimal σ, ?_⟩; rw [isTriangleBalanced_iff_exists_isInducedBy]; constructor
  · intro z; obtain ⟨s, eq⟩ := optimal σ
    exact ⟨s,(errors_zero σ s).mp (card_eq_zero.mp (eq.trans z))⟩
  · rintro ⟨s, hs⟩; have le := cost_le σ s; rw [(errors_zero σ s).mpr hs, card_empty] at le; omega

/-- **Pivot repair and its exact averaging identity.**
On a nonempty finite complete signed graph, assigning sides by the signs from a pivot misses
exactly as many edges as there are unbalanced triangles through that pivot. Over all pivots the
total cost is three times the number of unbalanced triangles. Some pivot therefore has cost at
most this total divided by the number of vertices.

Source: R. Meshulam and N. Wallach, *Homological connectivity of random k-dimensional
complexes*, [Proposition 2.1, proof (4), pp. 4–5](https://arxiv.org/pdf/math/0609773v1#page=5),
for the sharp bound and pivot count, specialized to binary edge cochains. -/
public theorem pivot_triangle_repair [Nonempty V] :
    (∀ p, (σ.disagreementEdges (σ.pivotSide p)).card = (σ.unbalancedTriples.filter (p ∈ ·)).card) ∧
    (∑ p, (σ.disagreementEdges (σ.pivotSide p)).card) = 3 * σ.unbalancedTriples.card ∧
    ∃ p, Fintype.card V * (σ.disagreementEdges (σ.pivotSide p)).card ≤
      3 * σ.unbalancedTriples.card := by
  refine ⟨pivot_card σ, sum_pivots σ, ?_⟩
  obtain ⟨p, _, least⟩ :=
    univ.exists_min_image (fun p => (σ.disagreementEdges (σ.pivotSide p)).card) univ_nonempty
  refine ⟨p, ?_⟩; rw [← sum_pivots]
  simpa using sum_le_sum (s := (univ : Finset V)) (fun v hv => least v hv)

private lemma hitting {t : Finset V} (ht : t ∈ σ.unbalancedTriples) (s : V → Bool) :
    ∃ e ∈ σ.disagreementEdges s, e ⊆ t := by
  obtain ⟨i, j, k, a, b, c, rfl⟩ := card_eq_three.mp ((mem_powersetCard.mp (mem_filter.mp ht).1).2)
  have odd := (triple σ a b c).mp ht
  by_cases ij : wrong σ s i j
  · exact ⟨_,(pair ..).mpr ij, by simp⟩
  by_cases ik : wrong σ s i k
  · exact ⟨_,(pair ..).mpr ik, by simp⟩
  refine ⟨_,(pair σ s j k).mpr ?_, by simp⟩; intro jk
  dsimp only [wrong] at ij ik; rw [not_not] at ij ik
  dsimp only [parity] at odd; rw [ij, ik, jk] at odd
  exact (by decide : ∀ x y z : Bool, (((x ^^ y) ^^ (x ^^ z)) ^^ (y ^^ z)) ≠ true) _ _ _ odd

/-- **Triangle-packing lower certificate for signed-graph repair.**
Let a family of unbalanced unordered triples in a finite complete signed graph use each
unordered edge at most $L$ times. Every repair to two sides must change enough signs that $L$
times its size is at least the number of triples in the family. In particular edge-disjoint
unbalanced triangles give a lower bound with no loss.

Source: Aref, Mason and Wilson, *A modelling and computational study of the frustration index
in signed networks*, [§4.3, (9), p. 10](https://arxiv.org/pdf/1611.09030v4#page=10),
for the requirement to hit each unbalanced triangle. Summing with bounded edge loads gives
the stated certificate. -/
public theorem triangle_packing_le_frustration (B : Finset (Finset V))
    (sub : B ⊆ σ.unbalancedTriples)
    (L : ℕ) (cap : ∀ e : Finset V, e.card = 2 → (B.filter (e ⊆ ·)).card ≤ L) :
    B.card ≤ L * σ.frustrationIndex := by
  obtain ⟨s, eq⟩ := optimal σ
  have bound := Finset.card_mul_le_card_mul (s := B) (t := σ.disagreementEdges s)
    (m := 1) (n := L) (fun t e : Finset V => e ⊆ t)
    (fun t ht => by
      obtain ⟨e, he, sube⟩ := hitting σ (sub ht) s
      exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, sube⟩⟩)
    (fun e he => cap e ((mem_powersetCard.mp (mem_filter.mp he).1).2))
  simpa [eq, mul_comm] using bound

private lemma all_load (e : Finset V) (two : e.card = 2) :
    ((univ.powersetCard 3).filter (e ⊆ ·)).card = Fintype.card V - 2 := by
  rw [card_filter_powersetCard_subset e univ 3 (subset_univ _) (by omega), card_univ, two]
  simp

/-- **Sharp comparison of frustration with unbalanced triangles.**
Let $f$ be the minimum number of edge signs to repair and $t$ the number of unbalanced unordered
triples in a complete signed graph of order $n$. Then $nf\le 3t$ and $t\le \max(n-2, 0)f$.
Equality in the first bound holds exactly when every pivot-induced repair is optimal.

Source: Meshulam and Wallach, *Homological connectivity of random k-dimensional complexes*,
[Proposition 2.1 and following remark, pp. 4–5](https://arxiv.org/pdf/math/0609773v1#page=5),
for the lower bound on $t$ and its sharpness. The reverse bound follows by counting the
triangles incident with each changed edge; the equality test follows from the pivot sum. -/
public theorem triangle_frustration_bounds :
    Fintype.card V * σ.frustrationIndex ≤ 3 * σ.unbalancedTriples.card ∧
    σ.unbalancedTriples.card ≤ (Fintype.card V - 2) * σ.frustrationIndex ∧
    (Fintype.card V * σ.frustrationIndex = 3 * σ.unbalancedTriples.card ↔
      ∀ p, (σ.disagreementEdges (σ.pivotSide p)).card = σ.frustrationIndex) := by
  have point (p : V) (_ : p ∈ (univ : Finset V)) := cost_le σ (σ.pivotSide p)
  have l : Fintype.card V * σ.frustrationIndex ≤
      ∑ p, (σ.disagreementEdges (σ.pivotSide p)).card := by
    simpa using sum_le_sum point
  have r := σ.triangle_packing_le_frustration σ.unbalancedTriples Subset.rfl
    (Fintype.card V - 2) (fun e he => by
    rw [← all_load e he]; exact card_le_card (filter_subset_filter _ (filter_subset ..)))
  rw [← sum_pivots]; refine ⟨l, r, ?_⟩
  rw [← show (∑ _p : V, σ.frustrationIndex) = Fintype.card V * σ.frustrationIndex by simp]
  simpa [eq_comm] using (sum_eq_sum_iff_of_le point)


private def negAB (i j : Fin 3) : Bool := decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))

/-- **Three-class signing for the sharp triangle bound.**
Partition a vertex set into three labeled classes, allowing empty classes. Make exactly the
edges between classes zero and one negative; edges within classes and all edges incident with
class two are positive.

Source: Meshulam and Wallach, *Homological connectivity of random k-dimensional complexes*,
[remark following Proposition 2.1, p. 5](https://arxiv.org/pdf/math/0609773v1#page=5),
for the equal-class construction, already given by Linial and Meshulam on p. 480 of
*Homological connectivity of random 2-complexes*. Here the sizes may differ. -/
@[expose] public def threeClassSigning (c : V → Fin 3) : TopEdgeLabeling V Bool :=
  EdgeLabeling.mk (fun i j _ => decide ((c i = 0 ∧ c j = 1) ∨ (c i = 1 ∧ c j = 0)))
    (fun i j _ => by simp [or_comm, and_comm])

private abbrev fibers (c : V → Fin 3) (g : Fin 3) := univ.filter (fun i => c i = g)
omit [Fintype V] in
private lemma bit3 (c : V → Fin 3) (x y : V) :
    (threeClassSigning c).pivotSide x y = negAB (c x) (c y) := by
  by_cases h : x = y
  · subst y; simp only [pivotSide,↓reduceDIte]; exact (by decide : ∀ g : Fin 3, false = negAB g g) _
  · simp only [pivotSide, dite_eq_right h, threeClassSigning, EdgeLabeling.get_mk, negAB]

private lemma rainbow (c : V → Fin 3) (t : Finset V) : t ∈ (threeClassSigning c).unbalancedTriples ↔
    t.card = 3 ∧ t.image c = univ := by
  by_cases three : t.card = 3
  · obtain ⟨x, y, z, a, b, d, rfl⟩ := card_eq_three.mp three
    rw [triple _ a b d, parity]; simp only [m, bit3]
    simp only [three, true_and, image_insert, image_singleton]
    exact (by decide +kernel : ∀ i j k : Fin 3, ((negAB i j ^^ negAB i k) ^^ negAB j k) = true ↔
      ({i, j, k} : Finset (Fin 3)) = univ) _ _ _
  · exact iff_of_false (fun h => three (mem_powersetCard.mp (mem_filter.mp h).1).2)
      (fun h => three h.1)

private lemma all_colors (c : V → Fin 3) {t : Finset V}
    (h : t ∈ (threeClassSigning c).unbalancedTriples)
    (g : Fin 3) : ∃! x, x ∈ t ∧ c x = g := by
  obtain ⟨three, onto⟩ := (rainbow c t).mp h
  have inj : Set.InjOn c t := card_image_iff.mp (by rw [onto, three]; decide)
  obtain ⟨x, xt, xg⟩ := mem_image.mp (show g ∈ t.image c by rw [onto]; simp)
  exact ⟨x, ⟨xt, xg⟩, fun y ⟨yt, yg⟩ => inj yt xt (yg.trans xg.symm)⟩

private lemma rainbow_count (c : V → Fin 3) : (threeClassSigning c).unbalancedTriples.card =
    (fibers c 0).card * (fibers c 1).card * (fibers c 2).card := by
  let A := fibers c 0; let B := fibers c 1; let C := fibers c 2
  let f (p : (V × V) × V) : Finset V := {p.1.1, p.1.2, p.2}
  have make {x y z : V} (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C) :
      f ((x, y), z) ∈ (threeClassSigning c).unbalancedTriples := by
    have x0 := (mem_filter.mp hx).2; have y1 := (mem_filter.mp hy).2
    have z2 := (mem_filter.mp hz).2
    apply (rainbow c _).mpr
    have a : x ≠ y := by rintro rfl; omega
    have b : x ≠ z := by rintro rfl; omega
    have d : y ≠ z := by rintro rfl; omega
    constructor
    · simp [f, a, b, d]
    · simp only [f, image_insert, image_singleton, x0, y1, z2]; decide
  change _ = A.card*B.card*C.card; rw [← card_product, ← card_product]; symm
  apply card_bij (fun p _ => f p)
  · rintro ⟨⟨x, y⟩, z⟩ h
    rcases mem_product.mp h with ⟨xy, hz⟩; rcases mem_product.mp xy with ⟨hx, hy⟩
    exact make hx hy hz
  · rintro ⟨⟨x, y⟩, z⟩ h ⟨⟨x', y'⟩, z'⟩ h' eq
    rcases mem_product.mp h with ⟨xy, hz⟩; rcases mem_product.mp xy with ⟨hx, hy⟩
    rcases mem_product.mp h' with ⟨xy', hz'⟩; rcases mem_product.mp xy' with ⟨hx', hy'⟩
    have un := all_colors c (make hx hy hz)
    have same (k : Fin 3) (a b : V) (ha : a ∈ f ((x, y), z)) (hb : b ∈ f ((x', y'), z'))
        (ca : c a = k) (cb : c b = k) : a = b := (un k).unique ⟨ha, ca⟩ ⟨eq ▸ hb, cb⟩
    have xx := same 0 x x' (by simp [f]) (by simp [f]) (mem_filter.mp hx).2 (mem_filter.mp hx').2
    have yy := same 1 y y' (by simp [f]) (by simp [f]) (mem_filter.mp hy).2 (mem_filter.mp hy').2
    have zz := same 2 z z' (by simp [f]) (by simp [f]) (mem_filter.mp hz).2 (mem_filter.mp hz').2
    simp [xx, yy, zz]
  · intro t ht; have all := all_colors c ht
    obtain ⟨x, ⟨xt, x0⟩, _⟩ := all 0; obtain ⟨y, ⟨yt, y1⟩, _⟩ := all 1
    obtain ⟨z, ⟨zt, z2⟩, _⟩ := all 2
    have hx : x ∈ A := mem_filter.mpr ⟨mem_univ _, x0⟩
    have hy : y ∈ B := mem_filter.mpr ⟨mem_univ _, y1⟩
    have hz : z ∈ C := mem_filter.mpr ⟨mem_univ _, z2⟩
    refine ⟨((x, y), z), mem_product.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hz⟩,
      eq_of_subset_of_card_le ?_ ?_⟩
    · exact insert_subset xt (insert_subset yt (singleton_subset_iff.mpr zt))
    · rw [((rainbow c _).mp ht).1,((rainbow c _).mp (make hx hy hz)).1]

private lemma max_times_cost (c : V → Fin 3) (g : Fin 3)
    (big : ∀ k, (fibers c k).card ≤ (fibers c g).card) :
    (fibers c g).card * (threeClassSigning c).frustrationIndex =
      (threeClassSigning c).unbalancedTriples.card := by
  let σ := threeClassSigning c; let B := σ.unbalancedTriples
  have load (e : Finset V) (two : e.card = 2) : (B.filter (e ⊆ ·)).card ≤ (fibers c g).card := by
    have small : (e.image c).card < (univ : Finset (Fin 3)).card := by
      have h := card_image_le (f := c) (s := e); rw [two] at h
      simpa using (show (e.image c).card < 3 by omega)
    obtain ⟨k, _, missing⟩ := exists_mem_notMem_of_card_lt_card small
    have incl : B.filter (e ⊆ ·) ⊆ (fibers c k).image (fun v => insert v e) := by
      intro t ht; obtain ⟨bad, et⟩ := mem_filter.mp ht
      obtain ⟨v, ⟨vt, cv⟩, _⟩ := all_colors c bad k
      have miss : v ∉ e := fun ve => missing (mem_image.mpr ⟨v, ve, cv⟩)
      refine mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, cv⟩,
        eq_of_subset_of_card_le (insert_subset vt et) ?_⟩
      rw [card_insert_of_notMem miss, two,((rainbow c _).mp bad).1]
    exact (card_le_card incl).trans (card_image_le.trans (big k))
  have lower := σ.triangle_packing_le_frustration B Subset.rfl _ load
  refine le_antisymm ?_ lower
  have one (t : Finset V) (ht : t ∈ B) : ((fibers c g).filter (· ∈ t)).card = 1 := by
    obtain ⟨x, h, unique⟩ := all_colors c ht g
    apply card_eq_one.mpr; refine ⟨x, ?_⟩; ext y
    simp only [fibers, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun z => unique y z.symm, fun e => e ▸ h.symm⟩
  have total : ∑ p ∈ fibers c g, (σ.disagreementEdges (σ.pivotSide p)).card = B.card := by
    simp_rw [pivot_card, card_filter]; rw [sum_comm]; simp only [sum_boole, Nat.cast_id]
    rw [sum_congr rfl one]; simp
  rw [← total]; simpa using sum_le_sum (s := fibers c g) (fun p _ => cost_le σ (σ.pivotSide p))

/-- **Exact frustration for three classes of arbitrary sizes.**
Make exactly the edges between the first two classes negative in a finite complete signed graph.
For class sizes $a, b, c$ the unbalanced triples number $abc$ and the frustration index is the
least of $ab, ac, bc$. Empty classes are allowed. In particular equal nonempty classes attain
the constant three in the pivot repair bound for every common size.

Sources:
- N. Linial and R. Meshulam, [*Homological connectivity of random 2-complexes*, example after Corollary 2.2, p. 480](https://www.cs.huji.ac.il/~nati/PAPERS/hom_connect.pdf#page=6), for three equal classes.
- R. Meshulam and N. Wallach, [remark after Proposition 2.1, p. 5](https://arxiv.org/pdf/math/0609773v1#page=5), for the equal-class family in arbitrary dimension. The formula for arbitrary class sizes is derived here. -/
public theorem threeClass_frustration_exact (c : V → Fin 3) :
    let n (i : Fin 3) := (univ.filter (fun v => c v = i)).card
    (threeClassSigning c).unbalancedTriples.card = n 0 * n 1 * n 2 ∧
      (threeClassSigning c).frustrationIndex = min (n 0 * n 1) (min (n 0 * n 2) (n 1 * n 2)) := by
  classical
  let n (i : Fin 3) := (fibers c i).card; let f := (threeClassSigning c).frustrationIndex
  have count := rainbow_count c; refine ⟨count, ?_⟩
  obtain ⟨g, _, hg⟩ := univ.exists_max_image n univ_nonempty
  have big (k) := hg k (mem_univ k)
  have h := max_times_cost c g big; rw [count] at h
  change n g * f = n 0 * n 1 * n 2 at h
  by_cases z : n g = 0
  · have all (k) : n k = 0 := Nat.eq_zero_of_le_zero (z ▸ big k)
    have emp : IsEmpty V := ⟨fun x => by
      have no := card_eq_zero.mp (all (c x))
      exact (notMem_empty x) (no ▸ (mem_filter.mpr ⟨mem_univ _, rfl⟩))⟩
    have repair := cost_le (threeClassSigning c) (fun _ => false)
    have e : (threeClassSigning c).disagreementEdges (fun _ => false) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro t ht
      obtain ⟨i, _, _⟩ := (mem_filter.mp ht).2; exact emp.elim i
    rw [e, card_empty] at repair
    change f = min (n 0*n 1) (min (n 0*n 2) (n 1*n 2))
    rw [all 0, all 1, all 2]; simpa using Nat.eq_zero_of_le_zero repair
  · change f = min (n 0*n 1) (min (n 0*n 2) (n 1*n 2))
    have cancel (a b : ℕ) (eq : n g * f = n g * (a*b)) : f = a*b :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero z) eq
    fin_cases g
    · have l := big 1; have r := big 2; change n 1 ≤ n 0 at l; change n 2 ≤ n 0 at r
      rw [cancel (n 1) (n 2) (by simpa [mul_assoc] using h)]
      have a := Nat.mul_le_mul_right (n 1) r; rw [mul_comm (n 2) (n 1)] at a
      have b := Nat.mul_le_mul_right (n 2) l; omega
    · have l := big 0; have r := big 2; change n 0 ≤ n 1 at l; change n 2 ≤ n 1 at r
      rw [cancel (n 0) (n 2) (h.trans (by change n 0*n 1*n 2 = n 1*(n 0*n 2); ac_rfl))]
      have a := Nat.mul_le_mul_left (n 0) r; have b := Nat.mul_le_mul_right (n 2) l; omega
    · have l := big 0; have r := big 1; change n 0 ≤ n 2 at l; change n 1 ≤ n 2 at r
      rw [cancel (n 0) (n 1) (h.trans (by change n 0*n 1*n 2 = n 2*(n 0*n 1); ac_rfl))]
      have a := Nat.mul_le_mul_left (n 0) r; have b := Nat.mul_le_mul_right (n 1) l
      rw [mul_comm (n 2) (n 1)] at b; omega


/-- **One-triangle soundness and repeated sampling.**
For a complete signed graph on at least three vertices, let $d$ be the fraction of edges in a
minimum repair and $r$ the fraction of unordered triples rejected by parity. Then $n d/(n-2)\le
r\le 3d$. For $q$ independent uniform choices with replacement, the fraction of ordered test
sequences that pass every check is exactly $(1-r)^q$, also for $q=0$.

Source: T. Kaufman and A. Lubotzky, *High dimensional expanders and property testing*,
[Theorem 2 and (8)–(11), pp. 7–8; Proposition 10, pp. 9–10](https://arxiv.org/pdf/1312.2367v1#page=8),
for normalized expansion and the triangle test. The upper bound and the exact product-sample
formula are consequences here. -/
public theorem uniform_triangle_test (hn : 3 ≤ Fintype.card V) (q : ℕ) :
    let n := Fintype.card V
    let d : ℚ := σ.frustrationIndex / (n.choose 2 : ℚ)
    let r : ℚ := σ.unbalancedTriples.card / (n.choose 3 : ℚ)
    let good := (univ.powersetCard 3 : Finset (Finset V)) \ σ.unbalancedTriples
    (n : ℚ) * d / (n-2) ≤ r ∧ r ≤ 3*d ∧
      (Fintype.card (Fin q → good) : ℚ) / ((n.choose 3 : ℚ)^q) = (1-r)^q := by
  let n := Fintype.card V
  let e : ℚ := n.choose 2; let t : ℚ := n.choose 3
  let f : ℚ := σ.frustrationIndex; let b : ℚ := σ.unbalancedTriples.card
  have ep : 0 < e := by
    change (0 : ℚ) < (n.choose 2 : ℚ); exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have tp : 0 < t := by change (0:ℚ) < (n.choose 3 : ℚ); exact_mod_cast Nat.choose_pos hn
  have np : (0:ℚ) < (n:ℚ) - 2 := by
    have : (3:ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have scale : t*3 = e*((n:ℚ)-2) := by
    have nat := Nat.choose_succ_right_eq n 2
    change n.choose 3 * 3 = n.choose 2 * (n-2) at nat
    have cast := congrArg (Nat.cast : ℕ → ℚ) nat
    dsimp only [t, e]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 2 ≤ n)] using cast
  have lower : (n:ℚ)*f ≤ 3*b := by
    dsimp only [n, f, b]; exact_mod_cast σ.triangle_frustration_bounds.1
  have upper : b ≤ ((n:ℚ)-2)*f := by
    have cast := (Nat.cast_le (α := ℚ)).mpr σ.triangle_frustration_bounds.2.1
    dsimp only [n, f, b]
    simpa only [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ Fintype.card V),
      Nat.cast_ofNat] using cast
  change (n:ℚ)*(f/e)/((n:ℚ)-2) ≤ b/t ∧ b/t ≤ 3*(f/e) ∧ _
  constructor
  · rw [mul_div_assoc', div_div, ← scale, div_le_div_iff₀ (mul_pos tp (by norm_num)) tp]
    nlinarith [mul_le_mul_of_nonneg_right lower tp.le]
  constructor
  · rw [mul_div_assoc', div_le_div_iff₀ tp ep]; have h := mul_le_mul_of_nonneg_right upper ep.le
    calc b*e ≤ f*(e*((n:ℚ)-2)) := by linarith only [h]
         _ = 3*f*t := by rw [← scale]; ring
  · let all := univ.powersetCard 3 (α := V)
    have sub : σ.unbalancedTriples ⊆ all := filter_subset ..
    have sz : all.card = n.choose 3 := by simp [all, n]
    change (Fintype.card (Fin q → ↥(all \ σ.unbalancedTriples)) : ℚ) / t^q = (1-b/t)^q
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, card_sdiff_of_subset sub,
      Nat.cast_pow, Nat.cast_sub (card_le_card sub), sz, ← div_pow]
    congr 1; change (t-b)/t = 1-b/t; field_simp

end SimpleGraph.TopEdgeLabeling
