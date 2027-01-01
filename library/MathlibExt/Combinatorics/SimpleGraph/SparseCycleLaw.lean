/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import MathlibExt.Probability.Combinatorics.SecondMomentMethod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse cycles and the probability of a forest

In the independent-edge graph $G(n,p)$ with $np\to c$, each fixed length $l\ge3$ contributes
$c^l/(2l)$ to the limiting mean cycle count. We identify a cycle with its edge set. A traversal
is determined by its start and direction, giving exactly $2l$ injective presentations of a copy.
A chord or an attached tree does not destroy the copy.

For a finite collection of lengths, compare falling factorial moments with powers
of the mean. A union of cycles has degree at least two on its support. If all the
degrees are two, any two cycles that meet must coincide. Distinct overlapping
cycles therefore cost at least one more edge than vertex. Group the exceptional
tuples by their vertex sets to bound the error by a quantity tending to zero.
Shifted inclusion–exclusion then gives every Poisson atom, not just the void event.

Below $c=1$ a geometric tail controls long cycles. Summing the means gives the
all-cycle Poisson law and its forest probability. At and above $c=1$ fixed-length
prefixes alone force the probability of a forest to zero.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, §2.1, proof of
Theorem 2.1, p. 28 (cycle means); §5.2, Theorem 5.6 and Lemma 5.7, pp. 86–87
(fixed strictly balanced graph and overlap argument). The finite-set total,
truncation and forest profile are derived here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
open MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.SecondMomentMethod
open scoped unitInterval
namespace MathlibExt.Combinatorics.SparseCycleLaw
variable {n j : ℕ}

private abbrev V (n : ℕ) := Fin n

private abbrev E (n : ℕ) := Finset (Pair n)

private abbrev Pos (j : ℕ) := Fin (j + 3)

private abbrev Emb (n j : ℕ) := Pos j ↪ V n

private abbrev G (n : ℕ) (p : I) := randomSubsetLaw (fun _ : Pair n ↦ p)

private def ends (S : E n) := S.biUnion Subtype.val

private def nbr (S : E n) (v : V n) := univ.filter fun u ↦ ∃ e ∈ S, v ∈ e.val ∧ u ∈ e.val ∧ u ≠ v

private def side (f : Emb n j) (i : Pos j) : Pair n := ⟨{f i, f (i + 1)}, card_pair (by simp)⟩

/-- **Edges along a cyclic embedding.** Join consecutive vertices of an injective
cyclic sequence, with the last vertex joined back to the first.

Source: cycle count in Frieze–Karoński,
[§2.1, proof of Theorem 2.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
@[expose] public def cycleEdges {n j : ℕ} (f : Fin (j + 3) ↪ Fin n) : Finset (Pair n) :=
  univ.image fun i ↦ (⟨{f i, f (i + 1)}, card_pair (by simp)⟩ : Pair n)

/-- **Unoriented cycle edge sets.** Enumerate injective cyclic sequences of length $l$
and take their sets of consecutive unordered pairs, including the closing pair. The
image operation identifies rotations and reversals. Lengths below three give no cycles.

Source: edge-set form of the enumeration in Frieze–Karoński,
[§2.1, proof of Theorem 2.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
@[expose] public def cycleSets (n l : ℕ) : Finset (Finset (Pair n)) :=
  if 3 ≤ l then (univ : Finset (Fin (l - 3 + 3) ↪ Fin n)).image cycleEdges else ∅

private lemma cycleEdges_eq (f : Emb n j) : cycleEdges f = univ.image (side f) := rfl

private def polys (n j : ℕ) := univ.image (cycleEdges (n := n) (j := j))

private lemma pm (i : Pos j) : i - 1 ≠ i + 1 := by
  have h := SimpleGraph.cycleGraph_degree_three_le (n := j) (v := i)
  rw [SimpleGraph.cycleGraph_degree_two_le] at h
  intro e
  simp [e] at h

private lemma side_inj (f : Emb n j) : Function.Injective (side f) := by
  intro a b eq
  have e : ({f a, f (a + 1)} : Finset (Fin n)) = {f b, f (b + 1)} := congrArg Subtype.val eq
  have h : f a ∈ ({f b, f (b + 1)} : Finset (Fin n)) := e ▸ mem_insert_self ..
  simp only [mem_insert, mem_singleton, EmbeddingLike.apply_eq_iff_eq] at h
  rcases h with h | h
  · exact h
  · have h2 : f (a + 1) ∈ ({f b, f (b + 1)} : Finset (Fin n)) :=
      e ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton, EmbeddingLike.apply_eq_iff_eq] at h2
    rcases h2 with h2 | h2
    · exact (pm a ((sub_eq_iff_eq_add.mpr h).trans h2.symm)).elim
    · exact add_right_cancel h2

private lemma polygon_card (f : Emb n j) : (cycleEdges f).card = j + 3 := by
  simp [cycleEdges_eq, card_image_of_injective _ (side_inj f)]

private lemma vertices (f : Emb n j) : ends (cycleEdges f) = univ.image f := by
  ext v
  simp only [ends, cycleEdges_eq, mem_biUnion, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    rcases mem_insert.mp h with e | e
    · exact ⟨i, e.symm⟩
    · exact ⟨i + 1, (mem_singleton.mp e).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, mem_insert_self ..⟩

private lemma neighbors (f : Emb n j) (i : Pos j) :
    nbr (cycleEdges f) (f i) = {f (i - 1), f (i + 1)} := by
  ext v
  simp only [nbr, cycleEdges_eq, mem_filter, mem_univ, true_and, mem_image, mem_insert,
    mem_singleton]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, a, b, ne⟩
    change f i ∈ ({f t, f (t + 1)} : Finset _) at a
    change v ∈ ({f t, f (t + 1)} : Finset _) at b
    simp only [mem_insert, mem_singleton, EmbeddingLike.apply_eq_iff_eq] at a b
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp_all
  · rintro (rfl | rfl)
    · refine ⟨side f (i - 1), ⟨_, rfl⟩, ?_, ?_, ?_⟩ <;> simp [side]
    · refine ⟨side f i, ⟨_, rfl⟩, ?_, ?_, ?_⟩ <;> simp [side]

private lemma local_step {f g : Emb n j} (eq : cycleEdges f = cycleEdges g) {i a : Pos j}
    (h : g i = f a) :
    {g (i - 1), g (i + 1)} = ({f (a - 1), f (a + 1)} : Finset _) := by
      rw [← neighbors, ← neighbors, eq, h]

private def turn (f : Emb n j) (t : Pos j × Bool) : Emb n j :=
  if t.2 then ⟨fun i ↦ f (t.1 + i), fun _ _ h ↦ add_left_cancel (f.injective h)⟩
  else ⟨fun i ↦ f (t.1 - i), fun _ _ h ↦ sub_right_inj.mp (f.injective h)⟩

@[simp] private lemma posTurn (f : Emb n j) (a i : Pos j) : turn f (a, true) i = f (a + i) := rfl

@[simp] private lemma negTurn (f : Emb n j) (a i : Pos j) : turn f (a, false) i = f (a - i) := rfl

private lemma turn_spec (f : Emb n j) (a : Pos j) (b : Bool) :
    cycleEdges (turn f (a, b)) = cycleEdges f := by
  apply eq_of_subset_of_card_le _ (by rw [polygon_card, polygon_card])
  intro e he
  obtain ⟨i, _, rfl⟩ := mem_image.mp he
  apply mem_image.mpr
  cases b
  · refine ⟨a - (i + 1), mem_univ _, Subtype.ext ?_⟩
    simp [pair_comm, sub_add_eq_sub_sub]
  · refine ⟨a + i, mem_univ _, Subtype.ext ?_⟩
    simp [add_assoc]

private lemma turn_inj (f : Emb n j) : Function.Injective (turn f) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ eq
  have h := congrArg (fun e : Emb n j ↦ e 0) eq
  have k := congrArg (fun e : Emb n j ↦ e 1) eq
  cases x <;> cases y <;>
    simp only [posTurn, negTurn, add_zero, sub_zero,
      EmbeddingLike.apply_eq_iff_eq] at h k <;> subst b <;>
    first | rfl | exact (pm _ k).elim | exact (pm _ k.symm).elim
open Fin.NatCast in
private lemma fixed_dir {f g : Emb n j} (eq : cycleEdges f = cycleEdges g)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := by
  have prop (m : ℕ) : f (m : Pos j) = g (m : Pos j) ∧
      f ((m : Pos j) + 1) = g ((m : Pos j) + 1) := by
    induction m with
    | zero => simpa using And.intro h0 h1
    | succ m ih =>
      rw [Nat.cast_succ]
      refine ⟨ih.2, ?_⟩
      have e := local_step eq ih.2.symm
      simp only [add_sub_cancel_right, ← ih.1] at e
      have v : g ((m : Pos j) + 1 + 1) ∈ ({f (m : Pos j), f ((m : Pos j) + 1 + 1)} : Finset _) :=
        e ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp v with v | v
      · have k : ((m : Pos j) + 1 + 1) = (m : Pos j) := g.injective (v.trans ih.1)
        have z := pm ((m : Pos j) + 1)
        simp [k] at z
      · exact (mem_singleton.mp v).symm
  apply DFunLike.ext
  intro i
  simpa using (prop i.val).1

private lemma fiber (f : Emb n j) :
    univ.filter (fun g ↦ cycleEdges g = cycleEdges f) = univ.image (turn f) := by
  ext g
  simp only [mem_filter, mem_image, mem_univ, true_and]
  constructor
  · intro eq
    have ss := congrArg ends eq
    rw [vertices, vertices] at ss
    have m : g 0 ∈ univ.image f := ss ▸ mem_image_of_mem _ (mem_univ _)
    obtain ⟨a, _, ha⟩ := mem_image.mp m
    have h := local_step eq.symm ha.symm
    have v : g 1 ∈ ({f (a - 1), f (a + 1)} : Finset _) :=
      h ▸ (by simp : g 1 ∈ ({g (0 - 1), g (0 + 1)} : Finset _))
    rcases mem_insert.mp v with u | u
    · exact ⟨(a, false), fixed_dir (by rw [turn_spec, eq]) (by simp [ha]) (by simpa using u.symm)⟩
    · exact ⟨(a, true), fixed_dir (by rw [turn_spec, eq]) (by simp [ha])
        (by simpa using (mem_singleton.mp u).symm)⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact turn_spec ..

private lemma polys_card (n j) : (polys n j).card * (2 * (j + 3)) = n.descFactorial (j + 3) := by
  have eq := card_eq_sum_card_fiberwise (s := (univ : Finset (Emb n j)))
    (t := polys n j) (f := cycleEdges) (fun f _ ↦ mem_image_of_mem _ (mem_univ f))
  have sz (C) (h : C ∈ polys n j) :
      (univ.filter fun g : Emb n j ↦ cycleEdges g = C).card = 2 * (j + 3) := by
    obtain ⟨f, _, rfl⟩ := mem_image.mp h
    rw [fiber, card_image_of_injective _ (turn_inj f)]
    simp [mul_comm]
  rw [sum_congr rfl sz] at eq
  simpa [Fintype.card_embedding_eq, mul_comm] using eq.symm

private def atV (U : E n) (v : V n) := U.filter fun e ↦ v ∈ e.val

private lemma incidence (f : Emb n j) (i : Pos j) :
    atV (cycleEdges f) (f i) = {side f (i - 1), side f i} := by
  ext e
  simp only [atV, mem_filter, cycleEdges_eq, mem_image, mem_univ, true_and, mem_insert,
    mem_singleton]
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    change f i ∈ ({f t, f (t + 1)} : Finset _) at h
    simp only [mem_insert, mem_singleton, EmbeddingLike.apply_eq_iff_eq] at h
    rcases h with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⟨_, rfl⟩, by simp [side]⟩
    · exact ⟨⟨_, rfl⟩, by simp [side]⟩

private lemma inc_two {C : E n} (hc : C ∈ polys n j) (v : V n) (hv : v ∈ ends C) :
    (atV C v).card = 2 := by
  obtain ⟨f, _, rfl⟩ := mem_image.mp hc
  rw [vertices] at hv
  obtain ⟨i, _, rfl⟩ := mem_image.mp hv
  rw [incidence, card_pair]
  exact (side_inj f).ne (by simp)

private lemma cycle_size {C : E n} (hc : C ∈ polys n j) :
    C.card = j + 3 ∧ (ends C).card = j + 3 := by
  obtain ⟨f, _, rfl⟩ := mem_image.mp hc
  exact ⟨polygon_card _, by simp [vertices, card_image_of_injective _ f.injective]⟩

private lemma handshake (U : E n) : ∑ v ∈ ends U, (atV U v).card = 2 * U.card := by
  have a (v) : (atV U v).card = ∑ e ∈ U, if v ∈ e.val then 1 else 0 := by
    simp [atV]
  simp_rw [a]
  rw [sum_comm]
  have b (e) (he : e ∈ U) : (ends U).filter (fun v ↦ v ∈ e.val) = e.val :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (fun v hv ↦ mem_biUnion.mpr ⟨e, he, hv⟩))
  simp only [sum_boole, Nat.cast_id]
  rw [sum_congr rfl (fun e he ↦ (congrArg card (b e he)).trans e.2)]
  simp [mul_comm]

private lemma union_deg {F : Finset (E n)} (hc : ∀ C ∈ F, ∃ j, C ∈ polys n j) {v : V n}
    (hv : v ∈ ends (F.biUnion id)) : 2 ≤ (atV (F.biUnion id) v).card := by
  obtain ⟨e, he, ve⟩ := mem_biUnion.mp hv
  obtain ⟨C, hC, h⟩ := mem_biUnion.mp he
  obtain ⟨j, m⟩ := hc C hC
  exact (inc_two m v (mem_biUnion.mpr ⟨e, h, ve⟩)).ge.trans
    (card_le_card (filter_subset_filter _ (subset_biUnion_of_mem id hC)))
-- If every touched vertex has degree two, following successors cannot leave a
-- second cycle through the same vertex. The cycles therefore have identical edges.
open Fin.NatCast in
private lemma follow {C U : E n} (f : Emb n j) (hf : cycleEdges f ⊆ U) (hC : C ⊆ U) {l}
    (cy : C ∈ polys n l) (deg : ∀ v ∈ ends U, (atV U v).card = 2) {i : Pos j}
    (hi : f i ∈ ends C) : cycleEdges f ⊆ C := by
  have pin (x) (hx : f x ∈ ends C) : side f x ∈ C := by
    have sub : atV C (f x) ⊆ atV U (f x) := filter_subset_filter _ hC
    have u : f x ∈ ends U :=
      mem_biUnion.mpr ⟨_, hf (mem_image_of_mem _ (mem_univ x)), mem_insert_self ..⟩
    have eq := eq_of_subset_of_card_le sub (by rw [inc_two cy _ hx, deg _ u])
    exact (mem_filter.mp (show side f x ∈ atV C (f x) by
      rw [eq]
      exact mem_filter.mpr ⟨hf (mem_image_of_mem _ (mem_univ _)), mem_insert_self ..⟩)).1
  have all (t : ℕ) : f (i + (t : Pos j)) ∈ ends C := by
    induction t with
    | zero => simpa using hi
    | succ t ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact mem_biUnion.mpr ⟨_, pin _ ih, mem_insert_of_mem (mem_singleton_self _)⟩
  intro e he
  obtain ⟨x, _, rfl⟩ := mem_image.mp he
  apply pin
  simpa using all (x - i).val
-- The handshake identity makes the extra edge in an overlapping tuple quantitative.

private lemma excess {F : Finset (E n)} (hc : ∀ C ∈ F, ∃ j, C ∈ polys n j) {A B : E n}
    (ha : A ∈ F) (hb : B ∈ F) (ne : A ≠ B) (meet : ¬ Disjoint (ends A) (ends B)) :
    (ends (F.biUnion id)).card + 1 ≤ (F.biUnion id).card := by
  let U := F.biUnion id
  change (ends U).card + 1 ≤ U.card
  by_contra! no
  have upper : U.card ≤ (ends U).card := by
    omega
  have deg (v) (hv : v ∈ ends U) : (atV U v).card = 2 := by
    have le := union_deg hc hv
    apply le_antisymm _ le
    by_contra! gt
    have lt : (∑ _x ∈ ends U, 2) < ∑ x ∈ ends U, (atV U x).card :=
      sum_lt_sum (fun x hx ↦ union_deg hc hx) ⟨v, hv, gt⟩
    rw [handshake] at lt
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at lt
    omega
  obtain ⟨j, aj⟩ := hc A ha
  obtain ⟨k, bk⟩ := hc B hb
  obtain ⟨v, va, vb⟩ := not_disjoint_iff.mp meet
  have sub {C D : E n} {l q} (c : C ∈ polys n l) (d : D ∈ polys n q)
      (one : C ∈ F) (two : D ∈ F) (vC : v ∈ ends C) (vD : v ∈ ends D) : C ⊆ D := by
    obtain ⟨f, _, rfl⟩ := mem_image.mp c
    rw [vertices] at vC
    obtain ⟨i, _, rfl⟩ := mem_image.mp vC
    exact follow f (subset_biUnion_of_mem id one) (subset_biUnion_of_mem id two) d deg vD
  exact ne (Subset.antisymm (sub aj bk ha hb va vb) (sub bk aj hb ha vb va))

private def pool (n : ℕ) (L : Finset ℕ) : Finset (E n) := L.biUnion (cycleSets n)

private lemma len_spec {l : ℕ} {C : E n} (h : C ∈ cycleSets n l) :
    3 ≤ l ∧ C ∈ polys n (l - 3) ∧ C.card = l ∧ (ends C).card = l := by
  unfold cycleSets at h
  split_ifs at h with h3
  · have s := cycle_size h
    exact ⟨h3, h, by omega, by omega⟩
  · simp at h

private lemma member {L : Finset ℕ} {C : E n} (h : C ∈ pool n L) :
    C.card ∈ L ∧ C ∈ polys n (C.card - 3) ∧ (ends C).card = C.card ∧ 3 ≤ C.card := by
  obtain ⟨l, hl, cl⟩ := mem_biUnion.mp h
  obtain ⟨t, c, cl, s⟩ := len_spec cl
  rw [cl]
  exact ⟨hl, c, s, t⟩

/-- **Edges of a cyclic embedding belong to the catalogue.** An injection from $j+3$ cyclically
ordered positions into $n$ vertices gives one unoriented cycle of length $j+3$.

Source: Frieze–Karoński, [§2.1, p. 28](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
public theorem cycleEdges_mem {n j : ℕ} (f : Fin (j + 3) ↪ Fin n) :
    cycleEdges f ∈ cycleSets n (j + 3) := by
  unfold cycleSets
  simp only [show 3 ≤ j + 3 by omega, ite_true]
  exact mem_image_of_mem _ (mem_univ f)

/-- **Number of undirected cycles of a specified length.** On $n$ labelled vertices, for
$\ell\ge3$ there are $n^{\underline{\ell}}/(2\ell)$ possible cycle edge sets, where the numerator
is a falling factorial. Each such set has $2\ell$ traversals; if $\ell>n$ the count is zero.

Source: denominator in Frieze–Karoński,
[§2.1, proof of Theorem 2.1, p. 28](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
public theorem cycleSets_card (n l : ℕ) (h : 3 ≤ l) :
    (cycleSets n l).card * (2 * l) = n.descFactorial l := by
  have t := polys_card n (l - 3)
  rw [Nat.sub_add_cancel h] at t
  unfold cycleSets
  rw [ite_eq_left h]
  exact t

/-- **Simple cycle count by length.** Count distinct sets of edges of simple cycles whose length
belongs to the finite set $L$. Rotations and reversed traversals give the same edge set. Extra
edges do not disqualify a particular cycle, but may create other counted cycles.

Source: Frieze–Karoński,
[§2.1, proof of Theorem 2.1, p. 28](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
@[expose] public def count (L : Finset ℕ) (w : Pair n → Bool) :=
  ((L.biUnion (cycleSets n)).filter (fun C ↦ ∀ e ∈ C, w e = true)).card

/-- **Cycle intensity for a fixed finite set of lengths.** Add $c^\ell/(2\ell)$ over
$\ell\in L$ with $\ell\ge3$. When $np_n\to c$ in the independent-edge model, this sum is
the limiting mean of the total number of cycles with those lengths.

Source: Frieze–Karoński,
[§2.1, proof of Theorem 2.1, p. 28](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
@[expose] public def intensity (L : Finset ℕ) (c : ℝ) :=
  ∑ l ∈ L, if 3 ≤ l then c ^ l / (2 * l) else 0

private def mean (n : ℕ) (L : Finset ℕ) (p : I) := ∑ C ∈ pool n L, (p : ℝ) ^ C.card

private lemma len_sum (n : ℕ) (L : Finset ℕ) (p : I) :
    mean n L p = ∑ l ∈ L, if 3 ≤ l then
      (n.descFactorial l : ℝ) * (p : ℝ) ^ l / (2 * l) else 0 := by
  unfold mean pool
  rw [sum_biUnion (fun a _ b _ ne ↦ disjoint_left.mpr fun C ha hb ↦
    ne ((len_spec ha).2.2.1.symm.trans (len_spec hb).2.2.1))]
  apply sum_congr rfl
  intro l _
  by_cases hl : 3 ≤ l
  · rw [ite_eq_left hl, sum_congr rfl (fun C hc ↦ congrArg ((p : ℝ) ^ ·) (len_spec hc).2.2.1),
      sum_const]
    have h := polys_card n (l - 3)
    rw [Nat.sub_add_cancel hl] at h
    rw [cycleSets, ite_eq_left hl, nsmul_eq_mul]
    have cast : ((polys n (l - 3)).card : ℝ) * (2 * l) = n.descFactorial l := by
      exact_mod_cast h
    rw [← cast]
    change ((polys n (l - 3)).card : ℝ) * (p : ℝ) ^ l = _
    field_simp
  · simp [cycleSets, hl]

private lemma limit_mean {p : ℕ → I} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) (L : Finset ℕ) :
    Tendsto (fun n ↦ mean n L (p n)) atTop (𝓝 (intensity L c)) := by
  simp_rw [len_sum]
  apply tendsto_finsetSum
  intro l _
  split_ifs with hl
  · have t := (ProbabilityTheory.tendsto_choose_mul_pow_atTop l h).const_mul (l.factorial : ℝ)
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    convert! t.div_const (2 * (l : ℝ)) using 1
    · ext
      ring
    · field_simp
  · exact tendsto_const_nhds

private def allE {k} (f : Fin k → E n) := univ.biUnion f

private def used {k} (f : Fin k → E n) := ends (allE f)

private def weight {k} (f : Fin k → E n) := ∑ i, (f i).card

private lemma support_union {k} (f : Fin k → E n) : used f = univ.biUnion fun i ↦ ends (f i) := by
  ext
  simp [used, ends, allE]
  aesop
-- Comparing the factorial moment with a power of the mean also introduces repeated copies.

private lemma strict_union {α β : Type*} [Fintype α] [DecidableEq β] {t : α → Finset β} {i j : α}
    (ne : i ≠ j) (meet : ¬ Disjoint (t i) (t j)) :
    (univ.biUnion t).card < ∑ x, (t x).card := by
  classical
  let H := univ.erase i
  have split : univ = insert i H := (insert_erase (mem_univ _)).symm
  rw [split, biUnion_insert, sum_insert (show i ∉ H from notMem_erase i univ)]
  have m : ¬ Disjoint (t i) (H.biUnion t) :=
    fun dis ↦ meet (dis.mono_right (subset_biUnion_of_mem t (mem_erase.mpr ⟨ne.symm, mem_univ _⟩)))
  have emp := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp m)
  have eq := card_union_add_card_inter (t i) (H.biUnion t)
  have le := card_biUnion_le (s := H) (t := t)
  omega

private lemma error_one {k : ℕ} {f : Fin k → E n} {L : Finset ℕ}
    (hf : ∀ i, f i ∈ pool n L) (p : I) :
    |(if Function.Injective f then (p : ℝ) ^ (allE f).card else 0) - (p : ℝ) ^ weight f| ≤
      (p : ℝ) ^ ((used f).card + 1) := by
  classical
  have sizes : (∑ i, (ends (f i)).card) = weight f := sum_congr rfl fun i _ ↦ (member (hf i)).2.2.1
  have bound {u} (le : (used f).card + 1 ≤ u) : (p : ℝ) ^ u ≤ (p : ℝ) ^ ((used f).card + 1) :=
    pow_le_pow_of_le_one p.2.1 p.2.2 le
  by_cases inj : Function.Injective f
  · rw [ite_eq_left inj]
    have le : (allE f).card ≤ weight f := card_biUnion_le
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one p.2.1 p.2.2 le))]
    by_cases dis : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint f
    · rw [show (allE f).card = weight f from card_biUnion dis, sub_self]
      exact pow_nonneg p.2.1 _
    · have hit : ∃ i j, i ≠ j ∧ ¬ Disjoint (f i) (f j) := by
        simpa [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun] using dis
      obtain ⟨i, j, ne, m⟩ := hit
      obtain ⟨e, ei, ej⟩ := not_disjoint_iff.mp m
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < e.val.card by rw [e.2]; decide)
      have u : (univ.image f).biUnion id = allE f := by
        ext
        simp [allE]
      have c (C) (hC : C ∈ univ.image f) : ∃ j, C ∈ polys n j := by
        obtain ⟨b, _, rfl⟩ := mem_image.mp hC
        exact ⟨_, (member (hf b)).2.1⟩
      have x := excess c (mem_image_of_mem f (mem_univ i)) (mem_image_of_mem f (mem_univ j))
        (inj.ne ne)
        (not_disjoint_iff.mpr ⟨v, mem_biUnion.mpr ⟨e, ei, hv⟩, mem_biUnion.mpr ⟨e, ej, hv⟩⟩)
      rw [u] at x
      exact (sub_le_self _ (pow_nonneg p.2.1 _)).trans (bound x)
  · rw [ite_eq_right inj, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg p.2.1 _)]
    apply bound
    rw [support_union, ← sizes]
    obtain ⟨i, j, eq, ne⟩ := Function.not_injective_iff.mp inj
    apply strict_union ne
    rw [eq, disjoint_self]
    intro emp
    have sz := (member (hf j)).2.2
    rw [emp] at sz
    change 0 = _ ∧ _ at sz
    omega

private def tuples (n k : ℕ) (L : Finset ℕ) := Fintype.piFinset fun _ : Fin k ↦ pool n L

private lemma emb_count {α : Type*} [DecidableEq α] (S : Finset α) (k : ℕ) :
    S.card.descFactorial k =
      ((Fintype.piFinset (fun _ : Fin k ↦ S)).filter Function.Injective).card := by
  classical
  rw [← show Fintype.card (Fin k ↪ S) = S.card.descFactorial k by simp [Fintype.card_embedding_eq],
    ← card_univ]
  apply card_bij (fun f _ ↦ fun i ↦ (f i).val)
  · intro f _
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i ↦ (f i).property),
      Subtype.val_injective.comp f.injective⟩
  · intro f _ g _ eq
    apply DFunLike.ext
    intro i
    exact Subtype.ext (congrFun eq i)
  · intro f hf
    obtain ⟨m, inj⟩ := mem_filter.mp hf
    exact ⟨⟨fun i ↦ ⟨f i, Fintype.mem_piFinset.mp m i⟩, fun x y e ↦ inj (congrArg Subtype.val e)⟩,
      mem_univ _, rfl⟩

private def mom (n k : ℕ) (L : Finset ℕ) (p : I) := ∫ w, ((count L w).descFactorial k : ℝ) ∂G n p

private lemma expand (n k : ℕ) (L : Finset ℕ) (p : I) :
    mom n k L p = ∑ f ∈ tuples n k L,
      if Function.Injective f then (p : ℝ) ^ (allE f).card else 0 := by
  classical
  let T := tuples n k L
  let S (w : Pair n → Bool) := (pool n L).filter fun C ↦ ∀ e ∈ C, w e = true
  have u (w) : (Fintype.piFinset (fun _ : Fin k ↦ S w)).filter Function.Injective =
      T.filter (fun f ↦ Function.Injective f ∧ w ∈ containsEvent (allE f)) := by
    ext f
    simp only [T, tuples, S, mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h, inj⟩
      refine ⟨fun i ↦ (h i).1, inj, ?_⟩
      intro e he
      obtain ⟨i, _, ei⟩ := mem_biUnion.mp he
      exact (h i).2 e ei
    · rintro ⟨h, inj, all⟩
      refine ⟨fun i ↦ ⟨h i, fun e he ↦ all e (mem_biUnion.mpr ⟨i, mem_univ _, he⟩)⟩, inj⟩
  have eq (w : Pair n → Bool) : ((count L w).descFactorial k : ℝ) =
      ∑ f ∈ T, (if Function.Injective f then
        (containsEvent (allE f)).indicator (1 : (Pair n → Bool) → ℝ) w else 0) := by
    change ((S w).card.descFactorial k : ℝ) = _
    rw [emb_count, u]
    simp only [Set.indicator_apply, Pi.one_apply]
    rw [← sum_boole]
    simp only [ite_and]
  unfold mom
  simp_rw [eq]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  apply sum_congr rfl
  intro f _
  by_cases i : Function.Injective f
  · simp [i, integral_indicator_one (Set.toFinite _).measurableSet,
      randomSubsetLaw_real_containsEvent]
  · simp [i]

private lemma independent (n k : ℕ) (L : Finset ℕ) (p : I) :
    (mean n L p) ^ k = ∑ f ∈ tuples n k L, (p : ℝ) ^ weight f := by
  rw [← show (∏ _i : Fin k, mean n L p) = (mean n L p) ^ k by simp]
  unfold mean
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro f _
  rw [weight, Finset.prod_pow_eq_pow_sum]

private def cap (L : Finset ℕ) (k : ℕ) := k * (L.sup id)

private lemma used_le {L k} {f : Fin k → E n} (hf : f ∈ tuples n k L) :
    (used f).card ≤ cap L k := by
  rw [support_union]
  apply card_biUnion_le.trans
  calc _ ≤ ∑ _i : Fin k, L.sup id := by
         apply sum_le_sum
         intro i _
         have v := member (Fintype.mem_piFinset.mp hf i)
         rw [v.2.2.1]
         exact le_sup (f := id) v.1
       _ = _ := by
         simp [cap]

private def constBound (k v : ℕ) := (2 ^ (v.choose 2)) ^ k

private lemma support_fiber {k : ℕ} {T : Finset (Fin k → E n)} (S : Finset (V n)) :
    (T.filter fun f ↦ used f = S).card ≤ constBound k S.card := by
  have sub : (T.filter (fun f ↦ used f = S)) ⊆
      Fintype.piFinset (fun _ : Fin k ↦ (pairsIn S).powerset) := by
    intro f hf
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_powerset.mpr
    intro e he
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro v hv
    rw [←(mem_filter.mp hf).2]
    exact mem_biUnion.mpr ⟨e, mem_biUnion.mpr ⟨i, mem_univ _, he⟩, hv⟩
  exact (card_le_card sub).trans_eq (by simp [card_pairsIn, constBound])
-- On a fixed support of size v, at most 2^(k * binom(v,2)) edge-set tuples are possible.

private def err (n k : ℕ) (L : Finset ℕ) (p : I) :=
  ∑ v ∈ range (cap L k + 1), (n.choose v : ℝ) * constBound k v * (p : ℝ) ^ (v + 1)

private lemma estimate (n k : ℕ) (L : Finset ℕ) (p : I) :
    |mom n k L p - (mean n L p) ^ k| ≤ err n k L p := by
  classical
  rw [expand, independent, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  let T := tuples n k L
  let g (f : Fin k → E n) := (p : ℝ) ^ ((used f).card + 1)
  apply (sum_le_sum (g := g) (fun f hf ↦ error_one (Fintype.mem_piFinset.mp hf) p)).trans
  let sets (v) := (univ : Finset (Fin n)).powersetCard v
  have m : ∀ f ∈ T, (used f).card ∈ range (cap L k + 1) :=
    fun _ hf ↦ mem_range.mpr (Nat.lt_succ_of_le (used_le hf))
  change (∑ f ∈ T, g f) ≤ _
  rw [← sum_fiberwise_of_maps_to m g]
  apply sum_le_sum
  intro v _
  let H := T.filter fun f ↦ (used f).card = v
  have toS (f) (hf : f ∈ H) : used f ∈ sets v :=
    mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hf).2⟩
  rw [← sum_fiberwise_of_maps_to toS g]
  calc
    _ ≤ ∑ _S ∈ sets v, (constBound k v : ℝ) * (p : ℝ) ^ (v + 1) := by
      apply sum_le_sum
      intro S hS
      have sv := (mem_powersetCard.mp hS).2
      have eq (f) (hf : f ∈ H.filter (fun f ↦ used f = S)) : g f = (p : ℝ) ^ (v + 1) := by
        dsimp only [g]
        rw [(mem_filter.mp hf).2, sv]
      rw [sum_congr rfl eq, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg p.2.1 _)
      exact_mod_cast sv ▸ support_fiber (T := H) S
    _ = _ := by
      simp [sets, mul_assoc]

private lemma moment_lim {p : ℕ → I} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) (L : Finset ℕ) (k : ℕ) :
    Tendsto (fun n ↦ mom n k L (p n)) atTop (𝓝 ((intensity L c) ^ k)) := by
  have z : Tendsto (fun n ↦ err n k L (p n)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := range (cap L k + 1)) (M := ℝ)]
    apply tendsto_finsetSum
    intro j _
    have r := ((ProbabilityTheory.tendsto_choose_mul_pow_atTop j h).mul
      (ProbabilityTheory.tendsto_zero_of_tendsto_mul_atTop h)).mul_const
      (constBound k j : ℝ)
    simp only [mul_zero, zero_mul] at r
    apply r.congr
    intro n
    rw [pow_succ]
    ring
  have t := (limit_mean h L).pow k
  have lo := t.sub z
  have hi := t.add z
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (.of_forall fun n ↦ ?_) (.of_forall fun n ↦ ?_) <;>
    have v := abs_le.mp (estimate n k L (p n)) <;> linarith

-- Shift the alternating binomial sums by k to recover the mass at k.

private def slice (r k m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (k + j).choose k * r.choose (k + j)

private lemma slice_formula (r k m : ℕ) :
    slice r k m = (r.choose k : ℝ) * ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (r - k).choose j := by
  rw [slice, mul_sum]
  apply sum_congr rfl
  intro j _
  have e := Nat.choose_mul (n := r) (k := k + j) (s := k) (by omega)
  simp only [Nat.add_sub_cancel_left] at e
  have h : (r.choose (k + j) : ℝ) * (k + j).choose k = r.choose k * ((r - k).choose j : ℝ) := by
    exact_mod_cast e
  linear_combination (-1 : ℝ) ^ j * h

private lemma slice_bounds (r k m : ℕ) :
    slice r k (2 * m + 1) ≤ (if r = k then 1 else 0) ∧
      (if r = k then 1 else 0) ≤ slice r k (2 * m) := by
  rcases lt_trichotomy r k with lt | rfl | gt
  · have z (j) : r.choose (k + j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [slice, z, lt.ne]
  · simp [slice_formula (k := r) (r := r) _, sum_range_succ', Nat.choose_zero_succ]
  · let l := r - k - 1
    have e : r - k = l + 1 := by
      dsimp [l]
      omega
    have f (u : ℕ) : (∑ j ∈ range (u + 1), (-1 : ℝ) ^ j * (r - k).choose j) =
        (-1 : ℝ) ^ u * l.choose u := by
      rw [e]
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := l) (m := u))
    simp only [slice_formula _ _ _, f, ite_eq_right (Ne.symm gt.ne), pow_add, pow_mul]
    norm_num
    constructor <;> positivity

private abbrev Stat := (n : ℕ) → (Pair n → Bool) → ℕ

private def moment (X : Stat) (n k : ℕ) (p : I) := ∫ w, ((X n w).choose k : ℝ) ∂G n p

private def mass (Y : Stat) (n k : ℕ) (p : I) := (G n p).real {w | Y n w = k}

private def trunc (Y : Stat) (n k m : ℕ) (p : I) :=
  ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (k + j).choose k * moment Y n (k + j) p

private lemma mass_bounds (Y : Stat) (n k m : ℕ) (p : I) :
    trunc Y n k (2 * m + 1) p ≤ mass Y n k p ∧
      mass Y n k p ≤ trunc Y n k (2 * m) p := by
  let μ := G n p
  let X (w : Pair n → Bool) := Y n w
  have val (j) : (∫ w, slice (X w) k j ∂μ) = trunc Y n k j p := by
    simp [slice, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      integral_const_mul, trunc, moment, μ, X]
  let E := {w | X w = k}
  have point (w) : E.indicator (1 : (Pair n → Bool) → ℝ) w = if X w = k then 1 else 0 := by
    simp [E, Set.indicator]
  change _ ≤ μ.real E ∧ μ.real E ≤ _
  rw [← val, ← val, ← integral_indicator_one (Set.toFinite E).measurableSet]
  constructor
  · exact integral_mono Integrable.of_finite Integrable.of_finite
      (fun w ↦ (point w).symm ▸ (slice_bounds (X w) k m).1)
  · exact integral_mono Integrable.of_finite Integrable.of_finite
      (fun w ↦ (point w).symm ▸ (slice_bounds (X w) k m).2)

private lemma sieve (Y : Stat) (p : ℕ → I) (a : ℝ)
    (bm : ∀ j, Tendsto (fun n ↦ moment Y n j (p n)) atTop (𝓝 (a ^ j / j.factorial))) (k : ℕ) :
    Tendsto (fun n ↦ mass Y n k (p n)) atTop (𝓝 (Real.exp (-a) * a ^ k / k.factorial)) := by
  let S (m : ℕ) := (∑ j ∈ range m, (-a) ^ j / j.factorial) * (a ^ k / k.factorial)
  have ser : Tendsto S atTop (𝓝 (Real.exp (-a) * a ^ k / k.factorial)) := by
    rw [mul_div_assoc, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-a)).tendsto_sum_nat.mul_const _
  have part (m) : Tendsto (fun n ↦ trunc Y n k m (p n)) atTop (𝓝 (S (m + 1))) := by
    unfold S trunc
    rw [sum_mul]
    apply tendsto_finsetSum
    intro j _
    have e := (bm (k + j)).const_mul ((-1 : ℝ) ^ j * (k + j).choose k)
    have fact : ((k + j).choose k : ℝ) * k.factorial * j.factorial = (k + j).factorial := by
      exact_mod_cast (show (k + j).choose k * k.factorial * j.factorial = (k + j).factorial by
        simpa only [Nat.add_sub_cancel_left]
          using Nat.choose_mul_factorial_mul_factorial (show k ≤ k + j by omega))
    change Tendsto _ _ (𝓝 ((-1 : ℝ) ^ j * (k + j).choose k *
      (a ^ (k + j) / (k + j).factorial))) at e
    convert! e using 2
    rw [pow_add, neg_eq_neg_one_mul a, mul_pow]
    field_simp
    rw [← fact]
    ring
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp ser |>.1 b hb)
    filter_upwards [tendsto_order.mp (part (2 * m + 1)) |>.1 b (hm _ (by omega))] with n hn
    exact hn.trans_le (mass_bounds Y n k m (p n)).1
  · intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp ser |>.2 b hb)
    filter_upwards [tendsto_order.mp (part (2 * m)) |>.2 b (hm _ (by omega))] with n hn
    exact (mass_bounds Y n k m (p n)).2.trans_lt hn


/-- **Poisson law for a finite collection of cycle lengths.** In the independent-edge
graph $G(n,p_n)$, assume $np_n\to c$ with finite $c$. Fix a finite set of lengths $L$. The
probability of exactly $k$ simple cycles with lengths in $L$ tends to $e^{-a}a^k/k!$, where
$a=\sum_{\ell\in L,\ell\ge3}c^\ell/(2\ell)$. This is a law for one total, not a joint
independence assertion about several length counts.

Source: Frieze–Karoński study one fixed strictly balanced graph at positive intensity. The
finite-set total and the zero-intensity case are derived here using their overlap argument,
[§5.2, Theorem 5.6 and Lemma 5.7, pp. 86–87](https://www.math.cmu.edu/~af1p/Book.pdf#page=96). -/
public theorem finite_law (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) (L : Finset ℕ) (k : ℕ) :
    let a := intensity L c
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | count L w = k}) atTop
      (𝓝 (Real.exp (-a) * a ^ k / k.factorial)) := by
  intro a
  apply sieve (fun _ ↦ count L) p a _ k
  intro j
  have z := (moment_lim h L j).div_const (j.factorial : ℝ)
  apply z.congr
  intro n
  unfold mom moment
  simp_rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, integral_const_mul]
  field_simp

/-- **Finite mean of the cycle count.** In the independent-edge graph $G(n,p)$, the expected
number of simple cycles with lengths in $L$ is the sum of $n^{\underline{\ell}}p^\ell/(2\ell)$
over $\ell\in L$ with $\ell\ge3$. Chords and edges outside the cycle are unrestricted.

Source: Frieze–Karoński,
[§2.1, proof of Theorem 2.1, p. 28](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
public theorem mean_count (n : ℕ) (p : I) (L : Finset ℕ) :
    (∫ w, (count L w : ℝ) ∂randomSubsetLaw (fun _ : Pair n ↦ p)) =
      ∑ l ∈ L, if 3 ≤ l then (n.descFactorial l : ℝ) * (p : ℝ) ^ l / (2 * l) else 0 := by
  rw [← len_sum]
  have e (w : Pair n → Bool) : (count L w : ℝ) =
      ∑ C ∈ pool n L, (containsEvent C).indicator (1 : (Pair n → Bool) → ℝ) w := by
    change (((pool n L).filter (fun C ↦ ∀ e ∈ C, w e = true)).card : ℝ) = _
    simp [Set.indicator_apply, containsEvent]
  simp_rw [e]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp [integral_indicator_one (Set.toFinite _).measurableSet, randomSubsetLaw_real_containsEvent,
    mean]

/-- **All simple cycles.** There are no injective cycles longer than the vertex set.

Source: Frieze–Karoński,
[§2.1, proof of Theorem 2.1, p. 28](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
@[expose] public def total (w : Pair n → Bool) := count (range (n + 1)) w

private lemma live_iff (f : Emb n j) (w : Pair n → Bool) :
    w ∈ containsEvent (cycleEdges f) ↔ ∀ i, (pairGraph w).Adj (f i) (f (i + 1)) := by
  constructor
  · intro h i
    exact ⟨by simp, h (side f i) (mem_image_of_mem _ (mem_univ i))⟩
  · intro h e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact (h i).choose_spec

private lemma copy_iff (w : Pair n → Bool) :
    SimpleGraph.IsContained (SimpleGraph.cycleGraph (j + 3)) (pairGraph w) ↔
      ∃ f : Emb n j, w ∈ containsEvent (cycleEdges f) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨f, f.injective⟩, (live_iff _ _).mpr ?_⟩
    intro i
    apply f.toHom.map_adj
    rw [SimpleGraph.cycleGraph_adj]
    right
    abel
  · rintro ⟨f, h⟩
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    intro x y a
    rcases SimpleGraph.cycleGraph_adj.mp a with a | a
    · rw [sub_eq_iff_eq_add'] at a
      rw [a]
      exact ((live_iff f w).mp h y).symm
    · rw [sub_eq_iff_eq_add'] at a
      rw [a]
      exact (live_iff f w).mp h x

/-- **Graph interpretation.** The count is positive exactly when the sampled graph
has a simple closed walk of a length in $L$. It need not be an induced cycle.

Source: graph interpretation of the cycle counts of Frieze–Karoński,
[§2.1, proof of Theorem 2.1, p. 28](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
public theorem count_pos_iff (w : Pair n → Bool) (L : Finset ℕ) : 0 < count L w ↔
    ∃ v : Fin n, ∃ q : (pairGraph w).Walk v v, q.IsCycle ∧ q.length ∈ L := by
  change 0 < ((pool n L).filter (fun C ↦ ∀ e ∈ C, w e = true)).card ↔ _
  rw [card_pos]
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨h, live⟩ := mem_filter.mp hC
    obtain ⟨len, mem, _, sz⟩ := member h
    obtain ⟨f, _, ef⟩ := mem_image.mp mem
    obtain ⟨v, q, c, l⟩ :=
      (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < C.card - 3 + 3)).mp
        (copy_iff w |>.mpr ⟨f, ef.symm ▸ live⟩)
    exact ⟨v, q, c, by rwa [l, Nat.sub_add_cancel sz]⟩
  · rintro ⟨v, q, cy, l⟩
    have hl := cy.three_le_length
    have e : q.length - 3 + 3 = q.length := Nat.sub_add_cancel hl
    have h := (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < q.length)).mpr ⟨v, q, cy, rfl⟩
    rw [← e] at h
    obtain ⟨f, live⟩ := (copy_iff w).mp h
    refine ⟨cycleEdges f, mem_filter.mpr ⟨mem_biUnion.mpr ⟨q.length, l, ?_⟩, live⟩⟩
    simp [cycleSets, hl]

/-- **The zero count is a forest.** Here acyclicity is Mathlib's predicate for the
actual sampled simple graph, not a name assigned to a formal count.

Source: Frieze–Karoński,
[§2.1, proof of Theorem 2.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
public theorem total_eq_zero (w : Pair n → Bool) : total w = 0 ↔ (pairGraph w).IsAcyclic := by
  rw [← not_iff_not]
  simp only [Nat.ne_zero_iff_zero_lt, SimpleGraph.not_isAcyclic_iff_exists_isCycle]
  rw [total, count_pos_iff]
  constructor
  · rintro ⟨v, q, h, _⟩
    exact ⟨v, q, h⟩
  · rintro ⟨v, q, h⟩
    refine ⟨v, q, h, mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    have a := (SimpleGraph.cycleGraph_isContained_iff
      (by have := h.three_le_length; omega : 2 < q.length)).mpr ⟨v, q, h, rfl⟩
    obtain ⟨f⟩ := a
    simpa using Fintype.card_le_of_injective _ f.injective

private def tailSet (n m : ℕ) := range (n + 1) \ range m

private lemma pool_split (n m : ℕ) :
    pool n (range (n + 1)) = pool n (range m) ∪ pool n (tailSet n m) := by
  ext C
  constructor
  · intro h
    obtain ⟨l, hl, cl⟩ := mem_biUnion.mp h
    by_cases b : l ∈ range m
    · exact mem_union_left _ (mem_biUnion.mpr ⟨l, b, cl⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨l, Finset.mem_sdiff.mpr ⟨hl, b⟩, cl⟩)
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨l, _, cl⟩ := mem_biUnion.mp h
      have z := card_le_univ (ends C)
      rw [(len_spec cl).2.2.2, Fintype.card_fin] at z
      exact mem_biUnion.mpr ⟨l, mem_range.mpr (by omega), cl⟩
    · obtain ⟨l, hl, cl⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨l, (Finset.mem_sdiff.mp hl).1, cl⟩

private lemma count_split (m : ℕ) (w : Pair n → Bool) :
    total w = count (range m) w + count (tailSet n m) w := by
  have dis : Disjoint (pool n (range m)) (pool n (tailSet n m)) :=
    disjoint_left.mpr fun C a b ↦ (Finset.mem_sdiff.mp (member b).1).2 (member a).1
  change ((pool n (range (n + 1))).filter _).card = ((pool n (range m)).filter _).card +
    ((pool n (tailSet n m)).filter _).card
  rw [pool_split n m, filter_union,
    card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))]

/-- **Tail bound for long cycles.** In $G(n,p)$ with independent edges, the probability
of at least one simple cycle of length $m$ or greater is at most
$\sum_{m\le\ell\le n,\ell\ge3}(np)^\ell/(2\ell)$.

Source: cutoff version of the cycle first-moment estimate in Frieze–Karoński,
[§2.1, proof of Theorem 2.1, p. 28](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
public theorem long_bound (n m : ℕ) (p : I) :
    (randomSubsetLaw (fun _ : Pair n ↦ p)).real {w | total w ≠ count (range m) w} ≤
      ∑ l ∈ range (n + 1) \ range m, if 3 ≤ l then (n * (p : ℝ)) ^ l / (2 * l) else 0 := by
  have eq : {w : Pair n → Bool | total w ≠ count (range m) w} =
      {w | 1 ≤ (count (tailSet n m) w : ℝ)} := by
    ext w
    change total w ≠ _ ↔ _
    rw [count_split m]
    simp only [Set.mem_ofPred_eq, Nat.one_le_cast]
    omega
  rw [eq]
  apply (measureReal_one_le_le_integral
    (ae_of_all _ (fun w ↦ Nat.cast_nonneg _)) Integrable.of_finite).trans
  rw [mean_count]
  apply sum_le_sum
  intro l _
  split_ifs with hl
  · rw [mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg p.2.1 _)
    exact_mod_cast Nat.descFactorial_le_pow n l
  · rfl

private lemma geom_tail {r : ℝ} (hr : 0 ≤ r) (lt : r < 1) (n m : ℕ) (p : I)
    (h : n * (p : ℝ) ≤ r) :
    (G n p).real {w | total w ≠ count (range m) w} ≤ r ^ m / (1 - r) := by
  let H := tailSet n m
  apply (long_bound n m p).trans
  have le (l) (hl : l ∈ H) : (if 3 ≤ l then (n * (p : ℝ)) ^ l / (2 * l) else 0) ≤
      r ^ m * r ^ (l - m) := by
    rw [← pow_add, Nat.add_sub_of_le (show m ≤ l by
      have := (Finset.mem_sdiff.mp hl).2; simpa using this)]
    split_ifs with b
    · apply (div_le_self (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) p.2.1) _)
        (by have := (show (3 : ℝ) ≤ l by exact_mod_cast b); linarith)).trans
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) p.2.1) h _
    · exact pow_nonneg hr _
  apply (sum_le_sum le).trans
  rw [← mul_sum, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
  have inj : Set.InjOn (fun l ↦ l - m) (H : Set ℕ) := by
    intro x hx y hy eq
    have x0 : m ≤ x := by
      simpa using (Finset.mem_sdiff.mp (show x ∈ H from hx)).2
    have y0 : m ≤ y := by
      simpa using (Finset.mem_sdiff.mp (show y ∈ H from hy)).2
    change x - m = y - m at eq
    omega
  rw [← sum_image (f := fun l ↦ r ^ l) inj, ← tsum_geometric_of_lt_one hr lt]
  exact Summable.sum_le_tsum _ (fun j _ ↦ pow_nonneg hr j) (summable_geometric_of_lt_one hr lt)

private lemma mass_diff (n m k : ℕ) (p : I) :
    |(G n p).real {w | total w = k} - (G n p).real {w | count (range m) w = k}| ≤
      (G n p).real {w | total w ≠ count (range m) w} := by
  let D := {w : Pair n → Bool | total w ≠ count (range m) w}
  let A := {w : Pair n → Bool | total w = k}
  let B := {w : Pair n → Bool | count (range m) w = k}
  have bound (S T : Set (Pair n → Bool)) (eq : ∀ w, w ∈ S → w ∉ D → w ∈ T) :
      (G n p).real S ≤ (G n p).real T + (G n p).real D := by
    apply (measureReal_mono _ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    intro w hw
    by_cases h : w ∈ D
    · exact Or.inr h
    · exact Or.inl (eq w hw h)
  have x := bound A B (fun w hw no ↦ (not_ne_iff.mp no).symm.trans hw)
  have y := bound B A (fun w hw no ↦ (not_ne_iff.mp no).trans hw)
  change |(G n p).real A - (G n p).real B| ≤ (G n p).real D
  rw [abs_le]
  constructor <;> linarith

private def truncated (m : ℕ) (c : ℝ) := intensity (range (m + 3)) c

private lemma trunc_formula (m : ℕ) (c : ℝ) :
    truncated m c = ((∑ i ∈ range (m + 2), c ^ (i + 1) / (i + 1)) - c - c ^ 2 / 2) / 2 := by
  induction m with
  | zero => norm_num [truncated, intensity, sum_range_succ]
  | succ m ih =>
    change intensity (range ((m + 3) + 1)) c = _
    unfold intensity
    rw [sum_range_succ, ite_eq_left (by omega)]
    change truncated m c + _ = _
    rw [ih, show m + 1 + 2 = m + 2 + 1 by omega,
      sum_range_succ (fun i : ℕ ↦ c ^ (i + 1) / ((i : ℝ) + 1)) (m + 2)]
    push_cast
    ring_nf
    field_simp
    ring

/-- **Subcritical cycle intensity.** For $0\le c<1$, the sum of $c^\ell/(2\ell)$ for
$\ell\ge3$ is $(-\log(1-c)-c-c^2/2)/2$, the mean in the all-cycle Poisson limit. The
definition is a real-valued expression for every $c$; it does not give a finite Poisson
mean at or above $c=1$.

Source: derived by summing the length means in Frieze–Karoński,
[§2.1, proof of Theorem 2.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
@[expose] public def forestIntensity (c : ℝ) := (-Real.log (1 - c) - c - c ^ 2 / 2) / 2

private lemma limit_trunc {c : ℝ} (hc : 0 ≤ c) (lt : c < 1) :
    Tendsto (fun m ↦ truncated m c) atTop (𝓝 (forestIntensity c)) := by
  simp_rw [trunc_formula]
  apply Tendsto.div_const
  apply Tendsto.sub_const
  apply Tendsto.sub_const
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := c) (by simpa [abs_of_nonneg hc] using lt)
  exact hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)

/-- **All-cycle Poisson law below the transition.** In $G(n,p_n)$ with independent edges
and $np_n\to c$ for $0\le c<1$, the probability of exactly $k$ simple cycles tends to the
$k$th Poisson mass with mean $(-\log(1-c)-c-c^2/2)/2$. Cycles of any length count,
including those with chords or tree attachments.

Source: derived here by truncating Frieze–Karoński's finite mean series,
[§2.1, proof of Theorem 2.1, p. 28](https://www.math.cmu.edu/~af1p/Book.pdf#page=38). -/
public theorem total_law (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) (lt : c < 1) (k : ℕ) :
    let a := forestIntensity c
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | total w = k}) atTop
      (𝓝 (Real.exp (-a) * a ^ k / k.factorial)) := by
  intro a
  have hc := le_of_tendsto_of_tendsto' tendsto_const_nhds h
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (p n).2.1)
  let r := (1 + c) / 2
  have r0 : 0 ≤ r := by
    dsimp [r]
    linarith
  have rc : c < r := by
    dsimp [r]
    linarith
  have r1 : r < 1 := by
    dsimp [r]
    linarith
  let mass (v : ℝ) := Real.exp (-v) * v ^ k / k.factorial
  have D := (limit_trunc hc lt)
  have cont : Continuous mass := by
    fun_prop
  have q := (cont.tendsto _).comp D
  have z := ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).comp (tendsto_add_atTop_nat 3)).div_const
    (1 - r)
  rw [zero_div] at z
  change Tendsto _ _ (𝓝 (mass a))
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨m, hm, hz⟩ := ((Metric.tendsto_nhds.mp q (ε / 3) (by positivity)).and
    (z.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))).exists
  have fixed := finite_law p c h (range (m + 3)) k
  filter_upwards [Metric.tendsto_nhds.mp fixed (ε / 3) (by positivity),
    h.eventually (gt_mem_nhds rc)] with n hn hp
  have diff := (mass_diff n (m + 3) k (p n)).trans (geom_tail r0 r1 n (m + 3) (p n) hp.le)
  change dist (mass (truncated m c)) (mass a) < _ at hm
  change r ^ (m + 3) / (1 - r) < _ at hz
  change dist _ (mass a) < _
  let b := (G n (p n)).real {w | count (range (m + 3)) w = k}
  let t := (G n (p n)).real {w | total w = k}
  change dist t (mass a) < ε
  have ab : dist t b ≤ r ^ (m + 3) / (1 - r) := diff
  have bc := dist_triangle b (mass (truncated m c)) (mass a)
  have ac := dist_triangle t b (mass a)
  change dist b (mass (truncated m c)) < _ at hn
  linarith

private lemma critical {c : ℝ} (hc : 1 ≤ c) : Tendsto (fun m ↦ truncated m c) atTop atTop := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 2)
  have h' := Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    (tendsto_atTop_add_const_right atTop (-(1 : ℝ) / 2)
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) h))
  have one : Tendsto (fun m ↦ truncated m 1) atTop atTop := by
    apply h'.congr
    intro m
    rw [trunc_formula]
    simp [Function.comp_apply]
    ring
  apply tendsto_atTop_mono _ one
  intro m
  unfold truncated intensity
  apply sum_le_sum
  intro l _
  split_ifs
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ zero_le_one hc _
  · rfl

/-- **Probability of a forest in the sparse random graph.** In the independent-edge graph
$G(n,p_n)$ with $np_n\to c$ finite, the probability of acyclicity tends to
$\sqrt{1-c}\exp(c/2+c^2/4)$ for $0\le c<1$ and to zero for $c\ge1$. In particular, the
critical limit is zero even though every fixed finite set of cycle lengths has positive
limiting probability of being absent.

Source: derived here from the cycle first moment in Frieze–Karoński,
[§2.1, p. 28](https://www.math.cmu.edu/~af1p/Book.pdf#page=38) and the overlap argument in
[§5.2, pp. 86–87](https://www.math.cmu.edu/~af1p/Book.pdf#page=96). -/
public theorem forest_law (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | (pairGraph w).IsAcyclic})
      atTop (𝓝 (if c < 1 then Real.sqrt (1 - c) * Real.exp (c / 2 + c ^ 2 / 4) else 0)) := by
  split_ifs with lt
  · have t := total_law p c h lt 0
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at t
    have eq : Real.exp (-(forestIntensity c)) =
        Real.sqrt (1 - c) * Real.exp (c / 2 + c ^ 2 / 4) := by
      rw [forestIntensity, show - ((-Real.log (1 - c) - c - c ^ 2 / 2) / 2) =
        Real.log (1 - c) / 2 + (c / 2 + c ^ 2 / 4) by ring, Real.exp_add]
      congr 1
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < 1 - c)]
      congr 1
      ring
    rw [eq] at t
    apply t.congr
    intro n
    congr 1
    ext w
    exact total_eq_zero w
  · have z := Real.tendsto_exp_neg_atTop_nhds_zero.comp (critical (le_of_not_gt lt))
    apply tendsto_order.mpr
    constructor
    · intro b hb
      exact .of_forall fun n ↦ hb.trans_le measureReal_nonneg
    · intro b hb
      obtain ⟨m, hm⟩ := (z.eventually (gt_mem_nhds hb)).exists
      have t := finite_law p c h (range (m + 3)) 0
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at t
      filter_upwards [t.eventually (gt_mem_nhds hm)] with n hn
      apply lt_of_le_of_lt _ hn
      apply measureReal_mono _ (measure_ne_top _ _)
      intro w hw
      change count (range (m + 3)) w = 0
      have e := (total_eq_zero w).mpr hw
      rw [count_split (m + 3)] at e
      omega

end MathlibExt.Combinatorics.SparseCycleLaw
