/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.Combinatorics.Graph.HoffmanCirculation
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Prescribed in- and outdegrees in loopless digraphs

Rows count outgoing arcs, columns count incoming arcs. The two degree labels at a vertex
move together. Opposite arcs can both be present; the diagonal is forbidden.

`fulkerson_chen_anstee` gives the two-part prefix inequalities. `labeled_criterion` applies
them without presorting the input. `solve_spec` verifies the actual arc set returned on
success and the degree obstruction returned on failure.
-/
namespace Digraph.DegreeRealization
open Finset MathlibExt.Combinatorics.Graph.ArcNetwork
variable {I J : Type*} [Fintype I] [Fintype J]

private def src (p : I × J) : J ⊕ I := Sum.inl p.2
private def dst (p : I × J) : J ⊕ I := Sum.inr p.1

-- Each matrix entry sends one flow from its column node to its row node. These are
-- transportation arcs, not the arcs of the digraph to be constructed.
private lemma node_row [DecidableEq I] [DecidableEq J] (g : I × J → ℝ) (i : I) :
    (incidenceMatrix src dst).mulVec g (.inr i) = ∑ j, g (i, j) := by
  rw [incidence_mulVec]; simp only [dst, Sum.inr.injEq, sum_filter, Fintype.sum_prod_type,
    src, reduceCtorEq, filter_false, sum_empty, sub_zero]
  rw [sum_comm]; simp

private lemma node_col [DecidableEq I] [DecidableEq J] (g : I × J → ℝ) (j : J) :
    (incidenceMatrix src dst).mulVec g (.inl j) = -(∑ i, g (i, j)) := by
  rw [incidence_mulVec]; simp [src, dst, sum_filter, Fintype.sum_prod_type]

private lemma weighted_cut [DecidableEq I] [DecidableEq J] (a : I → ℕ) (b : J → ℕ) (c : I → J → ℕ)
    (h : ∀ S : Finset I, ∑ i ∈ S, a i ≤ ∑ j, min (b j) (∑ i ∈ S, c i j))
    (X : Finset (J ⊕ I)) : ∑ v ∈ X, (Sum.elim (fun j => -(b j : ℤ)) (fun i => (a i : ℤ)) v) ≤
      ∑ e ∈ enteringArcs src dst X, (c e.1 e.2 : ℤ) := by
  classical
  let S := univ.filter fun i => (Sum.inr i : J ⊕ I) ∈ X
  let L := univ.filter fun j => (Sum.inl j : J ⊕ I) ∈ X
  have lhs : ∑ v ∈ X, (Sum.elim (fun j => -(b j : ℤ)) (fun i => (a i : ℤ)) v) =
      (∑ i ∈ S, a i : ℕ) - ((∑ j ∈ L, b j : ℕ) : ℤ) := by
    have eq : X = univ.filter (· ∈ X) := by ext; simp
    conv_lhs => rw [eq, sum_filter, Fintype.sum_sum_type]
    simp only [S, L, Nat.cast_sum, sum_filter, Sum.elim_inl, Sum.elim_inr]
    rw [sub_eq_add_neg, add_comm, ← sum_neg_distrib]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> split_ifs <;> simp
  have rhs : ∑ e ∈ enteringArcs src dst X, (c e.1 e.2 : ℤ) =
      ((∑ j ∈ Lᶜ, ∑ i ∈ S, c i j : ℕ) : ℤ) := by
    have eq : enteringArcs src dst X = S ×ˢ Lᶜ := by
      ext p; rw [enteringArcs, mem_filter, mem_product, mem_compl]; simp [src, dst, S, L, and_comm]
    rw [eq, sum_product, sum_comm]; simp
  have bound : ∑ i ∈ S, a i ≤ (∑ j ∈ L, b j) + ∑ j ∈ Lᶜ, ∑ i ∈ S, c i j := by
    apply (h S).trans; rw [← sum_add_sum_compl L]; apply Nat.add_le_add
    · exact sum_le_sum fun _ _ => min_le_left ..
    · exact sum_le_sum fun _ _ => min_le_right ..
  rw [lhs, rhs, sub_le_iff_le_add, add_comm]; exact_mod_cast bound

/-- **Integer matrices with prescribed margins and cell capacities.** A nonnegative
integer table with row sums `a`, column sums `b` and upper bounds `c` exists precisely
when the totals agree and every row subset fits the available column capacities.
The minimum is taken separately for each column, not after summing the bounds.

Source: D. R. Fulkerson, [*Zero-one matrices with zero trace* (1960), §1, p. 832, (2)](https://msp.org/pjm/1960/10-3/pjm-v10-n3-p09-s.pdf#page=3), for the zero-diagonal setting; [A. Berger, §1, pp. 1–2](https://arxiv.org/pdf/1112.1215v2#page=2). This capacity formulation is derived here from the bounded-flow theorem. -/
public theorem bounded_table_iff (a : I → ℕ) (b : J → ℕ) (c : I → J → ℕ) :
    (∃ x : I → J → ℕ, (∀ i j, x i j ≤ c i j) ∧ (∀ i, ∑ j, x i j = a i) ∧
      ∀ j, ∑ i, x i j = b j) ↔ (∑ i, a i) = ∑ j, b j ∧
      ∀ S : Finset I, ∑ i ∈ S, a i ≤ ∑ j, min (b j) (∑ i ∈ S, c i j) := by
  classical
  constructor
  · rintro ⟨x, box, rows, cols⟩
    refine ⟨by simp_rw [← rows, ← cols]; exact sum_comm, ?_⟩
    intro S; simp_rw [← rows]; rw [sum_comm]; apply sum_le_sum; intro j _
    exact le_min (cols j ▸ sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
      (sum_le_sum fun i _ => box i j)
  · rintro ⟨total, cuts⟩
    let d : J ⊕ I → ℤ := Sum.elim (fun j => -(b j : ℤ)) fun i => (a i : ℤ)
    let cZ (p : I × J) : ℤ := c p.1 p.2
    have balance : (∑ v, (d v : ℝ)) = 0 := by
      simp only [d, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Int.cast_neg,
        Int.cast_natCast,
        sum_neg_distrib, ← Nat.cast_sum]; rw [total]; ring
    have flow := (exists_boundedFlow_iff (src (I := I) (J := J)) dst (fun _ => ((0 : ℤ) : ℝ))
      (fun e => (cZ e : ℝ))
      (fun v => (d v : ℝ)) (fun e => by simp [cZ]) balance).mpr (by
        intro X; simp only [Int.cast_zero, sum_const_zero, sub_zero]
        have h : ∑ v ∈ X, d v ≤ ∑ e ∈ enteringArcs src dst X, cZ e := weighted_cut a b c cuts X
        exact_mod_cast h)
    obtain ⟨g, lo, hi, net⟩ := exists_int_boundedFlow src dst (fun _ => 0) cZ d
      (by simpa only [Int.cast_zero] using flow)
    have lower (p) : 0 ≤ g p := by
      have h : ((0 : ℤ) : ℝ) ≤ (g p : ℝ) := lo p; exact_mod_cast h
    have upper (p) : g p ≤ cZ p := by
      have h : (g p : ℝ) ≤ (cZ p : ℝ) := hi p; exact_mod_cast h
    let x (i : I) (j : J) := (g (i, j)).toNat
    have val (i : I) (j : J) : (x i j : ℝ) = (g (i, j) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (lower (i, j))
    refine ⟨x, fun i j => (Int.toNat_le_toNat (upper (i, j))), ?_, ?_⟩
    · intro i; have eq := congrFun net (.inr i); rw [node_row] at eq
      change (∑ j, (g (i, j) : ℝ)) = (a i : ℝ) at eq; simp_rw [← val] at eq; exact_mod_cast eq
    · intro j; have eq := congrFun net (.inl j); rw [node_col] at eq
      change -(∑ i, (g (i, j) : ℝ)) = ((-(b j : ℤ) : ℤ) : ℝ) at eq
      simp only [Int.cast_neg, Int.cast_natCast, neg_inj] at eq; simp_rw [← val] at eq
      exact_mod_cast eq

variable {V : Type*} [Fintype V]

/-- **A labeled realization of paired degrees.** On a finite vertex type, or more generally when
every vertex has finitely many in- and out-neighbours, vertex `i` has `a i` outgoing and `b i`
incoming arcs; `Nat.card` counts an infinite neighbour set as `0`. Diagonal arcs are excluded.
Adjacency is a relation, so duplicate arcs are impossible, while an arc in each direction between
two distinct vertices is permitted.

Source: Annabell Berger, [*A Note on the Characterization of Digraph Sequences*, §1, p. 1](https://arxiv.org/pdf/1112.1215v2#page=1). Our rows are outgoing; reversing all arcs exchanges the conventions. -/
@[expose] public def Realizes (G : Digraph V) (a b : V → ℕ) : Prop :=
  (∀ i, ¬G.Adj i i) ∧ (∀ i, Nat.card {j // G.Adj i j} = a i) ∧ ∀ j, Nat.card {i // G.Adj i j} = b j

private def cap [DecidableEq V] (i j : V) : ℕ := if i = j then 0 else 1

private lemma table_graph [DecidableEq V] (a b : V → ℕ) :
    (∃ G : Digraph V, Realizes G a b) ↔ ∃ x : V → V → ℕ, (∀ i j, x i j ≤ cap i j) ∧
      (∀ i, ∑ j, x i j = a i) ∧ ∀ j, ∑ i, x i j = b j := by
  classical
  constructor
  · rintro ⟨G, loop, row, col⟩
    refine ⟨fun i j => if G.Adj i j then 1 else 0, ?_, ?_, ?_⟩
    · intro i j; by_cases eq : i = j
      · subst j; simp [cap, loop]
      · simp only [cap, ite_eq_right eq]; split <;> decide
    · intro i
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter] using row i
    · intro j
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter] using col j
  · rintro ⟨x, box, row, col⟩
    let G : Digraph V := ⟨fun i j => x i j = 1⟩
    have same (i j) : (if x i j = 1 then 1 else 0) = x i j := by
      have h := box i j; unfold cap at h; split_ifs at * <;> omega
    refine ⟨G, ?_, ?_, ?_⟩
    · intro i; change x i i ≠ 1; have := box i i; simp [cap] at this; omega
    · intro i
      simpa only [G, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, same]
        using row i
    · intro j
      simpa only [G, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, same]
        using col j

/-- **Corrected capacity of a row subset.** With `S` as possible tails, vertex `j` can
receive at most `|S|` arcs if it lies outside `S`, and at most `|S|−1` if it lies inside.
Its prescribed indegree provides a second, independent upper bound.

Source: Berger, [§1, Theorem 1 and its necessity proof, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2), transposed from incoming to outgoing prefixes. -/
@[expose] public def capacity [DecidableEq V] (b : V → ℕ) (S : Finset V) :=
  ∑ j, min (b j) (if j ∈ S then S.card - 1 else S.card)

omit [Fintype V] in
private lemma col_cap [DecidableEq V] (S : Finset V) (j : V) :
    ∑ i ∈ S, cap i j = if j ∈ S then S.card - 1 else S.card := by
  have eq : S.filter (fun i => i ≠ j) = S.erase j := by ext; simp [and_comm]
  have count : ∑ i ∈ S, cap i j = (S.filter fun i => i ≠ j).card := by
    rw [card_filter]; apply sum_congr rfl; intro i _; simp [cap]
  rw [count, eq]; split_ifs with mem
  · exact card_erase_of_mem mem
  · rw [erase_eq_of_notMem mem]

/-- **Unsorted loopless digraph criterion.** On any finite vertex type a labeled
realization exists if and only if the total degrees agree and every vertex subset obeys
the corrected capacity inequality. No sorting or separate vertex bound is assumed.

Source: Fulkerson, [*Zero-one matrices with zero trace*, §1, p. 832, (2)](https://msp.org/pjm/1960/10-3/pjm-v10-n3-p09-s.pdf#page=3), for nonempty column subsets under row upper and column lower bounds. Transposition and equal totals give the exact row-subset form; the empty inequality is automatic. Berger, [§1, Theorem 1 and discussion, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2). The subset form is obtained here from unit cell capacities. -/
public theorem subset_criterion [DecidableEq V] (a b : V → ℕ) :
    (∃ G : Digraph V, Realizes G a b) ↔ (∑ i, a i) = ∑ j, b j ∧
      ∀ S : Finset V, ∑ i ∈ S, a i ≤ capacity b S := by
  rw [table_graph, bounded_table_iff]; simp only [col_cap, capacity]

variable {n : ℕ}

/-- **Initial segment of vertex labels.** The first `k` vertices retain their paired
in- and outdegrees; the two lists are never sorted independently.

Source: Berger, [Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2), initial segments in label order. -/
@[expose] public def initial (n k : ℕ) : Finset (Fin n) := univ.filter (fun i => i.val < k)

private lemma card_initial {k : ℕ} (hk : k ≤ n) : (initial n k).card = k := by
  let e : Fin k ↪ Fin n := Fin.castLEEmb hk
  have eq : (univ : Finset (Fin k)).map e = initial n k := by
    ext i; constructor
    · intro h; obtain ⟨j, _, rfl⟩ := mem_map.mp h; exact mem_filter.mpr ⟨mem_univ _, j.isLt⟩
    · intro h; refine mem_map.mpr ⟨⟨i.val, (mem_filter.mp h).2⟩, mem_univ _, rfl⟩
  rw [← eq, card_map, card_univ, Fintype.card_fin]

/-- **Normal order of degree pairs.** The outdegrees decrease weakly. Within each tie,
the indegrees decrease weakly too. In particular an outdegree reorder must transport the
indegree attached to the same vertex.

Source: Berger, [§1, pp. 1–2](https://arxiv.org/pdf/1112.1215v2#page=2), decreasing lexicographic order, with the arc convention reversed. -/
@[expose] public def Normal (a b : Fin n → ℕ) := ∀ i j, i < j →
  a j < a i ∨ (a i = a j ∧ b j ≤ b i)

private def penalty (k t : ℕ) : ℕ := if 0 < k ∧ k ≤ t then 1 else 0
private lemma pen_eq (k t : ℕ) : min t (k - 1) + penalty k t = min t k := by
  unfold penalty; split_ifs <;> omega

private lemma budget [DecidableEq V] (b : V → ℕ) (S : Finset V) :
    capacity b S + ∑ i ∈ S, penalty S.card (b i) = ∑ i, min (b i) S.card := by
  have eq : ∑ i ∈ S, penalty S.card (b i) = ∑ i, if i ∈ S then penalty S.card (b i) else 0 := by
    rw [← sum_filter]; congr; ext; simp
  rw [eq, capacity, ← sum_add_distrib]; apply sum_congr rfl; intro i _
  by_cases m : i ∈ S <;> simp [m, pen_eq]

private lemma ordered_weights {a b : Fin n → ℕ} (ord : Normal a b) (k : ℕ) :
    Antitone (fun i => a i + penalty k (b i)) := by
  intro i j le; rcases le.eq_or_lt with rfl | lt; · rfl
  have h := ord i j lt; dsimp only; unfold penalty; split_ifs <;> omega

-- Bound a subset by the equally large initial segment. Its missing prefix entries and
-- its extra entries come in equal numbers, and every missing entry is at least every extra.
private lemma largest (w : Fin n → ℕ) (anti : Antitone w) (S : Finset (Fin n)) :
    ∑ i ∈ S, w i ≤ ∑ i ∈ initial n S.card, w i := by
  classical
  let P := initial n S.card
  have psize : P.card = S.card := card_initial (by simpa using S.card_le_univ)
  have eq : (S \ P).card = (P \ S).card := card_sdiff_comm psize.symm
  have eqt : Fintype.card ↥(S \ P) = Fintype.card ↥(P \ S) := by
    simpa only [Fintype.card_coe] using eq
  let f := Fintype.equivOfCardEq eqt
  have term (x : ↥(S \ P)) : w x.val ≤ w (f x).val := by
    have hi := (mem_sdiff.mp x.prop).2; have hj := (mem_sdiff.mp (f x).prop).1
    simp only [P, initial, mem_filter, mem_univ, true_and] at *
    apply anti; exact Fin.le_iff_val_le_val.mpr (by omega)
  have extra : ∑ x ∈ S \ P, w x ≤ ∑ x ∈ P \ S, w x := by
    rw [← sum_attach (S \ P), ← sum_attach (P \ S)]
    change ∑ x : ↥(S \ P), w x.val ≤ ∑ y : ↥(P \ S), w y.val
    rw [← f.sum_comp (fun y => w y.val)]; exact sum_le_sum fun x _ => term x
  have ls := sum_sdiff (s₁ := S ∩ P) (s₂ := S) (f := w) inter_subset_left
  have rs := sum_sdiff (s₁ := P ∩ S) (s₂ := P) (f := w) inter_subset_left
  simp only [sdiff_inter_self_left] at ls rs; rw [inter_comm P S] at rs
  change _ ≤ ∑ i ∈ P, w i; omega

/-- **Fulkerson–Chen–Anstee loopless realization theorem.** In normal order the total
sum test and only `n` prefix inequalities suffice. For each prefix of size `k`, its own
columns have bound `min(bⱼ,k−1)`; the other columns have bound `min(bⱼ,k)`. A successful
test gives an actual loopless relation on the original vertex labels.

Source: Fulkerson, [*Zero-one matrices with zero trace*, §1, p. 832, (2)](https://msp.org/pjm/1960/10-3/pjm-v10-n3-p09-s.pdf#page=3), subset condition; Annabell Berger, [*A Note on the Characterization of Digraph Sequences*, Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2), in the arc-reversed convention. Berger assumes equal totals and omits isolated vertices; the formulation here includes them. -/
public theorem prefix_criterion {a b : Fin n → ℕ} (ord : Normal a b) :
    (∃ G : Digraph (Fin n), Realizes G a b) ↔ (∑ i, a i) = ∑ j, b j ∧
      ∀ k ≤ n, ∑ i ∈ initial n k, a i ≤ capacity b (initial n k) := by
  rw [subset_criterion]; apply and_congr_right; intro _; constructor
  · intro h k _; exact h _
  · intro h S; let k := S.card; let P := initial n k
    have le : k ≤ n := by simpa [k] using S.card_le_univ
    have size : P.card = k := card_initial le
    have small := h k le; change (∑ i ∈ P, a i) ≤ capacity b P at small
    have l := largest _ (ordered_weights ord k) S
    simp only [sum_add_distrib] at l
    have s := budget b S; have p := budget b P; rw [size] at p
    change capacity b S + ∑ i ∈ S, penalty k (b i) = ∑ i, min (b i) k at s
    change (∑ i ∈ S, a i) + ∑ i ∈ S, penalty k (b i) ≤
      (∑ i ∈ P, a i) + ∑ i ∈ P, penalty k (b i) at l
    omega

/-- **Original labels in normal degree order.** Sort a supplied list by inserting each
vertex before the first label it precedes in decreasing paired-degree order. Equal pairs
keep their original relative order. The list form is usable without constructing a graph.

Source: Berger, [§1, pp. 1–2](https://arxiv.org/pdf/1112.1215v2#page=2), order of degree pairs; this finite implementation is derived here. -/
@[expose] public def degreeLabels (a b : V → ℕ) (xs : List V) : List V :=
  xs.foldr (fun i ys =>
    let skip := fun j => decide (¬(a j < a i ∨ (a j = a i ∧ b j ≤ b i)))
    ys.takeWhile skip ++ i :: ys.dropWhile skip) []

omit [Fintype V] in
/-- **Agreement with insertion sorting of paired degrees.** The computed label list is
exactly Mathlib's insertion sort in the normal order, so it is a permutation of the input.

Source: Berger, [§1, pp. 1–2](https://arxiv.org/pdf/1112.1215v2#page=2); verification of the sorting step. -/
public theorem labels_sort (a b : V → ℕ) (xs : List V) :
    degreeLabels a b xs = xs.insertionSort (fun i j => a j < a i ∨ (a j = a i ∧ b j ≤ b i)) := by
  induction xs with
  | nil => simp [degreeLabels]
  | cons i xs ih => rw [List.insertionSort_cons_eq_take_drop, ← ih]; rfl

/-- **The permutation that keeps the two labels paired.** Sort the vertices by decreasing
outdegree and then by decreasing indegree. The output maps positions in the sorted list
back to their original labels, including in the presence of ties or isolated vertices.

Source: Berger, [§1, Theorem 1, pp. 1–2](https://arxiv.org/pdf/1112.1215v2#page=2), lexicographic ordering. -/
@[expose] public def ordering (a b : Fin n → ℕ) : Equiv.Perm (Fin n) := by
  let s := degreeLabels a b (List.finRange n)
  have perm : s.Perm (List.finRange n) := by
    rw [show s = _ from labels_sort a b _]; exact List.perm_insertionSort ..
  have length : s.length = n := by simpa using perm.length_eq
  have mem (i : Fin n) : i ∈ s := perm.mem_iff.mpr (List.mem_finRange i)
  have nodup : s.Nodup := perm.nodup_iff.mpr (List.nodup_finRange n)
  exact { toFun := fun i => s[i.val]'(length.symm ▸ i.isLt)
          invFun := fun i => ⟨s.idxOf i, (List.idxOf_lt_length_of_mem (mem i)).trans_eq length⟩
          left_inv := fun i => Fin.ext (nodup.idxOf_getElem _ _)
          right_inv := fun i => List.getElem_idxOf _ }

private lemma ordering_spec (a b : Fin n → ℕ) : Normal (a ∘ ordering a b) (b ∘ ordering a b) := by
  let cmp (i j : Fin n) := a j < a i ∨ (a j = a i ∧ b j ≤ b i)
  let : DecidableRel cmp := fun i j =>
    inferInstanceAs (Decidable (a j < a i ∨ (a j = a i ∧ b j ≤ b i)))
  let : Std.Total cmp := ⟨fun i j => by dsimp [cmp]; omega⟩
  let : IsTrans (Fin n) cmp := ⟨fun i j k h l => by dsimp [cmp] at *; omega⟩
  let s := degreeLabels a b (List.finRange n)
  have sorted : s.Pairwise cmp := by
    rw [show s = _ from labels_sort a b _]; exact List.pairwise_insertionSort cmp _
  have len : s.length = n := by simp [s, labels_sort]
  intro i j lt
  obtain h | ⟨h, l⟩ := sorted.rel_getElem_of_lt (len.symm ▸ i.isLt) (len.symm ▸ j.isLt) lt
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, l⟩

omit [Fintype V] in
private lemma reindex {W : Type*} {a b : V → ℕ} (e : W ≃ V) {G : Digraph V} (h : Realizes G a b) :
    Realizes (⟨fun i j => G.Adj (e i) (e j)⟩ : Digraph W) (a ∘ e) (b ∘ e) := by
  refine ⟨fun i => h.1 (e i), fun i => ?_, fun j => ?_⟩
  · exact (Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))).trans (h.2.1 (e i))
  · exact (Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))).trans (h.2.2 (e j))

omit [Fintype V] in
/-- **Simultaneous relabeling preserves feasibility.** Transport both degree sequences
along the same bijection. The inverse transports a reordered witness back to the original
vertex type; independently reordering sources and targets need not preserve feasibility.

Source: Berger, [§1, pp. 1–2](https://arxiv.org/pdf/1112.1215v2#page=1), the paired labeled-vertex specification; the equivariance is derived here. -/
public theorem relabel_iff {W : Type*} (a b : V → ℕ) (e : W ≃ V) :
    (∃ G : Digraph W, Realizes G (a ∘ e) (b ∘ e)) ↔ ∃ G : Digraph V, Realizes G a b := by
  constructor
  · rintro ⟨G, h⟩; exact ⟨_, by simpa [Function.comp_def] using reindex e.symm h⟩
  · rintro ⟨G, h⟩; exact ⟨_, reindex e h⟩

/-- **Largest pairs as original vertex labels.** The first `k` sorted positions are
mapped back to the input vertices. Thus a failed inequality names a subset of the graph
whose degree prescription was supplied, not a subset with anonymous sorted positions.

Source: Berger, [Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2), prefixes of paired degree labels. -/
@[expose] public def ranked (a b : Fin n → ℕ) (k : ℕ) :=
  (initial n k).map (ordering a b).toEmbedding

private lemma cap_map (b : Fin n → ℕ) (S : Finset (Fin n)) (e : Equiv.Perm (Fin n)) :
    capacity b (S.map e.toEmbedding) = capacity (b ∘ e) S := by
  unfold capacity; rw [← Equiv.sum_comp e]; simp only [card_map, Function.comp_apply, mem_map_equiv]
  simp

/-- **A prefix test for arbitrarily ordered input.** Sorting paired labels internally
makes the prefix characterization applicable even if the input does not satisfy normal
order. Each checked subset is still expressed on the original vertex type.

Source: Berger, [§1, Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2), normal ordering. -/
public theorem labeled_criterion (a b : Fin n → ℕ) :
    (∃ G : Digraph (Fin n), Realizes G a b) ↔ (∑ i, a i) = ∑ j, b j ∧
      ∀ k ≤ n, ∑ i ∈ ranked a b k, a i ≤ capacity b (ranked a b k) := by
  let e := ordering a b
  rw [← relabel_iff a b e, prefix_criterion (ordering_spec a b)]
  simp only [ranked, sum_map, cap_map]
  have h₁ := Equiv.sum_comp (ordering a b) a; have h₂ := Equiv.sum_comp (ordering a b) b
  simp only [Function.comp_apply] at *; rw [h₁, h₂]; rfl

/-- **Checkable reasons for a negative decision.** Report either unequal totals or a
violated row subset. The latter uses only original labels and can be verified without
trusting the sorting algorithm or looking for a graph.

Source: Berger, [§1, Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2), the degree inequalities; the diagnostic type is derived here. -/
public inductive Obstruction (V : Type*) where
  /-- **Unequal totals.** Every arc contributes one outgoing and one incoming incidence.

Source: Berger, [§1, p. 1](https://arxiv.org/pdf/1112.1215v2#page=1), equality of the degree sums. -/
  | totals
  /-- **An overfull row subset.** Its outgoing demand exceeds its corrected capacity.

Source: Berger, [Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2), necessary inequalities. -/
  | rows (vertices : Finset V)

/-- **Compare two obstruction certificates.** Row certificates agree precisely when they
name the same original vertex subset, independently of its enumeration.

Source: Berger, [Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2); finite equality for the certificate format is derived here. -/
public instance instDecidableEqObstruction [DecidableEq V] : DecidableEq (Obstruction V)
  | .totals, .totals => isTrue rfl
  | .rows _, .totals | .totals, .rows _ => isFalse (by intro h; cases h)
  | .rows S, .rows T => decidable_of_iff (S = T) ⟨congrArg Obstruction.rows, Obstruction.rows.inj⟩

/-- **Independent validation of an obstruction.** Recompute the violated inequality
directly. For a row certificate there is no requirement to check whether the supplied set
was a prefix: every subset condition is necessary.

Source: Berger, [§1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2); this validator is derived here. -/
@[expose] public def Refutes [DecidableEq V] (a b : V → ℕ) : Obstruction V → Prop
  | .totals => (∑ i, a i) ≠ ∑ j, b j
  | .rows S => capacity b S < ∑ i ∈ S, a i

/-- **Return an obstruction or accept the input.** Test the degree totals and then
inspect the sorted prefixes. A reported subset is transported back to the original input
labels. This test does not enumerate adjacency matrices or all subsets of vertices.

Source: Berger, [§1, Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2); this diagnostic implementation is derived here. -/
@[expose] public def diagnose (a b : Fin n → ℕ) : Option (Obstruction (Fin n)) :=
  if (∑ i, a i) ≠ ∑ j, b j then some .totals else
    ((List.range (n + 1)).find? fun k => decide
      (capacity b (ranked a b k) < ∑ i ∈ ranked a b k, a i)).map
      fun k => .rows (ranked a b k)

/-- **Correct decision on every labeled input.** The absence of an obstruction is
equivalent to existence of a loopless digraph, not just to passing an auxiliary test.

Source: Berger, [Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2); verification of the finite diagnostic. -/
public theorem diagnose_none (a b : Fin n → ℕ) :
    diagnose a b = none ↔ ∃ G : Digraph (Fin n), Realizes G a b := by
  rw [labeled_criterion]; unfold diagnose; split_ifs with h
  · simp [h]
  · simp only [Option.map_eq_none_iff, List.find?_eq_none, List.mem_range, decide_eq_true_eq,
      not_lt, Nat.lt_succ_iff]
    simp_all

/-- **Every returned obstruction is valid.** Rechecking the totals or the named vertex
subset independently confirms the precise reason for rejection.

Source: Berger, [Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2), necessity. -/
public theorem diagnose_some {a b : Fin n → ℕ} {o} (h : diagnose a b = some o) : Refutes a b o := by
  unfold diagnose at h; split at h
  · rename_i bad; cases h; exact bad
  · obtain ⟨k, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have yes := List.find?_some found
    change capacity b (ranked a b k) < ∑ i ∈ ranked a b k, a i
    exact of_decide_eq_true yes

/-- **Soundness of a separately supplied certificate.** A truthful total or subset
violation rules out every realization, regardless of how the certificate was found.

Source: Berger, [§1, Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2), necessity. -/
public theorem obstruction_impossible [DecidableEq V] {a b : V → ℕ} {o} (h : Refutes a b o) :
    ¬∃ G : Digraph V, Realizes G a b := by
  rw [subset_criterion]; intro ⟨total, cuts⟩; cases o with
  | totals => exact h total
  | rows S => exact (cuts S).not_gt h

section Construct
variable [DecidableEq V]

/-- **Unit capacity of an allowed cell.** A cell in the mask admits at most one arc;
all others have capacity zero.

Source: Berger, [§1, pp. 1–2](https://arxiv.org/pdf/1112.1215v2#page=2), zero-one matrices; the general mask is used here for constructing a realization. -/
@[expose] public def bit (M : Finset (V × V)) (i j : V) : ℕ := if (i, j) ∈ M then 1 else 0

private def supported (a b : V → ℕ) (M : Finset (V × V)) :=
  ∃ x : V → V → ℕ, (∀ i j, x i j ≤ bit M i j) ∧ (∀ i, ∑ j, x i j = a i) ∧ ∀ j, ∑ i, x i j = b j

/-- **Test feasibility on a restricted arc mask.** Check all subsets against the supply
of the still-allowed entries. Unlike the unrestricted prefix test, this test may be used
after arbitrary off-diagonal cells have been deleted. The mask itself need not exclude loops.

Source: Berger, [§1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2), the prescribed-degree setting; the arbitrary-mask test follows here from bounded flow. -/
@[expose] public def fits (a b : V → ℕ) (M : Finset (V × V)) : Bool :=
  decide ((∑ i, a i) = ∑ j, b j ∧
    ∀ S : Finset V, (∑ i ∈ S, a i) ≤ ∑ j, min (b j) (∑ i ∈ S, bit M i j))

private lemma fits_spec (a b : V → ℕ) (M : Finset (V × V)) :
    fits a b M = true ↔ supported a b M := by
  rw [fits, decide_eq_true_eq]; exact (bounded_table_iff a b _).symm

private lemma supported_mono {a b : V → ℕ} {M N : Finset (V × V)} (sub : M ⊆ N)
    (yes : supported a b M) : supported a b N := by
  obtain ⟨x, box, r, c⟩ := yes; refine ⟨x, fun i j => (box i j).trans ?_, r, c⟩
  unfold bit; split_ifs with hm hn <;> first | omega | exact (hn (sub hm)).elim

/-- **Prune a feasible mask in a supplied order.** Delete the current ordered pair if
and only if a realization still fits. The order can affect which labeled witness survives.

Source: Berger, [§1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2), for the realization problem; this construction is derived here. -/
@[expose] public def thin (a b : V → ℕ) (M : Finset (V × V)) : List (V × V) → Finset (V × V)
  | [] => M
  | p :: ps => thin a b (if fits a b (M.erase p) then M.erase p else M) ps
private lemma thin_subset (a b : V → ℕ) (M : Finset (V × V)) (ps : List (V × V)) :
    thin a b M ps ⊆ M := by
  induction ps generalizing M with
  | nil => rfl
  | cons p ps ih => rw [thin]; split_ifs <;>
      first | exact (ih _).trans (erase_subset ..) | exact ih _
private lemma thin_fits {a b : V → ℕ} {M : Finset (V × V)} (yes : supported a b M)
    (ps : List (V × V)) :
    supported a b (thin a b M ps) := by
  induction ps generalizing M with
  | nil => exact yes
  | cons p ps ih => rw [thin]; apply ih; split_ifs with h; · exact (fits_spec ..).mp h
                    exact yes
private lemma indispensable (a b : V → ℕ) (M : Finset (V × V)) (ps : List (V × V)) (p : V × V)
    (m : p ∈ ps) (kept : p ∈ thin a b M ps) : ¬supported a b ((thin a b M ps).erase p) := by
  induction ps generalizing M with
  | nil => contradiction
  | cons q ps ih =>
    rw [thin] at kept ⊢; rcases List.mem_cons.mp m with rfl | tail
    · split_ifs at * with ok
      · exact (notMem_erase _ _ (thin_subset a b _ ps kept)).elim
      · intro yes
        have sub := erase_subset_erase p (thin_subset a b M ps)
        exact ok ((fits_spec ..).mpr (supported_mono sub yes))
    · exact ih _ tail kept

private lemma table_forced {a b : V → ℕ} {M : Finset (V × V)} {x : V → V → ℕ}
    (box : ∀ i j, x i j ≤ bit M i j) (rows : ∀ i, ∑ j, x i j = a i) (cols : ∀ j, ∑ i, x i j = b j)
    (needed : ∀ p ∈ M, ¬supported a b (M.erase p)) : ∀ i j, x i j = bit M i j := by
  intro i j; have le := box i j; by_cases mem : (i, j) ∈ M
  · simp only [bit, ite_eq_left mem] at le ⊢; by_contra ne; have zero : x i j = 0 := by omega
    apply needed _ mem; refine ⟨x, ?_, rows, cols⟩; intro u v; by_cases eq : (u, v) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq; simp [zero]
    · simpa [bit, eq] using box u v
  · simp only [bit, ite_eq_right mem] at le ⊢; omega

/-- **Construct an adjacency mask on the original labels.** Start with every off-diagonal
cell and inspect ordered pairs in label order. Remove a cell when the residual capacity
criterion still permits the requested margins. For feasible input the result realizes the
degrees; for infeasible input no deletion is possible and the full off-diagonal mask remains.
Use `solve` when a rejection certificate is needed.

Source: Berger, [§1, pp. 1–2](https://arxiv.org/pdf/1112.1215v2#page=2), for the realization problem. This deletion construction and its verification are derived here. -/
@[expose] public def construct (a b : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  thin a b (univ.filter fun p => p.1 ≠ p.2)
    ((List.finRange n).flatMap fun i => (List.finRange n).map (Prod.mk i))

/-- **Interpret a returned mask as a digraph.** The ordered pair records an arc from
its first coordinate to its second, so an antiparallel pair corresponds to two cells.

Source: Berger, [§1, p. 1](https://arxiv.org/pdf/1112.1215v2#page=1), the adjacency-matrix interpretation. -/
@[expose] public def graphOf (M : Finset (V × V)) := Digraph.mk' (fun i j => decide ((i, j) ∈ M))

/-- **A positive prefix decision supplies a labeled witness.** The verified construction
returns a graph with the exact outdegrees, indegrees and a zero diagonal. When a deletion
fails its cell is forced in every remaining realization, which is why the final mask itself
has the prescribed margins.

Source: Berger, [Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2); correctness of this witness algorithm is derived here. -/
public theorem construct_spec {a b : Fin n → ℕ} (ok : diagnose a b = none) :
    Realizes (graphOf (construct a b)) a b := by
  let M := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2
  let ps := (List.finRange n).flatMap fun i => (List.finRange n).map (Prod.mk i)
  have full (p : Fin n × Fin n) : p ∈ ps := by obtain ⟨i, j⟩ := p; simp [ps]
  have eq (i j : Fin n) : bit M i j = cap i j := by by_cases h : i = j <;> simp [M, bit, cap, h]
  obtain ⟨x, box, r, c⟩ := (table_graph ..).mp ((diagnose_none ..).mp ok)
  have feas : supported a b M := ⟨x, fun i j => (eq i j).symm ▸ box i j, r, c⟩
  obtain ⟨y, ybox, yr, yc⟩ := thin_fits feas ps
  have force := table_forced ybox yr yc (fun p m => indispensable a b M ps p (full p) m)
  have inc := thin_subset a b M ps
  refine ⟨fun i edge => ?_, fun i => ?_, fun j => ?_⟩
  · have m : (i, i) ∈ thin a b M ps := of_decide_eq_true edge
    exact (mem_filter.mp (inc m)).2 rfl
  · change Nat.card {j // decide ((i, j) ∈ thin a b M ps) = true} = _
    simpa only [force, bit, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter, decide_eq_true_eq] using yr i
  · change Nat.card {i // decide ((i, j) ∈ thin a b M ps) = true} = _
    simpa only [force, bit, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter, decide_eq_true_eq] using yc j

end Construct

/-- **The corrected prefix sum in two parts.** The diagonal costs one potential incoming
arc exactly in the first `k` columns, and nowhere else. A column contributes the smaller
of its demand and its available number of entries.

Source: Annabell Berger, [Theorem 1, formula (*), p. 2](https://arxiv.org/pdf/1112.1215v2#page=2). -/
public theorem capacity_prefix (b : Fin n → ℕ) {k : ℕ} (hk : k ≤ n) :
    capacity b (initial n k) = (∑ i ∈ initial n k, min (b i) (k - 1)) +
      ∑ i ∈ (initial n k)ᶜ, min (b i) k := by
  unfold capacity; rw [card_initial hk, ← sum_add_sum_compl (initial n k)]; congr 1
  · apply sum_congr rfl; intro i h; rw [ite_eq_left h]
  · apply sum_congr rfl; intro i h; rw [ite_eq_right (mem_compl.mp h)]

/-- **The Fulkerson–Chen–Anstee inequalities in degree coordinates.** For a list in
normal order, equality of the totals and the corrected two-part inequality at each
positive prefix are necessary and sufficient. The empty vertex set is included.

Source: D. R. Fulkerson, [*Zero-one matrices with zero trace*, §1, p. 832, (2)](https://msp.org/pjm/1960/10-3/pjm-v10-n3-p09-s.pdf#page=3), the subset condition; A. Berger, [Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2), the lexicographically ordered condition with the arcs reversed. Equal totals are explicit here; allowing isolated vertices and the empty input is derived here. -/
public theorem fulkerson_chen_anstee {a b : Fin n → ℕ} (ord : Normal a b) :
    (∃ G : Digraph (Fin n), Realizes G a b) ↔ (∑ i, a i) = ∑ j, b j ∧
      ∀ k, 0 < k → k ≤ n → (∑ i ∈ initial n k, a i) ≤
        (∑ i ∈ initial n k, min (b i) (k - 1)) + ∑ i ∈ (initial n k)ᶜ, min (b i) k := by
  rw [prefix_criterion ord]; apply and_congr_right; intro _; constructor
  · intro cuts k _ hk; simpa only [capacity_prefix b hk] using cuts k hk
  · intro cuts k hk; cases k with
    | zero => simp [initial]
    | succ k => rw [capacity_prefix b hk]; exact cuts _ (Nat.succ_pos _) hk

/-- **Restricted-cell feasibility certificate.** The mask test is equivalent to the
existence of an integer zero-one table on the allowed cells with exactly the given
margins. An off-diagonal mask is not required for this auxiliary table problem.

Source: Fulkerson, [§1, p. 832](https://msp.org/pjm/1960/10-3/pjm-v10-n3-p09-s.pdf#page=3), the supply-demand and unit-capacity argument; the mask statement is derived here. -/
public theorem fits_iff [DecidableEq V] (a b : V → ℕ) (M : Finset (V × V)) :
    fits a b M = true ↔ ∃ x : V → V → ℕ, (∀ i j, x i j ≤ bit M i j) ∧
      (∀ i, ∑ j, x i j = a i) ∧ ∀ j, ∑ i, x i j = b j := fits_spec a b M

/-- **Pruning preserves feasibility.** Even a partial scan of the cells leaves a
submask admitting a realization if and only if the original mask admitted one.

Source: Fulkerson, [§1, p. 832](https://msp.org/pjm/1960/10-3/pjm-v10-n3-p09-s.pdf#page=3); the pruning invariant is derived here. -/
public theorem thin_spec [DecidableEq V] (a b : V → ℕ) (M : Finset (V × V)) (ps : List (V × V)) :
    thin a b M ps ⊆ M ∧ (fits a b (thin a b M ps) = true ↔ fits a b M = true) := by
  simp only [fits_spec]
  exact ⟨thin_subset .., supported_mono (thin_subset ..), fun h => thin_fits h ps⟩

/-- **Return an actual arc set or a verifiable rejection.** On success the result is a
mask on the original vertex labels. On failure it carries the unequal-total or row-subset
certificate, without invoking the positive witness routine.

Source: Berger, [Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2), for the decision criterion; the witness-or-obstruction interface is derived here. -/
@[expose] public def solve (a b : Fin n → ℕ) :
    Except (Obstruction (Fin n)) (Finset (Fin n × Fin n)) :=
  match diagnose a b with
  | some o => .error o
  | none => .ok (construct a b)

/-- **Both outcomes are certified.** A returned arc set gives a loopless digraph with
the prescribed degrees; a returned obstruction independently refutes the specification.

Source: Berger, [Theorem 1, p. 2](https://arxiv.org/pdf/1112.1215v2#page=2); this two-sided verification is derived here. -/
public theorem solve_spec (a b : Fin n → ℕ) :
    match solve a b with
    | .error o => Refutes a b o
    | .ok M => Realizes (graphOf M) a b := by
  unfold solve; cases eq : diagnose a b with
  | none => exact construct_spec eq
  | some _ => exact diagnose_some eq

end Digraph.DegreeRealization
