/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort

/-!
# Interval graph completion on line graphs belongs to NP

The vertex count is binary, so listing even one bit for each isolated vertex could cost too
much. Instead we record a root edge and an interval only for each input edge endpoint. The
verifier checks pairwise consistency and charges new intersections to a list of at most `K`
pairs. It uses the graph coloring verifier with `n` colors to validate the input edge list.

There are two extensions to check. In the soundness direction we give each unlisted vertex a
fresh disjoint root edge and a fresh point interval. In the other direction we rank the root
and interval endpoints separately, preserving ties, then restrict to the input support. This
bounds each label by `2 * n` even if the original root graph has many isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open IntervalGraphCompletion (IntervalGraphCompletionInstance Graph IsIntervalGraph
  IntervalGraphCompletionFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- Two natural numbers, in particular the labels of two vertices. -/
public abbrev Pair := ℕ × ℕ

/-- Vertex label, root edge, and closed interval endpoints. -/
private abbrev Row := ℕ × Pair × Pair

/-- Graph coloring witness for input validation, allowed fill edges, and vertex rows. -/
private abbrev Cert := List Pair × List Pair × List Row

private def shares (a b : Pair) : Prop :=
  a.1 = b.1 ∨ a.1 = b.2 ∨ a.2 = b.1 ∨ a.2 = b.2

/-- The left endpoint of each pair is at most the right endpoint of the other. -/
@[expose] public def meets (a b : ℕ × ℕ) : Prop := a.1 ≤ b.2 ∧ b.1 ≤ a.2

private theorem shared_vertex {α : Type} (a b c d : α) :
    (∃ t, t ∈ s(a, b) ∧ t ∈ s(c, d)) ↔ a = c ∨ a = d ∨ b = c ∨ b = d := by
  simp only [Sym2.mem_iff, or_and_right, exists_or, exists_eq_left]
  tauto

/-- A family of distinct non-loop edges with the given intersection pattern gives a root. -/
private theorem root_of_pairs {n : ℕ} {G : SimpleGraph (Fin n)} (p : Fin n → Pair)
    (hne : ∀ v, (p v).1 ≠ (p v).2)
    (hd : ∀ u v, u ≠ v → s((p u).1, (p u).2) ≠ s((p v).1, (p v).2))
    (ha : ∀ u v, u ≠ v → (G.Adj u v ↔ shares (p u) (p v))) :
    MetaMathlibExt.SimpleGraph.IsLineGraph G := by
  let k := Finset.univ.sup (fun v => max (p v).1 (p v).2) + 1
  have hb (v : Fin n) : max (p v).1 (p v).2 < k :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun w => max (p w).1 (p w).2) (Finset.mem_univ v))
  let a (v : Fin n) : Fin k := ⟨(p v).1, (max_lt_iff.mp (hb v)).1⟩
  let b (v : Fin n) : Fin k := ⟨(p v).2, (max_lt_iff.mp (hb v)).2⟩
  let e (v : Fin n) := s(a v, b v)
  let R := SimpleGraph.fromEdgeSet (Set.range e)
  have he (v : Fin n) : e v ∈ R.edgeSet := by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨v, rfl⟩, fun h => hne v (congrArg Fin.val h)⟩
  let f : Fin n → R.edgeSet := fun v => ⟨e v, he v⟩
  have hi : Function.Injective f := by
    intro u v h
    by_contra huv
    exact hd u v huv (congrArg (Sym2.map Fin.val) (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    rintro ⟨z, hz⟩
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hz
    obtain ⟨v, rfl⟩ := hz.1
    exact ⟨v, rfl⟩
  refine ⟨k, R, ⟨⟨Equiv.ofBijective f ⟨hi, hs⟩, ?_⟩⟩⟩
  intro u v
  change R.lineGraph.Adj (f u) (f v) ↔ G.Adj u v
  rw [SimpleGraph.lineGraph_adj_iff_exists, hi.ne_iff]
  by_cases huv : u = v
  · simp [huv]
  rw [and_iff_right huv, ha u v huv]
  change (∃ t, t ∈ s(a u, b u) ∧ t ∈ s(a v, b v)) ↔ _
  simp only [shared_vertex, Fin.ext_iff, a, b, shares]

/-- Two nonempty closed real intervals intersect exactly when each left endpoint is at most
the other right endpoint. -/
public theorem intersects {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ a ≤ d ∧ c ≤ b := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, le_inf_iff, sup_le_iff, sup_le_iff]
  simp [hab, hcd, and_comm]

/-- Rank the two families together, so comparisons across the families are preserved. -/
private theorem ranks {α : Type} [LinearOrder α] {n : ℕ} (a b : Fin n → α) :
    ∃ r : α → ℕ, (∀ v, r (a v) < 2 * n ∧ r (b v) < 2 * n) ∧
      ∀ u v, ∀ x ∈ [a u, b u], ∀ y ∈ [a v, b v], (r x ≤ r y ↔ x ≤ y) := by
  let S := Finset.univ.image a ∪ Finset.univ.image b
  have hc : S.card ≤ 2 * n := by
    apply (Finset.card_union_le _ _).trans
    simpa [two_mul] using Nat.add_le_add (Finset.card_image_le (f := a) (s := Finset.univ))
      (Finset.card_image_le (f := b) (s := Finset.univ))
  let f := (S.orderIsoOfFin rfl).symm
  let r (x : α) := if hx : x ∈ S then (f ⟨x, hx⟩).val else 0
  have hm (u : Fin n) (x : α) (hx : x ∈ [a u, b u]) : x ∈ S := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [S]
  have hlt (x : α) (hx : x ∈ S) : r x < 2 * n := by
    simpa only [r, dite_eq_left hx] using (f ⟨x, hx⟩).isLt.trans_le hc
  refine ⟨r, fun v => ⟨hlt _ (hm v _ (by simp)), hlt _ (hm v _ (by simp))⟩, ?_⟩
  intro u v x hx y hy
  simp only [r, dite_eq_left (hm u x hx), dite_eq_left (hm v y hy), ← Fin.le_def, f.le_iff_le]
  rfl

/-- Number the root vertices that occur, without identifying different edges. -/
private theorem root_labels {n : ℕ} {G : SimpleGraph (Fin n)}
    (hg : MetaMathlibExt.SimpleGraph.IsLineGraph G) :
    ∃ p : Fin n → Pair, (∀ v, (p v).1 < 2 * n ∧ (p v).2 < 2 * n ∧ (p v).1 ≠ (p v).2) ∧
      ∀ u v, u ≠ v → s((p u).1, (p u).2) ≠ s((p v).1, (p v).2) ∧
        (G.Adj u v ↔ shares (p u) (p v)) := by
  obtain ⟨k, R, ⟨f⟩⟩ := hg
  let a (v : Fin n) := (f v).val.out.1
  let b (v : Fin n) := (f v).val.out.2
  have he (v : Fin n) : s(a v, b v) = (f v).val := Sym2.mk_fst_out_snd_out _
  obtain ⟨r, hb, hr⟩ := ranks a b
  have eq (u v : Fin n) (x y : Fin k) (hx : x ∈ [a u, b u]) (hy : y ∈ [a v, b v]) :
      r x = r y ↔ x = y := by
    rw [le_antisymm_iff, hr u v x hx y hy, hr v u y hy x hx, le_antisymm_iff]
  have ha (v : Fin n) : a v ∈ [a v, b v] := by simp
  have hd (v : Fin n) : b v ∈ [a v, b v] := by simp
  refine ⟨fun v => (r (a v), r (b v)), fun v => ⟨(hb v).1, (hb v).2, ?_⟩, ?_⟩
  · have h : R.Adj (a v) (b v) := (R.mem_edgeSet).mp (he v ▸ (f v).property)
    exact fun e => h.ne ((eq v v _ _ (ha v) (hd v)).mp e)
  intro u v huv
  have hn : s(a u, b u) ≠ s(a v, b v) := by
    rw [he, he]
    exact fun h => huv (f.injective (Subtype.ext h))
  rw [← f.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists, and_iff_right (f.injective.ne huv),
    ← he, ← he, shared_vertex]
  simp only [ne_eq, Sym2.eq_iff, shares, eq u v _ _ (ha u) (ha v), eq u v _ _ (ha u) (hd v),
    eq u v _ _ (hd u) (ha v), eq u v _ _ (hd u) (hd v), iff_self, and_true]
  exact fun h => hn (Sym2.eq_iff.mpr h)

/-- An interval graph on `Fin n` has nonempty closed intervals with natural endpoints below
`2 * n` such that distinct vertices are adjacent exactly when their intervals meet. -/
public theorem interval_labels {n : ℕ} {H : SimpleGraph (Fin n)} (hh : IsIntervalGraph H) :
    ∃ t : Fin n → ℕ × ℕ, (∀ v, (t v).1 < 2 * n ∧ (t v).2 < 2 * n ∧ (t v).1 ≤ (t v).2) ∧
      ∀ u v, u ≠ v → (H.Adj u v ↔ meets (t u) (t v)) := by
  obtain ⟨l, d, hl, ha⟩ := hh
  obtain ⟨r, hb, hr⟩ := ranks l d
  have h (u v : Fin n) : r (l u) ≤ r (d v) ↔ l u ≤ d v := hr u v _ (by simp) _ (by simp)
  exact ⟨fun v => (r (l v), r (d v)), fun v => ⟨(hb v).1, (hb v).2, (h v v).mpr (hl v)⟩,
    fun u v huv => (ha u v huv).trans ((intersects (hl u) (hl v)).trans
      (and_congr (h u v).symm (h v u).symm))⟩

/-! ### The decoded check -/

private def oriented (u v : ℕ) (p : Pair) : Bool :=
  decide (u = p.1) && decide (v = p.2) || decide (v = p.1) && decide (u = p.2)

/-- The list contains the given pair in at least one orientation. -/
@[expose] public def listed (E : List Pair) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

private theorem any_oriented (E : List Pair) (u v : ℕ) :
    E.any (oriented u v) = true ↔ listed E u v := by
  simp only [List.any_eq_true, oriented, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    listed, ← Prod.mk.injEq, Prod.mk.eta]
  grind

private def good (x : Row) : Bool :=
  !decide (x.2.1.1 = x.2.1.2) && !decide (x.2.2.2 < x.2.2.1)

/-- For distinct vertices, require different root edges, verify input adjacency exactly,
and check that interval intersections cover input edges and create only budgeted edges. -/
private def test (x y : Row) (edge fill : Bool) : Bool :=
  let a := x.2.1
  let b := y.2.1
  let ac := decide (a.1 = b.1)
  let ad := decide (a.1 = b.2)
  let bc := decide (a.2 = b.1)
  let bd := decide (a.2 = b.2)
  let overlap := !decide (x.2.2.2 < y.2.2.1) && !decide (y.2.2.2 < x.2.2.1)
  decide (x.1 = y.1) ||
    (!(ac && bd || ad && bc) && (edge == (ac || ad || bc || bd)) &&
      (!edge || overlap) && (!overlap || edge || fill))

private def check (n K : ℕ) (E C F : List Pair) (L : List Row) : Bool :=
  GraphColoring.Verification.ok n n E C && !decide (K = 0) && !decide (K < F.length) &&
    E.all (fun e => L.any (fun x => decide (e.1 = x.1)) && L.any (fun x => decide (e.2 = x.1))) &&
    L.all fun x => good x && L.all fun y =>
      test x y (E.any (oriented x.1 y.1)) (F.any (oriented x.1 y.1))

private def validPair (a b : Pair × Pair) (edge fill : Prop) : Prop :=
  s(a.1.1, a.1.2) ≠ s(b.1.1, b.1.2) ∧ (edge ↔ shares a.1 b.1) ∧
    (edge → meets a.2 b.2) ∧ (meets a.2 b.2 → edge ∨ fill)

private theorem test_iff (x y : Row) (E F : List Pair) :
    test x y (E.any (oriented x.1 y.1)) (F.any (oriented x.1 y.1)) = true ↔
      (x.1 ≠ y.1 → validPair x.2 y.2 (listed E x.1 y.1) (listed F x.1 y.1)) := by
  simp only [test, validPair, meets, shares, Sym2.eq_iff, ne_eq, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq,
    decide_eq_true_eq, any_oriented, not_lt]
  have he := any_oriented E x.1 y.1
  grind

private theorem check_iff (n K : ℕ) (E C F : List Pair) (L : List Row) :
    check n K E C F L = true ↔
      GraphColoring.Verification.ok n n E C = true ∧ 0 < K ∧ F.length ≤ K ∧
      (∀ e ∈ E, (∃ x ∈ L, e.1 = x.1) ∧ ∃ y ∈ L, e.2 = y.1) ∧
      ∀ x ∈ L, (x.2.1.1 ≠ x.2.1.2 ∧ x.2.2.1 ≤ x.2.2.2) ∧
      ∀ y ∈ L, x.1 ≠ y.1 → validPair x.2 y.2 (listed E x.1 y.1) (listed F x.1 y.1) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.pos_iff_ne_zero, not_lt, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    good, test_iff, and_assoc, ne_eq]

/-! ### Soundness -/

/-- Choosing a single row per listed vertex is enough, even if a certificate repeats keys. -/
private theorem extend_rows {n : ℕ} {E F : List Pair} {L : List Row}
    (hc : ∀ e ∈ E, (∃ x ∈ L, e.1 = x.1) ∧ ∃ y ∈ L, e.2 = y.1)
    (hl : ∀ x ∈ L, (x.2.1.1 ≠ x.2.1.2 ∧ x.2.2.1 ≤ x.2.2.2) ∧
      ∀ y ∈ L, x.1 ≠ y.1 → validPair x.2 y.2 (listed E x.1 y.1) (listed F x.1 y.1)) :
    ∃ f : Fin n → Pair × Pair, (∀ v, (f v).1.1 ≠ (f v).1.2 ∧ (f v).2.1 ≤ (f v).2.2) ∧
      ∀ u v, u ≠ v → validPair (f u) (f v) (listed E u v) (listed F u v) := by
  classical
  let D (v : Fin n) := ∃ z : Pair × Pair, (v.val, z) ∈ L
  let ht (x : Row) := x.2.1.1 + x.2.1.2 + x.2.2.1 + x.2.2.2
  let m := L.toFinset.sup ht
  let a (v : Fin n) := m + 2 * v.val + 1
  let f (v : Fin n) := if h : D v then h.choose else ((a v, a v + 1), (a v, a v))
  have row (v : Fin n) (h : D v) : (v.val, f v) ∈ L := by
    simpa only [f, dite_eq_left h] using h.choose_spec
  have small (v : Fin n) (h : D v) :
      (f v).1.1 + (f v).1.2 + (f v).2.1 + (f v).2.2 ≤ m :=
    Finset.le_sup (f := ht) (List.mem_toFinset.mpr (row v h))
  have active (u v : Fin n) (h : listed E u v) : D u ∧ D v := by
    have aux (i j : Fin n) (hij : (i.val, j.val) ∈ E) : D i ∧ D j := by
      obtain ⟨⟨x, hx, hi⟩, y, hy, hj⟩ := hc _ hij
      exact ⟨⟨x.2, by rw [show i.val = x.1 from hi]; exact hx⟩,
        ⟨y.2, by rw [show j.val = y.1 from hj]; exact hy⟩⟩
    exact h.elim (aux u v) fun hv => (aux v u hv).symm
  refine ⟨f, fun v => ?_, fun u v huv => ?_⟩
  · by_cases hv : D v
    · exact (hl _ (row v hv)).1
    simp [f, hv]
  · have hn := Fin.val_ne_of_ne huv
    by_cases hu : D u <;> by_cases hv : D v
    · exact (hl _ (row u hu)).2 _ (row v hv) hn
    · have hs := small u hu
      have he : ¬listed E u v := fun h => hv (active u v h).2
      have hfv : f v = ((a v, a v + 1), (a v, a v)) := by simp [f, hv]
      simp [validPair, he, hfv, shares, meets, ne_eq, Prod.ext_iff, a]
      omega
    · have hs := small v hv
      have he : ¬listed E u v := fun h => hu (active u v h).1
      have hfu : f u = ((a u, a u + 1), (a u, a u)) := by simp [f, hu]
      simp [validPair, he, hfu, shares, meets, ne_eq, Prod.ext_iff, a]
      omega
    · have he : ¬listed E u v := fun h => hu (active u v h).1
      simp [validPair, he, f, hu, hv, shares, meets, ne_eq, a]
      omega

/-- If the list covers every edge of `H` outside `G` in some orientation, the number of such
edges is at most the list length. -/
public theorem fill_bound {n : ℕ} {G H : SimpleGraph (Fin n)} {F : List Pair}
    (hf : ∀ u v, H.Adj u v → ¬G.Adj u v → listed F u v) :
    (H.edgeSet \ G.edgeSet).ncard ≤ F.length := by
  let T := F.toFinset.image (fun p => s(p.1, p.2))
  have ht : (T : Set (Sym2 ℕ)).ncard ≤ F.length := by
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (List.toFinset_card_le F)
  refine le_trans (Set.ncard_le_ncard_of_injOn (Sym2.map Fin.val) ?_
    (Sym2.map.injective Fin.val_injective).injOn) ht
  intro z
  induction z using Sym2.inductionOn with
  | _ u v =>
    intro hz
    apply Finset.mem_image.mpr
    rcases hf u v hz.1 hz.2 with h | h
    · exact ⟨_, List.mem_toFinset.mpr h, rfl⟩
    · exact ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩

private theorem sound {n K : ℕ} {E C F : List Pair} {L : List Row}
    (h : check n K E C F L = true) : WellFormed (n, E, K) ∧
      IntervalGraphCompletionFeasible (n, E, K) := by
  obtain ⟨hg, hk, hlen, hc, hl⟩ := (check_iff ..).mp h
  obtain ⟨f, hf, hp⟩ := extend_rows (n := n) hc hl
  let G := Cslib.Complexity.Karp.edgeGraph n E
  have adj (u v : Fin n) (hne : u ≠ v) : G.Adj u v ↔ listed E u v :=
    (SimpleGraph.fromRel_adj _ u v).trans (and_iff_right hne)
  let H : SimpleGraph (Fin n) := {
    Adj := fun u v => u ≠ v ∧ meets (f u).2 (f v).2
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩ }
  refine ⟨⟨⟨(GraphColoring.Verification.sound hg).1, hk⟩, ?_⟩, H, ?_, ?_, ?_⟩
  · exact root_of_pairs (fun v => (f v).1) (fun v => (hf v).1)
      (fun u v huv => (hp u v huv).1) (fun u v huv => (adj u v huv).trans (hp u v huv).2.1)
  · intro u v huv
    exact ⟨huv.ne, (hp u v huv.ne).2.2.1 ((adj u v huv.ne).mp huv)⟩
  · refine le_trans (fill_bound (F := F) ?_) hlen
    intro u v huv hne
    exact ((hp u v huv.ne).2.2.2 huv.2).resolve_left (fun h' => hne ((adj u v huv.ne).mpr h'))
  · have ht (v : Fin n) : ((f v).2.1 : ℝ) ≤ (f v).2.2 := Nat.cast_le.mpr (hf v).2
    refine ⟨fun v => (f v).2.1, fun v => (f v).2.2, ht, fun u v huv => ?_⟩
    rw [intersects (ht u) (ht v), Nat.cast_le, Nat.cast_le]
    exact and_iff_right huv

/-! ### Completeness and certificate length -/

/-- The endpoints of a well-formed edge list on `Fin n` lie in a set of at most twice the
list length. -/
public theorem support {n : ℕ} {E : List Pair} (hw : GraphColoring.WellFormed (n, E, n)) :
    ∃ S : Finset (Fin n), S.card ≤ 2 * E.length ∧
      ∀ e ∈ E, (∃ u ∈ S, e.1 = u.val) ∧ ∃ v ∈ S, e.2 = v.val := by
  let U := (E.map Prod.fst).toFinset ∪ (E.map Prod.snd).toFinset
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ U
  refine ⟨S, ?_, fun e he => ?_⟩
  · have h : S.card ≤ U.card := Finset.card_le_card_of_injOn Fin.val
      (fun _ hx => (Finset.mem_filter.mp hx).2) Fin.val_injective.injOn
    refine h.trans ((Finset.card_union_le _ _).trans ?_)
    simpa [two_mul] using Nat.add_le_add (List.toFinset_card_le (E.map Prod.fst))
      (List.toFinset_card_le (E.map Prod.snd))
  · obtain ⟨hu, hv, -⟩ := hw.2 e he
    refine ⟨⟨⟨e.1, hu⟩, ?_, rfl⟩, ⟨e.2, hv⟩, ?_, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_left _
        (List.mem_toFinset.mpr (List.mem_map_of_mem he))⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map_of_mem he))⟩

/-- The edges of `H` outside `G` on a vertex set `S` can be listed up to orientation with
endpoints in range, using at most the total number of new edges and at most `S.card ^ 2` pairs. -/
public theorem fills {n : ℕ} (S : Finset (Fin n)) (G H : SimpleGraph (Fin n)) :
    ∃ F : List Pair, F.length ≤ (H.edgeSet \ G.edgeSet).ncard ∧ F.length ≤ S.card * S.card ∧
      (∀ e ∈ F, e.1 < n ∧ e.2 < n) ∧
      ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → ¬G.Adj u v → listed F u v := by
  classical
  let P := (S ×ˢ S).image (fun e => s(e.1, e.2))
  let T := P.filter fun z => z ∈ H.edgeSet \ G.edgeSet
  let rep (z : Sym2 (Fin n)) : Pair := (z.out.1.val, z.out.2.val)
  refine ⟨T.toList.map rep, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard fun _ hz => (Finset.mem_filter.mp hz).2
  · rw [List.length_map, Finset.length_toList, ← Finset.card_product]
    exact (Finset.card_filter_le ..).trans Finset.card_image_le
  · intro e he
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp he
    exact ⟨z.out.1.isLt, z.out.2.isLt⟩
  · intro u hu v hv hh hg
    have h : s(u, v) ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩, hh, hg⟩
    have hm := List.mem_map_of_mem (f := rep) (Finset.mem_toList.mpr h)
    unfold rep at hm
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with h' | h' <;>
      rw [h'.1, h'.2] at hm
    · exact Or.inl hm
    · exact Or.inr hm

private theorem short {x : List Bool} {n K : ℕ} {E : List Pair}
    (hx : bitDecode x = some (n, E, K)) {C F : List Pair} {L : List Row}
    (hc : C.length = E.length) (hc' : ∀ c ∈ C, c.1 < 2 * E.length ∧ c.2 < 2 * E.length)
    (hf : F.length ≤ 2 * E.length * (2 * E.length)) (hf' : ∀ e ∈ F, e.1 < n ∧ e.2 < n)
    (hl : L.length ≤ 2 * E.length) (hl' : ∀ x ∈ L, x.1 < n ∧ x.2.1.1 < 2 * n ∧
      x.2.1.2 < 2 * n ∧ x.2.2.1 < 2 * n ∧ x.2.2.2 < 2 * n) :
    (bitEncode (C, F, L)).length ≤ 512 * (x.length + 1) ^ 3 := by
  have hm := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← (show decodeNat p = n from Option.some.inj hp), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.length_append,
      length_delimit]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    omega
  have hs (a : ℕ) (ha : a < 2 * n) : a.size ≤ x.length + 2 := by
    apply Nat.size_le.mpr
    rw [show x.length + 2 = x.length + 1 + 1 from rfl, pow_succ]
    have := Nat.size_le.mp hn
    omega
  have hC := GraphColoring.Verification.witness_length_le C _ hc'
  have hF : (bitEncode F).length ≤ F.length * (2 * (3 * (x.length + 1) + 1) + 1) := by
    rw [GraphColoring.Verification.encoded_pairs_length, ← List.sum_replicate_nat,
      ← List.map_const']
    apply List.sum_le_sum
    intro e he
    have h₁ := Nat.size_le_size (hf' e he).1.le
    have h₂ := Nat.size_le_size (hf' e he).2.le
    omega
  have hL : (bitEncode L).length ≤ L.length * (2 * (11 * (x.length + 2) + 4) + 1) := by
    change ((L.map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten, List.map_map, List.map_map, ← List.sum_replicate_nat,
      ← List.map_const']
    apply List.sum_le_sum
    intro z hz
    obtain ⟨hv, ha, hb, hl₁, hr⟩ := hl' z hz
    have := Nat.size_le_size hv.le
    have := hs _ ha
    have := hs _ hb
    have := hs _ hl₁
    have := hs _ hr
    rw [Function.comp_apply, Function.comp_apply, length_delimit]
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    change (delimit (bitEncode z.1) ++ (delimit (bitEncode z.2.1) ++ bitEncode z.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode]
    omega
  have hcB := hC.trans (Nat.mul_le_mul (hc.le.trans hm) (Nat.add_le_add_right
    (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left 2 hm)) 3))
  have hfB := hF.trans (Nat.mul_le_mul_right _ (hf.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left 2 hm) (Nat.mul_le_mul_left 2 hm))))
  have hlB := hL.trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 hm)))
  change (delimit (bitEncode C) ++ (delimit (bitEncode F) ++ bitEncode L)).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (x.length ^ 3)]

private theorem complete {n K : ℕ} {E : List Pair} {x : List Bool}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hf : IntervalGraphCompletionFeasible (n, E, K)) :
    ∃ (C F : List Pair) (L : List Row), check n K E C F L = true ∧
      (bitEncode (C, F, L)).length ≤ 512 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨⟨he, hk⟩, hg⟩ := hw
  obtain ⟨H, hsub, hK, hh⟩ := hf
  let G := Cslib.Complexity.Karp.edgeGraph n E
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph, G] using G.colorable_of_fintype
  obtain ⟨C, hC, hc, hc'⟩ := GraphColoring.Verification.complete (K := n) he hcol
  obtain ⟨S, hS, hs⟩ := support (n := n) (E := E) he
  obtain ⟨F, hF, hsize, hb, hfill⟩ := fills S G H
  obtain ⟨p, hp, hr⟩ := root_labels hg
  obtain ⟨t, ht, hm⟩ := interval_labels hh
  let row (v : Fin n) : Row := (v.val, p v, t v)
  let L := S.toList.map row
  have mem (v : Fin n) (hv : v ∈ S) : row v ∈ L :=
    List.mem_map_of_mem (Finset.mem_toList.mpr hv)
  refine ⟨C, F, L, (check_iff ..).mpr ⟨hC, hk, hF.trans hK, ?_, ?_⟩, ?_⟩
  · intro e h
    obtain ⟨⟨u, hu, h₁⟩, v, hv, h₂⟩ := hs e h
    exact ⟨⟨_, mem u hu, h₁⟩, _, mem v hv, h₂⟩
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    refine ⟨⟨(hp u).2.2, (ht u).2.2⟩, ?_⟩
    intro b h' hne
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h'
    have huv : u ≠ v := fun e => hne (congrArg Fin.val e)
    have ha : G.Adj u v ↔ listed E u v := (SimpleGraph.fromRel_adj _ u v).trans (and_iff_right huv)
    obtain ⟨hd, hs'⟩ := hr u v huv
    refine ⟨hd, ha.symm.trans hs', fun h => (hm u v huv).mp (hsub (ha.mpr h)), fun h => ?_⟩
    by_cases he' : G.Adj u v
    · exact Or.inl (ha.mp he')
    exact Or.inr (hfill _ (Finset.mem_toList.mp hu) _ (Finset.mem_toList.mp hv)
      ((hm u v huv).mpr h) he')
  · refine short hx hc hc' (hsize.trans (Nat.mul_le_mul hS hS)) hb ?_ ?_
    · simpa [L] using hS
    · intro z hz
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hz
      exact ⟨v.isLt, (hp v).1, (hp v).2.1, (ht v).1, (ht v).2.1⟩

/-! ### Running the check on arbitrary encodings -/

private abbrev Bits := List Bool

private def readPair (e : Bits) : Pair := (decodeNat (firstFrame e), decodeNat (afterFrame e))

private def readRow (x : Bits) : Row :=
  (decodeNat (firstFrame x), readPair (firstFrame (afterFrame x)),
    readPair (afterFrame (afterFrame x)))

private def hasKey (v x : Bits) : Bool := decide (decodeNat v = decodeNat (firstFrame x))

private def covered (L e : Bits) : Bool :=
  anyF hasKey (firstFrame e) L && anyF hasKey (afterFrame e) L

private def sameEdge (p e : Bits) : Bool := oriented (readPair p).1 (readPair p).2 (readPair e)

/-- The context carries the input and fill lists followed by the first row. -/
private def compareRows (c y : Bits) : Bool :=
  let x := afterFrame c
  let p := delimit (firstFrame x) ++ firstFrame y
  test (readRow x) (readRow y) (anyF sameEdge p (firstFrame (firstFrame c)))
    (anyF sameEdge p (afterFrame (firstFrame c)))

private def rowCheck (c x : Bits) : Bool :=
  good (readRow x) && allF compareRows (delimit (firstFrame c) ++ x) (afterFrame c)

private def fields (N E K C F L : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) C && !K.isEmpty &&
    !frameLt K F && allF covered L E && allF rowCheck (delimit (delimit E ++ F) ++ L) L

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := IntervalGraphCompletionInstance) x).isSome &&
    (bitDecode (α := Cert) w).isSome &&
    fields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
      (firstFrame w) (firstFrame (afterFrame w)) (afterFrame (afterFrame w))

private theorem readPair_eq {e : Bits} {p : Pair} (he : bitDecode e = some p) : readPair e = p :=
  Prod.ext (Option.some.inj (decode_pair_fields he).1) (Option.some.inj (decode_pair_fields he).2)

private theorem readRow_eq {x : Bits} {a : Row} (hx : bitDecode x = some a) : readRow x = a := by
  obtain ⟨h, h'⟩ := decode_pair_fields hx
  obtain ⟨hp, ht⟩ := decode_pair_fields h'
  exact Prod.ext (Option.some.inj h) (Prod.ext (readPair_eq hp) (readPair_eq ht))

private theorem covered_eq {L e : Bits} {l : List Row} {p : Pair}
    (hl : bitDecode L = some l) (he : bitDecode e = some p) :
    covered L e = (l.any (fun x => decide (p.1 = x.1)) && l.any (fun x => decide (p.2 = x.1))) := by
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  unfold covered
  congr 1
  · exact anyF_decode hl fun x a hx => by
      simp only [hasKey, Option.some.inj hu, Option.some.inj (decode_pair_fields hx).1]
  · exact anyF_decode hl fun x a hx => by
      simp only [hasKey, Option.some.inj hv, Option.some.inj (decode_pair_fields hx).1]

private theorem rowCheck_eq {E F L x : Bits} {es fs : List Pair} {l : List Row} {a : Row}
    (he : bitDecode E = some es) (hf : bitDecode F = some fs) (hl : bitDecode L = some l)
    (hx : bitDecode x = some a) :
    rowCheck (delimit (delimit E ++ F) ++ L) x = (good a && l.all fun b =>
      test a b (es.any (oriented a.1 b.1)) (fs.any (oriented a.1 b.1))) := by
  simp only [rowCheck, firstFrame_delimit, afterFrame_delimit, readRow_eq hx]
  congr 1
  refine allF_decode hl fun y b hy => ?_
  have aux {D : Bits} {ds : List Pair} (h : bitDecode D = some ds) :
      anyF sameEdge (delimit (firstFrame x) ++ firstFrame y) D = ds.any (oriented a.1 b.1) := by
    refine anyF_decode h fun e p hp => ?_
    rw [sameEdge, readPair_eq hp]
    simp only [readPair, firstFrame_delimit, afterFrame_delimit,
      Option.some.inj (decode_pair_fields hx).1, Option.some.inj (decode_pair_fields hy).1]
  simp only [compareRows, firstFrame_delimit, afterFrame_delimit, readRow_eq hx, readRow_eq hy,
    aux he, aux hf]

private theorem verify_eq {x w : Bits} {n K : ℕ} {E C F : List Pair} {L : List Row}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (C, F, L)) :
    verify (x, w) = check n K E C F L := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hrest
  obtain ⟨hc, htail⟩ := decode_pair_fields hw
  obtain ⟨hf, hl⟩ := decode_pair_fields htail
  have hzero : (afterFrame (afterFrame x)).isEmpty = decide (K = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← Option.some.inj hk,
      decodeNat_eq_zero_iff]
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
        some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      hn, he, Option.bind_some, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields, check,
    GraphColoring.Verification.gcCheck, hgc, hc, hzero, frameLt_decode hf, Option.some.inj hk]
  rw [allF_decode he fun e p hp => covered_eq hl hp,
    allF_decode hl fun z a ha => rowCheck_eq he hf hl ha]

/-! ### Polynomial time -/

private theorem polyCompareRows :
    IsPolyTime fun s => compareRows (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have he : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (f.comp f) (g.comp f)) (polyNatEq (f.comp g) (g.comp g)))
      (combine Bool.and (polyNatEq (f.comp g) (g.comp f)) (polyNatEq (f.comp f) (g.comp g)))
  -- First row in the context; second row in the payload.
  have x := f.comp g
  have y := g
  have p := polyPack (x.comp f) (y.comp f)
  have edge := polyAnyF he p ((f.comp f).comp f)
  have fill := polyAnyF he p ((f.comp f).comp g)
  have a := (x.comp g).comp f
  have b := (y.comp g).comp f
  have t := (x.comp g).comp g
  have u := (y.comp g).comp g
  have ac := polyNatEq (a.comp f) (b.comp f)
  have ad := polyNatEq (a.comp f) (b.comp g)
  have bc := polyNatEq (a.comp g) (b.comp f)
  have bd := polyNatEq (a.comp g) (b.comp g)
  have diff := polyNotB (combine Bool.or (combine Bool.and ac bd) (combine Bool.and ad bc))
  have share := combine Bool.or (combine Bool.or (combine Bool.or ac ad) bc) bd
  have overlap := combine Bool.and (polyNotB (polyNatLt (t.comp g) (u.comp f)))
    (polyNotB (polyNatLt (u.comp g) (t.comp f)))
  have root := combine Bool.and diff (combine (· == ·) edge share)
  have cover := combine Bool.or (polyNotB edge) overlap
  have budget := combine Bool.or (combine Bool.or (polyNotB overlap) edge) fill
  exact combine Bool.or (polyNatEq (x.comp f) (y.comp f))
    (combine Bool.and (combine Bool.and root cover) budget)

private theorem polyFields {N E K C F L : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hk : IsPolyTime K) (hc : IsPolyTime C) (hf : IsPolyTime F) (hl : IsPolyTime L) :
    IsPolyTime fun s => fields (N s) (E s) (K s) (C s) (F s) (L s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have key : IsPolyTime fun s => hasKey (firstFrame s) (afterFrame s) := polyNatEq f (g.comp f)
  have cov : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF key (g.comp f) f) (polyAnyF key (g.comp g) f)
  have a := (g.comp g).comp f
  have t := (g.comp g).comp g
  have ok := combine Bool.and (polyNotB (polyNatEq (a.comp f) (a.comp g)))
    (polyNotB (polyNatLt (t.comp g) (t.comp f)))
  have row : IsPolyTime fun s => rowCheck (firstFrame s) (afterFrame s) :=
    combine Bool.and ok (polyAllF polyCompareRows (polyPack (f.comp f) g) (f.comp g))
  have graph := (StreamScan.polyPair (polyPack hn (polyPack he hn)) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have bound := combine Bool.and (combine Bool.and graph (polyNotB (hk.comp polyIsEmpty)))
    (polyNotB (polyFrameLt hk hf))
  exact combine Bool.and (combine Bool.and bound (polyAllF cov hl he))
    (polyAllF row (polyPack (polyPack he hf) hl) hl)

private theorem polyVerify : IsPolyTime verify := by
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have pairs := polyDecodable_list pair
  have inst := polyDecodable_prod nat (polyDecodable_prod pairs nat)
  have rows := polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod pair pair))
  have cert := polyDecodable_prod pairs (polyDecodable_prod pairs rows)
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have i := x.comp polyAfterFrame
  have c := w.comp polyAfterFrame
  have h := polyFields (x.comp polyFirstFrame) (i.comp polyFirstFrame) (i.comp polyAfterFrame)
    (w.comp polyFirstFrame) (c.comp polyFirstFrame) (c.comp polyAfterFrame)
  have dec := combine Bool.and (inst _ x) (cert _ w)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw (combine Bool.and dec h)
  rintro ⟨a, b⟩
  change verify (StreamScan.unframeBits (firstFrame (delimit (bitEncode a) ++ bitEncode b)),
    StreamScan.unframeBits (afterFrame (delimit (bitEncode a) ++ bitEncode b))) = _
  rw [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    StreamScan.unframeBits_encode]

/-- **INTERVAL GRAPH COMPLETION for edge graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem intervalGraphCompletionLineGraphs_mem_NP :
    intervalGraphCompletionLineGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 512 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  unfold intervalGraphCompletionLineGraphsDec
  cases hx : bitDecode (α := IntervalGraphCompletionInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, F, L, h, hb⟩ := complete hx hw hf
      exact ⟨bitEncode (C, F, L), by simpa using hb, (verify_eq hx (bitDecode_bitEncode _)).trans h⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨C, F, L⟩ := c
        exact sound ((verify_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphs
