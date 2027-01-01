/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# NP membership of FEEDBACK ARC SET on edge digraphs

The vertex count is binary. Rather than list all vertices, the witness gives a row
`(vertex, rank, tail, head)` for each endpoint of each arc, and a list of exceptional arcs.
All pairs of rows must respect the line digraph relation, and ranks must increase on arcs
outside the exceptional list. One can choose any row for each represented vertex. Missing
vertices are isolated, so each can be represented by an arc between two fresh labels.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph

open FeedbackArcSet (FeedbackArcSetInstance FeedbackArcSetFeasible)
open FeedbackVertexSetEdgeDigraph (IsEdgeDigraph)
open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)
open DecodedInputTests

private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Arcs := List (ℕ × ℕ)
private abbrev Witness := List Row × Arcs

private def Compatible (E B : Arcs) (p q : Row) : Prop :=
  (p.2.2 = q.2.2 → p.1 = q.1) ∧
  ((p.1, q.1) ∈ E ↔ p.2.2.2 = q.2.2.1) ∧
  (p.2.2.2 = q.2.2.1 → p.2.1 < q.2.1 ∨ (p.1, q.1) ∈ B)

private def Valid (n : ℕ) (E : Arcs) (k : ℕ) (R : List Row) (B : Arcs) : Prop :=
  E.Nodup ∧ 0 < k ∧ k ≤ E.length ∧ B.length ≤ k ∧
  (∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧
    (∃ p ∈ R, p.1 = e.1) ∧ (∃ q ∈ R, q.1 = e.2)) ∧
  ∀ p ∈ R, ∀ q ∈ R, Compatible E B p q

-- Only the equalities among the 2n ends matter, not the size of the underlying graph.
private theorem compactEnds {n : ℕ} {α : Type} (t h : Fin n → α) :
    ∃ a b : Fin n → Fin (n + n),
      (∀ x y, a x = a y ↔ t x = t y) ∧ (∀ x y, b x = b y ↔ h x = h y) ∧
      ∀ x y, b x = a y ↔ h x = t y := by
  classical
  let f : Fin n ⊕ Fin n → α := Sum.elim t h
  have hc : Fintype.card (Set.range f) ≤ Fintype.card (Fin (n + n)) := by
    simpa using Fintype.card_range_le f
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  let c := g ∘ Set.rangeFactorization f
  have hc' (x y) : c x = c y ↔ f x = f y := by
    rw [show c x = g (Set.rangeFactorization f x) from rfl,
      show c y = g (Set.rangeFactorization f y) from rfl, g.injective.eq_iff, Subtype.ext_iff]
    rfl
  exact ⟨fun x => c (.inl x), fun x => c (.inr x), fun x y => hc' (.inl x) (.inl y),
    fun x y => hc' (.inr x) (.inr y), fun x y => hc' (.inr x) (.inl y)⟩

private theorem sound {n k : ℕ} {E B : Arcs} {R : List Row} (hv : Valid n E k R B) :
    WellFormed (n, E, k) ∧ FeedbackArcSetFeasible (n, E, k) := by
  classical
  obtain ⟨hd, hk, hke, hb, he, hp⟩ := hv
  let seen (x : ℕ) := ∃ p ∈ R, p.1 = x
  let row (x : ℕ) : Row := if hx : seen x then hx.choose else (x, 0, 0, 0)
  have hr (x : ℕ) (hx : seen x) : row x ∈ R ∧ (row x).1 = x := by
    rw [show row x = hx.choose from dite_eq_left hx]
    exact hx.choose_spec
  have pair {x y} (hx : seen x) (hy : seen y) := hp _ (hr x hx).1 _ (hr y hy).1
  refine ⟨⟨⟨hd, fun e h => ⟨(he e h).1, (he e h).2.1, (he e h).2.2.1⟩⟩, ?_, hk, hke⟩, ?_⟩
  · let t (x : Fin n) : ℕ ⊕ (Bool × Fin n) :=
      if seen x then .inl (row x).2.2.1 else .inr (false, x)
    let h (x : Fin n) : ℕ ⊕ (Bool × Fin n) :=
      if seen x then .inl (row x).2.2.2 else .inr (true, x)
    obtain ⟨a, b, ha, hb', hab⟩ := compactEnds t h
    refine ⟨n + n, a, b, ?_, ?_⟩
    · intro x y eq
      obtain ⟨ht, hh⟩ := Prod.mk.inj eq
      rw [ha] at ht
      rw [hb'] at hh
      by_cases hx : seen x <;> by_cases hy : seen y <;>
        simp only [t, h, hx, hy, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
          true_and, reduceCtorEq] at ht hh
      · apply Fin.ext
        simpa only [(hr x hx).2, (hr y hy).2] using (pair hx hy).1 (Prod.ext ht hh)
      · exact ht
    · intro x y
      rw [hab]
      constructor
      · intro e
        obtain ⟨hx, hy⟩ := (he _ e).2.2.2
        have eq := (pair hx hy).2.1.mp (by rwa [(hr x hx).2, (hr y hy).2])
        simp only [h, t, ite_eq_left (show seen x from hx), ite_eq_left (show seen y from hy), eq]
      · intro eq
        by_cases hx : seen x <;> by_cases hy : seen y <;> simp [h, t, hx, hy] at eq
        simpa only [(hr x hx).2, (hr y hy).2] using (pair hx hy).2.1.mpr eq
  · -- Sorting the full range is only a soundness argument. Ties may be broken arbitrarily:
    -- every arc going backwards in this order must be listed in B, and E has no repeats.
    let r (x : ℕ) := (row x).2.1
    let cmp (x y : ℕ) := decide (r x ≤ r y)
    let ord := (List.range n).mergeSort cmp
    have perm : ord.Perm (List.range n) := List.mergeSort_perm _ _
    have sorted : ord.Pairwise (fun x y => cmp x y = true) :=
      List.pairwise_mergeSort (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
        (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) _
    refine ⟨ord, perm, le_trans (List.Subperm.length_le ((hd.filter _).subperm ?_)) hb⟩
    rintro ⟨x, y⟩ eh
    obtain ⟨e, back⟩ := List.mem_filter.mp eh
    obtain ⟨xn, yn, _, hx, hy⟩ := he (x, y) e
    have ix := List.idxOf_lt_length_of_mem (perm.mem_iff.mpr (List.mem_range.mpr xn))
    have iy := List.idxOf_lt_length_of_mem (perm.mem_iff.mpr (List.mem_range.mpr yn))
    have le := List.pairwise_iff_getElem.mp sorted _ _ iy ix (of_decide_eq_true back)
    rw [List.getElem_idxOf iy, List.getElem_idxOf ix] at le
    have rel := pair hx hy
    unfold Compatible at rel
    rw [(hr x hx).2, (hr y hy).2] at rel
    exact (rel.2.2 (rel.2.1.mp e)).resolve_left (not_lt_of_ge (of_decide_eq_true le))

private theorem complete {n k : ℕ} {E : Arcs} (hw : WellFormed (n, E, k))
    (hf : FeedbackArcSetFeasible (n, E, k)) :
    ∃ R B, Valid n E k R B ∧ R.length = E.length + E.length ∧
      (∀ p ∈ R, p.1 < n ∧ p.2.1 < n ∧ p.2.2.1 < n + n ∧ p.2.2.2 < n + n) ∧ B ⊆ E := by
  obtain ⟨⟨hd, he⟩, ⟨m, t, h, inj, adj⟩, hk, hke⟩ := hw
  obtain ⟨ord, perm, bound⟩ := hf
  obtain ⟨a, b, ha, hb, hab⟩ := compactEnds t h
  let ends := E.map Prod.fst ++ E.map Prod.snd
  let entry (x : Fin n) : Row := (x, ord.idxOf x.val, a x, b x)
  let f (x : ℕ) := if hx : x < n then entry ⟨x, hx⟩ else (x, 0, 0, 0)
  let R := ends.map f
  let B := E.filter fun e => decide (ord.idxOf e.2 < ord.idxOf e.1)
  have rep {p : Row} (hp : p ∈ R) : ∃ x, p = entry x := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    have un : u < n := by
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨e, eE, rfl⟩ := List.mem_map.mp hu
        exact (he e eE).1
      · obtain ⟨e, eE, rfl⟩ := List.mem_map.mp hu
        exact (he e eE).2.1
    exact ⟨⟨u, un⟩, dite_eq_left un⟩
  have present (x : Fin n) : x.val ∈ ord := perm.mem_iff.mpr (List.mem_range.mpr x.isLt)
  refine ⟨R, B, ⟨hd, hk, hke, bound, ?_, ?_⟩, by simp [R, ends], ?_,
    fun _ h => (List.mem_filter.mp h).1⟩
  · intro e eE
    obtain ⟨hx, hy, hne⟩ := he e eE
    exact ⟨hx, hy, hne, ⟨f e.1, List.mem_map_of_mem
      (List.mem_append_left _ (List.mem_map_of_mem eE)), by simp [f, hx, entry]⟩,
      ⟨f e.2, List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem eE)),
        by simp [f, hy, entry]⟩⟩
  · intro p hp q hq
    obtain ⟨x, rfl⟩ := rep hp
    obtain ⟨y, rfl⟩ := rep hq
    refine ⟨fun eq => ?_, (adj x y).trans ((hab x y).symm.trans Fin.val_inj.symm), fun eq => ?_⟩
    · exact congrArg Fin.val (inj (Prod.ext ((ha x y).mp (Fin.ext (congrArg Prod.fst eq)))
        ((hb x y).mp (Fin.ext (congrArg Prod.snd eq)))))
    · have e := (adj x y).mpr ((hab x y).mp (Fin.ext eq))
      have ne := (List.idxOf_inj (y := y.val) (present x)).not.mpr (he _ e).2.2
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact Or.inl lt
      · exact Or.inr (List.mem_filter.mpr ⟨e, decide_eq_true gt⟩)
  · intro p hp
    obtain ⟨x, rfl⟩ := rep hp
    refine ⟨x.isLt, ?_, (a x).isLt, (b x).isLt⟩
    simpa only [perm.length_eq, List.length_range] using List.idxOf_lt_length_of_mem (present x)

/-! ### Size on the actual binary encoding -/

private theorem short {x : List Bool} {n k : ℕ} {E B : Arcs} {R : List Row}
    (hx : bitDecode x = some (n, E, k)) (hv : Valid n E k R B)
    (hl : R.length = E.length + E.length)
    (hs : ∀ p ∈ R, p.1 < n ∧ p.2.1 < n ∧ p.2.2.1 < n + n ∧ p.2.2.2 < n + n)
    (hB : B ⊆ E) : (bitEncode (R, B)).length ≤ 160 * (x.length + 1) ^ 2 := by
  have hE := decoded_middle_list_length_le hx
  obtain ⟨_, _, hk, hb, he, _⟩ := hv
  have hn : n.size ≤ x.length := by
    obtain ⟨u, v, eq, hu, _⟩ := decoded_pair_parts hx
    have len := MinimumEquivalentDigraph.size_decodeNat_le u
    rw [show decodeNat u = n from Option.some.inj hu] at len
    rw [eq, List.length_append, length_delimit]
    omega
  have hn' : (n + n).size ≤ x.length + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.size_le.mp hn
    omega
  have rlen := Decoded.list_bound (l := R) (m := 2 * x.length) (a := 7 * x.length + 6)
    (by omega) fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hs p hp
      have s1 := Nat.size_le_size h1.le
      have s2 := Nat.size_le_size h2.le
      have s3 := Nat.size_le_size h3.le
      have s4 := Nat.size_le_size h4.le
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
  have blen := Decoded.list_bound (a := 3 * x.length + 1) (hb.trans (hk.trans hE))
    fun e h => by
      have s1 := Nat.size_le_size (he e (hB h)).1.le
      have s2 := Nat.size_le_size (he e (hB h)).2.1.le
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
  refine (Decoded.pair_bound rlen blen).trans ?_
  unfold Decoded.pairSize Decoded.listSize
  nlinarith

/-! ### Tests on decoded inputs -/

-- Executable forms for checking raw examples, including noncanonical arc encodings.
private def distinct (s : List Bool) : Bool :=
  (bitDecode (α := Arcs) s).elim false fun E => decide E.Nodup

private def verify (s : List Bool × List Bool) : Bool :=
  match bitDecode (α := FeedbackArcSetInstance) s.1, bitDecode (α := Witness) s.2 with
  | some (n, E, k), some (R, B) =>
    @decide (Valid n E k R B) (by unfold Valid Compatible; infer_instance)
  | _, _ => false

private theorem checkPoly : Checks (fun z : FeedbackArcSetInstance × Witness =>
    Valid z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2) := by
  have h : Reads (fun z : FeedbackArcSetInstance × Witness => z) := Reads.self
  have n := h.fst.fst
  have E := h.fst.snd.fst
  have k := h.fst.snd.snd
  have R := h.snd.fst
  have B := h.snd.snd
  unfold Valid
  apply Checks.and
  · obtain ⟨test, ht, hs⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
    obtain ⟨readE, he, hd⟩ := E
    exact ⟨_, he.comp ht, fun h => hs _ _ (hd h)⟩
  apply Checks.and (Checks.lt (Reads.const 0) k)
  apply Checks.and (Decoded.Test.le k (Decoded.Readable.len E))
  apply Checks.and (Checks.lengthLe B k)
  apply Checks.and
  · apply Checks.all E
    apply Checks.and (Checks.lt Reads.self.snd.fst n.lift)
    apply Checks.and (Checks.lt Reads.self.snd.snd n.lift)
    apply Checks.and (Checks.eq Reads.self.snd.fst Reads.self.snd.snd).not
    exact (Checks.any R.lift (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst)).and
      (Checks.any R.lift (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.snd))
  · apply Checks.all R
    apply Checks.all R.lift
    simp only [Compatible, Prod.ext_iff, iff_iff_implies_and_implies]
    have rows := Reads.self (α := ((FeedbackArcSetInstance × Witness) × Row) × Row)
    have p := rows.fst.snd
    have q := rows.snd
    have touch := Checks.eq p.snd.snd.snd q.snd.snd.fst
    have arc := Checks.edge E.lift.lift p.fst q.fst
    apply Checks.and
    · exact ((Checks.eq p.snd.snd.fst q.snd.snd.fst).and
        (Checks.eq p.snd.snd.snd q.snd.snd.snd)).imp (Checks.eq p.fst q.fst)
    exact ((arc.imp touch).and (touch.imp arc)).and (touch.imp
      ((Checks.lt p.snd.fst q.snd.fst).or (Checks.edge B.lift.lift p.fst q.fst)))

/-- **FEEDBACK ARC SET on edge digraphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem feedbackArcSetEdgeDigraph_mem_NP :
    feedbackArcSetEdgeDigraphDec ∈ Cslib.Complexity.NP := by
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have edges := polyDecodable_list pair
  have input : PolyDecodable FeedbackArcSetInstance := polyDecodable_prod nat
    (polyDecodable_prod edges nat)
  have rows := polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat pair))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ FeedbackArcSetFeasible i)
    (check := fun i c => Valid i.1 i.2.1 i.2.2 c.1 c.2) input (polyDecodable_prod rows edges)
    (Polynomial.C 160 * (Polynomial.X + 1) ^ 2) (fun x => ?_) checkPoly
    (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := FeedbackArcSetInstance) x <;>
      simp [feedbackArcSetEdgeDigraphDec, hx]
  · obtain ⟨n, E, k⟩ := i
    obtain ⟨R, B, hv, hl, hs, hB⟩ := complete h.1 h.2
    exact ⟨(R, B), hv, by simpa using short hx hv hl hs hB⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph
