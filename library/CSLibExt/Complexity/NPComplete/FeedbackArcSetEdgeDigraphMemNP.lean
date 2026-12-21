/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierSpec
import Mathlib.Algebra.Order.BigOperators.Group.List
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
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameCount StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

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
    have len := Cslib.Complexity.FramedCNF.length_normalizeNat_le u
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, show decodeNat u = n from Option.some.inj hu] at len
    rw [eq, List.length_append, length_delimit]
    omega
  have hn' : (n + n).size ≤ x.length + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.size_le.mp hn
    omega
  have rlen : (bitEncode R).length ≤ 2 * x.length * (14 * x.length + 13) := by
    change ((R.map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten]
    refine le_trans (List.sum_le_length_nsmul _ (14 * x.length + 13) ?_) ?_
    · simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ _ _ p hp rfl rfl rfl
      obtain ⟨h1, h2, h3, h4⟩ := hs p hp
      have s1 := Nat.size_le_size h1.le
      have s2 := Nat.size_le_size h2.le
      have s3 := Nat.size_le_size h3.le
      have s4 := Nat.size_le_size h4.le
      change (delimit (delimit (bitEncode p.1) ++ (delimit (bitEncode p.2.1) ++
        bitEncode p.2.2))).length ≤ _
      simp only [length_delimit, List.length_append, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    · simp only [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
  have blen : (bitEncode B).length ≤ x.length * (6 * x.length + 3) := by
    change ((B.map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten]
    refine le_trans (List.sum_le_length_nsmul _ (6 * x.length + 3) ?_) ?_
    · simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ _ _ e h rfl rfl rfl
      have s1 := Nat.size_le_size (he e (hB h)).1.le
      have s2 := Nat.size_le_size (he e (hB h)).2.1.le
      rw [length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    · simp only [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
  change (delimit (bitEncode R) ++ bitEncode B).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-! ### Tests on frames

An arc may have more than one encoding. We check that its frame occurs at most once and
that decoding is injective on the frames present. Appending a high one makes the *entire*
raw frame a canonical natural, so the latter test can compare frames with `polyNatEq`.
-/

private abbrev Tape := List Bool

private def arc (s : Tape) := (decodeNat (firstFrame s), decodeNat (afterFrame s))

private def rowOf (s : Tape) : Row :=
  ((arc s).1, (arc (afterFrame s)).1, arc (afterFrame (afterFrame s)))

private def distinct (E : Tape) : Bool :=
  countCheck false E [true, true] && allF (fun es p => allF (fun a b =>
    !(decide ((arc a).1 = (arc b).1) && decide ((arc a).2 = (arc b).2)) ||
      decide (decodeNat (a ++ [true]) = decodeNat (b ++ [true]))) p es) E E

private theorem distinct_iff {E : Tape} {es : List Tape} (he : undelimitBlocks E = some es) :
    distinct E = true ↔ (es.map arc).Nodup := by
  have tag (x : Tape) : encodeNat (decodeNat (x ++ [true])) = x ++ [true] :=
    (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).mpr (Or.inr (by simp))
  have inj (a b : Tape) : decodeNat (a ++ [true]) = decodeNat (b ++ [true]) ↔ a = b := by
    constructor
    · intro eq
      have e := congrArg encodeNat eq
      rwa [tag, tag, List.append_cancel_right_eq] at e
    · exact fun eq => by rw [eq]
  have once : countCheck false E [true, true] = true ↔ es.Nodup := by
    simp only [countCheck, he, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
      List.length_cons, List.length_nil, List.nodup_iff_count_eq_one]
    exact forall_congr' fun a => forall_congr' fun ha => by
      have := List.count_pos_iff.mpr ha
      omega
  rw [distinct, Bool.and_eq_true, once]
  by_cases hd : es.Nodup
  · rw [List.nodup_map_iff_inj_on hd, and_iff_right hd]
    simp only [allF, he, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq, inj, ← imp_iff_not_or,
      Prod.ext_iff (α := ℕ) (β := ℕ)]
  · exact iff_of_false (fun h => hd h.1) (fun h => hd (List.Nodup.of_map arc h))

private def covers (c e : Tape) : Bool :=
  let has := fun x => anyF (fun u p => decide ((rowOf p).1 = decodeNat u)) x (afterFrame c)
  decide ((arc e).1 < decodeNat (firstFrame c)) &&
    decide ((arc e).2 < decodeNat (firstFrame c)) && !decide ((arc e).1 = (arc e).2) &&
    has (firstFrame e) && has (afterFrame e)

private def linked (L p q : Tape) : Bool :=
  anyF (fun z e => decide ((arc e).1 = (rowOf (firstFrame z)).1) &&
    decide ((arc e).2 = (rowOf (afterFrame z)).1)) (delimit p ++ q) L

private def compareRows (z q : Tape) : Bool :=
  let p := firstFrame z
  let ctx := afterFrame z
  let touch := decide ((rowOf p).2.2.2 = (rowOf q).2.2.1)
  (!(decide ((rowOf p).2.2.1 = (rowOf q).2.2.1) &&
     decide ((rowOf p).2.2.2 = (rowOf q).2.2.2)) || decide ((rowOf p).1 = (rowOf q).1)) &&
    (linked (firstFrame ctx) p q == touch) &&
    (!touch || (decide ((rowOf p).2.1 < (rowOf q).2.1) || linked (afterFrame ctx) p q))

private def tests (N E K R B : Tape) : Bool :=
  distinct E && decide (decodeNat [] < decodeNat K) && (frameLt K E || frameCountEq K E) &&
    !frameLt K B && allF covers (delimit N ++ R) E &&
    allF (fun c p => allF compareRows (delimit p ++ firstFrame c) (afterFrame c))
      (delimit (delimit E ++ B) ++ R) R

private def verify (s : Tape × Tape) : Bool :=
  (bitDecode (α := FeedbackArcSetInstance) s.1).isSome &&
    (bitDecode (α := Witness) s.2).isSome &&
    tests (firstFrame s.1) (firstFrame (afterFrame s.1)) (afterFrame (afterFrame s.1))
      (firstFrame s.2) (afterFrame s.2)

private theorem views {α : Type} [BitstringEncoding α] {s : Tape} {xs : List α}
    (d : Tape → α) (hd : ∀ p a, bitDecode p = some a → d p = a)
    (h : bitDecode s = some xs) : ∃ ps, undelimitBlocks s = some ps ∧ ps.map d = xs := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨ps, hs, hp⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨ps, hs, ?_⟩
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
  exact (List.mapM_eq_some_iff_forall₂.mp hp).imp hd

private theorem linked_iff {s : Tape} {es : List Tape} (h : undelimitBlocks s = some es)
    (p q : Tape) : linked s p q = true ↔ ((rowOf p).1, (rowOf q).1) ∈ es.map arc := by
  simp only [linked, anyF, h, firstFrame_delimit, afterFrame_delimit, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, List.mem_map, Prod.ext_iff]

private theorem compareRows_iff {E B : Tape} {es bs : List Tape}
    (he : undelimitBlocks E = some es) (hb : undelimitBlocks B = some bs) (p q : Tape) :
    compareRows (delimit p ++ (delimit E ++ B)) q = true ↔
      Compatible (es.map arc) (bs.map arc) (rowOf p) (rowOf q) := by
  simp only [compareRows, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, beq_iff_eq, decide_eq_true_eq,
    ← imp_iff_not_or, Compatible, Prod.ext_iff, and_assoc, linked_iff hb]
  rw [Bool.eq_iff_iff, linked_iff he, decide_eq_true_eq]

private theorem verify_iff {x w : Tape} {n k : ℕ} {E B : Arcs} {R : List Row}
    (hx : bitDecode x = some (n, E, k)) (hw : bitDecode w = some (R, B)) :
    verify (x, w) = true ↔ Valid n E k R B := by
  have hArc (p : Tape) (e : ℕ × ℕ) (h : bitDecode p = some e) : arc p = e := by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)
  have hRow (p : Tape) (v : Row) (h : bitDecode p = some v) : rowOf p = v := by
    obtain ⟨h₁, h'⟩ := decode_pair_fields h
    obtain ⟨h₂, h''⟩ := decode_pair_fields h'
    exact Prod.ext (Option.some.inj h₁) (Prod.ext (Option.some.inj h₂) (hArc _ _ h''))
  obtain ⟨hn, h'⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields h'
  obtain ⟨hr, hb⟩ := decode_pair_fields hw
  obtain ⟨es, hes, rfl⟩ := views arc hArc he
  obtain ⟨rs, hrs, rfl⟩ := views rowOf hRow hr
  obtain ⟨bs, hbs, rfl⟩ := views arc hArc hb
  have hn' : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hk' : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk
  have hits (u : ℕ) : (∃ p ∈ rs.map rowOf, p.1 = u) ↔ ∃ p ∈ rs, (rowOf p).1 = u := by
    constructor
    · rintro ⟨p, hp, eq⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨q, hq, eq⟩
    · rintro ⟨q, hq, eq⟩
      exact ⟨_, List.mem_map_of_mem hq, eq⟩
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, tests, frameLt_decode he,
    frameCountEq_decode he, frameLt_decode hb, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq, distinct_iff hes,
    hn', hk', show decodeNat [] = 0 by rfl, allF, hes, hrs, List.all_eq_true,
    firstFrame_delimit, afterFrame_delimit, compareRows_iff hes hbs, covers, anyF,
    List.any_eq_true, Valid, List.forall_mem_map, hits, and_assoc]
  simp only [← le_iff_lt_or_eq, eq_comm (a := (es.map arc).length), arc, rowOf]

/-! ### Polynomial-time implementation -/

private theorem polyDistinct {E : Tape → Tape} (e : IsPolyTime E) :
    IsPolyTime fun s => distinct (E s) := by
  have l := polyFirstFrame
  have r := polyAfterFrame
  have one := polyConst [true]
  unfold distinct
  refine combine Bool.and ((polyPair e (polyConst [true, true])).comp
    (isPolyTime_countCheck false)) ?_
  refine polyAllF ?_ e e
  refine polyAllF ?_ r l
  exact combine Bool.or (polyNotB (combine Bool.and (polyNatEq (l.comp l) (r.comp l))
    (polyNatEq (l.comp r) (r.comp r)))) (polyNatEq (polyAppend l one) (polyAppend r one))

private theorem polyCovers : IsPolyTime fun s => covers (firstFrame s) (afterFrame s) := by
  have l := polyFirstFrame
  have r := polyAfterFrame
  have test := polyNatEq (r.comp l) l
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (r.comp l) (l.comp l)) (polyNatLt (r.comp r) (l.comp l)))
    (polyNotB (polyNatEq (r.comp l) (r.comp r)))) (polyAnyF test (r.comp l) (l.comp r)))
    (polyAnyF test (r.comp r) (l.comp r))

private theorem polyLinked {L P Q : Tape → Tape} (hl : IsPolyTime L) (hp : IsPolyTime P)
    (hq : IsPolyTime Q) : IsPolyTime fun s => linked (L s) (P s) (Q s) := by
  have l := polyFirstFrame
  have r := polyAfterFrame
  exact polyAnyF (combine Bool.and (polyNatEq (r.comp l) ((l.comp l).comp l))
    (polyNatEq (r.comp r) ((l.comp r).comp l))) (polyPack hp hq) hl

private theorem polyCompare : IsPolyTime fun s => compareRows (firstFrame s) (afterFrame s) := by
  have l := polyFirstFrame
  have r := polyAfterFrame
  have p := l.comp l
  have c := l.comp r
  have u := (p.comp r).comp r
  have v := (r.comp r).comp r
  have touch := polyNatEq (u.comp r) (v.comp l)
  have unique := combine Bool.or (polyNotB (combine Bool.and (polyNatEq (u.comp l) (v.comp l))
    (polyNatEq (u.comp r) (v.comp r)))) (polyNatEq (p.comp l) (r.comp l))
  have relation := combine (fun a b => a == b) (polyLinked (c.comp l) p r) touch
  have forward := polyNatLt ((p.comp r).comp l) ((r.comp r).comp l)
  exact combine Bool.and (combine Bool.and unique relation) (combine Bool.or (polyNotB touch)
    (combine Bool.or forward (polyLinked (c.comp r) p r)))

private theorem polyTests {N E K R B : Tape → Tape} (n : IsPolyTime N) (e : IsPolyTime E)
    (k : IsPolyTime K) (r : IsPolyTime R) (b : IsPolyTime B) :
    IsPolyTime fun s => tests (N s) (E s) (K s) (R s) (B s) := by
  have positive := polyNatLt (polyConst []) k
  have upper := combine Bool.or (polyFrameLt k e) (polyFrameCountEq k e)
  have sizes := combine Bool.and (combine Bool.and (combine Bool.and (polyDistinct e) positive)
    upper) (polyNotB (polyFrameLt k b))
  have rows := polyAllF polyCompare (polyPack polyAfterFrame (polyFirstFrame.comp polyFirstFrame))
    (polyFirstFrame.comp polyAfterFrame)
  exact combine Bool.and (combine Bool.and sizes (polyAllF polyCovers (polyPack n r) e))
    (polyAllF rows (polyPack (polyPack e b) r) r)

private theorem polyVerifier : IsPolyTime verify := by
  have l := polyFirstFrame
  have r := polyAfterFrame
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := l.comp unpack
  have w := r.comp unpack
  have nat := polyDecodable_nat
  have edges := polyDecodable_list (polyDecodable_prod nat nat)
  have rows := polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat
    (polyDecodable_prod nat nat)))
  have parsed := combine Bool.and (polyDecodable_prod nat (polyDecodable_prod edges nat) _ x)
    (polyDecodable_prod rows edges _ w)
  have ok := polyTests (x.comp l) ((x.comp r).comp l) ((x.comp r).comp r) (w.comp l) (w.comp r)
  apply polyFromRaw (combine Bool.and parsed ok)
  rintro ⟨u, v⟩
  simp only [Function.comp_apply, show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-- **FEEDBACK ARC SET on edge digraphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem feedbackArcSetEdgeDigraph_mem_NP :
    feedbackArcSetEdgeDigraphDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 160 * (Polynomial.X + 1) ^ 2, verify, polyVerifier, fun x => ?_⟩
  cases hx : bitDecode (α := FeedbackArcSetInstance) x with
  | none => simp [feedbackArcSetEdgeDigraphDec, verify, hx]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    simp only [feedbackArcSetEdgeDigraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨R, B, hv, hl, hs, hB⟩ := complete hw hf
      exact ⟨bitEncode (R, B), by simpa using short hx hv hl hs hB,
        (verify_iff hx (bitDecode_bitEncode (R, B))).mpr hv⟩
    · rintro ⟨w, _, accept⟩
      cases hw : bitDecode (α := Witness) w with
      | none => simp [verify, hw] at accept
      | some c => exact sound ((verify_iff hx hw).mp accept)

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph
