/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetBZeroCPGDefs
public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# INDEPENDENT SET on B₀-CPG graphs belongs to NP

Rank the endpoint coordinates separately on each axis. Only comparisons matter, even for
interior intersections on the doubled grid. The certificate gives a segment and a slot number
for each vertex occurring in an edge. Distinct vertices outside the independent set must occupy
distinct slots in `[K,n)`. This certifies the cardinality bound without enumerating the isolated
vertices: they can all join the independent set, on fresh parallel segments.

The witness constructed by `valid_complete` has two rows per edge, with repeated vertices
allowed. Both the slot and the vertex need at most `n.size` bits; coordinates below `2 * n`
need at most one bit more. Including framing, `certificate_length` bounds the witness length by
`64 * (x.length + 1) ^ 2` for any input `x` decoding to the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetBZeroCPG

open PartitionIntoCliquesBZeroCPG (IsBZeroCPG double interiorPoints)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Segment comparisons -/

-- A segment or box `(lo, hi)` with natural coordinates.
abbrev Seg := (ℕ × ℕ) × (ℕ × ℕ)

private def proper (p : Seg) : Bool :=
  (decide (p.1.1 = p.2.1) && decide (p.1.2 < p.2.2)) ||
  (decide (p.1.2 = p.2.2) && decide (p.1.1 < p.2.1))

private theorem proper_iff (p : Seg) : proper p = true ↔
    p.1 < p.2 ∧ (p.1.1 = p.2.1 ∨ p.1.2 = p.2.2) := by
  simp only [proper, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, lt_iff_le_not_ge,
    Prod.le_def]
  omega

-- The closed boxes `[p.1, p.2]` and `[q.1, q.2]` of `ℕ × ℕ` meet (for ordered corners).
def touch (p q : Seg) : Bool :=
  !(decide (p.2.1 < q.1.1) || decide (q.2.1 < p.1.1) ||
    decide (p.2.2 < q.1.2) || decide (q.2.2 < p.1.2))

private theorem touch_iff {p q : Seg} (hp : proper p) (hq : proper q) : touch p q = true ↔
    (Set.Icc p.1 p.2 ∩ Set.Icc q.1 q.2).Nonempty := by
  have ⟨hp₁, hp₂⟩ := Prod.le_def.mp ((proper_iff p).mp hp).1.le
  have ⟨hq₁, hq₂⟩ := Prod.le_def.mp ((proper_iff q).mp hq).1.le
  simp only [touch, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    Set.Nonempty, Set.mem_inter_iff, Set.mem_Icc, Prod.le_def]
  constructor
  · intro h
    exact ⟨(max p.1.1 q.1.1, max p.1.2 q.1.2), by dsimp only; omega⟩
  · rintro ⟨x, hx⟩
    omega

-- A constant coordinate stays fixed; a varying coordinate excludes both endpoints.
private def Inside (a b z : ℕ) : Prop :=
  (a = b ∧ z = 2 * a) ∨ (2 * a < z ∧ z < 2 * b)

private theorem interior_iff {p : Seg} (hp : proper p) (z : ℕ × ℕ) :
    z ∈ interiorPoints p ↔ Inside p.1.1 p.2.1 z.1 ∧ Inside p.1.2 p.2.2 z.2 := by
  simp only [proper, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  simp only [interiorPoints, double, Set.mem_sdiff, Set.mem_Icc, Prod.le_def, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.ext_iff, Inside]
  rcases hp with h | h <;> omega

private def overlap (a b c d : ℕ) : Bool :=
  (decide (a < d) && decide (c < b)) ||
    (decide (a = b) && decide (c = d) && decide (a = c))

-- The midpoint of the common interval is integral after doubling, even for unit intervals.
private theorem overlap_iff {a b c d : ℕ} (h : a ≤ b) (k : c ≤ d) :
    overlap a b c d = true ↔ ∃ z, Inside a b z ∧ Inside c d z := by
  simp only [overlap, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Inside]
  constructor
  · intro hab
    exact ⟨max a c + min b d, by omega⟩
  · rintro ⟨z, hz⟩
    omega

private def apart (p q : Seg) : Bool :=
  !(overlap p.1.1 p.2.1 q.1.1 q.2.1 && overlap p.1.2 p.2.2 q.1.2 q.2.2)

private theorem apart_iff {p q : Seg} (hp : proper p) (hq : proper q) : apart p q = true ↔
    interiorPoints p ∩ interiorPoints q = ∅ := by
  have ⟨hp₁, hp₂⟩ := Prod.le_def.mp ((proper_iff p).mp hp).1.le
  have ⟨hq₁, hq₂⟩ := Prod.le_def.mp ((proper_iff q).mp hq).1.le
  rw [apart, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
    overlap_iff hp₁ hq₁, overlap_iff hp₂ hq₂, ← Set.not_nonempty_iff_eq_empty]
  apply not_congr
  simp only [Set.Nonempty, Set.mem_inter_iff, interior_iff hp, interior_iff hq]
  exact ⟨fun ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ => ⟨(x, y), ⟨hx, hy⟩, hx', hy'⟩,
    fun ⟨z, ⟨hx, hy⟩, hx', hy'⟩ => ⟨⟨z.1, hx, hx'⟩, ⟨z.2, hy, hy'⟩⟩⟩

/-! ### Compression -/

private theorem ranks {n : ℕ} (a b : Fin n → ℕ) :
    ∃ f : ℕ → ℕ, (∀ i, f (a i) < 2 * n ∧ f (b i) < 2 * n) ∧
      ∀ i j, (f (a i) < f (b j) ↔ a i < b j) ∧ (f (b j) < f (a i) ↔ b j < a i) ∧
        (f (a i) = f (b j) ↔ a i = b j) ∧ (f (a i) = f (a j) ↔ a i = a j) := by
  let s := Finset.univ.image a ∪ Finset.univ.image b
  have hs : s.card ≤ 2 * n := by
    refine (Finset.card_union_le _ _).trans ?_
    simpa [two_mul] using Nat.add_le_add (Finset.card_image_le (f := a) (s := Finset.univ))
      (Finset.card_image_le (f := b) (s := Finset.univ))
  let e := (s.orderIsoOfFin rfl).symm
  let f (x : ℕ) := if h : x ∈ s then (e ⟨x, h⟩).val else 0
  have ha (i) : a i ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hb (i) : b i ∈ s := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨f, fun i => ?_, fun i j => ?_⟩
  · simp only [f, dite_eq_left (ha i), dite_eq_left (hb i)]
    exact ⟨lt_of_lt_of_le (Fin.isLt _) hs, lt_of_lt_of_le (Fin.isLt _) hs⟩
  · simp only [f, dite_eq_left (ha i), dite_eq_left (ha j), dite_eq_left (hb j), ← Fin.lt_def,
      ← Fin.ext_iff, e.lt_iff_lt, e.injective.eq_iff, Subtype.mk_lt_mk, Subtype.mk.injEq,
      and_self]

private theorem compress {n : ℕ} (P : Fin n → Seg) :
    ∃ Q : Fin n → Seg, (∀ u, (Q u).1.1 < 2 * n ∧ (Q u).1.2 < 2 * n ∧
      (Q u).2.1 < 2 * n ∧ (Q u).2.2 < 2 * n) ∧ (∀ u, proper (Q u) = proper (P u)) ∧
      ∀ u v, apart (Q u) (Q v) = apart (P u) (P v) ∧ touch (Q u) (Q v) = touch (P u) (P v) := by
  obtain ⟨f, hf, fx⟩ := ranks (fun u => (P u).1.1) (fun u => (P u).2.1)
  obtain ⟨g, hg, gy⟩ := ranks (fun u => (P u).1.2) (fun u => (P u).2.2)
  refine ⟨fun u => ((f (P u).1.1, g (P u).1.2), (f (P u).2.1, g (P u).2.2)),
    fun u => ⟨(hf u).1, (hg u).1, (hf u).2, (hg u).2⟩, fun u => ?_, fun u v => ?_⟩
  · simp only [proper, (fx u u).1, (fx u u).2.2.1, (gy u u).1, (gy u u).2.2.1]
  · simp only [apart, overlap, touch, (fx u v).1, (fx v u).1, (gy u v).1, (gy v u).1,
      (fx u u).2.2.1, (fx v v).2.2.1, (gy u u).2.2.1, (gy v v).2.2.1, (fx u v).2.2.2,
      (gy u v).2.2.2, (fx u v).2.1, (fx v u).2.1, (gy u v).2.1, (gy v u).2.1, and_self]

/-! ### Certificate rows and bit-string operations -/

-- Each row is ((vertex, slot), segment). Duplicate rows are harmless: we can choose any
-- representative of each vertex, since the checks compare every two different vertices.
abbrev Row := (ℕ × ℕ) × Seg
-- Bit strings, the alphabet of the verifiers.
abbrev Bits := List Bool

-- The edge `e` joins `u` and `v`, in either orientation.
def joins (u v : ℕ) (e : ℕ × ℕ) : Bool :=
  (decide (u = e.1) && decide (v = e.2)) || (decide (u = e.2) && decide (v = e.1))

private def compatible (k : ℕ) (r s : Row) (linked : Bool) : Bool :=
  decide (r.1.1 = s.1.1) ||
    (apart r.2 s.2 && (touch r.2 s.2 == linked) &&
      (decide (r.1.2 < k) || !decide (r.1.2 = s.1.2)) &&
      !(linked && decide (r.1.2 < k) && decide (s.1.2 < k)))

-- Read a pair of naturals from a framed bit string.
def point (b : Bits) := (decodeNat (firstFrame b), decodeNat (afterFrame b))

-- Read a row `((vertex, slot), segment)` from a framed bit string.
def row (b : Bits) : Row :=
  (point (firstFrame b), point (firstFrame (afterFrame b)), point (afterFrame (afterFrame b)))

-- Read two framed rows and test whether the encoded edge joins their vertices.
def joinsRaw (rs e : Bits) : Bool :=
  joins (row (firstFrame rs)).1.1 (row (afterFrame rs)).1.1 (point e)

-- The row `r` belongs to the vertex coded by `v`.
def present (v r : Bits) : Bool := decide (decodeNat v = (row r).1.1)

-- Both endpoints of the edge `e` have a row in `w`.
def represented (w e : Bits) : Bool :=
  anyF present (firstFrame e) w && anyF present (afterFrame e) w

-- Check simplicity by running the graph coloring verifier with the identity coloring:
-- the two colors for each edge are its endpoints, so the edge field itself is the witness.
def simple (n es : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit n ++ (delimit es ++ n)) es

-- Some row of `rs` belongs to the vertex `u`.
def Listed (rs : List Row) (u : ℕ) : Prop := ∃ r ∈ rs, u = r.1.1

open GraphColoring.Verification in
-- `simple` checks that the edge list describes a simple graph on `Fin n`.
theorem simple_iff {n k : ℕ} {es : List (ℕ × ℕ)} {a b : Bits}
    (ha : bitDecode a = some n) (hb : bitDecode b = some es) :
    simple a b = true ↔ GraphColoring.WellFormed (n, es, k) := by
  have hd : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit a ++ (delimit b ++ a)) = some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, ha, hb, Option.map_some]
  simp only [simple, gcCheck, hd, hb]
  refine ⟨fun h => (sound h).1, fun ⟨hnd, hw⟩ => ?_⟩
  have hr : recs es es = es.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using recs_map es id
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, fun e he => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hw e he
    exact ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
  · refine List.Pairwise.imp_of_mem ?_ hnd
    intro e f he hf hne
    rw [pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    exact (hw e he).2.2.2 ((show f = (e.2, e.1) from Prod.ext h.2.symm h.1.symm) ▸ hf)

-- `point` reads a decoded pair.
theorem point_eq {x : Bits} {p : ℕ × ℕ} (h : bitDecode x = some p) : point x = p := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

-- `row` reads a decoded row.
theorem row_eq {x : Bits} {r : Row} (h : bitDecode x = some r) : row x = r := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  exact Prod.ext (point_eq h₁) (Prod.ext (point_eq h₃) (point_eq h₄))

-- `represented` checks that both endpoints of a decoded edge have rows.
theorem represented_iff {w b : Bits} {rs : List Row} {e : ℕ × ℕ}
    (hw : bitDecode w = some rs) (he : bitDecode b = some e) :
    represented w b = true ↔ Listed rs e.1 ∧ Listed rs e.2 := by
  have h (v : Bits) : anyF present v w = true ↔ Listed rs (decodeNat v) := by
    rw [anyF_decode hw (Q := fun r => decide (decodeNat v = r.1.1))
      (fun x r hx => by rw [present, row_eq hx])]
    simp only [List.any_eq_true, decide_eq_true_eq, Listed]
  rw [represented, Bool.and_eq_true, h, h, ← point_eq he]
  rfl

/-! ### The verifier on decoded instances and certificates -/

private def Valid (i : IndependentSetBZeroCPGInstance) (rs : List Row) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧
    (∀ e ∈ i.2.1, Listed rs e.1 ∧ Listed rs e.2) ∧
    ∀ r ∈ rs, proper r.2 ∧ r.1.2 < i.1 ∧
      ∀ s ∈ rs, compatible i.2.2 r s (i.2.1.any (joins r.1.1 s.1.1))

private def check (z : IndependentSetBZeroCPGInstance × List Row) : Bool :=
  let i := z.1
  let rs := z.2
  decide (i.2.1.dedup = i.2.1) &&
    (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
      !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ i.2.1)) &&
    decide (0 < i.2.2) && !decide (i.1 < i.2.2) &&
    (i.2.1.all fun e => (rs.any fun r => decide (e.1 = r.1.1)) &&
      (rs.any fun r => decide (e.2 = r.1.1))) &&
    rs.all fun r => proper r.2 && decide (r.1.2 < i.1) &&
      rs.all fun s => compatible i.2.2 r s (i.2.1.any fun e => joins r.1.1 s.1.1 e)

private theorem check_iff (i : IndependentSetBZeroCPGInstance) (rs : List Row) :
    check (i, rs) = true ↔ Valid i rs := by
  simp only [check, Valid, Listed, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.dedup_eq_self,
    not_lt, ne_eq, and_assoc]

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [proper, compatible, apart, overlap, touch, joins, Bool.beq_eq_decide_eq]
  fun_prop

/-! ### Soundness, including vertices missing from the list -/

-- Some edge joins two distinct vertices exactly when they are adjacent in the graph.
theorem linked_iff {i : IndependentSetBZeroCPGInstance} {u v : Fin i.1} (hne : u ≠ v) :
    i.2.1.any (joins u v) = true ↔ (Graph i).Adj u v := by
  rw [List.any_eq_true, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  simp only [joins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, ⟨h, k⟩ | ⟨h, k⟩⟩
    · exact ⟨hne, Or.inl ((Prod.ext h k : (u.val, v.val) = e).symm ▸ he)⟩
    · exact ⟨hne, Or.inr ((Prod.ext k h : (v.val, u.val) = e).symm ▸ he)⟩
  · rintro ⟨-, h | h⟩
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

private theorem compatible_iff {r s : Row} (hne : r.1.1 ≠ s.1.1) (k : ℕ) (b : Bool) :
    compatible k r s b = true ↔ apart r.2 s.2 ∧ (touch r.2 s.2 = true ↔ b = true) ∧
      (k ≤ r.1.2 → r.1.2 ≠ s.1.2) ∧ (b = true → r.1.2 < k → s.1.2 < k → False) := by
  simp only [compatible, Bool.or_eq_true, decide_eq_true_eq, hne, false_or, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true]
  grind

private theorem apart_of_no_touch {p q : Seg} (h : touch p q ≠ true) : apart p q = true := by
  simp only [ne_eq, touch, apart, overlap, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  omega

private theorem valid_sound {i : IndependentSetBZeroCPGInstance} {rs : List Row}
    (h : Valid i rs) : WellFormed i ∧ IndependentSetBZeroCPGFeasible i := by
  classical
  obtain ⟨hw, hk, hkn, he, hr⟩ := h
  let top := rs.toFinset.sup (fun r => r.2.2.2) + 1
  have below (r : Row) (h : r ∈ rs) : r.2.2.2 < top :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun r : Row => r.2.2.2) (List.mem_toFinset.mpr h))
  have fill (u : Fin i.1) : ∃ r : Row, u.val = r.1.1 ∧ proper r.2 ∧ r.1.2 < i.1 ∧
      (Listed rs u → r ∈ rs) ∧
      (¬Listed rs u → r.1.2 = 0 ∧ r.2 = ((u.val, top), (u.val, top + 1))) := by
    by_cases hu : Listed rs u
    · obtain ⟨r, hm, eq⟩ := id hu
      exact ⟨r, eq, (hr r hm).1, (hr r hm).2.1, fun _ => hm, fun hn => (hn hu).elim⟩
    · exact ⟨((u.val, 0), (u.val, top), (u.val, top + 1)), rfl, by simp [proper],
        Nat.zero_lt_of_lt u.isLt, fun h => (hu h).elim, fun _ => ⟨rfl, rfl⟩⟩
  choose R hR using fill
  have listed {u v : Fin i.1} (h : (Graph i).Adj u v) : Listed rs u ∧ Listed rs v := by
    rcases h.2 with huv | hvu
    · exact he _ huv
    · exact (he _ hvu).symm
  have noTouch {u v : Fin i.1} (hu : ¬Listed rs u) (hne : u ≠ v) :
      touch (R u).2 (R v).2 ≠ true := by
    rw [((hR u).2.2.2.2 hu).2]
    by_cases hv : Listed rs v
    · have hlt := below _ ((hR v).2.2.2.1 hv)
      simp [touch, hlt]
    · rw [((hR v).2.2.2.2 hv).2]
      have hne' := mt Fin.ext hne
      simp only [ne_eq, touch, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
  have pair {u v : Fin i.1} (hne : u ≠ v) (hu : Listed rs u) (hv : Listed rs v) :
      apart (R u).2 (R v).2 ∧ (touch (R u).2 (R v).2 = true ↔ (Graph i).Adj u v) ∧
      (i.2.2 ≤ (R u).1.2 → (R u).1.2 ≠ (R v).1.2) ∧
      ((Graph i).Adj u v → (R u).1.2 < i.2.2 → (R v).1.2 < i.2.2 → False) := by
    have hne' : (R u).1.1 ≠ (R v).1.1 := by
      rw [← (hR u).1, ← (hR v).1]
      exact mt Fin.ext hne
    have hc := (hr _ ((hR u).2.2.2.1 hu)).2.2 _ ((hR v).2.2.2.1 hv)
    rw [compatible_iff hne', ← (hR u).1, ← (hR v).1, linked_iff hne] at hc
    exact hc
  have shape (u) := (hR u).2.1
  have geom (u v : Fin i.1) (hne : u ≠ v) :
      apart (R u).2 (R v).2 ∧ (touch (R u).2 (R v).2 = true ↔ (Graph i).Adj u v) := by
    by_cases h : Listed rs u ∧ Listed rs v
    · exact ⟨(pair hne h.1 h.2).1, (pair hne h.1 h.2).2.1⟩
    have hn : touch (R u).2 (R v).2 ≠ true := by
      by_cases hu : Listed rs u
      · rw [ne_eq, touch_iff (shape u) (shape v), Set.inter_comm, ← touch_iff (shape v) (shape u)]
        exact noTouch (fun hv => h ⟨hu, hv⟩) hne.symm
      · exact noTouch hu hne
    exact ⟨apart_of_no_touch hn, iff_of_false hn (fun hadj => h (listed hadj))⟩
  have hg : IsBZeroCPG (Graph i) :=
    ⟨fun u => (R u).2, fun u => (proper_iff _).mp (shape u),
      fun u v h => (apart_iff (shape u) (shape v)).mp (geom u v h).1,
      fun u v h => (geom u v h).2.symm.trans (touch_iff (shape u) (shape v))⟩
  let C := Finset.univ.filter fun u => i.2.2 ≤ (R u).1.2
  have memC {u} : u ∈ C ↔ i.2.2 ≤ (R u).1.2 := by simp [C]
  have active {u} (h : u ∈ C) : Listed rs u := by
    by_contra hu
    have hc := memC.mp h
    rw [((hR u).2.2.2.2 hu).1] at hc
    exact hk.not_ge hc
  have hcard : C.card ≤ (Finset.Ico i.2.2 i.1).card := by
    apply Finset.card_le_card_of_injOn (fun u => (R u).1.2)
    · exact fun u hu => Finset.mem_Ico.mpr ⟨memC.mp hu, (hR u).2.2.1⟩
    · intro u hu v hv huv
      by_contra hne
      exact (pair hne (active hu) (active hv)).2.2.1 (memC.mp hu) huv
  refine ⟨⟨hw, hg, hk, hkn⟩, Cᶜ, ?_, ?_⟩
  · rw [Nat.card_Ico] at hcard
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  · intro u hu v hv hne hadj
    have hh := listed hadj
    exact (pair hne hh.1 hh.2).2.2.2 hadj
      (lt_of_not_ge (mt memC.mpr (Finset.mem_compl.mp hu)))
      (lt_of_not_ge (mt memC.mpr (Finset.mem_compl.mp hv)))

/-! ### Building a short witness -/

-- Size bounds on a row: vertex and slot below `n`, coordinates below `2 * n`.
def Small (n : ℕ) (r : Row) : Prop :=
  r.1.1 < n ∧ r.1.2 < n ∧ r.2.1.1 < 2 * n ∧ r.2.1.2 < 2 * n ∧
    r.2.2.1 < 2 * n ∧ r.2.2.2 < 2 * n

-- Slots below `k` mark the members of `s`; the other vertices get distinct slots in `[k, n)`.
theorem slots {n k : ℕ} (s : Finset (Fin n)) (hk : 0 < k) (hs : k ≤ s.card) :
    ∃ f : Fin n → ℕ, (∀ u, f u < n) ∧ (∀ u, f u < k ↔ u ∈ s) ∧
      ∀ u v, u ≠ v → k ≤ f u → f u ≠ f v := by
  let e := (sᶜ.orderIsoOfFin rfl).symm
  let f (u : Fin n) := if h : u ∈ sᶜ then k + (e ⟨u, h⟩).val else 0
  have low (u) : f u < k ↔ u ∈ s := by
    by_cases h : u ∈ sᶜ
    · simp [f, Finset.mem_compl.mp h]
    · simp [f, hk, not_not.mp (mt Finset.mem_compl.mpr h)]
  refine ⟨f, fun u => ?_, low, fun u v hne hu huv => ?_⟩
  · by_cases h : u ∈ sᶜ
    · have he := (e ⟨u, h⟩).isLt
      have hc : sᶜ.card = n - s.card := by rw [Finset.card_compl, Fintype.card_fin]
      simp only [f, dite_eq_left h]
      omega
    · simp only [f, dite_eq_right h]
      exact Nat.zero_lt_of_lt u.isLt
  · have h₁ := Finset.mem_compl.mpr (mt (low u).mpr hu.not_gt)
    have h₂ := Finset.mem_compl.mpr (mt (low v).mpr (huv ▸ hu : k ≤ f v).not_gt)
    simp only [f, dite_eq_left h₁, dite_eq_left h₂] at huv
    exact hne (congrArg Subtype.val (e.injective (Fin.ext (Nat.add_left_cancel huv))))

private theorem valid_complete {i : IndependentSetBZeroCPGInstance} (hw : WellFormed i)
    (hf : IndependentSetBZeroCPGFeasible i) :
    ∃ rs : List Row, Valid i rs ∧ rs.length = 2 * i.2.1.length ∧ ∀ r ∈ rs, Small i.1 r := by
  obtain ⟨he, ⟨P, hp, hd, ha⟩, hk, hkn⟩ := hw
  obtain ⟨s, hs, hi⟩ := hf
  obtain ⟨f, hfn, hfs, hfi⟩ := slots s hk hs
  obtain ⟨Q, hq, hpq, ht⟩ := compress P
  let R (u : Fin i.1) : Row := ((u.val, f u), Q u)
  let left (e : {e // e ∈ i.2.1}) : Fin i.1 := ⟨e.val.1, (he.2 _ e.property).1⟩
  let right (e : {e // e ∈ i.2.1}) : Fin i.1 := ⟨e.val.2, (he.2 _ e.property).2.1⟩
  let vs := i.2.1.attach.map left ++ i.2.1.attach.map right
  have shape (u) : proper (P u) := (proper_iff _).mpr (hp u)
  refine ⟨vs.map R, ⟨he, hk, hkn, ?_, ?_⟩, ?_, ?_⟩
  · intro e h
    have hm : (⟨e, h⟩ : {e // e ∈ i.2.1}) ∈ i.2.1.attach := List.mem_attach _ _
    exact ⟨⟨R (left ⟨e, h⟩), List.mem_map_of_mem
      (List.mem_append_left _ (List.mem_map_of_mem hm)), rfl⟩,
      ⟨R (right ⟨e, h⟩), List.mem_map_of_mem
      (List.mem_append_right _ (List.mem_map_of_mem hm)), rfl⟩⟩
  · intro r hr
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨(hpq u).trans (shape u), hfn u, fun t h => ?_⟩
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
    by_cases huv : u = v
    · simp [compatible, huv]
    rw [compatible_iff (show (R u).1.1 ≠ (R v).1.1 from mt Fin.ext huv)]
    dsimp only [R]
    rw [(ht u v).1, (ht u v).2, linked_iff huv, touch_iff (shape u) (shape v)]
    exact ⟨(apart_iff (shape u) (shape v)).mpr (hd u v huv), (ha u v huv).symm,
      hfi u v huv, fun h hu hv => hi ((hfs u).mp hu) ((hfs v).mp hv) huv h⟩
  · simp [vs, two_mul]
  · intro r hr
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨u.isLt, hfn u, hq u⟩

private theorem row_length {n : ℕ} {r : Row} (hr : Small n r) :
    (bitEncode r).length ≤ 15 * n.size + 16 := by
  have bound {a : ℕ} (h : a < 2 * n) : a.size ≤ n.size + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self n
    omega
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hr
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  have := Nat.size_le_size h₁.le
  have := Nat.size_le_size h₂.le
  have := bound h₃
  have := bound h₄
  have := bound h₅
  have := bound h₆
  omega

-- The encoding length of a list of small rows, two per edge.
theorem certificate_length {x : Bits} {i : IndependentSetBZeroCPGInstance}
    (hx : bitDecode x = some i) {rs : List Row} (hlen : rs.length = 2 * i.2.1.length)
    (hb : ∀ r ∈ rs, Small i.1 r) :
    (bitEncode rs).length ≤ (Polynomial.C 64 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have hl := PolyRaw.length_encode_list_le rs (15 * i.1.size + 16) fun r hr =>
    row_length (hb r hr)
  have hn : i.1.size ≤ x.length + 1 := by
    have he : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    refine (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans ?_
    have := length_frames x
    omega
  have hm : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  refine hl.trans ((Nat.mul_le_mul (show rs.length ≤ 2 * x.length by omega)
    (show 2 * (15 * i.1.size + 16) + 1 ≤ 30 * (x.length + 1) + 33 by omega)).trans ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

/-- **INDEPENDENT SET on B₀-CPG graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem independentSetBZeroCPG_mem_NP :
    independentSetBZeroCPGDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ IndependentSetBZeroCPGFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list hc) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hd) polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc hc)))
    (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd)))
    ?_ polyCheck (fun i rs h => valid_sound ((check_iff i rs).mp h))
    (Polynomial.C 64 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := IndependentSetBZeroCPGInstance) x <;>
      simp [independentSetBZeroCPGDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨rs, h, hl, hb⟩ := valid_complete hw hf
    exact ⟨rs, (check_iff i rs).mpr h, certificate_length (bitDecode_bitEncode i) hl hb⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetBZeroCPG
