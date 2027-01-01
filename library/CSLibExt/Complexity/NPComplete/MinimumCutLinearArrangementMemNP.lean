/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM CUT LINEAR ARRANGEMENT belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT44] MINIMUM CUT
LINEAR ARRANGEMENT (credited there to F. Gavril, "Some NP-complete problems on
graphs", Proc. 11th Conference on Information Sciences and Systems, Johns
Hopkins University (1977), 91-95);
B. Monien and I. H. Sudborough, "Min cut is NP-complete for edge weighted
trees", Theoretical Computer Science 58 (1988), 209-229,
doi:10.1016/0304-3975(88)90028-X (NP-complete already for planar graphs of
maximum degree three).
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.InducedPathMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement

/-!
# MINIMUM CUT LINEAR ARRANGEMENT belongs to NP

INSTANCE: a graph `G = (V, E)` and a positive integer `K`. QUESTION: is there a one-to-one
function `f : V → {1, 2, ..., |V|}` such that for all `i`, `1 ≤ i < |V|`,
`|{{u, v} ∈ E : f(u) ≤ i < f(v)}| ≤ K`? (This is the cutwidth problem.)

The vertices are `0, ..., n - 1` and the edges are given as a list of unordered pairs, one entry
per edge. A one-to-one `f : V → {1, ..., |V|}` is a bijection. As in
`WantedExt.Complexity.NPComplete.MinimumLinearArrangementWanted`, it is represented by a list
`perm` that is a permutation of `0, ..., n - 1`: vertex `v` sits at position `perm.idxOf v`, and
`f(v) = perm.idxOf v + 1`. The cut at `i` (`1 ≤ i < |V|`) is the cut after position `j = i - 1`
(`j + 1 < n`), and `f(u) ≤ i < f(v)` becomes `perm.idxOf u ≤ j < perm.idxOf v`. An edge
`{u, v}` is cut when one of its endpoints is at a position `≤ j` and the other at a position
`> j`; since the edge is unordered, both orientations of the list entry are tested. Under
`WellFormed` the edge list has one entry per edge, so the filtered list's length is the number
of cut edges.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The binary vertex count can be exponential in the input length. The certificate records only
edge endpoints, their positions and a covering list of at most `K` edges for the cut after
each recorded position. The verifier checks the partial permutation and the covers by bounded
quantification over the input and certificate lists, without enumerating isolated vertices.
-/

/-- An instance: vertex count `n` (vertices `0, ..., n - 1`), edge list, bound `K`. -/
abbrev MinimumCutLinearArrangementInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- Well-formedness of an instance: the edge list describes a simple graph on `0, ..., n - 1`
(no duplicate edges in either orientation, no self-loops, endpoints in range), and `0 < K`. -/
def WellFormed (i : MinimumCutLinearArrangementInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2

/-- A one-to-one numbering of the vertices, given by the positions in a permutation `perm` of
`0, ..., n - 1`, such that for every cut position `j` with `j + 1 < n` at most `K` entries
`(u, v)` of the edge list have one endpoint at a position `≤ j` and the other at a position
`> j`; a vertex not in `perm` has position `n`. Entries are counted, so `(0, 1)` and `(1, 0)`
count twice; on a simple edge list, which well-formedness checks, this counts edges. -/
def MinimumCutLinearArrangementFeasible (i : MinimumCutLinearArrangementInstance) : Prop :=
  ∃ perm : List ℕ, perm.Perm (List.range i.1) ∧
    ∀ j, j + 1 < i.1 →
      (i.2.1.filter fun e => (perm.idxOf e.1 ≤ j ∧ j < perm.idxOf e.2) ∨
        (perm.idxOf e.2 ≤ j ∧ j < perm.idxOf e.1)).length ≤ i.2.2

open Classical in
/-- MINIMUM CUT LINEAR ARRANGEMENT as a decision problem over bitstrings. -/
noncomputable def minimumCutLinearArrangementDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimumCutLinearArrangementInstance) x with
  | some i => decide (WellFormed i ∧ MinimumCutLinearArrangementFeasible i)
  | none => false

private abbrev Row := ℕ × ℕ × List (ℕ × ℕ)
private abbrev Certificate := List Row

private def check (i : MinimumCutLinearArrangementInstance) (c : Certificate) : Prop :=
  WellFormed i ∧
  (∀ r ∈ c, r.1 < i.1 ∧ r.2.1 < i.1 ∧ r.2.2.length ≤ i.2.2 ∧
    ∀ s ∈ c, (r.1 = s.1 ↔ r.2.1 = s.2.1)) ∧
  ∀ e ∈ i.2.1, ∃ u ∈ c, ∃ v ∈ c, u.1 = e.1 ∧ v.1 = e.2 ∧
    ∀ r ∈ c, ((u.2.1 ≤ r.2.1 ∧ r.2.1 < v.2.1) ∨ (v.2.1 ≤ r.2.1 ∧ r.2.1 < u.2.1)) →
      ∃ a ∈ r.2.2, a.1 = e.1 ∧ a.2 = e.2

-- Complete the partial position-to-vertex injection, filling gaps with isolated vertices.
private theorem extend_rows {i : MinimumCutLinearArrangementInstance} {c : Certificate}
    (h : check i c) : ∃ p : List ℕ, p.Perm (List.range i.1) ∧ ∀ r ∈ c, p.idxOf r.1 = r.2.1 := by
  classical
  let s : Set (Fin i.1) := {j | ∃ r ∈ c, r.2.1 = j.val}
  let f : Fin i.1 → ℕ := fun j => if hj : j ∈ s then hj.choose.1 else 0
  have hf (j : Fin i.1) (r : Row) (hr : r ∈ c) (he : r.2.1 = j.val) : f j = r.1 := by
    have hj : j ∈ s := ⟨r, hr, he⟩
    rw [show f j = hj.choose.1 from dite_eq_left hj]
    exact ((h.2.1 _ hj.choose_spec.1).2.2.2 r hr).mpr (hj.choose_spec.2.trans he.symm)
  have hm : Set.MapsTo f s (Finset.range i.1) := by
    rintro j ⟨r, hr, he⟩
    rw [hf j r hr he]
    exact Finset.mem_range.mpr (h.2.1 _ hr).1
  have hi : Set.InjOn f s := by
    rintro j ⟨r, hr, he⟩ k ⟨t, ht, he'⟩ hjk
    rw [hf j r hr he, hf k t ht he'] at hjk
    exact Fin.ext (he.symm.trans ((((h.2.1 r hr).2.2.2 t ht).mp hjk).trans he'))
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (by simp) hm hi
  let p := List.ofFn fun j => (g j).val
  have hn : p.Nodup := List.nodup_ofFn.mpr (Subtype.val_injective.comp g.injective)
  refine ⟨p, (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr ?_, ?_⟩
  · intro v
    rw [List.mem_range, List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩
      exact Finset.mem_range.mp (g j).property
    · intro hv
      obtain ⟨j, hj⟩ := g.surjective ⟨v, Finset.mem_range.mpr hv⟩
      exact ⟨j, congrArg Subtype.val hj⟩
  · intro r hr
    let j : Fin i.1 := ⟨r.2.1, (h.2.1 r hr).2.1⟩
    have hj : j ∈ s := ⟨r, hr, rfl⟩
    have hl : r.2.1 < p.length := by simpa only [p, List.length_ofFn] using (h.2.1 r hr).2.1
    have he : p[r.2.1] = r.1 := by
      rw [List.getElem_ofFn]
      exact (hg j hj).trans (hf j r hr rfl)
    simpa only [he] using hn.idxOf_getElem r.2.1 hl

private def cut (p : List ℕ) (es : List (ℕ × ℕ)) (j : ℕ) :=
  es.filter fun e => (p.idxOf e.1 ≤ j ∧ j < p.idxOf e.2) ∨ (p.idxOf e.2 ≤ j ∧ j < p.idxOf e.1)

private theorem mem_cut {p : List ℕ} {es : List (ℕ × ℕ)} {j : ℕ} {e : ℕ × ℕ} :
    e ∈ cut p es j ↔ e ∈ es ∧
      ((p.idxOf e.1 ≤ j ∧ j < p.idxOf e.2) ∨ (p.idxOf e.2 ≤ j ∧ j < p.idxOf e.1)) := by
  simp only [cut, List.mem_filter, decide_eq_true_eq]

private theorem sound {i : MinimumCutLinearArrangementInstance} {c : Certificate}
    (h : check i c) : MinimumCutLinearArrangementFeasible i := by
  obtain ⟨p, hp, hrank⟩ := extend_rows h
  refine ⟨p, hp, fun j _ => ?_⟩
  change (cut p i.2.1 j).length ≤ i.2.2
  let s := c.toFinset.filter fun r => r.2.1 ≤ j
  have endpoints (e) (he : e ∈ cut p i.2.1 j) : ∃ u ∈ s, ∀ r ∈ c, u.2.1 ≤ r.2.1 →
      r.2.1 ≤ j → e ∈ r.2.2 := by
    obtain ⟨he', hc⟩ := mem_cut.mp he
    obtain ⟨u, hu, v, hv, h₁, h₂, hcov⟩ := h.2.2 e he'
    rw [← h₁, ← h₂, hrank u hu, hrank v hv] at hc
    have cover (r) (hr : r ∈ c) (hx : (u.2.1 ≤ r.2.1 ∧ r.2.1 < v.2.1) ∨
        (v.2.1 ≤ r.2.1 ∧ r.2.1 < u.2.1)) : e ∈ r.2.2 := by
      obtain ⟨a, ha, ha₁, ha₂⟩ := hcov r hr hx
      rwa [← Prod.ext ha₁ ha₂]
    rcases hc with h' | h'
    · exact ⟨u, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, h'.1⟩,
        fun r hr hle hj => cover r hr (.inl ⟨hle, hj.trans_lt h'.2⟩)⟩
    · exact ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, h'.1⟩,
        fun r hr hle hj => cover r hr (.inr ⟨hle, hj.trans_lt h'.2⟩)⟩
  -- Every edge crossing j also crosses the last recorded position at or before j.
  by_cases hs : s.Nonempty
  · obtain ⟨r, hr, hmax⟩ := s.exists_max_image (fun a => a.2.1) hs
    obtain ⟨hr', hj⟩ := Finset.mem_filter.mp hr
    have hm := List.mem_toFinset.mp hr'
    refine le_trans (List.Nodup.length_le_of_subset (h.1.1.1.filter _) ?_)
      (h.2.1 r hm).2.2.1
    intro e he
    obtain ⟨u, hu, hc⟩ := endpoints e he
    exact hc r hm (hmax u hu) hj
  · have hz : cut p i.2.1 j = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => by
      obtain ⟨u, hu, -⟩ := endpoints e he
      exact hs ⟨u, hu⟩
    simp [hz]

private def witness (p : List ℕ) (es : List (ℕ × ℕ)) : Certificate :=
  (es.map Prod.fst ++ es.map Prod.snd).map fun v => (v, p.idxOf v, cut p es (p.idxOf v))

private theorem complete {i : MinimumCutLinearArrangementInstance} (hw : WellFormed i)
    {p : List ℕ} (hp : p.Perm (List.range i.1))
    (hc : ∀ j, j + 1 < i.1 → (cut p i.2.1 j).length ≤ i.2.2) :
    check i (witness p i.2.1) := by
  have mem (v : ℕ) (hv : v < i.1) : v ∈ p := hp.mem_iff.mpr (List.mem_range.mpr hv)
  have lt (v : ℕ) (hv : v < i.1) : p.idxOf v < i.1 := by
    simpa only [hp.length_eq, List.length_range] using List.idxOf_lt_length_iff.mpr (mem v hv)
  have bound (j : ℕ) : (cut p i.2.1 j).length ≤ i.2.2 := by
    by_cases hj : j + 1 < i.1
    · exact hc j hj
    have hz : cut p i.2.1 j = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => by
      obtain ⟨he', h⟩ := mem_cut.mp he
      have ha := lt e.1 (hw.1.2 e he').1
      have hb := lt e.2 (hw.1.2 e he').2.1
      omega
    simp [hz]
  refine ⟨hw, ?_, ?_⟩
  · intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have hv' : v < i.1 := by
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (hw.1.2 e he).1
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (hw.1.2 e he).2.1
    refine ⟨hv', lt v hv', bound _, fun s hs => ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hs
    exact (List.idxOf_inj (mem v hv')).symm
  · intro e he
    refine ⟨_, List.mem_map.mpr ⟨e.1, List.mem_append.mpr (.inl (List.mem_map_of_mem he)), rfl⟩,
      _, List.mem_map.mpr ⟨e.2, List.mem_append.mpr (.inr (List.mem_map_of_mem he)), rfl⟩,
      rfl, rfl, fun r hr hx => ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨e, mem_cut.mpr ⟨he, hx⟩, rfl, rfl⟩

/-! ### Polynomial-time tests on decoded fields -/

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open DecodedInputTests

-- The identity coloring with n colors checks exactly the simple-graph conditions, even for n = 0.
private theorem identity_coloring (n : ℕ) (es : List (ℕ × ℕ)) :
    GraphColoring.Verification.ok n n es es = true ↔ GraphColoring.WellFormed (n, es, n) :=
  ⟨fun h => (GraphColoring.Verification.sound h).1, InducedPath.ok_self⟩

private theorem test_check : Checks (fun q : MinimumCutLinearArrangementInstance × Certificate =>
    check q.1 q.2) := by
  have i : Reads (fun q : MinimumCutLinearArrangementInstance × Certificate => q.1) :=
    Reads.self.fst
  have edges := Checks.colour i.fst i.snd.fst i.snd.fst
  simp only [identity_coloring] at edges
  unfold check
  apply Checks.and (edges.and (Checks.lt (Reads.const 0) i.snd.snd))
  -- The remaining clauses only compare fields and lengths inside bounded quantifiers.
  simp only [iff_iff_implies_and_implies]
  repeat' first
    | apply Checks.and
    | apply Checks.or
    | apply Checks.all
    | apply Checks.any
    | apply Checks.imp
    | apply Checks.eq
    | apply Checks.lt
    | apply Checks.lengthLe
    | apply Decoded.Reads.le
    | exact Reads.self
    | apply Reads.fst
    | apply Reads.snd

/-! ### Certificate size -/

-- Each cover is a sublist of the edge list. Its entries use the binary size of n, not n.
private theorem witness_length {x : List Bool} {i : MinimumCutLinearArrangementInstance}
    (hx : bitDecode x = some i) {p : List ℕ} (h : check i (witness p i.2.1)) :
    (bitEncode (witness p i.2.1)).length ≤ 64 * (x.length + 1) ^ 3 := by
  have hm := decoded_middle_list_length_le hx
  have hn : i.1.size ≤ x.length + 1 := by
    have hb := (decode_pair_fields hx).1
    rw [← (Option.some.inj hb : Computability.decodeNat (firstFrame x) = i.1),
      ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    have := length_frames x
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by omega)
  let B := x.length * (2 * (3 * (x.length + 1) + 1) + 1)
  have hcover (j : ℕ) : (bitEncode (cut p i.2.1 j)).length ≤ B := by
    refine le_trans (length_bitEncode_list_le (m := 3 * (x.length + 1) + 1) ?_)
      (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans hm))
    intro e he
    have he' := h.1.1.2 e (mem_cut.mp he).1
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have hu := Nat.size_le_size he'.1.le
    have hv := Nat.size_le_size he'.2.1.le
    omega
  let D := 4 * (x.length + 1) + 2 + B
  have hrow (r : Row) (hr : r ∈ witness p i.2.1) : (bitEncode r).length ≤ D := by
    have hu := Nat.size_le_size (h.2.1 r hr).1.le
    have hv := Nat.size_le_size (h.2.1 r hr).2.1.le
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, D]
    dsimp only at hu hv
    have := hcover (p.idxOf v)
    omega
  refine (length_bitEncode_list_le hrow).trans ?_
  have hl : (witness p i.2.1).length ≤ 2 * x.length := by
    simp only [witness, List.length_map, List.length_append, two_mul]
    exact Nat.add_le_add hm hm
  refine (Nat.mul_le_mul_right _ hl).trans ?_
  unfold D B
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **MINIMUM CUT LINEAR ARRANGEMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumCutLinearArrangement_mem_NP :
    minimumCutLinearArrangementDec ∈ Cslib.Complexity.NP := by
  classical
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable MinimumCutLinearArrangementInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs polyDecodable_nat)
  have hc : PolyDecodable Certificate := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat pairs))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MinimumCutLinearArrangementFeasible i)
    hi hc (Polynomial.C 64 * (Polynomial.X + 1) ^ 3) (fun x => ?_) test_check
    (fun _ _ h => ⟨h.1, sound h⟩) ?_
  · cases hx : bitDecode (α := MinimumCutLinearArrangementInstance) x <;>
      simp [minimumCutLinearArrangementDec, hx]
  · rintro x i hx ⟨hw, p, hp, hc⟩
    have h := complete hw hp hc
    exact ⟨_, h, by simpa using witness_length hx h⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
