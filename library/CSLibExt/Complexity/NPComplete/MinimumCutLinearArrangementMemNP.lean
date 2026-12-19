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

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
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

/-! ### Polynomial-time tests on decoded fields

`Reads` permits noncanonical representations. A `Tests` witness need only be correct on
successful decodes; the top-level verifier separately rejects malformed inputs and certificates.
-/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Computability (decodeNat)

section Tests

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧
    ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Tests (P : α → Prop) : Prop :=
  ∃ t : List Bool → Bool, IsPolyTime t ∧ ∀ x a, bitDecode x = some a → (t x = true ↔ P a)

private theorem Reads.self : Reads (fun a : α => a) :=
  ⟨_, isPolyTime_dup.comp isPolyTime_fst, fun _ _ h => h⟩

private theorem Reads.fst {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun x a h => (decode_pair_fields (he x a h)).1⟩

private theorem Reads.snd {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun x a h => (decode_pair_fields (he x a h)).2⟩

private theorem Reads.nat {f : α → ℕ} (hf : Reads f) :
    ∃ g : List Bool → List Bool, IsPolyTime g ∧
      ∀ x a, bitDecode x = some a → decodeNat (g x) = f a := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨g, hg, fun x a h => Option.some.inj (he x a h)⟩

private theorem Tests.eqNat {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) := by
  obtain ⟨u, hu, eu⟩ := hf.nat
  obtain ⟨v, hv, ev⟩ := hg.nat
  exact ⟨_, polyNatEq hu hv, fun x a h => by simp only [eu x a h, ev x a h, decide_eq_true_eq]⟩

private theorem Tests.lt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a < g a) := by
  obtain ⟨u, hu, eu⟩ := hf.nat
  obtain ⟨v, hv, ev⟩ := hg.nat
  exact ⟨_, polyNatLt hu hv, fun x a h => by simp only [eu x a h, ev x a h, decide_eq_true_eq]⟩

private theorem Tests.lengthLE {f : α → List β} {g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => (f a).length ≤ g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg.nat
  refine ⟨_, polyNotB (polyFrameLt hv hu), fun x a h => ?_⟩
  simp [frameLt_decode (eu x a h), ev x a h]

private theorem Tests.combine {P Q : α → Prop} (hP : Tests P) (hQ : Tests Q)
    (op : Bool → Bool → Bool) (R : α → Prop)
    (hop : ∀ a b c, (b = true ↔ P a) → (c = true ↔ Q a) → (op b c = true ↔ R a)) : Tests R := by
  obtain ⟨t, ht, et⟩ := hP
  obtain ⟨u, hu, eu⟩ := hQ
  exact ⟨_, IsPolyTime.combine op ht hu, fun x a h => hop a _ _ (et x a h) (eu x a h)⟩

private theorem Tests.and {P Q : α → Prop} (hP : Tests P) (hQ : Tests Q) :
    Tests (fun a => P a ∧ Q a) :=
  hP.combine hQ Bool.and _ fun _ _ _ hp hq => by simp only [Bool.and_eq_true, hp, hq]

private theorem Tests.or {P Q : α → Prop} (hP : Tests P) (hQ : Tests Q) :
    Tests (fun a => P a ∨ Q a) :=
  hP.combine hQ Bool.or _ fun _ _ _ hp hq => by simp only [Bool.or_eq_true, hp, hq]

private theorem Tests.imp {P Q : α → Prop} (hP : Tests P) (hQ : Tests Q) :
    Tests (fun a => P a → Q a) :=
  hP.combine hQ (fun b c => !b || c) _ fun _ b c hp hq => by
    rw [← hp, ← hq]; cases b <;> simp

private theorem Tests.iff {P Q : α → Prop} (hP : Tests P) (hQ : Tests Q) :
    Tests (fun a => P a ↔ Q a) :=
  hP.combine hQ (· == ·) _ fun _ b c hp hq => by rw [← hp, ← hq, beq_iff_eq, Bool.eq_iff_iff]

private theorem Tests.le {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a ≤ g a) := by
  obtain ⟨t, ht, he⟩ := Tests.lt hg hf
  exact ⟨_, polyNotB ht, fun x a h => by simp [← not_lt, ← he x a h]⟩

private theorem decode_pack {x y : List Bool} {a : α} {b : β}
    (ha : bitDecode x = some a) (hb : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, q) => match bitDecode (α := α) p, bitDecode (α := β) q with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  simp only [undelimit_delimit, ha, hb]

private theorem Tests.all {f : α → List β} {P : α → β → Prop} (hf : Reads f)
    (hp : Tests (fun q : α × β => P q.1 q.2)) : Tests (fun a => ∀ b ∈ f a, P a b) := by
  classical
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨t, ht, et⟩ := hp
  have hid : IsPolyTime (fun x : List Bool => x) := isPolyTime_dup.comp isPolyTime_fst
  refine ⟨_, polyAllF (P := fun x y => t (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht) hid hu, fun x a h => ?_⟩
  rw [allF_decode (Q := fun b => decide (P a b)) (eu x a h) (fun y b hb => ?_)]
  · simp only [List.all_eq_true, decide_eq_true_eq]
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact et _ _ (decode_pack h hb)

private theorem Tests.any {f : α → List β} {P : α → β → Prop} (hf : Reads f)
    (hp : Tests (fun q : α × β => P q.1 q.2)) : Tests (fun a => ∃ b ∈ f a, P a b) := by
  classical
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨t, ht, et⟩ := hp
  have hid : IsPolyTime (fun x : List Bool => x) := isPolyTime_dup.comp isPolyTime_fst
  refine ⟨_, polyAnyF (P := fun x y => t (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht) hid hu, fun x a h => ?_⟩
  rw [anyF_decode (Q := fun b => decide (P a b)) (eu x a h) (fun y b hb => ?_)]
  · simp only [List.any_eq_true, decide_eq_true_eq]
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact et _ _ (decode_pack h hb)

end Tests

open GraphColoring.Verification (ok gcCheck isPolyTime_gcCheck recs_map pairOk_iff
  single_iff allPairs_iff encoded_pairs_length)

-- The identity coloring with n colors checks exactly the simple-graph conditions, even for n = 0.
private theorem identity_coloring (n : ℕ) (es : List (ℕ × ℕ)) :
    ok n n es es = true ↔ GraphColoring.WellFormed (n, es, n) := by
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, fun h => ?_⟩
  have hrecs := recs_map es id
  rw [List.map_id] at hrecs
  simp only [ok, hrecs, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, allPairs_iff, List.pairwise_map, true_and]
  refine ⟨⟨em _, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hu, hv, hne, -⟩ := h.2 e he
    exact (single_iff ..).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine h.1.imp_of_mem fun {a b} ha hb hab => (pairOk_iff ..).mpr ?_
    refine ⟨fun he => hab (Prod.ext he.1 he.2), ?_, id, id, id, id⟩
    intro he
    have he' : a = (b.2, b.1) := Prod.ext he.1 he.2
    exact (h.2 b hb).2.2.2 (he' ▸ ha)

private theorem test_wellFormed : Tests WellFormed := by
  have n := polyFirstFrame
  have es := polyAfterFrame.comp polyFirstFrame
  have hg := (StreamScan.polyPair (polyPack n (polyPack es n)) es).comp isPolyTime_gcCheck
  have hk := polyNatLt (polyConst []) (polyAfterFrame.comp polyAfterFrame)
  refine ⟨_, IsPolyTime.combine Bool.and hg hk, fun x ⟨m, E, k⟩ hx => ?_⟩
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  obtain ⟨hE, hk'⟩ := decode_pair_fields hr
  have he : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk'
  have hd := decode_pack hm (decode_pack hE hm)
  simp only [Function.comp_apply, gcCheck, hd, hE, Bool.and_eq_true, identity_coloring,
    decide_eq_true_eq, he]
  rfl

private theorem test_check : Tests (fun q : MinimumCutLinearArrangementInstance × Certificate =>
    check q.1 q.2) := by
  unfold check
  apply Tests.and
  · obtain ⟨t, ht, he⟩ := test_wellFormed
    exact ⟨_, polyFirstFrame.comp ht, fun _ _ h => he _ _ (decode_pair_fields h).1⟩
  apply Tests.and
  · apply Tests.all Reads.self.snd
    refine Tests.and (Tests.lt Reads.self.snd.fst Reads.self.fst.fst.fst) ?_
    refine Tests.and (Tests.lt Reads.self.snd.snd.fst Reads.self.fst.fst.fst) ?_
    refine Tests.and (Tests.lengthLE Reads.self.snd.snd.snd Reads.self.fst.fst.snd.snd) ?_
    apply Tests.all Reads.self.fst.snd
    exact Tests.iff (Tests.eqNat Reads.self.fst.snd.fst Reads.self.snd.fst)
      (Tests.eqNat Reads.self.fst.snd.snd.fst Reads.self.snd.snd.fst)
  apply Tests.all Reads.self.fst.snd.fst
  apply Tests.any Reads.self.fst.snd
  apply Tests.any Reads.self.fst.fst.snd
  refine Tests.and (Tests.eqNat Reads.self.fst.snd.fst Reads.self.fst.fst.snd.fst) ?_
  refine Tests.and (Tests.eqNat Reads.self.snd.fst Reads.self.fst.fst.snd.snd) ?_
  apply Tests.all Reads.self.fst.fst.fst.snd
  apply Tests.imp
  · apply Tests.or
    · exact Tests.and (Tests.le Reads.self.fst.fst.snd.snd.fst Reads.self.snd.snd.fst)
        (Tests.lt Reads.self.snd.snd.fst Reads.self.fst.snd.snd.fst)
    · exact Tests.and (Tests.le Reads.self.fst.snd.snd.fst Reads.self.snd.snd.fst)
        (Tests.lt Reads.self.snd.snd.fst Reads.self.fst.fst.snd.snd.fst)
  apply Tests.any Reads.self.snd.snd.snd
  exact Tests.and (Tests.eqNat Reads.self.snd.fst Reads.self.fst.fst.fst.fst.snd.fst)
    (Tests.eqNat Reads.self.snd.snd Reads.self.fst.fst.fst.fst.snd.snd)

private def verify (t : List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumCutLinearArrangementInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && t (delimit q.1 ++ q.2)

private theorem polyVerify {t : List Bool → Bool} (ht : IsPolyTime t) :
    IsPolyTime (verify t) := by
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable MinimumCutLinearArrangementInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs polyDecodable_nat)
  have hc : PolyDecodable Certificate := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat pairs))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hx) (hc _ hw))
    ((polyPack hx hw).comp ht)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Certificate size -/

-- Each cover is a sublist of the edge list. Its entries use the binary size of n, not n.
private theorem witness_length {x : List Bool} {i : MinimumCutLinearArrangementInstance}
    (hx : bitDecode x = some i) {p : List ℕ} (h : check i (witness p i.2.1)) :
    (bitEncode (witness p i.2.1)).length ≤ 64 * (x.length + 1) ^ 3 := by
  have hm := decoded_middle_list_length_le hx
  have hn : i.1.size ≤ x.length + 1 := by
    obtain ⟨b, r, he, hb, -⟩ := decoded_pair_parts hx
    have hd : decodeNat b = i.1 := Option.some.inj hb
    rw [← hd, ← BinaryNatEncoding.length_encodeNat, ← FramedCNF.normalizeNat_eq_encode_decode]
    apply (FramedCNF.length_normalizeNat_le b).trans
    rw [he, List.length_append, length_delimit]
    omega
  let B := x.length * (6 * (x.length + 1) + 3)
  have hcover (j : ℕ) : (bitEncode (cut p i.2.1 j)).length ≤ B := by
    rw [encoded_pairs_length]
    refine (List.sum_le_length_nsmul _ (6 * (x.length + 1) + 3) ?_).trans ?_
    · intro z hz
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
      have he' := h.1.1.2 e (mem_cut.mp he).1
      have hu := Nat.size_le_size he'.1.le
      have hv := Nat.size_le_size he'.2.1.le
      omega
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans hm)
  let D := 8 * (x.length + 1) + 5 + 2 * B
  have hrow (r : Row) (hr : r ∈ witness p i.2.1) : (delimit (bitEncode r)).length ≤ D := by
    have hu := Nat.size_le_size (h.2.1 r hr).1.le
    have hv := Nat.size_le_size (h.2.1 r hr).2.1.le
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    change (delimit (delimit (bitEncode v) ++ (delimit (bitEncode (p.idxOf v)) ++
      bitEncode (cut p i.2.1 (p.idxOf v))))).length ≤ D
    simp only [length_delimit, List.length_append, BinaryNatEncoding.length_bitEncode]
    dsimp only at hu hv
    unfold D
    have := hcover (p.idxOf v)
    omega
  have htotal (c : Certificate) (hc : c ⊆ witness p i.2.1) :
      (bitEncode c).length ≤ c.length * D := by
    induction c with
    | nil => exact Nat.zero_le _
    | cons r c ih =>
      have hr := hrow r (hc List.mem_cons_self)
      have ht := ih (fun _ he => hc (List.mem_cons_of_mem _ he))
      change (delimit (bitEncode r) ++ bitEncode c).length ≤ _
      rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ht hr
  refine (htotal _ (List.Subset.refl _)).trans ?_
  have hl : (witness p i.2.1).length ≤ 2 * x.length := by
    simp only [witness, List.length_map, List.length_append, two_mul]
    exact Nat.add_le_add hm hm
  refine (Nat.mul_le_mul_right D hl).trans ?_
  unfold D B
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **MINIMUM CUT LINEAR ARRANGEMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumCutLinearArrangement_mem_NP :
    minimumCutLinearArrangementDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨t, ht, he⟩ := test_check
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verify t, polyVerify ht, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumCutLinearArrangementInstance) x with
  | none => simp [minimumCutLinearArrangementDec, hx, verify]
  | some i =>
    simp only [minimumCutLinearArrangementDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, p, hp, hc⟩
      have h := complete hw hp hc
      refine ⟨bitEncode (witness p i.2.1), ?_, ?_⟩
      · simpa using witness_length hx h
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (he _ _ (decode_pack hx (bitDecode_bitEncode _))).mpr h
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, Bool.and_eq_true] at hv
        have h : check i c := (he _ _ (decode_pack hx hw)).mp hv.2
        exact ⟨h.1, sound h⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
