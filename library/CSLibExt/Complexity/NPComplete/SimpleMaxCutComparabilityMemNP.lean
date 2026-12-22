/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxCutDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Order.Defs.Unbundled
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SIMPLE MAX CUT on comparability graphs belongs to NP

Every yes-instance has a polynomial-time verifiable certificate of at most
`64 * (x.length + 1) ^ 2` bits for input `x`.

The definitions come from `SimpleMaxCutComparabilityWanted`. In `WellFormed` the comparability
predicate is unfolded at `Fin i.1`, since the general predicate lives in `WantedExt`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutComparability

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)

@[expose] public section

/-- An instance: the vertex count `n`, the edge list, and the bound `K`; this is the MAXIMUM
CUT instance type. -/
abbrev SimpleMaxCutComparabilityInstance := MaxCutInstance

/-- Well-formedness of an instance: a well-formed MAXIMUM CUT instance (a simple edge list on
the vertices `0, ..., n - 1`) whose graph is a comparability graph, and `0 < K`. -/
def WellFormed (i : SimpleMaxCutComparabilityInstance) : Prop :=
  MaxCut.WellFormed i ∧
    (∃ r : Fin i.1 → Fin i.1 → Prop, IsStrictOrder (Fin i.1) r ∧
      ∀ u v, (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).Adj u v ↔ r u v ∨ r v u) ∧
    0 < i.2.2

/-- A partition `V₁ = S`, `V₂ = V - S` with at least `K` edges between the two sets (the
MAXIMUM CUT question). -/
def SimpleMaxCutComparabilityFeasible (i : SimpleMaxCutComparabilityInstance) : Prop :=
  MaxCutFeasible i

open Classical in
/-- SIMPLE MAX CUT on comparability graphs as a decision problem over bitstrings. -/
noncomputable def simpleMaxCutComparabilityDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SimpleMaxCutComparabilityInstance) x with
  | some i => decide (WellFormed i ∧ SimpleMaxCutComparabilityFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MinimumEquivalentDigraph (arcOk arcOkRaw arcOkRaw_eq polyArcOkRaw length_encode_list_le
  size_decodeNat_le)
open BanksWinner (nodupRaw nodupRaw_pair polyNodupRaw)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)
open MaximumLeafSpanningTree (inListRaw pairEqRaw pairEqRaw_eq)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Cert := Edges × Edges × List ℕ

-- The vertex count is binary. Rather than enumerate the vertices, list a transitive orientation,
-- `K` distinct crossing edges and the endpoints on one side of the cut. The verifier checks
-- transitivity by looking for a shortcut for each composable pair of arcs. Isolated vertices
-- need no entries in any of the lists.
private def check (n : ℕ) (E : Edges) (K : ℕ) (R T : Edges) (S : List ℕ) : Bool :=
  decide (0 < K) && decide E.Nodup && decide T.Nodup && decide (T.length = K) &&
  E.all (fun e => arcOk n e && !decide (e.swap ∈ E) &&
    (decide (e ∈ R) || decide (e.swap ∈ R))) &&
  R.all (fun a => (decide (a ∈ E) || decide (a.swap ∈ E)) &&
    R.all fun b => !decide (a.2 = b.1) || decide ((a.1, b.2) ∈ R)) &&
  T.all fun e => decide (e ∈ E) && (S.contains e.1 != S.contains e.2)

private theorem check_sound {n K : ℕ} {E R T : Edges} {S : List ℕ}
    (h : check n E K R T S = true) :
    WellFormed (n, E, K) ∧ SimpleMaxCutComparabilityFeasible (n, E, K) := by
  simp only [check, arcOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨hk, he⟩, ht⟩, hl⟩, edges⟩, arcs⟩, cross⟩ := h
  have hw : MaxCut.WellFormed (n, E, K) := by
    refine ⟨he, fun e h => ?_⟩
    obtain ⟨⟨⟨hu, hv⟩, hne⟩, hrev⟩ := (edges e h).1
    exact ⟨hu, hv, hne, hrev⟩
  let r (u v : Fin n) := (u.val, v.val) ∈ R
  have adj {u v : Fin n} (h : r u v) : (edgeGraph n E).Adj u v := by
    have hm := (arcs _ h).1
    refine ⟨?_, hm⟩
    rintro rfl
    exact (hw.2 _ (hm.elim id id)).2.2.1 rfl
  have order : IsStrictOrder (Fin n) r := {
    irrefl := fun _ h => (adj h).ne rfl
    trans := fun _ _ _ huv hvw => ((arcs _ huv).2 _ hvw).resolve_left (not_not.mpr rfl) }
  refine ⟨⟨hw, ⟨r, order, fun u v => ⟨fun h => ?_, fun h => h.elim adj (fun a => (adj a).symm)⟩⟩,
    hk⟩, ?_⟩
  · rcases h.2 with h | h
    · exact (edges _ h).2
    · exact (edges _ h).2.symm
  · let A := (Finset.range n).filter (· ∈ S)
    let cut := E.filter (fun e => decide (e ∈ T))
    have sub : T ⊆ cut := fun e h => List.mem_filter.mpr ⟨(cross e h).1, decide_eq_true h⟩
    refine ⟨A, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
      cut, List.filter_sublist, hl ▸ (ht.subperm sub).length_le, ?_⟩
    intro e he'
    obtain ⟨hE, hT⟩ := List.mem_filter.mp he'
    have diff := (cross e (of_decide_eq_true hT)).2
    obtain ⟨hu, hv, -⟩ := hw.2 e hE
    change e.1 < n at hu
    change e.2 < n at hv
    simp only [A, Finset.mem_filter, Finset.mem_range, hu, hv, true_and]
    rw [Ne, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem] at diff
    tauto

-- Enumerate both directions of each edge and retain exactly the ordered pairs of `r`.
private theorem orientation {n : ℕ} {E : Edges}
    {r : Fin n → Fin n → Prop} (ho : IsStrictOrder (Fin n) r)
    (h : ∀ u v, (edgeGraph n E).Adj u v ↔ r u v ∨ r v u) :
    ∃ R : Edges, R.length ≤ 2 * E.length ∧
      (∀ u v : Fin n, (u.val, v.val) ∈ R ↔ r u v) ∧
      ∀ a ∈ R, (a ∈ E ∨ a.swap ∈ E) ∧ ∀ b ∈ R, a.2 = b.1 → (a.1, b.2) ∈ R := by
  classical
  let R := (E ++ E.map Prod.swap).filter fun a =>
    decide (∃ u v : Fin n, a = (u.val, v.val) ∧ r u v)
  have spec (a : ℕ × ℕ) : a ∈ R ↔ ∃ u v : Fin n, a = (u.val, v.val) ∧ r u v := by
    simp only [R, List.mem_filter, decide_eq_true_eq]
    refine and_iff_right_of_imp ?_
    rintro ⟨u, v, rfl, huv⟩
    rcases ((h u v).mpr (Or.inl huv)).2 with he | he
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩)
  refine ⟨R, (List.length_filter_le _ _).trans (by simp [two_mul]), ?_, ?_⟩
  · intro u v
    rw [spec]
    refine ⟨?_, fun huv => ⟨u, v, rfl, huv⟩⟩
    rintro ⟨x, y, he, hxy⟩
    obtain ⟨rfl, rfl⟩ := And.intro (Fin.ext (Prod.mk.inj he).1) (Fin.ext (Prod.mk.inj he).2)
    exact hxy
  · intro a ha
    obtain ⟨u, v, rfl, huv⟩ := (spec _).mp ha
    refine ⟨((h u v).mpr (Or.inl huv)).2, fun b hb => ?_⟩
    obtain ⟨x, y, rfl, hxy⟩ := (spec _).mp hb
    intro eq
    obtain rfl : v = x := Fin.ext eq
    exact (spec _).mpr ⟨u, y, rfl, ho.trans u v y huv hxy⟩

/-- If `x` decodes to `(n, E, K)`, all vertex labels in `R`, `T` and `S` are below `n`,
`R` and `S` each have length at most `2 * E.length` and `T` has length at most `E.length`,
then the encoding of `(R, T, S)` uses at most `64 * (x.length + 1) ^ 2` bits. -/
private theorem cert_bound {x : List Bool} {n K : ℕ} {E R T : Edges} {S : List ℕ}
    (hx : bitDecode x = some (n, E, K)) (hr : R.length ≤ 2 * E.length)
    (ht : T.length ≤ E.length) (hs : S.length ≤ 2 * E.length)
    (hb : ∀ a ∈ R ++ T, a.1 < n ∧ a.2 < n) (hv : ∀ a ∈ S, a < n) :
    (bitEncode (R, T, S)).length ≤ 64 * (x.length + 1) ^ 2 := by
  have he : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    rw [← (Option.some.inj (decode_pair_fields hx).1 : decodeNat (firstFrame x) = n)]
    have := length_frames x
    exact (size_decodeNat_le _).trans (by omega)
  have pairs (L : Edges) (sub : L ⊆ R ++ T) (hl : L.length ≤ 2 * E.length) :
      (bitEncode L).length ≤ 2 * x.length * (6 * x.length + 9) := by
    apply (length_encode_list_le L (3 * n.size + 1) ?_).trans
    · exact Nat.mul_le_mul (by omega) (by omega)
    · intro a ha
      obtain ⟨hu, hv'⟩ := hb _ (sub ha)
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have := Nat.size_le_size hu.le
      have := Nat.size_le_size hv'.le
      omega
  have bR := pairs R (fun _ h => List.mem_append_left _ h) hr
  have bT := pairs T (fun _ h => List.mem_append_right _ h) (by omega)
  have bS := (list_nat_encode_length_le S n.size fun a ha => Nat.size_le_size (hv a ha).le).trans
    (Nat.mul_le_mul (show S.length ≤ 2 * x.length by omega)
      (show 2 * n.size + 1 ≤ 2 * x.length + 3 by omega))
  change (delimit (bitEncode R) ++ (delimit (bitEncode T) ++ bitEncode S)).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith only [bR, bT, bS]

private theorem check_complete {x : List Bool} {n K : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hf : SimpleMaxCutComparabilityFeasible (n, E, K)) :
    ∃ (R T : Edges) (S : List ℕ), check n E K R T S = true ∧
      (bitEncode (R, T, S)).length ≤ 64 * (x.length + 1) ^ 2 := by
  obtain ⟨he, ⟨r, ho, adj⟩, hk⟩ := hw
  obtain ⟨R, hr, spec, arcs⟩ := orientation ho adj
  obtain ⟨A, hA, cut, hc, hl, cross⟩ := hf
  let T := cut.take K
  have ht : T.Sublist E := (List.take_sublist _ _).trans hc
  let S := (T.map Prod.fst ++ T.map Prod.snd).filter (· ∈ A)
  refine ⟨R, T, S, ?_, ?_⟩
  · simp only [check, arcOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, bne_iff_ne]
    refine ⟨⟨⟨⟨⟨⟨hk, he.1⟩, he.1.sublist ht⟩, List.length_take_of_le hl⟩, ?_⟩, ?_⟩, ?_⟩
    · rintro ⟨u, v⟩ h
      obtain ⟨hu, hv, hne, hrev⟩ := he.2 _ h
      refine ⟨⟨⟨⟨hu, hv⟩, hne⟩, hrev⟩, ?_⟩
      let a : Fin n := ⟨u, hu⟩
      let b : Fin n := ⟨v, hv⟩
      exact ((adj a b).mp ⟨fun eq => hne (congrArg Fin.val eq), Or.inl h⟩).imp
        (spec a b).mpr (spec b a).mpr
    · intro a ha
      exact ⟨(arcs _ ha).1, fun b hb => imp_iff_not_or.mp ((arcs _ ha).2 b hb)⟩
    · intro e h
      refine ⟨ht.subset h, ?_⟩
      have left : e.1 ∈ T.map Prod.fst := List.mem_map_of_mem h
      have right : e.2 ∈ T.map Prod.snd := List.mem_map_of_mem h
      rw [Ne, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
      rcases cross _ (List.mem_of_mem_take h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        simp [S, left, right, h₁, h₂]
  · refine cert_bound hx hr ht.length_le ?_ ?_ fun v h => hA v (of_decide_eq_true
      (List.mem_filter.mp h).2)
    · apply (List.length_filter_le _ _).trans
      simp only [List.length_append, List.length_map, two_mul]
      exact Nat.add_le_add ht.length_le ht.length_le
    · intro a ha
      have h : a ∈ E ∨ a.swap ∈ E := (List.mem_append.mp ha).elim
        (fun h => (arcs _ h).1) (fun h => Or.inl (ht.subset h))
      rcases h with h | h
      · exact ⟨(he.2 _ h).1, (he.2 _ h).2.1⟩
      · exact ⟨(he.2 _ h).2.1, (he.2 _ h).1⟩

/-! ### Checking the lists on the original bit strings -/

private abbrev Bits := List Bool

private def edgeRow (ctx e : Bits) : Bool :=
  let E := firstFrame (afterFrame ctx)
  let R := afterFrame (afterFrame ctx)
  let rev := delimit (afterFrame e) ++ firstFrame e
  arcOkRaw (firstFrame ctx) e && !inListRaw E rev && (inListRaw R e || inListRaw R rev)

private def shortcut (ctx b : Bits) : Bool :=
  let a := firstFrame ctx
  !decide (decodeNat (afterFrame a) = decodeNat (firstFrame b)) ||
    inListRaw (afterFrame ctx) (delimit (firstFrame a) ++ afterFrame b)

private def arcRow (ctx a : Bits) : Bool :=
  let E := firstFrame ctx
  let R := afterFrame ctx
  (inListRaw E a || inListRaw E (delimit (afterFrame a) ++ firstFrame a)) &&
    allF shortcut (delimit a ++ R) R

private def cutRow (ctx e : Bits) : Bool :=
  let S := afterFrame ctx
  inListRaw (firstFrame ctx) e && (natMemRaw S (firstFrame e) != natMemRaw S (afterFrame e))

private def fields (N E K R T S : Bits) : Bool :=
  decide (decodeNat [] < decodeNat K) && nodupRaw false E && nodupRaw false T &&
    frameCountEq K T && allF edgeRow (delimit N ++ (delimit E ++ R)) E &&
    allF arcRow (delimit E ++ R) R && allF cutRow (delimit E ++ S) T

private def verify (p : Bits × Bits) : Bool :=
  let x := p.1
  let w := p.2
  (bitDecode (α := MaxCutInstance) x).isSome && (bitDecode (α := Cert) w).isSome &&
    fields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
      (firstFrame w) (firstFrame (afterFrame w)) (afterFrame (afterFrame w))

private theorem lookup_eq {L e : Bits} {l : Edges} {a : ℕ × ℕ}
    (hl : bitDecode L = some l) (ha : bitDecode e = some a) : inListRaw L e = decide (a ∈ l) := by
  rw [inListRaw, anyF_decode hl (fun _ _ hb => pairEqRaw_eq ha hb), Bool.eq_iff_iff]
  simp [List.any_eq_true]

private theorem pack_eq {u v : Bits} {a b : ℕ} (hu : bitDecode u = some a)
    (hv : bitDecode v = some b) : bitDecode (delimit u ++ v) = some (a, b) := by
  rw [GraphColoring.Verification.Top.decode_delimit_append, hu, hv]
  rfl

private theorem verify_eq {x w : Bits} {n K : ℕ} {E R T : Edges} {S : List ℕ}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (R, T, S)) :
    verify (x, w) = check n E K R T S := by
  obtain ⟨hn, hek⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hek
  obtain ⟨hr, hts⟩ := decode_pair_fields hw
  obtain ⟨ht, hs⟩ := decode_pair_fields hts
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields, check, nodupRaw_pair he,
    nodupRaw_pair ht, frameCountEq_decode ht, Option.some.inj hk, show decodeNat [] = 0 from rfl]
  congr 1
  · congr 1
    · congr 1
      refine allF_decode he fun e a ha => ?_
      obtain ⟨hu, hv⟩ := decode_pair_fields ha
      simp only [edgeRow, firstFrame_delimit, afterFrame_delimit, arcOkRaw_eq _ ha,
        Option.some.inj hn, lookup_eq he (pack_eq hv hu), lookup_eq hr ha,
        lookup_eq hr (pack_eq hv hu), Prod.swap]
    · refine allF_decode hr fun a i hi => ?_
      obtain ⟨hu, hv⟩ := decode_pair_fields hi
      simp only [arcRow, firstFrame_delimit, afterFrame_delimit, lookup_eq he hi,
        lookup_eq he (pack_eq hv hu), Prod.swap]
      congr 1
      refine allF_decode hr fun b j hj => ?_
      obtain ⟨hp, hq⟩ := decode_pair_fields hj
      simp only [shortcut, firstFrame_delimit, afterFrame_delimit, Option.some.inj hv,
        Option.some.inj hp, lookup_eq hr (pack_eq hu hq)]
  · refine allF_decode ht fun e a ha => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields ha
    simp only [cutRow, firstFrame_delimit, afterFrame_delimit, natMemRaw_eq hs, lookup_eq he ha,
      Option.some.inj hu, Option.some.inj hv]

/-! ### Polynomial running time -/

private theorem polyFields {N E K R T S : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hk : IsPolyTime K) (hr : IsPolyTime R) (ht : IsPolyTime T) (hs : IsPolyTime S) :
    IsPolyTime fun z => fields (N z) (E z) (K z) (R z) (T z) (S z) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have mem {L e : Bits → Bits} (hL : IsPolyTime L) (ha : IsPolyTime e) :
      IsPolyTime fun z => inListRaw (L z) (e z) := by
    refine polyAnyF (P := pairEqRaw) ?_ ha hL
    exact combine Bool.and (polyNatEq (f.comp f) (g.comp f)) (polyNatEq (f.comp g) (g.comp g))
  have rev := polyPack (g.comp g) (g.comp f)
  have valid : IsPolyTime fun z => arcOkRaw (firstFrame (firstFrame z)) (afterFrame z) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack (f.comp f) g).comp polyArcOkRaw
  have edge : IsPolyTime fun z => edgeRow (firstFrame z) (afterFrame z) :=
    combine Bool.and (combine Bool.and valid (polyNotB (mem ((f.comp g).comp f) rev)))
      (combine Bool.or (mem ((f.comp g).comp g) g) (mem ((f.comp g).comp g) rev))
  have step : IsPolyTime fun z => shortcut (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyNotB (polyNatEq ((f.comp f).comp g) (g.comp f)))
      (mem (f.comp g) (polyPack ((f.comp f).comp f) (g.comp g)))
  have arc : IsPolyTime fun z => arcRow (firstFrame z) (afterFrame z) :=
    combine Bool.and (combine Bool.or (mem (f.comp f) g) (mem (f.comp f) rev))
      (polyAllF step (polyPack g (f.comp g)) (f.comp g))
  have cut : IsPolyTime fun z => cutRow (firstFrame z) (afterFrame z) :=
    combine Bool.and (mem (f.comp f) g) (combine (fun a b : Bool => a != b)
      (polyNatMemRaw (f.comp g) (g.comp f)) (polyNatMemRaw (f.comp g) (g.comp g)))
  have lengths := combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (polyConst []) hk) (polyNodupRaw false he)) (polyNodupRaw false ht))
    (polyFrameCountEq hk ht)
  have graph := combine Bool.and lengths (polyAllF edge (polyPack hn (polyPack he hr)) he)
  exact combine Bool.and (combine Bool.and graph (polyAllF arc (polyPack he hr) hr))
    (polyAllF cut (polyPack he hs) ht)

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have x' := x.comp polyAfterFrame
  have w' := w.comp polyAfterFrame
  have pairs : PolyDecodable Edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)
  have input : PolyDecodable MaxCutInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs polyDecodable_nat)
  have cert : PolyDecodable Cert :=
    polyDecodable_prod pairs (polyDecodable_prod pairs (polyDecodable_list polyDecodable_nat))
  have body := polyFields (x.comp polyFirstFrame) (x'.comp polyFirstFrame) (x'.comp polyAfterFrame)
    (w.comp polyFirstFrame) (w'.comp polyFirstFrame) (w'.comp polyAfterFrame)
  refine polyFromRaw (combine Bool.and (combine Bool.and (input _ x) (cert _ w)) body) ?_
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-- **SIMPLE MAX CUT on comparability graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutComparability_mem_NP :
    simpleMaxCutComparabilityDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none => simp [simpleMaxCutComparabilityDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [simpleMaxCutComparabilityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨R, T, S, pass, bound⟩ := check_complete hx hw hf
      exact ⟨bitEncode (R, T, S), by simpa using bound,
        (verify_eq hx (bitDecode_bitEncode (R, T, S))).trans pass⟩
    · rintro ⟨w, -, pass⟩
      have dec : (bitDecode (α := Cert) w).isSome :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).2
      obtain ⟨⟨R, T, S⟩, hw⟩ := Option.isSome_iff_exists.mp dec
      exact check_sound ((verify_eq hx hw).symm.trans pass)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutComparability
