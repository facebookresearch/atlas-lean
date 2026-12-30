/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoxicityTwoDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# BOXICITY AT MOST 2 belongs to NP

This module proves `boxicityTwo_mem_NP`: the bitstring decision problem `boxicityTwoDec` belongs to
`Cslib.Complexity.NP`. The certificate, coordinate compression, and polynomial-time verifier are
derived here.

Because the vertex count `n` is binary, listing a rectangle for every isolated vertex could be
exponential in the input length. Instead, a certificate lists one entry `(v, (x₁, y₁), (x₂, y₂))`
for each vertex `v` appearing as an endpoint of an edge in `E`, with integer corner coordinates.
Given a real rectangle representation of a well-formed graph, replacing the `x`-coordinates and
`y`-coordinates of the active vertices separately by their order ranks yields integer coordinates
below `4 |E|` while preserving all endpoint comparisons and therefore all pairwise rectangle
intersections. In the soundness direction, any unlisted (hence isolated) vertex receives a fresh
point rectangle strictly past the maximum listed coordinate, disjoint from every other rectangle.
Input well-formedness is verified by `GraphColoring.Verification.gcCheck` on `(n, E, n)` using `E`
itself as the identity vertex coloring.

The raw bit-string helper maps are correct on every bit string accepted by
`MetaMathlibExt.BitstringEncoding.bitDecode` (including both canonical encodings produced by
`MetaMathlibExt.BitstringEncoding.bitEncode` and non-canonical decodable encodings).

## References

* [J. Kratochvíl, *A special planar satisfiability problem and a consequence of its
  NP-completeness* (abstract, pp. 233-252)][kratochvil1994planar] (not read; unverified):
  NP-completeness of recognizing graphs of boxicity at most 2.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoxicityTwo

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Coord := ℕ × ℕ
private abbrev Box := Coord × Coord
private abbrev Entry := ℕ × Box
private abbrev Witness := List Entry
private abbrev Bits := List Bool

/-! ### Rectangle intersection and coordinate compression -/

private theorem rect_inter_nonempty_iff {a b c d : ℝ × ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔
      a.1 ≤ d.1 ∧ c.1 ≤ b.1 ∧ a.2 ≤ d.2 ∧ c.2 ≤ b.2 := by
  constructor
  · rintro ⟨⟨px, py⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    exact ⟨h1l.1.trans h2u.1, h2l.1.trans h1u.1, h1l.2.trans h2u.2, h2l.2.trans h1u.2⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    refine ⟨(max a.1 c.1, max a.2 c.2), ?_, ?_⟩
    · exact ⟨⟨le_max_left _ _, le_max_left _ _⟩, ⟨max_le hab.1 hx2, max_le hab.2 hy2⟩⟩
    · exact ⟨⟨le_max_right _ _, le_max_right _ _⟩, ⟨max_le hx1 hcd.1, max_le hy1 hcd.2⟩⟩

private theorem rankCoord {n : ℕ} (S : Finset (Fin n)) (lo hi : Fin n → ℝ) :
    ∃ r : ℝ → ℕ, (∀ v ∈ S, r (lo v) < 2 * S.card ∧ r (hi v) < 2 * S.card) ∧
      ∀ u ∈ S, ∀ v ∈ S, (r (lo u) ≤ r (hi v) ↔ lo u ≤ hi v) := by
  classical
  let pts : Finset ℝ := S.image lo ∪ S.image hi
  have hcard : pts.card ≤ 2 * S.card := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (f := lo) (s := S)
    have h2 := Finset.card_image_le (f := hi) (s := S)
    omega
  let iso := (pts.orderIsoOfFin rfl).symm
  let r : ℝ → ℕ := fun t => if ht : t ∈ pts then (iso ⟨t, ht⟩).val else 0
  have hlo {v : Fin n} (hv : v ∈ S) : lo v ∈ pts :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem lo hv)
  have hhi {v : Fin n} (hv : v ∈ S) : hi v ∈ pts :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem hi hv)
  refine ⟨r, fun v hv => ⟨?_, ?_⟩, fun u hu v hv => ?_⟩
  · simpa only [r, dite_eq_left (hlo hv)] using (iso ⟨lo v, hlo hv⟩).isLt.trans_le hcard
  · simpa only [r, dite_eq_left (hhi hv)] using (iso ⟨hi v, hhi hv⟩).isLt.trans_le hcard
  · simp only [r, dite_eq_left (hlo hu), dite_eq_left (hhi hv), ← Fin.le_def, iso.le_iff_le]
    rfl

/-! ### Decoded certificate check -/

private def boxValid (b : Box) : Bool :=
  !decide (b.2.1 < b.1.1) && !decide (b.2.2 < b.1.2)

private def boxesMeet (a b : Box) : Bool :=
  !decide (b.2.1 < a.1.1) && !decide (b.2.2 < a.1.2) &&
    !decide (a.2.1 < b.1.1) && !decide (a.2.2 < b.1.2)

private def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e =>
    (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

private def checkBoxes (E : List (ℕ × ℕ)) (W : Witness) : Bool :=
  E.all (fun e => W.any (fun r => decide (r.1 = e.1)) && W.any (fun r => decide (r.1 = e.2))) &&
    W.all fun r =>
      boxValid r.2 && W.all fun s =>
        decide (r.1 = s.1) || (boxesMeet r.2 s.2 == hasEdge E r.1 s.1)

private theorem hasEdge_iff (E : List (ℕ × ℕ)) (u v : ℕ) :
    hasEdge E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩

private theorem boxValid_iff (b : Box) :
    boxValid b = true ↔ b.1.1 ≤ b.2.1 ∧ b.1.2 ≤ b.2.2 := by
  simp [boxValid]

private theorem boxesMeet_iff (a b : Box) :
    boxesMeet a b = true ↔
      a.1.1 ≤ b.2.1 ∧ a.1.2 ≤ b.2.2 ∧ b.1.1 ≤ a.2.1 ∧ b.1.2 ≤ a.2.2 := by
  simp [boxesMeet, and_assoc]

private theorem wf_iff_gcOk {n : ℕ} {E : List (ℕ × ℕ)} :
    GraphColoring.Verification.ok n n E E = true ↔ WellFormed (n, E) := by
  constructor
  · intro h
    exact (GraphColoring.Verification.sound h).1
  · rintro ⟨hnd, hwf⟩
    have hrecs : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
      simpa using GraphColoring.Verification.recs_map E id
    simp only [GraphColoring.Verification.ok, hrecs, beq_self_eq_true, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, true_and, List.all_eq_true, List.forall_mem_map,
      GraphColoring.Verification.allPairs_iff, List.pairwise_map]
    refine ⟨⟨by omega, fun e he => ?_⟩, hnd.imp_of_mem fun {e f} he _ hne => ?_⟩
    · obtain ⟨h1, h2, h3, -⟩ := hwf e he
      exact (GraphColoring.Verification.single_iff n n _).mpr ⟨h1, h2, h1, h2, h3, h3⟩
    · refine (GraphColoring.Verification.pairOk_iff _ _).mpr
        ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
      have hswap : f = (e.2, e.1) := Prod.ext h.2.symm h.1.symm
      exact (hwf e he).2.2.2 (hswap ▸ ‹f ∈ E›)

/-! ### Soundness -/

private theorem feasible_of_check {n : ℕ} {E : List (ℕ × ℕ)} {W : Witness}
    (hc : checkBoxes E W = true) : BoxicityTwoFeasible (n, E) := by
  classical
  simp only [checkBoxes, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨hcov, hrows⟩ := hc
  let listed (v : Fin n) : Prop := ∃ b : Box, (v.val, b) ∈ W
  let bound : ℕ := W.toFinset.sup fun r => max r.2.2.1 r.2.2.2
  let pick (v : Fin n) : Box :=
    if hv : listed v then hv.choose
    else ((bound + 1 + v.val, bound + 1 + v.val), (bound + 1 + v.val, bound + 1 + v.val))
  have hmem {v : Fin n} (hv : listed v) : (v.val, pick v) ∈ W := by
    simpa only [pick, dite_eq_left hv] using hv.choose_spec
  have hleBound {v : Fin n} (hv : listed v) : (pick v).2.1 ≤ bound ∧ (pick v).2.2 ≤ bound := by
    have hsup : max (pick v).2.1 (pick v).2.2 ≤ bound :=
      Finset.le_sup (f := fun r : Entry => max r.2.2.1 r.2.2.2) (List.mem_toFinset.mpr (hmem hv))
    exact ⟨(le_max_left _ _).trans hsup, (le_max_right _ _).trans hsup⟩
  have hact {u v : Fin n} (hadj : (Graph (n, E)).Adj u v) : listed u ∧ listed v := by
    have hedge : (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E := hadj.2
    rcases hedge with h | h
    · obtain ⟨⟨⟨_, b⟩, hr, hu⟩, ⟨⟨_, d⟩, hs, hv⟩⟩ := hcov _ h
      exact ⟨⟨b, (show _ = u.val from hu) ▸ hr⟩, ⟨d, (show _ = v.val from hv) ▸ hs⟩⟩
    · obtain ⟨⟨⟨_, b⟩, hr, hv⟩, ⟨⟨_, d⟩, hs, hu⟩⟩ := hcov _ h
      exact ⟨⟨d, (show _ = u.val from hu) ▸ hs⟩, ⟨b, (show _ = v.val from hv) ▸ hr⟩⟩
  let lo (v : Fin n) : ℝ × ℝ := (((pick v).1.1 : ℝ), ((pick v).1.2 : ℝ))
  let hi (v : Fin n) : ℝ × ℝ := (((pick v).2.1 : ℝ), ((pick v).2.2 : ℝ))
  have hvalid (v : Fin n) : lo v ≤ hi v := by
    by_cases hv : listed v
    · obtain ⟨hx, hy⟩ := (boxValid_iff (pick v)).mp (hrows _ (hmem hv)).1
      exact ⟨Nat.cast_le.mpr hx, Nat.cast_le.mpr hy⟩
    · simp [lo, hi, pick, hv]
  refine ⟨lo, hi, hvalid, fun u v huv => ?_⟩
  rw [rect_inter_nonempty_iff (hvalid u) (hvalid v)]
  have hcast :
      (lo u).1 ≤ (hi v).1 ∧ (lo v).1 ≤ (hi u).1 ∧ (lo u).2 ≤ (hi v).2 ∧ (lo v).2 ≤ (hi u).2 ↔
        boxesMeet (pick u) (pick v) = true := by
    rw [boxesMeet_iff]
    simp only [lo, hi, Nat.cast_le]
    tauto
  rw [hcast]
  by_cases hu : listed u <;> by_cases hv : listed v
  · have hpair := (hrows _ (hmem hu)).2 _ (hmem hv)
    have hneq : u.val ≠ v.val := Fin.val_ne_of_ne huv
    have heq : boxesMeet (pick u) (pick v) = hasEdge E u.val v.val := hpair.resolve_left hneq
    rw [heq, hasEdge_iff]
    exact (SimpleGraph.fromRel_adj _ u v).trans (and_iff_right huv)
  · have hnoAdj : ¬ (Graph (n, E)).Adj u v := fun h => hv (hact h).2
    have hnoMeet : boxesMeet (pick u) (pick v) ≠ true := by
      rw [ne_eq, boxesMeet_iff]
      have hb := (hleBound hu).1
      have hfv : pick v =
          ((bound + 1 + v.val, bound + 1 + v.val), (bound + 1 + v.val, bound + 1 + v.val)) := by
        simp [pick, hv]
      simp only [hfv]
      omega
    exact ⟨fun h => absurd h hnoAdj, fun h => absurd h hnoMeet⟩
  · have hnoAdj : ¬ (Graph (n, E)).Adj u v := fun h => hu (hact h).1
    have hnoMeet : boxesMeet (pick u) (pick v) ≠ true := by
      rw [ne_eq, boxesMeet_iff]
      have hb := (hleBound hv).1
      have hfu : pick u =
          ((bound + 1 + u.val, bound + 1 + u.val), (bound + 1 + u.val, bound + 1 + u.val)) := by
        simp [pick, hu]
      simp only [hfu]
      omega
    exact ⟨fun h => absurd h hnoAdj, fun h => absurd h hnoMeet⟩
  · have hnoAdj : ¬ (Graph (n, E)).Adj u v := fun h => hu (hact h).1
    have hnoMeet : boxesMeet (pick u) (pick v) ≠ true := by
      rw [ne_eq, boxesMeet_iff]
      have hneq : u.val ≠ v.val := Fin.val_ne_of_ne huv
      simp only [pick, dite_eq_right hu, dite_eq_right hv]
      omega
    exact ⟨fun h => absurd h hnoAdj, fun h => absurd h hnoMeet⟩

/-! ### Completeness and certificate size -/

private theorem nat_size_of_first_field {x : Bits} {n : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E)) : n.size ≤ x.length := by
  obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
  have hnorm := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, (Option.some.inj hp : decodeNat p = n)] at hnorm
  rw [List.length_append, length_delimit]
  cases p with
  | nil =>
    have hz : n = 0 := (Option.some.inj hp).symm
    subst hz
    simp
  | cons _ _ =>
    simp only [List.length_cons] at hnorm ⊢
    omega

private theorem entry_encode_length (r : Entry) :
    (bitEncode r).length =
      2 * r.1.size + 4 * r.2.1.1.size + 2 * r.2.1.2.size +
        2 * r.2.2.1.size + r.2.2.2.size + 5 := by
  change (delimit (bitEncode r.1) ++
    (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

private theorem witness_encode_length_le {W : Witness} {m : ℕ}
    (hW : ∀ r ∈ W, (bitEncode r).length ≤ m) :
    (bitEncode W).length ≤ W.length * (2 * m + 1) := by
  induction W with
  | nil => exact Nat.zero_le _
  | cons r W ih =>
    have hr := hW r List.mem_cons_self
    have htl := ih fun s hs => hW s (List.mem_cons_of_mem r hs)
    change (delimit (bitEncode r) ++ bitEncode W).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, add_mul, one_mul]
    omega

private theorem complete_boxes {x : Bits} {n : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E)) (hw : WellFormed (n, E)) (hf : BoxicityTwoFeasible (n, E)) :
    ∃ W : Witness, checkBoxes E W = true ∧
      (bitEncode W).length ≤
        (Polynomial.C 44 * Polynomial.X ^ 2 + Polynomial.C 94 * Polynomial.X).eval x.length := by
  classical
  obtain ⟨lo, hi, hvalid, hadj⟩ := hf
  let ends : List ℕ := E.map Prod.fst ++ E.map Prod.snd
  let S : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ ends
  have hScard : S.card ≤ 2 * E.length := by
    have hinj : S.card ≤ ends.toFinset.card :=
      Finset.card_le_card_of_injOn Fin.val
        (fun v hv => List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2)
        Fin.val_injective.injOn
    refine hinj.trans ((List.toFinset_card_le ends).trans ?_)
    simp [ends, two_mul]
  obtain ⟨rx, hrxB, hrxOrd⟩ := rankCoord S (fun v => (lo v).1) (fun v => (hi v).1)
  obtain ⟨ry, hryB, hryOrd⟩ := rankCoord S (fun v => (lo v).2) (fun v => (hi v).2)
  let mkEntry (v : Fin n) : Entry :=
    (v.val, (rx (lo v).1, ry (lo v).2), (rx (hi v).1, ry (hi v).2))
  let W : Witness := S.toList.map mkEntry
  refine ⟨W, ?_, ?_⟩
  · simp only [checkBoxes, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro e he
      obtain ⟨hu, hv, -⟩ := hw.2 e he
      have huS : (⟨e.1, hu⟩ : Fin n) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, List.mem_append_left _ (List.mem_map_of_mem he)⟩
      have hvS : (⟨e.2, hv⟩ : Fin n) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, List.mem_append_right _ (List.mem_map_of_mem he)⟩
      exact ⟨⟨mkEntry ⟨e.1, hu⟩, List.mem_map_of_mem (Finset.mem_toList.mpr huS), rfl⟩,
        ⟨mkEntry ⟨e.2, hv⟩, List.mem_map_of_mem (Finset.mem_toList.mpr hvS), rfl⟩⟩
    · intro r hr
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
      have huS : u ∈ S := Finset.mem_toList.mp hu
      refine ⟨(boxValid_iff _).mpr
        ⟨(hrxOrd u huS u huS).mpr (hvalid u).1, (hryOrd u huS u huS).mpr (hvalid u).2⟩, ?_⟩
      intro s hs
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
      have hvS : v ∈ S := Finset.mem_toList.mp hv
      by_cases huv : u = v
      · exact Or.inl (congrArg Fin.val huv)
      · refine Or.inr (Bool.eq_iff_iff.mpr ?_)
        rw [boxesMeet_iff, hasEdge_iff]
        have hGraph : (Graph (n, E)).Adj u v ↔ (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E :=
          (SimpleGraph.fromRel_adj _ u v).trans (and_iff_right huv)
        rw [← hGraph, hadj u v huv, rect_inter_nonempty_iff (hvalid u) (hvalid v),
          hrxOrd u huS v hvS, hryOrd u huS v hvS, hrxOrd v hvS u huS, hryOrd v hvS u huS]
        tauto
  · have hElen : E.length ≤ x.length := decoded_snd_list_length_le hx
    have hnsize : n.size ≤ x.length := nat_size_of_first_field hx
    have hcoordSize {c : ℕ} (hc : c < 2 * S.card) : c.size ≤ x.length + 2 := by
      apply Nat.size_le.mpr
      have hpow : x.length < 2 ^ x.length := Nat.lt_two_pow_self
      have h4 : 4 * x.length < 2 ^ (x.length + 2) := by
        rw [pow_add]
        omega
      omega
    have hrowBound : ∀ r ∈ W, (bitEncode r).length ≤ 11 * x.length + 23 := by
      intro r hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      have hvS : v ∈ S := Finset.mem_toList.mp hv
      have hvs : v.val.size ≤ x.length := (Nat.size_le_size v.isLt.le).trans hnsize
      have hx1 : (rx (lo v).1).size ≤ x.length + 2 := hcoordSize (hrxB v hvS).1
      have hx2 : (rx (hi v).1).size ≤ x.length + 2 := hcoordSize (hrxB v hvS).2
      have hy1 : (ry (lo v).2).size ≤ x.length + 2 := hcoordSize (hryB v hvS).1
      have hy2 : (ry (hi v).2).size ≤ x.length + 2 := hcoordSize (hryB v hvS).2
      rw [entry_encode_length]
      dsimp only [mkEntry]
      omega
    have hWlen : W.length ≤ 2 * x.length := by
      simp only [W, List.length_map, Finset.length_toList]
      omega
    have htotal := (witness_encode_length_le hrowBound).trans (Nat.mul_le_mul_right _ hWlen)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    nlinarith

/-! ### Bit-string verifier and polynomial time -/

private def coordLeRaw (p q : Bits) : Bool :=
  !decide (decodeNat (firstFrame q) < decodeNat (firstFrame p)) &&
    !decide (decodeNat (afterFrame q) < decodeNat (afterFrame p))

private def boxValidRaw (r : Bits) : Bool :=
  coordLeRaw (firstFrame (afterFrame r)) (afterFrame (afterFrame r))

private def boxesMeetRaw (r s : Bits) : Bool :=
  coordLeRaw (firstFrame (afterFrame r)) (afterFrame (afterFrame s)) &&
    coordLeRaw (firstFrame (afterFrame s)) (afterFrame (afterFrame r))

private def edgeMatchRaw (uv e : Bits) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame uv)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame uv))) ||
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame uv)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame uv)))

private def hasEdgeRaw (E u v : Bits) : Bool :=
  anyF edgeMatchRaw (delimit u ++ v) E

private def hasVertRaw (u r : Bits) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat u)

private def edgeCovRaw (W e : Bits) : Bool :=
  anyF hasVertRaw (firstFrame e) W && anyF hasVertRaw (afterFrame e) W

private def pairAgreeRaw (er s : Bits) : Bool :=
  let E := firstFrame er
  let r := afterFrame er
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame s)) ||
    (boxesMeetRaw r s == hasEdgeRaw E (firstFrame r) (firstFrame s))

private def entryOkRaw (EW r : Bits) : Bool :=
  boxValidRaw r && allF pairAgreeRaw (delimit (firstFrame EW) ++ r) (afterFrame EW)

private def checkRaw (N E W : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E &&
    allF edgeCovRaw W E && allF entryOkRaw (delimit E ++ W) W

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := BoxicityTwoInstance) q.1).isSome &&
    (bitDecode (α := Witness) q.2).isSome &&
    checkRaw (firstFrame q.1) (afterFrame q.1) q.2

private theorem coordLeRaw_eq {p q : Bits} {a b : Coord}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    coordLeRaw p q = (!decide (b.1 < a.1) && !decide (b.2 < a.2)) := by
  obtain ⟨hp1, hp2⟩ := decode_pair_fields hp
  obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
  simp only [coordLeRaw, Option.some.inj hp1, Option.some.inj hp2,
    Option.some.inj hq1, Option.some.inj hq2]

private theorem boxValidRaw_eq {r : Bits} {a : Entry} (hr : bitDecode r = some a) :
    boxValidRaw r = boxValid a.2 := by
  obtain ⟨-, hbox⟩ := decode_pair_fields hr
  obtain ⟨hlo, hhi⟩ := decode_pair_fields hbox
  exact coordLeRaw_eq hlo hhi

private theorem boxesMeetRaw_eq {r s : Bits} {a b : Entry}
    (hr : bitDecode r = some a) (hs : bitDecode s = some b) :
    boxesMeetRaw r s = boxesMeet a.2 b.2 := by
  obtain ⟨-, hrbox⟩ := decode_pair_fields hr
  obtain ⟨hrlo, hrhi⟩ := decode_pair_fields hrbox
  obtain ⟨-, hsbox⟩ := decode_pair_fields hs
  obtain ⟨hslo, hshi⟩ := decode_pair_fields hsbox
  simp only [boxesMeetRaw, coordLeRaw_eq hrlo hshi, coordLeRaw_eq hslo hrhi, boxesMeet,
    Bool.and_assoc]

private theorem hasEdgeRaw_eq {E u v : Bits} {es : List (ℕ × ℕ)} {a b : ℕ}
    (hE : bitDecode E = some es) (hu : decodeNat u = a) (hv : decodeNat v = b) :
    hasEdgeRaw E u v = hasEdge es a b := by
  refine anyF_decode hE fun e p he => ?_
  obtain ⟨he1, he2⟩ := decode_pair_fields he
  simp only [edgeMatchRaw, firstFrame_delimit, afterFrame_delimit,
    Option.some.inj he1, Option.some.inj he2, hu, hv]

private theorem verify_eq_check {x w : Bits} {n : ℕ} {E : List (ℕ × ℕ)} {W : Witness}
    (hx : bitDecode x = some (n, E)) (hw : bitDecode w = some W) :
    verify (x, w) = (GraphColoring.Verification.ok n n E E && checkBoxes E W) := by
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)) = some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hN, hE, Option.map_some]
  have hcov : allF edgeCovRaw w (afterFrame x) =
      E.all (fun e => W.any (fun r => decide (r.1 = e.1)) &&
        W.any (fun r => decide (r.1 = e.2))) := by
    refine allF_decode hE fun e p he => ?_
    obtain ⟨he1, he2⟩ := decode_pair_fields he
    unfold edgeCovRaw
    congr 1
    · exact anyF_decode hw fun r a hr => by
        simp only [hasVertRaw, Option.some.inj (decode_pair_fields hr).1, Option.some.inj he1]
    · exact anyF_decode hw fun r a hr => by
        simp only [hasVertRaw, Option.some.inj (decode_pair_fields hr).1, Option.some.inj he2]
  have hrows : allF entryOkRaw (delimit (afterFrame x) ++ w) w =
      W.all fun r => boxValid r.2 && W.all fun s =>
        decide (r.1 = s.1) || (boxesMeet r.2 s.2 == hasEdge E r.1 s.1) := by
    refine allF_decode hw fun r a hr => ?_
    simp only [entryOkRaw, firstFrame_delimit, afterFrame_delimit, boxValidRaw_eq hr]
    congr 1
    refine allF_decode hw fun s b hs => ?_
    have hra : decodeNat (firstFrame r) = a.1 := Option.some.inj (decode_pair_fields hr).1
    have hsb : decodeNat (firstFrame s) = b.1 := Option.some.inj (decode_pair_fields hs).1
    simp only [pairAgreeRaw, firstFrame_delimit, afterFrame_delimit, boxesMeetRaw_eq hr hs,
      hasEdgeRaw_eq hE hra hsb, hra, hsb]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw,
    GraphColoring.Verification.gcCheck, hgc, hE, hcov, hrows, checkBoxes, Bool.and_assoc]

private theorem polyCoordLe {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => coordLeRaw (p s) (q s) :=
  combine Bool.and
    (polyNotB (polyNatLt (hq.comp polyFirstFrame) (hp.comp polyFirstFrame)))
    (polyNotB (polyNatLt (hq.comp polyAfterFrame) (hp.comp polyAfterFrame)))

private theorem polyCheckRaw {N E W : Bits → Bits}
    (hN : IsPolyTime N) (hE : IsPolyTime E) (hW : IsPolyTime W) :
    IsPolyTime fun s => checkRaw (N s) (E s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hgc : IsPolyTime fun s =>
      GraphColoring.Verification.gcCheck (delimit (N s) ++ (delimit (E s) ++ N s)) (E s) :=
    (polyPair (polyPack hN (polyPack hE hN)) hE).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have hVert : IsPolyTime fun s => hasVertRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (a.comp f) f
  have hCov : IsPolyTime fun s => edgeCovRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF hVert (a.comp f) f) (polyAnyF hVert (a.comp a) f)
  have hEdgeMatch : IsPolyTime fun s => edgeMatchRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (a.comp f) (f.comp f)) (polyNatEq (a.comp a) (f.comp a)))
      (combine Bool.and (polyNatEq (a.comp f) (f.comp a)) (polyNatEq (a.comp a) (f.comp f)))
  have hPairAgree : IsPolyTime fun s => pairAgreeRaw (firstFrame s) (afterFrame s) := by
    have hE' := f.comp f
    have hr := f.comp a
    have hMeet : IsPolyTime fun s => boxesMeetRaw (afterFrame (firstFrame s)) (afterFrame s) :=
      combine Bool.and
        (polyCoordLe ((hr.comp a).comp f) ((a.comp a).comp a))
        (polyCoordLe ((a.comp a).comp f) ((hr.comp a).comp a))
    have hHasEdge : IsPolyTime fun s =>
        hasEdgeRaw (firstFrame (firstFrame s)) (firstFrame (afterFrame (firstFrame s)))
          (firstFrame (afterFrame s)) :=
      polyAnyF hEdgeMatch (polyPack (hr.comp f) (a.comp f)) hE'
    exact combine Bool.or (polyNatEq (hr.comp f) (a.comp f))
      (combine (· == ·) hMeet hHasEdge)
  have hBoxValid : IsPolyTime fun s => boxValidRaw (afterFrame s) :=
    polyCoordLe ((a.comp a).comp f) ((a.comp a).comp a)
  have hEntryOk : IsPolyTime fun s => entryOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and hBoxValid (polyAllF hPairAgree (polyPack (f.comp f) a) (f.comp a))
  exact combine Bool.and (combine Bool.and hgc (polyAllF hCov hW hE))
    (polyAllF hEntryOk (polyPack hE hW) hW)

private theorem polyVerify : IsPolyTime verify := by
  have hUnframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hUnframe
  have hw := polyAfterFrame.comp hUnframe
  have hCoord : PolyDecodable Coord := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hInst : PolyDecodable BoxicityTwoInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list hCoord)
  have hWit : PolyDecodable Witness :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hCoord hCoord))
  have hRaw := combine Bool.and (combine Bool.and (hInst _ hx) (hWit _ hw))
    (polyCheckRaw (hx.comp polyFirstFrame) (hx.comp polyAfterFrame) hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hRaw ?_
  rintro ⟨x, w⟩
  change verify (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)),
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

/-! ### Membership in NP -/

/-- **BOXICITY AT MOST 2 belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem boxicityTwo_mem_NP :
    boxicityTwoDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 44 * Polynomial.X ^ 2 + Polynomial.C 94 * Polynomial.X,
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BoxicityTwoInstance) x with
  | none => simp [boxicityTwoDec, verify, hx]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [boxicityTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨W, hcheck, hbound⟩ := complete_boxes hx hw hf
      refine ⟨bitEncode W, hbound, ?_⟩
      rw [verify_eq_check hx (bitDecode_bitEncode W), wf_iff_gcOk.mpr hw, hcheck]
      rfl
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Witness) w with
      | none => simp [verify, hw] at hv
      | some W =>
        rw [verify_eq_check hx hw, Bool.and_eq_true, wf_iff_gcOk] at hv
        exact ⟨hv.1, feasible_of_check hv.2⟩

end MetaMathlibExt.Complexity.NPComplete.BoxicityTwo
