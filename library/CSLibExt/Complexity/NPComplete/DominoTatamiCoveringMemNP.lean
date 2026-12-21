/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominoTatamiCoveringDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# DOMINO TATAMI COVERING belongs to NP

The certificate lists both ends of the dominoes in parallel, and a depth for each input cell.
Checking that the ends are distinct, occur in the input and number as many as the input cells
also rules out repeated input cells. Only the certificate's ends must be canonically encoded:
this makes it possible to count them as raw frames without imposing any restriction on the input.
For each possible lower left corner in the region we test the other three cells, and require
some pair of ends inside every full block. Connectivity is witnessed by descent to a common root;
distances from the root give short depth labels.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominoTatamiCovering

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Cell := ℕ × ℕ
private abbrev Bits := List Bool

private def east (p : Cell) : Cell := (p.1 + 1, p.2)
private def north (p : Cell) : Cell := (p.1, p.2 + 1)
private def diagonal (p : Cell) : Cell := (p.1 + 1, p.2 + 1)

private def Covers (i u v : List Cell) : Prop :=
  (u ++ v).Nodup ∧ (u ++ v).length = i.length ∧ (u ++ v) ⊆ i ∧
  u.length = v.length ∧
  (∀ e ∈ u.zip v, east e.1 = e.2 ∨ north e.1 = e.2) ∧
  ∀ p ∈ i, east p ∈ i → north p ∈ i → diagonal p ∈ i →
    ∃ e ∈ u.zip v, e.1 ∈ blockCells p ∧ e.2 ∈ blockCells p

private def tip (d : Cell × Bool) : Cell := if d.2 then east d.1 else north d.1

private theorem ends_perm (ds : List (Cell × Bool)) :
    (ds.map Prod.fst ++ ds.map tip).Perm (ds.flatMap dominoCells) := by
  have he : dominoCells = fun d => [d.1, tip d] := by
    funext d
    simp only [dominoCells, tip, east, north]
    split <;> rfl
  rw [he, List.map_eq_flatMap (f := tip)]
  exact List.map_append_flatMap_perm ds Prod.fst (fun d => [tip d])

private theorem covers_of_solution {i : List Cell} (hn : i.Nodup)
    (hf : DominoTatamiCoveringFeasible i) : ∃ u v, Covers i u v := by
  obtain ⟨ds, hd, ht⟩ := hf
  have hp := (ends_perm ds).trans hd
  refine ⟨ds.map Prod.fst, ds.map tip, hp.nodup_iff.mpr hn, hp.length_eq, hp.subset,
    by simp, ?_, ?_⟩
  · rw [List.zip_map']
    intro e he
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp he
    simp only [tip]
    split <;> simp
  · intro p hp he hn hd
    have hall : ∀ c ∈ blockCells p, c ∈ i := by
      change ∀ c ∈ [p, east p, north p, diagonal p], c ∈ i
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hp, he, hn, hd⟩
    obtain ⟨d, hmem, hin⟩ := ht p hall
    rw [List.zip_map']
    refine ⟨(d.1, tip d), List.mem_map_of_mem (f := fun a => (a.1, tip a)) hmem,
      hin _ ?_, hin _ ?_⟩ <;> simp only [dominoCells, tip, east, north] <;> split <;> simp

private theorem Covers.perm {i u v : List Cell} (h : Covers i u v) : (u ++ v).Perm i :=
  (h.1.subperm h.2.2.1).perm_of_length_le h.2.1.ge

private theorem Covers.solution {i u v : List Cell} (h : Covers i u v) :
    i.Nodup ∧ DominoTatamiCoveringFeasible i := by
  have hp := h.perm
  obtain ⟨hn, _, _, hl, hdir, ht⟩ := h
  let tile : Cell × Cell → Cell × Bool := fun e => (e.1, decide (east e.1 = e.2))
  have cells (e) (he : e ∈ u.zip v) : dominoCells (tile e) = [e.1, e.2] := by
    simp only [dominoCells, tile, decide_eq_true_eq]
    change (if east e.1 = e.2 then [e.1, east e.1] else [e.1, north e.1]) = _
    split
    · next h => rw [h]
    · next h => rw [(hdir e he).resolve_left h]
  refine ⟨hp.nodup_iff.mp hn, (u.zip v).map tile, ?_, ?_⟩
  · rw [List.flatMap_map]
    have he : ((u.zip v).flatMap (fun e => dominoCells (tile e))) =
        (u.zip v).flatMap (fun e => [e.1, e.2]) := by
      exact congrArg List.flatten (List.map_congr_left cells)
    rw [he]
    have h := List.map_append_flatMap_perm (u.zip v) Prod.fst (fun e => [e.2])
    rw [← List.map_eq_flatMap, List.map_fst_zip hl.le, List.map_snd_zip hl.ge] at h
    exact h.symm.trans hp
  · intro p hblock
    obtain ⟨e, he, h₁, h₂⟩ := ht p (hblock _ (by simp [blockCells]))
      (hblock _ (by simp [blockCells, east])) (hblock _ (by simp [blockCells, north]))
      (hblock _ (by simp [blockCells, diagonal]))
    refine ⟨tile e, List.mem_map_of_mem he, ?_⟩
    simp [cells e he, h₁, h₂]

/-! ### A certificate of connectivity -/

private def Ranked (i : List Cell) (r : List ℕ) : Prop :=
  ∃ root ∈ i, i.length = r.length ∧ ∀ a ∈ i.zip r, a.1 = root ∨
    ∃ b ∈ i.zip r, latticeGraph.Adj a.1 b.1 ∧ b.2 < a.2

private theorem Ranked.connected {i : List Cell} {r : List ℕ} (h : Ranked i r) (hn : i.Nodup) :
    (latticeGraph.comap i.get).Connected := by
  obtain ⟨root, hr, hl, step⟩ := h
  obtain ⟨s, rfl⟩ := List.mem_iff_get.mp hr
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨s, fun v => ?_⟩
  have hfst := List.map_fst_zip hl.le
  have hv : i.get v ∈ (i.zip r).map Prod.fst := hfst.symm ▸ i.get_mem v
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hv
  suffices ∀ n : ℕ, ∀ a ∈ i.zip r, a.2 = n → ∀ w, a.1 = i.get w →
      (latticeGraph.comap i.get).Reachable s w from this _ a ha rfl v he
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hdepth w hw
    rcases step a ha with h | ⟨b, hb, hadj, hlt⟩
    · rw [hn.get_inj_iff.mp (hw.symm.trans h)]
    · have hmem : b.1 ∈ i := by rw [← hfst]; exact List.mem_map_of_mem hb
      obtain ⟨z, hz⟩ := List.mem_iff_get.mp hmem
      refine (ih b.2 (hlt.trans_eq hdepth) b hb rfl z hz.symm).trans ?_
      rw [hw, ← hz] at hadj
      exact (show (latticeGraph.comap i.get).Adj z w from hadj.symm).reachable

private theorem ranks_of_connected {i : List Cell} (hc : (latticeGraph.comap i.get).Connected) :
    ∃ r, Ranked i r ∧ ∀ d ∈ r, d < i.length := by
  obtain ⟨s⟩ := hc.nonempty
  let G := latticeGraph.comap i.get
  let f := fun w => (i.get w, G.dist s w)
  let entries := List.ofFn f
  have hfst : entries.map Prod.fst = i := by
    rw [show entries = List.ofFn f from rfl, List.map_ofFn]
    exact List.ofFn_get i
  refine ⟨entries.map Prod.snd, ⟨i.get s, i.get_mem s, by simp [entries], ?_⟩, ?_⟩
  · have hz : i.zip (entries.map Prod.snd) = entries := by
      conv => lhs; arg 1; rw [← hfst]
      rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
    rw [hz]
    intro a ha
    obtain ⟨w, rfl⟩ := List.mem_ofFn.mp ha
    by_cases hw : w = s
    · exact Or.inl (congrArg i.get hw)
    obtain ⟨z, hz, hd⟩ := SimpleGraph.exists_parent hc hw
    exact Or.inr ⟨f z, List.mem_ofFn.mpr ⟨z, rfl⟩, hz, Nat.lt_of_succ_le hd.le⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    obtain ⟨w, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨p, hp, he⟩ := hc.exists_path_of_dist s w
    simpa only [he, Fintype.card_fin] using hp.length_lt

/-! ### The verifier on raw bit strings -/

private def cell (p : Bits) : Cell := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem cell_eq {p : Bits} {a : Cell} (h : bitDecode p = some a) : cell p = a := by
  obtain ⟨x, y⟩ := a
  obtain ⟨hx, hy⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hx) (Option.some.inj hy)

private def canon (u : Bits) : Bool := allF (fun _ p => decide (bitEncode (cell p) = p)) [] u

private theorem canon_iff (u : Bits) : canon u = true ↔ ∃ l : List Cell, u = bitEncode l := by
  constructor
  · intro h
    unfold canon allF at h
    cases hb : undelimitBlocks u with
    | none => simp [hb] at h
    | some bs =>
      simp only [hb, List.all_eq_true, decide_eq_true_eq] at h
      refine ⟨bs.map cell, ?_⟩
      have he : (bs.map cell).map bitEncode = bs := by
        rw [List.map_map, Function.comp_def, List.map_congr_left (g := id) h, List.map_id]
      change u = (((bs.map cell).map bitEncode).map delimit).flatten
      rw [he, blocks_decode_sound hb]
  · rintro ⟨l, rfl⟩
    change allF _ [] ((l.map bitEncode).map delimit).flatten = true
    simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true, List.mem_map,
      decide_eq_true_eq]
    rintro p ⟨a, _, rfl⟩
    rw [cell_eq (bitDecode_bitEncode a)]

private theorem distinct_iff (l : List Cell) :
    FrameCount.countCheck false (bitEncode l) [true, true] = true ↔ l.Nodup := by
  have hi : Function.Injective (bitEncode (α := Cell)) :=
    Function.LeftInverse.injective (g := fun p => (bitDecode (α := Cell) p).getD (0, 0))
      fun a => by simp
  change FrameCount.countCheck false ((l.map bitEncode).map delimit).flatten _ = true ↔ _
  rw [← List.nodup_map_iff hi, List.nodup_iff_count_le_one]
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true,
    List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ l.map bitEncode
    · exact Nat.le_of_lt_succ (h a ha)
    · simp [List.count_eq_zero_of_not_mem ha]
  · exact fun h a _ => Nat.lt_succ_of_le (h a)

-- The same lockstep loop also compares the number of ends with the number of input cells.
private def listed (x p _ : Bits) : Bool := anyF (fun a b => decide (cell a = cell b)) p x

private def oriented (_ p q : Bits) : Bool :=
  decide (east (cell p) = cell q) || decide (north (cell p) = cell q)

private def inside (p q : Bits) : Bool :=
  decide (cell p = cell q) || oriented [] p q || decide (diagonal (cell p) = cell q)

private def full (x p : Bits) : Bool :=
  anyF (fun a b => decide (east (cell a) = cell b)) p x &&
  anyF (fun a b => decide (north (cell a) = cell b)) p x &&
  anyF (fun a b => decide (diagonal (cell a) = cell b)) p x

private def blockOk (c p : Bits) : Bool :=
  !full (firstFrame c) p ||
    !all2 (fun a b d => !(inside a b && inside a d)) p
      (firstFrame (afterFrame c)) (afterFrame (afterFrame c))

private def noParent (c p r : Bits) : Bool :=
  !((oriented [] (firstFrame c) p || oriented [] p (firstFrame c)) &&
    decide (decodeNat r < decodeNat (afterFrame c)))

private def stepOk (c p r : Bits) : Bool :=
  decide (cell p = cell (firstFrame c)) ||
    !all2 noParent (delimit p ++ r) (firstFrame (afterFrame c)) (afterFrame (afterFrame c))

private def rootOk (c s : Bits) : Bool :=
  all2 stepOk (delimit s ++ c) (firstFrame c) (afterFrame c)

private def check (x u v r : Bits) : Bool :=
  FrameCount.countCheck false (u ++ v) [true, true] &&
  all2 listed x (u ++ v) x && all2 oriented [] u v &&
  allF blockOk (delimit x ++ (delimit u ++ v)) x && anyF rootOk (delimit x ++ r) x

private def verifyParts (x u v r : Bits) : Bool :=
  (bitDecode (α := List Cell) x).isSome && canon u && canon v &&
  (bitDecode (α := List ℕ) r).isSome && check x u v r

private def verify (q : Bits × Bits) : Bool :=
  verifyParts q.1 (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

/-! ### What the loops check on decoded lists -/

private theorem listed_iff {x : Bits} {i : List Cell} (hx : bitDecode x = some i) (l : List Cell) :
    all2 listed x (bitEncode l) x = true ↔ l.length = i.length ∧ l ⊆ i := by
  have h : ∀ p q a b, bitDecode p = some a → bitDecode q = some (b : Cell) →
      listed x p q = decide ((a : Cell) ∈ i) := by
    intro p q a b hp _
    rw [listed, anyF_decode hx (Q := fun w => decide (a = w)) fun t w ht => by
      rw [cell_eq hp, cell_eq ht]]
    rw [Bool.eq_iff_iff]
    simp
  rw [all2_decode (bitDecode_bitEncode l) hx (Q := fun a _ => decide (a ∈ i)) h,
    Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun hl => ?_
  rw [List.all_eq_true]
  constructor
  · intro hall a ha
    have hm : a ∈ (l.zip i).map Prod.fst := by rw [List.map_fst_zip hl.le]; exact ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    exact of_decide_eq_true (hall e he)
  · intro hs e he
    exact decide_eq_true (hs (by rw [← List.map_fst_zip hl.le]; exact List.mem_map_of_mem he))

private theorem full_iff {x : Bits} {i : List Cell} (hx : bitDecode x = some i) (p : Bits) :
    full x p = true ↔ east (cell p) ∈ i ∧ north (cell p) ∈ i ∧ diagonal (cell p) ∈ i := by
  have h (f : Cell → Cell) : anyF (fun a b => decide (f (cell a) = cell b)) p x = true ↔
      f (cell p) ∈ i := by
    rw [anyF_decode hx (Q := fun a => decide (f (cell p) = a)) fun b a hb => by rw [cell_eq hb]]
    simp
  rw [full, Bool.and_eq_true, Bool.and_eq_true, h east, h north, h diagonal, and_assoc]

private theorem inside_iff (p q : Bits) : inside p q = true ↔ cell q ∈ blockCells (cell p) := by
  change inside p q = true ↔ cell q ∈ [cell p, east (cell p), north (cell p), diagonal (cell p)]
  simp only [inside, oriented, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false]
  grind

private theorem blocks_iff {x : Bits} {i : List Cell} (hx : bitDecode x = some i)
    {u v : List Cell} (hl : u.length = v.length) :
    allF blockOk (delimit x ++ (delimit (bitEncode u) ++ bitEncode v)) x = true ↔
      ∀ p ∈ i, east p ∈ i → north p ∈ i → diagonal p ∈ i →
        ∃ e ∈ u.zip v, e.1 ∈ blockCells p ∧ e.2 ∈ blockCells p := by
  classical
  let ok := fun p => east p ∈ i → north p ∈ i → diagonal p ∈ i →
    ∃ e ∈ u.zip v, e.1 ∈ blockCells p ∧ e.2 ∈ blockCells p
  rw [allF_decode hx (Q := fun a => decide (ok a)) ?_]
  · simp only [List.all_eq_true, decide_eq_true_eq, ok]
  intro p a hp
  simp only [blockOk, firstFrame_delimit, afterFrame_delimit]
  rw [all2_decode (bitDecode_bitEncode u) (bitDecode_bitEncode v)
    (Q := fun b d => !decide (b ∈ blockCells a ∧ d ∈ blockCells a)) ?_]
  · rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      full_iff hx, cell_eq hp, hl, decide_true, Bool.true_and, List.all_eq_true,
      decide_eq_true_eq, ok]
    push Not
    tauto
  · intro b d w z hb hd
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
      inside_iff, cell_eq hp, cell_eq hb, cell_eq hd, decide_eq_true_eq]

private theorem adj_iff (a b : Bits) :
    (oriented [] a b || oriented [] b a) = true ↔ latticeGraph.Adj (cell a) (cell b) := by
  simp only [oriented, Bool.or_eq_true, decide_eq_true_eq, latticeGraph, SimpleGraph.boxProd_adj,
    SimpleGraph.hasse_adj, Nat.covBy_iff_add_one_eq, east, north, Prod.ext_iff]
  grind

private theorem ranks_iff {x y : Bits} {i : List Cell} {r : List ℕ}
    (hx : bitDecode x = some i) (hy : bitDecode y = some r) :
    anyF rootOk (delimit x ++ y) x = true ↔ Ranked i r := by
  classical
  let good (s : Cell) (p : Cell) (d : ℕ) := p = s ∨
    ∃ b ∈ i.zip r, latticeGraph.Adj p b.1 ∧ b.2 < d
  let passes (s : Cell) := i.length = r.length ∧ ∀ a ∈ i.zip r, good s a.1 a.2
  rw [anyF_decode hx (Q := fun s => decide (passes s)) ?_]
  · simp only [Ranked, List.any_eq_true, decide_eq_true_eq, passes, good]
  intro s root hs
  simp only [rootOk, firstFrame_delimit, afterFrame_delimit]
  by_cases hl : i.length = r.length
  · rw [all2_decode hx hy (Q := fun a d => decide (good root a d)) ?_]
    · rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, passes]
    intro p t a d hp ht
    have ht' : decodeNat t = d := Option.some.inj ht
    simp only [stepOk, firstFrame_delimit, afterFrame_delimit]
    rw [all2_decode hx hy (Q := fun b k => !decide (latticeGraph.Adj a b ∧ k < d)) ?_]
    · rw [Bool.eq_iff_iff]
      simp only [cell_eq hp, cell_eq hs, hl, decide_true, Bool.true_and, Bool.or_eq_true,
        decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true, good]
      push Not
      rfl
    · intro q z b k hq hz
      have hz' : decodeNat z = k := Option.some.inj hz
      rw [Bool.eq_iff_iff]
      simp only [noParent, firstFrame_delimit, afterFrame_delimit, ht', hz', Bool.not_eq_true',
        ← Bool.not_eq_true, Bool.and_eq_true, adj_iff, cell_eq hp, cell_eq hq, decide_eq_true_eq]
  · change (undelimitBlocks x).bind (List.mapM bitDecode) = some i at hx
    change (undelimitBlocks y).bind (List.mapM bitDecode) = some r at hy
    obtain ⟨xs, hxs, hi⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨ys, hys, hr⟩ := Option.bind_eq_some_iff.mp hy
    simp only [passes, all2, hxs, hys, ← length_eq_of_mapM_eq_some bitDecode hi,
      ← length_eq_of_mapM_eq_some bitDecode hr, hl, false_and, decide_false, Bool.false_and]

private theorem check_iff {x y : Bits} {i : List Cell} {r : List ℕ}
    (hx : bitDecode x = some i) (hy : bitDecode y = some r) (u v : List Cell) :
    check x (bitEncode u) (bitEncode v) y = true ↔ Covers i u v ∧ Ranked i r := by
  have happ : bitEncode u ++ bitEncode v = bitEncode (u ++ v) := by
    change ((u.map bitEncode).map delimit).flatten ++ ((v.map bitEncode).map delimit).flatten =
      (((u ++ v).map bitEncode).map delimit).flatten
    rw [List.map_append, List.map_append, List.flatten_append]
  rw [check, happ, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    distinct_iff, listed_iff hx, ranks_iff hx hy,
    all2_decode (bitDecode_bitEncode u) (bitDecode_bitEncode v)
      (Q := fun a b => decide (east a = b) || decide (north a = b))
      (fun p q a b hp hq => by rw [oriented, cell_eq hp, cell_eq hq])]
  simp only [Covers, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  by_cases hl : u.length = v.length
  · rw [blocks_iff hx hl]
    tauto
  · simp [hl]

/-! ### Polynomial running time -/

-- Appending a high one makes the total natural-number decoder injective on raw strings.
private theorem polyCanon {u : Bits → Bits} (hu : IsPolyTime u) :
    IsPolyTime fun s => canon (u s) := by
  have hnorm := NormalizeMachine.isPolyTime_normalizeNat
  have hcell : IsPolyTime fun s => bitEncode (cell (afterFrame s)) := by
    have h := polyPack ((polyAfterFrame.comp polyFirstFrame).comp hnorm)
      ((polyAfterFrame.comp polyAfterFrame).comp hnorm)
    change IsPolyTime fun s => delimit (bitEncode (cell (afterFrame s)).1) ++
      bitEncode (cell (afterFrame s)).2
    simpa only [Function.comp_def, normalizeNat_eq_encode_decode, cell,
      BinaryNatEncoding.bitEncode_nat] using h
  have heq : IsPolyTime fun s => decide (bitEncode (cell (afterFrame s)) = afterFrame s) := by
    have hinj : Function.Injective (fun p : Bits => decodeNat (p ++ [true])) := by
      intro p q h
      have he := congrArg encodeNat h
      simp only [← normalizeNat_eq_encode_decode, normalizeNat, List.getLast?_append,
        List.getLast?_singleton] at he
      exact List.append_cancel_right he
    have h := polyNatEq (polyAppend hcell (polyConst [true]))
      (polyAppend polyAfterFrame (polyConst [true]))
    simpa only [hinj.eq_iff] using h
  exact polyAllF (P := fun _ p => decide (bitEncode (cell p) = p)) heq (polyConst []) hu

private theorem polyCellEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (cell (a s) = cell (b s)) := by
  simp only [cell, Prod.mk.injEq, Bool.decide_and]
  exact combine Bool.and (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame))

private theorem polyEast {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (east (cell (a s)) = cell (b s)) := by
  simp only [cell, east, Prod.mk.injEq, Bool.decide_and]
  exact combine Bool.and
    (MaximumWeightConnectedSubgraph.polyNatAdd (ha.comp polyFirstFrame) (polyConst [true])
      (hb.comp polyFirstFrame)) (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame))

private theorem polyNorth {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (north (cell (a s)) = cell (b s)) := by
  simp only [cell, north, Prod.mk.injEq, Bool.decide_and]
  exact combine Bool.and (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (MaximumWeightConnectedSubgraph.polyNatAdd (ha.comp polyAfterFrame) (polyConst [true])
      (hb.comp polyAfterFrame))

private theorem polyDiagonal {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (diagonal (cell (a s)) = cell (b s)) := by
  simp only [cell, diagonal, Prod.mk.injEq, Bool.decide_and]
  exact combine Bool.and
    (MaximumWeightConnectedSubgraph.polyNatAdd (ha.comp polyFirstFrame) (polyConst [true])
      (hb.comp polyFirstFrame))
    (MaximumWeightConnectedSubgraph.polyNatAdd (ha.comp polyAfterFrame) (polyConst [true])
      (hb.comp polyAfterFrame))

private theorem polyOriented {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => oriented [] (a s) (b s) :=
  combine Bool.or (polyEast ha hb) (polyNorth ha hb)

private theorem polyInside {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => inside (a s) (b s) :=
  combine Bool.or (combine Bool.or (polyCellEq ha hb) (polyOriented ha hb)) (polyDiagonal ha hb)

private theorem polyBlockOk : IsPolyTime fun s => blockOk (firstFrame s) (afterFrame s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hx := hf.comp hf
  have hfull : IsPolyTime fun s => full (firstFrame (firstFrame s)) (afterFrame s) := by
    unfold full
    refine combine Bool.and (combine Bool.and ?_ ?_) ?_
    · exact polyAnyF (P := fun a b => decide (east (cell a) = cell b)) (polyEast hf ha) ha hx
    · exact polyAnyF (P := fun a b => decide (north (cell a) = cell b)) (polyNorth hf ha) ha hx
    · exact polyAnyF (P := fun a b => decide (diagonal (cell a) = cell b))
        (polyDiagonal hf ha) ha hx
  exact combine Bool.or (polyNotB hfull) (polyNotB
    (polyAll2 (P := fun a b d => !(inside a b && inside a d))
      (polyNotB (combine Bool.and (polyInside hf (ha.comp hf)) (polyInside hf (ha.comp ha))))
      ha ((hf.comp ha).comp hf) ((hf.comp ha).comp ha)))

private theorem polyRootOk : IsPolyTime fun s => rootOk (firstFrame s) (afterFrame s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hp := ha.comp hf
  have hr := ha.comp ha
  have hno : IsPolyTime fun s => noParent (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNotB (combine Bool.and (combine Bool.or (polyOriented (hf.comp hf) hp)
      (polyOriented hp (hf.comp hf))) (polyNatLt hr (hf.comp ha)))
  have hstep : IsPolyTime fun s => stepOk (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyCellEq hp (hf.comp hf)) (polyNotB (polyAll2 hno (polyPack hp hr)
      ((hf.comp ha).comp hf) ((hf.comp ha).comp ha)))
  exact polyAll2 hstep (polyPack ha hf) (hf.comp hf) (hf.comp ha)

private theorem polyCheck {x u v r : Bits → Bits} (hx : IsPolyTime x) (hu : IsPolyTime u)
    (hv : IsPolyTime v) (hr : IsPolyTime r) :
    IsPolyTime fun s => check (x s) (u s) (v s) (r s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hcount := (polyPair (polyAppend hu hv) (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)
  have hlisted : IsPolyTime fun s => listed (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAnyF (P := fun a b => decide (cell a = cell b)) (polyCellEq hf ha) (ha.comp hf) hf
  have hdir := polyAll2 (P := oriented) (polyOriented (ha.comp hf) (ha.comp ha))
    (polyConst []) hu hv
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hcount (polyAll2 hlisted hx (polyAppend hu hv) hx)) hdir)
    (polyAllF polyBlockOk (polyPack hx (polyPack hu hv)) hx))
    (polyAnyF polyRootOk (polyPack hx hr) hx)

private theorem polyVerify : IsPolyTime verify := by
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hbits
  have hw := polyAfterFrame.comp hbits
  have hu := hw.comp polyFirstFrame
  have hv := (hw.comp polyAfterFrame).comp polyFirstFrame
  have hr := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hdec := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hdec _ hx) (polyCanon hu)) (polyCanon hv))
    (polyDecodable_list polyDecodable_nat _ hr)) (polyCheck hx hu hv hr)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, verifyParts]

/-! ### A short certificate for every yes-instance -/

-- Canonicalizing a cell can add at most three bits: two in its framed first coordinate
-- and one in its second. The list framing doubles this overhead and adds one marker per cell.
private theorem ends_bound {x : Bits} {i u v : List Cell} (hx : bitDecode x = some i)
    (hp : (u ++ v).Perm i) : (bitEncode u).length + (bitEncode v).length ≤ 9 * x.length := by
  let cost (p : Cell) := (bitEncode p).length - 3
  have hcost : ∀ b a, bitDecode b = some a → cost a ≤ b.length := by
    rintro b ⟨m, n⟩ hb
    obtain ⟨p, q, rfl, hm, hn⟩ := decoded_pair_parts hb
    have he (s : Bits) (a : ℕ) (h : bitDecode s = some a) :
        (bitEncode a).length ≤ s.length + 1 := by
      rw [BinaryNatEncoding.bitEncode_nat, ← (Option.some.inj h : decodeNat s = a),
        ← normalizeNat_eq_encode_decode]
      exact length_normalizeNat_le s
    have := he p m hm
    have := he q n hn
    change (delimit (bitEncode m) ++ bitEncode n).length - 3 ≤ _
    simp only [List.length_append, length_delimit]
    omega
  have hlen (l : List Cell) : (bitEncode l).length ≤ 2 * (l.map cost).sum + 7 * l.length := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons a l ih =>
      change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
      simp only [List.length_append, length_delimit, List.map_cons, List.sum_cons, List.length_cons]
      unfold cost at *
      omega
  have hs := sum_le_of_decode cost hcost hx
  rw [← (hp.map cost).sum_eq, List.map_append, List.sum_append] at hs
  have hl := hp.length_eq.le.trans (decoded_list_length_le hx)
  rw [List.length_append] at hl
  have := hlen u
  have := hlen v
  omega

private theorem witness_bound {x : Bits} {i u v : List Cell} {r : List ℕ}
    (hx : bitDecode x = some i) (hp : (u ++ v).Perm i) (hr : Ranked i r)
    (hd : ∀ d ∈ r, d < i.length) :
    (delimit (bitEncode u) ++ (delimit (bitEncode v) ++ bitEncode r)).length ≤
      (Polynomial.C 20 * (Polynomial.X + 1) ^ 2).eval x.length := by
  obtain ⟨_, _, hl, _⟩ := hr
  have hi := decoded_list_length_le hx
  have hb := bounded_nat_list_encode_length_le r x.length (hl.ge.trans hi)
    fun d h => (hd d h).trans_le hi
  have := ends_bound hx hp
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

private theorem sound {x u v y : Bits} {i : List Cell} (hx : bitDecode x = some i)
    (h : verifyParts x u v y = true) : WellFormed i ∧ DominoTatamiCoveringFeasible i := by
  simp only [verifyParts, Bool.and_eq_true, canon_iff, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨_, ⟨u, rfl⟩⟩, ⟨v, rfl⟩⟩, ⟨r, hr⟩⟩, hcheck⟩ := h
  obtain ⟨hc, hd⟩ := (check_iff hx hr u v).mp hcheck
  obtain ⟨hn, hf⟩ := hc.solution
  exact ⟨⟨hn, hd.connected hn⟩, hf⟩

/-- **DOMINO TATAMI COVERING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem dominoTatamiCovering_mem_NP :
    dominoTatamiCoveringDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DominoTatamiCoveringInstance) x with
  | none => simp [dominoTatamiCoveringDec, hx, verify, verifyParts]
  | some i =>
    simp only [dominoTatamiCoveringDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hn, hc⟩, hf⟩
      obtain ⟨u, v, huv⟩ := covers_of_solution hn hf
      obtain ⟨r, hr, hd⟩ := ranks_of_connected hc
      refine ⟨delimit (bitEncode u) ++ (delimit (bitEncode v) ++ bitEncode r),
        witness_bound hx huv.perm hr hd, ?_⟩
      simp only [verify, firstFrame_delimit, afterFrame_delimit, verifyParts, hx,
        bitDecode_bitEncode, Option.isSome_some, Bool.and_eq_true, true_and, and_true,
        canon_iff, check_iff hx (bitDecode_bitEncode r)]
      exact ⟨⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, huv, hr⟩
    · rintro ⟨w, _, hw⟩
      exact sound hx (u := firstFrame w) (v := firstFrame (afterFrame w))
        (y := afterFrame (afterFrame w)) hw

end MetaMathlibExt.Complexity.NPComplete.DominoTatamiCovering
