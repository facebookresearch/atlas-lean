/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConsecutiveBlockMinimizationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.FinRange

/-!
# CONSECUTIVE BLOCK MINIMIZATION belongs to NP

A certificate lists the row indices, the column indices in the proposed order and at most
`K` pairs of indices. The pairs must cover the block ends; repetitions and extra pairs do
not help. The column list doubles as a list of all positions at which to check for a block
end. Dropping its first frame implements the lookahead by one position.

Only the two index lists in the certificate need canonical natural-number payloads, so that
counting equal frames detects repeated indices. The instance may use any decodable payloads.
When there are no rows the binary column count can be exponentially large, so the verifier
accepts an empty column list in this case.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.FramedCNF
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Instance := ConsecutiveBlockMinimizationInstance
private abbrev Certificate := List ℕ × List ℕ × List (ℕ × ℕ)
private abbrev Bits := List Bool

private def ends (i : Instance) (σ : Equiv.Perm (Fin i.1)) : Finset (ℕ × ℕ) :=
  (Finset.range i.2.1.length ×ˢ Finset.range i.1).filter fun p =>
    permutedEntry i σ p.1 p.2 = true ∧ permutedEntry i σ p.1 (p.2 + 1) = false

private def order {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun j => (σ j).val

private theorem order_iff {n : ℕ} {L : List ℕ} :
    L.length = n ∧ L.Nodup ∧ (∀ a ∈ L, a < n) ↔ ∃ σ : Equiv.Perm (Fin n), L = order σ := by
  constructor
  · rintro ⟨rfl, hd, hb⟩
    let f : Fin L.length → Fin L.length := fun j => ⟨L.get j, hb _ (List.get_mem _ _)⟩
    have hf : Function.Injective f := fun _ _ h => hd.injective_get (congrArg Fin.val h)
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), (List.ofFn_get L).symm⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨List.length_ofFn, List.nodup_ofFn.mpr (fun _ _ h => σ.injective (Fin.ext h)), ?_⟩
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (σ j).isLt

private theorem mem_order {n j : ℕ} {σ : Equiv.Perm (Fin n)} : j ∈ order σ ↔ j < n := by
  rw [order, List.mem_ofFn]
  exact ⟨by rintro ⟨k, rfl⟩; exact (σ k).isLt,
    fun h => ⟨σ.symm ⟨j, h⟩, by simp⟩⟩

/-! ### Checking the two index lists -/

-- The high bit of a canonical nonzero natural is one; zero has no bits.
private def canonical (_c p : Bits) : Bool := p.getLast?.getD true

private theorem canonical_iff (c p : Bits) :
    canonical c p = true ↔ p = bitEncode (decodeNat p) := by
  rw [canonical, BinaryNatEncoding.bitEncode_nat, ← normalizeNat_eq_encode_decode, normalizeNat]
  cases hp : p.getLast? with
  | none => simp
  | some b => cases b <;> simp

private def indices (xs : Bits) : Bool :=
  allF canonical [] xs && FrameCount.countCheck false xs [true, true] &&
    allF (fun c a => frameLt a c) xs xs

private theorem allF_encode (f : Bits → Bits → Bool) (c : Bits) (L : List ℕ) :
    allF f c (bitEncode L) = true ↔ ∀ a ∈ L, f c (bitEncode a) = true := by
  change allF f c ((L.map bitEncode).map delimit).flatten = true ↔ _
  simp only [allF, undelimitBlocks_flatten_delimit, List.all_map, List.all_eq_true,
    Function.comp_apply]

private theorem canonical_list {xs : Bits} {L : List ℕ} (h : bitDecode xs = some L) :
    allF canonical [] xs = true ↔ xs = bitEncode L := by
  constructor
  · rw [decode_list_nat] at h
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [allF, hp, List.all_eq_true, canonical_iff]
    intro hc
    have hm : ps = (ps.map decodeNat).map bitEncode := by
      rw [List.map_map]
      exact (List.map_id ps).symm.trans (List.map_congr_left hc)
    exact (blocks_decode_sound hp).trans (congrArg (fun l => (l.map delimit).flatten) hm)
  · rintro rfl
    rw [allF_encode]
    intro a _
    rw [canonical_iff, BinaryNatEncoding.bitEncode_nat a, decode_encodeNat,
      BinaryNatEncoding.bitEncode_nat]

private theorem indices_iff {xs : Bits} {L : List ℕ} (h : bitDecode xs = some L) :
    indices xs = true ↔ xs = bitEncode L ∧ L.Nodup ∧ ∀ a ∈ L, a < L.length := by
  simp only [indices, Bool.and_eq_true, and_assoc, canonical_list h]
  refine and_congr_right fun he => ?_
  subst xs
  rw [allF_encode]
  have hi : Function.Injective (bitEncode (α := ℕ)) := fun a b he => by
    simpa only [bitDecode_bitEncode, Option.some.injEq] using congrArg (bitDecode (α := ℕ)) he
  refine and_congr ?_ ?_
  · change FrameCount.countCheck false ((L.map bitEncode).map delimit).flatten _ = true ↔ _
    rw [← List.nodup_map_iff hi, List.nodup_iff_count_eq_one]
    simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true,
      beq_iff_eq, decide_eq_false_iff_not, List.length_cons, List.length_nil]
    exact forall_congr' fun a => forall_congr' fun ha => by
      have := List.count_pos_iff.mpr ha
      omega
  · simp only [frameLt_decode h, BinaryNatEncoding.bitEncode_nat, decode_encodeNat,
      decide_eq_true_eq]

/-! ### The verifier on raw bit strings -/

private def entry (row P j : Bits) : Bool :=
  frameLt j P && (frameAt (frameAt j P) row).headD false

private def pairMatch (key e : Bits) : Bool :=
  decide (decodeNat (firstFrame key) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame key) = decodeNat (afterFrame e))

-- Context for a cell: row contents, column order, row index and candidate ends.
private def cell (c j : Bits) : Bool :=
  let row := firstFrame c
  let P := firstFrame (afterFrame c)
  let r := firstFrame (afterFrame (afterFrame c))
  let E := afterFrame (afterFrame (afterFrame c))
  !entry row P j || entry row (afterFrame P) j || anyF pairMatch (delimit r ++ j) E

private def rowCheck (c r : Bits) : Bool :=
  let A := firstFrame c
  let P := firstFrame (afterFrame c)
  let E := afterFrame (afterFrame c)
  allF cell (delimit (frameAt r A) ++ (delimit P ++ (delimit r ++ E))) P

private def covered (A R P E : Bits) : Bool := allF rowCheck (delimit A ++ (delimit P ++ E)) R

private def fields (N A K R P E : Bits) : Bool :=
  decide (decodeNat [] < decodeNat K) && allF frameCountEq N A &&
    (!frameLt [] A || (all2 (fun _ _ _ => true) [] R A && frameCountEq N P &&
      indices R && indices P && !frameLt K E && covered A R P E))

private def raw (x w : Bits) : Bool :=
  fields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (afterFrame (afterFrame w))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    raw q.1 q.2

/-! ### From raw frames to block ends -/

private theorem entry_eq {row : Bits} {B : List Bool} (h : bitDecode row = some B)
    (L : List ℕ) (hb : ∀ a ∈ L, a < B.length) (j : ℕ) :
    entry row (bitEncode L) (bitEncode j) = L[j]?.elim false (fun a => B.getD a false) := by
  have hd := bitDecode_bitEncode L
  have hj : decodeNat (bitEncode j) = j := by simp
  rw [entry, frameLt_decode hd]
  by_cases hjl : decodeNat (bitEncode j) < L.length
  · have hp := Option.some.inj (frameAt_decode hd hjl)
    have ha := hb _ (List.getElem_mem hjl)
    have hi : decodeNat (frameAt (bitEncode j) (bitEncode L)) < B.length := by
      rw [hp]
      exact ha
    have hq := bool_eq_of_decode (frameAt_decode h hi)
    conv_rhs => rw [← hj, List.getElem?_eq_getElem hjl]
    rw [decide_eq_true hjl, Bool.true_and, hq, List.headD_cons, ← List.getD_eq_getElem B false hi,
      hp]
    rfl
  · rw [decide_eq_false hjl, Bool.false_and, List.getElem?_eq_none (by omega)]
    rfl

private theorem after_order (L : List ℕ) : afterFrame (bitEncode L) = bitEncode L.tail := by
  cases L with
  | nil => rfl
  | cons a L => exact afterFrame_delimit (bitEncode a) (bitEncode L)

private theorem pair_iff {e : Bits} {E : List (ℕ × ℕ)} (he : bitDecode e = some E) (r j : ℕ) :
    anyF pairMatch (delimit (bitEncode r) ++ bitEncode j) e = true ↔ (r, j) ∈ E := by
  rw [anyF_decode (Q := fun a => decide ((r, j) = a)) he]
  · simp
  · rintro p ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := decode_pair_fields hp
    simp [pairMatch, Option.some.inj ha, Option.some.inj hb]

private theorem cell_iff {i : Instance} (hw : WellFormed i) {A e : Bits}
    (ha : bitDecode A = some i.2.1) {E : List (ℕ × ℕ)} (he : bitDecode e = some E)
    (σ : Equiv.Perm (Fin i.1)) {r : ℕ} (hr : r < i.2.1.length) (j : ℕ) :
    cell (delimit (frameAt (bitEncode r) A) ++
      (delimit (bitEncode (order σ)) ++ (delimit (bitEncode r) ++ e))) (bitEncode j) = true ↔
      (permutedEntry i σ r j = true → permutedEntry i σ r (j + 1) = false → (r, j) ∈ E) := by
  have hr' : decodeNat (bitEncode r) < i.2.1.length := by simpa
  have hrow : bitDecode (frameAt (bitEncode r) A) = some i.2.1[r] := by
    simpa using frameAt_decode ha hr'
  have hb : ∀ a ∈ order σ, a < i.2.1[r].length := fun a h => by
    rw [hw.1 _ (List.getElem_mem hr)]
    exact mem_order.mp h
  have ht : ∀ a ∈ (order σ).tail, a < i.2.1[r].length :=
    fun a h => hb a (List.mem_of_mem_tail h)
  have hval (k : ℕ) : (order σ)[k]?.elim false (fun a => i.2.1[r].getD a false) =
      permutedEntry i σ r k := by
    rw [order, List.getElem?_ofFn, permutedEntry, List.getD_eq_getElem _ _ hr]
    split <;> rfl
  simp only [cell, firstFrame_delimit, afterFrame_delimit, after_order, entry_eq hrow _ hb,
    entry_eq hrow _ ht, List.getElem?_tail, hval, Bool.or_eq_true, pair_iff he]
  cases permutedEntry i σ r j <;> cases permutedEntry i σ r (j + 1) <;> simp

private theorem covered_iff {i : Instance} (hw : WellFormed i) {A e : Bits}
    (ha : bitDecode A = some i.2.1) {E : List (ℕ × ℕ)} (he : bitDecode e = some E)
    (τ : Equiv.Perm (Fin i.2.1.length)) (σ : Equiv.Perm (Fin i.1)) :
    covered A (bitEncode (order τ)) (bitEncode (order σ)) e = true ↔ ends i σ ⊆ E.toFinset := by
  simp only [covered, allF_encode, mem_order, rowCheck, firstFrame_delimit, afterFrame_delimit]
  constructor
  · intro h p hp
    obtain ⟨⟨hr, hj⟩, hx, hy⟩ : (p.1 < i.2.1.length ∧ p.2 < i.1) ∧
        permutedEntry i σ p.1 p.2 = true ∧ permutedEntry i σ p.1 (p.2 + 1) = false := by
      simpa [ends] using hp
    exact List.mem_toFinset.mpr ((cell_iff hw ha he σ hr p.2).mp (h _ hr _ hj) hx hy)
  · intro h r hr j hj
    refine (cell_iff hw ha he σ hr j).mpr fun hx hy => List.mem_toFinset.mp (h ?_)
    simp [ends, hr, hj, hx, hy]

private theorem valid_indices {xs : Bits} {L : List ℕ} (h : bitDecode xs = some L) (n : ℕ) :
    (L.length = n ∧ indices xs = true) ↔ ∃ σ : Equiv.Perm (Fin n), xs = bitEncode (order σ) := by
  rw [indices_iff h]
  constructor
  · rintro ⟨hl, rfl, hd, hb⟩
    obtain ⟨σ, rfl⟩ := order_iff.mp ⟨hl, hd, by rwa [← hl]⟩
    exact ⟨σ, rfl⟩
  · rintro ⟨σ, rfl⟩
    rw [bitDecode_bitEncode, Option.some.injEq] at h
    subst L
    rw [show (order σ).length = n from List.length_ofFn]
    exact ⟨rfl, rfl, (order_iff.mpr ⟨σ, rfl⟩).2⟩

private theorem fields_iff {i : Instance} {N A K R P e : Bits} {rs ps : List ℕ}
    {E : List (ℕ × ℕ)} (hn : bitDecode N = some i.1) (ha : bitDecode A = some i.2.1)
    (hk : bitDecode K = some i.2.2) (hr : bitDecode R = some rs) (hp : bitDecode P = some ps)
    (he : bitDecode e = some E) :
    fields N A K R P e = true ↔ WellFormed i ∧ (i.2.1 = [] ∨
      ∃ τ : Equiv.Perm (Fin i.2.1.length), ∃ σ : Equiv.Perm (Fin i.1),
        R = bitEncode (order τ) ∧ P = bitEncode (order σ) ∧ E.length ≤ i.2.2 ∧
        ends i σ ⊆ E.toFinset) := by
  have hshape : allF frameCountEq N A = true ↔ ∀ row ∈ i.2.1, row.length = i.1 := by
    rw [allF_decode (Q := fun row => decide (row.length = i.1)) ha]
    · simp
    · intro b row hb
      rw [frameCountEq_decode hb, Option.some.inj hn]
  have hlen : all2 (fun _ _ _ => true) [] R A = true ↔ rs.length = i.2.1.length := by
    rw [all2_decode (Q := fun _ _ => true) hr ha (fun _ _ _ _ _ _ => rfl)]
    simp
  have hzero : decodeNat [] = 0 := rfl
  simp only [fields, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hshape, hlen,
    frameCountEq_decode hp, frameLt_decode ha, frameLt_decode he, Option.some.inj hn,
    Option.some.inj hk, hzero, decide_eq_true_eq, decide_eq_false_iff_not, not_lt,
    Nat.le_zero, List.length_eq_zero_iff]
  rw [show (0 < i.2.2 ∧ ∀ row ∈ i.2.1, row.length = i.1) ↔ WellFormed i from and_comm]
  refine and_congr_right fun hw => or_congr Iff.rfl ?_
  constructor
  · rintro ⟨⟨⟨⟨⟨hl, hm⟩, hR⟩, hP⟩, hE⟩, hc⟩
    obtain ⟨τ, rfl⟩ := (valid_indices hr _).mp ⟨hl, hR⟩
    obtain ⟨σ, rfl⟩ := (valid_indices hp _).mp ⟨hm, hP⟩
    exact ⟨τ, σ, rfl, rfl, hE, (covered_iff hw ha he τ σ).mp hc⟩
  · rintro ⟨τ, σ, rfl, rfl, hE, hc⟩
    obtain ⟨hl, hR⟩ := (valid_indices hr _).mpr ⟨τ, rfl⟩
    obtain ⟨hm, hP⟩ := (valid_indices hp _).mpr ⟨σ, rfl⟩
    exact ⟨⟨⟨⟨⟨hl, hm⟩, hR⟩, hP⟩, hE⟩, (covered_iff hw ha he τ σ).mpr hc⟩

/-! ### Polynomial time -/

private theorem polyIndices {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => indices (f s) := by
  have hscan (p : Bits) (b : Bool) :
      scan (fun _ a => (a, [])) (fun a => [a]) b p = [p.getLast?.getD b] := by
    induction p generalizing b with
    | nil => rfl
    | cons a p ih => simp [scan, ih, List.getLast?_cons]
  have hc : IsPolyTime (fun s => canonical (firstFrame s) (afterFrame s)) := by
    have h := polyHead (polyAfterFrame.comp
      (polyScan (fun _ a => (a, [])) (fun a => [a]) true))
    simpa only [Function.comp_def, hscan, List.headD_cons, canonical] using h
  have hnd := (polyPair hf (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  have hlt : IsPolyTime (fun s => frameLt (afterFrame s) (firstFrame s)) :=
    polyFrameLt polyAfterFrame polyFirstFrame
  exact combine Bool.and (combine Bool.and (polyAllF hc (polyConst []) hf) hnd)
    (polyAllF (P := fun c a => frameLt a c) hlt hf hf)

private theorem polyEntry {row p j : Bits → Bits} (ha : IsPolyTime row) (hp : IsPolyTime p)
    (hj : IsPolyTime j) : IsPolyTime fun s => entry (row s) (p s) (j s) :=
  combine Bool.and (polyFrameLt hj hp) (polyHead (polyFrameAt (polyFrameAt hj hp) ha))

private theorem polyCovered {a r p e : Bits → Bits} (ha : IsPolyTime a) (hr : IsPolyTime r)
    (hp : IsPolyTime p) (he : IsPolyTime e) :
    IsPolyTime fun s => covered (a s) (r s) (p s) (e s) := by
  have hl := polyFirstFrame
  have ht := polyAfterFrame
  have hmatch : IsPolyTime fun s => pairMatch (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hl.comp hl) (ht.comp hl)) (polyNatEq (hl.comp ht) (ht.comp ht))
  have hcell : IsPolyTime fun s => cell (firstFrame s) (afterFrame s) := by
    have hrow := hl.comp hl
    have hP := (hl.comp ht).comp hl
    have hrest := (hl.comp ht).comp ht
    exact combine Bool.or (combine Bool.or (polyNotB (polyEntry hrow hP ht))
      (polyEntry hrow (hP.comp ht) ht))
      (polyAnyF hmatch (polyPack (hrest.comp hl) ht) (hrest.comp ht))
  have hrow : IsPolyTime fun s => rowCheck (firstFrame s) (afterFrame s) := by
    have hP := (hl.comp ht).comp hl
    exact polyAllF hcell (polyPack (polyFrameAt ht (hl.comp hl))
      (polyPack hP (polyPack ht ((hl.comp ht).comp ht)))) hP
  exact polyAllF hrow (polyPack ha (polyPack hp he)) hr

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => raw (x s) (w s) := by
  have hl := polyFirstFrame
  have ht := polyAfterFrame
  have hN := hx.comp hl
  have hA := (hx.comp ht).comp hl
  have hK := (hx.comp ht).comp ht
  have hR := hw.comp hl
  have hP := (hw.comp ht).comp hl
  have hE := (hw.comp ht).comp ht
  have hc : IsPolyTime (fun _ : Bits => true) :=
    combine (fun _ _ => true) polyIsEmpty polyIsEmpty
  have hlen := polyAll2 (P := fun _ _ _ => true) hc (polyConst []) hR hA
  have hshape := polyAllF (P := frameCountEq) (polyFrameCountEq hl ht) hN hA
  have htab := combine Bool.and (combine Bool.and (combine Bool.and hlen
    (polyFrameCountEq hN hP)) (polyIndices hR)) (polyIndices hP)
  have hfull := combine Bool.and (combine Bool.and htab (polyNotB (polyFrameLt hK hE)))
    (polyCovered hA hR hP hE)
  exact combine Bool.and (combine Bool.and (polyNatLt (polyConst []) hK) hshape)
    (combine Bool.or (polyNotB (polyFrameLt (polyConst []) hA)) hfull)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      polyDecodable_nat)
  have hc : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyRaw hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Correctness and certificate size -/

private theorem verify_iff {x w : Bits} {i : Instance} {rs ps : List ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (rs, ps, E)) :
    verify (x, w) = true ↔ WellFormed i ∧ (i.2.1 = [] ∨
      ∃ τ : Equiv.Perm (Fin i.2.1.length), ∃ σ : Equiv.Perm (Fin i.1),
        firstFrame w = bitEncode (order τ) ∧ firstFrame (afterFrame w) = bitEncode (order σ) ∧
        E.length ≤ i.2.2 ∧ ends i σ ⊆ E.toFinset) := by
  obtain ⟨hn, hak⟩ := decode_pair_fields (a := i.1) (b := i.2) hx
  obtain ⟨ha, hk⟩ := decode_pair_fields (a := i.2.1) (b := i.2.2) hak
  obtain ⟨hr, hpe⟩ := decode_pair_fields hw
  obtain ⟨hp, he⟩ := decode_pair_fields hpe
  simpa only [verify, raw, hx, hw, Option.isSome_some, Bool.true_and] using
    fields_iff (i := i) hn ha hk hr hp he

private theorem sound {x w : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hv : verify (x, w) = true) : WellFormed i ∧ ConsecutiveBlockMinimizationFeasible i := by
  cases hw : bitDecode (α := Certificate) w with
  | none => simp [verify, hw] at hv
  | some c =>
    obtain ⟨rs, ps, E⟩ := c
    obtain ⟨hi, h⟩ := (verify_iff hx hw).mp hv
    refine ⟨hi, ?_⟩
    rcases h with h | ⟨_, σ, -, -, hk, hs⟩
    · exact ⟨Equiv.refl _, by simp [h]⟩
    · exact ⟨σ, (Finset.card_le_card hs).trans ((List.toFinset_card_le E).trans hk)⟩

private noncomputable def witness (i : Instance) (σ : Equiv.Perm (Fin i.1)) : Certificate :=
  (order (Equiv.refl (Fin i.2.1.length)), order σ, (ends i σ).toList)

private theorem length_witness {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hi : WellFormed i) (hne : i.2.1 ≠ []) (σ : Equiv.Perm (Fin i.1)) :
    (bitEncode (witness i σ)).length ≤ 20 * (x.length + 1) ^ 3 := by
  obtain ⟨-, hak⟩ := decode_pair_fields (a := i.1) (b := i.2) hx
  obtain ⟨ha, -⟩ := decode_pair_fields (a := i.2.1) (b := i.2.2) hak
  have hm : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : i.1 ≤ x.length := by
    have hsum := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) ha
    obtain ⟨row, hr⟩ := List.exists_mem_of_ne_nil _ hne
    have hl : row.length ≤ (i.2.1.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨row, hr, rfl⟩)
    rw [hi.1 row hr] at hl
    have hframes := length_frames (afterFrame x)
    have ht := length_afterFrame_le x
    omega
  have horder {n : ℕ} (τ : Equiv.Perm (Fin n)) (h : n ≤ x.length) :
      (bitEncode (order τ)).length ≤ x.length * (2 * x.length + 1) :=
    bounded_nat_list_encode_length_le _ _ (by simpa [order] using h)
      (fun _ ha => (mem_order.mp ha).trans_le h)
  have he : (ends i σ).toList.length ≤ x.length * x.length := by
    rw [Finset.length_toList]
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
    exact Nat.mul_le_mul hm hn
  have hb : (bitEncode (ends i σ).toList).length ≤
      x.length * x.length * (2 * (3 * x.length + 1) + 1) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le _ (3 * x.length + 1) ?_).trans
      (Nat.mul_le_mul_right _ he)
    rintro ⟨r, j⟩ hp
    obtain ⟨hr, hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
    have hsize {a : ℕ} (h : a < x.length) : a.size ≤ x.length :=
      Nat.size_le.mpr (h.trans Nat.lt_two_pow_self)
    have hs : r.size ≤ x.length := hsize ((Finset.mem_range.mp hr).trans_le hm)
    have ht : j.size ≤ x.length := hsize ((Finset.mem_range.mp hj).trans_le hn)
    change (delimit (bitEncode r) ++ bitEncode j).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    omega
  change (delimit (bitEncode (order (Equiv.refl (Fin i.2.1.length)))) ++
    (delimit (bitEncode (order σ)) ++ bitEncode (ends i σ).toList)).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith [horder (Equiv.refl _) hm, horder σ hn, Nat.zero_le (x.length ^ 3)]

private theorem complete {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hi : WellFormed i) (hf : ConsecutiveBlockMinimizationFeasible i) :
    ∃ w : Bits, w.length ≤ 20 * (x.length + 1) ^ 3 ∧ verify (x, w) = true := by
  by_cases h : i.2.1 = []
  · refine ⟨bitEncode (([], [], []) : Certificate), ?_, ?_⟩
    · change 2 ≤ 20 * (x.length + 1) ^ 3
      have : 0 < (x.length + 1) ^ 3 := by positivity
      omega
    · exact (verify_iff hx (bitDecode_bitEncode _)).mpr ⟨hi, Or.inl h⟩
  obtain ⟨σ, hs⟩ := hf
  refine ⟨bitEncode (witness i σ), length_witness hx hi h σ, ?_⟩
  let τ := Equiv.refl (Fin i.2.1.length)
  refine (verify_iff hx (bitDecode_bitEncode (order τ, order σ, (ends i σ).toList))).mpr
    ⟨hi, Or.inr ⟨τ, σ, ?_, ?_, ?_, ?_⟩⟩
  · exact firstFrame_delimit _ (bitEncode (order σ, (ends i σ).toList))
  · change firstFrame (afterFrame (delimit (bitEncode (order τ)) ++
      (delimit (bitEncode (order σ)) ++ bitEncode (ends i σ).toList))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
  · rw [Finset.length_toList]
    exact hs
  · simp

/-- **CONSECUTIVE BLOCK MINIMIZATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem consecutiveBlockMinimization_mem_NP :
    consecutiveBlockMinimizationDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [consecutiveBlockMinimizationDec, hx, verify]
  | some i =>
    simp only [consecutiveBlockMinimizationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      simpa using complete hx hi hf
    · rintro ⟨w, -, hv⟩
      exact sound hx hv

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization
