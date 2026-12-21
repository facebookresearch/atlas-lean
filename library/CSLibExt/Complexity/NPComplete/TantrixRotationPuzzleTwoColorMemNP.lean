/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Two-color Tantrix rotation puzzles belong to NP

The witness lists one rotation per tile in input order. Two nested lockstep scans check
all ordered pairs of rotated tiles. A separate scan compares each position with all later
positions, so even two identical copies of the same tile at a position are rejected.
Comparisons use decoded values, not equality of raw binary payloads. The only arithmetic
on unbounded coordinates besides comparison is a binary increment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF Cslib.Complexity.Karp.SSVerify

private abbrev Bits := List Bool
private abbrev Tile := (ℕ × ℕ) × List ℕ

/-! ### Reading the tile and rotation lists -/

private theorem lockstep {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {c x y : Bits} {as : List α} {bs : List β}
    (hx : bitDecode x = some as) (hy : bitDecode y = some bs)
    (a₀ : α) (b₀ : β) (Q : α → β → Prop)
    (h : ∀ u v a b, bitDecode u = some a → bitDecode v = some b →
      (P c u v = true ↔ Q a b)) :
    all2 P c x y = true ↔ as.length = bs.length ∧
      ∀ j < as.length, Q (as.getD j a₀) (bs.getD j b₀) := by
  classical
  rw [all2_decode (Q := fun a b => decide (Q a b)) hx hy (by
    intro u v a b hu hv
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h u v a b hu hv]), Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  refine and_congr_right fun hl => ?_
  constructor
  · intro hall j hj
    have hz : j < (as.zip bs).length := by simp [← hl, hj]
    have hj' : j < bs.length := hl ▸ hj
    have := hall _ (List.getElem_mem hz)
    rw [List.getElem_zip, decide_eq_true_eq] at this
    rwa [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
  · intro hall p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zip, decide_eq_true_eq]
    simp only [List.length_zip, lt_min_iff] at hj
    simpa only [List.getD_eq_getElem _ _ hj.1, List.getD_eq_getElem _ _ hj.2] using hall j hj.1

private def pos (t : Bits) : ℕ × ℕ :=
  (decodeNat (firstFrame (firstFrame t)), decodeNat (afterFrame (firstFrame t)))

private theorem pos_decode {t : Bits} {a : Tile} (h : bitDecode t = some a) : pos t = a.1 := by
  have hp := decode_pair_fields (decode_pair_fields h).1
  exact Prod.ext (Option.some.inj hp.1) (Option.some.inj hp.2)

private def apart (t u : Bits) : Bool :=
  !(decide ((pos t).1 = (pos u).1) && decide ((pos t).2 = (pos u).2))

-- The empty string is success; the incomplete frame `[true]` is an absorbing failure.
private def prune (x : Bits) : Bits :=
  if x.isEmpty then [] else
    if (undelimit x).isSome && allF apart (firstFrame x) (afterFrame x) then afterFrame x
    else [true]

private def distinct (x : Bits) : Bool :=
  (prune^[(bitEncode x).length + 1] x).isEmpty

private theorem distinct_decode {x : Bits} {i : TantrixRotationPuzzleInstance}
    (hx : bitDecode x = some i) : distinct x = true ↔ (i.map Prod.fst).Nodup := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some i at hx
  obtain ⟨ps, hp, hi⟩ := Option.bind_eq_some_iff.mp hx
  have hn := length_eq_of_mapM_eq_some bitDecode hi
  have hlen : i.length ≤ (bitEncode x).length + 1 := by
    rw [hn, length_bitEncode_bits]
    have := blocks_length_le hp
    omega
  unfold distinct
  generalize (bitEncode x).length + 1 = n at *
  rw [blocks_decode_sound hp]
  have hs := List.mapM_eq_some_iff_forall₂.mp hi
  clear hp hn hx hi
  induction hs generalizing n with
  | nil =>
    rw [show (([] : List Bits).map delimit).flatten = [] from rfl,
      Function.iterate_fixed (show prune [] = [] from rfl)]
    simp
  | @cons t a ts as ht hs ih =>
    cases n with
    | zero => simp at hlen
    | succ n =>
      have hd : bitDecode (ts.map delimit).flatten = some as := by
        change (undelimitBlocks _).bind (List.mapM bitDecode) = _
        rw [undelimitBlocks_flatten_delimit]
        exact List.mapM_eq_some_iff_forall₂.mpr hs
      have ha : allF apart t (ts.map delimit).flatten = true ↔ a.1 ∉ as.map Prod.fst := by
        rw [allF_decode (Q := fun b => decide (a.1 ≠ b.1)) hd (by
          intro u b hu
          simp [apart, pos_decode ht, pos_decode hu, Prod.ext_iff]), List.all_eq_true]
        simp only [decide_eq_true_eq, List.mem_map, not_exists, not_and]
        exact ⟨fun h b hb he => h b hb he.symm, fun h b hb he => h b hb he.symm⟩
      have hne : (delimit t ++ (ts.map delimit).flatten).isEmpty = false := by
        cases t <;> rfl
      simp only [List.map_cons, List.flatten_cons, Function.iterate_succ_apply, prune, hne,
        Bool.false_eq_true, ↓reduceIte, undelimit_delimit, Option.isSome_some, Bool.true_and,
        firstFrame_delimit, afterFrame_delimit, List.nodup_cons]
      split
      · rename_i h
        exact (ih n (by simpa using hlen)).trans (and_iff_right (ha.mp h)).symm
      · rename_i h
        rw [Function.iterate_fixed (show prune [true] = [true] from rfl)]
        exact iff_of_false (by decide) fun h' => h (ha.mpr h'.1)

private theorem polyDistinct : IsPolyTime distinct := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hd : IsPolyTime fun s => apart (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and (polyNatEq ((f.comp f).comp f) ((a.comp f).comp f))
      (polyNatEq ((f.comp f).comp a) ((a.comp f).comp a)))
  have step : IsPolyTime prune := polyIte polyIsEmpty (polyConst [])
    (polyIte (combine Bool.and polyUndelimitIsSome (polyAllF hd f a)) a (polyConst [true]))
  exact (step.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_afterFrame_le s
    unfold prune
    split_ifs <;> simp
    omega)).comp polyIsEmpty

/-! ### Checking the fixed tile set -/

private def sameNat (_ u v : Bits) : Bool := decide (decodeNat u = decodeNat v)

private def legal (t : Bits) : Bool :=
  tileSetTwo.any fun s => (List.range 6).any fun r =>
    all2 sameNat [] (afterFrame t) (bitEncode (s.rotate r))

private theorem legal_decode {t : Bits} {a : Tile} (h : bitDecode t = some a) :
    legal t = true ↔ ∃ s ∈ tileSetTwo, ∃ r < 6, a.2 = s.rotate r := by
  have eq (l : List ℕ) : all2 sameNat [] (afterFrame t) (bitEncode l) = true ↔ a.2 = l := by
    rw [lockstep (decode_pair_fields h).2 (bitDecode_bitEncode l) 0 0 Eq (by
      intro u v m n hu hv
      rw [sameNat, decide_eq_true_eq, show decodeNat u = m from Option.some.inj hu,
        show decodeNat v = n from Option.some.inj hv])]
    constructor
    · rintro ⟨hl, hs⟩
      exact List.ext_getElem hl fun j hj hj' => by
        simpa only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] using hs j hj
    · rintro rfl
      simp
  simp only [legal, List.any_eq_true, List.mem_range, eq]

private theorem polyChoices {α : Type} (l : List α) (p : α → Bits → Bool)
    (h : ∀ a, IsPolyTime (p a)) : IsPolyTime fun x => l.any fun a => p a x := by
  induction l with
  | nil => exact polyHead (polyConst [])
  | cons a l ih => exact combine Bool.or (h a) ih

private theorem polyLegal {t : Bits → Bits} (ht : IsPolyTime t) :
    IsPolyTime fun x => legal (t x) := by
  unfold legal
  refine polyChoices tileSetTwo _ fun s => polyChoices (List.range 6) _ fun r => ?_
  exact polyAll2 (P := sameNat) (polyNatEq (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)) (polyConst []) (ht.comp polyAfterFrame)
    (polyConst (bitEncode (s.rotate r)))

/-! ### A single edge -/

-- The carry bit of a binary increment is finite control.
private theorem polySucc : IsPolyTime (incB true) := by
  let step (c b : Bool) := (b && c, [b ^^ c])
  let done (c : Bool) := if c then [true] else []
  have he (c : Bool) (x : Bits) : incB c x = scan step done c x := by
    induction x generalizing c with
    | nil => rfl
    | cons b x ih => simp only [incB, scan, step, List.singleton_append, ih]
  rw [show incB true = scan step done true from funext (he true)]
  exact polyScan _ _ _

private theorem polyTranslate {f : Bits → Bits} (hf : IsPolyTime f) (n : ℕ) :
    IsPolyTime fun x => encodeNat (decodeNat (f x) + n) := by
  induction n with
  | zero => simpa [Function.comp_def, normalizeNat_eq_encode_decode] using
      hf.comp NormalizeMachine.isPolyTime_normalizeNat
  | succ n ih => simpa [Function.comp_def, incB_encodeNat, Nat.add_assoc] using ih.comp polySucc

private theorem polyOffset {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) (d : ℤ) :
    IsPolyTime fun x => decide ((decodeNat (g x) : ℤ) = decodeNat (f x) + d) := by
  cases d with
  | ofNat n =>
    convert polyNatEq hg (polyTranslate hf n) using 2 with x
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, decode_encodeNat,
      show Int.ofNat n = (n : ℤ) from rfl]
    omega
  | negSucc n =>
    convert polyNatEq hf (polyTranslate hg (n + 1)) using 2 with x
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, decode_encodeNat]
    omega

-- Interpret an out-of-range rotation code as the identity.
private def turn (r : ℕ) : ℕ := if r < 6 then r else 0

private theorem polyTable {r : Bits → Bits} (hr : IsPolyTime r) (f : ℕ → Bits) (n : ℕ) :
    IsPolyTime fun x => f (if decodeNat (r x) < n then decodeNat (r x) else 0) := by
  induction n with
  | zero => simpa using polyConst (f 0)
  | succ n ih =>
    convert polyIte (polyNatEq hr (polyConst (encodeNat n))) (polyConst (f n)) ih using 2 with x
    simp only [decode_encodeNat, decide_eq_true_eq]
    split_ifs <;> congr 1 <;> omega

private def edge (t r : Bits) (e : ℕ) : Bits :=
  frameAt (encodeNat ((e + turn (decodeNat r)) % 6)) (afterFrame t)

private theorem edge_decode {t : Bits} {a : Tile} (ht : bitDecode t = some a) (r : Bits) (e : ℕ) :
    decodeNat (edge t r e) = colorAt a.2 (turn (decodeNat r)) e := by
  have hd := (decode_pair_fields ht).2
  unfold edge colorAt
  generalize (e + turn (decodeNat r)) % 6 = j
  by_cases hj : j < a.2.length
  · have h := frameAt_decode hd (j := encodeNat j) (by rwa [decode_encodeNat])
    rw [List.getD_eq_getElem _ _ hj]
    simp only [decode_encodeNat] at h
    exact Option.some.inj h
  · change (undelimitBlocks (afterFrame t)).bind (List.mapM bitDecode) = some a.2 at hd
    obtain ⟨ps, hp, hs⟩ := Option.bind_eq_some_iff.mp hd
    rw [List.getD_eq_default _ _ (by omega), frameAt, hp, decode_encodeNat]
    have := length_eq_of_mapM_eq_some bitDecode hs
    change decodeNat (ps.getD j []) = 0
    rw [List.getD_eq_default _ _ (by omega)]
    rfl

private def conflict (t r u s : Bits) (e : ℕ) : Bool :=
  decide (((pos u).1 : ℤ) = (pos t).1 + (edgeDir e).1) &&
  decide (((pos u).2 : ℤ) = (pos t).2 + (edgeDir e).2) &&
  !decide (decodeNat (edge t r e) = decodeNat (edge u s ((e + 3) % 6)))

private def agree (a : Tile) (m : ℕ) (b : Tile) (n : ℕ) : Prop :=
  ∀ e < 6, (b.1.1 : ℤ) = a.1.1 + (edgeDir e).1 → (b.1.2 : ℤ) = a.1.2 + (edgeDir e).2 →
    colorAt a.2 m e = colorAt b.2 n ((e + 3) % 6)

private def compatible (c u s : Bits) : Bool :=
  !((List.range 6).any (conflict (firstFrame c) (afterFrame c) u s))

private theorem compatible_decode {t r u s : Bits} {a b : Tile} {m n : ℕ}
    (ht : bitDecode t = some a) (hr : bitDecode r = some m)
    (hu : bitDecode u = some b) (hs : bitDecode s = some n) :
    compatible (delimit t ++ r) u s = true ↔ agree a (turn m) b (turn n) := by
  simp [compatible, conflict, agree, pos_decode ht, pos_decode hu, edge_decode ht,
    edge_decode hu, show decodeNat r = m from Option.some.inj hr,
    show decodeNat s = n from Option.some.inj hs, and_imp]

private theorem polyEdge {t r : Bits → Bits} (ht : IsPolyTime t) (hr : IsPolyTime r) (e : ℕ) :
    IsPolyTime fun x => edge (t x) (r x) e :=
  polyFrameAt (polyTable hr (fun m => encodeNat ((e + m) % 6)) 6) (ht.comp polyAfterFrame)

private theorem polyCompatible : IsPolyTime fun x => compatible (firstFrame x)
    (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have t := f.comp f
  have u := a.comp f
  unfold compatible
  refine polyNotB (polyChoices (List.range 6) _ fun e => ?_)
  exact combine Bool.and (combine Bool.and
    (polyOffset ((t.comp f).comp f) ((u.comp f).comp f) (edgeDir e).1)
    (polyOffset ((t.comp f).comp a) ((u.comp f).comp a) (edgeDir e).2))
    (polyNotB (polyNatEq (polyEdge t (f.comp a) e) (polyEdge u (a.comp a) ((e + 3) % 6))))

/-! ### Verification on the original bit strings -/

private def row (c t r : Bits) : Bool :=
  all2 compatible (delimit t ++ r) (firstFrame c) (afterFrame c)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := TantrixRotationPuzzleInstance) q.1).isSome &&
  (bitDecode (α := List ℕ) q.2).isSome && distinct q.1 &&
  allF (fun _ t => legal t) [] q.1 && all2 row (delimit q.1 ++ q.2) q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have hw := polyDecodable_list polyDecodable_nat
  have hx := polyDecodable_list (polyDecodable_prod
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat) hw)
  have hr : IsPolyTime fun z => row (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) :=
    polyAll2 polyCompatible (polyPack (a.comp f) (a.comp a)) (f.comp f) (f.comp a)
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hx _ x) (hw _ w)) (x.comp polyDistinct))
    (polyAllF (P := fun _ t => legal t) (polyLegal a) (polyConst []) x))
    (polyAll2 hr (polyPack x w) x w)
  refine polyFromRaw h ?_
  rintro ⟨s, v⟩
  simp only [show bitEncode (s, v) = delimit (bitEncode s) ++ bitEncode v from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

private theorem verify_iff {x w : Bits} {i : TantrixRotationPuzzleInstance} {rs : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    verify (x, w) = true ↔ WellFormedTwo i ∧ i.length = rs.length ∧
      ∀ j < i.length, ∀ k < i.length,
        agree (i.getD j ((0, 0), [])) (turn (rs.getD j 0))
          (i.getD k ((0, 0), [])) (turn (rs.getD k 0)) := by
  classical
  have hl : allF (fun _ t => legal t) [] x = true ↔
      ∀ a ∈ i, ∃ s ∈ tileSetTwo, ∃ r < 6, a.2 = s.rotate r := by
    rw [allF_decode (Q := fun a => decide (∃ s ∈ tileSetTwo, ∃ r < 6, a.2 = s.rotate r)) hx
      (by intro t a ht; rw [Bool.eq_iff_iff, decide_eq_true_eq, legal_decode ht])]
    simp only [List.all_eq_true, decide_eq_true_eq]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    distinct_decode hx, hl, WellFormedTwo]
  refine and_congr_right fun _ => ?_
  rw [lockstep hx hw ((0, 0), []) 0 (fun a m => i.length = rs.length ∧
    ∀ k < i.length, agree a (turn m) (i.getD k ((0, 0), [])) (turn (rs.getD k 0))) (by
      intro t r a m ht hr
      rw [row, firstFrame_delimit, afterFrame_delimit]
      exact lockstep hx hw ((0, 0), []) 0 (fun b n => agree a (turn m) b (turn n))
        fun _ _ _ _ hu hs => compatible_decode ht hr hu hs)]
  exact and_congr_right fun h => by simp only [h, true_and]

-- Three bits suffice for a rotation and framing takes two bits per bit plus a terminator.
private theorem short (rs : List ℕ) (h : ∀ r ∈ rs, r < 6) :
    (bitEncode rs).length ≤ 7 * rs.length := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    have hr := h r (by simp)
    have hs : r.size ≤ 3 := Nat.size_le.mpr (by omega)
    have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, List.length_cons]
    omega

/-- **The two-color Tantrix rotation puzzle (2-TRP) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoColor_mem_NP :
    twoColorDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 7 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TantrixRotationPuzzleInstance) x with
  | none => simp [twoColorDec, hx, verify]
  | some i =>
    simp only [twoColorDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨h, rot, good⟩
      let rs := List.ofFn fun j : Fin i.length => rot j.val % 6
      have hl : rs.length = i.length := List.length_ofFn
      have hr (j : ℕ) (hj : j < i.length) : turn (rs.getD j 0) = rot j % 6 := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp only [rs, List.getElem_ofFn, turn, Nat.mod_lt _ (by decide : 0 < 6), ↓reduceIte]
      refine ⟨bitEncode rs, ?_, (verify_iff hx (bitDecode_bitEncode rs)).mpr ⟨h, hl.symm, ?_⟩⟩
      · have hb := short rs (by
          intro r hmem
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
          rw [List.getElem_ofFn]
          exact Nat.mod_lt _ (by decide))
        rw [hl] at hb
        simpa using hb.trans (Nat.mul_le_mul_left 7 (decoded_list_length_le hx))
      · intro j hj k hk e he h₁ h₂
        rw [hr j hj, hr k hk]
        simpa only [colorAt, Nat.add_mod_mod] using good j hj k hk e he h₁ h₂
    · rintro ⟨w, -, hv⟩
      have hd : (bitDecode (α := List ℕ) w).isSome := by
        simp only [verify, Bool.and_eq_true] at hv
        exact hv.1.1.1.2
      obtain ⟨rs, hw⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨h, -, good⟩ := (verify_iff hx hw).mp hv
      exact ⟨h, fun j => turn (rs.getD j 0), good⟩

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors
