/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TetravexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD

/-!
# Tetravex belongs to NP

The certificate lists positions in tile order.
Two nested passes over the paired lists compare the touching labels of neighbours.
The passes never iterate up to the binary side length on malformed inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Tetravex

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (length_encode_list_le polyNatAdd)
open BanksWinner (nodupRaw nodupRaw_pair polyNodupRaw)

private abbrev Tile := ℕ × ℕ × ℕ × ℕ
private abbrev Point := ℕ × ℕ
private abbrev Bits := List Bool

-- Compare the two labels only for a step along the first coordinate.
private def edge (x y x' y' a b : ℕ) : Bool :=
  !(decide (x + 1 = x') && decide (y = y')) || decide (a = b)

private def agree (t : Tile) (p : Point) (u : Tile) (q : Point) : Bool :=
  edge p.1 p.2 q.1 q.2 t.2.1 u.2.2.2 && edge p.2 p.1 q.2 q.1 t.2.2.1 u.1

private def check (n : ℕ) (ts : List Tile) (ps : List Point) : Bool :=
  decide (ts.length = n * n) && decide ps.Nodup &&
    ps.all (fun p => decide (p.1 < n) && decide (p.2 < n)) &&
    (decide (ts.length = ps.length) && (ts.zip ps).all fun a =>
      (ts.zip ps).all fun b => agree a.1 a.2 b.1 b.2)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := TetravexInstance) q.1).any fun i =>
    (bitDecode (α := List Point) q.2).any (check i.1 i.2)

/-! ### Inverting the placement -/

private theorem edge_iff (x y x' y' a b : ℕ) :
    edge x y x' y' a b = true ↔ (x + 1 = x' → y = y' → a = b) := by
  simp [edge]
  tauto

private theorem check_ofFn (n : ℕ) (ts : List Tile) (g : Fin ts.length → Point) :
    check n ts (List.ofFn g) = true ↔
      ts.length = n * n ∧ Function.Injective g ∧ (∀ j, (g j).1 < n ∧ (g j).2 < n) ∧
      ∀ j k, ((g j).1 + 1 = (g k).1 → (g j).2 = (g k).2 → ts[j.val].2.1 = ts[k.val].2.2.2) ∧
        ((g j).2 + 1 = (g k).2 → (g j).1 = (g k).1 → ts[j.val].2.2.1 = ts[k.val].1) := by
  have hz : ts.zip (List.ofFn g) = List.ofFn (fun j => (ts[j.val], g j)) := by
    apply List.ext_getElem <;> simp
  simp [check, hz, List.nodup_ofFn, List.mem_ofFn, List.all_eq_true, agree, edge_iff, and_assoc]

private theorem sound {n : ℕ} {ts : List Tile} {ps : List Point} (hc : check n ts ps = true) :
    WellFormed (n, ts) ∧ TetravexFeasible (n, ts) := by
  have hl : ts.length = ps.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2.1
  let g : Fin ts.length → Point := fun j => ps[j.val]'(hl ▸ j.isLt)
  have hps : ps = List.ofFn g := by
    apply List.ext_getElem (by simp [hl])
    intros
    simp [g]
  rw [hps, check_ofFn] at hc
  obtain ⟨hw, hinj, hb, hadj⟩ := hc
  let loc : Fin ts.length → Fin n × Fin n := fun j =>
    (⟨(g j).1, (hb j).1⟩, ⟨(g j).2, (hb j).2⟩)
  have bij : Function.Bijective loc := by
    refine (Fintype.bijective_iff_injective_and_card loc).2 ⟨fun j k h => hinj ?_, by simp [hw]⟩
    exact congrArg (fun p : Fin n × Fin n => (p.1.val, p.2.val)) h
  let e := Equiv.ofBijective loc bij
  have atPos (p : Fin n × Fin n) : g (e.symm p) = (p.1.val, p.2.val) :=
    congrArg (fun q : Fin n × Fin n => (q.1.val, q.2.val)) (e.apply_symm_apply p)
  let f (x y : ℕ) := if h : x < n ∧ y < n then (e.symm (⟨x, h.1⟩, ⟨y, h.2⟩)).val else 0
  have tile (x y : ℕ) (hx : x < n) (hy : y < n) :
      ts.getD (f x y) (0, 0, 0, 0) = ts[(e.symm (⟨x, hx⟩, ⟨y, hy⟩)).val] := by
    simp only [f, dite_eq_left (And.intro hx hy), List.getD_eq_getElem _ _ (Fin.isLt _)]
  refine ⟨hw, f, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    simp only [f, dite_eq_left (And.intro hx hy), Fin.isLt]
  · intro x hx y hy x' hx' y' hy' he
    simp only [f, dite_eq_left (And.intro hx hy), dite_eq_left (And.intro hx' hy')] at he
    simpa using e.symm.injective (Fin.ext he)
  · intro x y hx hy
    have hx₀ : x < n := Nat.lt_of_succ_lt hx
    rw [tile x y hx₀ hy, tile _ _ hx hy]
    have h := (hadj (e.symm (⟨x, hx₀⟩, ⟨y, hy⟩)) (e.symm (⟨x + 1, hx⟩, ⟨y, hy⟩))).1
    rw [atPos, atPos] at h
    exact h rfl rfl
  · intro x y hx hy
    have hy₀ : y < n := Nat.lt_of_succ_lt hy
    rw [tile x y hx hy₀, tile _ _ hx hy]
    have h := (hadj (e.symm (⟨x, hx⟩, ⟨y, hy₀⟩)) (e.symm (⟨x, hx⟩, ⟨y + 1, hy⟩))).2
    rw [atPos, atPos] at h
    exact h rfl rfl

private theorem complete {n : ℕ} {ts : List Tile} (hw : WellFormed (n, ts))
    (hf : TetravexFeasible (n, ts)) : ∃ ps, check n ts ps = true := by
  change ts.length = n * n at hw
  obtain ⟨f, hb, hi, hh, hv⟩ := hf
  let idx : Fin n × Fin n → Fin ts.length := fun p =>
    ⟨f p.1 p.2, hb _ p.1.isLt _ p.2.isLt⟩
  have bij : Function.Bijective idx := by
    refine (Fintype.bijective_iff_injective_and_card idx).2 ⟨fun p q h => ?_, by simp [hw]⟩
    obtain ⟨hx, hy⟩ := hi _ p.1.isLt _ p.2.isLt _ q.1.isLt _ q.2.isLt (congrArg Fin.val h)
    exact Prod.ext (Fin.ext hx) (Fin.ext hy)
  let e := Equiv.ofBijective idx bij
  let g (j : Fin ts.length) : Point := ((e.symm j).1, (e.symm j).2)
  have tile (j : Fin ts.length) : ts.getD (f (g j).1 (g j).2) (0, 0, 0, 0) = ts[j.val] := by
    have he : f (g j).1 (g j).2 = j.val := congrArg Fin.val (e.apply_symm_apply j)
    rw [he, List.getD_eq_getElem _ _ j.isLt]
  refine ⟨List.ofFn g, (check_ofFn n ts g).2 ⟨hw, ?_, fun j =>
    ⟨(e.symm j).1.isLt, (e.symm j).2.isLt⟩, fun j k => ?_⟩⟩
  · intro j k h
    exact e.symm.injective
      (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
  · rw [← tile j, ← tile k]
    constructor
    · intro hx hy
      rw [← hx, ← hy]
      exact hh _ _ (hx.symm ▸ (e.symm k).1.isLt) (e.symm j).2.isLt
    · intro hy hx
      rw [← hy, ← hx]
      exact hv _ _ (e.symm j).1.isLt (hy.symm ▸ (e.symm k).2.isLt)

/-! ### The same tests on raw frames -/

-- The context is a tile followed by its position. Compare it to tile `u` at position `q`.
private def agreeRaw (c u q : Bits) : Bool :=
  let t := firstFrame c
  let p := afterFrame c
  let x := decodeNat (firstFrame p)
  let y := decodeNat (afterFrame p)
  let x' := decodeNat (firstFrame q)
  let y' := decodeNat (afterFrame q)
  edge x y x' y' (decodeNat (firstFrame (afterFrame t)))
      (decodeNat (afterFrame (afterFrame (afterFrame u)))) &&
    edge y x y' x' (decodeNat (firstFrame (afterFrame (afterFrame t)))) (decodeNat (firstFrame u))

private def againstAll (c t p : Bits) : Bool :=
  all2 agreeRaw (delimit t ++ p) (firstFrame c) (afterFrame c)

private def inside (n p : Bits) : Bool :=
  decide (decodeNat (firstFrame p) < decodeNat n) && decide (decodeNat (afterFrame p) < decodeNat n)

private def checkRaw (x w : Bits) : Bool :=
  let n := firstFrame x
  let ts := afterFrame x
  frameCountEq (encodeNat (decodeNat n * decodeNat n)) ts && nodupRaw false w &&
    allF inside n w && all2 againstAll (delimit ts ++ w) ts w

private theorem agreeRaw_eq {a b c d : Bits} {t u : Tile} {p q : Point}
    (ht : bitDecode a = some t) (hp : bitDecode b = some p)
    (hu : bitDecode c = some u) (hq : bitDecode d = some q) :
    agreeRaw (delimit a ++ b) c d = agree t p u q := by
  obtain ⟨hx, hy⟩ := decode_pair_fields hp
  obtain ⟨hx', hy'⟩ := decode_pair_fields hq
  obtain ⟨hr, hrest⟩ := decode_pair_fields (decode_pair_fields ht).2
  obtain ⟨hu₁, hu₂⟩ := decode_pair_fields hu
  simp only [agreeRaw, agree, firstFrame_delimit, afterFrame_delimit, Option.some.inj hx,
    Option.some.inj hy, Option.some.inj hx', Option.some.inj hy', Option.some.inj hr,
    Option.some.inj (decode_pair_fields hrest).1, Option.some.inj hu₁,
    Option.some.inj (decode_pair_fields (decode_pair_fields hu₂).2).2]

private theorem checkRaw_eq {x w : Bits} {n : ℕ} {ts : List Tile} {ps : List Point}
    (hx : bitDecode x = some (n, ts)) (hw : bitDecode w = some ps) :
    checkRaw x w = check n ts ps := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  have hinside : allF inside (firstFrame x) w =
      ps.all (fun p => decide (p.1 < n) && decide (p.2 < n)) := by
    refine allF_decode hw fun b p hp => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    rw [inside, Option.some.inj h₁, Option.some.inj h₂, Option.some.inj hn]
  unfold checkRaw check
  simp only [frameCountEq_decode ht, decode_encodeNat, Option.some.inj hn, nodupRaw_pair hw,
    hinside]
  rw [all2_decode ht hw (Q := fun t p => decide (ts.length = ps.length) &&
    (ts.zip ps).all fun b => agree t p b.1 b.2) (by
      intro a b t p ha hb
      rw [againstAll, firstFrame_delimit, afterFrame_delimit]
      exact all2_decode ht hw fun _ _ _ _ hc hd => agreeRaw_eq ha hb hc hd)]
  by_cases hl : ts.length = ps.length <;> simp [hl]

private theorem polyEdge {x y x' y' a b : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y)
    (hx' : IsPolyTime x') (hy' : IsPolyTime y') (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => edge (decodeNat (x s)) (decodeNat (y s)) (decodeNat (x' s))
      (decodeNat (y' s)) (decodeNat (a s)) (decodeNat (b s)) :=
  combine Bool.or (polyNotB (combine Bool.and (polyNatAdd hx (polyConst [true]) hx')
    (polyNatEq hy hy'))) (polyNatEq ha hb)

private theorem polyCheckRaw {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hT := hF.comp hF
  have hP := hF.comp hA
  have hU := hA.comp hF
  have hQ := hA.comp hA
  have hAgree : IsPolyTime fun s => agreeRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and
      (polyEdge (hP.comp hF) (hP.comp hA) (hQ.comp hF) (hQ.comp hA)
        ((hT.comp hA).comp hF) (((hU.comp hA).comp hA).comp hA))
      (polyEdge (hP.comp hA) (hP.comp hF) (hQ.comp hA) (hQ.comp hF)
        (((hT.comp hA).comp hA).comp hF) (hU.comp hF))
  have hAll : IsPolyTime fun s => againstAll (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyAll2 hAgree (polyPack hU hQ) hT hP
  have hIn : IsPolyTime fun s => inside (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt hU hF) (polyNatLt hQ hF)
  have hn := hx.comp hF
  have ht := hx.comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq (polyEncodeMul hn hn) ht) (polyNodupRaw false hw)) (polyAllF hIn hn hw))
    (polyAll2 hAll (polyPack ht hw) ht hw)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have tile := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat pair)
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_list tile)
  have h := combine Bool.and (combine Bool.and (inst _ hx) (polyDecodable_list pair _ hw))
    (polyCheckRaw hx hw)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]
  cases hi : bitDecode (α := TetravexInstance) x with
  | none => simp
  | some i =>
    obtain ⟨n, ts⟩ := i
    cases hp : bitDecode (α := List Point) w with
    | none => simp
    | some ps => simp [checkRaw_eq hi hp]

/-! ### Certificate length and membership -/

private theorem short {x : Bits} {n : ℕ} {ts : List Tile} {ps : List Point}
    (hx : bitDecode x = some (n, ts)) (hc : check n ts ps = true) :
    (bitEncode ps).length ≤ x.length * (6 * x.length + 3) := by
  have ht := decoded_snd_list_length_le hx
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hw, -⟩, hb⟩, hl, -⟩ := hc
  have hn : n ≤ x.length := (Nat.le_mul_self n).trans (hw ▸ ht)
  refine (length_encode_list_le (3 * x.length + 1) ps ?_).trans
    (Nat.mul_le_mul (by omega) (by omega))
  intro p hp
  obtain ⟨h₁, h₂⟩ := hb p hp
  have hsize (k : ℕ) (hk : k < n) : k.size ≤ x.length :=
    Nat.size_le.mpr ((hk.trans_le hn).trans Nat.lt_two_pow_self)
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  have := hsize _ h₁
  have := hsize _ h₂
  omega

/-- **TETRAVEX belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem tetravex_mem_NP :
    tetravexDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := TetravexInstance) x with
  | none => simp [tetravexDec, verify, hx]
  | some i =>
    obtain ⟨n, ts⟩ := i
    simp only [tetravexDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨ps, hc⟩ := complete hw hf
      exact ⟨bitEncode ps, by simpa using short hx hc, by simp [verify, hx, hc]⟩
    · rintro ⟨w, -, hv⟩
      cases hp : bitDecode (α := List Point) w with
      | none => simp [verify, hx, hp] at hv
      | some ps => exact sound (ps := ps) (by simpa [verify, hx, hp] using hv)

end MetaMathlibExt.Complexity.NPComplete.Tetravex
