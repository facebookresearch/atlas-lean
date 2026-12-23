/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VectorBinPackingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# VECTOR BIN PACKING belongs to NP

`vectorBinPacking_mem_NP` states that `vectorBinPackingDec` belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.VectorBinPacking

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

/-! ### Raw polynomial-time maps -/

-- The verifier is a program over decoded data, built from the raw polynomial-time maps of
-- `Cslib.Complexity.PolynomialEncoding.PolyRaw`; the helpers below add list indexing, Boolean
-- folds, comparisons and sums.

section Raw

variable {Q β : Type} [BitstringEncoding Q] [BitstringEncoding β]

-- The encoding of an element of a list is no longer than the encoding of the list.
private theorem length_bitEncode_le_of_mem {b : β} : ∀ {l : List β}, b ∈ l →
    (bitEncode b).length ≤ (bitEncode l).length
  | a :: t, h => by
    rw [PolyRaw.encode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := length_bitEncode_le_of_mem h
      omega

-- Folding with `fun _ a => a` returns the start value or an element of the list.
omit [BitstringEncoding β] in
private theorem foldl_last_mem : ∀ (l : List β) (c : β),
    l.foldl (fun _ a => a) c = c ∨ l.foldl (fun _ a => a) c ∈ l
  | [], _ => Or.inl rfl
  | a :: t, _ => by
    rcases foldl_last_mem t a with h | h
    · exact Or.inr (by simp only [List.foldl_cons, h, List.mem_cons_self])
    · exact Or.inr (List.mem_cons_of_mem _ (by simpa only [List.foldl_cons] using h))

-- `l.getD j d` is the fold of `fun _ a => a` from `d` over the sublist of length at most one at
-- `j`.
omit [BitstringEncoding β] in
private theorem foldl_dropTakeOne (l : List β) (j : ℕ) (d : β) :
    ((l.drop j).take 1).foldl (fun _ a => a) d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases l.drop j <;> rfl

private theorem raw_foldlLast : PolyRaw fun p : β × List β => p.2.foldl (fun _ a => a) p.1 :=
  PolyRaw.foldl (f := fun p : β × β => p.2) PolyRaw.snd Polynomial.X fun c l => by
    change (bitEncode (l.foldl (fun _ a => a) c)).length ≤ _
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    rcases foldl_last_mem l c with h | h
    · rw [h]
      omega
    · have := length_bitEncode_le_of_mem h
      omega

private theorem raw_getD {l : Q → List β} {j : Q → ℕ} (hl : PolyRaw l) (hj : PolyRaw j) (d : β) :
    PolyRaw fun q => (l q).getD (j q) d :=
  ((PolyRaw.pair (PolyRaw.const d) ((PolyRaw.pair hl hj).comp PolyRaw.dropTakeOne)).comp
    raw_foldlLast).congr fun q => foldl_dropTakeOne (l q) (j q) d

private theorem raw_not {t : Q → Bool} (ht : PolyRaw t) : PolyRaw fun q => !t q :=
  PolyRaw.boolOp (fun a _ => !a) ht ht

private theorem raw_and {s t : Q → Bool} (hs : PolyRaw s) (ht : PolyRaw t) :
    PolyRaw fun q => s q && t q :=
  PolyRaw.boolOp (· && ·) hs ht

private theorem raw_or {s t : Q → Bool} (hs : PolyRaw s) (ht : PolyRaw t) :
    PolyRaw fun q => s q || t q :=
  PolyRaw.boolOp (· || ·) hs ht

-- A fold of a Boolean operation keeps a one-bit accumulator.
private theorem raw_foldlBool (op : Bool → Bool → Bool) :
    PolyRaw fun p : Bool × List Bool => p.2.foldl op p.1 :=
  PolyRaw.foldl (f := fun p : Bool × Bool => op p.1 p.2) (PolyRaw.boolOp op PolyRaw.fst PolyRaw.snd)
    1 fun c l => by simp [PolyRaw.encode_bool]

private theorem foldl_and_eq : ∀ (m : List Bool) (c : Bool), m.foldl (· && ·) c = (c && m.all id)
  | [], _ => by simp
  | a :: t, c => by simp [foldl_and_eq t, Bool.and_assoc]

private theorem foldl_or_eq : ∀ (m : List Bool) (c : Bool), m.foldl (· || ·) c = (c || m.any id)
  | [], _ => by simp
  | a :: t, c => by simp [foldl_or_eq t, Bool.or_assoc]

private theorem raw_all {l : Q → List β} {t : Q × β → Bool} (hl : PolyRaw l) (ht : PolyRaw t) :
    PolyRaw fun q => (l q).all fun b => t (q, b) :=
  ((PolyRaw.pair (PolyRaw.const true) (PolyRaw.listMap (f := fun q b => t (q, b)) hl ht)).comp
    (raw_foldlBool (· && ·))).congr fun q => by simp [foldl_and_eq, List.all_map]

private theorem raw_any {l : Q → List β} {t : Q × β → Bool} (hl : PolyRaw l) (ht : PolyRaw t) :
    PolyRaw fun q => (l q).any fun b => t (q, b) :=
  ((PolyRaw.pair (PolyRaw.const false) (PolyRaw.listMap (f := fun q b => t (q, b)) hl ht)).comp
    (raw_foldlBool (· || ·))).congr fun q => by simp [foldl_or_eq, List.any_map]

private theorem raw_lt {u v : Q → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun q => decide (u q < v q) :=
  (PolyRaw.pair hu hv).comp PolyRaw.natLt

private theorem raw_eq {u v : Q → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun q => decide (u q = v q) :=
  (PolyRaw.pair hu hv).comp PolyRaw.natEq

private theorem raw_le {u v : Q → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun q => decide (u q ≤ v q) :=
  (raw_not (raw_lt hv hu)).congr fun q => Bool.eq_iff_iff.mpr (by simp [not_lt])

-- The binary length of a sum is at most the sum of the binary lengths.
private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h₁ := Nat.lt_size_self a
  have h₂ := Nat.lt_size_self b
  have h₃ : 2 ≤ 2 ^ a.size := Nat.le_self_pow (Nat.size_pos.mpr ha).ne' 2
  have h₄ : 2 ≤ 2 ^ b.size := Nat.le_self_pow (Nat.size_pos.mpr hb).ne' 2
  rw [Nat.size_le, pow_add]
  nlinarith

-- A running sum stays within the encoding of its start value and summands.
private theorem length_foldl_add : ∀ (l : List ℕ) (c : ℕ),
    (bitEncode (l.foldl (· + ·) c)).length ≤ (bitEncode (c, l)).length
  | [], c => by
    rw [List.foldl_nil, PolyRaw.encode_pair, List.length_append, length_delimit]
    omega
  | a :: t, c => by
    refine (length_foldl_add t (c + a)).trans ?_
    have hs := size_add_le c a
    rw [PolyRaw.encode_pair, PolyRaw.encode_pair, PolyRaw.encode_cons, List.length_append,
      List.length_append, List.length_append, length_delimit, length_delimit, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    omega

private theorem raw_sum {l : Q → List ℕ} (hl : PolyRaw l) : PolyRaw fun q => (l q).sum :=
  ((PolyRaw.pair (PolyRaw.const 0) hl).comp
    (PolyRaw.foldl (f := fun p : ℕ × ℕ => p.1 + p.2) (PolyRaw.natAdd PolyRaw.fst PolyRaw.snd)
      Polynomial.X fun c l => by
        rw [Polynomial.eval_X]
        exact length_foldl_add l c)).congr fun q => by
    simp [List.sum_eq_foldl]

end Raw

/-! ### The certificate and what the verifier checks -/

-- A certificate: the bin of each item, the list of item indices, the list of coordinate indices,
-- and for each item `j` and coordinate `c` a denominator with one numerator per item, so that the
-- verifier compares natural numbers only.
private abbrev Cert := List ℕ × List ℕ × List ℕ × List (List (ℕ × List ℕ))

private abbrev Input := VectorBinPackingInstance × Cert

-- The bin of item `l`.
private def binOf (z : Input) (l : ℕ) : ℕ := z.2.1.getD l 0

-- Coordinate `c` of item `l`, as the pair `(p, q)` that denotes `p / q`.
private def entry (z : Input) (l c : ℕ) : ℕ × ℕ := (z.1.2.1.getD l []).getD c (0, 1)

-- The denominator and the numerators that the certificate gives for item `j` and coordinate `c`.
private def wit (z : Input) (j c : ℕ) : ℕ × List ℕ := (z.2.2.2.2.getD j []).getD c (0, [])

-- The bin of item `l` either differs from that of item `j`, or the numerator of item `l` over the
-- denominator for `(j, c)` is at least coordinate `c` of item `l`.
private def okPair (z : Input) (j c l : ℕ) : Bool :=
  !decide (binOf z l = binOf z j) ||
    decide ((entry z l c).1 * (wit z j c).1 ≤ (wit z j c).2.getD l 0 * (entry z l c).2)

-- For item `j` and coordinate `c`: a positive denominator, numerators summing to at most it, and
-- `okPair` for every listed item.
private def okCoord (z : Input) (j c : ℕ) : Bool :=
  decide (0 < (wit z j c).1) && decide ((wit z j c).2.sum ≤ (wit z j c).1) &&
    z.2.2.1.all fun l => okPair z j c l

-- `okCoord` for item `j` and every listed coordinate.
private def okItem (z : Input) (j : ℕ) : Bool := z.2.2.2.1.all fun c => okCoord z j c

-- The listed item indices cover `0, …, n - 1` and the coordinate indices `0, …, d - 1`, and every
-- item goes to a bin below `K`.
private def okIndices (z : Input) : Bool :=
  (z.2.2.1.all fun l => decide (l < z.1.2.1.length)) &&
  (!decide (0 < z.1.2.1.length) || z.2.2.1.any fun l => decide (l = 0)) &&
  (z.2.2.1.all fun l => !decide (l + 1 < z.1.2.1.length) ||
    z.2.2.1.any fun l' => decide (l' = l + 1)) &&
  (z.2.2.2.1.all fun c => decide (c < z.1.1)) &&
  (!decide (0 < z.1.2.1.length) || z.2.2.2.1.any fun c => decide (c = 0)) &&
  (z.2.2.2.1.all fun c => !decide (c + 1 < z.1.1) ||
    z.2.2.2.1.any fun c' => decide (c' = c + 1)) &&
  (z.2.2.1.all fun l => decide (binOf z l < z.1.2.2))

-- The instance is well formed (`WellFormed`).
private def okShape (z : Input) : Bool :=
  decide (2 ≤ z.1.1) &&
  (z.1.2.1.all fun v => decide (v.length = z.1.1) &&
    v.all fun e => decide (0 < e.2) && decide (e.1 ≤ e.2)) &&
  decide (0 < z.1.2.2)

-- Everything the verifier checks on a decoded instance and certificate.
private def accepts (z : Input) : Bool :=
  okShape z && okIndices z && z.2.2.1.all fun j => okItem z j

/-! ### The verifier is polynomial-time -/

section Fields

variable {Q : Type} [BitstringEncoding Q] {z : Q → Input}

private theorem rDim (hz : PolyRaw z) : PolyRaw fun q => (z q).1.1 :=
  (hz.comp PolyRaw.fst).comp PolyRaw.fst

private theorem rItems (hz : PolyRaw z) : PolyRaw fun q => (z q).1.2.1 :=
  ((hz.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.fst

private theorem rBins (hz : PolyRaw z) : PolyRaw fun q => (z q).1.2.2 :=
  ((hz.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.snd

private theorem rSig (hz : PolyRaw z) : PolyRaw fun q => (z q).2.1 :=
  (hz.comp PolyRaw.snd).comp PolyRaw.fst

private theorem rLs (hz : PolyRaw z) : PolyRaw fun q => (z q).2.2.1 :=
  ((hz.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst

private theorem rCs (hz : PolyRaw z) : PolyRaw fun q => (z q).2.2.2.1 :=
  (((hz.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst

private theorem rW (hz : PolyRaw z) : PolyRaw fun q => (z q).2.2.2.2 :=
  (((hz.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd

private theorem rBin {l : Q → ℕ} (hz : PolyRaw z) (hl : PolyRaw l) :
    PolyRaw fun q => binOf (z q) (l q) :=
  raw_getD (rSig hz) hl 0

private theorem rEntry {l c : Q → ℕ} (hz : PolyRaw z) (hl : PolyRaw l) (hc : PolyRaw c) :
    PolyRaw fun q => entry (z q) (l q) (c q) :=
  raw_getD (raw_getD (rItems hz) hl []) hc (0, 1)

private theorem rWit {j c : Q → ℕ} (hz : PolyRaw z) (hj : PolyRaw j) (hc : PolyRaw c) :
    PolyRaw fun q => wit (z q) (j q) (c q) :=
  raw_getD (raw_getD (rW hz) hj []) hc (0, [])

end Fields

private theorem rawPair :
    PolyRaw fun q : ((Input × ℕ) × ℕ) × ℕ => okPair q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  have hz : PolyRaw fun q : ((Input × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.fst
  have hj : PolyRaw fun q : ((Input × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd
  have hc : PolyRaw fun q : ((Input × ℕ) × ℕ) × ℕ => q.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have hl : PolyRaw fun q : ((Input × ℕ) × ℕ) × ℕ => q.2 := PolyRaw.snd
  exact raw_or (raw_not (raw_eq (rBin hz hl) (rBin hz hj)))
    (raw_le (PolyRaw.natMul ((rEntry hz hl hc).comp PolyRaw.fst) ((rWit hz hj hc).comp PolyRaw.fst))
      (PolyRaw.natMul (raw_getD ((rWit hz hj hc).comp PolyRaw.snd) hl 0)
        ((rEntry hz hl hc).comp PolyRaw.snd)))

private theorem rawCoord : PolyRaw fun q : (Input × ℕ) × ℕ => okCoord q.1.1 q.1.2 q.2 := by
  have hz : PolyRaw fun q : (Input × ℕ) × ℕ => q.1.1 := PolyRaw.fst.comp PolyRaw.fst
  have hj : PolyRaw fun q : (Input × ℕ) × ℕ => q.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have hc : PolyRaw fun q : (Input × ℕ) × ℕ => q.2 := PolyRaw.snd
  exact raw_and (raw_and (raw_lt (PolyRaw.const 0) ((rWit hz hj hc).comp PolyRaw.fst))
    (raw_le (raw_sum ((rWit hz hj hc).comp PolyRaw.snd)) ((rWit hz hj hc).comp PolyRaw.fst)))
    (raw_all (rLs hz) rawPair)

private theorem rawItem : PolyRaw fun q : Input × ℕ => okItem q.1 q.2 :=
  raw_all (rCs (PolyRaw.fst : PolyRaw fun q : Input × ℕ => q.1)) rawCoord

private theorem rawIndices : PolyRaw okIndices := by
  have h0 : PolyRaw fun z : Input => z := PolyRaw.id
  have z1 : PolyRaw fun q : Input × ℕ => q.1 := PolyRaw.fst
  have x1 : PolyRaw fun q : Input × ℕ => q.2 := PolyRaw.snd
  have x2 : PolyRaw fun q : (Input × ℕ) × ℕ => q.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have y2 : PolyRaw fun q : (Input × ℕ) × ℕ => q.2 := PolyRaw.snd
  have one : PolyRaw fun _ : Input × ℕ => 1 := PolyRaw.const 1
  have one₂ : PolyRaw fun _ : (Input × ℕ) × ℕ => 1 := PolyRaw.const 1
  have zero : PolyRaw fun _ : Input => 0 := PolyRaw.const 0
  exact raw_and (raw_and (raw_and (raw_and (raw_and (raw_and
    (raw_all (rLs h0) (raw_lt x1 ((rItems z1).comp PolyRaw.length)))
    (raw_or (raw_not (raw_lt zero ((rItems h0).comp PolyRaw.length)))
      (raw_any (rLs h0) (raw_eq x1 (PolyRaw.const 0)))))
    (raw_all (rLs h0) (raw_or (raw_not (raw_lt (PolyRaw.natAdd x1 one)
        ((rItems z1).comp PolyRaw.length)))
      (raw_any (rLs z1) (raw_eq y2 (PolyRaw.natAdd x2 one₂))))))
    (raw_all (rCs h0) (raw_lt x1 (rDim z1))))
    (raw_or (raw_not (raw_lt zero ((rItems h0).comp PolyRaw.length)))
      (raw_any (rCs h0) (raw_eq x1 (PolyRaw.const 0)))))
    (raw_all (rCs h0) (raw_or (raw_not (raw_lt (PolyRaw.natAdd x1 one) (rDim z1)))
      (raw_any (rCs z1) (raw_eq y2 (PolyRaw.natAdd x2 one₂))))))
    (raw_all (rLs h0) (raw_lt (rBin z1 x1) (rBins z1)))

private theorem rawShape : PolyRaw okShape := by
  have h0 : PolyRaw fun z : Input => z := PolyRaw.id
  have z1 : PolyRaw fun q : Input × List (ℕ × ℕ) => q.1 := PolyRaw.fst
  have v1 : PolyRaw fun q : Input × List (ℕ × ℕ) => q.2 := PolyRaw.snd
  have e2 : PolyRaw fun q : (Input × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2 := PolyRaw.snd
  exact raw_and (raw_and (raw_le (PolyRaw.const 2) (rDim h0))
    (raw_all (rItems h0) (raw_and (raw_eq (v1.comp PolyRaw.length) (rDim z1))
      (raw_all v1 (raw_and (raw_lt (PolyRaw.const 0) (e2.comp PolyRaw.snd))
        (raw_le (e2.comp PolyRaw.fst) (e2.comp PolyRaw.snd)))))))
    (raw_lt (PolyRaw.const 0) (rBins h0))

private theorem rawAccepts : PolyRaw accepts := by
  have h0 : PolyRaw fun z : Input => z := PolyRaw.id
  exact raw_and (raw_and rawShape rawIndices) (raw_all (rLs h0) rawItem)

-- The verifier on an instance string and a certificate string: the framed pair must decode, and
-- `accepts` must hold of it.
private def verify (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := Input) (delimit p.1 ++ p.2)).elim false accepts

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hd : PolyDecodable Input :=
    polyDecodable_prod (polyDecodable_prod hn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hn))) hn))
      (polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_prod hl
        (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hl))))))
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have hc : PolyCanonical Input :=
    polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn cn))) cn))
      (polyCanonical_prod cl (polyCanonical_prod cl (polyCanonical_prod cl
        (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn cl))))))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  -- On the encoding of a pair `(x, w)` of bit strings, this computes `delimit x ++ w`.
  have hs := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine polyFromRaw (hs.comp (PolyRaw.decodeElim hc hd rawAccepts false)) fun p => ?_
  rw [show bitEncode p = delimit (bitEncode p.1) ++ bitEncode p.2 from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

-- What the verifier checks, as a proposition.
private def Accepts (z : Input) : Prop :=
  WellFormed z.1 ∧
  ((∀ l ∈ z.2.2.1, l < z.1.2.1.length) ∧ (0 < z.1.2.1.length → 0 ∈ z.2.2.1) ∧
    (∀ l ∈ z.2.2.1, l + 1 < z.1.2.1.length → l + 1 ∈ z.2.2.1) ∧
    (∀ c ∈ z.2.2.2.1, c < z.1.1) ∧ (0 < z.1.2.1.length → 0 ∈ z.2.2.2.1) ∧
    (∀ c ∈ z.2.2.2.1, c + 1 < z.1.1 → c + 1 ∈ z.2.2.2.1) ∧
    ∀ l ∈ z.2.2.1, binOf z l < z.1.2.2) ∧
  ∀ j ∈ z.2.2.1, ∀ c ∈ z.2.2.2.1, 0 < (wit z j c).1 ∧ (wit z j c).2.sum ≤ (wit z j c).1 ∧
    ∀ l ∈ z.2.2.1, binOf z l = binOf z j →
      (entry z l c).1 * (wit z j c).1 ≤ (wit z j c).2.getD l 0 * (entry z l c).2

private theorem accepts_iff (z : Input) : accepts z = true ↔ Accepts z := by
  simp [accepts, okShape, okIndices, okItem, okCoord, okPair, Accepts, WellFormed,
    imp_iff_not_or, and_assoc]

private theorem verify_iff {x w : List Bool} {i : VectorBinPackingInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ Accepts (i, c) := by
  rw [← accepts_iff]
  unfold verify
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq (α := VectorBinPackingInstance)
    (β := Cert), undelimit_delimit]
  simp [hx, hw]

-- A string that does not decode, as the instance or as the certificate, is rejected.
private theorem verify_of_none {x w : List Bool}
    (h : bitDecode (α := VectorBinPackingInstance) x = none ∨ bitDecode (α := Cert) w = none) :
    verify (x, w) = false := by
  unfold verify
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq (α := VectorBinPackingInstance)
    (β := Cert), undelimit_delimit]
  rcases h with h | h <;> simp [h]

/-! ### Soundness -/

private theorem mem_of_cover {ls : List ℕ} {n : ℕ} (h0 : 0 < n → 0 ∈ ls)
    (hs : ∀ l ∈ ls, l + 1 < n → l + 1 ∈ ls) {l : ℕ} (hl : l < n) : l ∈ ls := by
  induction l with
  | zero => exact h0 hl
  | succ k ih => exact hs k (ih (by omega)) hl

private theorem sum_getD_le : ∀ (as : List ℕ) (n : ℕ), ∑ l : Fin n, as.getD l 0 ≤ as.sum
  | [], n => by simp
  | _ :: _, 0 => by simp
  | a :: t, n + 1 => by
    rw [Fin.sum_univ_succ]
    simpa using Nat.add_le_add_left (sum_getD_le t n) a

-- Coordinate `k` of item `l` of a well-formed instance is the listed pair, with a positive
-- denominator.
private theorem entry_spec {i : VectorBinPackingInstance} {c : Cert} (hwf : WellFormed i)
    (l : Item i) (k : Fin i.1) :
    0 < (entry (i, c) l k).2 ∧ (entry (i, c) l k).1 ≤ (entry (i, c) l k).2 ∧
      entry (i, c) l k ∈ i.2.1[(l : ℕ)] ∧
      coord i l k = ((entry (i, c) l k).1 : ℚ) / (entry (i, c) l k).2 := by
  have hv := hwf.2.1 i.2.1[(l : ℕ)] (List.getElem_mem l.2)
  have hk : (k : ℕ) < i.2.1[(l : ℕ)].length := by rw [hv.1]; exact k.2
  have he : entry (i, c) l k = i.2.1[(l : ℕ)][(k : ℕ)] := by
    simp [entry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hm := List.getElem_mem hk
  refine ⟨he ▸ (hv.2 _ hm).1, he ▸ (hv.2 _ hm).2, he ▸ hm, ?_⟩
  simp [coord, he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private theorem sound {i : VectorBinPackingInstance} {c : Cert} (h : Accepts (i, c)) :
    WellFormed i ∧ VectorBinPackingFeasible i := by
  obtain ⟨hwf, ⟨-, h0, hs, -, hc0, hcs, hbin⟩, hsum⟩ := h
  refine ⟨hwf, ?_⟩
  have hmem : ∀ l : Item i, (l : ℕ) ∈ c.2.1 := fun l => mem_of_cover h0 hs l.2
  let σ : Item i → Fin i.2.2 := fun l => ⟨binOf (i, c) l, hbin _ (hmem l)⟩
  refine ⟨σ, fun b k => ?_⟩
  by_cases hb : ∃ j, σ j = b
  · obtain ⟨j, hj⟩ := hb
    have hk : (k : ℕ) ∈ c.2.2.1 := mem_of_cover (fun _ => hc0 j.pos) hcs k.2
    obtain ⟨hD, hsum', hle⟩ := hsum j (hmem j) k hk
    have hDq : (0 : ℚ) < (wit (i, c) j k).1 := by exact_mod_cast hD
    calc ∑ l ∈ Finset.univ.filter (fun l => σ l = b), coord i l k
        ≤ ∑ l ∈ Finset.univ.filter (fun l => σ l = b),
            (((wit (i, c) j k).2.getD l 0 : ℕ) : ℚ) / (wit (i, c) j k).1 := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hσ : binOf (i, c) l = binOf (i, c) j :=
            congrArg Fin.val ((Finset.mem_filter.mp hl).2.trans hj.symm)
          obtain ⟨hq, -, -, hcoord⟩ := entry_spec (c := c) hwf l k
          rw [hcoord, div_le_div_iff₀ (by exact_mod_cast hq) hDq]
          exact_mod_cast hle l (hmem l) hσ
      _ ≤ ∑ l : Item i, (((wit (i, c) j k).2.getD l 0 : ℕ) : ℚ) / (wit (i, c) j k).1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = ((∑ l : Item i, (wit (i, c) j k).2.getD l 0 : ℕ) : ℚ) / (wit (i, c) j k).1 := by
          rw [← Finset.sum_div]
          push_cast
          rfl
      _ ≤ ((wit (i, c) j k).2.sum : ℚ) / (wit (i, c) j k).1 := by
          gcongr
          exact_mod_cast sum_getD_le _ _
      _ ≤ 1 := (div_le_one hDq).mpr (by exact_mod_cast hsum')
  · rw [Finset.filter_false_of_mem fun j _ hj => hb ⟨j, hj⟩, Finset.sum_empty]
    exact zero_le_one

/-! ### Completeness -/

section Sizes

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem sum_length_bitEncode_le : ∀ l : List β,
    ∑ j : Fin l.length, (bitEncode l[j]).length ≤ (bitEncode l).length
  | [] => by simp
  | a :: t => by
    have ih := sum_length_bitEncode_le t
    rw [PolyRaw.encode_cons, List.length_append, length_delimit]
    calc ∑ j : Fin (a :: t).length, (bitEncode (a :: t)[j]).length
        = (bitEncode a).length + ∑ j : Fin t.length, (bitEncode t[j]).length :=
          Fin.sum_univ_succ _
      _ ≤ _ := by omega

-- Re-encoding a decoded value costs at most twice the length of the string it was decoded from.
private def Tame (α : Type) [BitstringEncoding α] : Prop :=
  ∀ {x : List Bool} {a : α}, bitDecode x = some a → (bitEncode a).length ≤ 2 * x.length

private theorem tame_nat : Tame ℕ := by
  intro x a h
  obtain rfl : decodeNat x = a := Option.some.inj h
  have h₁ := Cslib.Complexity.FramedCNF.length_normalizeNat_le x
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] at h₁
  rw [BinaryNatEncoding.bitEncode_nat]
  cases x with
  | nil => exact Nat.le_of_eq rfl
  | cons b t =>
    simp only [List.length_cons] at h₁ ⊢
    omega

private theorem tame_prod (ha : Tame α) (hb : Tame β) : Tame (α × β) := by
  intro x p h
  obtain ⟨a, b⟩ := p
  obtain ⟨u, r, rfl, hu, hr⟩ := decoded_pair_parts h
  have h₁ := ha hu
  have h₂ := hb hr
  change (delimit (bitEncode a) ++ bitEncode b).length ≤ _
  rw [List.length_append, length_delimit, List.length_append, length_delimit]
  omega

private theorem tame_blocks (hb : Tame β) : ∀ (bs : List (List Bool)) (l : List β),
    bs.mapM bitDecode = some l → (bitEncode l).length ≤ 2 * ((bs.map delimit).flatten).length
  | [], l, h => by
    obtain rfl : l = [] := by simpa using h.symm
    exact Nat.zero_le _
  | p :: bs, l, h => by
    cases hp : bitDecode (α := β) p with
    | none => simp [List.mapM_cons, hp] at h
    | some b =>
      cases ht : bs.mapM (bitDecode (α := β)) with
      | none => simp [List.mapM_cons, hp, ht] at h
      | some t =>
        obtain rfl : l = b :: t := by simpa [List.mapM_cons, hp, ht] using h.symm
        have h₁ := hb hp
        have h₂ := tame_blocks hb bs t ht
        rw [PolyRaw.encode_cons, List.length_append, length_delimit,
          List.map_cons, List.flatten_cons, List.length_append, length_delimit]
        omega

private theorem tame_list (hb : Tame β) : Tame (List β) := by
  intro x l h
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hbs]
  exact tame_blocks hb bs l hm

end Sizes

private theorem tame_instance : Tame VectorBinPackingInstance :=
  tame_prod tame_nat (tame_prod (tame_list (tame_list (tame_prod tame_nat tame_nat))) tame_nat)

-- The certificate length bound, as a function of a size parameter `N`.
private def bound (N : ℕ) : ℕ :=
  6 * (N * (2 * N + 1)) + 3 + N * (2 * (N * (2 * ((N + 1) * (2 * N + 1)) + 1)) + 1)

private theorem bound_mono {N M : ℕ} (h : N ≤ M) : bound N ≤ bound M := by
  unfold bound
  gcongr

private noncomputable def certPoly : Polynomial ℕ :=
  6 * ((2 * Polynomial.X + 2) * (2 * (2 * Polynomial.X + 2) + 1)) + 3 +
    (2 * Polynomial.X + 2) * (2 * ((2 * Polynomial.X + 2) *
      (2 * (((2 * Polynomial.X + 2) + 1) * (2 * (2 * Polynomial.X + 2) + 1)) + 1)) + 1)

private theorem certPoly_eval (L : ℕ) : certPoly.eval L = bound (2 * L + 2) := by
  simp [certPoly, bound]

-- A certificate of the shape that `complete` builds has length at most `certPoly`.
private theorem cert_length_le {x : List Bool} {i : VectorBinPackingInstance}
    (hx : bitDecode x = some i) (hwf : WellFormed i) {σs : List ℕ}
    (hσl : σs.length = i.2.1.length) (hσ : ∀ a ∈ σs, a < i.2.2)
    {W : List (List (ℕ × List ℕ))} (hWl : W.length = i.2.1.length)
    (hrow : ∀ r ∈ W, r.length = i.1)
    (hent : ∀ r ∈ W, ∀ e ∈ r, e.1.size ≤ (bitEncode i.2.1).length + 1 ∧
      e.2.length = i.2.1.length ∧ ∀ a ∈ e.2, a ≤ e.1) :
    (bitEncode ((σs, List.range i.2.1.length,
      if 0 < i.2.1.length then List.range i.1 else [], W) : Cert)).length ≤
      certPoly.eval x.length := by
  obtain ⟨d, items, K⟩ := i
  simp only at hσl hσ hWl hrow hent ⊢
  have hE := tame_instance hx
  rw [show bitEncode (d, items, K) = delimit (bitEncode d) ++ (delimit (bitEncode items) ++
    bitEncode K) from rfl, List.length_append, List.length_append, length_delimit,
    length_delimit] at hE
  have hn : items.length ≤ (bitEncode items).length :=
    decoded_list_length_le (bitDecode_bitEncode items)
  have hK : K.size = (bitEncode K).length := (BinaryNatEncoding.length_bitEncode K).symm
  have hd : 0 < items.length → d ≤ (bitEncode items).length := fun h => by
    have hv := (hwf.2.1 items[0] (List.getElem_mem h)).1
    have h₁ := decoded_list_length_le (bitDecode_bitEncode items[0])
    have h₂ := length_bitEncode_le_of_mem (List.getElem_mem h)
    simp only at hv
    omega
  set N := (bitEncode items).length + (bitEncode K).length + 2 with hN
  have hNx : N ≤ 2 * x.length + 2 := by omega
  -- The parts of the certificate.
  have hS : (bitEncode σs).length ≤ N * (2 * N + 1) := by
    refine (list_nat_encode_length_le σs N fun a ha => ?_).trans ?_
    · have := Nat.size_le_size (hσ a ha).le
      omega
    · exact Nat.mul_le_mul_right _ (by omega)
  have hL : (bitEncode (List.range items.length)).length ≤ N * (2 * N + 1) := by
    refine (bounded_nat_list_encode_length_le _ items.length (by simp)
      fun a ha => List.mem_range.mp ha).trans ?_
    exact Nat.mul_le_mul (by omega) (by omega)
  have hC : (bitEncode (if 0 < items.length then List.range d else [])).length ≤
      N * (2 * N + 1) := by
    split_ifs with h
    · have := hd h
      refine (bounded_nat_list_encode_length_le _ d (by simp)
        fun a ha => List.mem_range.mp ha).trans ?_
      exact Nat.mul_le_mul (by omega) (by omega)
    · exact Nat.zero_le _
  have hW : (bitEncode W).length ≤ N * (2 * (N * (2 * ((N + 1) * (2 * N + 1)) + 1)) + 1) := by
    refine (MaximumWeightConnectedSubgraph.length_encode_list_le _ W fun r hr => ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    have hpos : 0 < items.length := hWl ▸ List.length_pos_of_mem hr
    refine (MaximumWeightConnectedSubgraph.length_encode_list_le _ r fun e he => ?_).trans
      (Nat.mul_le_mul_right _ (by have := hd hpos; have := hrow r hr; omega))
    obtain ⟨hs, hl, ha⟩ := hent r hr e he
    change (delimit (bitEncode e.1) ++ bitEncode e.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have h₁ := list_nat_encode_length_le e.2 N fun a h => by
      have := Nat.size_le_size (ha a h)
      omega
    have h₂ : e.2.length * (2 * N + 1) ≤ N * (2 * N + 1) := Nat.mul_le_mul_right _ (by omega)
    have h₃ : (N + 1) * (2 * N + 1) = 2 * N + 1 + N * (2 * N + 1) := by ring
    omega
  rw [certPoly_eval]
  refine le_trans ?_ (bound_mono hNx)
  rw [show bitEncode ((σs, List.range items.length,
      if 0 < items.length then List.range d else [], W) : Cert) =
    delimit (bitEncode σs) ++ (delimit (bitEncode (List.range items.length)) ++
      (delimit (bitEncode (if 0 < items.length then List.range d else [])) ++ bitEncode W))
    from rfl]
  simp only [List.length_append, length_delimit]
  unfold bound
  omega

private theorem complete {x : List Bool} {i : VectorBinPackingInstance}
    (hx : bitDecode x = some i) (hwf : WellFormed i) (hf : VectorBinPackingFeasible i) :
    ∃ c : Cert, Accepts (i, c) ∧ (bitEncode c).length ≤ certPoly.eval x.length := by
  classical
  obtain ⟨σ, hσ⟩ := hf
  -- Coordinate `k` of item `l`, its properties, and the denominators.
  let e : ℕ → ℕ → ℕ × ℕ := fun l k => (i.2.1.getD l []).getD k (0, 1)
  have hq : ∀ (l : Item i) (k : Fin i.1), 0 < (e l k).2 ∧ (e l k).1 ≤ (e l k).2 ∧
      e l k ∈ i.2.1[(l : ℕ)] ∧ coord i l k = ((e l k).1 : ℚ) / (e l k).2 :=
    fun l k => entry_spec (c := ([], [], [], [])) hwf l k
  let D : Fin i.1 → ℕ := fun k => ∏ l : Item i, (e l k).2
  have hdvd : ∀ (l : Item i) (k : Fin i.1), (e l k).2 ∣ D k :=
    fun l k => Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
  have hDpos : ∀ k, 0 < D k := fun k => Finset.prod_pos fun l _ => (hq l k).1
  -- The numerator of item `l` for the bin of item `j` and coordinate `k`.
  let num : Item i → Fin i.1 → Item i → ℕ := fun j k l =>
    if σ l = σ j then (e l k).1 * (D k / (e l k).2) else 0
  have hnum : ∀ j k l, num j k l ≤ D k := fun j k l => by
    simp only [num]
    split_ifs
    · calc (e l k).1 * (D k / (e l k).2) ≤ (e l k).2 * (D k / (e l k).2) :=
            Nat.mul_le_mul_right _ (hq l k).2.1
        _ = D k := Nat.mul_div_cancel' (hdvd l k)
    · exact Nat.zero_le _
  let W : List (List (ℕ × List ℕ)) :=
    List.ofFn fun j : Item i => List.ofFn fun k : Fin i.1 => (D k, List.ofFn (num j k))
  let c : Cert := (List.ofFn fun l : Item i => (σ l : ℕ), List.range i.2.1.length,
    if 0 < i.2.1.length then List.range i.1 else [], W)
  have hcs : ∀ k ∈ c.2.2.1, 0 < i.2.1.length ∧ k < i.1 := fun k hk => by
    by_cases h : 0 < i.2.1.length
    · simp only [c, h, ↓reduceIte, List.mem_range] at hk
      exact ⟨h, hk⟩
    · simp [c, h] at hk
  have hbin : ∀ l (hl : l < i.2.1.length), binOf (i, c) l = σ ⟨l, hl⟩ := fun l hl => by
    simp [binOf, c, List.getD_eq_getElem?_getD, hl]
  have hwit : ∀ j (hj : j < i.2.1.length) k (hk : k < i.1),
      wit (i, c) j k = (D ⟨k, hk⟩, List.ofFn (num ⟨j, hj⟩ ⟨k, hk⟩)) := fun j hj k hk => by
    simp [wit, c, W, List.getD_eq_getElem?_getD, hj, hk]
  refine ⟨c, ?_, ?_⟩
  · refine ⟨hwf, ⟨fun l hl => List.mem_range.mp hl, fun h => List.mem_range.mpr h,
      fun l _ h => List.mem_range.mpr h, fun k hk => (hcs k hk).2, fun h => ?_,
      fun k hk h => ?_, fun l hl => ?_⟩, fun j hj k hk => ?_⟩
    · simp only [c, h, ↓reduceIte, List.mem_range]
      exact lt_of_lt_of_le two_pos hwf.1
    · simp only [c, (hcs k hk).1, ↓reduceIte, List.mem_range]
      exact h
    · rw [hbin l (List.mem_range.mp hl)]
      exact (σ _).2
    · have hj' : j < i.2.1.length := List.mem_range.mp hj
      have hk' : k < i.1 := (hcs k hk).2
      rw [hwit j hj' k hk']
      refine ⟨hDpos _, ?_, fun l hl hσl => ?_⟩
      · rw [List.sum_ofFn]
        have hQ : ((∑ l, num ⟨j, hj'⟩ ⟨k, hk'⟩ l : ℕ) : ℚ) ≤ D ⟨k, hk'⟩ := by
          push_cast
          calc ∑ l, (num ⟨j, hj'⟩ ⟨k, hk'⟩ l : ℚ)
              = ∑ l ∈ Finset.univ.filter (fun l => σ l = σ ⟨j, hj'⟩),
                  (D ⟨k, hk'⟩ : ℚ) * coord i l ⟨k, hk'⟩ := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun l _ => ?_
                simp only [num]
                split_ifs with h
                · have hq0 : ((e l k).2 : ℚ) ≠ 0 := by
                    exact_mod_cast (hq l ⟨k, hk'⟩).1.ne'
                  rw [(hq l ⟨k, hk'⟩).2.2.2, Nat.cast_mul, Nat.cast_div (hdvd l _) hq0]
                  ring
                · simp
            _ = (D ⟨k, hk'⟩ : ℚ) * ∑ l ∈ Finset.univ.filter (fun l => σ l = σ ⟨j, hj'⟩),
                  coord i l ⟨k, hk'⟩ := by rw [Finset.mul_sum]
            _ ≤ (D ⟨k, hk'⟩ : ℚ) * 1 := by
                gcongr
                exact hσ (σ ⟨j, hj'⟩) ⟨k, hk'⟩
            _ = D ⟨k, hk'⟩ := mul_one _
        exact_mod_cast hQ
      · have hl' : l < i.2.1.length := List.mem_range.mp hl
        rw [hbin l hl', hbin j hj'] at hσl
        have hσ' : σ ⟨l, hl'⟩ = σ ⟨j, hj'⟩ := Fin.ext hσl
        have hg : (List.ofFn (num ⟨j, hj'⟩ ⟨k, hk'⟩)).getD l 0 =
            num ⟨j, hj'⟩ ⟨k, hk'⟩ ⟨l, hl'⟩ := by
          simp [List.getD_eq_getElem?_getD, hl']
        rw [hg]
        simp only [num, hσ', ↓reduceIte]
        change (e l k).1 * D ⟨k, hk'⟩ ≤ (e l k).1 * (D ⟨k, hk'⟩ / (e l k).2) * (e l k).2
        rw [Nat.mul_assoc, Nat.div_mul_cancel (hdvd ⟨l, hl'⟩ ⟨k, hk'⟩)]
  · refine cert_length_le hx hwf (by simp) (fun a ha => ?_) (by simp [W]) (fun r hr => ?_)
      fun r hr p hp => ?_
    · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
      exact (σ l).2
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      simp
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
      refine ⟨?_, by simp, fun a ha => ?_⟩
      · -- The denominator is at most `2 ^ (bitEncode i.2.1).length`.
        refine Nat.size_le.mpr (lt_of_le_of_lt (b := 2 ^ (bitEncode i.2.1).length) ?_
          (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
        calc D k = ∏ l : Item i, (e l k).2 := rfl
          _ ≤ ∏ l : Item i, 2 ^ (bitEncode i.2.1[(l : ℕ)]).length := by
            refine Finset.prod_le_prod fun l _ => ?_
            have h₁ := length_bitEncode_le_of_mem (hq l k).2.2.1
            rw [BinaryNatEncoding.bitEncode_pair_nat_length] at h₁
            exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ = 2 ^ ∑ l : Item i, (bitEncode i.2.1[(l : ℕ)]).length :=
            Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ 2 ^ (bitEncode i.2.1).length :=
            Nat.pow_le_pow_right (by norm_num) (sum_length_bitEncode_le _)
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
        exact hnum j k l

/-! ### Membership in NP -/

/-- **VECTOR BIN PACKING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem vectorBinPacking_mem_NP :
    vectorBinPackingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨certPoly, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := VectorBinPackingInstance) x with
  | none => simp [vectorBinPackingDec, hx, verify_of_none (Or.inl hx)]
  | some i =>
    simp only [vectorBinPackingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, hl, (verify_iff hx (bitDecode_bitEncode c)).mpr hc⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify_of_none (Or.inr hw)] at h
      | some c => exact sound ((verify_iff hx hw).mp h)

end MetaMathlibExt.Complexity.NPComplete.VectorBinPacking
