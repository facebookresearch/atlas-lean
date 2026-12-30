/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.HPFoldingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTimeKit.NatMagnitude
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Protein folding in the square lattice belongs to NP

The certificate supplies two tables of pairs of naturals: the coordinates of the residues
and the endpoints of `K` distinct contacts. Translation makes the coordinates nonnegative
and at most twice the string length. We also supply a list of indices to loop over. Checking
that it contains zero and is closed under successor up to both table bounds ensures that
no required index escapes the checks, without ever looping up to an arbitrary binary `K`.

The table checks use total frame operations. The NP proof applies them to the canonical
encoding of the decoded instance and certificate, including on noncanonical inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory StatMech.Lattice
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open MetaMathlibExt.ComplexityTheory.PolyTime (bitsNat natBits)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Pair := ℕ × ℕ
private abbrev Certificate := List ℕ × List Pair × List Pair

private def site (p : Pair) : Site 2 := fun j => if j = 0 then p.1 else p.2

private def same (p q : Pair) : Bool := decide (p.1 = q.1) && decide (p.2 = q.2)

private def unitGap (a b : ℕ) : Bool := decide (a + 1 = b) || decide (b + 1 = a)

private def neighbours (p q : Pair) : Bool :=
  (unitGap p.1 q.1 && decide (p.2 = q.2)) || (decide (p.1 = q.1) && unitGap p.2 q.2)

private theorem same_iff (p q : Pair) : same p q = true ↔ p = q := by
  simp [same, Prod.ext_iff]

private theorem site_inj {p q : Pair} : site p = site q ↔ p = q := by
  refine ⟨fun h => Prod.ext ?_ ?_, congrArg site⟩
  · simpa [site] using congrFun h 0
  · simpa [site] using congrFun h 1

private theorem neighbours_iff (p q : Pair) :
    neighbours p q = true ↔ (hypercubicLattice 2).Adj (site p) (site q) := by
  simp [neighbours, unitGap, hypercubicLattice_adj, Fin.sum_univ_two, site]
  omega

/-! ### The verifier on bit strings -/

private def lookup (xs : Bits) (i : ℕ) : Bits := frameAt (encodeNat i) xs

private def entry (xs : Bits) (i : ℕ) : Pair :=
  (decodeNat (firstFrame (lookup xs i)), decodeNat (afterFrame (lookup xs i)))

private def inRange (s : Bits) (i : ℕ) : Bool := frameLt (encodeNat i) s

private def contactOK (s a : Bits) (p : Pair) : Bool :=
  inRange s p.1 && inRange s p.2 && decide (p.1 + 1 < p.2) &&
    (lookup s p.1).headD false && (lookup s p.2).headD false &&
    neighbours (entry a p.1) (entry a p.2)

-- `q` packs the input `(s, K)` followed by the certificate `(indices, positions, contacts)`.
private def residues (q : Bits) := firstFrame (firstFrame q)
private def bound (q : Bits) := decodeNat (afterFrame (firstFrame q))
private def indices (q : Bits) := firstFrame (afterFrame q)
private def positions (q : Bits) := firstFrame (afterFrame (afterFrame q))
private def links (q : Bits) := afterFrame (afterFrame (afterFrame q))

private def stepOK (a : Bits) (i j : ℕ) : Bool :=
  (decide (i = j) || !same (entry a i) (entry a j)) &&
    (!decide (i + 1 = j) || neighbours (entry a i) (entry a j))

private def pairOK (q : Bits) (i j : ℕ) : Bool :=
  (!(inRange (residues q) i && inRange (residues q) j) || stepOK (positions q) i j) &&
    (!(decide (i < bound q) && decide (j < bound q)) || decide (i = j) ||
      !same (entry (links q) i) (entry (links q) j))

private def hasIndex (xs : Bits) (i : ℕ) : Bool :=
  anyF (fun u v => decide (decodeNat u = decodeNat v)) (encodeNat i) xs

private def rowOK (q r : Bits) : Bool :=
  let i := decodeNat r
  (!(inRange (residues q) (i + 1) || decide (i + 1 < bound q)) || hasIndex (indices q) (i + 1)) &&
    (!decide (i < bound q) || contactOK (residues q) (positions q) (entry (links q) i)) &&
    allF (fun c t => pairOK (firstFrame c) (decodeNat (afterFrame c)) (decodeNat t))
      (delimit q ++ r) (indices q)

private def check (q : Bits) : Bool :=
  hasIndex (indices q) 0 && allF rowOK q (indices q)

private def verify (u : Bits × Bits) : Bool :=
  (bitDecode (α := HPFoldingInstance) u.1).isSome && check (delimit u.1 ++ u.2)

/-! ### Polynomial time -/

private theorem polyEntry {a : Bits → Bits} {i : Bits → ℕ} (ha : IsPolyTime a) (hi : IsPolyTime i) :
    IsPolyTime fun x => entry (a x) (i x) := by
  have h : IsPolyTime fun x => lookup (a x) (i x) := polyFrameAt (hi.comp natBits) ha
  exact polyProd ((h.comp polyFirstFrame).comp bitsNat) ((h.comp polyAfterFrame).comp bitsNat)

private theorem polySame {p q : Bits → Pair} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun x => same (p x) (q x) :=
  polyAnd (polyEqNat (polyFst hp) (polyFst hq)) (polyEqNat (polySnd hp) (polySnd hq))

private theorem polyGap {u v : Bits → ℕ} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun x => unitGap (u x) (v x) :=
  combine Bool.or (polyEqNat (polySuccNat hu) hv) (polyEqNat (polySuccNat hv) hu)

private theorem polyNeighbours {p q : Bits → Pair} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun x => neighbours (p x) (q x) :=
  combine Bool.or
    (polyAnd (polyGap (polyFst hp) (polyFst hq)) (polyEqNat (polySnd hp) (polySnd hq)))
    (polyAnd (polyEqNat (polyFst hp) (polyFst hq)) (polyGap (polySnd hp) (polySnd hq)))

private theorem polyContact {s a : Bits → Bits} {p : Bits → Pair}
    (hs : IsPolyTime s) (ha : IsPolyTime a) (hp : IsPolyTime p) :
    IsPolyTime fun x => contactOK (s x) (a x) (p x) := by
  have hi := (polyFst hp).comp natBits
  have hj := (polySnd hp).comp natBits
  have hr := polyAnd (polyFrameLt hi hs) (polyFrameLt hj hs)
  have hl := polyAnd hr (polyLtNat (polySuccNat (polyFst hp)) (polySnd hp))
  have hh := polyAnd (polyAnd hl (polyHead (polyFrameAt hi hs))) (polyHead (polyFrameAt hj hs))
  exact polyAnd hh (polyNeighbours (polyEntry ha (polyFst hp)) (polyEntry ha (polySnd hp)))

private theorem polyPairOK {q : Bits → Bits} {i j : Bits → ℕ} (hq : IsPolyTime q)
    (hi : IsPolyTime i) (hj : IsPolyTime j) : IsPolyTime fun x => pairOK (q x) (i x) (j x) := by
  have hs := (hq.comp polyFirstFrame).comp polyFirstFrame
  have hk := ((hq.comp polyFirstFrame).comp polyAfterFrame).comp bitsNat
  have hw := (hq.comp polyAfterFrame).comp polyAfterFrame
  have ha := hw.comp polyFirstFrame
  have hb := hw.comp polyAfterFrame
  have hai := polyEntry ha hi
  have haj := polyEntry ha hj
  have hstep := polyAnd (combine Bool.or (polyEqNat hi hj) (polyNotB (polySame hai haj)))
    (combine Bool.or (polyNotB (polyEqNat (polySuccNat hi) hj)) (polyNeighbours hai haj))
  have hr := polyAnd (polyFrameLt (hi.comp natBits) hs) (polyFrameLt (hj.comp natBits) hs)
  have hl := polyAnd (polyLtNat hi hk) (polyLtNat hj hk)
  exact polyAnd (combine Bool.or (polyNotB hr) hstep)
    (combine Bool.or (combine Bool.or (polyNotB hl) (polyEqNat hi hj))
      (polyNotB (polySame (polyEntry hb hi) (polyEntry hb hj))))

private theorem polyHasIndex {a : Bits → Bits} {i : Bits → ℕ} (ha : IsPolyTime a)
    (hi : IsPolyTime i) : IsPolyTime fun x => hasIndex (a x) (i x) :=
  polyAnyF (P := fun u v => decide (decodeNat u = decodeNat v))
    (polyNatEq polyFirstFrame polyAfterFrame) (hi.comp natBits) ha

private theorem polyRowOK : IsPolyTime fun x => rowOK (firstFrame x) (afterFrame x) := by
  have hf := polyFirstFrame
  have ht := polyAfterFrame
  have hs := (hf.comp hf).comp hf
  have hk := ((hf.comp hf).comp ht).comp bitsNat
  have hr := (hf.comp ht).comp hf
  have hw := (hf.comp ht).comp ht
  have hi := ht.comp bitsNat
  have hsuc := polySuccNat hi
  have hsucc := combine Bool.or (polyNotB (combine Bool.or (polyFrameLt (hsuc.comp natBits) hs)
    (polyLtNat hsuc hk))) (polyHasIndex hr hsuc)
  have hcontact := combine Bool.or (polyNotB (polyLtNat hi hk))
    (polyContact hs (hw.comp hf) (polyEntry (hw.comp ht) hi))
  exact polyAnd (polyAnd hsucc hcontact)
    (polyAllF (P := fun c t => pairOK (firstFrame c) (decodeNat (afterFrame c)) (decodeNat t))
      (polyPairOK (hf.comp hf) ((hf.comp ht).comp bitsNat) hi) (polyPack hf ht) hr)

private theorem polyCheck : IsPolyTime check := by
  have hr := polyAfterFrame.comp polyFirstFrame
  exact polyAnd (polyHasIndex hr (Cslib.Complexity.isPolyTime_const 0))
    (polyAllF (P := rowOK) polyRowOK polyId hr)

/-! ### What the checks imply -/

private def walk (s : List Bool) (a : Bits) : Fin s.length → Site 2 :=
  fun i => site (entry a i.val)

private def endpoints {n : ℕ} (p : Fin n × Fin n) : Pair := (p.1.val, p.2.val)

private theorem range_eq {b s : Bits} (hs : bitDecode b = some s) (i : ℕ) :
    inRange b i = decide (i < s.length) := by
  rw [inRange, frameLt_decode hs, decode_encodeNat]

private theorem residue_eq {b s : Bits} (hs : bitDecode b = some s) (i : Fin s.length) :
    (lookup b i.val).headD false = s.get i := by
  have h := frameAt_decode hs (j := encodeNat i.val) (by simp)
  simp only [lookup, bool_eq_of_decode h, List.headD_cons, decode_encodeNat, List.get_eq_getElem]

private theorem contact_iff {b s : Bits} (hs : bitDecode b = some s) (a : Bits) (p : Pair) :
    contactOK b a p = true ↔ ∃ e : ↥(contacts 2 s (walk s a)), endpoints e.val = p := by
  classical
  simp only [contactOK, Bool.and_eq_true, range_eq hs, decide_eq_true_eq, neighbours_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hi, hj⟩, hlt⟩, h₁⟩, h₂⟩, hadj⟩
    let i : Fin s.length := ⟨p.1, hi⟩
    let j : Fin s.length := ⟨p.2, hj⟩
    refine ⟨⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_, ?_, hadj⟩⟩, rfl⟩
    · exact (residue_eq hs i).symm.trans h₁
    · exact (residue_eq hs j).symm.trans h₂
  · rintro ⟨⟨⟨i, j⟩, he⟩, rfl⟩
    obtain ⟨-, hlt, h₁, h₂, hadj⟩ := Finset.mem_filter.mp he
    exact ⟨⟨⟨⟨⟨i.isLt, j.isLt⟩, hlt⟩, (residue_eq hs i).trans h₁⟩,
      (residue_eq hs j).trans h₂⟩, hadj⟩

private theorem step_iff (a : Bits) (i j : ℕ) : stepOK a i j = true ↔
    (entry a i = entry a j → i = j) ∧
    (i + 1 = j → (hypercubicLattice 2).Adj (site (entry a i)) (site (entry a j))) := by
  simp only [stepOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    decide_eq_true_eq, same_iff, neighbours_iff]
  tauto

private theorem pair_iff {q s : Bits} (hs : bitDecode (residues q) = some s) (i j : ℕ) :
    pairOK q i j = true ↔
      (i < s.length → j < s.length → stepOK (positions q) i j = true) ∧
      (i < bound q → j < bound q → entry (links q) i = entry (links q) j → i = j) := by
  simp only [pairOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    range_eq hs, decide_eq_true_eq, same_iff]
  tauto

private theorem check_iff {q s : Bits} {rs : List Bits}
    (hs : bitDecode (residues q) = some s) (hr : undelimitBlocks (indices q) = some rs) :
    check q = true ↔ 0 ∈ rs.map decodeNat ∧ ∀ i ∈ rs.map decodeNat,
      ((i + 1 < s.length ∨ i + 1 < bound q) → i + 1 ∈ rs.map decodeNat) ∧
      (i < bound q → contactOK (residues q) (positions q) (entry (links q) i) = true) ∧
      ∀ j ∈ rs.map decodeNat, pairOK q i j = true := by
  have h (i : ℕ) : hasIndex (indices q) i = true ↔ i ∈ rs.map decodeNat := by
    simp only [hasIndex, anyF, hr, List.any_eq_true, decode_encodeNat, decide_eq_true_eq,
      List.mem_map]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  simp only [check, allF, hr, Bool.and_eq_true, h, List.all_eq_true, rowOK,
    firstFrame_delimit, afterFrame_delimit, List.forall_mem_map, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, range_eq hs, decide_eq_true_eq]
  apply and_congr_right
  intro _
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  tauto

private theorem sound {q s : Bits} (hs : bitDecode (residues q) = some s) (hv : check q = true) :
    HPFoldingFeasible 2 (s, bound q) := by
  classical
  cases hr : undelimitBlocks (indices q) with
  | none => simp [check, allF, hr] at hv
  | some rs =>
    obtain ⟨hz, h⟩ := (check_iff hs hr).mp hv
    have mem (i : ℕ) (hi : i < s.length ∨ i < bound q) : i ∈ rs.map decodeNat := by
      induction i with
      | zero => exact hz
      | succ i ih => exact (h i (ih (by omega))).1 hi
    have hw (i j : Fin s.length) := (step_iff _ _ _).mp
      (((pair_iff hs i j).mp ((h i (mem i (.inl i.isLt))).2.2 j (mem j (.inl j.isLt)))).1
        i.isLt j.isLt)
    refine ⟨walk s (positions q), ⟨?_, ?_⟩, ?_⟩
    · exact fun i j hij => Fin.ext ((hw i j).1 (site_inj.mp hij))
    · exact fun i j hij => (hw i j).2 hij.symm
    · have he (i : Fin (bound q)) := (contact_iff hs _ _).mp
        ((h i (mem i (.inr i.isLt))).2.1 i.isLt)
      choose e heq using he
      have hinj : Function.Injective e := by
        intro i j hij
        apply Fin.ext
        apply ((pair_iff hs i j).mp ((h i (mem i (.inr i.isLt))).2.2 j
          (mem j (.inr j.isLt)))).2 i.isLt j.isLt
        rw [← heq i, ← heq j, hij]
      simpa using Fintype.card_le_of_injective e hinj

/-! ### Constructing small certificates -/

-- Translation preserves the whole contact set. For the empty string the origin is immaterial.
private theorem bounded {s : Bits} {f : Fin s.length → Site 2} (hf : IsFolding 2 s f) :
    ∃ p : Fin s.length → Pair, (∀ i, (p i).1 ≤ 2 * s.length ∧ (p i).2 ≤ 2 * s.length) ∧
      IsFolding 2 s (site ∘ p) ∧ contacts 2 s (site ∘ p) = contacts 2 s f := by
  classical
  let o : Site 2 := if h : 0 < s.length then f ⟨0, h⟩ else 0
  have dist (i : Fin s.length) (j : Fin 2) : (f i j - o j).natAbs ≤ i.val := by
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => simp [o, hi]
    | succ i ih =>
      have h := ih (by omega)
      have ha := hf.2 ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
      rw [hypercubicLattice_adj, Fin.sum_univ_two] at ha
      fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at * <;> omega
  let u (i : Fin s.length) (j : Fin 2) := (f i j - o j + s.length).toNat
  let p (i : Fin s.length) : Pair := (u i 0, u i 1)
  have he (i : Fin s.length) (j : Fin 2) : site (p i) j = f i j - o j + s.length := by
    have h := dist i j
    fin_cases j <;> simp [site, p, u] at h ⊢ <;> omega
  have ha (i j : Fin s.length) : (hypercubicLattice 2).Adj (site (p i)) (site (p j)) ↔
      (hypercubicLattice 2).Adj (f i) (f j) := by
    simp only [hypercubicLattice_adj, he, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
  refine ⟨p, ?_, ⟨?_, fun i j h => (ha i j).mpr (hf.2 i j h)⟩, ?_⟩
  · intro i
    have h₀ := dist i 0
    have h₁ := dist i 1
    dsimp only [p, u]
    omega
  · intro i j hij
    apply hf.1
    funext k
    have h := congrFun hij k
    simp only [Function.comp_apply, he] at h
    omega
  · ext e
    simp only [contacts, Finset.mem_filter, Function.comp_apply, ha]

private theorem entry_table {n : ℕ} (p : Fin n → Pair) (i : Fin n) :
    entry (bitEncode (List.ofFn p)) i.val = p i := by
  have h : bitDecode (lookup (bitEncode (List.ofFn p)) i.val) = some (p i) := by
    simpa [lookup] using frameAt_decode (bitDecode_bitEncode (List.ofFn p))
      (j := encodeNat i.val) (by simp)
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private def certificate {n k : ℕ} (p : Fin n → Pair) (e : Fin k → Pair) : Certificate :=
  (List.range (n + k + 1), List.ofFn p, List.ofFn e)

private theorem complete {s : Bits} {k : ℕ}
    {p : Fin s.length → Pair} (hp : IsFolding 2 s (site ∘ p))
    (e : Fin k ↪ ↥(contacts 2 s (site ∘ p))) :
    check (bitEncode ((s, k), certificate p fun i => endpoints (e i).val)) = true := by
  classical
  let b (i : Fin k) := endpoints (e i).val
  let q := bitEncode ((s, k), certificate p b)
  have hs' : bitDecode (residues q) = some s := by simp [residues, q, PolyRaw.encode_pair]
  have hk' : bound q = k := by simp [q, bound, PolyRaw.encode_pair]
  have ha : positions q = bitEncode (List.ofFn p) := by
    simp [positions, q, certificate, PolyRaw.encode_pair]
  have hb : links q = bitEncode (List.ofFn b) := by
    simp [links, q, certificate, PolyRaw.encode_pair]
  have hr : undelimitBlocks (indices q) = some ((List.range (s.length + k + 1)).map bitEncode) := by
    simp only [q, indices, certificate, PolyRaw.encode_pair, afterFrame_delimit,
      firstFrame_delimit, PolyRaw.encode_list, undelimitBlocks_flatten_delimit]
  have hw : walk s (positions q) = site ∘ p := by
    funext i
    simp only [walk, ha, entry_table, Function.comp_apply]
  rw [check_iff hs' hr]
  simp only [List.map_map, show decodeNat ∘ bitEncode (α := ℕ) = id from funext decode_encodeNat,
    List.map_id, List.mem_range]
  refine ⟨by omega, fun i _ => ⟨?_, ?_, fun j _ => ?_⟩⟩
  · omega
  · intro hi
    let u : Fin k := ⟨i, by omega⟩
    rw [contact_iff hs', hw, hb, entry_table b u]
    exact ⟨e u, rfl⟩
  · rw [pair_iff hs', ha, hb, hk']
    constructor
    · intro hi hj
      let u : Fin s.length := ⟨i, hi⟩
      let v : Fin s.length := ⟨j, hj⟩
      rw [step_iff, entry_table p u, entry_table p v]
      exact ⟨fun h => congrArg Fin.val (hp.1 (congrArg site h)), fun h => hp.2 u v h.symm⟩
    · intro hi hj
      let u : Fin k := ⟨i, hi⟩
      let v : Fin k := ⟨j, hj⟩
      rw [entry_table b u, entry_table b v]
      intro h
      have huv : u = v := e.injective (Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h))
        (Fin.ext (congrArg Prod.snd h))))
      exact congrArg Fin.val huv

/-! ### Length of the three framed lists -/

private theorem table_length {n l : ℕ} (p : Fin n → Pair) (hn : n ≤ l)
    (hp : ∀ i, (p i).1 ≤ l ∧ (p i).2 ≤ l) : (bitEncode (List.ofFn p)).length ≤ l * (6 * l + 3) := by
  have h : ∀ x ∈ List.ofFn p, (bitEncode x).length ≤ 3 * l + 1 := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := (size_le_self _).trans (hp i).1
    have := (size_le_self _).trans (hp i).2
    omega
  exact (length_bitEncode_list_le h).trans (Nat.mul_le_mul (by simpa using hn) (by omega))

private theorem certificate_length {n k m : ℕ} (hn : n ≤ m) (hk : k ≤ n * n)
    {p : Fin n → Pair} (hp : ∀ i, (p i).1 ≤ 2 * n ∧ (p i).2 ≤ 2 * n)
    (e : Fin k → Fin n × Fin n) :
    (bitEncode (certificate p (fun i => endpoints (e i)))).length ≤ 40 * ((m + 1) ^ 2) ^ 2 := by
  let l := (m + 1) ^ 2
  have hl : n + k + 1 ≤ l := by dsimp [l]; nlinarith
  have hd : 2 * n ≤ l := by dsimp [l]; nlinarith
  have hr := bounded_nat_list_encode_length_le (List.range (n + k + 1)) l (by simpa using hl)
    (fun _ hi => (List.mem_range.mp hi).trans_le hl)
  have ha := table_length p (show n ≤ l by omega) fun i =>
    ⟨(hp i).1.trans hd, (hp i).2.trans hd⟩
  have hb := table_length (fun i => endpoints (e i)) (show k ≤ l by omega) fun i =>
    ⟨(e i).1.isLt.le.trans (by omega), (e i).2.isLt.le.trans (by omega)⟩
  simp only [certificate, length_bitEncode_prod]
  change _ ≤ 40 * l ^ 2
  nlinarith [show 1 ≤ l by omega]

/-- **PROTEIN FOLDING IN THE 2D HP MODEL belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hpFolding2D_mem_NP :
    hpFoldingDec 2 ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨canon, hcanon, he⟩ := Decodable.canon (α := HPFoldingInstance × Certificate)
  refine DecodedInputTests.mem_NP_of_checks (good := HPFoldingFeasible 2)
    (check := fun i c => check (bitEncode (i, c)) = true)
    (fun _ h => h.comp (Decodable.isSome (α := HPFoldingInstance)))
    (fun _ h => h.comp (Decodable.isSome (α := Certificate)))
    (Polynomial.C 40 * ((Polynomial.X + 1) ^ 2) ^ 2) (fun x => ?_)
    ⟨_, hcanon.comp polyCheck, fun h => by rw [Function.comp_apply, he _ _ h]⟩ ?_ ?_
  · cases hx : bitDecode (α := HPFoldingInstance) x <;> simp [hpFoldingDec, hx]
  · rintro ⟨s, k⟩ c h
    have hs : bitDecode (residues (bitEncode ((s, k), c))) = some s := by
      simp [residues, PolyRaw.encode_pair]
    simpa [bound, PolyRaw.encode_pair, PolyRaw.encode_nat] using sound hs h
  · rintro x ⟨s, k⟩ hx ⟨f, hf, hk⟩
    obtain ⟨p, hp, hfold, hc⟩ := bounded hf
    have hcard : k ≤ (contacts 2 s (site ∘ p)).card := hc.symm ▸ hk
    have hk' : k ≤ s.length * s.length := by
      simpa using hcard.trans (Finset.card_le_univ _)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k)
      (β := ↥(contacts 2 s (site ∘ p))) (by simpa using hcard)
    refine ⟨_, complete hfold e, ?_⟩
    simpa using certificate_length (decoded_fst_list_length_le hx) hk' hp (fun i => (e i).val)

end MetaMathlibExt.Complexity.NPComplete.HPFolding
