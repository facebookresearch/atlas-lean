/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.HPFoldingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Protein folding in the square lattice belongs to NP

The certificate supplies two tables of pairs of naturals: the coordinates of the residues
and the endpoints of `K` distinct contacts. Translation makes the coordinates nonnegative
and at most twice the string length. We also supply a list of indices to loop over. Checking
that it contains zero and is closed under successor up to both table bounds ensures that
no required index escapes the checks, without ever looping up to an arbitrary binary `K`.

All lookups use the total frame operations, even on malformed certificates. The verifier
interprets their output as coordinates or indices, so only the input needs a decoding check.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory StatMech.Lattice
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Pair := ℕ × ℕ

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

-- Keep the canonical binary representation at the boundary of each numeric operation.
private def Number (u : Bits → ℕ) : Prop := IsPolyTime fun x => encodeNat (u x)

private theorem numberDecode {u : Bits → Bits} (h : IsPolyTime u) :
    Number fun x => decodeNat (u x) := by
  simpa only [Number, Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    using h.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

open Cslib.Complexity.Karp.SSVerify in
private theorem Number.succ {u : Bits → ℕ} (h : Number u) : Number fun x => u x + 1 := by
  let step := fun c b : Bool => (b && c, [b ^^ c])
  let finish := fun c : Bool => if c then [true] else []
  have hs (c : Bool) (b : Bits) : scan step finish c b = incB c b := by
    induction b generalizing c with
    | nil => rfl
    | cons _ _ ih => rw [scan, incB, ih]; rfl
  unfold Number at *
  simpa only [Function.comp_def, hs, incB_encodeNat, Bool.toNat_true] using
    h.comp (polyScan step finish true)

private theorem Number.eq {u v : Bits → ℕ} (hu : Number u) (hv : Number v) :
    IsPolyTime fun x => decide (u x = v x) := by
  unfold Number at *
  simpa only [decode_encodeNat] using polyNatEq hu hv

private theorem Number.lt {u v : Bits → ℕ} (hu : Number u) (hv : Number v) :
    IsPolyTime fun x => decide (u x < v x) := by
  unfold Number at *
  simpa only [decode_encodeNat] using polyNatLt hu hv

private def PairTime (p : Bits → Pair) : Prop :=
  Number (fun x => (p x).1) ∧ Number (fun x => (p x).2)

private theorem polyEntry {a : Bits → Bits} {i : Bits → ℕ} (ha : IsPolyTime a) (hi : Number i) :
    PairTime fun x => entry (a x) (i x) := by
  have h : IsPolyTime fun x => lookup (a x) (i x) := polyFrameAt hi ha
  exact ⟨numberDecode (h.comp polyFirstFrame), numberDecode (h.comp polyAfterFrame)⟩

private theorem polySame {p q : Bits → Pair} (hp : PairTime p) (hq : PairTime q) :
    IsPolyTime fun x => same (p x) (q x) :=
  combine Bool.and (hp.1.eq hq.1) (hp.2.eq hq.2)

private theorem polyGap {u v : Bits → ℕ} (hu : Number u) (hv : Number v) :
    IsPolyTime fun x => unitGap (u x) (v x) :=
  combine Bool.or (hu.succ.eq hv) (hv.succ.eq hu)

private theorem polyNeighbours {p q : Bits → Pair} (hp : PairTime p) (hq : PairTime q) :
    IsPolyTime fun x => neighbours (p x) (q x) :=
  combine Bool.or (combine Bool.and (polyGap hp.1 hq.1) (hp.2.eq hq.2))
    (combine Bool.and (hp.1.eq hq.1) (polyGap hp.2 hq.2))

private theorem polyContact {s a : Bits → Bits} {p : Bits → Pair}
    (hs : IsPolyTime s) (ha : IsPolyTime a) (hp : PairTime p) :
    IsPolyTime fun x => contactOK (s x) (a x) (p x) := by
  have hr := combine Bool.and (polyFrameLt hp.1 hs) (polyFrameLt hp.2 hs)
  have hl := combine Bool.and hr (hp.1.succ.lt hp.2)
  have hh := combine Bool.and (combine Bool.and hl (polyHead (polyFrameAt hp.1 hs)))
    (polyHead (polyFrameAt hp.2 hs))
  exact combine Bool.and hh (polyNeighbours (polyEntry ha hp.1) (polyEntry ha hp.2))

private theorem polyPairOK {q : Bits → Bits} {i j : Bits → ℕ} (hq : IsPolyTime q)
    (hi : Number i) (hj : Number j) : IsPolyTime fun x => pairOK (q x) (i x) (j x) := by
  have hs := (hq.comp polyFirstFrame).comp polyFirstFrame
  have hk := numberDecode ((hq.comp polyFirstFrame).comp polyAfterFrame)
  have hw := (hq.comp polyAfterFrame).comp polyAfterFrame
  have ha := hw.comp polyFirstFrame
  have hb := hw.comp polyAfterFrame
  have hai := polyEntry ha hi
  have haj := polyEntry ha hj
  have hstep := combine Bool.and (combine Bool.or (hi.eq hj) (polyNotB (polySame hai haj)))
    (combine Bool.or (polyNotB (hi.succ.eq hj)) (polyNeighbours hai haj))
  have hr := combine Bool.and (polyFrameLt hi hs) (polyFrameLt hj hs)
  have hl := combine Bool.and (hi.lt hk) (hj.lt hk)
  exact combine Bool.and (combine Bool.or (polyNotB hr) hstep)
    (combine Bool.or (combine Bool.or (polyNotB hl) (hi.eq hj))
      (polyNotB (polySame (polyEntry hb hi) (polyEntry hb hj))))

private theorem polyHasIndex {a : Bits → Bits} {i : Bits → ℕ} (ha : IsPolyTime a)
    (hi : Number i) : IsPolyTime fun x => hasIndex (a x) (i x) :=
  polyAnyF (P := fun u v => decide (decodeNat u = decodeNat v))
    (polyNatEq polyFirstFrame polyAfterFrame) hi ha

private theorem polyRowOK : IsPolyTime fun x => rowOK (firstFrame x) (afterFrame x) := by
  have hf := polyFirstFrame
  have ht := polyAfterFrame
  have hs := (hf.comp hf).comp hf
  have hk := numberDecode ((hf.comp hf).comp ht)
  have hr := (hf.comp ht).comp hf
  have hw := (hf.comp ht).comp ht
  have hi := numberDecode ht
  have hsucc := combine Bool.or (polyNotB (combine Bool.or (polyFrameLt hi.succ hs)
    (hi.succ.lt hk))) (polyHasIndex hr hi.succ)
  have hcontact := combine Bool.or (polyNotB (hi.lt hk))
    (polyContact hs (hw.comp hf) (polyEntry (hw.comp ht) hi))
  exact combine Bool.and (combine Bool.and hsucc hcontact)
    (polyAllF (P := fun c t => pairOK (firstFrame c) (decodeNat (afterFrame c)) (decodeNat t))
      (polyPairOK (hf.comp hf) (numberDecode (hf.comp ht)) hi) (polyPack hf ht) hr)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hq := polyPack hx hw
  have hr := (hq.comp polyAfterFrame).comp polyFirstFrame
  have hz : Number (fun _ => 0) := polyConst (encodeNat 0)
  have hd : PolyDecodable HPFoldingInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_nat
  have hv := combine Bool.and (hd _ hx)
    (combine Bool.and (polyHasIndex hr hz) (polyAllF (P := rowOK) polyRowOK hq hr))
  refine polyFromRaw hv fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, check, indices]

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

private def frames (xs : List Bits) : Bits := (xs.map delimit).flatten

private def table {n : ℕ} (p : Fin n → Pair) : Bits :=
  frames (List.ofFn fun i => delimit (encodeNat (p i).1) ++ encodeNat (p i).2)

private theorem entry_table {n : ℕ} (p : Fin n → Pair) (i : Fin n) :
    entry (table p) i.val = p i := by
  simp only [entry, lookup, frameAt, table, frames, undelimitBlocks_flatten_delimit,
    decode_encodeNat]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, firstFrame_delimit,
    afterFrame_delimit, decode_encodeNat, decode_encodeNat]

private def ranks (n k : ℕ) := (List.range (n + k + 1)).map encodeNat

private def certificate {n k : ℕ} (p : Fin n → Pair) (e : Fin k → Pair) : Bits :=
  delimit (frames (ranks n k)) ++ (delimit (table p) ++ table e)

private theorem complete {x s : Bits} {k : ℕ} (hx : bitDecode x = some (s, k))
    {p : Fin s.length → Pair} (hp : IsFolding 2 s (site ∘ p))
    (e : Fin k ↪ ↥(contacts 2 s (site ∘ p))) :
    verify (x, certificate p fun i => endpoints (e i).val) = true := by
  classical
  let b (i : Fin k) := endpoints (e i).val
  let q := delimit x ++ certificate p b
  obtain ⟨hs, hk⟩ := decode_pair_fields hx
  have hs' : bitDecode (residues q) = some s := by simpa [residues, q] using hs
  have hk' : bound q = k := by
    simp only [q, bound, firstFrame_delimit]
    exact Option.some.inj hk
  have ha : positions q = table p := by simp [positions, q, certificate]
  have hb : links q = table b := by simp [links, q, certificate]
  have hr : undelimitBlocks (indices q) = some (ranks s.length k) := by
    simp [q, indices, certificate, frames, undelimitBlocks_flatten_delimit]
  have hw : walk s (positions q) = site ∘ p := by
    funext i
    simp only [walk, ha, entry_table, Function.comp_apply]
  have hm (i : ℕ) (hi : i < s.length + k + 1) : i ∈ (ranks s.length k).map decodeNat := by
    exact List.mem_map.mpr ⟨encodeNat i, List.mem_map_of_mem (List.mem_range.mpr hi),
      decode_encodeNat _⟩
  rw [verify, hx, Bool.and_eq_true]
  refine ⟨rfl, (check_iff hs' hr).mpr ⟨hm 0 (by omega), fun i _ => ⟨?_, ?_, fun j _ => ?_⟩⟩⟩
  · intro hi
    exact hm _ (by omega)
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

private theorem frames_length {xs : List Bits} {m l : ℕ} (hl : xs.length ≤ l)
    (hm : ∀ x ∈ xs, x.length ≤ m) : (frames xs).length ≤ l * (2 * m + 1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right (2 * m + 1) hl)
  clear hl
  induction xs with
  | nil => simp [frames]
  | cons x xs ih =>
    have hx := hm x (by simp)
    have ht := ih (fun y hy => hm y (by simp [hy]))
    change (delimit x ++ frames xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul xs.length]
    omega

private theorem binary_length {n l : ℕ} (h : n ≤ l) : (encodeNat n).length ≤ l := by
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
  exact lt_of_le_of_lt h Nat.lt_two_pow_self

private theorem table_length {n l : ℕ} (p : Fin n → Pair) (hn : n ≤ l)
    (hp : ∀ i, (p i).1 ≤ l ∧ (p i).2 ≤ l) : (table p).length ≤ l * (6 * l + 3) := by
  rw [show 6 * l + 3 = 2 * (3 * l + 1) + 1 by omega]
  apply frames_length (by simpa using hn)
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  rw [List.length_append, length_delimit]
  have h₁ := binary_length (hp i).1
  have h₂ := binary_length (hp i).2
  omega

private theorem certificate_length {n k m : ℕ} (hn : n ≤ m) (hk : k ≤ n * n)
    {p : Fin n → Pair} (hp : ∀ i, (p i).1 ≤ 2 * n ∧ (p i).2 ≤ 2 * n)
    (e : Fin k → Fin n × Fin n) :
    (certificate p (fun i => endpoints (e i))).length ≤ 40 * ((m + 1) ^ 2) ^ 2 := by
  let l := (m + 1) ^ 2
  have hl : n + k + 1 ≤ l := by dsimp [l]; nlinarith
  have hd : 2 * n ≤ l := by dsimp [l]; nlinarith
  have hr : (frames (ranks n k)).length ≤ l * (2 * l + 1) := by
    apply frames_length (by simpa [ranks] using hl)
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact binary_length ((List.mem_range.mp hi).le.trans hl)
  have ha := table_length p (show n ≤ l by omega) fun i =>
    ⟨(hp i).1.trans hd, (hp i).2.trans hd⟩
  have hb := table_length (fun i => endpoints (e i)) (show k ≤ l by omega) fun i =>
    ⟨(e i).1.isLt.le.trans (by omega), (e i).2.isLt.le.trans (by omega)⟩
  simp only [certificate, List.length_append, length_delimit]
  change _ ≤ 40 * l ^ 2
  nlinarith [show 1 ≤ l by omega]

/-- **PROTEIN FOLDING IN THE 2D HP MODEL belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hpFolding2D_mem_NP :
    hpFoldingDec 2 ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * ((Polynomial.X + 1) ^ 2) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HPFoldingInstance) x with
  | none => simp [hpFoldingDec, verify, hx]
  | some i =>
    obtain ⟨s, k⟩ := i
    simp only [hpFoldingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨f, hf, hk⟩
      obtain ⟨p, hp, hfold, hc⟩ := bounded hf
      have hcard : k ≤ (contacts 2 s (site ∘ p)).card := hc.symm ▸ hk
      have hk' : k ≤ s.length * s.length := by
        simpa using hcard.trans (Finset.card_le_univ _)
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k)
        (β := ↥(contacts 2 s (site ∘ p))) (by simpa using hcard)
      refine ⟨_, ?_, complete hx hfold e⟩
      simpa using certificate_length (decoded_fst_list_length_le hx) hk' hp (fun i => (e i).val)
    · rintro ⟨w, -, hv⟩
      obtain ⟨hs, hk⟩ := decode_pair_fields hx
      let q := delimit x ++ w
      have hs' : bitDecode (residues q) = some s := by simpa [q, residues] using hs
      have hk' : bound q = k := by
        simp only [q, bound, firstFrame_delimit]
        exact Option.some.inj hk
      rw [← hk']
      exact sound hs' (Bool.and_eq_true _ _ |>.mp hv).2

end MetaMathlibExt.Complexity.NPComplete.HPFolding
