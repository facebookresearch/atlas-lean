/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EnvyFreeAllocationDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Computability.BinaryNatEncoding

/-!
# ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS belongs to NP

The certificate lists one owner index per good. The verifier checks that each utility row and
the owner list have the declared number of entries, and that every owner is a player. For each
pair of players `p, q` it sums the entries of row `p` for goods assigned to `q` and checks that
the result is at most the value `p` assigns to its own bundle. The sums range over positions in
the owner list, not over the binary number of goods, so even on malformed inputs the loops run
over explicit lists.

For a well-formed instance with an envy-free allocation, listing the owners from that allocation
gives an accepted certificate of encoded length at most `N * (2 * N + 1)`, where `N` is the
length of the canonical instance encoding. The shared theorem `mem_NP_of_polyRaw` handles
decoding and transfers this bound to a polynomial in the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EnvyFreeAllocation

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyIte)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyLengthLe)
open Computability (encodeNat)
open Cslib.Complexity.Karp (encodeSS)

/-! ### Polynomial-time maps on raw bit strings -/

-- The identity map is polynomial-time.
public theorem polyId : IsPolyTime (fun x : List Bool => x) :=
  Cslib.Complexity.PolynomialEncoding.polyId

-- The bit-string encoding of an appended bit string.
public theorem bitEncode_bits_append (x y : List Bool) :
    bitEncode (x ++ y) = bitEncode x ++ bitEncode y :=
  PolyRaw.encode_append x y

-- Framing the first part of a pair of bit strings and appending the second is polynomial-time.
public theorem polyToRaw : IsPolyTime (fun q : List Bool × List Bool => delimit q.1 ++ q.2) :=
  (PolyRaw.append (PolyRaw.fst.comp (PolyRaw.of_bits polyDelimit)) PolyRaw.snd).isPolyTime

-- The conjunction of two polynomial-time tests is polynomial-time.
public theorem polyAnd {p q : List Bool → Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun s => p s && q s) :=
  IsPolyTime.combine Bool.and hp hq

-- A scan that emits nothing before its end computes a left fold.
public theorem scan_silent {Q : Type} (step : Q → Bool → Q) (fin : Q → List Bool) :
    ∀ (q : Q) (s : List Bool), scan (fun q b => (step q b, [])) fin q s = fin (s.foldl step q)
  | _, [] => rfl
  | q, b :: s => by simp [scan, scan_silent step fin (step q b) s]

-- A Boolean left fold with finitely many states is polynomial-time.
public theorem polyFold {Q : Type} [Finite Q] (step : Q → Bool → Q) (q₀ : Q) (out : Q → Bool) :
    IsPolyTime (fun s : List Bool => out (s.foldl step q₀)) := by
  apply polyDecode
  have h : scan (fun q b => (step q b, [])) (fun q => [out q]) q₀ =
      fun s => bitEncode (out (s.foldl step q₀)) := funext (scan_silent step _ q₀)
  exact h ▸ polyScan _ _ _

/-! ### Guarded steps -/

-- Apply `f` when `go` holds and `f` lengthens its input by at most two bits; otherwise keep the
-- input. Every guarded step meets the length condition of `IsPolyTime.iterate`.
public def guard (go : List Bool → Bool) (f : List Bool → List Bool) (s : List Bool) :
    List Bool :=
  if go s && decide ((f s).length ≤ (s ++ [false, false]).length) then f s else s

-- A guarded step of polynomial-time maps is polynomial-time.
public theorem polyGuard {go : List Bool → Bool} {f : List Bool → List Bool}
    (hgo : IsPolyTime go) (hf : IsPolyTime f) : IsPolyTime (guard go f) :=
  polyIte (polyAnd hgo ((polyPair (polyAppend polyId (polyConst [false, false])) hf).comp
    polyLengthLe)) hf polyId

-- A guarded step lengthens its input by at most two bits.
public theorem length_guard (go : List Bool → Bool) (f : List Bool → List Bool)
    (s : List Bool) : (guard go f s).length ≤ s.length + 2 := by
  unfold guard
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append] at h
    simpa using h.2
  · omega

-- A guarded step whose test holds and whose map is short applies the map.
public theorem guard_of {go : List Bool → Bool} {f : List Bool → List Bool} {s : List Bool}
    (hgo : go s = true) (hf : (f s).length ≤ s.length + 2) : guard go f s = f s := by
  simp [guard, hgo, hf]

-- A guarded step whose test fails keeps its input.
public theorem guard_not {go : List Bool → Bool} {f : List Bool → List Bool} {s : List Bool}
    (hgo : go s = false) : guard go f s = s := by
  simp [guard, hgo]

/-! ### Frames and fields -/

-- The raw frames of a list of payloads.
public def frames (ps : List (List Bool)) : List Bool := (ps.map delimit).flatten

-- No payloads give no frames.
@[simp] public theorem frames_nil : frames [] = [] := by
  simp [frames]

-- The frames of a payload followed by more payloads.
@[simp] public theorem frames_cons (p : List Bool) (ps : List (List Bool)) :
    frames (p :: ps) = delimit p ++ frames ps := by
  simp [frames]

-- Unfolding `frames`.
public theorem frames_eq (ps : List (List Bool)) : frames ps = (ps.map delimit).flatten := by
  simp [frames]

-- A layout of framed fields followed by a raw last field.
public def lay : List (List Bool) → List Bool → List Bool
  | [], t => t
  | f :: fs, t => delimit f ++ lay fs t

-- Unfolding `lay` on no framed fields.
public theorem lay_nil (t : List Bool) : lay [] t = t := by
  simp [lay]

-- Unfolding `lay` on a first framed field.
public theorem lay_cons (f : List Bool) (fs : List (List Bool)) (t : List Bool) :
    lay (f :: fs) t = delimit f ++ lay fs t := by
  simp [lay]

-- `cut` is the field scan `field` of `PolynomialEncoding.StreamScan` with its definition in reach:
-- we also record its value on the empty string and a length bound on any string.
public def splitStep (left right : Bool) : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, if right then [b] else [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, if left then [b] else [])

-- The payload of the first frame (`left`), the suffix after it (`right`), or both.
public def cut (left right : Bool) : List Bool → List Bool :=
  scan (splitStep left right) (fun _ => []) (some false)

-- The first-frame splitter is polynomial-time.
public theorem polyCut (left right : Bool) : IsPolyTime (cut left right) := polyScan _ _ _

-- The first-frame splitter on a framed payload followed by a suffix.
public theorem cut_delimit (left right : Bool) (p r : List Bool) :
    cut left right (delimit p ++ r) = (if left then p else []) ++ (if right then r else []) := by
  have tail : scan (splitStep left right) (fun _ => []) none r = if right then r else [] := by
    induction r with
    | nil => cases right <;> rfl
    | cons b r ih => cases right <;> simp_all [scan, splitStep]
  induction p with
  | nil => simpa [cut, delimit, scan, splitStep] using tail
  | cons b p ih =>
    cases left <;> simp_all [cut, delimit, scan, splitStep]

-- The first-frame splitter on the empty string.
public theorem cut_nil (left right : Bool) : cut left right [] = [] := by
  simp [cut, scan]

-- The payload of the first frame.
public theorem cut_fst (p r : List Bool) : cut true false (delimit p ++ r) = p := by
  simp [cut_delimit]

-- The suffix after the first frame.
public theorem cut_snd (p r : List Bool) : cut false true (delimit p ++ r) = r := by
  simp [cut_delimit]

-- The first-frame splitter never lengthens its input.
public theorem length_cut_le (left right : Bool) (s : List Bool) :
    (cut left right s).length ≤ s.length := by
  have h : ∀ (q : Option Bool) (s : List Bool),
      (scan (splitStep left right) (fun _ => []) q s).length ≤ s.length := by
    intro q s
    induction s generalizing q with
    | nil => simp [scan]
    | cons b s ih =>
      have := ih (splitStep left right q b).1
      have hb : (splitStep left right q b).2.length ≤ 1 := by
        rcases q with _ | _ | _ <;> cases left <;> cases right <;> simp [splitStep]
      simp only [scan, List.length_append, List.length_cons]
      omega
  exact h _ s

-- The suffix of a raw string after its first `k` frames.
public def suf : ℕ → List Bool → List Bool
  | 0, s => s
  | k + 1, s => suf k (cut false true s)

-- The payload of the frame after the first `k` frames.
public def fld (k : ℕ) (s : List Bool) : List Bool := cut true false (suf k s)

-- Unfolding `suf` at zero frames.
public theorem suf_zero (s : List Bool) : suf 0 s = s := by
  simp [suf]

-- Unfolding `suf` at one more frame.
public theorem suf_succ (k : ℕ) (s : List Bool) : suf (k + 1) s = suf k (cut false true s) := by
  simp [suf]

-- Unfolding `fld`.
public theorem fld_eq (k : ℕ) (s : List Bool) : fld k s = cut true false (suf k s) := by
  simp [fld]

-- The suffix after the first `k` frames is polynomial-time.
public theorem polySuf (k : ℕ) : IsPolyTime (suf k) := by
  induction k with
  | zero => exact polyId
  | succ k ih => exact (polyCut false true).comp ih

-- The payload of the frame after the first `k` frames is polynomial-time.
public theorem polyFld (k : ℕ) : IsPolyTime (fld k) :=
  (polySuf k).comp (polyCut true false)

-- The frames of payloads of at most `B` bits.
public theorem length_frames_le (ps : List (List Bool)) (B : ℕ)
    (h : ∀ p ∈ ps, p.length ≤ B) : (frames ps).length ≤ ps.length * (2 * B + 1) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have := ih fun q hq => h q (by simp [hq])
    simp only [frames_cons, List.length_append, length_delimit, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

private theorem bitEncode_natList (as : List ℕ) :
    bitEncode as = as.flatMap fun a => delimit (encodeNat a) := by
  change ((as.map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

-- The SUBSET-SUM encoding as a framed target followed by the encoded numbers.
public theorem encodeSS_eq (as : List ℕ) (t : ℕ) :
    encodeSS as t = delimit (encodeNat t) ++ bitEncode as := by
  rw [bitEncode_natList]
  rfl

/-! ### Layouts with four framed fields -/

-- A layout of four framed fields and a last field is polynomial-time.
public theorem polyLay4 {a b c d t : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) (ht : IsPolyTime t) :
    IsPolyTime (fun s => lay [a s, b s, c s, d s] (t s)) :=
  polyAppend (ha.comp polyDelimit) <| polyAppend (hb.comp polyDelimit) <|
    polyAppend (hc.comp polyDelimit) <| polyAppend (hd.comp polyDelimit) ht

-- The fields of a layout of four framed fields and a last field.
public theorem lay4 (a b c d t : List Bool) :
    fld 0 (lay [a, b, c, d] t) = a ∧ fld 1 (lay [a, b, c, d] t) = b ∧
      fld 2 (lay [a, b, c, d] t) = c ∧ fld 3 (lay [a, b, c, d] t) = d ∧
      suf 4 (lay [a, b, c, d] t) = t := by
  simp [fld, suf, lay, cut_fst, cut_snd]

-- The length of a layout of four framed fields and a last field.
public theorem length_lay4 (a b c d t : List Bool) :
    (lay [a, b, c, d] t).length =
      2 * a.length + 2 * b.length + 2 * c.length + 2 * d.length + 4 + t.length := by
  simp only [lay, List.length_append, length_delimit]
  omega

/-! ### Decoding -/

-- Decoding a pair: split off the first frame, then decode both parts.
public theorem decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x : List Bool) :
    bitDecode (α := α × β) x = (match undelimit x with
      | none => none
      | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none) := rfl

-- Decoding a framed first part followed by a second part.
public theorem decode_pair_delimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (ha : bitDecode p = some a) (hb : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  rw [decode_pair, undelimit_delimit]
  simp [ha, hb]

-- Every successful list decoding comes from a list of frames.
public theorem decode_list_some {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ ps : List (List Bool), x = frames ps ∧
      List.Forall₂ (fun p a => bitDecode (α := α) p = some a) ps as := by
  obtain ⟨ps, hps, hs⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps,
    List.mapM_eq_some_iff_forall₂.mp hs⟩

-- The suffix of a list of frames after its first `p` frames.
public theorem suf_frames : ∀ (p : ℕ) (bs : List (List Bool)),
    suf p (frames bs) = frames (bs.drop p)
  | 0, _ => rfl
  | p + 1, [] => by simpa [suf, cut_nil] using suf_frames p []
  | p + 1, b :: bs => by simp [suf, cut_snd, suf_frames p bs]

-- A payload is no longer than the frames of a list that contains it.
public theorem length_le_frames {r : List Bool} {rs : List (List Bool)} (h : r ∈ rs) :
    r.length ≤ (frames rs).length := by
  induction rs with
  | nil => simp at h
  | cons r' rs ih =>
    rw [frames_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

/-! ### Checking a list of owners -/

open Cslib.Complexity.PolynomialEncoding

/-- Sum the utilities in row `p` at positions in the owner list marked `q`, using zero for
missing utilities. -/
private def value (i : EnvyFreeAllocationInstance) (owners : List ℕ) (p q : ℕ) : ℕ :=
  ((List.range owners.length).map fun g =>
    if owners.getD g 0 = q then (i.2.getD p []).getD g 0 else 0).sum

/-- Check that each utility row and the owner list have one entry per good, that every owner
is a player, and that no player values another player's bundle more than their own. -/
private def check (i : EnvyFreeAllocationInstance) (owners : List ℕ) : Bool :=
  i.2.all (fun row => decide (row.length = i.1)) && decide (owners.length = i.1) &&
    owners.all (fun p => decide (p < i.2.length)) &&
    (List.range i.2.length).all fun p =>
      (List.range i.2.length).all fun q => decide (value i owners p q ≤ value i owners p p)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck :
    PolyRaw (fun z : EnvyFreeAllocationInstance × List ℕ => check z.1 z.2) := by
  unfold check value
  fun_prop

private theorem check_iff (i : EnvyFreeAllocationInstance) (owners : List ℕ) :
    check i owners = true ↔ WellFormed i ∧ owners.length = i.1 ∧
      (∀ p ∈ owners, p < i.2.length) ∧
      ∀ p q : Fin i.2.length, value i owners p q ≤ value i owners p p := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    WellFormed, Fin.forall_iff, and_assoc]

private theorem value_eq {i : EnvyFreeAllocationInstance} {owners : List ℕ}
    (hl : owners.length = i.1) (A : Fin i.1 → Fin i.2.length)
    (hA : ∀ g : Fin i.1, owners.getD g 0 = (A g : ℕ)) (p q : Fin i.2.length) :
    value i owners p q = bundleUtility i A p q := by
  rw [value, hl, ← List.map_coe_finRange_eq_range, List.map_map, ← Fin.sum_univ_def,
    bundleUtility, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Function.comp_apply, hA, Fin.ext_iff, utility, List.getD_eq_getElem _ _ p.isLt,
    List.get_eq_getElem]

private theorem sound (i : EnvyFreeAllocationInstance) (owners : List ℕ)
    (h : check i owners = true) : WellFormed i ∧ EnvyFreeAllocationFeasible i := by
  obtain ⟨hwf, hl, hr, hval⟩ := (check_iff i owners).mp h
  have hlt (g : Fin i.1) : owners.getD g 0 < i.2.length := by
    rw [List.getD_eq_getElem _ _ (hl.symm ▸ g.isLt)]
    exact hr _ (List.getElem_mem _)
  let A : Fin i.1 → Fin i.2.length := fun g => ⟨owners.getD g 0, hlt g⟩
  refine ⟨hwf, A, fun p q => ?_⟩
  simpa only [value_eq hl A (fun _ => rfl)] using hval p q

private theorem complete (i : EnvyFreeAllocationInstance)
    (h : WellFormed i ∧ EnvyFreeAllocationFeasible i) :
    ∃ owners : List ℕ, check i owners = true ∧
      (bitEncode owners).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨hwf, A, hA⟩ := h
  let owners := List.ofFn fun g => (A g : ℕ)
  have hl : owners.length = i.1 := List.length_ofFn
  have hr : ∀ p ∈ owners, p < i.2.length := by
    intro p hp
    obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hp
    exact (A g).isLt
  refine ⟨owners, (check_iff _ _).mpr ⟨hwf, hl, hr, fun p q => ?_⟩, ?_⟩
  · have ho (g : Fin i.1) : owners.getD g 0 = (A g : ℕ) := by
      rw [List.getD_eq_getElem _ _ (hl.symm ▸ g.isLt), List.getElem_ofFn]
    simpa only [value_eq hl A ho] using hA p q
  · have hrows := PolyRaw.length_encode_snd_le i
    have hm : i.1 ≤ (bitEncode i).length := by
      by_cases hpos : 0 < i.1
      · let row := i.2.get (A ⟨0, hpos⟩)
        have hmem : row ∈ i.2 := List.get_mem _ _
        calc
          i.1 = row.length := (hwf _ hmem).symm
          _ ≤ (bitEncode row).length := PolyRaw.length_le_encode_list row
          _ ≤ (bitEncode i.2).length := PolyRaw.length_encode_mem_le hmem
          _ ≤ (bitEncode i).length := hrows
      · omega
    have hn := (PolyRaw.length_le_encode_list i.2).trans hrows
    refine (PolyRaw.length_encode_list_le owners (bitEncode i).length ?_).trans
      (Nat.mul_le_mul_right _ (hl.le.trans hm))
    intro p hp
    rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
    exact lt_of_le_of_lt ((hr p hp).le.trans hn) Nat.lt_two_pow_self

/-! ### Membership in NP -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- **ENVY-FREE ALLOCATION OF INDIVISIBLE GOODS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem envyFreeAllocation_mem_NP :
    envyFreeAllocationDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ EnvyFreeAllocationFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hd)) hc hd
    ?_ polyCheck sound (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    unfold envyFreeAllocationDec
    cases bitDecode (α := EnvyFreeAllocationInstance) x <;> simp
  · intro i h
    simpa using complete i h

end MetaMathlibExt.Complexity.NPComplete.EnvyFreeAllocation
