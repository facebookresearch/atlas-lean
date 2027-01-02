/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.PancakeFlipping
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArithMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Induction

/-!
# PREFIX REVERSAL DISTANCE FOR BINARY STRINGS belongs to NP

Every yes-instance has a certificate with at most two rows per symbol, even for a large budget.
Each row splits the current word into a nonempty prefix and the remaining suffix. A lockstep
scan checks that reversing that prefix gives the next word, including the two endpoints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlippingBinaryStrings

/-- An instance: the strings `s` and `t` (lists of symbols) and the bound `B`. -/
abbrev PancakeFlippingBinaryStringsInstance := List ℕ × List ℕ × ℕ

/-- Well-formedness of an instance: `s` is a fully binary string (every symbol is `0` or `1`,
and both occur), `t` is compatible with `s` (a permutation of it), and `B` is positive. -/
def WellFormed (i : PancakeFlippingBinaryStringsInstance) : Prop :=
  (∀ a ∈ i.1, a < 2) ∧ 0 ∈ i.1 ∧ 1 ∈ i.1 ∧ i.1.Perm i.2.1 ∧ 0 < i.2.2

/-- Some sequence of at most `B` flips, each of a length `r` with `1 ≤ r ≤ n`, applied in order,
turns `s` into `t`. -/
def PancakeFlippingBinaryStringsFeasible (i : PancakeFlippingBinaryStringsInstance) : Prop :=
  ∃ rs : List ℕ, rs.length ≤ i.2.2 ∧ (∀ r ∈ rs, 1 ≤ r ∧ r ≤ i.1.length) ∧
    rs.foldl (fun x r => PancakeFlipping.flip r x) i.1 = i.2.1

open Classical in
/-- PREFIX REVERSAL DISTANCE FOR BINARY STRINGS as a decision problem over bitstrings. -/
noncomputable def pancakeFlippingBinaryStringsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PancakeFlippingBinaryStringsInstance) x with
  | some i => decide (WellFormed i ∧ PancakeFlippingBinaryStringsFeasible i)
  | none => false

open PancakeFlipping (flip)

/-! ### At most two flips per symbol -/

private abbrev run (s rs : List ℕ) := rs.foldl (fun x r => flip r x) s

private theorem flip_perm (s : List ℕ) (r : ℕ) : (flip r s).Perm s := by
  simpa only [PancakeFlipping.flip, List.take_append_drop] using
    (s.take r).reverse_perm.append_right (s.drop r)

private theorem run_perm (s rs : List ℕ) : (run s rs).Perm s := by
  induction rs generalizing s with
  | nil => exact .refl _
  | cons r rs ih => exact (ih (flip r s)).trans (flip_perm s r)

private theorem run_append {s rs : List ℕ} (h : ∀ r ∈ rs, r ≤ s.length) (a : ℕ) :
    run (s ++ [a]) rs = run s rs ++ [a] := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r (by simp)
    have he : flip r (s ++ [a]) = flip r s ++ [a] := by
      simp only [PancakeFlipping.flip, List.take_append_of_le_length hr,
        List.drop_append_of_le_length hr, List.append_assoc]
    simp only [run, List.foldl_cons, he]
    apply ih
    intro k hk
    rw [(flip_perm s r).length_eq]
    exact h k (by simp [hk])

-- Move an occurrence of the target's final symbol to the front, then to the back.
private theorem short_run {s t : List ℕ} (hp : s.Perm t) :
    ∃ rs : List ℕ, rs.length ≤ 2 * s.length ∧ (∀ r ∈ rs, 1 ≤ r ∧ r ≤ s.length) ∧
      run s rs = t := by
  induction t using List.reverseRecOn generalizing s with
  | nil =>
    obtain rfl := List.perm_nil.mp hp
    exact ⟨[], by simp, by simp, rfl⟩
  | append_singleton t a ih =>
    obtain ⟨u, v, hs⟩ := List.mem_iff_append.mp (hp.symm.subset (show a ∈ t ++ [a] by simp))
    let r := (u ++ [a]).length
    have h₁ : flip r s = a :: (u.reverse ++ v) := by
      rw [show s = (u ++ [a]) ++ v by simp [hs], PancakeFlipping.flip, List.take_left,
        List.drop_left]
      simp
    let w := (u.reverse ++ v).reverse
    have h₂ : flip s.length (flip r s) = w ++ [a] := by
      rw [← (flip_perm s r).length_eq, PancakeFlipping.flip, List.take_length, List.drop_length,
        List.append_nil, h₁, List.reverse_cons]
    have hw : w.Perm t := by
      apply (List.perm_append_right_iff [a]).mp
      rw [← h₂]
      exact (flip_perm _ _).trans ((flip_perm s r).trans hp)
    obtain ⟨rs, hl, hv, he⟩ := ih hw
    have hn := hp.length_eq
    rw [List.length_append, List.length_singleton] at hn
    have hw' := hw.length_eq
    have hr : 1 ≤ r ∧ r ≤ s.length := by simp [r, hs]
    refine ⟨r :: s.length :: rs, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · simp only [List.forall_mem_cons]
      exact ⟨hr, ⟨by omega, le_rfl⟩, fun k hk => ⟨(hv k hk).1, (hv k hk).2.trans (by omega)⟩⟩
    · change run (flip s.length (flip r s)) rs = _
      rw [h₂, run_append (fun k hk => (hv k hk).2), he]

private theorem bounded_run {s t : List ℕ} {k : ℕ} (hp : s.Perm t)
    (hf : PancakeFlippingBinaryStringsFeasible (s, t, k)) :
    ∃ rs : List ℕ, rs.length ≤ k ∧ rs.length ≤ 2 * s.length ∧
      (∀ r ∈ rs, 1 ≤ r ∧ r ≤ s.length) ∧ run s rs = t := by
  rcases le_total k (2 * s.length) with hk | hk
  · obtain ⟨rs, hl, hv, he⟩ := hf
    exact ⟨rs, hl, hl.trans hk, hv, he⟩
  · obtain ⟨rs, hl, hv, he⟩ := short_run hp
    exact ⟨rs, hl.trans hk, hl, hv, he⟩

/-! ### Traces of binary words -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP (polyListEq)

private abbrev Bits := List Bool

private def bits (s : List ℕ) : Bits := s.map fun n => decide (n ≠ 0)

private theorem digits_bits {s : List ℕ} (hs : ∀ a ∈ s, a < 2) :
    (bits s).map Bool.toNat = s := by
  rw [bits, List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro a ha
  have : a = 0 ∨ a = 1 := by have := hs a ha; omega
  rcases this with rfl | rfl <;> rfl

private def inputWord (z : Bits) := firstFrame z ++ afterFrame z

private def outputWord (z : Bits) := (firstFrame z).reverse ++ afterFrame z

private def validRow (z : Bits) := (undelimit z).isSome && !(firstFrame z).isEmpty

private def frames (zs : List Bits) := (zs.map delimit).flatten

private def Chain (s t : Bits) : List Bits → Prop
  | [] => s = t
  | z :: zs => validRow z = true ∧ s = inputWord z ∧ Chain (outputWord z) t zs

private theorem chain_sound {s t : Bits} {zs : List Bits} (h : Chain s t zs) :
    ∃ rs : List ℕ, rs.length = zs.length ∧ (∀ r ∈ rs, 1 ≤ r ∧ r ≤ s.length) ∧
      run (s.map Bool.toNat) rs = t.map Bool.toNat := by
  induction zs generalizing s with
  | nil =>
    rw [Chain] at h
    exact ⟨[], rfl, by simp, by rw [h]; rfl⟩
  | cons z zs ih =>
    obtain ⟨hv, rfl, ht⟩ := h
    obtain ⟨rs, hl, hr, he⟩ := ih ht
    have hn : 1 ≤ (firstFrame z).length := by
      simp only [validRow, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hv
      exact List.length_pos_iff.mpr hv.2
    refine ⟨(firstFrame z).length :: rs, by simp [hl], ?_, ?_⟩
    · simpa [inputWord, outputWord, List.forall_mem_cons, hn] using hr
    · have hf : flip (firstFrame z).length ((inputWord z).map Bool.toNat) =
          (outputWord z).map Bool.toNat := by
        rw [PancakeFlipping.flip, ← List.map_take, ← List.map_drop, inputWord, List.take_left,
          List.drop_left, outputWord, List.map_append, List.map_reverse]
      simp only [run, List.foldl_cons, hf]
      exact he

private theorem chain_complete {s rs : List ℕ} (hv : ∀ r ∈ rs, 1 ≤ r ∧ r ≤ s.length) :
    ∃ zs : List Bits, zs.length = rs.length ∧ (frames zs).length ≤ rs.length * (4 * s.length + 3) ∧
      Chain (bits s) (bits (run s rs)) zs := by
  induction rs generalizing s with
  | nil => exact ⟨[], rfl, by simp [frames], rfl⟩
  | cons r rs ih =>
    obtain ⟨hpos, hr⟩ := hv r (by simp)
    have hl := (flip_perm s r).length_eq
    obtain ⟨zs, he, hb, ht⟩ := ih (s := flip r s) (fun k hk => by
      rw [hl]
      exact hv k (by simp [hk]))
    let p := (bits s).take r
    let q := (bits s).drop r
    have hp : p.length = r := by simp [p, bits, min_eq_left hr]
    refine ⟨(delimit p ++ q) :: zs, by simp [he], ?_, ?_, ?_, ?_⟩
    · rw [hl] at hb
      change (delimit (delimit p ++ q) ++ frames zs).length ≤ _
      simp only [List.length_append, length_delimit, hp, q, List.length_drop, bits,
        List.length_map, List.length_cons]
      rw [Nat.succ_mul rs.length]
      omega
    · have hne := List.length_pos_iff.mp (show 0 < p.length by omega)
      simp [validRow, hne]
    · simp [inputWord, p, q]
    · have hout : outputWord (delimit p ++ q) = bits (flip r s) := by
        simp [outputWord, p, q, bits, PancakeFlipping.flip]
      rw [hout]
      exact ht

/-! ### The verifier on raw bit strings -/

-- The empty payload is the only spelling of zero. Each frame emits just one bit.
private def readBits : Bits → Bits := blocks [] (fun _ => []) (fun p => [p.isSome])

private theorem readBits_decode {x : Bits} {s : List ℕ} (hx : bitDecode x = some s) :
    readBits x = bits s := by
  rw [decode_list_nat] at hx
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
  rw [blocks_decode_sound hp]
  clear hp hx
  induction ps with
  | nil => simp [readBits, bits]
  | cons p ps ih =>
    have he : p.flatMap (fun _ => ([] : Bits)) = [] := by induction p <;> simp_all
    have hb : p.getLast?.isSome = decide (decodeNat p ≠ 0) := by
      rw [Bool.eq_iff_iff]
      simp [decodeNat_eq_zero_iff]
    unfold readBits at ih ⊢
    rw [List.map_cons, List.flatten_cons, blocks_frame, he, hb, ih]
    rfl

private def binary (x : Bits) := allF (fun _ p => decide (decodeNat p < 2)) [] x

private def contains (x : Bits) (a : ℕ) := anyF (fun _ p => decide (decodeNat p = a)) [] x

private theorem binary_decode {x : Bits} {s : List ℕ} (hx : bitDecode x = some s) :
    binary x = true ↔ ∀ a ∈ s, a < 2 := by
  unfold binary
  rw [allF_decode (Q := fun a => decide (a < 2)) hx (fun _ _ h => by rw [Option.some.inj h])]
  simp

private theorem contains_decode {x : Bits} {s : List ℕ} (hx : bitDecode x = some s) (a : ℕ) :
    contains x a = true ↔ a ∈ s := by
  unfold contains
  rw [anyF_decode (Q := fun b => decide (b = a)) hx (fun _ _ h => by rw [Option.some.inj h])]
  simp

-- Use an empty prefix only for the two sentinel rows, never for a certified flip.
private def endpoint (s : Bits) : Bits := delimit [] ++ s

private def link (_ x y : Bits) := decide (outputWord x = inputWord y)

private def traceOK (s t w : Bits) : Bool :=
  allF (fun _ z => validRow z) [] w &&
    all2 link [] (delimit (endpoint s) ++ w) (w ++ delimit (endpoint t))

private theorem traceOK_iff (s t : Bits) (zs : List Bits) :
    traceOK s t (frames zs) = true ↔ Chain s t zs := by
  have steps (x : Bits) : zs.all validRow = true ∧
      ((x :: zs).zip (zs ++ [endpoint t])).all (fun p => link [] p.1 p.2) = true ↔
        Chain (outputWord x) t zs := by
    induction zs generalizing x with
    | nil => simp [Chain, link, inputWord, endpoint]
    | cons z zs ih =>
      simp only [List.all_cons, Bool.and_eq_true, List.cons_append, List.zip_cons_cons, Chain]
      rw [← ih z]
      simp only [link, decide_eq_true_eq]
      tauto
  have hl : delimit (endpoint s) ++ frames zs = frames (endpoint s :: zs) := rfl
  have hr : frames zs ++ delimit (endpoint t) = frames (zs ++ [endpoint t]) := by simp [frames]
  rw [traceOK, hl, hr, frames, frames, frames, all2_frames]
  simpa [allF, undelimitBlocks_flatten_delimit, outputWord, endpoint] using steps (endpoint s)

private def verify (q : Bits × Bits) : Bool :=
  let s := firstFrame q.1
  let t := firstFrame (afterFrame q.1)
  let k := afterFrame (afterFrame q.1)
  (bitDecode (α := PancakeFlippingBinaryStringsInstance) q.1).isSome &&
    binary s && contains s 0 && contains s 1 && binary t && decide (0 < decodeNat k) &&
    !frameLt k q.2 && traceOK (readBits s) (readBits t) q.2

private theorem verify_iff {x : Bits} {s t : List ℕ} {k : ℕ} (hx : bitDecode x = some (s, t, k))
    (zs : List Bits) : verify (x, frames zs) = true ↔
      (∀ a ∈ s, a < 2) ∧ 0 ∈ s ∧ 1 ∈ s ∧ (∀ a ∈ t, a < 2) ∧ 0 < k ∧ zs.length ≤ k ∧
        Chain (bits s) (bits t) zs := by
  obtain ⟨hs, htk⟩ := decode_pair_fields hx
  obtain ⟨ht, hk⟩ := decode_pair_fields htk
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, binary_decode hs,
    contains_decode hs, binary_decode ht, Option.some.inj hk, decide_eq_true_eq, readBits_decode hs,
    readBits_decode ht, traceOK_iff, Bool.not_eq_true', and_assoc]
  simp [frameLt, frames, undelimitBlocks_flatten_delimit, Option.some.inj hk]

/-! ### Polynomial time -/

private theorem polyTraceOK {s t w : Bits → Bits} (hs : IsPolyTime s) (ht : IsPolyTime t)
    (hw : IsPolyTime w) : IsPolyTime fun x => traceOK (s x) (t x) (w x) := by
  have hf := polyAfterFrame.comp polyFirstFrame
  have ha := polyAfterFrame.comp polyAfterFrame
  have hv : IsPolyTime fun x => validRow (afterFrame x) :=
    combine Bool.and (polyAfterFrame.comp polyUndelimitIsSome) (polyNotB (hf.comp polyIsEmpty))
  have hl : IsPolyTime fun x => link (firstFrame x) (firstFrame (afterFrame x))
      (afterFrame (afterFrame x)) :=
    (polyPair (polyAppend ((hf.comp polyFirstFrame).comp BinaryNatArith.isPolyTime_reverse)
      (hf.comp polyAfterFrame)) (polyAppend (ha.comp polyFirstFrame)
        (ha.comp polyAfterFrame))).comp polyListEq
  exact combine Bool.and (polyAllF (P := fun _ z => validRow z) hv (polyConst []) hw)
    (polyAll2 hl (polyConst []) (polyPack (polyPack (polyConst []) hs) hw)
      (polyAppend hw ((polyPack (polyConst []) ht).comp polyDelimit)))

private theorem polyBinary {s : Bits → Bits} (hs : IsPolyTime s) :
    IsPolyTime fun x => binary (s x) := by
  refine polyAllF (P := fun _ p => decide (decodeNat p < 2)) ?_ (polyConst []) hs
  simpa using polyNatLt polyAfterFrame (polyConst (encodeNat 2))

private theorem polyContains {s : Bits → Bits} (hs : IsPolyTime s) (a : ℕ) :
    IsPolyTime fun x => contains (s x) a := by
  refine polyAnyF (P := fun _ p => decide (decodeNat p = a)) ?_ (polyConst []) hs
  simpa using polyNatEq polyAfterFrame (polyConst (encodeNat a))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hs := hx.comp polyFirstFrame
  have ht := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hd := polyDecodable_list polyDecodable_nat
  have hi := polyDecodable_prod hd (polyDecodable_prod hd polyDecodable_nat)
  have hword := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hi _ hx) (polyBinary hs)) (polyContains hs 0)) (polyContains hs 1))
      (polyBinary ht)
  have hr : IsPolyTime readBits := polyBlocks _ _ _
  have hbudget := combine Bool.and (combine Bool.and hword (polyNatLt (polyConst []) hk))
    (polyNotB (polyFrameLt hk hw))
  refine polyFromRaw (combine Bool.and hbudget
    (polyTraceOK (hs.comp hr) (ht.comp hr) hw)) fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]
  rfl

private noncomputable def bound : Polynomial ℕ :=
  open Polynomial in C 2 * X * (C 4 * X + C 3)

/-- **PREFIX REVERSAL DISTANCE FOR BINARY STRINGS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem pancakeFlippingBinaryStrings_mem_NP :
    pancakeFlippingBinaryStringsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PancakeFlippingBinaryStringsInstance) x with
  | none => simp [pancakeFlippingBinaryStringsDec, hx, verify]
  | some i =>
    obtain ⟨s, t, k⟩ := i
    simp only [pancakeFlippingBinaryStringsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hs, h₀, h₁, hp, hk⟩, hf⟩
      obtain ⟨rs, hl, hb, hv, he⟩ := bounded_run hp hf
      obtain ⟨zs, hz, hsize, hc⟩ := chain_complete hv
      rw [he] at hc
      refine ⟨frames zs, ?_, (verify_iff hx zs).mpr
        ⟨hs, h₀, h₁, fun a ha => hs a (hp.symm.subset ha), hk, hz.trans_le hl, hc⟩⟩
      have hn := decoded_fst_list_length_le hx
      simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X]
      exact hsize.trans (Nat.mul_le_mul (hb.trans (Nat.mul_le_mul_left 2 hn))
        (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hn) 3))
    · rintro ⟨w, -, hv⟩
      cases hw : undelimitBlocks w with
      | none => simp [verify, traceOK, allF, hw] at hv
      | some zs =>
        rw [blocks_decode_sound hw] at hv
        obtain ⟨hs, h₀, h₁, ht, hk, hl, hc⟩ := (verify_iff hx zs).mp hv
        obtain ⟨rs, hr, hvalid, he⟩ := chain_sound hc
        rw [digits_bits hs, digits_bits ht] at he
        have hp := (run_perm s rs).symm
        rw [he] at hp
        exact ⟨⟨hs, h₀, h₁, hp, hk⟩, rs, hr.trans_le hl, by simpa [bits] using hvalid, he⟩

end MetaMathlibExt.Complexity.NPComplete.PancakeFlippingBinaryStrings
