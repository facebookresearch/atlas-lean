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
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith

/-!
# CONSECUTIVE SETS belongs to NP

The certificate gives the word and, for each set, a split of that same word into a prefix,
a block and a suffix. The verifier compares decoded symbols, not necessarily canonical binary
representations. A block with as many entries as a duplicate-free set and containing all of its
members is a permutation of the set.

Even if the binary length bound is very large, the concatenation of the input sets gives a
fallback word. Thus at most the total number of listed symbols is needed, and the certificate
contains only linearly many copies of a word of at most quadratic bit length.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR18] CONSECUTIVE SETS;
L. T. Kou, "Polynomial complete consecutive information retrieval problems", SIAM Journal on
Computing 6 (1977), 67-75, doi:10.1137/0206004.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveSets

/-- An instance: the alphabet size `s` (symbols `0, ..., s - 1`), the subsets `Σᵢ` (each a list
of symbols), and the bound `K`. -/
abbrev ConsecutiveSetsInstance := ℕ × List (List ℕ) × ℕ

/-- Well-formedness of an instance: every subset lists distinct symbols of the alphabet, and
`K` is positive. -/
def WellFormed (i : ConsecutiveSetsInstance) : Prop :=
  (∀ S ∈ i.2.1, S.Nodup ∧ ∀ x ∈ S, x < i.1) ∧ 0 < i.2.2

/-- Some string `w` over the alphabet with `|w| ≤ K` has, for each subset `Σᵢ`, a contiguous
block that is a permutation of `Σᵢ`. -/
def ConsecutiveSetsFeasible (i : ConsecutiveSetsInstance) : Prop :=
  ∃ w : List ℕ, w.length ≤ i.2.2 ∧ (∀ x ∈ w, x < i.1) ∧
    ∀ S ∈ i.2.1, ∃ b : List ℕ, b <:+: w ∧ b.Perm S

open Classical in
/-- CONSECUTIVE SETS as a decision problem over bitstrings. -/
noncomputable def consecutiveSetsDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x =>
    match MetaMathlibExt.BitstringEncoding.bitDecode (α := ConsecutiveSetsInstance) x with
    | some i => decide (WellFormed i ∧ ConsecutiveSetsFeasible i)
    | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Split := List ℕ × List ℕ × List ℕ
private abbrev Certificate := List ℕ × List Split

private def matchesSet (w S : List ℕ) (t : Split) : Prop :=
  S.Nodup ∧ t.1 ++ t.2.1 ++ t.2.2 = w ∧ t.2.1.Perm S

private def Valid (i : ConsecutiveSetsInstance) (c : Certificate) : Prop :=
  0 < i.2.2 ∧ c.1.length ≤ i.2.2 ∧ (∀ a ∈ c.1, a < i.1) ∧
    List.Forall₂ (matchesSet c.1) i.2.1 c.2

/-! ### Soundness and the size of a certificate -/

private theorem sound {i : ConsecutiveSetsInstance} {c : Certificate} (h : Valid i c) :
    WellFormed i ∧ ConsecutiveSetsFeasible i := by
  obtain ⟨hk, hl, ha, hs⟩ := h
  have rows : ∀ S ∈ i.2.1, S.Nodup ∧ ∃ b : List ℕ, b <:+: c.1 ∧ b.Perm S := by
    generalize i.2.1 = ss at hs ⊢
    generalize c.2 = ts at hs
    induction hs with
    | nil => simp
    | @cons S t _ _ ht _ ih =>
      rw [List.forall_mem_cons]
      exact ⟨⟨ht.1, t.2.1, ⟨t.1, t.2.2, ht.2.1⟩, ht.2.2⟩, ih⟩
  refine ⟨⟨fun S hS => ?_, hk⟩, c.1, hl, ha, fun S hS => (rows S hS).2⟩
  obtain ⟨hd, b, hb, hp⟩ := rows S hS
  exact ⟨hd, fun a h => ha a (hb.subset (hp.mem_iff.mpr h))⟩

private theorem shortWord {i : ConsecutiveSetsInstance} (hi : WellFormed i)
    (hf : ConsecutiveSetsFeasible i) :
    ∃ w : List ℕ, w.length ≤ i.2.1.flatten.length ∧ w.length ≤ i.2.2 ∧
      (∀ a ∈ w, a < i.1) ∧ ∀ S ∈ i.2.1, ∃ b : List ℕ, b <:+: w ∧ b.Perm S := by
  obtain ⟨w, hl, ha, hs⟩ := hf
  by_cases h : w.length ≤ i.2.1.flatten.length
  · exact ⟨w, h, hl, ha, hs⟩
  refine ⟨i.2.1.flatten, le_rfl, by omega, ?_, fun S hS =>
    ⟨S, List.infix_of_mem_flatten hS, List.Perm.refl _⟩⟩
  intro a ha
  obtain ⟨S, hS, has⟩ := List.mem_flatten.mp ha
  exact (hi.1 S hS).2 a has

private theorem encode_append (u v : List ℕ) : bitEncode (u ++ v) = bitEncode u ++ bitEncode v := by
  change (((u ++ v).map bitEncode).map delimit).flatten =
    ((u.map bitEncode).map delimit).flatten ++ ((v.map bitEncode).map delimit).flatten
  rw [List.map_append, List.map_append, List.flatten_append]

-- Each split repeats the same word, with two extra levels of framing.
private theorem splits (w : List ℕ) (ss : List (List ℕ))
    (h : ∀ S ∈ ss, S.Nodup ∧ ∃ b : List ℕ, b <:+: w ∧ b.Perm S) :
    ∃ ts : List Split, List.Forall₂ (matchesSet w) ss ts ∧
      (bitEncode ts).length ≤ ss.length * (4 * (bitEncode w).length + 5) := by
  induction ss with
  | nil => exact ⟨[], .nil, by simp; rfl⟩
  | cons S ss ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨⟨hd, b, ⟨p, q, he⟩, hp⟩, hs⟩ := h
    obtain ⟨ts, ht, hl⟩ := ih hs
    refine ⟨(p, b, q) :: ts, .cons ⟨hd, he, hp⟩ ht, ?_⟩
    change (delimit (delimit (bitEncode p) ++ (delimit (bitEncode b) ++ bitEncode q)) ++
      bitEncode ts).length ≤ _
    rw [← he, encode_append, encode_append] at hl ⊢
    simp only [List.length_cons, List.length_append, length_delimit, Nat.add_mul] at hl ⊢
    omega

private theorem complete {x : List Bool} {i : ConsecutiveSetsInstance} (hx : bitDecode x = some i)
    (hi : WellFormed i) (hf : ConsecutiveSetsFeasible i) :
    ∃ c : Certificate, (bitEncode c).length ≤ 20 * (x.length + 1) ^ 3 ∧ Valid i c := by
  obtain ⟨w, hw, hl, ha, hs⟩ := shortWord hi hf
  obtain ⟨ts, ht, hb⟩ := splits w i.2.1 fun S hS => ⟨(hi.1 S hS).1, hs S hS⟩
  refine ⟨(w, ts), ?_, hi.2, hl, ha, ht⟩
  obtain ⟨n, ss, k⟩ := i
  dsimp only at ha hw hb
  have hss := decoded_middle_list_length_le hx
  have hsize : n.size ≤ x.length ∧ ss.flatten.length ≤ x.length := by
    obtain ⟨a, r, rfl, hn, hr⟩ := decoded_pair_parts hx
    obtain ⟨b, d, rfl, hd, -⟩ := decoded_pair_parts hr
    have hn' := Cslib.Complexity.FramedCNF.length_normalizeNat_le a
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hn] at hn'
    have hh := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hd
    simp only [List.length_flatten, List.length_append, length_delimit]
    omega
  have hw' := (list_nat_encode_length_le w x.length fun a h =>
    (Nat.size_le_size (ha a h).le).trans hsize.1).trans
      (Nat.mul_le_mul_right _ (hw.trans hsize.2))
  have ht' := hb.trans (Nat.mul_le_mul hss (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hw') 5))
  change (delimit (bitEncode w) ++ bitEncode ts).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-! ### Reading splits and sets on the raw input -/

private theorem decode_append {x y : List Bool} {u v : List ℕ}
    (hx : bitDecode x = some u) (hy : bitDecode y = some v) :
    bitDecode (x ++ y) = some (u ++ v) := by
  rw [decode_list_nat] at hx hy ⊢
  obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.mp hy
  rw [blocks_decode_sound hxs, blocks_decode_sound hys, ← List.flatten_append,
    ← List.map_append, undelimitBlocks_flatten_delimit, Option.map_some, List.map_append]

private theorem all2_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : List Bool → List Bool → List Bool → Bool} {c x y : List Bool} {as : List α} {bs : List β}
    (hx : bitDecode x = some as) (hy : bitDecode y = some bs) (R : α → β → Prop)
    (h : ∀ u v a b, bitDecode u = some a → bitDecode v = some b → (P c u v = true ↔ R a b)) :
    all2 P c x y = true ↔ List.Forall₂ R as bs := by
  classical
  rw [all2_decode hx hy (Q := fun a b => decide (R a b)) (fun u v a b hu hv => by
    rw [Bool.eq_iff_iff, h u v a b hu hv, decide_eq_true_eq])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall,
    List.forall₂_iff_zip]

private def sameSymbol (_c a b : List Bool) : Bool := decide (decodeNat a = decodeNat b)

private def inBlock (b a _y : List Bool) : Bool :=
  anyF (fun x y => decide (decodeNat x = decodeNat y)) a b

-- The lockstep loop checks the two lengths as well as membership in the block.
private def setRaw (s b : List Bool) : Bool :=
  (bitDecode (α := List ℕ) s).any (fun l => decide l.Nodup) && all2 inBlock b s b

private theorem setRaw_iff {s b : List Bool} {S B : List ℕ}
    (hs : bitDecode s = some S) (hb : bitDecode b = some B) :
    setRaw s b = true ↔ S.Nodup ∧ B.Perm S := by
  have h : all2 inBlock b s b = true ↔ List.Forall₂ (fun a _ => a ∈ B) S B := by
    apply all2_iff hs hb
    intro u v a d hu _
    rw [inBlock, anyF_decode hb (Q := fun e => decide (a = e)) (fun y e he => by
      rw [Option.some.inj hu, Option.some.inj he])]
    simp
  simp only [setRaw, hs, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, h]
  constructor
  · rintro ⟨hd, hr⟩
    have sub {l t : List ℕ} (h : List.Forall₂ (fun a _ => a ∈ B) l t) : l ⊆ B := by
      induction h with
      | nil => simp
      | cons ha _ ih => exact List.cons_subset.mpr ⟨ha, ih⟩
    exact ⟨hd, ((List.subperm_of_subset hd (sub hr)).perm_of_length_le hr.length_eq.ge).symm⟩
  · rintro ⟨hd, hp⟩
    refine ⟨hd, List.forall₂_iff_zip.mpr ⟨hp.length_eq.symm, ?_⟩⟩
    intro a d had
    exact hp.mem_iff.mpr (List.of_mem_zip had).1

private def rowRaw (w s t : List Bool) : Bool :=
  let b := firstFrame (afterFrame t)
  setRaw s b && all2 sameSymbol w
    (firstFrame t ++ b ++ afterFrame (afterFrame t)) w

private theorem rowRaw_iff {w s t : List Bool} {W S : List ℕ} {T : Split}
    (hw : bitDecode w = some W) (hs : bitDecode s = some S) (ht : bitDecode t = some T) :
    rowRaw w s t = true ↔ matchesSet W S T := by
  obtain ⟨p, b, q⟩ := T
  obtain ⟨hp, hr⟩ := decode_pair_fields ht
  obtain ⟨hb, hq⟩ := decode_pair_fields hr
  have he := decode_append (decode_append hp hb) hq
  simp only [rowRaw, Bool.and_eq_true, setRaw_iff hs hb, matchesSet]
  rw [all2_iff he hw Eq (fun u v a d hu hv => by
    simp only [sameSymbol, Option.some.inj hu, Option.some.inj hv, decide_eq_true_eq]),
    List.forall₂_eq_eq_eq]
  exact and_assoc.trans (and_congr_right fun _ => and_comm)

private def letterRaw (n a : List Bool) : Bool := decide (decodeNat a < decodeNat n)

private def checkRaw (x c : List Bool) : Bool :=
  let k := afterFrame (afterFrame x)
  let w := firstFrame c
  decide (0 < decodeNat k) && !frameLt k w && allF letterRaw (firstFrame x) w &&
    all2 rowRaw w (firstFrame (afterFrame x)) (afterFrame c)

private def verify (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := ConsecutiveSetsInstance) p.1).isSome &&
    (bitDecode (α := Certificate) p.2).isSome && checkRaw p.1 p.2

private theorem verify_iff {x c : List Bool} {i : ConsecutiveSetsInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hc : bitDecode c = some C) :
    verify (x, c) = true ↔ Valid i C := by
  obtain ⟨n, ss, k⟩ := i
  obtain ⟨w, ts⟩ := C
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hs, hk⟩ := decode_pair_fields hr
  obtain ⟨hw, ht⟩ := decode_pair_fields hc
  have he : allF letterRaw (firstFrame x) (firstFrame c) = w.all fun a => decide (a < n) := by
    rw [allF_decode hw]
    intro u a hu
    rw [letterRaw, Option.some.inj hu, Option.some.inj hn]
  simp only [verify, hx, hc, Option.isSome_some, Bool.true_and, checkRaw, he,
    frameLt_decode hw, Option.some.inj hk, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, decide_eq_true_eq, Valid, and_assoc]
  rw [all2_iff hs ht (matchesSet w) (fun _ _ _ _ h₁ h₂ => rowRaw_iff hw h₁ h₂)]

/-! ### Polynomial time -/

private theorem polyRow : IsPolyTime fun s =>
    rowRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hs := ha.comp hf
  have ht := ha.comp ha
  have hb := (ht.comp ha).comp hf
  have hm : IsPolyTime fun s =>
      inBlock (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAnyF (P := fun x y => decide (decodeNat x = decodeNat y)) (polyNatEq hf ha) hs hf
  have he : IsPolyTime fun s =>
      sameSymbol (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq hs ht
  have hset := combine Bool.and (BanksWinner.polyNodupNatList hs) (polyAll2 hm hb hs hb)
  have hword := polyAppend (polyAppend (ht.comp hf) hb) ((ht.comp ha).comp ha)
  exact combine Bool.and hset (polyAll2 he hf hword hf)

private theorem polyCheck {x c : List Bool → List Bool} (hx : IsPolyTime x) (hc : IsPolyTime c) :
    IsPolyTime fun s => checkRaw (x s) (c s) := by
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hw := hc.comp polyFirstFrame
  have hletter : IsPolyTime fun s => letterRaw (firstFrame s) (afterFrame s) :=
    polyNatLt polyAfterFrame polyFirstFrame
  have hpos := polyNatLt (polyConst []) hk
  have hl := polyNotB (polyFrameLt hk hw)
  have ha := polyAllF hletter (hx.comp polyFirstFrame) hw
  have hr := polyAll2 polyRow hw ((hx.comp polyAfterFrame).comp polyFirstFrame)
    (hc.comp polyAfterFrame)
  exact combine Bool.and (combine Bool.and (combine Bool.and hpos hl) ha) hr

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hc := polyAfterFrame.comp hu
  have hl := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable ConsecutiveSetsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hl)
      polyDecodable_nat)
  have ht : PolyDecodable Certificate :=
    polyDecodable_prod hl (polyDecodable_list (polyDecodable_prod hl (polyDecodable_prod hl hl)))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (ht _ hc)) (polyCheck hx hc)
  refine polyFromRaw h fun ⟨x, c⟩ => ?_
  have he : bitEncode (x, c) = delimit (bitEncode x) ++ bitEncode c := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **CONSECUTIVE SETS belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem consecutiveSets_mem_NP :
    consecutiveSetsDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ConsecutiveSetsInstance) x with
  | none => simp [consecutiveSetsDec, hx, verify]
  | some i =>
    simp only [consecutiveSetsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨c, hl, hv⟩ := complete hx hi hf
      exact ⟨bitEncode c, by simpa using hl, (verify_iff hx (bitDecode_bitEncode c)).mpr hv⟩
    · rintro ⟨c, -, hv⟩
      cases hc : bitDecode (α := Certificate) c with
      | none => simp [verify, hc] at hv
      | some C => exact sound ((verify_iff hx hc).mp hv)

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveSets
