/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticEquationsOverGF2Defs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables per term belongs to NP

A certificate is a list `T` of variable indices, read as the assignment `u` with `uⱼ = 1` for
`j ∈ T` and `uⱼ = 0` otherwise, together with one list of bits per polynomial `Pᵢ`, one bit per
term of `Pᵢ`. The check `check i (T, B)` asks that every term has at most two variables, that
they are distinct and below `n`, that `B` has one bit list per polynomial and each bit list one bit
per term, that each bit is `1` exactly when every variable of its term lies in `T`, and that every
bit list has an even number of ones. The bit of a term is the value of the term under `u`, and the
value of `Pᵢ` under `u` is the number of ones of its bit list, read in `GF[2]`. Only the variables
with value `1` are listed, so the certificate stays short when `n` is large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance whose
  polynomials have a common zero, and a well-formed instance whose polynomials have a common zero
  `u` passes the certificate of `u`, which has at most `11 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and a finite-state scan for the parity
  of a bit list (`polyVerify`); `checkRaw_eq` relates it to `check`.
* `quadraticEquationsOverGF2_mem_NP`: ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables
  per term belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the indices `T` of the variables with value `1`, and for each polynomial the
values of its terms. -/
private abbrev Certificate := List ℕ × List (List Bool)

/-- A term is well formed: it has at most two variables, they are distinct, and each is below
`n`. -/
private def termOk (n : ℕ) (t : List ℕ) : Bool :=
  !decide (2 < t.length) && (!decide (t.length = 2) || !decide (t.getD 0 0 = t.getD 1 0)) &&
    t.all fun j => decide (j < n)

/-- Every variable of the term `t` lies in `T`. -/
private def termIsOne (T t : List ℕ) : Bool :=
  t.all fun j => T.any fun k => decide (j = k)

/-- The bits `bs` are the values `termIsOne T t` of the terms `t` of `P`, one per term, and an even
number of them is `true`. -/
private def bitsOk (T : List ℕ) (P : List (List ℕ)) (bs : List Bool) : Bool :=
  (decide (P.length = bs.length) && (P.zip bs).all fun p => decide (p.2 = termIsOne T p.1)) &&
    !bs.foldl xor false

/-- The check of a certificate against a decoded instance. -/
private def check (i : AlgebraicEquationsOverGF2Instance) (c : Certificate) : Bool :=
  i.2.all (fun P => P.all (termOk i.1)) &&
    (decide (i.2.length = c.2.length) && (i.2.zip c.2).all fun p => bitsOk c.1 p.1 p.2)

private theorem termOk_eq_true (n : ℕ) (t : List ℕ) :
    termOk n t = true ↔ t.length ≤ 2 ∧ t.Nodup ∧ ∀ j ∈ t, j < n := by
  match t with
  | [] => simp [termOk]
  | [a] => simp [termOk]
  | [a, b] => simp [termOk]
  | a :: b :: c :: t => simp [termOk]

/-- **The value of a polynomial.** Under an assignment `u` that gives each variable `j` of `P`,
which is below `n`, the value `1` when `j ∈ T` and `0` otherwise, a polynomial `P` whose terms
repeat no variable takes the value in `GF[2]` of the number of its terms whose variables all lie
in `T`. -/
private theorem eval_poly {n : ℕ} {u : Fin n → ZMod 2} {T : List ℕ} {P : List (List ℕ)}
    (hu : ∀ t ∈ P, t.Nodup ∧ ∀ j ∈ t, ∃ h : j < n, u ⟨j, h⟩ = if j ∈ T then 1 else 0) :
    MvPolynomial.eval u (poly n P) = (P.map fun t => if termIsOne T t then 1 else 0).sum := by
  simp only [poly, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨hnd, hval⟩ := hu t ht
  simp only [Function.comp_apply, term, map_list_prod, List.map_map]
  rw [List.map_congr_left (g := fun j => if j ∈ T then (1 : ZMod 2) else 0) fun j hj => ?_,
    ← List.prod_toFinset _ hnd, Finset.prod_boole]
  · simp [termIsOne]
  · obtain ⟨h, hj'⟩ := hval j hj
    simp [var, h, hj']

/-! ### Generic glue

Facts about bit lists and raw bit strings that are not specific to this problem: the parity of a
bit list, read on its raw encoding by a finite-state scan, and two length bounds. Sibling proofs
of membership in NP carry the same kind of glue; it stays private here, so that one shared lemma
can later replace each copy. -/

/-- The number of ones of a bit list, read in `GF[2]`, is its parity: the exclusive or of its
bits. -/
private theorem sum_ite_eq_foldl_xor (bs : List Bool) :
    (bs.map fun b => if b then (1 : ZMod 2) else 0).sum = if bs.foldl xor false then 1 else 0 := by
  suffices h : ∀ q : Bool, (if bs.foldl xor q then (1 : ZMod 2) else 0) =
      (if q then 1 else 0) + (bs.map fun b => if b then (1 : ZMod 2) else 0).sum by
    simpa using (h false).symm
  induction bs with
  | nil => simp
  | cons b bs ih =>
    intro q
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    cases q <;> cases b <;> decide

/-- The parity of a bit list, read on its raw encoding `b`: the exclusive or of the bits that
`unframeBits` recovers from `b`, computed by a finite-state scan. -/
private def parityRaw (b : List Bool) : Bool :=
  (Cslib.Complexity.PolynomialEncoding.StreamScan.scan (fun q c => (xor q c, []))
    (fun q => [q]) false (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits b)).headD
    false

-- A raw string that decodes as a bit list is the canonical encoding of that list.
private theorem eq_bitEncode_of_decode {b : List Bool} {bs : List Bool}
    (h : bitDecode (α := List Bool) b = some bs) : b = bitEncode bs := by
  change (undelimitBlocks b).bind (List.mapM bitDecode) = some bs at h
  obtain ⟨blocks, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  change _ = ((bs.map bitEncode).map delimit).flatten
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    rw [bool_eq_of_decode hba]
    simp only [List.map_cons, List.flatten_cons, ih]
    rfl

-- The scan of `parityRaw` computes the exclusive or of the bits it reads.
private theorem scan_xor (q : Bool) (bs : List Bool) :
    Cslib.Complexity.PolynomialEncoding.StreamScan.scan (fun q c => (xor q c, []))
      (fun q => [q]) q bs = [bs.foldl xor q] := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih =>
    simp only [Cslib.Complexity.PolynomialEncoding.StreamScan.scan, List.nil_append, ih,
      List.foldl_cons]

private theorem parityRaw_eq {b : List Bool} {bs : List Bool}
    (h : bitDecode (α := List Bool) b = some bs) : parityRaw b = bs.foldl xor false := by
  rw [eq_bitEncode_of_decode h]
  simp [parityRaw, Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, scan_xor]

private theorem polyParityRaw : IsPolyTime parityRaw :=
  polyHead ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _).comp
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan _ _ _))

-- Copied from the private `size_decodeNat_le` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-- A binary payload, canonical or not, decodes to a number with at most one bit more.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- The canonical encoding of a list of bit lists spends `6 k + 1` bits on a list of `k` bits.
private theorem length_bitEncode_bitLists (B : List (List Bool)) :
    (bitEncode B).length = (B.map fun bs => 6 * bs.length + 1).sum := by
  induction B with
  | nil => rfl
  | cons bs B ih =>
    change (delimit (bitEncode bs) ++ bitEncode B).length = _
    simp only [List.length_append, length_delimit, length_bitEncode_bits, ih, List.map_cons,
      List.sum_cons]
    omega

/-! ### Soundness and completeness of the check -/

/-- **Soundness.** A passing certificate gives a well-formed instance whose polynomials have a
common zero. -/
private theorem check_sound {i : AlgebraicEquationsOverGF2Instance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ AlgebraicEquationsOverGF2Feasible i := by
  obtain ⟨n, Ps⟩ := i
  obtain ⟨T, B⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hterms, hlen, hbits⟩ := h
  have hwf : ∀ P ∈ Ps, ∀ t ∈ P, t.length ≤ 2 ∧ t.Nodup ∧ ∀ j ∈ t, j < n :=
    fun P hP t ht => (termOk_eq_true n t).mp (hterms P hP t ht)
  refine ⟨⟨fun P hP t ht => (hwf P hP t ht).2, fun P hP t ht => (hwf P hP t ht).1⟩,
    fun x => if (x : ℕ) ∈ T then 1 else 0, fun P hP => ?_⟩
  have hP' : P ∈ (Ps.zip B).map Prod.fst := by rwa [List.map_fst_zip hlen.le]
  obtain ⟨⟨P, bs⟩, hmem, rfl⟩ := List.mem_map.mp hP'
  have hb := hbits _ hmem
  simp only [bitsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
    at hb
  obtain ⟨⟨hlen', hzip⟩, hpar⟩ := hb
  have hbs : P.map (termIsOne T) = bs := by
    have h₂ : List.Forall₂ (fun t b => termIsOne T t = b) P bs :=
      List.forall₂_iff_zip.mpr ⟨hlen', fun hp => (hzip _ hp).symm⟩
    rw [← List.forall₂_map_left_iff (f := termIsOne T), List.forall₂_eq_eq_eq] at h₂
    exact h₂
  dsimp only
  rw [eval_poly (T := T) fun t ht =>
    ⟨(hwf _ (List.of_mem_zip hmem).1 t ht).2.1,
      fun j hj => ⟨(hwf _ (List.of_mem_zip hmem).1 t ht).2.2 j hj, rfl⟩⟩]
  have h₃ := sum_ite_eq_foldl_xor bs
  rw [← hbs, List.map_map, hbs, hpar] at h₃
  simpa [Function.comp_def] using h₃

/-- The variables of the instance with value `1` under `u`. -/
private def supportOf (i : AlgebraicEquationsOverGF2Instance) (u : Fin i.1 → ZMod 2) :
    List ℕ :=
  i.2.flatten.flatten.filter fun j => if h : j < i.1 then decide (u ⟨j, h⟩ = 1) else false

/-- The certificate of an assignment: the variables with value `1`, and the values of the
terms. -/
private def certificateOf (i : AlgebraicEquationsOverGF2Instance) (u : Fin i.1 → ZMod 2) :
    Certificate :=
  (supportOf i u, i.2.map fun P => P.map (termIsOne (supportOf i u)))

/-- **Completeness.** A well-formed instance whose polynomials have the common zero `u` passes
the certificate of `u`. -/
private theorem check_complete {i : AlgebraicEquationsOverGF2Instance} (hw : WellFormed i)
    {u : Fin i.1 → ZMod 2} (hu : ∀ P ∈ i.2, MvPolynomial.eval u (poly i.1 P) = 0) :
    check i (certificateOf i u) = true := by
  obtain ⟨n, Ps⟩ := i
  obtain ⟨hnd, hlen2⟩ := hw
  dsimp only at hnd hlen2 hu u ⊢
  set T := supportOf (n, Ps) u with hT
  simp only [check, certificateOf, ← hT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_map, true_and]
  refine ⟨fun P hP t ht =>
    (termOk_eq_true n t).mpr ⟨hlen2 P hP t ht, (hnd P hP t ht).1, (hnd P hP t ht).2⟩, ?_⟩
  intro p hp
  rw [← List.map_prod_left_eq_zip] at hp
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hp
  simp only [bitsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map,
    true_and, Bool.not_eq_true']
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [← List.map_prod_left_eq_zip] at hq
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hq
    rfl
  · have hval : (P.map fun t => if termIsOne T t then (1 : ZMod 2) else 0).sum = 0 := by
      rw [← eval_poly (u := u) fun t ht => ⟨(hnd P hP t ht).1, fun j hj => ?_⟩]
      · exact hu P hP
      have hjn := (hnd P hP t ht).2 j hj
      refine ⟨hjn, ?_⟩
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (u ⟨j, hjn⟩) with h0 | h1
      · simp [hT, supportOf, hjn, h0]
      · have hmem : j ∈ T := by
          rw [hT]
          simp only [supportOf, List.mem_filter, List.mem_flatten]
          exact ⟨⟨t, ⟨P, hP, ht⟩, hj⟩, by simp [hjn, h1]⟩
        simp [hmem, h1]
    have h₃ := sum_ite_eq_foldl_xor (P.map (termIsOne T))
    rw [List.map_map] at h₃
    rw [Function.comp_def, hval] at h₃
    cases hf : (P.map (termIsOne T)).foldl xor false
    · rfl
    · rw [hf] at h₃
      exact absurd h₃ (by decide)

/-! ### The check on raw bit strings -/

/-- A term `t` that is well formed, read on `delimit N ++ t`. -/
private def termOkRaw (N t : List Bool) : Bool :=
  !frameLt (encodeNat 2) t &&
      (!frameCountEq (encodeNat 2) t ||
        !decide (decodeNat (frameAt (encodeNat 0) t) = decodeNat (frameAt (encodeNat 1) t))) &&
    allF (fun N j => decide (decodeNat j < decodeNat N)) N t

/-- Every variable of a term `t` lies in `T`, read on `delimit T ++ t`. -/
private def termIsOneRaw (T t : List Bool) : Bool :=
  allF (fun T j => anyF (fun j k => decide (decodeNat j = decodeNat k)) j T) T t

/-- A bit `b` that is the value of the term `t`, read on `delimit T ++ delimit t ++ b`. -/
private def bitOkRaw (T t b : List Bool) : Bool :=
  decide (b.headD false = termIsOneRaw T t)

/-- The bits `bs` of a polynomial `P`, read on `delimit T ++ delimit P ++ bs`. -/
private def bitsOkRaw (T P bs : List Bool) : Bool :=
  all2 bitOkRaw T P bs && !parityRaw bs

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF (allF termOkRaw) (firstFrame x) (afterFrame x) &&
    all2 bitsOkRaw (firstFrame w) (afterFrame x) (afterFrame w)

-- Adapted from the private `verify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := AlgebraicEquationsOverGF2Instance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem termOkRaw_eq (N t : List Bool) {tl : List ℕ}
    (ht : bitDecode (α := List ℕ) t = some tl) :
    termOkRaw N t = termOk (decodeNat N) tl := by
  simp only [termOkRaw, termOk, frameLt_decode ht, frameCountEq_decode ht, decode_encodeNat]
  rw [allF_decode ht (Q := fun j => decide (j < decodeNat N))
    fun j v hj => by rw [Option.some.inj hj]]
  by_cases h2 : tl.length = 2
  · have e0 := frameAt_decode ht (j := encodeNat 0) (by rw [decode_encodeNat, h2]; omega)
    have e1 := frameAt_decode ht (j := encodeNat 1) (by rw [decode_encodeNat, h2]; omega)
    rw [Option.some.inj e0, Option.some.inj e1]
    simp [decode_encodeNat, h2]
  · simp [h2]

private theorem termIsOneRaw_eq (Tw t : List Bool) {T tl : List ℕ}
    (hT : bitDecode (α := List ℕ) Tw = some T) (ht : bitDecode (α := List ℕ) t = some tl) :
    termIsOneRaw Tw t = termIsOne T tl := by
  simp only [termIsOneRaw, termIsOne]
  refine allF_decode ht fun j v hj => anyF_decode hT fun k w hk => ?_
  rw [Option.some.inj hj, Option.some.inj hk]

private theorem bitOkRaw_eq (Tw t b : List Bool) {T tl : List ℕ} {bv : Bool}
    (hT : bitDecode (α := List ℕ) Tw = some T) (ht : bitDecode (α := List ℕ) t = some tl)
    (hb : bitDecode (α := Bool) b = some bv) :
    bitOkRaw Tw t b = decide (bv = termIsOne T tl) := by
  rw [bool_eq_of_decode hb]
  simp only [bitOkRaw, List.headD_cons, termIsOneRaw_eq Tw t hT ht]

private theorem bitsOkRaw_eq (Tw P b : List Bool) {T : List ℕ} {Pl : List (List ℕ)}
    {bs : List Bool} (hT : bitDecode (α := List ℕ) Tw = some T)
    (hP : bitDecode (α := List (List ℕ)) P = some Pl)
    (hb : bitDecode (α := List Bool) b = some bs) :
    bitsOkRaw Tw P b = bitsOk T Pl bs := by
  simp only [bitsOkRaw, bitsOk]
  rw [all2_decode hP hb fun t c tl bv ht hc => bitOkRaw_eq Tw t c hT ht hc, parityRaw_eq hb]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : AlgebraicEquationsOverGF2Instance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, Ps⟩ := i
  obtain ⟨T, B⟩ := c
  obtain ⟨hN, hPs⟩ := decode_pair_fields hx
  obtain ⟨hT, hB⟩ := decode_pair_fields hw
  simp only [checkRaw, check]
  rw [allF_decode hPs fun P Pl hP => allF_decode hP fun t tl ht => termOkRaw_eq _ t ht,
    all2_decode hPs hB fun P b Pl bs hP hb => bitsOkRaw_eq _ P b hT hP hb,
    Option.some.inj hN]

-- This lemma and the next two are adapted from the private lemmas of the same names in
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem verify_of_decode {x w : List Bool} {i : AlgebraicEquationsOverGF2Instance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := AlgebraicEquationsOverGF2Instance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

-- Built like the private `polyCheckRaw` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h2 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (encodeNat 2)
  have h0 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (encodeNat 0)
  have h1 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (encodeNat 1)
  have hTerm : IsPolyTime fun s => termOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNotB (polyFrameLt h2 hA))
      (combine Bool.or (polyNotB (polyFrameCountEq h2 hA))
        (polyNotB (polyNatEq (polyFrameAt h0 hA) (polyFrameAt h1 hA)))))
      (polyAllF (P := fun N j => decide (decodeNat j < decodeNat N)) (polyNatLt hA hF) hF hA)
  have hPoly : IsPolyTime fun s => allF termOkRaw (firstFrame s) (afterFrame s) :=
    polyAllF hTerm hF hA
  have hMem : IsPolyTime fun s =>
      anyF (fun j k => decide (decodeNat j = decodeNat k)) (afterFrame s) (firstFrame s) :=
    polyAnyF (polyNatEq hF hA) hA hF
  have hOn : IsPolyTime fun s => termIsOneRaw (firstFrame s) (firstFrame (afterFrame s)) :=
    polyAllF hMem hF (hA.comp hF)
  have hBit : IsPolyTime fun s =>
      bitOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine (fun a b => decide (a = b)) (polyHead (hA.comp hA)) hOn
  have hBits : IsPolyTime fun s =>
      bitsOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (polyAll2 hBit hF (hA.comp hF) (hA.comp hA))
      (polyNotB ((hA.comp hA).comp polyParityRaw))
  exact combine Bool.and (polyAllF (P := allF termOkRaw) hPoly (hX.comp hF) (hX.comp hA))
    (polyAll2 hBits (hW.comp hF) (hX.comp hA) (hW.comp hA))

-- Adapted from the private `polyVerify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- **The verifier is polynomial-time.** -/
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable AlgebraicEquationsOverGF2Instance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list polyDecodable_bool))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- The final estimate follows the private lemma of the same name in
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- **The certificate is short.** The certificate of an assignment for a well-formed instance is
at most `11 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : AlgebraicEquationsOverGF2Instance} (hx : bitDecode x = some i) (hw : WellFormed i)
    (u : Fin i.1 → ZMod 2) :
    (bitEncode (certificateOf i u)).length ≤ 11 * (x.length + 1) ^ 2 := by
  obtain ⟨n, Ps⟩ := i
  obtain ⟨Np, Pr, rfl, hNp, hPr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have en : decodeNat Np = n := Option.some.inj hNp
  obtain ⟨hnd, -⟩ := hw
  dsimp only at hnd u ⊢
  set T := supportOf (n, Ps) u with hT
  -- The support lists variables that occur in the instance, each below `n`.
  have hTlen : T.length ≤ Pr.length := by
    refine (List.length_filter_le _ _).trans ?_
    have h₁ := sum_le_of_decode
      (fun P : List (List ℕ) => P.flatten.length) (fun b P hb => by
        rw [List.length_flatten]
        exact sum_le_of_decode List.length
          (fun _ _ ht => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le ht) hb) hPr
    simpa [List.length_flatten, List.map_flatten, List.sum_flatten, Function.comp_def] using h₁
  have hTsize : ∀ j ∈ T, j.size ≤ n.size := by
    intro j hj
    simp only [hT, supportOf, List.mem_filter, List.mem_flatten] at hj
    obtain ⟨⟨t, ⟨P, hP, ht⟩, hjt⟩, -⟩ := hj
    exact Nat.size_le_size ((hnd P hP t ht).2 j hjt).le
  have hTenc := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le T n.size hTsize
  have hsn := size_decodeNat_le Np
  rw [en] at hsn
  -- One bit list per polynomial, one bit per term.
  have hB : (bitEncode (Ps.map fun P => P.map (termIsOne T))).length ≤ 7 * Pr.length := by
    rw [length_bitEncode_bitLists, List.map_map]
    have h₁ := sum_le_of_decode List.length
      (fun _ _ hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hPr
    have h₂ := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hPr
    have h₃ : ∀ L : List (List (List ℕ)),
        (L.map ((fun bs : List Bool => 6 * bs.length + 1) ∘ fun P => P.map (termIsOne T))).sum =
          6 * (L.map List.length).sum + L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons P L ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_map,
          List.length_cons] at ih ⊢
        omega
    rw [h₃]
    omega
  change (delimit (bitEncode T) ++ bitEncode (Ps.map fun P => P.map (termIsOne T))).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₄ : T.length * (2 * n.size + 1) ≤ Pr.length * (2 * (Np.length + 1) + 1) :=
    Nat.mul_le_mul hTlen (by omega)
  set X := 2 * Np.length + 1 + Pr.length
  have h₅ : Pr.length * (2 * (Np.length + 1) + 1) ≤ X * (X + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables per term belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem quadraticEquationsOverGF2_mem_NP :
    quadraticEquationsOverGF2Dec ∈ Cslib.Complexity.NP := by
  -- Adapted from the proof of `conjunctiveBooleanQuery_mem_NP` in
  -- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
  refine ⟨Polynomial.C 11 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := AlgebraicEquationsOverGF2Instance) x with
  | none =>
    simp [quadraticEquationsOverGF2Dec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [quadraticEquationsOverGF2Dec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, u, hu⟩
      refine ⟨bitEncode (certificateOf i u), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw u
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hu
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2
