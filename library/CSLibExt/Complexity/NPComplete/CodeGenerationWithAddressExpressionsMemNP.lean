/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# CODE GENERATION WITH ADDRESS EXPRESSIONS belongs to NP

For a well-formed instance `(g, B, C, M)` and an address assignment `f`, the certificate
(`certificateOf`) is the number `B + C` followed by one record `(f(Iᵢ), uᵢ, dᵢ)` per instruction
`Iᵢ`, with natural-number subtraction: for `g(Iᵢ) = Iⱼ - k`, `uᵢ = f(Iᵢ) + C + k` and
`dᵢ = uᵢ - f(Iⱼ)`; otherwise `uᵢ = f(Iᵢ) + C` and `dᵢ = uᵢ - (b + k)`, where `b = f(Iⱼ)` for
`g(Iᵢ) = Iⱼ` or `Iⱼ + k`, `b = 0` for the constant `k`, and well-formedness gives `k = 0` for
`g(Iᵢ) = Iⱼ`. When `f(Iᵢ) - h(Iᵢ) > -C`, this `dᵢ` is `f(Iᵢ) - h(Iᵢ) + C`, so the one-byte
condition `-C < f(Iᵢ) - h(Iᵢ) < B` holds exactly when `0 < dᵢ < B + C`.

The check (`check`) of a certificate `(s, R)` asks that:

* the instance is well formed and `s = B + C`;
* at each position of `(0, 0, 0) :: R` and `R ++ [(0, 0, 0)]`, the address of the first record is
  below that of the second, or the second has address `0`;
* `R` has one record `(a, u, d)` per instruction, with `1 ≤ a ≤ M`, and either `a + C + k₁ = u`,
  `b + k₂ + d = u` and `0 < d < s`, where `(k₁, k₂) = (k, 0)` for `g(Iᵢ) = Iⱼ - k` and `(0, k)`
  otherwise and `b` is the address of record `j` (`0` for a constant), or `a < M` and no record has
  address `a + 1`.

Each sum is decided by the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` on an
instance of normalized payloads with the full mask (`add3`), and each comparison by the loops of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`. Since every address is positive, the second
condition says that the addresses of the records strictly increase, which also makes the
assignment one-to-one.

The plan follows `ConjunctiveBooleanQueryMemNP`: a check on decoded data, its form on raw bit
strings and the lemma relating them, the verifier and its polynomial-time proof, soundness,
completeness and the certificate bound. The declarations copied or adapted from other modules
are gathered in the section *Copied helpers*, each with a comment naming its source.

* `check_sound`, `check_complete`: a certificate that passes the check gives a well-formed
  instance and a feasible assignment, the addresses of its records; a well-formed instance with a
  feasible assignment `f` passes `certificateOf` of `f`, which has at most `16 (|x| + 1)²` bits on
  an encoding `x` of the instance (`length_certificateOf_le`).
* `verify`: the check on bit strings, computed on the raw input by `checkRaw`, which
  `checkRaw_eq` relates to `check`; `polyVerify`: `verify` is polynomial-time.
* `codeGenerationWithAddressExpressions_mem_NP`: CODE GENERATION WITH ADDRESS EXPRESSIONS belongs
  to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressions

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit polyPair)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (pick ssCheck)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate `(s, R)`: a number `s`, read as `B + C`, and one record `(a, u, d)` per
instruction, read as its address `a`, a sum `u` and a difference `d` (`instrOk`). -/
private abbrev Certificate := ℕ × List (ℕ × ℕ × ℕ)

/-- `IsAddressExpr n e` as a Boolean test (`addrOk_iff`). -/
private def addrOk (n : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  (decide (e.1 = 0) && decide (e.2.1 < n) && decide (e.2.2 = 0)) ||
    (decide (e.1 = 1) && decide (e.2.1 < n) && !decide (e.2.2 = 0)) ||
    (decide (e.1 = 2) && decide (e.2.1 < n) && !decide (e.2.2 = 0)) ||
    (decide (e.1 = 3) && decide (e.2.1 = 0) && !decide (e.2.2 = 0))

/-- Two records `r` and `r'` at the same position of `(0, 0, 0) :: R` and `R ++ [(0, 0, 0)]`:
the address of `r` is below that of `r'`, or the address of `r'` is `0`. -/
private def stepOk (r r' : ℕ × ℕ × ℕ) : Bool :=
  decide (r.1 < r'.1) || decide (r'.1 = 0)

/-- The record `r = (a, u, d)` of an instruction with expression `e = (t, j, k)`, for the bounds
`C` and `M`, a number `s` and the records `R` of all instructions: `a ≠ 0`, `a ≤ M`, and either
`a + C + k₁ = u`, `b + k₂ + d = u`, `d ≠ 0` and `d < s`, where `(k₁, k₂) = (k, 0)` if `t = 2` and
`(0, k)` otherwise, and `b` is `0` if `t = 3` and otherwise the address of record `j` of `R` (`0`
if there is none); or `a < M` and no record of `R` has address `a + 1`. -/
private def instrOk (C M s : ℕ) (R : List (ℕ × ℕ × ℕ)) (e r : ℕ × ℕ × ℕ) : Bool :=
  !decide (r.1 = 0) && !decide (M < r.1) &&
    ((decide (r.1 + C + (if e.1 = 2 then e.2.2 else 0) = r.2.1) &&
        decide ((if e.1 = 3 then 0 else (R.map Prod.fst).getD e.2.1 0) +
          (if e.1 = 2 then 0 else e.2.2) + r.2.2 = r.2.1) &&
        !decide (r.2.2 = 0) && decide (r.2.2 < s)) ||
      (decide (r.1 < M) && R.all fun r' => !decide (r.1 + 1 = r'.1)))

/-- The check of a certificate `(s, R)` against a decoded instance `(g, B, C, M)`: every
expression of `g` passes `addrOk`, `B`, `C` and `M` are positive, `B + C = s`, the records at each
position of `(0, 0, 0) :: R` and `R ++ [(0, 0, 0)]` pass `stepOk`, and `R` has one record per
expression of `g`, which passes `instrOk` with it. -/
private def check (i : CodeGenerationWithAddressExpressionsInstance) (c : Certificate) : Bool :=
  i.1.all (addrOk i.1.length) && !decide (i.2.1 = 0) && !decide (i.2.2.1 = 0) &&
    !decide (i.2.2.2 = 0) && decide (i.2.1 + i.2.2.1 = c.1) &&
    (((0, 0, 0) :: c.2).zip (c.2 ++ [(0, 0, 0)])).all (fun p => stepOk p.1 p.2) &&
    (decide (i.1.length = c.2.length) &&
      (i.1.zip c.2).all fun p => instrOk i.2.2.1 i.2.2.2 c.1 c.2 p.1 p.2)

/-! ### The check on raw bit strings -/

/-- `a + b + c = t` for binary payloads `a`, `b`, `c` and `t`, decided by the SUBSET-SUM verifier
on the instance `(a, b, c; t)` of normalized payloads with the full mask (`add3_eq`). -/
private def add3 (a b c t : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat t) ++ (delimit (normalizeNat a) ++
    (delimit (normalizeNat b) ++ delimit (normalizeNat c)))) [true, true, true]

/-- `addrOk` on a raw expression `e = (t, j, k)`, read on `delimit g ++ e` for the raw list `g` of
expressions, whose frames are counted for `j < n`. -/
private def addrOkRaw (g e : List Bool) : Bool :=
  ((firstFrame e).isEmpty && frameLt (firstFrame (afterFrame e)) g &&
      (afterFrame (afterFrame e)).isEmpty) ||
    (decide (decodeNat (firstFrame e) = decodeNat [true]) &&
      frameLt (firstFrame (afterFrame e)) g && !(afterFrame (afterFrame e)).isEmpty) ||
    (decide (decodeNat (firstFrame e) = decodeNat [false, true]) &&
      frameLt (firstFrame (afterFrame e)) g && !(afterFrame (afterFrame e)).isEmpty) ||
    (decide (decodeNat (firstFrame e) = decodeNat [true, true]) &&
      (firstFrame (afterFrame e)).isEmpty && !(afterFrame (afterFrame e)).isEmpty)

/-- The raw address of the instruction with raw index `j` among the raw records `R`: the first
field of frame `j` of `R`, and empty if `R` has no frame `j` (`baseRaw_eq`). -/
private def baseRaw (R j : List Bool) : List Bool :=
  if frameLt j R then firstFrame (frameAt j R) else []

/-- The two sums and the bounds on `d` of `instrOk`, on a raw expression `e = (t, j, k)` and a raw
record `r = (a, u, d)`, read on `delimit c ++ delimit e ++ r`, where `c` lists `C`, `M`, `s` and
the raw records `R`. -/
private def oneByteRaw (c e r : List Bool) : Bool :=
  add3 (firstFrame r) (firstFrame c)
      (if decide (decodeNat (firstFrame e) = decodeNat [false, true]) then
        afterFrame (afterFrame e) else [])
      (firstFrame (afterFrame r)) &&
    add3 (if decide (decodeNat (firstFrame e) = decodeNat [true, true]) then [] else
        baseRaw (afterFrame (afterFrame (afterFrame c))) (firstFrame (afterFrame e)))
      (if decide (decodeNat (firstFrame e) = decodeNat [false, true]) then [] else
        afterFrame (afterFrame e))
      (afterFrame (afterFrame r)) (firstFrame (afterFrame r)) &&
    !(afterFrame (afterFrame r)).isEmpty &&
    decide (decodeNat (afterFrame (afterFrame r)) <
      decodeNat (firstFrame (afterFrame (afterFrame c))))

/-- A raw record `r'` whose address is not one more than the raw address `a`, read on
`delimit a ++ r'`. -/
private def notSuccRaw (a r' : List Bool) : Bool :=
  !add3 a [true] [] (firstFrame r')

/-- The two-byte part of `instrOk` on a raw record `r = (a, u, d)`, read on `delimit c ++ r`,
where `c` lists `C`, `M`, `s` and the raw records `R`. -/
private def twoByteRaw (c r : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) < decodeNat (firstFrame (afterFrame c))) &&
    allF notSuccRaw (firstFrame r) (afterFrame (afterFrame (afterFrame c)))

/-- `instrOk` on a raw expression `e` and a raw record `r`, read on `delimit c ++ delimit e ++ r`,
where `c` lists `C`, `M`, `s` and the raw records `R`. -/
private def instrOkRaw (c e r : List Bool) : Bool :=
  !(firstFrame r).isEmpty &&
    !decide (decodeNat (firstFrame (afterFrame c)) < decodeNat (firstFrame r)) &&
    (oneByteRaw c e r || twoByteRaw c r)

/-- `stepOk` on raw records `r` and `r'`, read on `delimit r ++ r'`. -/
private def stepOkRaw (r r' : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) < decodeNat (firstFrame r')) || (firstFrame r').isEmpty

/-- The encoding of the record `(0, 0, 0)`. -/
private def zeroRaw : List Bool := bitEncode ((0, 0, 0) : ℕ × ℕ × ℕ)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF addrOkRaw (firstFrame x) (firstFrame x) && !(firstFrame (afterFrame x)).isEmpty &&
    !(firstFrame (afterFrame (afterFrame x))).isEmpty &&
    !(afterFrame (afterFrame (afterFrame x))).isEmpty &&
    add3 (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x))) [] (firstFrame w) &&
    all2 (fun _ => stepOkRaw) [] (delimit zeroRaw ++ afterFrame w)
      (afterFrame w ++ delimit zeroRaw) &&
    all2 instrOkRaw (delimit (firstFrame (afterFrame (afterFrame x))) ++
        (delimit (afterFrame (afterFrame (afterFrame x))) ++ (delimit (firstFrame w) ++
          afterFrame w)))
      (firstFrame x) (afterFrame w)

/-! ### The raw check reads the decoded instance -/

private theorem isEmpty_eq (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decodeNat_eq_zero_iff, List.isEmpty_iff]

private theorem add3_eq (a b c t : List Bool) :
    add3 a b c t = decide (decodeNat a + decodeNat b + decodeNat c = decodeNat t) := by
  have he : delimit (normalizeNat t) ++ (delimit (normalizeNat a) ++
      (delimit (normalizeNat b) ++ delimit (normalizeNat c))) =
      encodeSS [decodeNat a, decodeNat b, decodeNat c] (decodeNat t) := by
    simp [encodeSS, normalizeNat_eq_encode_decode]
  rw [add3, he, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    decide_eq_true_iff]
  simp [pick, Nat.add_assoc]

private theorem addrOk_iff (n : ℕ) (e : ℕ × ℕ × ℕ) : addrOk n e = true ↔ IsAddressExpr n e := by
  simp [addrOk, IsAddressExpr, Nat.pos_iff_ne_zero, or_assoc, and_assoc]

private theorem addrOkRaw_eq {gr e : List Bool} {g : List (ℕ × ℕ × ℕ)} {ex : ℕ × ℕ × ℕ}
    (hg : bitDecode gr = some g) (he : bitDecode e = some ex) :
    addrOkRaw gr e = addrOk g.length ex := by
  obtain ⟨t, j, k⟩ := ex
  obtain ⟨ht, he₁⟩ := decode_pair_fields he
  obtain ⟨hj, hk⟩ := decode_pair_fields he₁
  have et : decodeNat (firstFrame e) = t := Option.some.inj ht
  have ej : decodeNat (firstFrame (afterFrame e)) = j := Option.some.inj hj
  have ek : decodeNat (afterFrame (afterFrame e)) = k := Option.some.inj hk
  simp only [addrOkRaw, addrOk, isEmpty_eq, frameLt_decode hg, et, ej, ek,
    show decodeNat [true] = 1 from rfl, show decodeNat [false, true] = 2 from rfl,
    show decodeNat [true, true] = 3 from rfl]

private theorem baseRaw_eq {Rr : List Bool} {R : List (ℕ × ℕ × ℕ)} (hR : bitDecode Rr = some R)
    (j : List Bool) : decodeNat (baseRaw Rr j) = (R.map Prod.fst).getD (decodeNat j) 0 := by
  rw [baseRaw, frameLt_decode hR]
  by_cases h : decodeNat j < R.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
    simp only [h, decide_true, ite_true]
    exact Option.some.inj (decode_pair_fields (a := R[decodeNat j].1) (b := R[decodeNat j].2)
      (frameAt_decode hR h)).1
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    simp only [h, decide_false, Bool.false_eq_true, ite_false]
    rfl

private theorem instrOkRaw_eq (Cr Mr sr Rr e r : List Bool) {R : List (ℕ × ℕ × ℕ)}
    {ex rc : ℕ × ℕ × ℕ} (hR : bitDecode Rr = some R) (he : bitDecode e = some ex)
    (hr : bitDecode r = some rc) :
    instrOkRaw (delimit Cr ++ (delimit Mr ++ (delimit sr ++ Rr))) e r =
      instrOk (decodeNat Cr) (decodeNat Mr) (decodeNat sr) R ex rc := by
  obtain ⟨t, j, k⟩ := ex
  obtain ⟨a, u, d⟩ := rc
  obtain ⟨ht, he₁⟩ := decode_pair_fields he
  obtain ⟨hj, hk⟩ := decode_pair_fields he₁
  obtain ⟨ha, hr₁⟩ := decode_pair_fields hr
  obtain ⟨hu, hd⟩ := decode_pair_fields hr₁
  have et : decodeNat (firstFrame e) = t := Option.some.inj ht
  have ej : decodeNat (firstFrame (afterFrame e)) = j := Option.some.inj hj
  have ek : decodeNat (afterFrame (afterFrame e)) = k := Option.some.inj hk
  have ea : decodeNat (firstFrame r) = a := Option.some.inj ha
  have eu : decodeNat (firstFrame (afterFrame r)) = u := Option.some.inj hu
  have ed : decodeNat (afterFrame (afterFrame r)) = d := Option.some.inj hd
  have hsucc : allF notSuccRaw (firstFrame r) Rr = R.all fun r' => !decide (a + 1 = r'.1) := by
    rw [allF_decode hR]
    intro b r' hb
    obtain ⟨hb₁, -⟩ := decode_pair_fields (a := r'.1) (b := r'.2) hb
    rw [notSuccRaw, add3_eq, ea, Option.some.inj hb₁, show decodeNat [true] = 1 from rfl,
      show decodeNat [] = 0 from rfl, Nat.add_zero]
  simp only [instrOkRaw, oneByteRaw, twoByteRaw, instrOk, firstFrame_delimit, afterFrame_delimit,
    isEmpty_eq, add3_eq, hsucc, apply_ite decodeNat, baseRaw_eq hR, et, ej, ek, ea, eu, ed,
    show decodeNat [] = 0 from rfl, show decodeNat [false, true] = 2 from rfl,
    show decodeNat [true, true] = 3 from rfl, decide_eq_true_eq]

private theorem stepOkRaw_eq {r r' : List Bool} {rc rc' : ℕ × ℕ × ℕ} (hr : bitDecode r = some rc)
    (hr' : bitDecode r' = some rc') : stepOkRaw r r' = stepOk rc rc' := by
  obtain ⟨h₁, -⟩ := decode_pair_fields (a := rc.1) (b := rc.2) hr
  obtain ⟨h₁', -⟩ := decode_pair_fields (a := rc'.1) (b := rc'.2) hr'
  rw [stepOkRaw, stepOk, isEmpty_eq, Option.some.inj h₁, Option.some.inj h₁']

/-- A raw list that decodes, followed by one frame whose payload decodes, decodes to the list
with that entry appended. -/
private theorem decode_append_delimit {α : Type} [BitstringEncoding α] {p : List Bool} {a : α}
    (hp : bitDecode (α := α) p = some a) :
    ∀ {x : List Bool} {as : List α}, bitDecode (α := List α) x = some as →
      bitDecode (α := List α) (x ++ delimit p) = some (as ++ [a]) := by
  intro x as hx
  induction as generalizing x with
  | nil =>
    cases x with
    | nil =>
      rw [List.nil_append, ← List.append_nil (delimit p),
        Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hp]
      rfl
    | cons b x' =>
      exfalso
      cases hu : undelimit (b :: x') with
      | none =>
        rw [Cslib.Complexity.PolynomialEncoding.decode_list_none_of_undelimit_none
          (List.cons_ne_nil b x') hu] at hx
        cases hx
      | some qr =>
        obtain ⟨q, r⟩ := qr
        rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu,
          Cslib.Complexity.PolynomialEncoding.decode_list_delimit] at hx
        cases hq : bitDecode (α := α) q <;> cases hr : bitDecode (α := List α) r <;>
          simp [hq, hr] at hx
  | cons b bs ih =>
    cases x with
    | nil => cases hx
    | cons c x' =>
      cases hu : undelimit (c :: x') with
      | none =>
        rw [Cslib.Complexity.PolynomialEncoding.decode_list_none_of_undelimit_none
          (List.cons_ne_nil c x') hu] at hx
        cases hx
      | some qr =>
        obtain ⟨q, r⟩ := qr
        have hxe := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        rw [hxe, Cslib.Complexity.PolynomialEncoding.decode_list_delimit] at hx
        cases hq : bitDecode (α := α) q <;> cases hr : bitDecode (α := List α) r <;>
          simp only [hq, hr, Option.bind_none, Option.bind_some, Option.map_none,
            Option.map_some, reduceCtorEq, Option.some.injEq, List.cons.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        rw [hxe, List.append_assoc, Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hq,
          ih hr]
        rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : CodeGenerationWithAddressExpressionsInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨g, B, C, M⟩ := i
  obtain ⟨s, R⟩ := c
  obtain ⟨hg, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hB, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hC, hM⟩ := decode_pair_fields hx₂
  obtain ⟨hs, hR⟩ := decode_pair_fields hw
  have eB : decodeNat (firstFrame (afterFrame x)) = B := Option.some.inj hB
  have eC : decodeNat (firstFrame (afterFrame (afterFrame x))) = C := Option.some.inj hC
  have eM : decodeNat (afterFrame (afterFrame (afterFrame x))) = M := Option.some.inj hM
  have es : decodeNat (firstFrame w) = s := Option.some.inj hs
  have hz : bitDecode (α := List (ℕ × ℕ × ℕ)) (delimit zeroRaw ++ afterFrame w) =
      some ((0, 0, 0) :: R) := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit, zeroRaw, bitDecode_bitEncode, hR]
    rfl
  have hz' : bitDecode (α := List (ℕ × ℕ × ℕ)) (afterFrame w ++ delimit zeroRaw) =
      some (R ++ [(0, 0, 0)]) :=
    decode_append_delimit (bitDecode_bitEncode _) hR
  simp only [checkRaw, check]
  rw [allF_decode hg (fun e ex he => addrOkRaw_eq hg he),
    all2_decode hz hz' (fun r r' rc rc' hr hr' => stepOkRaw_eq hr hr'),
    all2_decode hg hR (fun e r ex rc he hr => instrOkRaw_eq _ _ _ _ e r hR he hr),
    add3_eq, isEmpty_eq, isEmpty_eq, isEmpty_eq, eB, eC, eM, es, show decodeNat [] = 0 from rfl,
    Nat.add_zero]
  simp

/-! ### The verifier is polynomial-time -/

private theorem polyAdd3 {a b c t : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (ht : IsPolyTime t) :
    IsPolyTime fun s => add3 (a s) (b s) (c s) (t s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hd {f : List Bool → List Bool} (hf : IsPolyTime f) :
      IsPolyTime fun s => delimit (normalizeNat (f s)) := (hf.comp hn).comp polyDelimit
  exact (polyPair (polyAppend (hd ht) (polyAppend (hd ha) (polyAppend (hd hb) (hd hc))))
    (polyConst [true, true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyAddrOk : IsPolyTime fun s => addrOkRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ht := hA.comp hF
  have hj := (hA.comp hA).comp hF
  have hk := (hA.comp hA).comp hA
  have hlt := polyFrameLt hj hF
  have hk0 := hk.comp polyIsEmpty
  exact combine Bool.or (combine Bool.or (combine Bool.or
    (combine Bool.and (combine Bool.and (ht.comp polyIsEmpty) hlt) hk0)
    (combine Bool.and (combine Bool.and (polyNatEq ht (polyConst [true])) hlt) (polyNotB hk0)))
    (combine Bool.and (combine Bool.and (polyNatEq ht (polyConst [false, true])) hlt)
      (polyNotB hk0)))
    (combine Bool.and (combine Bool.and (polyNatEq ht (polyConst [true, true]))
      (hj.comp polyIsEmpty)) (polyNotB hk0))

private theorem polyInstrOk :
    IsPolyTime fun s => instrOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have he := hA.comp hF
  have hr := hA.comp hA
  have hC := hF.comp hF
  have hM := (hF.comp hA).comp hF
  have hs := ((hF.comp hA).comp hA).comp hF
  have hR := ((hF.comp hA).comp hA).comp hA
  have ht := he.comp hF
  have hj := (he.comp hA).comp hF
  have hk := (he.comp hA).comp hA
  have ha := hr.comp hF
  have hu := (hr.comp hA).comp hF
  have hd := (hr.comp hA).comp hA
  have h₂ := polyNatEq ht (polyConst [false, true])
  have h₃ := polyNatEq ht (polyConst [true, true])
  have hnil := polyConst ([] : List Bool)
  have hbase : IsPolyTime fun s => baseRaw (afterFrame (afterFrame (afterFrame (firstFrame s))))
      (firstFrame (afterFrame (firstFrame (afterFrame s)))) :=
    polyIte (polyFrameLt hj hR) ((polyFrameAt hj hR).comp hF) hnil
  have hone : IsPolyTime fun s => oneByteRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyAdd3 ha hC (polyIte h₂ hk hnil) hu)
      (polyAdd3 (polyIte h₃ hnil hbase) (polyIte h₂ hnil hk) hd hu))
      (polyNotB (hd.comp polyIsEmpty))) (polyNatLt hd hs)
  have hsucc : IsPolyTime fun s => notSuccRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyAdd3 hF (polyConst [true]) hnil (hA.comp hF))
  have htwo : IsPolyTime fun s => twoByteRaw (firstFrame s) (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNatLt ha hM) (polyAllF hsucc ha hR)
  exact combine Bool.and (combine Bool.and (polyNotB (ha.comp polyIsEmpty))
    (polyNotB (polyNatLt hM ha))) (combine Bool.or hone htwo)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hg := hX.comp hF
  have hB := (hX.comp hA).comp hF
  have hC := ((hX.comp hA).comp hA).comp hF
  have hM := ((hX.comp hA).comp hA).comp hA
  have hs := hW.comp hF
  have hR := hW.comp hA
  have hstep : IsPolyTime fun s => (fun _ => stepOkRaw) (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF))
      (((hA.comp hA).comp hF).comp polyIsEmpty)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF polyAddrOk hg hg) (polyNotB (hB.comp polyIsEmpty)))
    (polyNotB (hC.comp polyIsEmpty))) (polyNotB (hM.comp polyIsEmpty)))
    (polyAdd3 hB hC (polyConst []) hs))
    (polyAll2 hstep (polyConst []) (polyPack (polyConst zeroRaw) hR)
      (polyAppend hR (polyConst (delimit zeroRaw)))))
    (polyAll2 polyInstrOk (polyPack hC (polyPack hM (polyPack hs hR))) hg hR)

/-! ### Copied helpers

The verifier `verify` and its polynomial-time proof `polyVerify` are adapted from the private
declarations of the same names in `ConjunctiveBooleanQueryMemNP.lean`, and `size_decodeNat_le` is a
copy of the private lemma of that name there. -/

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`, for this module's
-- types.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CodeGenerationWithAddressExpressionsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`, for this
-- module's types.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hrec : PolyDecodable (ℕ × ℕ × ℕ) :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hinst : PolyDecodable CodeGenerationWithAddressExpressionsInstance :=
    polyDecodable_prod (polyDecodable_list hrec) hrec
  have hcert : PolyDecodable Certificate := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list hrec)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

-- Copy of the private lemma `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-! ### Soundness and completeness -/

/-- When no address of `R` is `0`, the records at each position of `c :: R` and
`R ++ [(0, 0, 0)]` pass `stepOk` exactly when the address of `c` followed by the addresses of `R`
strictly increase. -/
private theorem steps_iff {R : List (ℕ × ℕ × ℕ)} (hR : ∀ r ∈ R, r.1 ≠ 0) (c : ℕ × ℕ × ℕ) :
    ((c :: R).zip (R ++ [(0, 0, 0)])).all (fun p => stepOk p.1 p.2) = true ↔
      (c.1 :: R.map Prod.fst).IsChain (· < ·) := by
  induction R generalizing c with
  | nil => simp [stepOk]
  | cons r R ih =>
    have hr := hR r List.mem_cons_self
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      ih (fun r' h' => hR r' (List.mem_cons_of_mem r h')) r, List.map_cons,
      List.isChain_cons_cons]
    simp [stepOk, hr]

private theorem getElem_mem_zip {g R : List (ℕ × ℕ × ℕ)} (hlen : g.length = R.length) (x : ℕ)
    (hx : x < g.length) : (g[x], R[x]'(hlen ▸ hx)) ∈ g.zip R := by
  have h : x < (g.zip R).length := by rw [List.length_zip]; omega
  simpa using List.getElem_mem h

/-- The address `f(Iⱼ)` that `addressValue` reads, as an integer, is the address of record `j` of
`R` (`0` if there is none) when the records `R` carry the addresses of `f`. -/
private theorem fj_eq {n : ℕ} {R : List (ℕ × ℕ × ℕ)} (hR : R.length = n) {f : Fin n → ℕ}
    (hf : ∀ y : Fin n, (R[y.1]'(by rw [hR]; exact y.2)).1 = f y) (j : ℕ) :
    (if hj : j < n then ((f ⟨j, hj⟩ : ℕ) : ℤ) else 0) = ((R.map Prod.fst).getD j 0 : ℤ) := by
  by_cases hj : j < n
  · rw [dite_eq_left_of_eq_true (eq_true hj), List.getD_eq_getElem _ _ (by simpa [hR] using hj),
      List.getElem_map, hf ⟨j, hj⟩]
  · rw [dite_eq_right_of_eq_false (eq_false hj), List.getD_eq_default _ _ (by simpa [hR] using hj),
      Nat.cast_zero]

private theorem addressValue_eq {g R : List (ℕ × ℕ × ℕ)} (hR : R.length = g.length)
    {f : Fin g.length → ℕ} (hf : ∀ y : Fin g.length, (R[y.1]'(by rw [hR]; exact y.2)).1 = f y)
    (x : Fin g.length) :
    addressValue g f x = if g[x].1 = 0 then ((R.map Prod.fst).getD g[x].2.1 0 : ℤ) else
      if g[x].1 = 1 then (R.map Prod.fst).getD g[x].2.1 0 + g[x].2.2 else
        if g[x].1 = 2 then (R.map Prod.fst).getD g[x].2.1 0 - g[x].2.2 else g[x].2.2 := by
  simp only [addressValue, fj_eq hR hf]

/-- For a well-formed expression `e`, the sums `a + C + k₁ = u` and `b' + k₂ + d = u` of
`instrOk`, with `d ≠ 0` and `d < B + C`, give the one-byte condition `-C < a - h < B`, where `h` is
the value of `e` when the instruction it names has address `b`, and `b'` is `0` for a constant and
`b` otherwise. -/
private theorem one_sound {n b a u d B C : ℕ} {e : ℕ × ℕ × ℕ} (he : IsAddressExpr n e)
    (h₁ : a + C + (if e.1 = 2 then e.2.2 else 0) = u)
    (h₂ : (if e.1 = 3 then 0 else b) + (if e.1 = 2 then 0 else e.2.2) + d = u) (h₃ : ¬d = 0)
    (h₄ : d < B + C) :
    -(C : ℤ) < a - (if e.1 = 0 then (b : ℤ) else if e.1 = 1 then b + e.2.2 else
        if e.1 = 2 then b - e.2.2 else e.2.2) ∧
      (a : ℤ) - (if e.1 = 0 then (b : ℤ) else if e.1 = 1 then b + e.2.2 else
        if e.1 = 2 then b - e.2.2 else e.2.2) < B := by
  obtain ⟨t, j, k⟩ := e
  rcases he with ⟨rfl, -, rfl⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;>
    simp at h₁ h₂ ⊢ <;> omega

/-- Conversely, for a well-formed expression `e` with the value `h` when the instruction it names
has address `b`, the one-byte condition `-C < a - h < B` makes the sums of `instrOk` hold for
`u = a + C + k₁` and `d = u - (b' + k₂)`, as `certificateOf` chooses them, with `d ≠ 0` and
`d < B + C`. -/
private theorem one_complete {n b a B C : ℕ} {e : ℕ × ℕ × ℕ} (he : IsAddressExpr n e)
    (h : -(C : ℤ) < a - (if e.1 = 0 then (b : ℤ) else if e.1 = 1 then b + e.2.2 else
        if e.1 = 2 then b - e.2.2 else e.2.2) ∧
      (a : ℤ) - (if e.1 = 0 then (b : ℤ) else if e.1 = 1 then b + e.2.2 else
        if e.1 = 2 then b - e.2.2 else e.2.2) < B) :
    (if e.1 = 3 then 0 else b) + (if e.1 = 2 then 0 else e.2.2) +
        (a + C + (if e.1 = 2 then e.2.2 else 0) -
          ((if e.1 = 3 then 0 else b) + (if e.1 = 2 then 0 else e.2.2))) =
        a + C + (if e.1 = 2 then e.2.2 else 0) ∧
      ¬a + C + (if e.1 = 2 then e.2.2 else 0) -
          ((if e.1 = 3 then 0 else b) + (if e.1 = 2 then 0 else e.2.2)) = 0 ∧
      a + C + (if e.1 = 2 then e.2.2 else 0) -
          ((if e.1 = 3 then 0 else b) + (if e.1 = 2 then 0 else e.2.2)) < B + C := by
  obtain ⟨t, j, k⟩ := e
  rcases he with ⟨rfl, -, rfl⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;>
    simp at h ⊢ <;> omega

/-- **Soundness.** A certificate that passes the check gives a well-formed instance and a
feasible assignment: the addresses of its records. -/
private theorem check_sound {i : CodeGenerationWithAddressExpressionsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ CodeGenerationWithAddressExpressionsFeasible i := by
  obtain ⟨g, B, C, M⟩ := i
  obtain ⟨s, R⟩ := c
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hg, hB⟩, hC⟩, hM⟩, hs⟩, hsteps⟩, hlen, hinstr⟩ := h
  have hwf : WellFormed (g, B, C, M) :=
    ⟨fun e he => (addrOk_iff _ _).mp (List.all_eq_true.mp hg e he), Nat.pos_of_ne_zero hB,
      Nat.pos_of_ne_zero hC, Nat.pos_of_ne_zero hM⟩
  have hat : ∀ (x : ℕ) (hx : x < g.length), instrOk C M s R g[x] (R[x]'(hlen ▸ hx)) = true :=
    fun x hx => List.all_eq_true.mp hinstr _ (getElem_mem_zip hlen x hx)
  have hnz : ∀ r ∈ R, r.1 ≠ 0 := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_iff_getElem.mp hr
    have := hat y (hlen ▸ hy)
    simp only [instrOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this.1.1
  have hchain := (steps_iff hnz (0, 0, 0)).mp hsteps
  rw [List.isChain_iff_pairwise, List.pairwise_cons] at hchain
  have hpw := List.pairwise_iff_getElem.mp hchain.2
  let f : Fin g.length → ℕ := fun x => (R[x.1]'(hlen ▸ x.2)).1
  have hmono : ∀ x y : Fin g.length, x < y → f x < f y := by
    intro x y hxy
    have h := hpw x y (by rw [List.length_map, ← hlen]; exact x.2)
      (by rw [List.length_map, ← hlen]; exact y.2) hxy
    rwa [List.getElem_map, List.getElem_map] at h
  refine ⟨hwf, f, fun x => ?_, (show StrictMono f from hmono).injective, hmono, fun x => ?_⟩
  · have := hat x x.2
    simp only [instrOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact ⟨Nat.one_le_iff_ne_zero.mpr this.1.1, Nat.not_lt.mp this.1.2⟩
  · have hx := hat x x.2
    have hex := hwf.1 _ (List.getElem_mem x.2)
    simp only [instrOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true] at hx
    obtain ⟨-, ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ | ⟨h₁, h₂⟩⟩ := hx
    · left
      rw [addressValue_eq hlen.symm (fun _ => rfl) x]
      exact one_sound hex h₁ h₂ h₃ (hs ▸ h₄)
    · right
      refine ⟨h₁, ?_⟩
      rintro ⟨y, hy⟩
      exact h₂ _ (List.getElem_mem _) hy.symm

/-- The certificate of an address assignment `f`: the number `B + C` and, for each instruction,
the record `(f(Iᵢ), uᵢ, dᵢ)` of the module docstring. -/
private def certificateOf (i : CodeGenerationWithAddressExpressionsInstance)
    (f : Fin i.1.length → ℕ) : Certificate :=
  (i.2.1 + i.2.2.1, List.ofFn fun x =>
    (f x, f x + i.2.2.1 + (if i.1[x].1 = 2 then i.1[x].2.2 else 0),
      f x + i.2.2.1 + (if i.1[x].1 = 2 then i.1[x].2.2 else 0) -
        ((if i.1[x].1 = 3 then 0 else (List.ofFn f).getD i.1[x].2.1 0) +
          (if i.1[x].1 = 2 then 0 else i.1[x].2.2))))

/-- **Completeness.** A well-formed instance with a feasible assignment `f` passes the certificate
of `f`. -/
private theorem check_complete {i : CodeGenerationWithAddressExpressionsInstance}
    (hw : WellFormed i) {f : Fin i.1.length → ℕ} (hb : ∀ x, 1 ≤ f x ∧ f x ≤ i.2.2.2)
    (hmono : ∀ x y, x < y → f x < f y)
    (hc : ∀ x, (-(i.2.2.1 : ℤ) < (f x : ℤ) - addressValue i.1 f x ∧
          (f x : ℤ) - addressValue i.1 f x < (i.2.1 : ℤ)) ∨
        (f x + 1 ≤ i.2.2.2 ∧ f x + 1 ∉ Set.range f)) :
    check i (certificateOf i f) = true := by
  obtain ⟨g, B, C, M⟩ := i
  obtain ⟨hg, hB, hC, hM⟩ := hw
  dsimp only at hb hmono hc hg hB hC hM
  set R := (certificateOf (g, B, C, M) f).2 with hR
  have hlen : R.length = g.length := by simp [R, certificateOf]
  have hget : ∀ (x : ℕ) (hx : x < g.length), R[x]'(by rw [hlen]; exact hx) =
      (f ⟨x, hx⟩, f ⟨x, hx⟩ + C + (if g[x].1 = 2 then g[x].2.2 else 0),
        f ⟨x, hx⟩ + C + (if g[x].1 = 2 then g[x].2.2 else 0) -
          ((if g[x].1 = 3 then 0 else (List.ofFn f).getD g[x].2.1 0) +
            (if g[x].1 = 2 then 0 else g[x].2.2))) :=
    fun x hx => by simp [R, certificateOf]
  have hfst : ∀ y : Fin g.length, (R[y.1]'(by rw [hlen]; exact y.2)).1 = f y := fun y => by
    rw [hget y.1 y.2]
  have hmap : R.map Prod.fst = List.ofFn f := by
    simp [R, certificateOf, List.map_ofFn, Function.comp_def]
  have hnz : ∀ r ∈ R, r.1 ≠ 0 := by
    intro r hr
    simp only [R, certificateOf, List.mem_ofFn] at hr
    obtain ⟨y, rfl⟩ := hr
    exact Nat.one_le_iff_ne_zero.mp (hb y).1
  have hs : (certificateOf (g, B, C, M) f).1 = B + C := rfl
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, ← hR, hs]
  refine ⟨⟨⟨⟨⟨⟨List.all_eq_true.mpr fun e he => (addrOk_iff _ _).mpr (hg e he),
    Nat.pos_iff_ne_zero.mp hB⟩, Nat.pos_iff_ne_zero.mp hC⟩, Nat.pos_iff_ne_zero.mp hM⟩, trivial⟩,
    ?_⟩, hlen.symm, ?_⟩
  · rw [steps_iff hnz, hmap, List.isChain_iff_pairwise, List.pairwise_cons]
    refine ⟨fun v hv => ?_, List.pairwise_ofFn.mpr hmono⟩
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hv
    exact (hb y).1
  · rw [List.all_eq_true]
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hp
    have hx' : x < g.length := by rw [List.length_zip] at hx; omega
    have hex := hg _ (List.getElem_mem hx')
    have hcx := hc ⟨x, hx'⟩
    rw [addressValue_eq hlen hfst ⟨x, hx'⟩] at hcx
    simp only [Fin.getElem_fin, hmap] at hcx
    rw [List.getElem_zip, hget x hx']
    simp only [instrOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, hmap]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mp (hb ⟨x, hx'⟩).1, Nat.not_lt.mpr (hb ⟨x, hx'⟩).2⟩, ?_⟩
    rcases hcx with hone | ⟨htwo, hrange⟩
    · left
      obtain ⟨h₁, h₂, h₃⟩ := one_complete hex hone
      exact ⟨⟨⟨trivial, h₁⟩, h₂⟩, h₃⟩
    · right
      refine ⟨htwo, fun r hr => ?_⟩
      simp only [hR, certificateOf, List.mem_ofFn] at hr
      obtain ⟨y, rfl⟩ := hr
      exact fun h => hrange ⟨y, h.symm⟩

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of an instance, the certificate of an
assignment with values at most `M` has at most `16 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : CodeGenerationWithAddressExpressionsInstance} (hx : bitDecode x = some i)
    (f : Fin i.1.length → ℕ) (hf : ∀ y, f y ≤ i.2.2.2) :
    (bitEncode (certificateOf i f)).length ≤ 16 * (x.length + 1) ^ 2 := by
  obtain ⟨g, B, C, M⟩ := i
  obtain ⟨gp, r₁, rfl, hgp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Bp, r₂, rfl, hBp, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Cp, Mp, rfl, hCp, hMp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  dsimp only at f hf ⊢
  set N := (delimit gp ++ (delimit Bp ++ (delimit Cp ++ Mp))).length with hN
  have hlenN : gp.length + Bp.length + Cp.length + Mp.length ≤ N := by
    simp only [hN, List.length_append, length_delimit]
    omega
  have hP : ∀ p : List Bool, p.length ≤ N → decodeNat p < 2 ^ (N + 1) := fun p hp =>
    (Nat.size_le.mp (size_decodeNat_le p)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hB : B < 2 ^ (N + 1) := (Option.some.inj hBp : decodeNat Bp = B) ▸ hP Bp (by omega)
  have hC : C < 2 ^ (N + 1) := (Option.some.inj hCp : decodeNat Cp = C) ▸ hP Cp (by omega)
  have hM : M < 2 ^ (N + 1) := (Option.some.inj hMp : decodeNat Mp = M) ▸ hP Mp (by omega)
  have hsum := sum_le_of_decode (fun e : ℕ × ℕ × ℕ => e.2.2.size) (fun b e hb => by
    obtain ⟨tp, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
    obtain ⟨jp, kp, rfl, -, hk⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
    have := size_decodeNat_le kp
    rw [(Option.some.inj hk : decodeNat kp = e.2.2)] at this
    simp only [List.length_append, length_delimit]
    omega) hgp
  have hk : ∀ e ∈ g, e.2.2 < 2 ^ (N + 1) := fun e he => by
    have h1 : e.2.2.size ≤ gp.length :=
      (List.le_sum_of_mem (List.mem_map_of_mem he)).trans hsum
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn : g.length ≤ N :=
    (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hgp).trans (by omega)
  have hpow : 2 ^ (N + 3) = 4 * 2 ^ (N + 1) := by ring
  have hrec : ∀ r ∈ (certificateOf (g, B, C, M) f).2, (bitEncode r).length ≤ 5 * N + 17 := by
    intro r hr
    simp only [certificateOf, List.mem_ofFn] at hr
    obtain ⟨y, rfl⟩ := hr
    have hky : g[y].2.2 < 2 ^ (N + 1) := hk _ (List.getElem_mem y.2)
    have hfy := hf y
    have h₁ : f y < 2 ^ (N + 3) := by omega
    have h₂ : f y + C + (if g[y].1 = 2 then g[y].2.2 else 0) < 2 ^ (N + 3) := by
      split <;> omega
    have h₃ := (Nat.sub_le _ ((if g[y].1 = 3 then 0 else (List.ofFn f).getD g[y].2.1 0) +
      (if g[y].1 = 2 then 0 else g[y].2.2))).trans_lt h₂
    have s₁ := Nat.size_le.mpr h₁
    have s₂ := Nat.size_le.mpr h₂
    have s₃ := Nat.size_le.mpr h₃
    change (delimit (bitEncode (f y)) ++ bitEncode (_, _)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode]
    omega
  have hRl : (certificateOf (g, B, C, M) f).2.length = g.length := by simp [certificateOf]
  have hlist : (bitEncode (certificateOf (g, B, C, M) f).2).length ≤
      g.length * (2 * (5 * N + 17) + 1) := by
    change ((((certificateOf (g, B, C, M) f).2.map bitEncode).map delimit).flatten).length ≤ _
    rw [List.length_flatten, List.map_map, List.map_map]
    refine (List.sum_le_length_nsmul _ (2 * (5 * N + 17) + 1) fun v hv => ?_).trans ?_
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
      have := hrec r hr
      simp only [Function.comp_apply, length_delimit]
      omega
    · rw [List.length_map, hRl, smul_eq_mul]
  have hs := Nat.size_le.mpr (show B + C < 2 ^ (N + 3) by omega)
  have hm : g.length * (2 * (5 * N + 17) + 1) ≤ N * (10 * N + 35) := Nat.mul_le_mul hn (by omega)
  change (delimit (bitEncode (B + C)) ++ bitEncode (certificateOf (g, B, C, M) f).2).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.le_mul_self N]

/-- **CODE GENERATION WITH ADDRESS EXPRESSIONS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem codeGenerationWithAddressExpressions_mem_NP :
    codeGenerationWithAddressExpressionsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CodeGenerationWithAddressExpressionsInstance) x with
  | none => simp [codeGenerationWithAddressExpressionsDec, hx, verify]
  | some i =>
    simp only [codeGenerationWithAddressExpressionsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, f, hb, -, hmono, hc⟩
      refine ⟨bitEncode (certificateOf i f), ?_, ?_⟩
      · simpa using length_certificateOf_le hx f fun y => (hb y).2
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hb hmono hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressions
