/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# NON-TAUTOLOGY OF 3DNF belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO8] NON-TAUTOLOGY, comment: remains
NP-complete for `E` in disjunctive normal form with three literals per disjunct;
S. A. Cook, "The complexity of theorem-proving procedures", Proceedings of the 3rd Annual ACM
Symposium on Theory of Computing (1971), 151-158, doi:10.1145/800157.805047.
-/
module

public import CSLibExt.Complexity.NPComplete.NonTautology3DnfDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# NON-TAUTOLOGY OF 3DNF belongs to NP

A certificate is a list `T` of variables: the assignment that sets `u_v` to true exactly when
`v ∈ T`. The check `check i T` asks that the instance is well formed and that every disjunct has a
literal that this assignment makes false, so that it makes the whole expression false.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance whose
  expression is not a tautology, and a well-formed instance whose expression some assignment `σ`
  makes false passes the certificate that lists the variables of the literals of the expression
  that `σ` sets to true, which has at most `(|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `nonTautology3Dnf_mem_NP`: NON-TAUTOLOGY OF 3DNF belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NonTautology3Dnf

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.KeyTheorems.KarpLuby (dnfSat)

/-! ### The check on decoded instances -/

/-- The certificate: the variables that the assignment sets to true. -/
private abbrev Certificate := List ℕ

/-- The literal `l = (v, b)` is false under the assignment that sets exactly the variables of `T`
to true. -/
private def litFalse (T : Certificate) (l : ℕ × Bool) : Bool :=
  (T.any fun v => decide (v = l.1)) != l.2

/-- A disjunct has three literals, each naming one of `u₀, …, u_{n-1}`, and one of them is false
under the assignment of `T`. -/
private def termOk (n : ℕ) (T : Certificate) (t : List (ℕ × Bool)) : Bool :=
  decide (t.length = 3) && t.all (fun l => decide (l.1 < n)) && t.any (litFalse T)

/-- The check of a certificate against a decoded instance. -/
private def check (i : NonTautology3DnfInstance) (T : Certificate) : Bool :=
  decide (0 < i.2.length) && i.2.all (termOk i.1 T)

/-- **Soundness.** A passing certificate gives a well-formed instance whose expression is not a
tautology. -/
private theorem check_sound {i : NonTautology3DnfInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ NonTautology3DnfFeasible i := by
  obtain ⟨n, φ⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hne, hterms⟩ := h
  simp only [termOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    at hterms
  refine ⟨⟨List.ne_nil_of_length_pos hne, fun t ht => ⟨(hterms t ht).1.1, (hterms t ht).1.2⟩⟩,
    fun v => T.any fun w => decide (w = v), ?_⟩
  rintro ⟨t, ht, hsat⟩
  obtain ⟨l, hl, hfalse⟩ := (hterms t ht).2
  simp only [litFalse, bne_iff_ne, ne_eq] at hfalse
  exact hfalse (hsat l hl)

/-- The certificate of an assignment `σ`: the variables of the literals of `φ` that `σ` sets to
true. -/
private def certificateOf (φ : List (List (ℕ × Bool))) (σ : ℕ → Bool) : Certificate :=
  φ.flatMap fun t => (t.filter fun l => σ l.1).map Prod.fst

private theorem mem_certificateOf {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} {v : ℕ} :
    v ∈ certificateOf φ σ ↔ σ v = true ∧ ∃ t ∈ φ, ∃ l ∈ t, l.1 = v := by
  simp only [certificateOf, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨t, ht, l, ⟨hl, hσ⟩, rfl⟩
    exact ⟨hσ, t, ht, l, hl, rfl⟩
  · rintro ⟨hσ, t, ht, l, hl, rfl⟩
    exact ⟨t, ht, l, ⟨hl, hσ⟩, rfl⟩

/-- On a variable of a literal of `φ`, the assignment of the certificate of `σ` is `σ`. -/
private theorem any_certificateOf {φ : List (List (ℕ × Bool))} {σ : ℕ → Bool} {t l}
    (ht : t ∈ φ) (hl : l ∈ t) :
    ((certificateOf φ σ).any fun v => decide (v = l.1)) = σ l.1 := by
  cases hσ : σ l.1 with
  | true =>
    rw [List.any_eq_true]
    exact ⟨l.1, mem_certificateOf.mpr ⟨hσ, t, ht, l, hl, rfl⟩, by simp⟩
  | false =>
    rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨v, hv, hvl⟩
    rw [decide_eq_true_eq] at hvl
    subst hvl
    rw [(mem_certificateOf.mp hv).1] at hσ
    exact Bool.noConfusion hσ

/-- **Completeness.** A well-formed instance whose expression an assignment `σ` makes false passes
the certificate of `σ`. -/
private theorem check_complete {i : NonTautology3DnfInstance} (hw : WellFormed i) {σ : ℕ → Bool}
    (hσ : ¬ dnfSat σ i.2) : check i (certificateOf i.2 σ) = true := by
  obtain ⟨n, φ⟩ := i
  obtain ⟨hne, hterms⟩ := hw
  dsimp only at hσ hne hterms ⊢
  simp only [dnfSat, not_exists, not_and, not_forall] at hσ
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨List.length_pos_iff.mpr hne, fun t ht => ?_⟩
  simp only [termOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
  refine ⟨⟨(hterms t ht).1, (hterms t ht).2⟩, ?_⟩
  obtain ⟨l, hl, hfalse⟩ := hσ t ht
  refine ⟨l, hl, ?_⟩
  rw [litFalse, any_certificateOf ht hl, bne_iff_ne]
  exact hfalse

/-! ### The check on raw bit strings -/

/-- The literal `l` names a variable below `N`, read on `delimit N ++ l`. -/
private def litOkRaw (N l : List Bool) : Bool :=
  decide (decodeNat (firstFrame l) < decodeNat N)

/-- Two binary naturals are equal, read on `delimit u ++ v`. -/
private def natEqRaw (u v : List Bool) : Bool :=
  decide (decodeNat v = decodeNat u)

/-- The literal `l` is false under the assignment of the certificate `W`, read on
`delimit W ++ l`. -/
private def litFalseRaw (W l : List Bool) : Bool :=
  anyF natEqRaw (firstFrame l) W != (afterFrame l).headD false

/-- A disjunct `t`, read on `delimit (delimit N ++ W) ++ t`. -/
private def termOkRaw (c t : List Bool) : Bool :=
  frameCountEq (bitEncode (3 : ℕ)) t && allF litOkRaw (firstFrame c) t &&
    anyF litFalseRaw (afterFrame c) t

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  frameLt [] (afterFrame x) && allF termOkRaw (delimit (firstFrame x) ++ w) (afterFrame x)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := NonTautology3DnfInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem litOkRaw_eq (N l : List Bool) {lit : ℕ × Bool} (hl : bitDecode l = some lit) :
    litOkRaw N l = decide (lit.1 < decodeNat N) := by
  obtain ⟨v, b⟩ := lit
  obtain ⟨hv, -⟩ := decode_pair_fields hl
  simp only [litOkRaw, decodeNat_eq_of_decode hv]

private theorem litFalseRaw_eq (W l : List Bool) {T : Certificate} {lit : ℕ × Bool}
    (hW : bitDecode W = some T) (hl : bitDecode l = some lit) :
    litFalseRaw W l = litFalse T lit := by
  obtain ⟨v, b⟩ := lit
  obtain ⟨hv, hb⟩ := decode_pair_fields hl
  simp only [litFalseRaw, litFalse, bool_eq_of_decode hb, List.headD_cons]
  rw [anyF_decode hW]
  intro u w hu
  rw [natEqRaw, decodeNat_eq_of_decode hu, decodeNat_eq_of_decode hv]

private theorem termOkRaw_eq (N W t : List Bool) {T : Certificate} {term : List (ℕ × Bool)}
    (hW : bitDecode W = some T) (ht : bitDecode t = some term) :
    termOkRaw (delimit N ++ W) t = termOk (decodeNat N) T term := by
  simp only [termOkRaw, termOk, firstFrame_delimit, afterFrame_delimit, frameCountEq_decode ht,
    decodeNat_eq_of_decode (bitDecode_bitEncode (3 : ℕ))]
  rw [allF_decode ht (fun l lit hl => litOkRaw_eq N l hl),
    anyF_decode ht (fun l lit hl => litFalseRaw_eq W l hW hl)]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : NonTautology3DnfInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨n, φ⟩ := i
  obtain ⟨hN, hφ⟩ := decode_pair_fields hx
  simp only [checkRaw, check, frameLt_decode hφ]
  rw [allF_decode hφ (fun t term ht => termOkRaw_eq _ w t hw ht), decodeNat_eq_of_decode hN]
  rfl

private theorem verify_of_decode {x w : List Bool} {i : NonTautology3DnfInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := NonTautology3DnfInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLitOk : IsPolyTime fun s => litOkRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (hA.comp hF) hF
  have hNatEq : IsPolyTime fun s => natEqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hLitFalse : IsPolyTime fun s => litFalseRaw (firstFrame s) (afterFrame s) :=
    combine bne (polyAnyF hNatEq (hA.comp hF) hF) (polyHead (hA.comp hA))
  have hTerm : IsPolyTime fun s => termOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameCountEq (polyConst _) hA)
      (polyAllF hLitOk (hF.comp hF) hA)) (polyAnyF hLitFalse (hF.comp hA) hA)
  exact combine Bool.and (polyFrameLt (polyConst []) (hX.comp hA))
    (polyAllF hTerm (polyPack (hX.comp hF) hW) (hX.comp hA))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable NonTautology3DnfInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_bool)))
  have hcert : PolyDecodable Certificate := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_certificateOf_le (φ : List (List (ℕ × Bool))) (σ : ℕ → Bool) :
    (certificateOf φ σ).length ≤ (φ.map List.length).sum := by
  induction φ with
  | nil => simp [certificateOf]
  | cons t φ ih =>
    have := List.length_filter_le (fun l : ℕ × Bool => σ l.1) t
    simp only [certificateOf, List.flatMap_cons, List.length_append, List.length_map,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate of
any assignment is at most `(|x| + 1)²` bits long. -/
private theorem length_certificateOf_le_of_decode {x : List Bool} {i : NonTautology3DnfInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (σ : ℕ → Bool) :
    (bitEncode (certificateOf i.2 σ)).length ≤ (x.length + 1) ^ 2 := by
  obtain ⟨n, φ⟩ := i
  obtain ⟨Np, D, rfl, hNp, hD⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only
  have hcount : (certificateOf φ σ).length ≤ D.length :=
    (length_certificateOf_le φ σ).trans (sum_le_of_decode List.length
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hD)
  have hsize : ∀ v ∈ certificateOf φ σ, v.size ≤ n.size := by
    intro v hv
    obtain ⟨-, t, ht, l, hl, rfl⟩ := mem_certificateOf.mp hv
    exact Nat.size_le_size ((hw.2 t ht).2 l hl).le
  have hl := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ _ hsize
  have hsn := size_decodeNat_le Np
  rw [en] at hsn
  have h₁ : (certificateOf φ σ).length * (2 * n.size + 1) ≤ D.length * (2 * Np.length + 3) :=
    Nat.mul_le_mul hcount (by omega)
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **NON-TAUTOLOGY OF 3DNF belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem nonTautology3Dnf_mem_NP :
    nonTautology3DnfDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨(Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := NonTautology3DnfInstance) x with
  | none =>
    simp [nonTautology3DnfDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [nonTautology3DnfDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hσ⟩
      refine ⟨bitEncode (certificateOf i.2 σ), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw σ
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hσ
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.NonTautology3Dnf
