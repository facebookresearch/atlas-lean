/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebrasDefs
import CSLibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras.Internal.Certificate
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Computability.BinaryNatEncoding

/-!
# MATCHING FOR FINITELY PRESENTED ALGEBRAS belongs to NP

Membership in `Cslib.Complexity.NP` is witnessed by a certificate consisting of:

1. a bottom-up subterm DAG over ground subterms (with explicit operator indices and child indices
   so binary generator counts never expand in unary);
2. prefix parse tables for each defining relation pair and for the ground target expression;
3. a parse table for the pattern expression assigning each variable occurrence a consistent DAG
   node and each operator node a DAG node congruent to the corresponding operator application;
4. a sequence of congruence-closure merge steps from distinct initial classes to a final class
   table in which the pattern root and target root share a class.

The verifier is the Boolean check `Internal.check` on the decoded instance and certificate, and the
shared theorem `mem_NP_of_polyRaw` handles bit strings. An instance that is well formed and feasible
(`WellFormed` and `UnificationForFinitelyPresentedAlgebrasFeasible`) has an accepted certificate of
encoded length at most `580 * (N + 1) ^ 4`, where `N` is the length of the canonical encoding of
the instance. This certificate and verifier construction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras

open MetaMathlibExt BitstringEncoding
open UnificationForFinitelyPresentedAlgebras (UnificationForFinitelyPresentedAlgebrasFeasible)
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (PolyDecodable polyDecodable_nat polyDecodable_prod polyDecodable_list)
open MetaMathlibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras.Internal

/-! ### The decoded check is polynomial-time

The next four equations state parts of the check without pattern matching on lists. -/

attribute [local fun_prop] PolyRaw.zip PolyRaw.tail

private theorem isIndexed_eq {β : Type} (m : ℕ) (L : List (ℕ × β)) :
    isIndexed m L = (decide (L.length = m) && !L.isEmpty &&
      decide (L.map Prod.fst = List.range L.length)) := by
  have h : L.map Prod.fst = List.range L.length ↔ ∀ (k : ℕ) (hk : k < L.length), L[k].1 = k := by
    simp [List.ext_getElem_iff]
  rw [Bool.eq_iff_iff, isIndexed_iff]
  simp [h, List.length_pos_iff, and_assoc]

private theorem sliceOk_eq (P : List ParseEntry) (e : ParseEntry) :
    sliceOk P e = (decide (e.1 < e.2.1) && !decide ((P.headD (0, 0, [], 0)).2.1 < e.2.1) &&
      if e.2.2.1.isEmpty then decide (e.1 + 1 = e.2.1)
      else decide (e.1 + 1 = e.2.2.1.headD 0) &&
        (e.2.2.1.zip (e.2.2.1.tail ++ [e.2.1])).all fun p =>
          decide (p.1 < P.length) && decide ((P.getD p.1 (0, 0, [], 0)).2.1 = p.2)) := by
  obtain ⟨p, ep, _ | ⟨c, cs⟩, n⟩ := e <;> rfl

private theorem strictDec_eq (c : List ℕ) :
    strictDec c = (c.zip (c.tail ++ [0])).all fun p => decide (p.2 < p.1) := by
  cases c <;> rfl

private theorem checkCongruence_eq (D : List DagNode)
    (PΓ : List (List ParseEntry × List ParseEntry)) (steps : List MergeStep) (cFinal : List ℕ) :
    checkCongruence D PΓ steps cFinal =
      (decide ((if steps.isEmpty then cFinal else (steps.headD ([], 0, 0)).1).length = D.length) &&
        strictDec (if steps.isEmpty then cFinal else (steps.headD ([], 0, 0)).1) &&
        (steps.zip (steps.tail ++ [(cFinal, (0, 0))])).all fun p => stepOk D PΓ p.1 p.2) := by
  cases steps <;> rfl

private theorem polyRaw_check : PolyRaw fun z : Inst × Cert => check z.1 z.2 := by
  have hdag (g : ℕ) (ops : List ℕ) : dagNodeOk g ops = fun n => _ :=
    funext fun _ => dagNodeOk.eq_1 ..
  have hne : ∀ a b : Bool, (a != b) = !decide (a = b) := by decide
  simp only [check, checkDag, hdag, hne, checkGroundParse, groundEntryOk, checkPattern, patEntryOk,
    varConsistent, checkCongruence_eq, stepOk, axiomHit, congHit, strictDec_eq, sliceOk_eq,
    isIndexed_eq, hasVar, decide_eq_true_eq]
  fun_prop

/-! ### Polynomial certificate size bound -/

private theorem size_le_of_le {a L : ℕ} (h : a ≤ L) : a.size ≤ L + 1 :=
  Nat.size_le.mpr (h.trans_lt (L.lt_succ_self.trans Nat.lt_two_pow_self))

-- A list of at most `L` elements, each with an encoding of length at most `B`, has an encoding of
-- length at most `L * (2 * B + 1)`.
private theorem list_encode_le {α : Type} [BitstringEncoding α] {as : List α} {L B : ℕ}
    (hlen : as.length ≤ L) (h : ∀ a ∈ as, (bitEncode a).length ≤ B) :
    (bitEncode as).length ≤ L * (2 * B + 1) :=
  (PolyRaw.length_encode_list_le as B h).trans (Nat.mul_le_mul_right _ hlen)

-- A list of at most `L` numbers, each at most `L`, has an encoding of length at most
-- `3 * (L + 1) ^ 2`.
private theorem natList_encode_le {c : List ℕ} {L : ℕ} (hlen : c.length ≤ L)
    (h : ∀ a ∈ c, a ≤ L) : (bitEncode c).length ≤ 3 * (L + 1) ^ 2 := by
  have := list_encode_le hlen fun a ha =>
    (BinaryNatEncoding.length_bitEncode a).trans_le (size_le_of_le (h a ha))
  nlinarith

-- Let `T ≤ L`. A parse table with at most `T` entries, in each of which all numbers and the number
-- of children are at most `T`, has an encoding of length at most `29 * (L + 1) ^ 3`.
private theorem parse_encode_le {P : List ParseEntry} {T L : ℕ} (hT : T ≤ L) (hlen : P.length ≤ T)
    (h : ∀ e ∈ P, e.1 ≤ T ∧ e.2.1 ≤ T ∧ e.2.2.1.length ≤ T ∧ (∀ c ∈ e.2.2.1, c ≤ T) ∧
      e.2.2.2 ≤ T) : (bitEncode P).length ≤ 29 * (L + 1) ^ 3 := by
  have := list_encode_le (hlen.trans hT) (B := 14 * (L + 1) ^ 2) fun e he => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h e he
    have hp := size_le_of_le (h1.trans hT)
    have hep := size_le_of_le (h2.trans hT)
    have hc := natList_encode_le (h3.trans hT) fun c hc => (h4 c hc).trans hT
    have hn := size_le_of_le (h5.trans hT)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    nlinarith
  nlinarith

-- The number of operators, the number of relations, the total number of tokens and the binary
-- length of the value of each token of an instance are at most the length of its encoding.
private theorem inst_bounds (i : Inst) :
    let N := (bitEncode i).length
    i.2.1.length ≤ N ∧ i.2.2.1.length ≤ N ∧
    (i.2.2.1.map fun p => p.1.length + p.2.length).sum + i.2.2.2.2.1.length +
      i.2.2.2.2.2.length ≤ N ∧
    ∀ tok ∈ (i.2.2.1.flatMap fun p => p.1 ++ p.2) ++ i.2.2.2.2.1 ++ i.2.2.2.2.2,
      tok.2.size ≤ N := by
  obtain ⟨g, ops, rawΓ, v, rawX, rawY⟩ := i
  have hops := PolyRaw.length_le_encode_list ops
  have hr := PolyRaw.length_le_encode_list rawΓ
  have hX := PolyRaw.length_le_encode_list rawX
  have hY := PolyRaw.length_le_encode_list rawY
  have hΓ := FrameLoop.sum_le_of_decode
    (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => p.1.length + p.2.length) (fun b p hb => by
      obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := decoded_pair_parts hb
      have := decoded_list_length_le h₁
      have := decoded_list_length_le h₂
      simp only [List.length_append, length_delimit]
      omega) (bitDecode_bitEncode rawΓ)
  have htok {l : List Tok} {t : Tok} (ht : t ∈ l) : t.2.size ≤ (bitEncode l).length := by
    have := PolyRaw.length_encode_mem_le ht
    rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode t.2] at this
    omega
  simp only [PolyRaw.length_encode_prod]
  refine ⟨by omega, by omega, by omega, fun t ht => ?_⟩
  simp only [List.mem_append, List.mem_flatMap] at ht
  rcases ht with (⟨p, hp, ht⟩ | ht) | ht
  · have := PolyRaw.length_encode_mem_le hp
    rw [PolyRaw.length_encode_prod] at this
    rcases ht with ht | ht <;> · have := htok ht; omega
  · have := htok ht; omega
  · have := htok ht; omega

-- If `i` is well formed and feasible, then some certificate passes the check and has an encoding of
-- length at most `580 * (N + 1) ^ 4`, where `N` is the length of the encoding of `i`.
private theorem exists_cert {i : Inst} (hw : WellFormed i)
    (hf : UnificationForFinitelyPresentedAlgebrasFeasible i) :
    ∃ cert : Cert, check i cert = true ∧
      (bitEncode cert).length ≤ 580 * ((bitEncode i).length + 1) ^ 4 := by
  obtain ⟨cert, hchk, hb⟩ := check_complete hw hf
  refine ⟨cert, hchk, ?_⟩
  obtain ⟨hops, hΓ, hT, htok⟩ := inst_bounds i
  obtain ⟨g, ops, rawΓ, v, rawX, rawY⟩ := i
  obtain ⟨⟨dagSize, D⟩, PΓ, Ptgt, Qpat, steps, cFinal⟩ := cert
  dsimp only at hb hops hΓ hT htok
  obtain ⟨hds, hDlen, hD, hPΓlen, hPΓsum, hPΓ, hPtlen, hPt, hQlen, hQ, hstlen, hst, hcflen,
    hcf⟩ := hb
  generalize (bitEncode (α := Inst) _).length = L at *
  generalize (rawΓ.map fun p => p.1.length + p.2.length).sum + rawX.length + rawY.length = T at *
  have hD' := list_encode_le (hDlen.trans hT) (B := 12 * (L + 1) ^ 2) fun d hd => by
    obtain ⟨h1, h2, h3, h4, t, ht, h5⟩ := hD d hd
    have hidx := size_le_of_le (h1.trans hT)
    have hop := size_le_of_le (h2.trans hops)
    have hc := natList_encode_le (h3.trans hT) fun c hc => (h4 c hc).trans hT
    have hsym := h5 ▸ htok t ht
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    nlinarith
  have hPΓ' := list_encode_le (hPΓlen.trans_le hΓ) (B := 88 * (L + 1) ^ 3) fun p hp => by
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := fun p => p.1.length + p.2.length) hp)
    have h1 := parse_encode_le hT (by omega) (hPΓ p hp).1
    have h2 := parse_encode_le hT (by omega) (hPΓ p hp).2
    rw [PolyRaw.length_encode_prod]
    nlinarith [Nat.one_le_pow 3 (L + 1) (by omega)]
  have hst' := list_encode_le (hstlen.trans hT) (B := 11 * (L + 1) ^ 2) fun s hs => by
    obtain ⟨h1, h2, h3, h4⟩ := hst s hs
    have hc := natList_encode_le (h1.trans hT) fun c hc => (h2 c hc).trans hT
    have ha := size_le_of_le (h3.trans hT)
    have hb := size_le_of_le (h4.trans hT)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    nlinarith
  have hPt' := parse_encode_le hT hPtlen hPt
  have hQ' := parse_encode_le hT hQlen hQ
  have hcf' := natList_encode_le (hcflen.trans hT) fun a ha => (hcf a ha).trans hT
  have hds' := size_le_of_le (hds.trans_le (hDlen.trans hT))
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-! ### Membership in NP -/

/-- **MATCHING FOR FINITELY PRESENTED ALGEBRAS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem matchingForFinitelyPresentedAlgebras_mem_NP :
    matchingForFinitelyPresentedAlgebrasDec ∈ Cslib.Complexity.NP := by
  have prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
      (a : PolyCanonical α ∧ PolyDecodable α) (b : PolyCanonical β ∧ PolyDecodable β) :
      PolyCanonical (α × β) ∧ PolyDecodable (α × β) :=
    ⟨polyCanonical_prod a.1 b.1, polyDecodable_prod a.2 b.2⟩
  have list {α : Type} [BitstringEncoding α] (a : PolyCanonical α ∧ PolyDecodable α) :
      PolyCanonical (List α) ∧ PolyDecodable (List α) :=
    ⟨polyCanonical_list a.1, polyDecodable_list a.2⟩
  have hN := And.intro polyCanonical_nat polyDecodable_nat
  have hT := list (prod hN hN)
  have hP := list (prod hN (prod hN (prod (list hN) hN)))
  have hInst : PolyCanonical Inst ∧ PolyDecodable Inst :=
    prod hN (prod (list hN) (prod (list (prod hT hT)) (prod hN (prod hT hT))))
  have hCert : PolyCanonical Cert ∧ PolyDecodable Cert :=
    prod (prod hN (list (prod hN (prod hN (prod hN (list hN))))))
      (prod (list (prod hP hP)) (prod hP (prod hP
        (prod (list (prod (list hN) (prod hN hN))) (list hN)))))
  refine mem_NP_of_polyRaw hInst.1 hInst.2 hCert.1 hCert.2
    (P := fun i => WellFormed i ∧ UnificationForFinitelyPresentedAlgebrasFeasible i)
    (fun x => ?_) polyRaw_check (fun _ _ => check_sound)
    (Polynomial.C 580 * (Polynomial.X + 1) ^ 4) fun i h => ?_
  · cases hx : bitDecode (α := Inst) x <;> simp [matchingForFinitelyPresentedAlgebrasDec, hx]
  · simpa using exists_cert h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras
