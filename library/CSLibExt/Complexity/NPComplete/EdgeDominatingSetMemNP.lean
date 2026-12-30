/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeDominatingSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# EDGE DOMINATING SET belongs to NP

A certificate for an instance `(n, E, K)` is a list `D` of edges. The check `check i D` asks that
`D` has at most `K` entries, that every entry of `D` is an entry of `E`, and that every entry of
`E` shares an endpoint with some entry of `D`. Well-formedness of the instance is left to the
GRAPH COLORING check `GraphColoring.Verification.gcCheck` on the instance `(n, E, n)`, with the
edge list `E` itself as the colors of the endpoints: on `n` vertices, giving each vertex its own
number as its color is a proper coloring.

* `check_sound`, `check_complete`: on a well-formed instance, a passing certificate gives a
  dominating sublist of `E` with at most `K` entries (the entries of `E` that occur in `D`), and a
  dominating sublist of `E` with at most `K` entries passes the check. On an encoding `x` of a
  well-formed instance, every sublist of `E` has an encoding of at most `9 (|x| + 1)²` bits
  (`length_bitEncode_le`).
* `gcCheck_reduce`: on a decoded instance, the GRAPH COLORING check passes exactly when the
  instance is well formed.
* `verify`: the checks on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  the raw check to `check`.
* `edgeDominatingSet_mem_NP`: EDGE DOMINATING SET belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyPair unframeBits polyBlocks
  unframeBits_encode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- Two edges meet: an entry of `d` equals an entry of `e`. -/
private def meets (d e : ℕ × ℕ) : Bool :=
  decide (d.1 = e.1) || decide (d.1 = e.2) || decide (d.2 = e.1) || decide (d.2 = e.2)

/-- The check of a list `D` of edges against a decoded instance `(n, E, K)`: `D` has at most `K`
entries, each entry of `D` is an entry of `E`, and each entry of `E` meets some entry of `D`. -/
private def check (i : EdgeDominatingSetInstance) (D : List (ℕ × ℕ)) : Bool :=
  !decide (i.2.2 < D.length) &&
    D.all (fun d => i.2.1.any fun e => decide (e.1 = d.1) && decide (e.2 = d.2)) &&
    i.2.1.all fun e => D.any fun d => meets d e

/-- **Soundness.** On a well-formed instance, a passing certificate `D` makes the instance
feasible: the entries of `E` that occur in `D` form a dominating sublist with at most `K`
entries. -/
private theorem check_sound {i : EdgeDominatingSetInstance} {D : List (ℕ × ℕ)}
    (hw : WellFormed i) (h : check i D = true) : EdgeDominatingSetFeasible i := by
  obtain ⟨n, E, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hmem⟩, hdom⟩ := h
  have hsub : ∀ d ∈ D, d ∈ E := fun d hd => by
    obtain ⟨e, he, h₁, h₂⟩ := hmem d hd
    rwa [← Prod.ext h₁ h₂]
  refine ⟨E.filter (fun e => decide (e ∈ D)), List.filter_sublist, ?_, fun e he => ?_⟩
  · have hs : E.filter (fun e => decide (e ∈ D)) ⊆ D := fun e he => by
      simpa using (List.mem_filter.1 he).2
    exact ((hw.1.filter _).subperm hs).length_le.trans hlen
  · obtain ⟨d, hd, hm⟩ := hdom e he
    refine ⟨d, List.mem_filter.2 ⟨hsub d hd, by simpa using hd⟩, ?_⟩
    simpa [meets, or_assoc] using hm

/-- **Completeness.** A sublist `D` of `E` with at most `K` entries that meets every entry of `E`
passes the check. -/
private theorem check_complete {i : EdgeDominatingSetInstance} {D : List (ℕ × ℕ)}
    (hsub : D.Sublist i.2.1) (hlen : D.length ≤ i.2.2)
    (hdom : ∀ e ∈ i.2.1, ∃ d ∈ D, d.1 = e.1 ∨ d.1 = e.2 ∨ d.2 = e.1 ∨ d.2 = e.2) :
    check i D = true := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  refine ⟨⟨hlen, fun d hd => ⟨d, hsub.subset hd, rfl, rfl⟩⟩, fun e he => ?_⟩
  obtain ⟨d, hd, h⟩ := hdom e he
  exact ⟨d, hd, by simpa [meets, or_assoc] using h⟩

/-! ### The check on raw bit strings -/

/-- A pair `e` equal to the pair `d`, read on `delimit d ++ e`. -/
private def pairEqRaw (d e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame d)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame d))

/-- A pair `d` equal to some frame of `E`, read on `delimit E ++ d`. -/
private def memRaw (E d : List Bool) : Bool :=
  anyF pairEqRaw d E

/-- An edge `d` meeting the edge `e`, read on `delimit e ++ d`. -/
private def meetsRaw (e d : List Bool) : Bool :=
  decide (decodeNat (firstFrame d) = decodeNat (firstFrame e)) ||
    decide (decodeNat (firstFrame d) = decodeNat (afterFrame e)) ||
    decide (decodeNat (afterFrame d) = decodeNat (firstFrame e)) ||
    decide (decodeNat (afterFrame d) = decodeNat (afterFrame e))

/-- An edge `e` that some frame of `D` meets, read on `delimit D ++ e`. -/
private def domRaw (D e : List Bool) : Bool :=
  anyF meetsRaw e D

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  !frameLt (afterFrame (afterFrame x)) w && allF memRaw (firstFrame (afterFrame x)) w &&
    allF domRaw w (firstFrame (afterFrame x))

private theorem pairEqRaw_eq {d e : List Bool} {a b : ℕ × ℕ} (hd : bitDecode d = some a)
    (he : bitDecode e = some b) :
    pairEqRaw d e = (decide (b.1 = a.1) && decide (b.2 = a.2)) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨hd₁, hd₂⟩ := decode_pair_fields hd
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  have ed₁ : decodeNat (firstFrame d) = a₁ := Option.some.inj hd₁
  have ed₂ : decodeNat (afterFrame d) = a₂ := Option.some.inj hd₂
  have ee₁ : decodeNat (firstFrame e) = b₁ := Option.some.inj he₁
  have ee₂ : decodeNat (afterFrame e) = b₂ := Option.some.inj he₂
  simp only [pairEqRaw, ed₁, ed₂, ee₁, ee₂]

private theorem memRaw_eq {Ew d : List Bool} {E : List (ℕ × ℕ)} {a : ℕ × ℕ}
    (hE : bitDecode Ew = some E) (hd : bitDecode d = some a) :
    memRaw Ew d = E.any fun b => decide (b.1 = a.1) && decide (b.2 = a.2) := by
  unfold memRaw
  exact anyF_decode hE fun e b he => pairEqRaw_eq hd he

private theorem meetsRaw_eq {e d : List Bool} {b a : ℕ × ℕ} (he : bitDecode e = some b)
    (hd : bitDecode d = some a) : meetsRaw e d = meets a b := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨hd₁, hd₂⟩ := decode_pair_fields hd
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  have ed₁ : decodeNat (firstFrame d) = a₁ := Option.some.inj hd₁
  have ed₂ : decodeNat (afterFrame d) = a₂ := Option.some.inj hd₂
  have ee₁ : decodeNat (firstFrame e) = b₁ := Option.some.inj he₁
  have ee₂ : decodeNat (afterFrame e) = b₂ := Option.some.inj he₂
  simp only [meetsRaw, meets, ed₁, ed₂, ee₁, ee₂]

private theorem domRaw_eq {Dw e : List Bool} {D : List (ℕ × ℕ)} {b : ℕ × ℕ}
    (hD : bitDecode Dw = some D) (he : bitDecode e = some b) :
    domRaw Dw e = D.any fun a => meets a b := by
  unfold domRaw
  exact anyF_decode hD fun d a hd => meetsRaw_eq he hd

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : EdgeDominatingSetInstance}
    {D : List (ℕ × ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some D) :
    checkRaw x w = check i D := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨-, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hEK
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  simp only [checkRaw, check]
  rw [frameLt_decode hw, eK, allF_decode hw (fun d a hd => memRaw_eq hE hd),
    allF_decode hE (fun e b he => domRaw_eq hw he)]

/-! ### Well-formedness through the GRAPH COLORING check -/

-- Glue to the GRAPH COLORING check: the instance `(n, E, n)`, read on a raw instance `(n, E, K)`,
-- with the edge list `E` itself as the certificate. Membership proofs of other graph problems
-- with this instance format can check well-formedness with the same glue; it is kept private so
-- that such copies can be folded into one shared lemma.

/-- The GRAPH COLORING instance `(n, E, n)`, read on a raw instance `(n, E, K)`. -/
private def reduce (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

/-- A well-formed edge list on `n` vertices passes the GRAPH COLORING check with `n` colors when
each endpoint takes its own number as its color. -/
private theorem ok_self {n K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, K)) :
    GraphColoring.Verification.ok n n E E = true := by
  obtain ⟨hnd, hwf⟩ := hw
  have hr : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using GraphColoring.Verification.recs_map E id
  simp only [GraphColoring.Verification.ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq, List.all_eq_true]
  refine ⟨⟨⟨trivial, em _⟩, fun r hr' => ?_⟩, ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁, h₂, h₃, -⟩ := hwf e he
    rw [GraphColoring.Verification.single_iff]
    exact ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
  · rw [GraphColoring.Verification.allPairs_iff, List.pairwise_map]
    refine hnd.imp_of_mem fun {e e'} he he' hne => ?_
    rw [GraphColoring.Verification.pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hwf e' he').2.2.2 ?_, id, id, id, id⟩
    rwa [show (e'.2, e'.1) = e from Prod.ext h.1.symm h.2.symm]

/-- On a decoded instance, the GRAPH COLORING check of `(n, E, n)` with the certificate `E`
passes exactly when the instance is well formed. -/
private theorem gcCheck_reduce {x : List Bool} {i : EdgeDominatingSetInstance}
    (hx : bitDecode x = some i) :
    GraphColoring.Verification.gcCheck (reduce x) (firstFrame (afterFrame x)) = true ↔
      WellFormed i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hn, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hEK
  have hr : bitDecode (α := GraphColoring.GraphColoringInstance) (reduce x) = some (n, E, n) := by
    simp [reduce, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, hn, hE]
  simp only [GraphColoring.Verification.gcCheck, hr, hE]
  exact ⟨fun h => (GraphColoring.Verification.sound h).1, ok_self⟩

/-! ### The verifier -/

/-- **The verifier.** The instance and the certificate decode, the instance is well formed, and
the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := EdgeDominatingSetInstance) q.1).isSome &&
    (bitDecode (α := List (ℕ × ℕ)) q.2).isSome &&
    GraphColoring.Verification.gcCheck (reduce q.1) (firstFrame (afterFrame q.1)) &&
    checkRaw q.1 q.2

private theorem verify_of_decode {x w : List Bool} {i : EdgeDominatingSetInstance}
    {D : List (ℕ × ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some D) :
    verify (x, w) = true ↔ WellFormed i ∧ check i D = true := by
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    checkRaw_eq hx hw, gcCheck_reduce hx]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hMem : IsPolyTime fun s => memRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hPair hA hF
  have hMeets : IsPolyTime fun s => meetsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (combine Bool.or
      (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hF) (hF.comp hA)))
      (polyNatEq (hA.comp hA) (hF.comp hF))) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hDom : IsPolyTime fun s => domRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hMeets hA hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (polyNotB (polyFrameLt hK hW))
    (polyAllF hMem hE hW)) (polyAllF hDom hW hE)

private theorem polyReduce : IsPolyTime reduce :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable EdgeDominatingSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable (List (ℕ × ℕ)) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hgc := (polyPair (hX.comp polyReduce) ((hX.comp polyAfterFrame).comp polyFirstFrame)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) hgc)
    (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, a sublist of the
edge list has an encoding of at most `9 (|x| + 1)²` bits. -/
private theorem length_bitEncode_le {x : List Bool} {i : EdgeDominatingSetInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {D : List (ℕ × ℕ)}
    (hsub : D.Sublist i.2.1) : (bitEncode D).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hn, -⟩ := decode_pair_fields hx
  have en : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hsize : n.size ≤ x.length + 1 := by
    have h₁ : n.size ≤ (firstFrame x).length + 1 := by
      rw [← en, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le _
    have h₂ := length_frames x
    omega
  have hD : D.length ≤ x.length :=
    hsub.length_le.trans (Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx)
  have hb : ∀ t ∈ D.map fun p => 4 * p.1.size + 2 * p.2.size + 3, t ≤ 6 * (x.length + 1) + 3 := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    have h₁ : d.1 < n := (hw.2 d (hsub.subset hd)).1
    have h₂ : d.2 < n := (hw.2 d (hsub.subset hd)).2.1
    have := Nat.size_le_size h₁.le
    have := Nat.size_le_size h₂.le
    omega
  have hs := List.sum_le_length_nsmul _ _ hb
  rw [List.length_map, smul_eq_mul] at hs
  rw [GraphColoring.Verification.encoded_pairs_length]
  nlinarith

/-- **EDGE DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem edgeDominatingSet_mem_NP :
    edgeDominatingSetDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := EdgeDominatingSetInstance) x with
  | none =>
    simp [edgeDominatingSetDec, hx, verify]
  | some i =>
    simp only [edgeDominatingSetDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, D, hsub, hlen, hdom⟩
      refine ⟨bitEncode D, ?_, ?_⟩
      · simpa using length_bitEncode_le hx hw hsub
      · exact (verify_of_decode hx (bitDecode_bitEncode D)).2
          ⟨hw, check_complete hsub hlen hdom⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => simp [verify, hw] at hv
      | some D =>
        obtain ⟨hwf, hc⟩ := (verify_of_decode hx hw).1 hv
        exact ⟨hwf, check_sound hwf hc⟩

end MetaMathlibExt.Complexity.NPComplete.EdgeDominatingSet
