/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Numerical3DMDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# NUMERICAL 3-DIMENSIONAL MATCHING belongs to NP

For an instance `(A, B, C, t)` with `n` entries in `A`, a certificate `(R, P, Q)` gives, for each
index `j < n` in order, the row `(p_j, q_j)` of `R`, and lists the permutations `p` and `q` once
more as the lists `P` and `Q` of their values. The check `check i c` asks that `B` and `C` have `n`
entries, that `R` has `n` rows with `A_j + B_{p_j} + C_{q_j} = t` (an entry past the end of `B` or
`C` reads as `0`), that `P` and `Q` are the two columns of `R`, and that the entries of `P`, and
those of `Q`, are below `n` and pairwise distinct.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance, and
  for a well-formed instance the certificate `certificateOf` of a feasible instance passes; its
  encoding has at most `18 |x|² + 9 |x| + 2` bits on an encoding `x` of the instance
  (`length_certificateOf_le`).
* `verify_eq`: on decoded inputs, `verify` is `check`, read with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`; `polyVerify`: `verify` is polynomial-time.
* `numerical3DM_mem_NP`: NUMERICAL 3-DIMENSIONAL MATCHING belongs to NP.

Reused: `Cslib.Complexity.PolynomialEncoding.FrameLoop.frameAt`,
`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyFrameAt`,
`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyEncodeAdd`,
`MetaMathlibExt.Complexity.NPComplete.BanksWinner.nodupRaw`,
`MetaMathlibExt.Complexity.NPComplete.BanksWinner.nodupRaw_nat`,
`MetaMathlibExt.Complexity.NPComplete.BanksWinner.polyNodupRaw`,
`MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.witness_length_le`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Numerical3DM

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.NPComplete.BanksWinner (nodupRaw nodupRaw_nat polyNodupRaw)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification (witness_length_le)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

-- A certificate `(R, P, Q)`: the rows `(p_j, q_j)` and the values of `p` and of `q`.
local notation "Cert" => List (ℕ × ℕ) × List ℕ × List ℕ

/-! ### The check on decoded instances -/

/-- The entries of `vs` are below `n` and pairwise distinct. -/
private def distinctBelow (n : ℕ) (vs : List ℕ) : Bool :=
  vs.all (fun v => decide (v < n)) && decide vs.Nodup

/-- The check of a certificate `(R, P, Q)` against an instance `(A, B, C, t)`. -/
private def check (i : Numerical3DMInstance) (c : Cert) : Bool :=
  decide (i.2.1.length = i.1.length) && decide (i.2.2.1.length = i.1.length) &&
    (decide (i.1.length = c.1.length) && (i.1.zip c.1).all fun z =>
      decide (z.1 + i.2.1.getD z.2.1 0 + i.2.2.1.getD z.2.2 0 = i.2.2.2)) &&
    (decide (c.1.length = c.2.1.length) && (c.1.zip c.2.1).all fun z => decide (z.1.1 = z.2)) &&
    (decide (c.1.length = c.2.2.length) && (c.1.zip c.2.2).all fun z => decide (z.1.2 = z.2)) &&
    distinctBelow i.1.length c.2.1 && distinctBelow i.1.length c.2.2

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : Numerical3DMInstance} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ Numerical3DMFeasible i := by
  obtain ⟨A, B, C, t⟩ := i
  obtain ⟨R, P, Q⟩ := c
  simp only [check, distinctBelow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hB, hC⟩, hR, hsum⟩, hRP, hP⟩, hRQ, hQ⟩, hPb, hPn⟩, hQb, hQn⟩ := h
  have hPl : P.length = A.length := by omega
  have hQl : Q.length = A.length := by omega
  -- `n` distinct numbers below `n` are a permutation of `0, …, n - 1` (`List.subperm_of_subset`,
  -- `List.Subperm.perm_of_length_le`).
  refine ⟨⟨hB, hC⟩, P,
    (List.subperm_of_subset hPn fun v hv => List.mem_range.2 (hPb v hv)).perm_of_length_le
      (by simp [hPl]), Q,
    (List.subperm_of_subset hQn fun v hv => List.mem_range.2 (hQb v hv)).perm_of_length_le
      (by simp [hQl]), fun j hj => ?_⟩
  have hj' : j < A.length := hj
  have hs := hsum _ (List.getElem_mem (l := A.zip R) (n := j) (by rw [List.length_zip]; omega))
  have hp := hP _ (List.getElem_mem (l := R.zip P) (n := j) (by rw [List.length_zip]; omega))
  have hq := hQ _ (List.getElem_mem (l := R.zip Q) (n := j) (by rw [List.length_zip]; omega))
  simp only [List.getElem_zip] at hs hp hq
  change A.getD j 0 + B.getD (P.getD j 0) 0 + C.getD (Q.getD j 0) 0 = t
  rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ (by omega : j < P.length),
    List.getD_eq_getElem _ _ (by omega : j < Q.length), ← hp, ← hq]
  exact hs

/-- The certificate of permutations `p` and `q` of `0, …, n - 1`. -/
private def certificateOf (n : ℕ) (p q : List ℕ) : Cert :=
  ((List.range n).map fun j => (p.getD j 0, q.getD j 0), p, q)

/-- **Completeness.** For a well-formed instance, the certificate of a feasible instance passes. -/
private theorem check_complete {i : Numerical3DMInstance} (hW : WellFormed i) {p q : List ℕ}
    (hp : p.Perm (List.range i.1.length)) (hq : q.Perm (List.range i.1.length))
    (hs : ∀ j < i.1.length,
      i.1.getD j 0 + i.2.1.getD (p.getD j 0) 0 + i.2.2.1.getD (q.getD j 0) 0 = i.2.2.2) :
    check i (certificateOf i.1.length p q) = true := by
  obtain ⟨hB, hC⟩ := hW
  have hpl : p.length = i.1.length := by simpa using hp.length_eq
  have hql : q.length = i.1.length := by simpa using hq.length_eq
  have hdist {vs : List ℕ} (hv : vs.Perm (List.range i.1.length)) :
      distinctBelow i.1.length vs = true := by
    simp only [distinctBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun v h => List.mem_range.1 (hv.subset h), hv.nodup_iff.2 List.nodup_range⟩
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_map, List.length_range, hB, hC, hpl, hql, hdist hp, hdist hq, and_true,
    true_and]
  refine ⟨⟨fun z hz => ?_, fun z hz => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    simp only [List.length_zip, List.length_map, List.length_range, min_self] at hk
    have hk' := hs k hk
    rw [List.getD_eq_getElem _ _ hk] at hk'
    simpa only [List.getElem_zip, List.getElem_map, List.getElem_range] using hk'
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    simp only [List.length_zip, List.length_map, List.length_range, hpl, min_self] at hk
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ (by omega)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    simp only [List.length_zip, List.length_map, List.length_range, hql, min_self] at hk
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ (by omega)

/-! ### Reading the check on bit strings -/

/-- `frameAt` reads the entry of a list of binary naturals at a binary index, and `[]` (read as
`0`) past its end. -/
private theorem decodeNat_frameAt {j L : List Bool} {vs : List ℕ}
    (hL : bitDecode L = some vs) : decodeNat (frameAt j L) = vs.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < vs.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact Option.some.inj (frameAt_decode hL hj)
  · have hlt := frameLt_decode hL j
    rw [decide_eq_false hj, frameLt] at hlt
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj), frameAt]
    split
    · next bs hb =>
      rw [hb, decide_eq_false_iff_not, not_lt] at hlt
      rw [List.getD_eq_default _ _ hlt]
      rfl
    · rfl

/-- The sum test of a row `r` against the entry `a` of `A`, with `B`, `C` and `t` in `ctx`. -/
private def sumRaw (ctx a r : List Bool) : Bool :=
  decide (decodeNat (encodeNat (decodeNat (encodeNat (decodeNat a +
      decodeNat (frameAt (firstFrame r) (firstFrame ctx)))) +
    decodeNat (frameAt (afterFrame r) (firstFrame (afterFrame ctx))))) =
    decodeNat (afterFrame (afterFrame ctx)))

/-- The verifier: both bit strings decode, and the check passes on the raw input. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Numerical3DMInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    (all2 (fun _ _ _ => true) [] (firstFrame (afterFrame q.1)) (firstFrame q.1) &&
      all2 (fun _ _ _ => true) [] (firstFrame (afterFrame (afterFrame q.1))) (firstFrame q.1) &&
      all2 sumRaw (afterFrame q.1) (firstFrame q.1) (firstFrame q.2) &&
      all2 (fun _ r v => decide (decodeNat (firstFrame r) = decodeNat v)) []
        (firstFrame q.2) (firstFrame (afterFrame q.2)) &&
      all2 (fun _ r v => decide (decodeNat (afterFrame r) = decodeNat v)) []
        (firstFrame q.2) (afterFrame (afterFrame q.2)) &&
      (allF (fun A v => frameLt v A) (firstFrame q.1) (firstFrame (afterFrame q.2)) &&
        nodupRaw true (firstFrame (afterFrame q.2))) &&
      (allF (fun A v => frameLt v A) (firstFrame q.1) (afterFrame (afterFrame q.2)) &&
        nodupRaw true (afterFrame (afterFrame q.2))))

/-- On decoded inputs the verifier is the check. -/
private theorem verify_eq {x w : List Bool} {i : Numerical3DMInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  obtain ⟨hA, hrest⟩ := decode_pair_fields hx
  obtain ⟨hB, hrest⟩ := decode_pair_fields hrest
  obtain ⟨hC, ht⟩ := decode_pair_fields hrest
  obtain ⟨hR, hPQ⟩ := decode_pair_fields hw
  obtain ⟨hP, hQ⟩ := decode_pair_fields hPQ
  have hlen {L : List Bool} {vs : List ℕ} (hL : bitDecode L = some vs) :
      all2 (fun _ _ _ => true) [] L (firstFrame x) = decide (vs.length = i.1.length) := by
    rw [all2_decode (Q := fun (_ : ℕ) (_ : ℕ) => true) hL hA (fun _ _ _ _ _ _ => rfl)]
    simp
  have hsum : all2 sumRaw (afterFrame x) (firstFrame x) (firstFrame w) =
      (decide (i.1.length = c.1.length) && (i.1.zip c.1).all fun z =>
        decide (z.1 + i.2.1.getD z.2.1 0 + i.2.2.1.getD z.2.2 0 = i.2.2.2)) := by
    refine all2_decode
      (Q := fun a r => decide (a + i.2.1.getD r.1 0 + i.2.2.1.getD r.2 0 = i.2.2.2))
      hA hR fun a r v pq ha hr => ?_
    obtain ⟨hp, hq⟩ := decode_pair_fields hr
    simp only [sumRaw, decode_encodeNat, decodeNat_frameAt hB, decodeNat_frameAt hC,
      Option.some.inj ha, Option.some.inj hp, Option.some.inj hq, Option.some.inj ht]
  have hcolP := all2_decode (P := fun _ r v => decide (decodeNat (firstFrame r) = decodeNat v))
    (Q := fun r v => decide (r.1 = v)) (c := []) hR hP fun r v pq k hr hv => by
      rw [Option.some.inj (decode_pair_fields hr).1, Option.some.inj hv]
  have hcolQ := all2_decode (P := fun _ r v => decide (decodeNat (afterFrame r) = decodeNat v))
    (Q := fun r v => decide (r.2 = v)) (c := []) hR hQ fun r v pq k hr hv => by
      rw [Option.some.inj (decode_pair_fields hr).2, Option.some.inj hv]
  have hbelow {L : List Bool} {vs : List ℕ} (hL : bitDecode L = some vs) :
      allF (fun A v => frameLt v A) (firstFrame x) L = vs.all fun v => decide (v < i.1.length) :=
    allF_decode hL fun v k hv => by rw [frameLt_decode hA, Option.some.inj hv]
  simp only [verify, check, distinctBelow, hx, hw, Option.isSome_some, Bool.true_and, hlen hB,
    hlen hC, hsum, hcolP, hcolQ, hbelow hP, hbelow hQ, nodupRaw_nat hP, nodupRaw_nat hQ]

/-! ### Polynomial time -/

private theorem polySumRaw : IsPolyTime fun s =>
    sumRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  -- The context `firstFrame s` holds `B`, `C` and `t`; the entry `a`; the row `r`.
  have bB := f.comp f
  have bC := (f.comp g).comp f
  have bt := (f.comp g).comp g
  have a := (g.comp f)
  have r := g.comp g
  have hb := polyFrameAt (r.comp f) bB
  have hc := polyFrameAt (r.comp g) bC
  exact polyNatEq (polyEncodeAdd (polyEncodeAdd a hb) hc) bt

private theorem polyVerify : IsPolyTime verify := by
  have nat := polyDecodable_nat
  have dl := polyDecodable_list nat
  have dInst : PolyDecodable Numerical3DMInstance :=
    polyDecodable_prod dl (polyDecodable_prod dl (polyDecodable_prod dl nat))
  have dCert : PolyDecodable (List (ℕ × ℕ) × List ℕ × List ℕ) :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat nat))
      (polyDecodable_prod dl dl)
  -- On the encoding of a pair `(x, w)`, read `x` and `w` back from their frames.
  have raw : IsPolyTime unframeBits := polyBlocks _ _ _
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hx := f.comp raw
  have hw := g.comp raw
  have A := hx.comp f
  have B := (hx.comp g).comp f
  have C := ((hx.comp g).comp g).comp f
  have R := hw.comp f
  have P := (hw.comp g).comp f
  have Q := (hw.comp g).comp g
  have yes := (polyConst []).comp polyIsEmpty
  have lenB := polyAll2 (P := fun _ _ _ => true) yes (polyConst []) B A
  have lenC := polyAll2 (P := fun _ _ _ => true) yes (polyConst []) C A
  have sums := polyAll2 (P := sumRaw) polySumRaw (hx.comp g) A R
  have colP := polyAll2 (P := fun _ r v => decide (decodeNat (firstFrame r) = decodeNat v))
    (polyNatEq ((g.comp f).comp f) (g.comp g)) (polyConst []) R P
  have colQ := polyAll2 (P := fun _ r v => decide (decodeNat (afterFrame r) = decodeNat v))
    (polyNatEq ((g.comp f).comp g) (g.comp g)) (polyConst []) R Q
  have belowP := polyAllF (P := fun A v => frameLt v A) (polyFrameLt g f) A P
  have belowQ := polyAllF (P := fun A v => frameLt v A) (polyFrameLt g f) A Q
  have body := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and lenB lenC) sums) colP) colQ)
      (combine Bool.and belowP (polyNodupRaw true P)))
    (combine Bool.and belowQ (polyNodupRaw true Q))
  refine polyFromRaw (combine Bool.and (combine Bool.and (dInst _ hx) (dCert _ hw)) body) ?_
  rintro ⟨x, w⟩
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hpair, verify, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-! ### A short certificate -/

/-- On an encoding `x` of the instance, the certificate of permutations `p` and `q` of
`0, …, n - 1` has at most `18 |x|² + 9 |x| + 2` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : Numerical3DMInstance}
    (hx : bitDecode x = some i) {p q : List ℕ} (hp : p.Perm (List.range i.1.length))
    (hq : q.Perm (List.range i.1.length)) :
    (bitEncode (certificateOf i.1.length p q)).length ≤
      18 * x.length ^ 2 + 9 * x.length + 2 := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  -- Every entry of `p` and `q` is below `n ≤ |x|`, so it has at most `|x|` bits.
  have hentry {vs : List ℕ} (hv : vs.Perm (List.range i.1.length)) {j : ℕ}
      (hj : j < i.1.length) : vs.getD j 0 < x.length := by
    have hl : vs.length = i.1.length := by simpa using hv.length_eq
    rw [List.getD_eq_getElem _ _ (hl ▸ hj)]
    exact (List.mem_range.1 (hv.subset (List.getElem_mem _))).trans_le hn
  have hvals {vs : List ℕ} (hv : vs.Perm (List.range i.1.length)) :
      (bitEncode vs).length ≤ x.length * (2 * x.length + 1) := by
    have h := list_nat_encode_length_le vs x.length fun v hm =>
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans
        ((List.mem_range.1 (hv.subset hm)).trans_le hn).le
    have hl : vs.length = i.1.length := by simpa using hv.length_eq
    exact h.trans (Nat.mul_le_mul_right _ (hl ▸ hn))
  have hrows : (bitEncode ((List.range i.1.length).map fun j => (p.getD j 0, q.getD j 0))).length ≤
      x.length * (6 * x.length + 3) := by
    refine (witness_length_le _ x.length fun r hr => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hn))
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    exact ⟨hentry hp (List.mem_range.1 hj), hentry hq (List.mem_range.1 hj)⟩
  have hP := hvals hp
  have hQ := hvals hq
  change (delimit (bitEncode ((List.range i.1.length).map fun j => (p.getD j 0, q.getD j 0))) ++
    (delimit (bitEncode p) ++ bitEncode q)).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **NUMERICAL 3-DIMENSIONAL MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem numerical3DM_mem_NP :
    numerical3DMDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨C 18 * X ^ 2 + C 9 * X + C 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Numerical3DMInstance) x with
  | none => simp [numerical3DMDec, hx, verify]
  | some i =>
    simp only [numerical3DMDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hW, p, hp, q, hq, hs⟩
      refine ⟨bitEncode (certificateOf i.1.length p q),
        by simpa using length_certificateOf_le hx hp hq, ?_⟩
      rw [verify_eq hx (bitDecode_bitEncode _)]
      exact check_complete hW hp hq hs
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.Numerical3DM
