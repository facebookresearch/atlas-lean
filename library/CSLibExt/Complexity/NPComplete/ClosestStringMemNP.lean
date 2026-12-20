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
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor

/-!
# CLOSEST STRING belongs to NP

The certificate is the center itself. Checking its length against each row also checks that
all rows have equal length. With no rows we require the empty certificate.

A Boolean frame has fixed framing bits surrounding its one payload bit. Thus XOR of two
encoded rows cancels all framing bits, leaving a set bit exactly at each differing payload.
A scan emits one frame per such bit, so the binary bound can be compared to the frame count.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClosestString

/-- **Closest-string instances.** A closest-string instance is a pair $(S, d)$ of a finite list
$S$ of bitstrings (finite lists of booleans) and a natural number $d$, the distance bound.

The bitstrings are not required to have equal length; that is the well-formedness condition. -/
abbrev ClosestStringInstance := List (List Bool) × ℕ

/-- **Well-formed closest-string instances.** A closest-string instance $(S, d)$ is well formed
when all bitstrings in the list $S$ have the same length. -/
def WellFormed (i : ClosestStringInstance) : Prop :=
  ∀ s ∈ i.1, ∀ t ∈ i.1, s.length = t.length

/-- **Feasible closest-string instances.** Write $\ell(x)$ for the length of a bitstring $x$.
A closest-string instance $(S, d)$ is feasible when there is a bitstring $c$ with
$\ell(c) = \ell(s_1)$, where $s_1$ is the first bitstring of $S$ (and $\ell(c) = 0$ if $S$ is
empty), such that for every $s$ in $S$ the number of positions $j < \min(\ell(c), \ell(s))$ at
which $c$ and $s$ differ is at most $d$.

If all bitstrings of $S$ have length $\ell(c)$, this number is the Hamming distance between $c$
and $s$. -/
def ClosestStringFeasible
    (i : ClosestStringInstance) : Prop :=
  ∃ center : List Bool, center.length = (i.1.getD 0 []).length ∧
    ∀ s ∈ i.1, ((List.zip center s).filter (fun p => !(p.1 == p.2))).length ≤ i.2

open Classical in
/-- **The CLOSEST STRING decision problem.** The decision problem CLOSEST STRING accepts a
bitstring $x$ exactly when $x$ decodes, under the canonical bitstring encoding of
closest-string instances, to an instance that is well formed and feasible. Bitstrings that do
not decode to a closest-string instance are rejected. -/
noncomputable def closestStringDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ClosestStringInstance) x with
  | some i => decide (WellFormed i ∧ ClosestStringFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private def differenceFrames (u v : Bits) : Bits :=
  scan (fun (_ : Unit) b => ((), if b then delimit [true] else [])) (fun _ => []) ()
    (List.zipWith xor u v)

private theorem differenceFrames_eq (c : Bits) {r s : Bits} (hr : bitDecode r = some s) :
    differenceFrames (bitEncode c) r =
      bitEncode (List.replicate ((c.zip s).filter fun p => !(p.1 == p.2)).length true) := by
  obtain ⟨ps, rfl, hp⟩ := MinimumEquivalentDigraph.list_frames hr
  clear hr
  induction hp generalizing c with
  | nil => cases c <;> rfl
  | @cons p b ps bs hb _ ih =>
    rw [bool_eq_of_decode hb]
    cases c with
    | nil => rfl
    | cons a c =>
      rw [List.map_cons, List.flatten_cons, List.zip_cons_cons]
      have h : bitEncode (a :: c) = delimit [a] ++ bitEncode c := rfl
      rw [h]
      cases a <;> cases b <;>
        simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.replicate_succ, Bool.not_false, Bool.not_true, Bool.true_beq, Bool.false_beq] <;>
        first | exact ih c | exact congrArg (delimit [true] ++ ·) (ih c)

private def checkRow (ctx row : Bits) : Bool :=
  let center := afterFrame ctx
  all2 (fun _ _ _ => true) [] center row &&
    !frameLt (firstFrame ctx) (differenceFrames center row)

private def verify (p : Bits × Bits) : Bool :=
  let rows := firstFrame p.1
  (bitDecode (α := ClosestStringInstance) p.1).isSome &&
    (frameLt [] rows || p.2.isEmpty) &&
    allF checkRow (delimit (afterFrame p.1) ++ bitEncode p.2) rows

private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hU : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hF.comp hU
  have hrows := hx.comp hF
  have hi : PolyDecodable ClosestStringInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      polyDecodable_nat
  have hwidth := polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true]))
    (polyConst []) (hF.comp hA) hA
  have hd : IsPolyTime fun s => differenceFrames (afterFrame (firstFrame s)) (afterFrame s) :=
    ((polyPair (hF.comp hA) hA).comp ZipXor.isPolyTime_zipWith_xor).comp (polyScan _ _ _)
  have hcheck := polyAllF (P := checkRow)
    (combine Bool.and hwidth (polyNotB (polyFrameLt (hF.comp hF) hd)))
    (polyPack (hx.comp hA) hA) hrows
  have hempty := combine Bool.or (polyFrameLt (polyConst []) hrows)
    ((hA.comp hU).comp polyIsEmpty)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) hempty) hcheck) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem verify_iff {x : Bits} {ss : List Bits} {d : ℕ} (hx : bitDecode x = some (ss, d))
    (c : Bits) : verify (x, c) = true ↔
      (0 < ss.length ∨ c = []) ∧ ∀ s ∈ ss, c.length = s.length ∧
        ((c.zip s).filter fun p => !(p.1 == p.2)).length ≤ d := by
  obtain ⟨hs, hd⟩ := decode_pair_fields hx
  have hd' : Computability.decodeNat (afterFrame x) = d := Option.some.inj hd
  unfold verify
  dsimp only
  rw [hx, frameLt_decode hs, allF_decode hs (Q := fun s => decide (c.length = s.length) &&
    !decide (d < ((c.zip s).filter fun p => !(p.1 == p.2)).length))]
  · simp [List.all_eq_true, show Computability.decodeNat [] = 0 from rfl]
  · intro r s hr
    simp only [checkRow, firstFrame_delimit, afterFrame_delimit, differenceFrames_eq c hr,
      frameLt_decode (bitDecode_bitEncode _), List.length_replicate, hd',
      all2_decode (P := fun _ _ _ => true) (c := []) (bitDecode_bitEncode c) hr
        (Q := fun _ _ => true) (by intros; rfl)]
    rw [show (c.zip s).all (fun _ => true) = true by simp [List.all_eq_true], Bool.and_true]

/-- **CLOSEST STRING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem closestString_mem_NP :
    closestStringDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ClosestStringInstance) x with
  | none => simp [closestStringDec, verify, hx]
  | some i =>
    obtain ⟨ss, d⟩ := i
    simp only [closestStringDec, hx, decide_eq_true_eq, Polynomial.eval_X, verify_iff hx]
    constructor
    · rintro ⟨hw, c, hc, hdist⟩
      refine ⟨c, ?_, ?_, ?_⟩
      · have hsum := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
          (decode_pair_fields hx).1
        have := length_frames x
        rw [hc]
        cases ss with
        | nil => exact Nat.zero_le _
        | cons s ss =>
          change s.length ≤ x.length
          rw [List.map_cons, List.sum_cons] at hsum
          omega
      · cases ss with
        | nil => exact Or.inr (List.length_eq_zero_iff.mp hc)
        | cons => exact Or.inl (Nat.zero_lt_succ _)
      · intro s hs
        refine ⟨hc.trans (hw _ ?_ s hs), hdist s hs⟩
        cases ss with
        | nil => contradiction
        | cons => exact List.mem_cons_self
    · rintro ⟨c, -, hn, hrows⟩
      refine ⟨fun s hs t ht => (hrows s hs).1.symm.trans (hrows t ht).1,
        c, ?_, fun s hs => (hrows s hs).2⟩
      cases ss with
      | nil => simp [hn.resolve_left (by decide)]
      | cons s ss => exact (hrows s List.mem_cons_self).1

end MetaMathlibExt.Complexity.NPComplete.ClosestString
