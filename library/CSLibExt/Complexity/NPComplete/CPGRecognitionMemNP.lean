/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CPGRecognitionVerifier
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Recognition of contact graphs of grid paths belongs to NP

Only vertices of positive degree need certificates. The side bound for these paths
depends on the number of edges, not on the binary vertex count. Decode both inputs
before applying the trace check, so that the length argument also covers inputs
whose natural number payloads are not canonical.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CPGRecognition

open MetaMathlibExt BitstringEncoding ComplexityTheory Certificate
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MinimumEquivalentDigraph (length_encode_list_le)

private lemma point_size {N : ℕ} {t : Trace} (ht : Valid N t) (x : Point) (hx : x ∈ points t) :
    (bitEncode x).length ≤ 3 * N + 1 := by
  obtain ⟨h₁, h₂⟩ := ht.2.1 x hx
  have h₃ := Nat.size_le.mpr (h₁.trans Nat.lt_two_pow_self)
  have h₄ := Nat.size_le.mpr (h₂.trans Nat.lt_two_pow_self)
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

private lemma trace_size {N : ℕ} {t : Trace} (ht : Valid N t) (hlen : t.2.1.length ≤ N * N) :
    let p := 3 * N + 1
    (bitEncode t).length ≤ 2 * p + 1 + (2 * (N * N * (2 * p + 1)) + 1 + p) := by
  have ha := point_size ht t.1 (by simp [points])
  have hb := point_size ht t.2.2 (by simp [points])
  have hm := (length_encode_list_le t.2.1 (3 * N + 1)
    (fun x hx => point_size ht x (by simp [points, hx]))).trans (Nat.mul_le_mul_right _ hlen)
  rw [PolyRaw.encode_prod t, PolyRaw.encode_prod t.2, List.length_append, List.length_append,
    length_delimit, length_delimit]
  omega

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  let k := 2 * X
  let n := 12 * k + 4 + (5 * (12 * k + 4) + 4) * (12 * k)
  let p := 3 * n + 1
  let t := 2 * p + 1 + (2 * (n * n * (2 * p + 1)) + 1 + p)
  2 * n + 1 + k * (2 * t + 1)

private lemma bounded {x : List Bool} {i : CPGRecognitionInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : CPGRecognitionFeasible i) :
    ∃ c, check i c = true ∧ (bitEncode c).length ≤ budget.eval x.length := by
  let k := 2 * i.2.length
  let N := gridSide k
  let p := 3 * N + 1
  let T := 2 * p + 1 + (2 * (N * N * (2 * p + 1)) + 1 + p)
  obtain ⟨ts, ha, hl, ht⟩ := complete hw hf
  have hb := length_encode_list_le ts T (fun t hm => trace_size (ht t hm).1 (ht t hm).2)
  rw [hl] at hb
  have hN : N.size ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
  refine ⟨(N, ts), (check_eq_true _ _).mpr ha, ?_⟩
  refine le_trans ?_ (TM2Composition.eval_mono budget (decoded_snd_list_length_le hx))
  have he : budget.eval i.2.length = 2 * N + 1 + k * (2 * T + 1) := by
    simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one, N, T, p, gridSide, k]
  rw [he, PolyRaw.encode_pair, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode]
  exact Nat.add_le_add (by omega) hb

private def readAs {α : Type} [BitstringEncoding α] (d : α) (x : List Bool) : α :=
  (bitDecode x).elim d id

private lemma polyRead {α : Type} [BitstringEncoding α] (hc : PolyCanonical α)
    (hd : PolyDecodable α) (d : α) {X : List Bool → List Bool} (hX : IsPolyTime X) :
    PolyRaw (fun s => readAs d (X s)) :=
  PolyRaw.of_bits (hX.comp (PolyRaw.decodeElim hc hd PolyRaw.id d))

private noncomputable def raw (x w : List Bool) : Bool :=
  check (readAs (0, []) x) (readAs (0, []) w)

/-- **RECOGNITION OF CPG GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cpgRecognition_mem_NP :
    cpgRecognitionDec ∈ Cslib.Complexity.NP := by
  have pd : PolyDecodable Point := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have pc : PolyCanonical Point := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have di : PolyDecodable CPGRecognitionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list pd)
  have dc : PolyDecodable Witness := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod pd (polyDecodable_prod (polyDecodable_list pd) pd)))
  have ci : PolyCanonical CPGRecognitionInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_list pc)
  have cc : PolyCanonical Witness := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod pc (polyCanonical_prod (polyCanonical_list pc) pc)))
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ CPGRecognitionFeasible i) (check := check) (R := raw)
    (fun x => ?_) ?_ di dc ?_ budget (fun i c h => sound ((check_eq_true i c).mp h))
    (fun _ _ hx h => bounded hx h.1 h.2)
  · cases hx : bitDecode (α := CPGRecognitionInstance) x <;> simp [cpgRecognitionDec, hx]
  · intro x w i c hx hw
    simp [raw, readAs, hx, hw]
  · intro X W hX hW
    exact (((polyRead ci di (0, []) hX).pair (polyRead cc dc (0, []) hW)).comp polyCheck).isPolyTime

end MetaMathlibExt.Complexity.NPComplete.CPGRecognition
