/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ApprovalBriberyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# APPROVAL BRIBERY belongs to NP

This module proves `approvalBribery_mem_NP` with the shared verifier theorem `mem_NP_of_polyRaw`.
A certificate for an instance `(c, V, p, k)` is the list of new ballots, voter by voter. The test
`check` asks that the instance is well formed, that there are as many new ballots as voters, each
with `c` entries, that at most `k` ballots change, and that no candidate has more approvals in the
new ballots than `p`. The number `c` is written in binary, so `check` runs through the candidates
as the positions of the first new ballot; without voters every candidate has no approvals.

New ballots pass `check` exactly when the instance is well formed and they witness that it is
feasible (`check_iff`). Two lists of equally many ballots, all with `c` entries, have encodings of
the same length (`length_encode_ballots`), so new ballots that witness that a well-formed instance
is feasible are a certificate with an encoding no longer than that of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ApprovalBribery

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The check of the new ballots `z.2` against the decoded instance `z.1 = (c, V, p, k)`.
private def check (z : ApprovalBriberyInstance × List (List Bool)) : Bool :=
  (z.1.2.1.all fun v => decide (v.length = z.1.1)) && decide (z.1.2.2.1 < z.1.1) &&
    decide (z.2.length = z.1.2.1.length) && (z.2.all fun w => decide (w.length = z.1.1)) &&
    decide ((z.1.2.1.zip z.2).countP (fun q => decide (q.1 ≠ q.2)) ≤ z.1.2.2.2) &&
    (List.range (z.2.headD []).length).all fun x =>
      decide (approvals z.2 x ≤ approvals z.2 z.1.2.2.1)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  have hz : PolyRaw fun z : ApprovalBriberyInstance × List (List Bool) => z.1.2.1.zip z.2 :=
    (PolyRaw.fst.snd_comp.fst_comp.pair .snd).comp .zip
  unfold check approvals
  simp only [List.countP_eq_length_filter, ne_eq, decide_not]
  fun_prop

-- The new ballots `W` pass the check exactly when the instance is well formed and `W` witnesses
-- that it is feasible.
private theorem check_iff {i : ApprovalBriberyInstance} {W : List (List Bool)} :
    check (i, W) = true ↔ WellFormed i ∧ W.length = i.2.1.length ∧ (∀ w ∈ W, w.length = i.1) ∧
      (i.2.1.zip W).countP (fun q => decide (q.1 ≠ q.2)) ≤ i.2.2.2 ∧
      IsApprovalWinner i.1 W i.2.2.1 := by
  simp only [check, WellFormed, IsApprovalWinner, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_range, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hW => and_congr_right fun _ => ?_
  cases W with
  | nil => simp [approvals]
  | cons w W => rw [List.headD_cons, hW w (by simp)]

-- Two lists of equally many ballots, all with `c` entries, have encodings of the same length.
private theorem length_encode_ballots {c : ℕ} : ∀ {V W : List (List Bool)},
    W.length = V.length → (∀ v ∈ V, v.length = c) → (∀ w ∈ W, w.length = c) →
      (bitEncode W).length = (bitEncode V).length
  | [], [], _, _, _ => rfl
  | v :: V, w :: W, h, hV, hW => by
    rw [List.forall_mem_cons] at hV hW
    simp only [PolyRaw.encode_cons, List.length_append, length_delimit, length_bitEncode_bits,
      hV.1, hW.1, length_encode_ballots (Nat.succ.inj h) hV.2 hW.2]

/-- **APPROVAL BRIBERY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem approvalBribery_mem_NP :
    approvalBriberyDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := ApprovalBriberyInstance) (β := List (List Bool)) ?_ ?_ ?_ ?_
    (P := fun i => WellFormed i ∧ ApprovalBriberyFeasible i) (fun x => ?_) polyRaw_check
    (fun _ W h => (check_iff.1 h).imp_right fun h => ⟨W, h⟩) Polynomial.X ?_
  · exact polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_bool))
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  · exact polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  · exact polyCanonical_list (polyCanonical_list polyCanonical_bool)
  · exact polyDecodable_list (polyDecodable_list polyDecodable_bool)
  · cases h : bitDecode (α := ApprovalBriberyInstance) x <;> simp [approvalBriberyDec, h]
  · rintro i ⟨hw, W, hW⟩
    refine ⟨W, check_iff.2 ⟨hw, hW⟩, ?_⟩
    rw [Polynomial.eval_X, length_encode_ballots hW.1 hw.1 hW.2.1]
    exact (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)

end MetaMathlibExt.Complexity.NPComplete.ApprovalBribery
