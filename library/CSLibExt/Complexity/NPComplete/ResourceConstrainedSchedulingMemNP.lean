/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# RESOURCE CONSTRAINED SCHEDULING belongs to NP

A certificate is a list `C` of slots: the task `t` runs in the slot `C.getD t 0`, the `t`-th entry
of `C`, or `0` when `C` has no such entry. The check `check (i, C)` asks that the instance `i` is
well formed and that, for every task `s`, the slot of `s` is before the deadline, the tasks in the
slot of `s` are at most as many as the processors, and for each resource their total requirement is
within the bound. Only the slots of tasks are looked at, so no loop runs up to the deadline.

* `check_iff`: when `C.getD t 0 = σ t` for every task `t`, the certificate `C` passes exactly when
  the instance is well formed and `σ` is a schedule that meets the deadline and obeys the
  processor and resource constraints.
* `length_encode_slots_le`: the list of the slots of a schedule `σ` that meets the deadline has at
  most `|x| (2 |x| + 1)` bits, for the canonical encoding `x` of the instance.
* `resourceConstrainedScheduling_mem_NP`: RESOURCE CONSTRAINED SCHEDULING belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` for the verifier `check`, which
  `polyRaw_check` shows to be polynomial-time.

The other public declarations are helpers for membership proofs of other problems: a
polynomial-time test of `a + b = c` on binary payloads with the SUBSET-SUM verifier
`Cslib.Complexity.Karp.SSVerify.ssCheck` (`polyAddEq`), decoding lemmas, a check of consecutive
frames (`consec`) and bounds on the lengths of encodings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- Well-formedness as a Boolean check. -/
private def wellFormedB (i : ResourceConstrainedSchedulingInstance) : Bool :=
  decide (0 < i.1) && decide (0 < i.2.1) && decide (i.2.2.1.length = i.2.1) &&
    i.2.2.1.all (fun b => decide (0 < b)) &&
    i.2.2.2.1.all (fun row => decide (row.length = i.2.2.1.length) &&
      (List.range i.2.2.1.length).all fun k => decide (row.getD k 0 ≤ i.2.2.1.getD k 0)) &&
    decide (0 < i.2.2.2.2)

private theorem wellFormedB_iff (i : ResourceConstrainedSchedulingInstance) :
    wellFormedB i = true ↔ WellFormed i := by
  simp only [wellFormedB, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => ?_
  rw [h]

/-- The tasks below the length of `rows` that the certificate `C` puts in the slot `u`. -/
private def tasksAt (rows : List (List ℕ)) (C : List ℕ) (u : ℕ) : List ℕ :=
  (List.range rows.length).filter fun t => decide (C.getD t 0 = u)

/-- The check of a certificate, a list of slots, against a decoded instance. -/
private def check (z : ResourceConstrainedSchedulingInstance × List ℕ) : Bool :=
  wellFormedB z.1 && (List.range z.1.2.2.2.1.length).all fun s =>
    decide (z.2.getD s 0 < z.1.2.2.2.2) &&
    decide ((tasksAt z.1.2.2.2.1 z.2 (z.2.getD s 0)).length ≤ z.1.1) &&
    (List.range z.1.2.2.1.length).all fun k =>
      decide (((tasksAt z.1.2.2.2.1 z.2 (z.2.getD s 0)).map fun t =>
        (z.1.2.2.2.1.getD t []).getD k 0).sum ≤ z.1.2.2.1.getD k 0)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check wellFormedB tasksAt
  fun_prop

/-- When `C.getD t 0 = σ t` for every task `t`, a sum over the tasks running at `u` under `σ` is the
sum over the list `tasksAt` of the slot `u`. -/
private theorem sum_running (i : ResourceConstrainedSchedulingInstance) {C : List ℕ}
    {σ : Task i → ℕ} (hC : ∀ t : Task i, C.getD t 0 = σ t) (u : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ running i σ u, f t = ((tasksAt i.2.2.2.1 C u).map f).sum := by
  have hrun : running i σ u = Finset.univ.filter fun t : Task i => C.getD t 0 = u := by
    ext t
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, hC]
    omega
  rw [tasksAt, hrun, Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun t => if C.getD t 0 = u then f t else 0), ← Finset.sum_filter,
    ← List.sum_toFinset f (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range]
  simp only [decide_eq_true_eq]

/-- When `C.getD t 0 = σ t` for every task `t`, the certificate `C` passes the check exactly when
the instance is well formed and `σ` is a schedule that meets the deadline and obeys the processor
and resource constraints. -/
private theorem check_iff {i : ResourceConstrainedSchedulingInstance} {C : List ℕ}
    {σ : Task i → ℕ} (hC : ∀ t : Task i, C.getD t 0 = σ t) :
    check (i, C) = true ↔ WellFormed i ∧ (∀ t, σ t + 1 ≤ i.2.2.2.2) ∧
      (∀ u, (running i σ u).card ≤ i.1) ∧
      ∀ u, ∀ k < i.2.1, ∑ t ∈ running i σ u, req i t k ≤ bound i k := by
  have hcard (u : ℕ) : (running i σ u).card = (tasksAt i.2.2.2.1 C u).length := by
    simpa using sum_running i hC u fun _ => 1
  have hreq (u k : ℕ) := sum_running i hC u fun t => (i.2.2.2.1.getD t []).getD k 0
  simp only [check, Bool.and_eq_true, wellFormedB_iff, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, req, bound, hcard, hreq]
  refine and_congr_right fun hw => ?_
  rw [hw.2.2.1]
  constructor
  · intro h
    have hs (t : Task i) := hC t ▸ h t t.isLt
    have hrun (u : ℕ) : tasksAt i.2.2.2.1 C u = [] ∨ ∃ t, σ t = u := by
      refine or_iff_not_imp_left.2 fun hne => ?_
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
      simp only [tasksAt, List.mem_filter, List.mem_range, decide_eq_true_eq] at ht
      exact ⟨⟨t, ht.1⟩, (hC ⟨t, ht.1⟩).symm.trans ht.2⟩
    refine ⟨fun t => (hs t).1.1, fun u => ?_, fun u k hk => ?_⟩ <;>
      obtain hu | ⟨t, rfl⟩ := hrun u
    · simp [hu]
    · exact (hs t).1.2
    · simp [hu]
    · exact (hs t).2 k hk
  · rintro ⟨hD, hm, hB⟩ s hs
    have hsD : C.getD s 0 = σ ⟨s, hs⟩ := hC ⟨s, hs⟩
    exact ⟨⟨hsD ▸ hD _, hm _⟩, hB _⟩

/-- For `σ` with every slot before the deadline, the list of the slots of `σ` has at most
`|x| (2 |x| + 1)` bits, where `x` is the canonical encoding of the instance. -/
private theorem length_encode_slots_le {i : ResourceConstrainedSchedulingInstance}
    {σ : Task i → ℕ} (hD : ∀ t, σ t + 1 ≤ i.2.2.2.2) :
    (bitEncode (List.ofFn σ)).length ≤
      (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have h₁ := PolyRaw.length_encode_snd_le i
  have h₂ := PolyRaw.length_encode_snd_le i.2
  have h₃ := PolyRaw.length_encode_snd_le i.2.2
  have hn := (PolyRaw.length_le_encode_list i.2.2.2.1).trans
    (PolyRaw.length_encode_fst_le i.2.2.2)
  have hD' := PolyRaw.length_encode_snd_le i.2.2.2
  refine (PolyRaw.length_encode_list_le _ (bitEncode i.2.2.2.2).length fun u hu => ?_).trans ?_
  · obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).1 hu
    exact PolyRaw.length_encode_nat_mono (Nat.le_of_succ_le (hD t))
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul (by omega) (by omega)

/-! ### Testing `a + b = c` with the SUBSET-SUM verifier -/

open Cslib.Complexity.PolynomialEncoding.ListChecks (sumInstance ssCheck_sumInstance) in
/-- **Testing a sum of binary naturals is polynomial-time**, with the SUBSET-SUM verifier and the
full mask. For polynomial-time maps `a`, `b` and `c` on bit strings, so is the test whether
`decodeNat (a s) + decodeNat (b s) = decodeNat (c s)`. -/
public theorem polyAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs : IsPolyTime fun s => sumInstance (a s) (b s) (c s) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn)
      ((hb.comp hn).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  have h := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hs
    (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hfun : (fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s))) =
      fun s => Cslib.Complexity.Karp.SSVerify.ssCheck (sumInstance (a s) (b s) (c s))
        [true, true] := funext fun s => (ssCheck_sumInstance _ _ _).symm
  rw [hfun]
  exact h

/-! ### Decoded numbers and lists, and consecutive frames -/

theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

/-- A successfully decoded list is a concatenation of frames whose payloads decode to the
corresponding list entries, in order. -/
public theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- All pairs of consecutive frames, with an empty frame after the last.
def consec (f : List Bool → List Bool → Bool) : List Bool → List (List Bool) → Bool
  | p, [] => f p []
  | p, q :: bs => f p q && consec f q bs

theorem zip_all_eq_consec (f : List Bool → List Bool → Bool) :
    ∀ (p : List Bool) (bs : List (List Bool)),
      ((p :: bs).zip (bs ++ [[]])).all (fun x => f x.1 x.2) = consec f p bs
  | p, [] => by simp [consec]
  | p, q :: bs => by
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, consec]
    rw [zip_all_eq_consec f q bs]

/-! ### Lengths of decoded numbers and of lists of records -/

theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- A list of pairs of naturals with at most `a` bits per component takes at most `6 * a + 3`
bits per entry, including framing. -/
public theorem length_encode_loads_le (Q : List (ℕ × ℕ)) (a : ℕ)
    (h : ∀ q ∈ Q, q.1.size ≤ a ∧ q.2.size ≤ a) :
    (bitEncode Q).length ≤ Q.length * (6 * a + 3) := by
  induction Q with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons q Q ih =>
    have hq := h q (by simp)
    have hQ := ih fun q' hq' => h q' (by simp [hq'])
    change (delimit (bitEncode q) ++ bitEncode Q).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

/-- A list `C` of records, each holding two naturals and at most `L` pairs of naturals, has
canonical bit length at most `C.length * (8 * a + 5 + 2 * (L * (6 * a + 3)))` when all the
numbers have binary size at most `a`. -/
theorem length_encode_entries_le (C : List (ℕ × ℕ × List (ℕ × ℕ))) (a L : ℕ)
    (h : ∀ e ∈ C, e.1.size ≤ a ∧ e.2.1.size ≤ a ∧ e.2.2.length ≤ L ∧
      ∀ q ∈ e.2.2, q.1.size ≤ a ∧ q.2.size ≤ a) :
    (bitEncode C).length ≤ C.length * (8 * a + 5 + 2 * (L * (6 * a + 3))) := by
  induction C with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons e C ih =>
    obtain ⟨hu, ht, hL, hQ⟩ := h e (by simp)
    have hC := ih fun e' he' => h e' (by simp [he'])
    have hq := length_encode_loads_le e.2.2 a hQ
    have hLm : e.2.2.length * (6 * a + 3) ≤ L * (6 * a + 3) := Nat.mul_le_mul_right _ hL
    change (delimit (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++
      bitEncode e.2.2)) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul]
    omega

/-! ### Membership in NP -/

/-- **RESOURCE CONSTRAINED SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem resourceConstrainedScheduling_mem_NP :
    resourceConstrainedSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn)) cn))))
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn)) dn))))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ ResourceConstrainedSchedulingFeasible i) (fun x => ?_)
    polyRaw_check (fun i C h => ?_)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) fun i ⟨hw, σ, hσ⟩ => ?_
  · unfold resourceConstrainedSchedulingDec
    cases bitDecode (α := ResourceConstrainedSchedulingInstance) x <;> simp
  · obtain ⟨hw, hσ⟩ := (check_iff (σ := fun t => C.getD t 0) fun _ => rfl).1 h
    exact ⟨hw, _, hσ⟩
  · refine ⟨List.ofFn σ, (check_iff fun t => ?_).2 ⟨hw, hσ⟩, ?_⟩
    · simp [List.getD_eq_getElem?_getD]
    · simpa using length_encode_slots_le hσ.1

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling
