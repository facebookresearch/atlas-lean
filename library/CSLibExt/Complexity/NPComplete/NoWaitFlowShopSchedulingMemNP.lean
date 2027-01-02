/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NoWaitFlowShopSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Order.Interval.Set.Disjoint

/-!
# NO-WAIT FLOW-SHOP SCHEDULING belongs to NP

A certificate lists, for each job, the start times of its tasks in processor order. The check
`check (i, c)` on a decoded instance `i = (m, jobs, D)` and a decoded certificate `c` asks that `i`
is well formed (`0 < m`, `0 < D`, and every job has `m` tasks), that every task ends by `D`, that
each task of a job other than the last ends when the next one starts, and that on each processor
the tasks of two different jobs start at different times, the one that starts first ending by the
start of the other. Times are only added and compared, never enumerated.

* `check_iff`: the check passes exactly when the instance is well formed and the start times read
  from the certificate, with `0` for a missing entry, are a no-wait flow-shop schedule that meets
  the deadline. The flow-shop order and the disjointness of the tasks of a job are not checked: they
  follow from the no-wait condition.
* `exists_certificate`: a well-formed instance `i` with a no-wait flow-shop schedule that meets the
  deadline has a certificate that passes the check and whose encoding has at most
  `N (2 N (2 N + 1) + 1)` bits, where `N` is the length of the encoding of `i`.
* `noWaitFlowShopScheduling_mem_NP`: NO-WAIT FLOW-SHOP SCHEDULING belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- The certificate: for each job, the start times of its tasks in processor order. -/
private abbrev Certificate := List (List ℕ)

/-- The entry of row `j` and column `p` of a table, `0` outside the table. -/
private def entry (rows : List (List ℕ)) (p j : ℕ) : ℕ := (rows.getD j []).getD p 0

/-- The end of the task of job `j` on processor `p`: its start in the certificate plus its length in
the instance. -/
private def finish (z : NoWaitFlowShopSchedulingInstance × Certificate) (p j : ℕ) : ℕ :=
  entry z.2 p j + entry z.1.2.1 p j

/-- The tasks of two different jobs `j` and `k` on processor `p` start at different times, and if
that of `k` starts first, it ends by the start of that of `j`. Nothing is asked when `j = k`. -/
private def apart (z : NoWaitFlowShopSchedulingInstance × Certificate) (p j k : ℕ) : Bool :=
  decide (j = k) || (!decide (entry z.2 p j = entry z.2 p k) &&
    (!decide (entry z.2 p k < entry z.2 p j) || decide (finish z p k ≤ entry z.2 p j)))

/-- The check of a certificate against a decoded instance `(m, jobs, D)`: the instance is well
formed, and each task ends by `D` and when the next task of its job starts, if there is one, and is
separated as `apart` says from the tasks of the other jobs on its processor. -/
private def check (z : NoWaitFlowShopSchedulingInstance × Certificate) : Bool :=
  decide (0 < z.1.1) && (z.1.2.1.all fun job => decide (job.length = z.1.1)) &&
    decide (0 < z.1.2.2) &&
    (List.range z.1.2.1.length).all fun j => (List.range (z.1.2.1.getD j []).length).all fun p =>
      decide (finish z p j ≤ z.1.2.2) &&
        (!decide (p + 1 < z.1.1) || decide (entry z.2 (p + 1) j = finish z p j)) &&
        (List.range z.1.2.1.length).all fun k => apart z p j k

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check apart finish entry
  fun_prop

/-! ### Soundness and completeness of the check -/

/-- The check passes exactly when the instance is well formed and the start times read from the
certificate, with `0` for a missing entry, are a flow-shop schedule that meets the deadline and in
which each task starts exactly when the previous task of its job ends. -/
private theorem check_iff (i : NoWaitFlowShopSchedulingInstance) (c : Certificate) :
    check (i, c) = true ↔ WellFormed i ∧ IsFlowShopSchedule i (fun p j => entry c p j) ∧
      ∀ (j : Fin i.2.1.length) (p q : Fin i.1), q.1 = p.1 + 1 →
        entry c q j = entry c p j + taskLength i p j := by
  have hlen (p : Fin i.1) (j : Fin i.2.1.length) : taskLength i p j = entry i.2.1 p j := by
    simp [taskLength, entry]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, apart,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ← imp_iff_not_or]
  simp only [finish, WellFormed, IsFlowShopSchedule, IsOpenShopSchedule, hlen, and_assoc]
  refine and_congr_right fun hm => and_congr_right fun hjob => and_congr_right fun hD => ?_
  have hjm (j : ℕ) (hj : j < i.2.1.length) : (i.2.1.getD j []).length = i.1 := by
    rw [List.getD_eq_getElem _ _ hj]
    exact hjob _ (List.getElem_mem hj)
  constructor
  · intro h
    have h' (p : Fin i.1) (j : Fin i.2.1.length) := h j j.2 p (by rw [hjm j j.2]; exact p.2)
    have hnw (j : Fin i.2.1.length) (p q : Fin i.1) (hq : q.1 = p.1 + 1) :
        entry c q j = entry c p j + entry i.2.1 p j := hq ▸ (h' p j).2.1 (hq ▸ q.2)
    have hmono (j : Fin i.2.1.length) (p q : Fin i.1) (hpq : p.1 < q.1) :
        entry c p j + entry i.2.1 p j ≤ entry c q j := by
      obtain ⟨q, hq⟩ := q
      simp only at hpq ⊢
      induction q with
      | zero => omega
      | succ q ih =>
        have h₂ := hnw j ⟨q, by omega⟩ ⟨q + 1, hq⟩ rfl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hpq with h | rfl
        · have h₁ := ih (by omega) h
          simp only at h₂
          omega
        · exact h₂.ge
    refine ⟨fun p j k hjk => ?_, fun p j k hlt => ?_, fun j p q hpq => ?_, fun p j => (h' p j).1,
      fun j p q hq => (hnw j p q hq).ge, hnw⟩
    · by_contra hne
      exact (((h' p j).2.2 k k.2).resolve_left (Fin.val_ne_of_ne hne)).1 hjk
    · have hne : j.1 ≠ k.1 := fun he => by simp [he] at hlt
      exact (((h' p j).2.2 k k.2).resolve_left hne).2 hlt
    · rw [Set.Ico_disjoint_Ico, min_le_iff, le_max_iff, le_max_iff]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with h | h
      · exact Or.inl (Or.inr (hmono j p q h))
      · exact Or.inr (Or.inl (hmono j q p h))
  · rintro ⟨hinj, hsep, -, hdl, -, hnw⟩ j hj p hp
    rw [hjm j hj] at hp
    refine ⟨hdl ⟨p, hp⟩ ⟨j, hj⟩, fun hq => hnw ⟨j, hj⟩ ⟨p, hp⟩ ⟨p + 1, hq⟩ rfl, fun k hk => ?_⟩
    refine or_iff_not_imp_left.mpr fun hjk => ⟨fun he => hjk ?_, hsep ⟨p, hp⟩ ⟨j, hj⟩ ⟨k, hk⟩⟩
    exact Fin.mk.inj (show (⟨j, hj⟩ : Fin _) = ⟨k, hk⟩ from hinj ⟨p, hp⟩ he)

/-- A well-formed instance `i` with a no-wait flow-shop schedule that meets the deadline has a
certificate that passes the check and whose encoding has at most `N (2 N (2 N + 1) + 1)` bits, where
`N` is the length of the encoding of `i`: the table of the start times of the schedule. -/
private theorem exists_certificate {i : NoWaitFlowShopSchedulingInstance} (hw : WellFormed i)
    (hf : NoWaitFlowShopSchedulingFeasible i) :
    ∃ c : Certificate, check (i, c) = true ∧ (bitEncode c).length ≤ (bitEncode i).length *
      (2 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1) := by
  obtain ⟨σ, hσ, hnw⟩ := hf
  let c : Certificate := List.ofFn fun j => List.ofFn fun p => σ p j
  have hc : (fun (p : Fin i.1) (j : Fin i.2.1.length) => entry c p j) = σ := by
    funext p j
    simp [c, entry, List.getD_eq_getElem?_getD]
  refine ⟨c, (check_iff i c).mpr ⟨hw, hc ▸ hσ, fun j p q hq => ?_⟩, ?_⟩
  · have h := hnw j p q hq
    rwa [← hc] at h
  · have hjobs := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
    have hD := (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
    rw [BinaryNatEncoding.length_bitEncode] at hD
    refine (PolyRaw.length_encode_list_le c _ fun r hr => ?_).trans (Nat.mul_le_mul_right _
      (by simpa [c] using (PolyRaw.length_le_encode_list i.2.1).trans hjobs))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have hm : i.1 ≤ (bitEncode i).length := by
      have hj := List.getElem_mem j.2
      rw [← hw.2.1 _ hj]
      exact (PolyRaw.length_le_encode_list _).trans ((PolyRaw.length_encode_mem_le hj).trans hjobs)
    refine (list_nat_encode_length_le _ (bitEncode i).length fun a ha => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hm))
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ha
    exact (Nat.size_le_size ((Nat.le_add_right _ _).trans (hσ.1.2.2.2 p j))).trans hD

/-! ### Membership in NP -/

/-- **NO-WAIT FLOW-SHOP SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem noWaitFlowShopScheduling_mem_NP :
    noWaitFlowShopSchedulingDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list (polyCanonical_list cn)
  have dl := polyDecodable_list (polyDecodable_list dn)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ NoWaitFlowShopSchedulingFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod cl cn))
    (polyDecodable_prod dn (polyDecodable_prod dl dn)) cl dl (fun x => ?_) polyRaw_check
    (fun i c h => ((check_iff i c).mp h).imp_right fun h => ⟨_, h⟩)
    (.X * (2 * (.X * (2 * .X + 1)) + 1)) fun i ⟨hw, hf⟩ => ?_
  · unfold noWaitFlowShopSchedulingDec
    cases bitDecode (α := NoWaitFlowShopSchedulingInstance) x <;> simp
  · simpa using exists_certificate hw hf

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
