/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Count

/-!
# MULTIPURPOSE-MACHINE JOB SHOP JMPM2|p_ij=1|Σw_iT_i belongs to NP

This module proves `multiPurposeUnitJobShopWeightedTardiness_mem_NP`.

Every operation of a well-formed instance `i = ((m, jobs, K), dw)` has length `1`. Replacing each
start time of a schedule `(a, σ)` by the number of distinct smaller start times preserves machine
eligibility, machine non-overlap and job precedence, delays no operation, and brings every start
time below the total number of operations (`exists_bounded_schedule`).

A certificate lists, for each job in order, the `(machine, start)` pair of each of its operations.
The check on an instance and a certificate tests instance well-formedness (`m = 2`, every job
nonempty, every operation of length `1` with a nonempty eligible set in `{1, 2}`, and
`dw.length = jobs.length`), machine eligibility, that different operations have different
`(machine, start)` pairs, that start times increase strictly along each job, and that the sum of
`w * (C - d)` over the jobs is at most `K`, where `C` is one more than the start time of the job's
last operation. It is a composition of raw polynomial-time maps, so membership follows from
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`. A yes-instance whose encoding has `L` bits
has a certificate of at most `L * (4 * L ^ 2 + 22 * L + 1)` bits (`exists_certificate`).

Source:
NP membership is derived here for the decision problem defined in
`CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardinessDefs`, which cites
V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?",
Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8
(not read; unverified);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/ (not read; unverified);
P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004), Chapter 10 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness

open MetaMathlibExt BitstringEncoding
open MultiPurposeJobShopThreeJobs (Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Time compression for unit-time MPM job shops -/

-- A schedule `(a, σ)` of a well-formed instance compresses to one on the same machines that starts
-- no operation later and has every start time below the total number of operations.
private theorem exists_bounded_schedule {i : MultiPurposeUnitJobShopWeightedTardinessInstance}
    (hw : WellFormed i) {a σ : Operation i.1 → ℕ} (hsch : IsMPMJobShopSchedule i.1 a σ) :
    ∃ τ : Operation i.1 → ℕ, IsMPMJobShopSchedule i.1 a τ ∧
      ∀ t, τ t ≤ σ t ∧ τ t < (i.1.2.1.map List.length).sum := by
  classical
  have hop (t : Operation i.1) : opLength i.1 t = 1 :=
    hw.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _)
  have hlt {t t'} (h : σ t < σ t') :
      Nat.count (· ∈ Set.range σ) (σ t) < Nat.count (· ∈ Set.range σ) (σ t') :=
    Nat.count_strict_mono (Set.mem_range_self t) h
  refine ⟨fun t => Nat.count (· ∈ Set.range σ) (σ t), ⟨hsch.1, fun t t' hne ha h h' => ?_,
    fun j k k' hk => ?_⟩, fun t => ⟨Nat.count_le _, ?_⟩⟩
  · have := hsch.2.1 t t' hne ha h h'
    rw [hop, hop] at this ⊢
    exact this.imp hlt hlt
  · have := hsch.2.2 j k k' hk
    rw [hop] at this ⊢
    exact hlt this
  · have hcard : Fintype.card (Operation i.1) = (i.1.2.1.map List.length).sum := by
      simp [Fintype.card_sigma]
    refine (Nat.count_lt_card (Set.finite_range σ) (Set.mem_range_self t)).trans_le ?_
    exact (congrArg Finset.card (Set.finite_range σ).toFinset_range).trans_le
      (Finset.card_image_le.trans_eq hcard)

/-! ### The check on decoded values -/

-- For each job, the `(machine, start)` pair of each of its operations.
private abbrev Certificate := List (List (ℕ × ℕ))

-- The operations of the jobs, as pairs of the index of a job and a position in it.
private def operations (jobs : List (List (ℕ × List ℕ))) : List (ℕ × ℕ) :=
  (List.range jobs.length).flatMap fun j =>
    (List.range (jobs.getD j []).length).map fun k => (j, k)

-- The `(machine, start)` pair of an operation.
private def slot (c : Certificate) (t : ℕ × ℕ) : ℕ × ℕ := (c.getD t.1 []).getD t.2 (0, 0)

-- The completion time of job `j`: its last operation starts one time unit earlier.
private def completion (jobs : List (List (ℕ × List ℕ))) (c : Certificate) (j : ℕ) : ℕ :=
  (slot c (j, (jobs.getD j []).length - 1)).2 + 1

-- The test of `WellFormed` (`wellFormed_iff`).
private def wellFormed (i : MultiPurposeUnitJobShopWeightedTardinessInstance) : Bool :=
  decide (i.1.1 = 2) && decide (i.2.length = i.1.2.1.length) && i.1.2.1.all fun job =>
    !job.isEmpty && job.all fun o => decide (o.1 = 1) && !o.2.isEmpty &&
      o.2.all fun M => decide (M = 1) || decide (M = 2)

-- If the operations `t` and `t'` are different, so are their slots; and `t'` starts after `t` if it
-- is the next operation of the same job.
private def compatible (c : Certificate) (t t' : ℕ × ℕ) : Bool :=
  (decide (t = t') || !decide (slot c t = slot c t')) &&
    (!decide (t' = (t.1, t.2 + 1)) || decide ((slot c t).2 < (slot c t').2))

-- The instance is well-formed, each operation has an eligible machine, every two operations are
-- compatible, and the total weighted tardiness is at most the bound.
private def check (z : MultiPurposeUnitJobShopWeightedTardinessInstance × Certificate) : Bool :=
  wellFormed z.1 &&
    ((operations z.1.1.2.1).all fun t =>
      decide ((slot z.2 t).1 ∈ ((z.1.1.2.1.getD t.1 []).getD t.2 (0, [])).2) &&
        (operations z.1.1.2.1).all (compatible z.2 t)) &&
    !decide (z.1.1.2.2 < ((List.range z.1.1.2.1.length).map fun j =>
      (z.1.2.getD j (0, 0)).2 * (completion z.1.1.2.1 z.2 j - (z.1.2.getD j (0, 0)).1)).sum)

private theorem wellFormed_iff (i : MultiPurposeUnitJobShopWeightedTardinessInstance) :
    wellFormed i = true ↔ WellFormed i := by
  have hM (M : ℕ) : M = 1 ∨ M = 2 ↔ 1 ≤ M ∧ M ≤ 2 := by omega
  simp only [wellFormed, WellFormed, MPMWellFormed, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true, List.isEmpty_eq_false_iff, decide_eq_true_eq, hM,
    and_assoc]
  refine and_congr_right fun h => ?_
  rw [h]
  simp only [forall_and]
  tauto

private theorem forall_operations {jobs : List (List (ℕ × List ℕ))} {p : ℕ × ℕ → Prop} :
    (∀ t ∈ operations jobs, p t) ↔
      ∀ t : (j : Fin jobs.length) × Fin (jobs.get j).length, p (t.1, t.2) := by
  simp only [operations, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro h ⟨j, k⟩
    exact h _ ⟨j, j.2, k, by simp, rfl⟩
  · rintro h _ ⟨j, hj, k, hk, rfl⟩
    exact h ⟨⟨j, hj⟩, k, by simpa [hj] using hk⟩

-- If the certificate `c` lists the machines `a` and the start times `σ`, the check accepts it when,
-- and only when, the instance is well-formed, `(a, σ)` is a schedule and the total weighted
-- tardiness is at most the bound.
private theorem check_iff {i : MultiPurposeUnitJobShopWeightedTardinessInstance} {c : Certificate}
    {a σ : Operation i.1 → ℕ} (h : ∀ t : Operation i.1, slot c (t.1, t.2) = (a t, σ t)) :
    check (i, c) = true ↔ WellFormed i ∧ IsMPMJobShopSchedule i.1 a σ ∧
      ∑ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).2 *
        (completion i.1.2.1 c j - (i.2.getD j (0, 0)).1) ≤ i.1.2.2 := by
  simp only [check, compatible, Bool.and_eq_true, wellFormed_iff, List.all_eq_true,
    forall_operations, h, and_assoc, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    not_lt, Bool.or_eq_true]
  refine and_congr_right fun hw => ?_
  have hop (t : Operation i.1) : opLength i.1 t = 1 :=
    hw.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _)
  have heq (t t' : Operation i.1) : ((t.1 : ℕ), (t.2 : ℕ)) = ((t'.1 : ℕ), (t'.2 : ℕ)) ↔
      t = t' := by
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := t'
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    obtain rfl := Fin.ext (congrArg Prod.fst h)
    obtain rfl := Fin.ext (congrArg Prod.snd h)
    rfl
  refine and_congr ?_ (iff_of_eq (congrArg (· ≤ _) ?_))
  · simp only [heq, IsMPMJobShopSchedule, hop, eligible, List.get_eq_getElem]
    constructor
    · refine fun H => ⟨fun t => by simpa using (H t).1, fun t t' hn ha _ _ => ?_, fun j k k' hk =>
        ((H ⟨j, k⟩).2 ⟨j, k'⟩).2.resolve_left (not_not.2 (by simp [hk]))⟩
      have := ((H t).2 t').1.resolve_left hn
      rw [ha, Prod.mk.injEq, not_and] at this
      exact Nat.lt_or_gt_of_ne (this rfl)
    · rintro ⟨h₁, h₂, h₃⟩ t
      refine ⟨by simpa using h₁ t, fun t' => ⟨or_iff_not_imp_left.2 fun hn he => ?_,
        or_iff_not_imp_left.2 fun hk => ?_⟩⟩
      · obtain ⟨ha, hσ⟩ := Prod.mk.inj he
        have := h₂ t t' hn ha one_pos one_pos
        omega
      · obtain ⟨j, k⟩ := t
        obtain ⟨j', k'⟩ := t'
        obtain ⟨hj, hk⟩ := Prod.mk.inj (not_not.1 hk)
        obtain rfl := Fin.ext hj
        exact h₃ _ k k' hk
  · exact (Fin.sum_univ_eq_sum_range (fun j => (i.2.getD j (0, 0)).2 *
      (completion i.1.2.1 c j - (i.2.getD j (0, 0)).1)) _).symm

private theorem sound {i : MultiPurposeUnitJobShopWeightedTardinessInstance} {c : Certificate}
    (h : check (i, c) = true) :
    WellFormed i ∧ MultiPurposeUnitJobShopWeightedTardinessFeasible i := by
  obtain ⟨hw, hs, hK⟩ := (check_iff (a := fun t => (slot c (t.1, t.2)).1)
    (σ := fun t => (slot c (t.1, t.2)).2) fun t => rfl).1 h
  refine ⟨hw, _, _, hs, fun j => completion i.1.2.1 c j, fun j k hk => ?_, hK⟩
  have hop : opLength i.1 ⟨j, k⟩ = 1 := hw.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _)
  have hj : (i.1.2.1.getD j []).length - 1 = k := by simp at hk ⊢; omega
  simp only [hop, completion, hj]

/-! ### Short certificates -/

private theorem exists_certificate {i : MultiPurposeUnitJobShopWeightedTardinessInstance}
    (hw : WellFormed i) (hf : MultiPurposeUnitJobShopWeightedTardinessFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤
      (bitEncode i).length * (4 * (bitEncode i).length ^ 2 + 22 * (bitEncode i).length + 1) := by
  obtain ⟨a, σ, hs, C, hC, hK⟩ := hf
  obtain ⟨τ, hτ, hle⟩ := exists_bounded_schedule hw hs
  let c : Certificate := List.ofFn fun j => List.ofFn fun k => (a ⟨j, k⟩, τ ⟨j, k⟩)
  have h (t : Operation i.1) : slot c (t.1, t.2) = (a t, τ t) := by simp [slot, c]
  refine ⟨c, (check_iff h).2 ⟨hw, hτ, (Finset.sum_le_sum fun j _ => ?_).trans hK⟩, ?_⟩
  · have hj := List.length_pos_iff.2 (hw.1.2.1 _ (List.get_mem _ j))
    let k : Fin (i.1.2.1.get j).length := ⟨(i.1.2.1.get j).length - 1, by omega⟩
    have hop : opLength i.1 ⟨j, k⟩ = 1 := hw.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _)
    have hc : completion i.1.2.1 c j = τ ⟨j, k⟩ + 1 := by
      simpa [completion, k] using congrArg Prod.snd (h ⟨j, k⟩)
    rw [hc, hC j k (Nat.sub_add_cancel hj), hop]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.succ_le_succ (hle _).1) _)
  set L := (bitEncode i).length
  have hjobs : (bitEncode i.1.2.1).length ≤ L :=
    (PolyRaw.length_encode_fst_le i.1.2).trans
      ((PolyRaw.length_encode_snd_le i.1).trans (PolyRaw.length_encode_fst_le i))
  have hN : (i.1.2.1.map List.length).sum ≤ L :=
    (sum_le_of_decode _ (fun _ _ h => decoded_list_length_le h) (bitDecode_bitEncode _)).trans hjobs
  have hrow : ∀ r ∈ c, (bitEncode r).length ≤ L * (2 * (L + 5) + 1) := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hr
    refine (PolyRaw.length_encode_list_le _ (L + 5) fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
      have ha := (hw.1.2.2.2 _ (List.get_mem _ _) _ (List.get_mem _ _) _ (hs.1 ⟨j, k⟩)).2
      rw [hw.1.1] at ha
      have h₁ : (a ⟨j, k⟩).size ≤ 2 := Nat.size_le.2 (Nat.lt_succ_of_le (ha.trans (by decide)))
      have h₂ := (Cslib.Complexity.PolyTimeKit.size_le_self _).trans ((hle ⟨j, k⟩).2.le.trans hN)
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · rw [List.length_ofFn]
      exact (List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem _ j))).trans hN
  refine (PolyRaw.length_encode_list_le c _ hrow).trans ?_
  rw [List.length_ofFn]
  exact (Nat.mul_le_mul_right _ ((PolyRaw.length_le_encode_list _).trans hjobs)).trans_eq (by ring)

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check wellFormed operations completion compatible slot
  fun_prop

/-- **MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|p_ij=1|Σw_iT_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiPurposeUnitJobShopWeightedTardiness_mem_NP :
    multiPurposeUnitJobShopWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  have cj := polyCanonical_list (polyCanonical_prod cn (polyCanonical_list cn))
  have dj := polyDecodable_list (polyDecodable_prod dn (polyDecodable_list dn))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧
      MultiPurposeUnitJobShopWeightedTardinessFeasible i)
    (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cj) cn)) cp)
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dj) dn)) dp)
    (polyCanonical_list cp) (polyDecodable_list dp) (fun x => ?_) polyRaw_check (fun _ _ => sound)
    (Polynomial.X * (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 22 * Polynomial.X + 1))
    fun i ⟨hw, hf⟩ => by simpa using exists_certificate hw hf
  unfold multiPurposeUnitJobShopWeightedTardinessDec
  cases bitDecode (α := MultiPurposeUnitJobShopWeightedTardinessInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness
