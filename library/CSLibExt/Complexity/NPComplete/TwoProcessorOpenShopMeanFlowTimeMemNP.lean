/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.FinCases

/-!
# NP membership for two-processor open-shop mean flow time

In job order, record the two start and finish times, the remaining job count and the
remaining sum of completion times. Comparing consecutive records with a final zero record
checks both suffix statistics. The count gives distinct labels even for zero-duration jobs,
so an all-pairs test can enforce injectivity without confusing a job with another copy.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTime

open OpenShopScheduling (OpenShopSchedulingInstance)
open NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)
open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- A slot holds (start, end) on processor 0 and (start, end) on processor 1.
private abbrev Slot := (ℕ × ℕ) × (ℕ × ℕ)
-- The two suffix statistics include the current job.
private abbrev Row := ℕ × ℕ × Slot

private def finish (s : Slot) := max s.1.2 s.2.2

private def localOK (a b : ℕ) (s : Slot) : Bool :=
  decide (s.1.1 + a = s.1.2) && decide (s.2.1 + b = s.2.2) &&
    !decide (max s.1.1 s.2.1 < min s.1.2 s.2.2)

private def jobOK (j : List ℕ) (s : Slot) : Bool :=
  decide (j.length = 2) && localOK (j.getD 0 0) (j.getD 1 0) s

-- For an ordered pair of different jobs, it suffices to test the forward implication.
private def ordered (u v : ℕ × ℕ) : Bool :=
  !decide (u.1 = v.1) && (!decide (u.1 < v.1) || !decide (v.1 < u.2))

private def compatible (s t : Slot) : Bool := ordered s.1 t.1 && ordered s.2 t.2

private def Valid (jobs : List (List ℕ)) (K : ℕ) (d : Fin jobs.length → Slot) : Prop :=
  0 < jobs.length ∧ (∀ j, jobOK (jobs.get j) (d j) = true) ∧
    (∀ j k, j ≠ k → compatible (d j) (d k) = true) ∧ (∑ j, finish (d j)) ≤ K

private theorem job_spec (j : List ℕ) (s : Slot) : jobOK j s = true ↔
    j.length = 2 ∧ s.1.1 + j.getD 0 0 = s.1.2 ∧ s.2.1 + j.getD 1 0 = s.2.2 ∧
    Disjoint (Set.Ico s.1.1 s.1.2) (Set.Ico s.2.1 s.2.2) := by
  simp only [jobOK, localOK, Set.Ico_disjoint_Ico, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, and_assoc]

private theorem ordered_spec (u v : ℕ × ℕ) : ordered u v = true ↔
    u.1 ≠ v.1 ∧ (u.1 < v.1 → u.2 ≤ v.1) := by
  simp [ordered, imp_iff_not_or]

private theorem sup_two (f : Fin 2 → ℕ) : Finset.univ.sup f = max (f 0) (f 1) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _))

private theorem valid_iff (J : List (List ℕ)) (K : ℕ) :
    (∃ d, Valid J K d) ↔
      WellFormed (2, J, K) ∧ TwoProcessorOpenShopMeanFlowTimeFeasible (2, J, K) := by
  constructor
  · rintro ⟨d, hn, hj, hp, hs⟩
    have h j := (job_spec _ _).mp (hj j)
    simp only [compatible, Bool.and_eq_true, ordered_spec] at hp
    let σ : Fin 2 → Fin J.length → ℕ := fun p j => if p = 0 then (d j).1.1 else (d j).2.1
    have h₀ (j : Fin J.length) : σ 0 j + taskLength (2, J, K) 0 j = (d j).1.2 :=
      (h j).2.1
    have h₁ (j : Fin J.length) : σ 1 j + taskLength (2, J, K) 1 j = (d j).2.2 :=
      (h j).2.2.1
    have hsum : (∑ j, Finset.univ.sup (fun p => σ p j + taskLength (2, J, K) p j)) ≤ K := by
      simpa only [sup_two, h₀, h₁, finish] using hs
    refine ⟨⟨rfl, ?_, hn⟩, σ, ⟨?_, ?_, ?_, ?_⟩, hsum⟩
    · intro job hm
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hm
      exact (h j).1
    · intro p j k he
      by_contra hne
      change Fin 2 at p
      fin_cases p
      · exact (hp j k hne).1.1 he
      · exact (hp j k hne).2.1 he
    · intro p j k hlt
      have hne : k ≠ j := fun e => (ne_of_lt hlt) (congrArg (σ p) e)
      change Fin 2 at p
      fin_cases p
      · exact (h₀ k).le.trans ((hp k j hne).1.2 hlt)
      · exact (h₁ k).le.trans ((hp k j hne).2.2 hlt)
    · intro j p q hne
      change Fin 2 at p q
      have hd := (h j).2.2.2
      rw [← h₀ j, ← h₁ j] at hd
      fin_cases p <;> fin_cases q
      · exact (hne rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hne rfl).elim
    · intro p j
      exact (Finset.le_sup (f := fun q => σ q j + taskLength (2, J, K) q j)
        (Finset.mem_univ p)).trans ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)).trans hsum)
  · rintro ⟨⟨_, hw, hn⟩, σ, ⟨hi, ho, hd, _⟩, hs⟩
    let t (p : Fin 2) (j : Fin J.length) := (σ p j, σ p j + taskLength (2, J, K) p j)
    refine ⟨fun j => (t 0 j, t 1 j), hn, fun j => (job_spec _ _).mpr ?_, ?_, ?_⟩
    · exact ⟨hw _ (List.get_mem _ _), rfl, rfl, hd j 0 1 (show (0 : Fin 2) ≠ 1 by decide)⟩
    · intro j k hne
      have h (p : Fin 2) : ordered (t p j) (t p k) = true :=
        (ordered_spec _ _).mpr ⟨(hi p).ne hne, ho p k j⟩
      exact Bool.and_eq_true_iff.mpr ⟨h 0, h 1⟩
    · simpa only [sup_two, finish, t] using hs

/-! ### Suffix counts and sums -/

private def stopRow : Row := (0, 0, (0, 0), (0, 0))

private def record : List Slot → List Row
  | [] => []
  | s :: ss => (ss.length + 1, finish s + (ss.map finish).sum, s) :: record ss

private def step (r t : Row) : Bool :=
  decide (t.1 + 1 = r.1) && decide (finish r.2.2 + t.2.1 = r.2.1)

private def links (rs : List Row) : Bool :=
  (rs.zip (rs.tail ++ [stopRow])).all fun p => step p.1 p.2

private theorem links_cons (r : Row) (rs : List Row) :
    links (r :: rs) = (step r (rs.headD stopRow) && links rs) := by
  cases rs <;> simp [links]

private theorem record_head (ss : List Slot) :
    ((record ss).headD stopRow).1 = ss.length ∧
    ((record ss).headD stopRow).2.1 = (ss.map finish).sum := by
  cases ss <;> simp [record, stopRow]

private theorem links_iff (rs : List Row) : links rs = true ↔ ∃ ss, rs = record ss := by
  induction rs with
  | nil => exact iff_of_true rfl ⟨[], rfl⟩
  | cons r rs ih =>
    rw [links_cons, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hl, ss, rfl⟩
      simp only [step, Bool.and_eq_true, decide_eq_true_eq, (record_head ss).1,
        (record_head ss).2] at hl
      exact ⟨r.2.2 :: ss, congrArg (· :: record ss) (Prod.ext hl.1.symm
        (Prod.ext hl.2.symm rfl))⟩
    · rintro ⟨_ | ⟨s, ss⟩, he⟩
      · contradiction
      simp only [record, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨?_, ss, rfl⟩
      simp only [step, (record_head ss).1, (record_head ss).2, decide_true, Bool.and_self]

private theorem length_record (ss : List Slot) : (record ss).length = ss.length := by
  induction ss <;> simp_all [record]

private theorem record_get (ss : List Slot) (i : ℕ) (hi : i < ss.length) :
    ((record ss)[i]'(by rwa [length_record])).1 = ss.length - i ∧
    ((record ss)[i]'(by rwa [length_record])).2.2 = ss[i] := by
  induction ss generalizing i with
  | nil => contradiction
  | cons s ss ih =>
    cases i with
    | zero => simp [record]
    | succ i => simpa [record] using ih i (Nat.lt_of_succ_lt_succ hi)

private def pairOK (r t : Row) := decide (r.1 = t.1) || compatible r.2.2 t.2.2

private abbrev Accept (J : List (List ℕ)) (K : ℕ) (rs : List Row) : Prop :=
  J.length = rs.length ∧ 0 < rs.length ∧ links rs = true ∧
  (rs.headD stopRow).2.1 ≤ K ∧
  (∀ p ∈ J.zip rs, jobOK p.1 p.2.2.2 = true) ∧
  ∀ r ∈ rs, ∀ t ∈ rs, pairOK r t = true

private theorem accept_record (J : List (List ℕ)) (K : ℕ) (d : Fin J.length → Slot) :
    Accept J K (record (List.ofFn d)) ↔ Valid J K d := by
  let rs := record (List.ofFn d)
  have hl : rs.length = J.length := by simp [rs, length_record]
  let row (j : Fin J.length) := rs[j.val]'(by rw [hl]; exact j.isLt)
  have hr (j : Fin J.length) : (row j).1 = J.length - j.val ∧ (row j).2.2 = d j := by
    simpa [row, rs] using record_get (List.ofFn d) j.val (by simp)
  have hm (r : Row) : r ∈ rs ↔ ∃ j, row j = r := by
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
      exact ⟨⟨i, by rwa [← hl]⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact List.getElem_mem _
  have hz (p : List ℕ × Row) : p ∈ J.zip rs ↔ ∃ j, (J.get j, row j) = p := by
    have hh : (J.zip rs).length = J.length := by simp [hl]
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
      exact ⟨⟨i, by rwa [← hh]⟩, (List.getElem_zip (h := hi)).symm⟩
    · rintro ⟨j, rfl⟩
      have hi : j.val < (J.zip rs).length := by rw [hh]; exact j.isLt
      exact List.mem_iff_getElem.mpr ⟨_, hi, List.getElem_zip⟩
  have hp (j k : Fin J.length) : pairOK (row j) (row k) = true ↔
      (j ≠ k → compatible (d j) (d k) = true) := by
    have he : J.length - j.val = J.length - k.val ↔ j = k := by omega
    simp only [pairOK, Bool.or_eq_true, decide_eq_true_eq, (hr j).1, (hr k).1,
      (hr j).2, (hr k).2, he, imp_iff_not_or, not_not]
  have hlink : links rs = true := (links_iff _).mpr ⟨_, rfl⟩
  have hsum : (rs.headD stopRow).2.1 = ∑ j, finish (d j) := by
    rw [(record_head (List.ofFn d)).2, List.map_ofFn, List.sum_ofFn]; rfl
  change Accept J K rs ↔ _
  simp only [Accept, Valid, hl, hlink, hsum, hz, hm, true_and]
  constructor
  · rintro ⟨hn, hs, hj, hpair⟩
    refine ⟨hn, fun j => ?_, fun j k => (hp j k).mp
      (hpair _ ⟨j, rfl⟩ _ ⟨k, rfl⟩), hs⟩
    rw [← (hr j).2]
    exact hj _ ⟨j, rfl⟩
  · rintro ⟨hn, hj, hpair, hs⟩
    refine ⟨hn, hs, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      simpa only [(hr j).2] using hj j
    · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
      exact (hp j k).mpr (hpair j k)

private def checks (i : OpenShopSchedulingInstance) (rs : List Row) : Bool :=
  decide (i.1 = 2 ∧ Accept i.2.1 i.2.2 rs)

attribute [local fun_prop] PolyRaw.le PolyRaw.tail PolyRaw.zip in
private theorem polyCheck :
    PolyRaw (fun z : OpenShopSchedulingInstance × List Row => checks z.1 z.2) := by
  simp only [checks, Accept, ↓List.decide_forall_mem, Bool.decide_and, Bool.decide_eq_true,
    links, step, finish, jobOK, localOK, pairOK, compatible, ordered, max_def, min_def]
  fun_prop

/-! ### A quadratic witness bound -/

-- Each field uses at most B bits. The nested products and outer list frame give
-- multiplicities 4, 4, 8, 4, 4, 2 for the six fields and thirteen delimiter bits per row.
private theorem record_bound (ss : List Slot) (B K : ℕ) (hn : ss.length ≤ B)
    (hk : K.size ≤ B) (hs : (ss.map finish).sum ≤ K)
    (ht : ∀ s ∈ ss, s.1.1 ≤ s.1.2 ∧ s.2.1 ≤ s.2.2) :
    (bitEncode (record ss)).length ≤ ss.length * (26 * B + 13) := by
  induction ss with
  | nil => exact Nat.zero_le _
  | cons s ss ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hn hs
    have tail := ih (by omega) (by omega) fun t h => ht t (List.mem_cons_of_mem _ h)
    obtain ⟨ha, hc⟩ := ht s List.mem_cons_self
    have hcount : (ss.length + 1).size ≤ B :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
    have hsum := (Nat.size_le_size hs).trans hk
    have hb := (Nat.size_le_size ((le_max_left s.1.2 s.2.2).trans
      ((Nat.le_add_right (finish s) _).trans hs))).trans hk
    have hd := (Nat.size_le_size ((le_max_right s.1.2 s.2.2).trans
      ((Nat.le_add_right (finish s) _).trans hs))).trans hk
    have ha' := (Nat.size_le_size ha).trans hb
    have hc' := (Nat.size_le_size hc).trans hd
    simp only [record, PolyRaw.encode_cons, List.length_append, length_delimit,
      PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, List.length_cons]
    rw [Nat.add_mul, one_mul]
    omega

private theorem witness_bound {J : List (List ℕ)} {K : ℕ} {d : Fin J.length → Slot}
    (h : Valid J K d) :
    let n := (bitEncode ((2 : ℕ), J, K)).length
    (bitEncode (record (List.ofFn d))).length ≤ n * (26 * n + 13) := by
  intro n
  have hJK : (bitEncode (J, K)).length ≤ n := PolyRaw.length_encode_snd_le ((2 : ℕ), J, K)
  have hn : (List.ofFn d).length ≤ n := by
    rw [List.length_ofFn]
    exact (PolyRaw.length_le_encode_list J).trans ((PolyRaw.length_encode_fst_le (J, K)).trans hJK)
  have hk : K.size ≤ n := by
    rw [← BinaryNatEncoding.length_bitEncode]
    exact (PolyRaw.length_encode_snd_le (J, K)).trans hJK
  refine (record_bound _ n K hn hk ?_ ?_).trans (Nat.mul_le_mul_right _ hn)
  · simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h.2.2.2
  · intro s hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨_, ha, hb, _⟩ := (job_spec _ _).mp (h.2.1 j)
    exact ⟨ha ▸ Nat.le_add_right _ _, hb ▸ Nat.le_add_right _ _⟩

/-- **TWO-PROCESSOR OPEN-SHOP MEAN FLOW TIME `O2||∑ C_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorOpenShopMeanFlowTime_mem_NP :
    twoProcessorOpenShopMeanFlowTimeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TwoProcessorOpenShopMeanFlowTimeFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn)) dn))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cp cp))))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dp dp))))
    (fun x => ?_) polyCheck ?_
    (Polynomial.X * (Polynomial.C 26 * Polynomial.X + Polynomial.C 13)) ?_
  · unfold twoProcessorOpenShopMeanFlowTimeDec
    cases bitDecode (α := OpenShopSchedulingInstance) x <;> simp
  · rintro ⟨m, J, K⟩ rs hw
    simp only [checks, decide_eq_true_eq] at hw
    obtain ⟨rfl, h⟩ := hw
    obtain ⟨ss, rfl⟩ := (links_iff _).mp h.2.2.1
    have hl : ss.length = J.length := (length_record ss).symm.trans h.1.symm
    obtain ⟨d, rfl⟩ : ∃ d : Fin J.length → Slot, ss = List.ofFn d := by
      rw [← hl]
      exact ⟨ss.get, (List.ofFn_get ss).symm⟩
    exact (valid_iff J K).mp ⟨d, (accept_record J K d).mp h⟩
  · rintro ⟨m, J, K⟩ h
    have hm : m = 2 := h.1.1
    subst m
    obtain ⟨d, hd⟩ := (valid_iff J K).mpr h
    refine ⟨record (List.ofFn d), ?_, by simpa using witness_bound hd⟩
    exact decide_eq_true ⟨rfl, (accept_record J K d).mpr hd⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTime
