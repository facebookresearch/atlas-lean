/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import Mathlib.Algebra.BigOperators.Fin

/-!
# Membership in NP for the two-machine MPT open shop with chains and total tardiness

A certificate gives start times, an allowance for each job's tardiness, and a list of indices
for the bounded quantifiers. The verifier checks that the list covers every required index.
Precedence at a single stage already rules out cycles. With unit processing times, disjointness
means unequal starts, and a job meets its allowance exactly when every operation starts strictly
before its due date plus the allowance.

The decoded tests work with noncanonical number payloads. They use binary addition for each
extended deadline and the list sum for the overall budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (size_add_le)
open MultipurposeFlowShopPrecedenceMakespan (completionTime StagesWellFormed)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopPrecedenceSchedule)
open F3UnitChainsLateJobs (ChainsWellFormed)
open UnitFlowShopPrecedenceMakespan (UnitJobs)

/-! ### Certificate conditions -/

private abbrev Input := MultiprocessorTaskOpenShopChainsTardinessInstance

-- Indices, rows of start times, and tardiness allowances.
private abbrev Witness := List ℕ × List (List ℕ) × List ℕ

-- Missing entries denote time zero. This still defines a total schedule; all the feasibility
-- constraints apply also to those entries. The canonical witness fills the entire rectangle.
private def start (w : Witness) (j s : ℕ) : ℕ := (w.2.1.getD j []).getD s 0

private def Covers (l : List ℕ) (n : ℕ) : Prop :=
  0 ∈ l ∧ ∀ a ∈ l, a < n → a + 1 ∈ l

private def Below (l : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ a ∈ l, a < n → P a

private def stages (i : Input) (w : Witness) : Prop :=
  i.1 = 2 ∧ 0 < i.2.1.length ∧ (∀ M ∈ i.2.1, ∀ k ∈ M, k < i.1) ∧
  Below w.1 i.2.1.length fun s => Below w.1 i.2.1.length fun t =>
    (∀ m ∈ i.2.1.getD s [], m ∈ i.2.1.getD t []) →
    (∀ m ∈ i.2.1.getD t [], m ∈ i.2.1.getD s []) → s = t

private def arcs (i : Input) (w : Witness) : Prop :=
  (∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length) ∧
  Below w.1 i.2.2.2.1.length fun j => Below w.1 i.2.2.2.1.length fun k =>
    ((i.2.2.2.1.getD j (0, 0)).1 = (i.2.2.2.1.getD k (0, 0)).1 → j = k) ∧
    ((i.2.2.2.1.getD j (0, 0)).2 = (i.2.2.2.1.getD k (0, 0)).2 → j = k)

private def ordered (i : Input) (w : Witness) : Prop :=
  ∀ e ∈ i.2.2.2.1, Below w.1 i.2.1.length fun s => Below w.1 i.2.1.length fun t =>
    start w e.1 s < start w e.2 t

private def separated (i : Input) (w : Witness) : Prop :=
  Below w.1 i.2.2.1.length fun j => Below w.1 i.2.2.1.length fun k =>
  Below w.1 i.2.1.length fun s => Below w.1 i.2.1.length fun t =>
    start w j s = start w k t →
      (j = k → s = t) ∧ (∀ m ∈ i.2.1.getD s [], m ∈ i.2.1.getD t [] → j = k)

private def budget (i : Input) (w : Witness) : Prop :=
  w.2.2.length = i.2.2.1.length ∧ ¬ i.2.2.2.2 < w.2.2.sum ∧
  Below w.1 i.2.2.1.length fun j => Below w.1 i.2.1.length fun s =>
    start w j s < (i.2.2.1.getD j ([], 0)).2 + w.2.2.getD j 0

private def check (i : Input) (w : Witness) : Prop :=
  Covers w.1 i.2.1.length ∧ Covers w.1 i.2.2.1.length ∧ Covers w.1 i.2.2.2.1.length ∧
  stages i w ∧ (∀ j ∈ i.2.2.1, j.1.length = i.2.1.length ∧ ∀ p ∈ j.1, p = 1) ∧
  arcs i w ∧ ordered i w ∧ separated i w ∧ budget i w

-- Apply the closure rules to each field and to the body of every bounded quantifier.
private theorem probeCheck : Test (fun x : Input × Witness => check x.1 x.2) := by
  unfold check stages arcs ordered separated budget start Covers Below
  apply_rules (maxDepth := 800) [Test.and, Test.all, Test.not, Test.imp, Test.mem, Test.eq,
    Test.lt, Readable.input, Readable.const, Readable.get, Readable.len, Readable.sum,
    Readable.add, Readable.fst, Readable.snd]

/-! ### Correctness of the certificate conditions -/

private theorem Covers.below {l : List ℕ} {n : ℕ} (h : Covers l n) (P : ℕ → Prop) :
    Below l n P ↔ ∀ a : Fin n, P a := by
  have hm (a : ℕ) (ha : a ≤ n) : a ∈ l := by
    induction a with
    | zero => exact h.1
    | succ a ih => exact h.2 _ (ih (by omega)) ha
  exact ⟨fun hb a => hb _ (hm _ a.isLt.le) a.isLt, fun hb a _ ha => hb ⟨a, ha⟩⟩

private theorem stages_iff {i : Input} {w : Witness} (hs : Covers w.1 i.2.1.length) :
    stages i w ↔ i.1 = 2 ∧ StagesWellFormed i.1 i.2.1 := by
  simp only [stages, hs.below, StagesWellFormed, List.length_pos_iff_ne_nil]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h a b he
    simp only [List.getElem_map] at he
    have ha : a.val < i.2.1.length := by simpa using a.isLt
    have hb : b.val < i.2.1.length := by simpa using b.isLt
    apply Fin.ext
    apply h ⟨_, ha⟩ ⟨_, hb⟩
    all_goals
      simpa only [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb,
        ← List.mem_toFinset, he] using fun m (hm : m ∈ i.2.1[b.val].toFinset) => hm
  · intro h s t hst hts
    rw [List.getD_eq_getElem _ _ s.isLt, List.getD_eq_getElem _ _ t.isLt] at hst hts
    have he := @h ⟨s.val, by simp⟩ ⟨t.val, by simp⟩ (by
      simp only [List.getElem_map]
      exact Finset.ext fun m => by simpa using (show m ∈ i.2.1[s.val] ↔ m ∈ i.2.1[t.val] from
        ⟨hst m, hts m⟩))
    exact Fin.mk.inj he

private theorem arcs_iff {i : Input} {w : Witness} (ha : Covers w.1 i.2.2.2.1.length)
    (hs : Covers w.1 i.2.1.length) (hn : 0 < i.2.1.length) (ho : ordered i w) :
    arcs i w ↔ ChainsWellFormed i.2.2.1.length i.2.2.2.1 := by
  simp only [arcs, ha.below]
  simp only [ordered, hs.below] at ho
  constructor
  · rintro ⟨hb, hu⟩
    have hu' (j k : Fin i.2.2.2.1.length) := hu j k
    simp only [List.getD_eq_getElem _ _ (Fin.isLt _)] at hu'
    refine ⟨List.nodup_iff_injective_get.mpr ?_, hb, ?_, ?_, ?_⟩
    · intro j k he
      exact Fin.ext ((hu' j k).1 (congrArg Prod.fst he))
    · intro a ha' b hb' he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha'
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb'
      exact congrArg _ (Fin.ext ((hu' j k).1 he))
    · intro a ha' b hb' he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha'
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb'
      exact congrArg _ (Fin.ext ((hu' j k).2 he))
    · have inc {a b : ℕ} (h : Relation.TransGen (fun x y => (x, y) ∈ i.2.2.2.1) a b) :
          start w a 0 < start w b 0 := by
        induction h with
        | single h => exact ho _ h ⟨0, hn⟩ ⟨0, hn⟩
        | tail _ h ih => exact ih.trans (ho _ h ⟨0, hn⟩ ⟨0, hn⟩)
      exact fun _ h => lt_irrefl _ (inc h)
  · rintro ⟨hd, hb, hout, hin, -⟩
    refine ⟨hb, fun j k => ?_⟩
    rw [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ k.isLt]
    have inj := List.nodup_iff_injective_getElem.mp hd
    exact ⟨fun h => congrArg Fin.val (@inj j k (hout _ (List.getElem_mem j.isLt) _
      (List.getElem_mem k.isLt) h)), fun h => congrArg Fin.val (@inj j k (hin _
        (List.getElem_mem j.isLt) _ (List.getElem_mem k.isLt) h))⟩

private abbrev Times (i : Input) := Fin i.2.2.1.length → Fin i.2.1.length → ℕ

private theorem schedule_iff {i : Input} {w : Witness} (hs : Covers w.1 i.2.1.length)
    (hj : Covers w.1 i.2.2.1.length)
    (hb : ∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length)
    (σ : Times i) (he : ∀ j s, start w j.val s.val = σ j s) :
    ordered i w ∧ separated i w ↔ IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ := by
  simp only [ordered, separated, hs.below, hj.below, he, List.getD_eq_getElem _ _ (Fin.isLt _),
    Fin.val_inj, IsMPTOpenShopPrecedenceSchedule,
    MultiprocessorTaskOpenShopPrecedenceMakespan.IsMPTOpenShopSchedule,
    Nat.Ico_succ_singleton, Finset.disjoint_singleton, completionTime, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left, Nat.succ_le_iff]
  constructor
  · rintro ⟨ho, hsep⟩
    refine ⟨⟨fun j s t hst eq => hst ((hsep j j s t eq).1 rfl), ?_⟩, ?_⟩
    · rintro j s k t hne ⟨m, hm, hm'⟩ eq
      have hjk := (hsep j k s t eq).2 m hm hm'
      exact hne (Prod.ext hjk ((hsep j k s t eq).1 hjk))
    · intro j k h t s
      rw [← he, ← he]
      exact ho (j.val, k.val) h s t
  · rintro ⟨⟨hjob, hmach⟩, hprec⟩
    constructor
    · intro e h s t
      let j : Fin i.2.2.1.length := ⟨e.1, (hb e h).1⟩
      let k : Fin i.2.2.1.length := ⟨e.2, (hb e h).2⟩
      exact (he j s).trans_lt ((hprec j k h t s).trans_eq (he k t).symm)
    · intro j k s t eq
      constructor
      · rintro rfl
        exact of_not_not fun h => hjob j s t h eq
      · intro m hm hm'
        by_contra h
        exact hmach j s k t (fun e => h (congrArg Prod.fst e)) ⟨m, hm, hm'⟩ eq

private def late (i : Input) (σ : Times i) (j : Fin i.2.2.1.length) : ℕ :=
  completionTime (fun _ _ => 1) σ j - dueDate i j

private theorem budget_iff {i : Input} {w : Witness} (hs : Covers w.1 i.2.1.length)
    (hj : Covers w.1 i.2.2.1.length) (σ : Times i) (he : ∀ j s, start w j.val s.val = σ j s) :
    budget i w ↔ w.2.2.length = i.2.2.1.length ∧ w.2.2.sum ≤ i.2.2.2.2 ∧
      ∀ j, late i σ j ≤ w.2.2.getD j.val 0 := by
  simp only [budget, hs.below, hj.below, not_lt, late, Nat.sub_le_iff_le_add, dueDate,
    completionTime, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Nat.succ_le_iff,
    List.getD_eq_getElem _ _ (Fin.isLt _), he, List.get_eq_getElem, add_comm]

private theorem sound {i : Input} {w : Witness} (hc : check i w) :
    WellFormed i ∧ MultiprocessorTaskOpenShopChainsTardinessFeasible i := by
  obtain ⟨hs, hj, ha, hst, hu, har, ho, hsep, hcost⟩ := hc
  have hstage := (stages_iff hs).mp hst
  have hchains := (arcs_iff ha hs hst.2.1 ho).mp har
  let σ : Times i := fun j s => start w j.val s.val
  have hσ := (schedule_iff hs hj har.1 σ (fun _ _ => rfl)).mp ⟨ho, hsep⟩
  obtain ⟨hlen, hsum, hlate⟩ := (budget_iff hs hj σ (fun _ _ => rfl)).mp hcost
  refine ⟨⟨hstage.1, hstage.2, ?_, hchains⟩, σ, hσ, ?_⟩
  · simpa [UnitJobs] using hu
  · have he : List.ofFn (fun j : Fin i.2.2.1.length => w.2.2.getD j.val 0) = w.2.2 := by
      apply List.ext_getElem (by simp [hlen])
      intro j _ h
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h]
    apply le_trans (Finset.sum_le_sum (fun j _ => hlate j))
    rwa [← Fin.sum_ofFn, he]

private def indices (i : Input) :=
  List.range (max i.2.1.length (max i.2.2.1.length i.2.2.2.1.length) + 1)

private def witness (i : Input) (σ : Times i) : Witness :=
  (indices i, List.ofFn (fun j => List.ofFn (σ j)), List.ofFn (late i σ))

private theorem complete {i : Input} (hw : WellFormed i) {σ : Times i}
    (hσ : IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ)
    (hcost : ∑ j, late i σ j ≤ i.2.2.2.2) : check i (witness i σ) := by
  have cover (n : ℕ) (hn : n ≤ max i.2.1.length (max i.2.2.1.length i.2.2.2.1.length)) :
      Covers (witness i σ).1 n := by
    simp only [Covers, witness, indices, List.mem_range]
    exact ⟨by omega, fun a _ ha => by omega⟩
  have hs := cover i.2.1.length (by omega)
  have hj := cover i.2.2.1.length (by omega)
  have ha := cover i.2.2.2.1.length (by omega)
  have he (j : Fin i.2.2.1.length) (s : Fin i.2.1.length) :
      start (witness i σ) j.val s.val = σ j s := by
    simp [start, witness, List.getD]
  obtain ⟨ho, hsep⟩ := (schedule_iff hs hj hw.2.2.2.2.1 σ he).mpr hσ
  have hst := (stages_iff hs).mpr (show i.1 = 2 ∧ StagesWellFormed i.1 i.2.1 from
    ⟨hw.1, hw.2.1⟩)
  refine ⟨hs, hj, ha, hst, ?_, (arcs_iff ha hs hst.2.1 ho).mpr hw.2.2.2, ho, hsep,
    (budget_iff hs hj σ he).mpr ?_⟩
  · simpa [UnitJobs] using hw.2.2.1
  · simp [witness, Fin.sum_ofFn, hcost, List.getD]

/-! ### Size of a canonical witness

A start is bounded by the job's due date plus the whole budget. The binary size of either
summand is controlled by the length of the original input, not its canonical re-encoding.
-/

private theorem size_data {x : List Bool} {i : Input} (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧ i.2.2.2.1.length ≤ x.length ∧
    i.2.2.2.2.size ≤ x.length + 1 ∧ ∀ j, (dueDate i j).size ≤ x.length := by
  obtain ⟨m, r, h₀, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨s, q, h₁, hs, hq⟩ := decoded_pair_parts hr
  obtain ⟨jobs, p, h₂, hj, hp⟩ := decoded_pair_parts hq
  obtain ⟨a, k, h₃, ha, hk⟩ := decoded_pair_parts hp
  have hlen := congrArg List.length h₀
  simp only [h₁, h₂, h₃, List.length_append, length_delimit] at hlen
  have hs' := decoded_list_length_le hs
  have hj' := decoded_list_length_le hj
  have ha' := decoded_list_length_le ha
  have hk' := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, show decodeNat k = i.2.2.2.2 from Option.some.inj hk] at hk'
  refine ⟨hs'.trans (by omega), hj'.trans (by omega), ha'.trans (by omega),
    hk'.trans (by omega), fun j => ?_⟩
  let sizeDue := fun job : List ℕ × ℕ => job.2.size
  have hsum : (i.2.2.1.map sizeDue).sum ≤ jobs.length := by
    refine sum_le_of_decode sizeDue ?_ hj
    rintro b ⟨times, d⟩ hb
    obtain ⟨v, u, rfl, -, hu⟩ := decoded_pair_parts hb
    have hd := Cslib.Complexity.FramedCNF.length_normalizeNat_le u
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, show decodeNat u = d from Option.some.inj hu] at hd
    simp only [sizeDue, List.length_append, length_delimit]
    omega
  exact (List.le_sum_of_mem (List.mem_map_of_mem (f := sizeDue) (i.2.2.1.get_mem j))).trans
    (hsum.trans (by omega))

private theorem witness_length {x : List Bool} {i : Input} (hx : bitDecode x = some i) {σ : Times i}
    (hcost : ∑ j, late i σ j ≤ i.2.2.2.2) :
    (bitEncode (witness i σ)).length ≤ 32 * (x.length + 1) ^ 3 := by
  obtain ⟨hs, hj, ha, hk, hd⟩ := size_data hx
  have hl (j) : late i σ j ≤ i.2.2.2.2 :=
    (Finset.single_le_sum (f := late i σ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans hcost
  have hstart (j s) : (σ j s).size ≤ x.length + 2 := by
    have ht := hl j
    unfold late at ht
    have hu : σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
      Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
    have hle : σ j s ≤ dueDate i j + i.2.2.2.2 := by omega
    exact (Nat.size_le_size hle).trans ((size_add_le _ _).trans
      (Nat.add_le_add_right (max_le ((hd j).trans (Nat.le_succ _)) hk) 1))
  have hidx := bounded_nat_list_encode_length_le (indices i) (x.length + 1)
    (by simp [indices, hs, hj, ha]) (by simp [indices]; omega)
  have hlate : (bitEncode (List.ofFn (late i σ))).length ≤ listSize x.length (x.length + 1) := by
    refine list_bound (by simpa using hj) ?_
    simp only [List.forall_mem_ofFn_iff, BinaryNatEncoding.length_bitEncode]
    exact fun j => (Nat.size_le_size (hl j)).trans hk
  have hrows : (bitEncode (List.ofFn (fun j => List.ofFn (σ j)))).length ≤
      listSize x.length (listSize x.length (x.length + 2)) := by
    refine list_bound (by simpa using hj) ?_
    rw [List.forall_mem_ofFn_iff]
    intro j
    refine list_bound (by simpa using hs) ?_
    simpa only [List.forall_mem_ofFn_iff, BinaryNatEncoding.length_bitEncode] using hstart j
  refine (pair_bound hidx (pair_bound hrows hlate)).trans ?_
  unfold pairSize listSize
  nlinarith

/-- **`OMPT2|chains; p_ij = 1|∑ T_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopChainsTardiness_mem_NP :
    multiprocessorTaskOpenShopChainsTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyDecodable Input := by
    apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat]
  have hw : PolyDecodable Witness := by
    apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat]
  refine DecodedInputTests.mem_NP_of_checks (check := check)
    (good := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopChainsTardinessFeasible i)
    hi hw (Polynomial.C 32 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    probeCheck (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := Input) x <;>
      simp [multiprocessorTaskOpenShopChainsTardinessDec, hx]
  · rintro x i hx ⟨hwf, σ, hσ, hcost⟩
    exact ⟨witness i σ, complete hwf hσ hcost, by simpa using witness_length hx (σ := σ) hcost⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness
