/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachinesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Three-processor multiprocessor-task open shop belongs to NP

The certificate gives a table of start and finish times. To check every task and every pair of
conflicting tasks by scans over frames, it also supplies a list of indices. We check that the list
contains the two dimensions and is closed under taking predecessors of positive numbers. Thus it
cannot skip any row or column. A feasible schedule gives such a certificate of length at most
`26 * (x.length + 1) ^ 3`, since each endpoint is at most the makespan bound. We never count up
to that binary bound.

`Reads` and `Checks` assemble the verifier from polynomial-time operations on raw frames. The
checks work for every payload the decoder accepts, not just canonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachines

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open DecodedInputTests
open Decoded.Reads (getD)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)

/-! ### The certificate and its checks -/

private abbrev Table := List (List (ℕ × ℕ))
private abbrev Cert := List ℕ × Table

-- A missing entry denotes an empty interval. The sum check below makes that legal only for
-- a zero-duration task, so a verifier need not require a rectangular certificate.
private def cell (T : Table) (j s : ℕ) : ℕ × ℕ := (T.getD j []).getD s (0, 0)

private def Dimensions (i : MultipurposeFlowShopThreeJobsInstance) (L : List ℕ) : Prop :=
  (∀ k ∈ L, k = 0 ∨ ∃ p ∈ L, p + 1 = k) ∧
  (∃ n ∈ L, i.2.2.1.length = n) ∧
  ∃ r ∈ L, i.2.1.length = r ∧ ∀ row ∈ i.2.2.1, row.length = r

private def Scan (L : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop := ∀ k ∈ L, k < n → P k

private def Stages (i : MultipurposeFlowShopThreeJobsInstance) (L : List ℕ) : Prop :=
  i.1 = 3 ∧ 0 < i.2.1.length ∧ (∀ M ∈ i.2.1, ∀ k ∈ M, k < i.1) ∧
  Scan L i.2.1.length fun s => Scan L i.2.1.length fun t =>
    (i.2.1.getD s []).toFinset = (i.2.1.getD t []).toFinset → s = t

private def Tasks (i : MultipurposeFlowShopThreeJobsInstance) (c : Cert) : Prop :=
  Scan c.1 i.2.2.1.length fun j => Scan c.1 i.2.1.length fun s =>
    (cell c.2 j s).1 + (i.2.2.1.getD j []).getD s 0 = (cell c.2 j s).2 ∧
    (cell c.2 j s).2 ≤ i.2.2.2 ∧
    Scan c.1 i.2.2.1.length fun k => Scan c.1 i.2.1.length fun t =>
      (j = k ∧ s = t) ∨ ((j = k ∨ ∃ b ∈ i.2.1.getD s [], b ∈ i.2.1.getD t []) →
        Disjoint (Finset.Ico (cell c.2 j s).1 (cell c.2 j s).2)
          (Finset.Ico (cell c.2 k t).1 (cell c.2 k t).2))

private def Pass (i : MultipurposeFlowShopThreeJobsInstance) (c : Cert) : Prop :=
  Dimensions i c.1 ∧ Stages i c.1 ∧ Tasks i c

private theorem Checks.scan {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {L : α → List ℕ} {l : α → List β} {P : α → ℕ → Prop} (hL : Reads L) (hl : Reads l)
    (hp : Checks (fun p : α × ℕ => P p.1 p.2)) :
    Checks (fun a => Scan (L a) (l a).length (P a)) :=
  Checks.all (p := fun a k => k < (l a).length → P a k) hL
    (Checks.imp (Decoded.Reads.ltLen Reads.self.snd hl.lift) hp)

private abbrev Input := MultipurposeFlowShopThreeJobsInstance × Cert

private theorem checkDimensions : Checks (fun a : Input => Dimensions a.1 a.2.1) := by
  have hi := Reads.self (α := Input)
  have hL := hi.snd.fst
  have hj := hi.fst.snd.snd.fst
  have hs := hi.fst.snd.fst
  unfold Dimensions
  refine Checks.and (Checks.all hL ?_) (Checks.and (Checks.any hL ?_) (Checks.any hL ?_))
  · refine Checks.or (Checks.eq Reads.self.snd (Reads.const 0)) (Checks.any hL.lift ?_)
    exact Checks.eq (Decoded.Reads.add Reads.self.snd (Reads.const 1)) Reads.self.fst.snd
  · exact Checks.lengthEq hj.lift Reads.self.snd
  · exact Checks.and (Checks.lengthEq hs.lift Reads.self.snd)
      (Checks.all hj.lift (Checks.lengthEq Reads.self.snd Reads.self.fst.snd))

private theorem checkStages : Checks (fun a : Input => Stages a.1 a.2.1) := by
  have hi := Reads.self (α := Input)
  have hL := hi.snd.fst
  have hs := hi.fst.snd.fst
  unfold Stages
  refine Checks.and (Checks.eq hi.fst.fst (Reads.const 3))
    (Checks.and (Decoded.Reads.ltLen (Reads.const 0) hs) (Checks.and ?_ ?_))
  · exact Checks.all hs
      (Checks.all Reads.self.snd (Checks.lt Reads.self.snd hi.fst.fst.lift.lift))
  · refine Checks.scan hL hs (Checks.scan hL.lift hs.lift ?_)
    have hp := Reads.self (α := (Input × ℕ) × ℕ)
    have hM := getD hs.lift.lift hp.fst.snd []
    have hN := getD hs.lift.lift hp.snd []
    refine Checks.imp ?_ (Checks.eq hp.fst.snd hp.snd)
    simp only [Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset]
    exact (Checks.all hM (Checks.mem Reads.self.snd hN.up)).and
      (Checks.all hN (Checks.mem Reads.self.snd hM.up))

private theorem checkTasks : Checks (fun a : Input => Tasks a.1 a.2) := by
  have hi := Reads.self (α := Input)
  have hL := hi.snd.fst
  have hj := hi.fst.snd.snd.fst
  have hs := hi.fst.snd.fst
  unfold Tasks
  refine Checks.scan hL hj (Checks.scan hL.lift hs.lift ?_)
  have hp := Reads.self (α := (Input × ℕ) × ℕ)
  have hcell := getD (getD hi.snd.snd.lift.lift hp.fst.snd []) hp.snd (0, 0)
  have htime := getD (getD hj.lift.lift hp.fst.snd []) hp.snd 0
  refine Checks.and (Checks.eq (hcell.left.add htime) hcell.right)
    (Checks.and (hcell.right.le hi.fst.snd.snd.snd.lift.lift) ?_)
  refine Checks.scan hL.lift.lift hj.lift.lift (Checks.scan hL.lift.lift.lift hs.lift.lift.lift ?_)
  -- Each scan pairs its old input with its new index, here `((((a, j), s), k), t)`.
  have hq := Reads.self (α := (((Input × ℕ) × ℕ) × ℕ) × ℕ)
  have hfirst := hq.fst.fst
  have hbase := hfirst.fst.fst
  have hsame := Checks.eq hfirst.fst.snd hq.fst.snd
  have hμ := hbase.fst.snd.fst
  have hM := getD hμ hfirst.snd []
  have hN := getD hμ hq.snd []
  have hother := getD (getD hbase.snd.snd hq.fst.snd []) hq.snd (0, 0)
  refine Checks.or (hsame.and (Checks.eq hfirst.snd hq.snd))
    (Checks.imp (Checks.or hsame (Checks.any hM (Checks.mem Reads.self.snd hN.up))) ?_)
  -- The min/max criterion also handles empty intervals, including zero processing times.
  have hthis := (hcell.up (γ := ℕ)).up (γ := ℕ)
  simp only [← Finset.disjoint_coe, Finset.coe_Ico, Set.Ico_disjoint_Ico, min_le_iff, le_max_iff]
  exact Checks.or (Checks.or (hthis.right.le hthis.left) (hother.right.le hthis.left))
    (Checks.or (hthis.right.le hother.left) (hother.right.le hother.left))

/-! ### What a successful scan guarantees -/

private theorem scan_iff {L : List ℕ} {n : ℕ}
    (hd : ∀ k ∈ L, k = 0 ∨ ∃ p ∈ L, p + 1 = k) (hn : n ∈ L) (P : ℕ → Prop) :
    Scan L n P ↔ ∀ k : Fin n, P k := by
  refine ⟨fun h k => h k ?_ k.isLt, fun h k _ hk => h ⟨k, hk⟩⟩
  refine Nat.decreasingInduction (motive := fun j _ => j ∈ L) ?_ hn k.isLt.le
  intro j _ hj
  obtain ⟨p, hp, he⟩ := (hd _ hj).resolve_left (Nat.succ_ne_zero j)
  exact Nat.succ.inj he ▸ hp

private theorem stages_iff {i : MultipurposeFlowShopThreeJobsInstance} {L : List ℕ}
    (hd : Dimensions i L) : Stages i L ↔ WellFormed i := by
  obtain ⟨down, -, r, hr, rfl, rows⟩ := hd
  simp only [Stages, scan_iff down hr, WellFormed, and_iff_left rows, StagesWellFormed,
    List.length_pos_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h s t he
    have hs : s.val < i.2.1.length := by simpa using s.isLt
    have ht : t.val < i.2.1.length := by simpa using t.isLt
    apply Fin.ext
    apply h ⟨_, hs⟩ ⟨_, ht⟩
    simpa only [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht,
      List.getElem_map] using he
  · intro h s t he
    let s' : Fin (i.2.1.map List.toFinset).length := ⟨s, by simp⟩
    let t' : Fin (i.2.1.map List.toFinset).length := ⟨t, by simp⟩
    change s'.val = t'.val
    exact congrArg Fin.val (@h s' t' (by
      simpa only [s', t', List.getD_eq_getElem _ _ s.isLt, List.getD_eq_getElem _ _ t.isLt,
        List.getElem_map] using he))

private def start (i : MultipurposeFlowShopThreeJobsInstance) (c : Cert)
    (j : Job i) (s : Stage i) : ℕ := (cell c.2 j s).1

private def finish (i : MultipurposeFlowShopThreeJobsInstance) (c : Cert)
    (j : Job i) (s : Stage i) : ℕ := (cell c.2 j s).2

private theorem tasks_iff {i : MultipurposeFlowShopThreeJobsInstance} {c : Cert}
    (hd : Dimensions i c.1) : Tasks i c ↔
      (∀ j s, start i c j s + processingTime i j s = finish i c j s) ∧
      IsMPTOpenShopSchedule i.2.1 (processingTime i) (start i c) ∧
      ∀ j, completionTime (processingTime i) (start i c) j ≤ i.2.2.2 := by
  obtain ⟨down, ⟨n, hn, rfl⟩, r, hr, rfl, -⟩ := hd
  simp only [Tasks, scan_iff down hn, scan_iff down hr, List.getD_eq_getElem, Fin.isLt,
    completionTime, Finset.sup_le_iff, Finset.mem_univ, forall_const]
  constructor
  · intro h
    have he : ∀ j s, start i c j s + processingTime i j s = finish i c j s :=
      fun j s => (h j s).1
    refine ⟨he, ⟨?_, ?_⟩, fun j s => (he j s).le.trans (h j s).2.1⟩
    · intro j s t hst
      rw [he, he]
      exact ((h j s).2.2 j t |>.resolve_left (fun e => hst (Fin.ext e.2))) (.inl rfl)
    · intro j s k t hne hμ
      rw [he, he]
      exact ((h j s).2.2 k t |>.resolve_left (fun e =>
        hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2)))) (.inr hμ)
  · rintro ⟨he, ⟨hjob, hmach⟩, hbound⟩ j s
    refine ⟨he j s, (he j s).ge.trans (hbound j s), fun k t => ?_⟩
    by_cases h : (j, s) = (k, t)
    · cases h
      exact .inl ⟨rfl, rfl⟩
    right
    change _ → Disjoint (Finset.Ico (start i c j s) (finish i c j s))
      (Finset.Ico (start i c k t) (finish i c k t))
    rw [← he, ← he]
    rintro (hjk | hμ)
    · obtain rfl := Fin.ext hjk
      exact hjob j s t (fun hst => h (by rw [hst]))
    · exact hmach j s k t h hμ

private def witness (i : MultipurposeFlowShopThreeJobsInstance) (σ : Job i → Stage i → ℕ) : Cert :=
  (List.range (max i.2.2.1.length i.2.1.length + 1),
    List.ofFn fun j => List.ofFn fun s => (σ j s, σ j s + processingTime i j s))

private theorem pass_witness {i : MultipurposeFlowShopThreeJobsInstance} (hw : WellFormed i)
    {σ : Job i → Stage i → ℕ} (hs : IsMPTOpenShopSchedule i.2.1 (processingTime i) σ)
    (hb : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) : Pass i (witness i σ) := by
  have hd : Dimensions i (witness i σ).1 := by
    refine ⟨?_, ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)), rfl⟩,
      ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _)), rfl, hw.2.2⟩⟩
    rintro (_ | k) hk
    · exact .inl rfl
    · exact .inr ⟨k, List.mem_range.mpr (Nat.lt_of_succ_lt (List.mem_range.mp hk)), rfl⟩
  have hcell (j : Job i) (s : Stage i) :
      cell (witness i σ).2 j s = (σ j s, σ j s + processingTime i j s) := by
    unfold cell witness
    simp only [List.getD_eq_getElem, List.length_ofFn, Fin.isLt, List.getElem_ofFn, Fin.eta]
  have hstart : start i (witness i σ) = σ := by funext j s; simp [start, hcell]
  refine ⟨hd, (stages_iff hd).2 hw, (tasks_iff hd).2 ?_⟩
  rw [hstart]
  exact ⟨fun j s => by simp [finish, hcell], hs, hb⟩

/-! ### Bounding the certificate on the original input -/

private theorem witness_length {x : List Bool} {i : MultipurposeFlowShopThreeJobsInstance}
    (hx : bitDecode x = some i) {σ : Job i → Stage i → ℕ}
    (hb : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    (bitEncode (witness i σ)).length ≤ 26 * (x.length + 1) ^ 3 := by
  let y := x.length + 1
  have h₁ := (decode_pair_fields hx).2
  have h₂ := (decode_pair_fields h₁).2
  have hn : i.2.2.1.length ≤ x.length :=
    (decoded_fst_list_length_le h₂).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _))
  have hr : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hK : i.2.2.2.size ≤ y := by
    have hk : decodeNat (afterFrame (afterFrame (afterFrame x))) = i.2.2.2 :=
      Option.some.inj (decode_pair_fields h₂).2
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le
      (afterFrame (afterFrame (afterFrame x)))
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hk,
      BinaryNatEncoding.length_encodeNat] at h
    exact h.trans (Nat.add_le_add_right ((length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _))) 1)
  have hentry (j : Job i) (s : Stage i) :
      (bitEncode (σ j s, σ j s + processingTime i j s)).length ≤ 3 * y + 1 := by
    have he : σ j s + processingTime i j s ≤ i.2.2.2 :=
      (Finset.le_sup (f := fun t => σ j t + processingTime i j t) (Finset.mem_univ s)).trans (hb j)
    have hend := (Nat.size_le_size he).trans hK
    have hstart := (Nat.size_le_size (Nat.le_add_right _ _)).trans hend
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    dsimp only
    omega
  have htable : (bitEncode (witness i σ).2).length ≤
      y * (2 * (y * (2 * (3 * y + 1) + 1)) + 1) := by
    refine (length_bitEncode_list_le (m := y * (2 * (3 * y + 1) + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [witness] using hn.trans (Nat.le_succ _)))
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine (length_bitEncode_list_le (m := 3 * y + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hr.trans (Nat.le_succ _)))
    intro entry he
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp he
    exact hentry j s
  have hidx : (bitEncode (witness i σ).1).length ≤ y * (2 * y + 1) := by
    have hm := Nat.succ_le_succ (max_le hn hr)
    exact bounded_nat_list_encode_length_le _ _
      (by simpa only [witness, List.length_range] using hm)
      (fun j hj => (List.mem_range.mp hj).trans_le hm)
  change _ ≤ 26 * y ^ 3
  rw [length_bitEncode_prod]
  have hy : 1 ≤ y := Nat.succ_pos _
  have hsq := Nat.le_mul_of_pos_right y hy
  have hcu := Nat.le_mul_of_pos_right (y * y) hy
  nlinarith

/-- **`OMPT3||C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopThreeMachines_mem_NP :
    multiprocessorTaskOpenShopThreeMachinesDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hll := polyDecodable_list hl
  have hi : PolyDecodable MultipurposeFlowShopThreeJobsInstance :=
    polyDecodable_prod hn (polyDecodable_prod hll (polyDecodable_prod hll hn))
  have hc : PolyDecodable Cert :=
    polyDecodable_prod hl (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hn)))
  refine DecodedInputTests.mem_NP_of_checks (check := Pass)
    (good := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopThreeMachinesFeasible i)
    hi hc (Polynomial.C 26 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    (checkDimensions.and (checkStages.and checkTasks)) ?_ ?_
  · cases hx : bitDecode (α := MultipurposeFlowShopThreeJobsInstance) x <;>
      simp [multiprocessorTaskOpenShopThreeMachinesDec, hx]
  · rintro i c ⟨hd, hs, ht⟩
    exact ⟨(stages_iff hd).1 hs, start i c, ((tasks_iff hd).1 ht).2⟩
  · rintro x i hx ⟨hw, σ, hs, hb⟩
    exact ⟨witness i σ, pass_witness hw hs hb, by simpa using witness_length hx hb⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachines
