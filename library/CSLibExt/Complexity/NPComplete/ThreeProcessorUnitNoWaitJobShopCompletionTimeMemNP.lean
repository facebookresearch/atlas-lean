/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTimeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.ChainOfFn
import Mathlib.Order.Fin.Basic

/-!
# Three-processor unit-time no-wait job shop with a total completion bound is in NP

A row gives the sum of completion times from this job onwards, this job's completion
and its list of (processor, start) slots. Adjacent slots are checked against each
other, with a final fictitious slot on processor zero at the completion time. Adjacent
rows are checked against each other with a final zero sum. The suffix sums decrease
strictly, so they also distinguish the jobs in the test for conflicting slots.
All numbers in the certificate have at most the bit width of the bound or of `3`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTime

open JobShopScheduling (JobShopSchedulingInstance Task taskProcessor taskLength)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Slot := ℕ × ℕ
private abbrev Row := ℕ × ℕ × List Slot

private def Aligned {α β : Type} [Inhabited β] (p : α → β → Prop) (xs : List α) (ys : List β) :=
  xs.length = ys.length ∧ ∀ j : Fin xs.length, p (xs.get j) (ys.getD j default)

private def Steps {α : Type} [Inhabited α] (p : α → α → Prop) (xs : List α) (last : α) :=
  ∀ k < xs.length, p (xs.getD k default) (xs.getD (k + 1) last)

private def Matches (t s : ℕ × ℕ) : Prop :=
  t.1 = 1 ∧ 0 < t.2 ∧ t.2 ≤ 3 ∧ t.2 = s.1

private def NextSlot (s t : Slot) : Prop := s.1 ≠ t.1 ∧ s.2 + 1 = t.2

private def Fits (job : List (ℕ × ℕ)) (r : Row) : Prop :=
  job ≠ [] ∧ Aligned Matches job r.2.2 ∧ Steps NextSlot r.2.2 (0, r.2.1)

private def Budget (K : ℕ) (r s : Row) : Prop :=
  0 < r.2.1 ∧ r.1 ≤ K ∧ r.2.1 + s.1 = r.1

private def Separate (r s : Row) : Prop :=
  r.1 = s.1 ∨ ∀ a ∈ r.2.2, ∀ b ∈ s.2.2, a ≠ b

private def Valid (i : JobShopSchedulingInstance) (rs : List Row) : Prop :=
  i.1 = 3 ∧ 0 < i.2.2 ∧ Aligned Fits i.2.1 rs ∧ Steps (Budget i.2.2) rs default ∧
    ∀ r ∈ rs, ∀ s ∈ rs, Separate r s

/-! ## Reading a schedule from the certificate -/

private def suffixCost {n : ℕ} (C : Fin n → ℕ) (k : ℕ) :=
  ∑ j : Fin n with k ≤ j.val, C j

private theorem suffixCost_end {n : ℕ} (C : Fin n → ℕ) : suffixCost C n = 0 := by
  simp [suffixCost, Nat.not_le.mpr (Fin.isLt _)]

private theorem suffixCost_step {n : ℕ} (C : Fin n → ℕ) (k : ℕ) (h : k < n) :
    C ⟨k, h⟩ + suffixCost C (k + 1) = suffixCost C k := by
  let s := Finset.univ.filter fun j : Fin n => k ≤ j.val
  have he : s.erase ⟨k, h⟩ = Finset.univ.filter fun j : Fin n => k + 1 ≤ j.val := by
    ext j
    simp [s, Fin.ext_iff]
    omega
  have hs := Finset.add_sum_erase s C (a := ⟨k, h⟩) (by simp [s])
  rw [he] at hs
  exact hs

private theorem cost_bound {n K : ℕ} {rs : List Row} (hl : n = rs.length)
    (hb : Steps (Budget K) rs default) :
    ∑ j : Fin n, (rs.getD j default).2.1 ≤ K := by
  let C := fun j : Fin n => (rs.getD j default).2.1
  have h : suffixCost C 0 = (rs.getD 0 default).1 := by
    refine Nat.decreasingInduction' (motive := fun k => suffixCost C k = (rs.getD k default).1)
      (fun k hk _ ih => ?_) (Nat.zero_le n) ?_
    · rw [← suffixCost_step C k hk, ih]
      exact (hb k (by omega)).2.2
    · rw [suffixCost_end, List.getD_eq_default _ _ hl.ge]
      rfl
  have h0 : (rs.getD 0 default).1 ≤ K := by
    cases rs with
    | nil => exact Nat.zero_le _
    | cons r rs => exact (hb 0 (by simp)).2.1
  simpa [suffixCost, C] using h.le.trans h0

private theorem row_inj {n K : ℕ} {rs : List Row} (hl : n = rs.length)
    (hb : Steps (Budget K) rs default) :
    Function.Injective (fun j : Fin n => (rs.getD j default).1) := by
  cases n with
  | zero => exact fun j => Fin.elim0 j
  | succ n =>
    apply StrictAnti.injective
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro j
    obtain ⟨hp, -, he⟩ := hb j (by omega)
    change (rs.getD (j.val + 1) default).1 < (rs.getD j default).1
    omega

private theorem Fits.step {job : List (ℕ × ℕ)} {r : Row} (h : Fits job r)
    (k : ℕ) (hk : k + 1 < job.length) :
    NextSlot (r.2.2.getD k default) (r.2.2.getD (k + 1) default) := by
  have hlt : k + 1 < r.2.2.length := h.2.1.1 ▸ hk
  have hs := h.2.2 k (by omega)
  rw [List.getD_eq_getElem _ _ hlt] at hs ⊢
  exact hs

private theorem Fits.chain {job : List (ℕ × ℕ)} {r : Row} (h : Fits job r) :
    job.IsChain fun t t' => t.2 ≠ t'.2 := by
  apply List.isChain_iff_getElem.mpr
  intro k hk
  have h₁ := (h.2.1.2 ⟨k, by omega⟩).2.2.2
  have h₂ := (h.2.1.2 ⟨k + 1, hk⟩).2.2.2
  exact fun he => (h.step k hk).1 (h₁.symm.trans (he.trans h₂))

private theorem valid_sound {i : JobShopSchedulingInstance} {rs : List Row} (h : Valid i rs) :
    WellFormed i ∧ ThreeProcessorUnitNoWaitJobShopCompletionTimeFeasible i := by
  obtain ⟨hm, hK, ⟨hl, hf⟩, hb, hsep⟩ := h
  let row := fun j : Fin i.2.1.length => rs.getD j default
  let slot := fun t : Task i => (row t.1).2.2.getD t.2 default
  have hmch (t : Task i) : Matches ((i.2.1.get t.1).get t.2) (slot t) :=
    (hf t.1).2.1.2 t.2
  have hu (t : Task i) : taskLength i t = 1 := (hmch t).1
  have hp (t : Task i) : taskProcessor i t = (slot t).1 := (hmch t).2.2.2
  have hrow (j : Fin i.2.1.length) : row j ∈ rs := by
    unfold row
    rw [List.getD_eq_getElem _ _ (show j.val < rs.length by omega)]
    exact List.getElem_mem _
  constructor
  · refine ⟨⟨by omega, ?_, ?_, ?_, hK⟩, hm, ?_⟩
    · intro job hjob
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hjob
      exact (hf ⟨j, hj⟩).1
    · intro job hjob t ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hjob
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      have hh := hmch ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
      rw [hm]
      exact ⟨hh.2.1, hh.2.2.1⟩
    · intro job hjob
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hjob
      exact (hf ⟨j, hj⟩).chain
    · intro job hjob t ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hjob
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      exact hu ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
  · refine ⟨fun t => (slot t).2, ?_, ?_, ?_, fun j => (row j).2.1, ?_, cost_bound hl hb⟩
    · intro t u he ht
      rw [hp, hp] at he
      have hs : slot t = slot u := Prod.ext he ht
      have hmem (a : Task i) : slot a ∈ (row a.1).2.2 := by
        have hk : a.2.val < (row a.1).2.2.length := (hf a.1).2.1.1 ▸ a.2.isLt
        unfold slot
        rw [List.getD_eq_getElem _ _ hk]
        exact List.getElem_mem _
      have hj : t.1 = u.1 := by
        rcases hsep _ (hrow t.1) _ (hrow u.1) with heq | hne
        · exact row_inj hl hb heq
        · exact (hne _ (hmem t) _ (hmem u) hs).elim
      obtain ⟨j, k⟩ := t
      obtain ⟨j', k'⟩ := u
      change j = j' at hj
      subst j'
      have hmono : ∀ n ≤ (i.2.1.get j).length,
          StrictMono (fun l : Fin n => ((row j).2.2.getD l default).2) := by
        rintro (_ | n) hn
        · exact fun a => Fin.elim0 a
        · apply Fin.strictMono_iff_lt_succ.mpr
          intro l
          exact Nat.succ_le_iff.mp (((hf j).step l (by omega)).2.le)
      exact congrArg (fun l => (⟨j, l⟩ : Task i)) ((hmono _ le_rfl).injective ht)
    · intro t u _ hlt
      rw [hu]
      exact hlt
    · intro j k k' he
      rw [hu]
      have ha := ((hf j).step k (by omega)).2
      rw [← he] at ha
      exact ha.symm
    · intro j k he
      rw [hu]
      have he' : k.val + 1 = (row j).2.2.length := he.trans (hf j).2.1.1
      have ha := ((hf j).2.2 k (by change k.val < (row j).2.2.length; omega)).2
      rw [List.getD_eq_default _ _ he'.ge] at ha
      exact ha.symm

/-! ## Producing the certificate -/

private def slotsOf {i : JobShopSchedulingInstance} (σ : Task i → ℕ) (j : Fin i.2.1.length) :=
  List.ofFn fun k : Fin (i.2.1.get j).length => (taskProcessor i ⟨j, k⟩, σ ⟨j, k⟩)

private def rowOf {i : JobShopSchedulingInstance} (σ : Task i → ℕ) (C : Fin i.2.1.length → ℕ)
    (j : Fin i.2.1.length) : Row := (suffixCost C j, C j, slotsOf σ j)

private theorem valid_complete {i : JobShopSchedulingInstance} (hw : WellFormed i)
    (hs : ThreeProcessorUnitNoWaitJobShopCompletionTimeFeasible i) : ∃ rs, Valid i rs := by
  obtain ⟨⟨-, hn, hp, hd, hK⟩, hm, hu⟩ := hw
  obtain ⟨σ, hinj, -, hstep, C, hlast, hsum⟩ := hs
  let rs := List.ofFn (rowOf σ C)
  have hl : i.2.1.length = rs.length := List.length_ofFn.symm
  have hr (j : Fin i.2.1.length) : rs.getD j default = rowOf σ C j := by
    rw [List.getD_eq_getElem _ _ (show j.val < rs.length by omega), List.getElem_ofFn]
  have hunit (t : Task i) : taskLength i t = 1 :=
    hu _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)
  have hbudget : Steps (Budget i.2.2) rs default := by
    intro k hk
    have hk' : k < i.2.1.length := by omega
    let j : Fin i.2.1.length := ⟨k, hk'⟩
    have hnext : (rs.getD (k + 1) default).1 = suffixCost C (k + 1) := by
      by_cases h : k + 1 < i.2.1.length
      · rw [hr ⟨k + 1, h⟩]; rfl
      · rw [List.getD_eq_default _ _ (by omega), show k + 1 = i.2.1.length by omega,
          suffixCost_end]; rfl
    rw [hr j]
    refine ⟨?_, Finset.sum_le_sum_of_subset (Finset.filter_subset _ _) |>.trans hsum, ?_⟩
    · have he := List.length_pos_iff.mpr (hn _ (List.get_mem _ j))
      let l : Fin (i.2.1.get j).length := ⟨(i.2.1.get j).length - 1, by omega⟩
      change 0 < C j
      rw [hlast j l (by dsimp only [l]; omega), hunit]
      omega
    · rw [hnext]
      exact suffixCost_step C k hk'
  refine ⟨rs, hm, hK, ⟨hl, ?_⟩, hbudget, ?_⟩
  · intro j
    rw [hr]
    refine ⟨hn _ (List.get_mem _ j), ⟨List.length_ofFn.symm, ?_⟩, ?_⟩
    · intro k
      have hproc := hp _ (List.get_mem _ j) _ (List.get_mem _ k)
      rw [hm] at hproc
      change Matches _ ((slotsOf σ j).getD k default)
      unfold slotsOf
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      exact ⟨hunit ⟨j, k⟩, hproc.1, hproc.2, rfl⟩
    · change Steps NextSlot (slotsOf σ j) (0, C j)
      unfold slotsOf
      intro k hk
      rw [List.getD_eq_getElem _ _ hk, List.getElem_ofFn]
      simp only [List.length_ofFn] at hk
      by_cases h : k + 1 < (i.2.1.get j).length
      · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
        have hs' := hstep j ⟨k, hk⟩ ⟨k + 1, h⟩ rfl
        rw [hunit] at hs'
        exact ⟨List.isChain_iff_getElem.mp (hd _ (List.get_mem _ j)) k h, hs'.symm⟩
      · rw [List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega)]
        have hs' := hlast j ⟨k, hk⟩ (by dsimp only; omega)
        rw [hunit] at hs'
        exact ⟨Nat.ne_of_gt (hp _ (List.get_mem _ j) _ (List.getElem_mem hk)).1, hs'.symm⟩
  · intro r h₁ s h₂
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h₁
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp h₂
    by_cases he : j = l
    · exact Or.inl (by rw [he])
    right
    intro a ha b hb hab
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hb
    have ht := hinj ⟨j, k⟩ ⟨l, m⟩ (congrArg Prod.fst hab) (congrArg Prod.snd hab)
    exact he (congrArg Sigma.fst ht)

/-! ## Lockstep and adjacent checks on raw frames -/

private abbrev Bits := List Bool

private theorem aligned_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    [Inhabited β] {x y c : Bits} {xs : List α} {ys : List β} {P : Bits → Bits → Bits → Bool}
    {p : α → β → Prop} (hx : bitDecode x = some xs) (hy : bitDecode y = some ys)
    (hp : ∀ a b u v, bitDecode a = some u → bitDecode b = some v → (P c a b ↔ p u v)) :
    all2 P c x y ↔ Aligned p xs ys := by
  classical
  rw [all2_decode (Q := fun u v => decide (p u v)) hx hy (fun a b u v ha hb =>
    Bool.eq_iff_iff.mpr (by rw [hp a b u v ha hb, decide_eq_true_eq]))]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Aligned]
  refine and_congr_right fun hl => ⟨fun h j => ?_, fun h z hz => ?_⟩
  · have hj : j.val < (xs.zip ys).length := by simp [← hl]
    have hv := h _ (List.getElem_mem hj)
    rw [List.getElem_zip] at hv
    rw [List.getD_eq_getElem _ _ (show j.val < ys.length by omega)]
    exact hv
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    rw [List.getElem_zip]
    simp only [List.length_zip, lt_min_iff] at hj
    have hv := h ⟨j, hj.1⟩
    rw [List.getD_eq_getElem _ _ hj.2] at hv
    exact hv

private theorem every_iff {α : Type} [BitstringEncoding α] {x c : Bits} {xs : List α}
    {P : Bits → Bits → Bool} {p : α → Prop} (hx : bitDecode x = some xs)
    (hp : ∀ a u, bitDecode a = some u → (P c a ↔ p u)) :
    allF P c x ↔ ∀ u ∈ xs, p u := by
  classical
  rw [allF_decode (Q := fun u => decide (p u)) hx (fun a u ha =>
    Bool.eq_iff_iff.mpr (by rw [hp a u ha, decide_eq_true_eq]))]
  simp

-- Append the sentinel *before* removing the leading frame, also for the empty list.
private def shifted (x d : Bits) := afterFrame (x ++ delimit d)

private theorem shifted_decode {α : Type} [BitstringEncoding α] {x d : Bits}
    {xs : List α} {a : α} (hx : bitDecode x = some xs) (hd : bitDecode d = some a) :
    bitDecode (shifted x d) = some (xs ++ [a]).tail := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hb]
  clear hb
  have h := List.mapM_eq_some_iff_forall₂.mp hm
  cases h with
  | nil =>
    change bitDecode (α := List α) (afterFrame (delimit d)) = some []
    rw [← List.append_nil (delimit d), afterFrame_delimit]; rfl
  | @cons b u bs us _ ht =>
    have he : shifted ((List.map delimit (b :: bs)).flatten) d =
        ((bs ++ [d]).map delimit).flatten := by
      simp [shifted, List.append_assoc]
    rw [he]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = some (us ++ [a])
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    apply List.mapM_eq_some_iff_forall₂.mpr
    clear hm hx he
    induction ht with
    | nil => exact .cons hd .nil
    | cons h _ ih => exact .cons h ih

private theorem steps_iff {α : Type} [BitstringEncoding α] [Inhabited α]
    {x d c : Bits} {xs : List α} {last : α} {P : Bits → Bits → Bits → Bool}
    {p : α → α → Prop} (hx : bitDecode x = some xs) (hd : bitDecode d = some last)
    (hp : ∀ a b u v, bitDecode a = some u → bitDecode b = some v → (P c a b ↔ p u v)) :
    all2 P c x (shifted x d) ↔ Steps p xs last := by
  rw [aligned_iff hx (shifted_decode hx hd) hp, Aligned, and_iff_right (by simp)]
  have h (k : ℕ) (hk : k < xs.length) :
      (xs ++ [last]).tail.getD k default = xs.getD (k + 1) last := by
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_tail]
    by_cases hlt : k + 1 < xs.length
    · rw [List.getElem_append_left hlt, List.getD_eq_getElem _ _ hlt]
    · rw [List.getElem_append_right (by omega), List.getD_eq_default _ _ (by omega)]
      simp [show k + 1 - xs.length = 0 by omega]
  constructor
  · intro H k hk
    rw [List.getD_eq_getElem _ _ hk, ← h k hk]
    exact H ⟨k, hk⟩
  · intro H j
    have hh := H j j.isLt
    rw [List.getD_eq_getElem _ _ j.isLt] at hh
    rw [h _ j.isLt]
    exact hh

/-! ## The verifier reads the instance and the certificate without assuming canonical input -/

-- Both instances and rows use the right-associated triple encoding.
private def secondField (r : Bits) := firstFrame (afterFrame r)
private def thirdField (r : Bits) := afterFrame (afterFrame r)

private def matchesB (_ t s : Bits) : Bool :=
  decide (decodeNat (firstFrame t) = 1) && decide (0 < decodeNat (afterFrame t)) &&
    !decide (3 < decodeNat (afterFrame t)) &&
    decide (decodeNat (afterFrame t) = decodeNat (firstFrame s))

private def nextB (_ s t : Bits) : Bool :=
  !decide (decodeNat (firstFrame s) = decodeNat (firstFrame t)) &&
    decide (decodeNat (afterFrame s) + 1 = decodeNat (afterFrame t))

private def fitsB (_ job r : Bits) : Bool :=
  frameLt [] job && all2 matchesB [] job (thirdField r) &&
    all2 nextB [] (thirdField r) (shifted (thirdField r) (delimit [] ++ secondField r))

private def budgetB (K r s : Bits) : Bool :=
  decide (0 < decodeNat (secondField r)) && !decide (decodeNat K < decodeNat (firstFrame r)) &&
    decide (decodeNat (secondField r) + decodeNat (firstFrame s) = decodeNat (firstFrame r))

private def differentB (a b : Bits) : Bool :=
  !(decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b)))

private def separateB (r s : Bits) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame s)) ||
    allF (fun ys a => allF differentB a ys) (thirdField s) (thirdField r)

private def checkB (x w : Bits) : Bool :=
  decide (decodeNat (firstFrame x) = 3) && decide (0 < decodeNat (thirdField x)) &&
    all2 fitsB [] (secondField x) w &&
    all2 budgetB (thirdField x) w (shifted w (bitEncode (default : Row))) &&
    allF (fun ys r => allF separateB r ys) w w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := JobShopSchedulingInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome && checkB q.1 q.2

private theorem slot_fields {x : Bits} {s : Slot} (h : bitDecode x = some s) :
    decodeNat (firstFrame x) = s.1 ∧ decodeNat (afterFrame x) = s.2 := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact ⟨Option.some.inj ha, Option.some.inj hb⟩

private theorem row_fields {x : Bits} {r : Row} (h : bitDecode x = some r) :
    decodeNat (firstFrame x) = r.1 ∧ decodeNat (secondField x) = r.2.1 ∧
      bitDecode (thirdField x) = some r.2.2 := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  obtain ⟨hc, hd⟩ := decode_pair_fields hb
  exact ⟨Option.some.inj ha, Option.some.inj hc, hd⟩

private theorem fitsB_iff {x y : Bits} {job : List (ℕ × ℕ)} {r : Row}
    (hx : bitDecode x = some job) (hy : bitDecode y = some r) : fitsB [] x y ↔ Fits job r := by
  obtain ⟨-, hc, hs⟩ := row_fields hy
  have hd : bitDecode (delimit [] ++ secondField y) = some ((0, r.2.1) : Slot) := by
    change some ((0, decodeNat (secondField y)) : Slot) = _
    rw [hc]
  simp only [fitsB, Fits, frameLt_decode hx, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr List.length_pos_iff (and_congr (aligned_iff hx hs ?_) (steps_iff hs hd ?_))
  · intro a b u v ha hb
    simp [matchesB, Matches, (slot_fields ha).1, (slot_fields ha).2, (slot_fields hb).1,
      and_assoc]
  · intro a b u v ha hb
    simp [nextB, NextSlot, (slot_fields ha).1, (slot_fields ha).2, (slot_fields hb).1,
      (slot_fields hb).2]

private theorem separateB_iff {x y : Bits} {r s : Row} (hx : bitDecode x = some r)
    (hy : bitDecode y = some s) : separateB x y ↔ Separate r s := by
  obtain ⟨hr, -, ha⟩ := row_fields hx
  obtain ⟨hs, -, hb⟩ := row_fields hy
  rw [separateB, Bool.or_eq_true, decide_eq_true_eq, hr, hs, Separate]
  refine or_congr Iff.rfl (every_iff ha fun a u hu => ?_)
  refine every_iff hb fun b v hv => ?_
  simp [differentB, (slot_fields hu).1, (slot_fields hu).2, (slot_fields hv).1,
    (slot_fields hv).2, Prod.ext_iff, imp_iff_not_or]

private theorem checkB_iff {x w : Bits} {i : JobShopSchedulingInstance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) : checkB x w ↔ Valid i rs := by
  obtain ⟨hm, ht⟩ := decode_pair_fields hx
  obtain ⟨hj, hK⟩ := decode_pair_fields ht
  have hm' : decodeNat (firstFrame x) = i.1 := Option.some.inj hm
  have hK' : decodeNat (thirdField x) = i.2.2 := Option.some.inj hK
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq, hm', hK', and_assoc, Valid]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (aligned_iff hj hw ?_)
    (and_congr (steps_iff hw (bitDecode_bitEncode _) ?_) (every_iff hw ?_))))
  · exact fun _ _ _ _ ha hb => fitsB_iff ha hb
  · intro a b u v ha hb
    simp [budgetB, Budget, hK', (row_fields ha).1, (row_fields ha).2.1, (row_fields hb).1,
      and_assoc]
  · intro a u ha
    exact every_iff hw fun _ _ hb => separateB_iff ha hb

/-! ## Polynomial time on every pair of bit strings -/

open Cslib.Complexity in
-- Use the two-element subset with both entries selected, normalizing even noncanonical words.
private theorem polySumTest {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun x => decide (decodeNat (a x) + decodeNat (b x) = decodeNat (c x)) := by
  have hn := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have he : IsPolyTime fun x =>
      Karp.encodeSS [decodeNat (a x), decodeNat (b x)] (decodeNat (c x)) := by
    simp only [Karp.encodeSS, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← FramedCNF.normalizeNat_eq_encode_decode]
    exact polyPack (hc.comp hn) (polyPack (ha.comp hn) ((hb.comp hn).comp polyDelimit))
  have h := (polyPair he (polyConst [true, true])).comp Karp.isPolyTime_ssCheck
  convert h using 1
  funext x
  rw [Bool.eq_iff_iff, Function.comp_apply, Karp.SSVerify.ssCheck_encode]
  simp [Karp.SSVerify.pick]

private theorem polyCheckB {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun x => checkB (X x) (W x) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have a := g.comp f
  have b := g.comp g
  have z := polyConst []
  have one := polyConst [true]
  have three := polyConst [true, true]
  have hm : IsPolyTime fun s => matchesB (firstFrame s) (secondField s) (thirdField s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatEq (a.comp f) one)
      (polyNatLt z (a.comp g))) (polyNotB (polyNatLt three (a.comp g))))
      (polyNatEq (a.comp g) (b.comp f))
  have hn : IsPolyTime fun s => nextB (firstFrame s) (secondField s) (thirdField s) :=
    combine Bool.and (polyNotB (polyNatEq (a.comp f) (b.comp f)))
      (polySumTest (a.comp g) one (b.comp g))
  have hs := b.comp b
  have hshift := (polyAppend hs ((polyPack z (b.comp a)).comp polyDelimit)).comp g
  have hf : IsPolyTime fun s => fitsB (firstFrame s) (secondField s) (thirdField s) :=
    combine Bool.and (combine Bool.and (polyFrameLt z a) (polyAll2 hm z a hs))
      (polyAll2 hn z hs hshift)
  have hc : IsPolyTime fun s => budgetB (firstFrame s) (secondField s) (thirdField s) :=
    combine Bool.and (combine Bool.and (polyNatLt z (a.comp a))
      (polyNotB (polyNatLt f (a.comp f)))) (polySumTest (a.comp a) (b.comp f) (a.comp f))
  have hd : IsPolyTime fun s => differentB (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and (polyNatEq (f.comp f) a) (polyNatEq (f.comp g) b))
  have hsep : IsPolyTime fun s => separateB (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (f.comp f) a)
      (polyAllF (P := fun ys t => allF differentB t ys) (polyAllF hd g f) (g.comp b) (f.comp b))
  have hrows := polyAllF (P := fun ys r => allF separateB r ys) (polyAllF hsep g f) hw hw
  have hend := (polyAppend hw (polyConst (delimit (bitEncode (default : Row))))).comp g
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq (hx.comp f) three) (polyNatLt z (hx.comp b))) (polyAll2 hf z (hx.comp a) hw))
    (polyAll2 hc (hx.comp b) hw hend)) hrows

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hslots := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable JobShopSchedulingInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hslots) polyDecodable_nat)
  have hr : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat hslots))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (combine Bool.and (hi _ hx) (hr _ hw)) (polyCheckB hx hw)) ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ## Size in bits -/

private theorem list_width {α : Type} [BitstringEncoding α] {xs : List α} {m n : ℕ}
    (hl : xs.length ≤ m) (hw : ∀ a ∈ xs, (bitEncode a).length ≤ n) :
    (bitEncode xs).length ≤ m * (2 * n + 1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right (2 * n + 1) hl)
  clear hl
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha := hw a (by simp)
    have ht := ih fun t h => hw t (List.mem_cons_of_mem _ h)
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul xs.length]
    omega

private theorem Fits.start_le {job : List (ℕ × ℕ)} {r : Row} (h : Fits job r)
    (k : ℕ) (hk : k < r.2.2.length) : r.2.2[k].2 ≤ r.2.1 := by
  rw [← List.getD_eq_getElem _ (0, r.2.1) hk]
  refine Nat.decreasingInduction' (motive := fun l => (r.2.2.getD l (0, r.2.1)).2 ≤ r.2.1)
    (fun l hl _ ih => ?_) hk.le ?_
  · have he := (h.2.2 l hl).2
    rw [List.getD_eq_getElem _ _ hl] at he ⊢
    omega
  · rw [List.getD_eq_default _ _ le_rfl]

private theorem row_width {job : List (ℕ × ℕ)} {r s : Row} {K n : ℕ} (h : Fits job r)
    (hb : Budget K r s) (hK : K.size ≤ n) (hn : 2 ≤ n) (hl : job.length ≤ n) :
    (bitEncode r).length ≤ 4 * n + 2 + n * (2 * (3 * n + 1) + 1) := by
  obtain ⟨-, hle, hadd⟩ := hb
  have hr := (Nat.size_le_size hle).trans hK
  have hc : r.2.1.size ≤ n := (Nat.size_le_size (show r.2.1 ≤ K by omega)).trans hK
  have hslots : (bitEncode r.2.2).length ≤ n * (2 * (3 * n + 1) + 1) := by
    apply list_width (h.2.1.1.symm.le.trans hl)
    intro t ht
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    have hm := h.2.1.2 ⟨k, by rw [h.2.1.1]; exact hk⟩
    rw [List.getD_eq_getElem _ _ hk] at hm
    have hp : r.2.2[k].1 ≤ 3 := hm.2.2.2 ▸ hm.2.2.1
    have hw : r.2.2[k].1.size ≤ n := (Nat.size_le_size hp).trans hn
    have hs := (Nat.size_le_size (h.start_le k hk)).trans hc
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem certificate_bound {x : Bits} {i : JobShopSchedulingInstance} {rs : List Row}
    (hx : bitDecode x = some i) (h : Valid i rs) :
    (bitEncode rs).length ≤ 31 * (x.length + 2) ^ 3 := by
  obtain ⟨-, -, ⟨hl, hf⟩, hb, -⟩ := h
  obtain ⟨m, rest, rfl, -, ht⟩ := decoded_pair_parts hx
  obtain ⟨jobs, K, rfl, hj, hK⟩ := decoded_pair_parts ht
  let n := (delimit m ++ (delimit jobs ++ K)).length + 2
  have hn : n = 2 * m.length + 2 * jobs.length + K.length + 4 := by
    simp only [n, List.length_append, length_delimit]
    omega
  have hwidth : i.2.2.size ≤ n := by
    have he : decodeNat K = i.2.2 := Option.some.inj hK
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le K).trans (by omega)
  have hcount := decoded_list_length_le hj
  have htasks := sum_le_of_decode List.length (fun _ _ ha => decoded_list_length_le ha) hj
  have hrows : (bitEncode rs).length ≤ n * (2 * (4 * n + 2 + n * (2 * (3 * n + 1) + 1)) + 1) := by
    apply list_width (hl.symm.le.trans (hcount.trans (show jobs.length ≤ n by omega)))
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    let j : Fin i.2.1.length := ⟨k, by omega⟩
    have hf' := hf j
    have hb' := hb k hk
    rw [List.getD_eq_getElem _ _ hk] at hf' hb'
    have hlen := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem _ j))
    exact row_width hf' hb' hwidth (by omega) (hlen.trans (htasks.trans (by omega)))
  refine hrows.trans ?_
  change _ ≤ 31 * n ^ 3
  have h₁ : n ≤ n * n := Nat.le_mul_of_pos_right _ (by omega)
  have h₂ : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

/-- **THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorUnitNoWaitJobShopCompletionTime_mem_NP :
    threeProcessorUnitNoWaitJobShopCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 31 * (Polynomial.X + Polynomial.C 2) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := JobShopSchedulingInstance) x with
  | none => simp [threeProcessorUnitNoWaitJobShopCompletionTimeDec, hx, verify]
  | some i =>
    simp only [threeProcessorUnitNoWaitJobShopCompletionTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hs⟩
      obtain ⟨rs, hr⟩ := valid_complete hw hs
      refine ⟨bitEncode rs, ?_, ?_⟩
      · simpa using certificate_bound hx hr
      · simpa [verify, hx, bitDecode_bitEncode] using (checkB_iff hx (bitDecode_bitEncode rs)).2 hr
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs =>
        exact valid_sound ((checkB_iff hx hw).1 (Bool.and_eq_true_iff.mp hv).2)

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTime
