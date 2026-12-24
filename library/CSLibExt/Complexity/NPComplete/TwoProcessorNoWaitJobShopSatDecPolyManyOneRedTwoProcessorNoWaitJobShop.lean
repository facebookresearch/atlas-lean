/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to two-processor no-wait job-shop scheduling

The reduction passes through PARTITION. A three-task job must span the full deadline and
leaves two equal windows on processor 1. Each positive input weight becomes a single task
of twice its weight on that processor. The two windows can hold all the tasks exactly when
the weights have an equal partition. The encoding map uses the existing PARTITION to
SUBSET-SUM reduction to compute the doubled weights and their half-sum.

## Main result

`satDec_polyManyOneRed_twoProcessorNoWaitJobShop` is the polynomial-time reduction on bitstrings.

References for the NP-hardness result are Garey and Johnson, *Computers and Intractability*
(1979), [SS16], p. 242, comment, with [SS18], and Sahni and Cho, “Complexity of scheduling
shops with no wait in process”, *Mathematics of Operations Research* 4 (1979), 448–457.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop

open JobShopScheduling (JobShopSchedulingInstance Task taskLength taskProcessor)
open BitstringEncoding ComplexityTheory Partition Finset

private def itemJob (w : ℕ) : List (ℕ × ℕ) := [(w, 1)]

private def instanceOf (c : ℕ) (ws : List ℕ) : JobShopSchedulingInstance :=
  (2, [(c, 2), (1, 1), (c, 2)] :: ws.map itemJob, 2 * c + 1)

private theorem wellFormed_instanceOf (c : ℕ) (ws : List ℕ) : WellFormed (instanceOf c ws) := by
  simp [WellFormed, JobShopScheduling.WellFormed, instanceOf, itemJob, List.isChain_cons_cons]
  grind

private def guardTask (c : ℕ) (ws : List ℕ) (k : Fin 3) : Task (instanceOf c ws) :=
  ⟨⟨0, by simp [instanceOf]⟩, k⟩

private def itemTask (c : ℕ) (ws : List ℕ) (j : Fin ws.length) : Task (instanceOf c ws) :=
  ⟨⟨j.val + 1, by simp [instanceOf]⟩, ⟨0, by
    simp [instanceOf, itemJob, List.get_eq_getElem]⟩⟩

private theorem task_ext {i : JobShopSchedulingInstance} {t u : Task i}
    (h₁ : t.1.val = u.1.val) (h₂ : t.2.val = u.2.val) : t = u := by
  obtain ⟨j, k⟩ := t
  obtain ⟨j', k'⟩ := u
  have hj : j = j' := Fin.ext h₁
  subst j'
  congr
  exact Fin.ext h₂

private theorem itemTask_injective (c : ℕ) (ws : List ℕ) :
    Function.Injective (itemTask c ws) := by
  intro j k h
  apply Fin.ext
  have he := congrArg (fun t : Task (instanceOf c ws) => t.1.val) h
  change j.val + 1 = k.val + 1 at he
  omega

private theorem task_cases (c : ℕ) (ws : List ℕ) (t : Task (instanceOf c ws)) :
    (∃ k, t = guardTask c ws k) ∨ ∃ j, t = itemTask c ws j := by
  obtain ⟨⟨_ | j, hj⟩, k⟩ := t
  · exact Or.inl ⟨k, rfl⟩
  · have hlt : j < ws.length := by simpa [instanceOf] using hj
    have hk : k.val < 1 := by simpa [instanceOf, List.get_eq_getElem, itemJob] using k.isLt
    exact Or.inr ⟨⟨j, hlt⟩, task_ext rfl (by change k.val = 0; omega)⟩

@[simp] private theorem guardTask_length (c : ℕ) (ws : List ℕ) (k : Fin 3) :
    taskLength (instanceOf c ws) (guardTask c ws k) = if k = 1 then 1 else c := by
  fin_cases k <;> rfl

@[simp] private theorem guardTask_processor (c : ℕ) (ws : List ℕ) (k : Fin 3) :
    taskProcessor (instanceOf c ws) (guardTask c ws k) = if k = 1 then 1 else 2 := by
  fin_cases k <;> rfl

@[simp] private theorem itemTask_length (c : ℕ) (ws : List ℕ) (j : Fin ws.length) :
    taskLength (instanceOf c ws) (itemTask c ws j) = ws.get j := by
  simp [taskLength, instanceOf, itemTask, itemJob, List.get_eq_getElem]

@[simp] private theorem itemTask_processor (c : ℕ) (ws : List ℕ) (j : Fin ws.length) :
    taskProcessor (instanceOf c ws) (itemTask c ws j) = 1 := by
  simp [taskProcessor, instanceOf, itemTask, itemJob, List.get_eq_getElem]

private def Fits {ι : Type*} (c : ℕ) (w s : ι → ℕ) : Prop :=
  (∀ j, s j + w j ≤ c ∨ c + 1 ≤ s j ∧ s j + w j ≤ 2 * c + 1) ∧
  (∀ j k, j ≠ k → s j + w j ≤ s k ∨ s k + w k ≤ s j)

private theorem fits_of_feasible {c : ℕ} {ws : List ℕ}
    (h : TwoProcessorNoWaitJobShopFeasible (instanceOf c ws)) :
    ∃ s, Fits c ws.get s := by
  obtain ⟨σ, hinj, hsep, _, hdone, hnext⟩ := h
  let s := fun j : Fin ws.length => σ (itemTask c ws j)
  have h01 : σ (guardTask c ws 1) = σ (guardTask c ws 0) + c := by
    exact hnext (guardTask c ws 0).1 (0 : Fin 3) (1 : Fin 3) rfl
  have h12 : σ (guardTask c ws 2) = σ (guardTask c ws 1) + 1 := by
    exact hnext (guardTask c ws 0).1 (1 : Fin 3) (2 : Fin 3) rfl
  have h₂ : σ (guardTask c ws 2) + c ≤ 2 * c + 1 := by
    exact hdone (guardTask c ws 0).1 (2 : Fin 3) rfl
  have h₁ : σ (guardTask c ws 1) = c := by omega
  have separate (t u : Task (instanceOf c ws)) (hne : t ≠ u)
      (hp : taskProcessor _ t = taskProcessor _ u) :
      σ t + taskLength _ t ≤ σ u ∨ σ u + taskLength _ u ≤ σ t := by
    rcases lt_or_gt_of_ne (fun he => hne (hinj t u hp he)) with hlt | hgt
    · exact Or.inl (hsep u t hp.symm hlt)
    · exact Or.inr (hsep t u hp hgt)
  refine ⟨s, fun j => ?_, fun j k hne => ?_⟩
  · have hne : itemTask c ws j ≠ guardTask c ws 1 := by
      intro he
      have := congrArg (fun t : Task (instanceOf c ws) => t.1.val) he
      change j.val + 1 = 0 at this
      omega
    have hs := separate (itemTask c ws j) (guardTask c ws 1) hne (by simp)
    have hd : s j + ws.get j ≤ 2 * c + 1 := by
      have hlast : (itemTask c ws j).2.val + 1 =
          ((instanceOf c ws).2.1.get (itemTask c ws j).1).length := by
        simp [instanceOf, itemTask, List.get_eq_getElem, itemJob]
      rw [← itemTask_length c ws j]
      exact hdone _ _ hlast
    simpa only [itemTask_length, guardTask_length, ↓reduceIte, h₁, s] using
      hs.imp id (fun hr => And.intro hr hd)
  · simpa only [itemTask_length, s] using
      separate (itemTask c ws j) (itemTask c ws k)
        (fun he => hne (itemTask_injective c ws he)) (by simp)

private def startTime {c : ℕ} {ws : List ℕ} (s : Fin ws.length → ℕ)
    (t : Task (instanceOf c ws)) : ℕ :=
  if h : t.1.val = 0 then
    if t.2.val = 0 then 0 else if t.2.val = 1 then c else c + 1
  else s ⟨t.1.val - 1, by
    have ht : t.1.val < ws.length + 1 := by simpa [instanceOf] using t.1.isLt
    omega⟩

@[simp] private theorem startTime_guard {c : ℕ} {ws : List ℕ} (s : Fin ws.length → ℕ)
    (k : Fin 3) :
    startTime s (guardTask c ws k) = if k = 0 then 0 else if k = 1 then c else c + 1 := by
  fin_cases k <;> rfl

@[simp] private theorem startTime_item {c : ℕ} {ws : List ℕ} (s : Fin ws.length → ℕ)
    (j : Fin ws.length) : startTime s (itemTask c ws j) = s j := by
  simp [startTime, itemTask]

private theorem feasible_of_fits {c : ℕ} {ws : List ℕ} (hp : ∀ j, 0 < ws.get j)
    {s : Fin ws.length → ℕ} (h : Fits c ws.get s) :
    TwoProcessorNoWaitJobShopFeasible (instanceOf c ws) := by
  let σ := startTime (c := c) s
  have separate (t u : Task (instanceOf c ws)) (hne : t ≠ u)
      (hm : taskProcessor _ t = taskProcessor _ u) :
      σ t + taskLength _ t ≤ σ u ∧ σ t < σ u ∨
        σ u + taskLength _ u ≤ σ t ∧ σ u < σ t := by
    rcases task_cases c ws t with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases task_cases c ws u with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hjk : j ≠ k := fun he => hne (congrArg _ he)
      fin_cases j <;> fin_cases k <;> simp_all [σ]
    · have hj : j = 1 := by simpa [ite_eq_left_iff] using hm
      subst j
      have hh := h.1 k
      simp only [σ, startTime_guard, startTime_item, guardTask_length, itemTask_length,
        Fin.reduceEq, ↓reduceIte]
      have := hp k
      omega
    · have hk : k = 1 := by simpa [eq_comm, ite_eq_left_iff] using hm
      subst k
      have hh := h.1 j
      simp only [σ, startTime_guard, startTime_item, guardTask_length, itemTask_length,
        Fin.reduceEq, ↓reduceIte]
      have := hp j
      omega
    · have hjk : j ≠ k := fun he => hne (congrArg _ he)
      have hh := h.2 j k hjk
      simp only [σ, startTime_item, itemTask_length]
      have := hp j
      have := hp k
      omega
  have next (j : Fin (instanceOf c ws).2.1.length)
      (k k' : Fin ((instanceOf c ws).2.1.get j).length) (hk : k'.val = k.val + 1) :
      σ ⟨j, k'⟩ = σ ⟨j, k⟩ + taskLength _ ⟨j, k⟩ := by
    obtain ⟨_ | j, hj⟩ := j
    · have guardNext (a b : Fin 3) (hab : b.val = a.val + 1) :
          σ (guardTask c ws b) = σ (guardTask c ws a) + taskLength _ (guardTask c ws a) := by
        fin_cases a <;> fin_cases b <;> first
          | rfl
          | exact (Nat.zero_add c).symm
          | simp at hab
      exact guardNext k k' hk
    · have hk' : k'.val < 1 := by
        simpa [instanceOf, List.get_eq_getElem, itemJob] using k'.isLt
      omega
  refine ⟨σ, ?_, ?_, fun j k k' h => (next j k k' h).ge, ?_, next⟩
  · intro t u hm he
    by_contra hne
    have := separate t u hne hm
    omega
  · intro t u hm ht
    have := separate t u (fun he => by subst t; exact (lt_irrefl _) ht) hm
    omega
  · intro j k hk
    let t : Task (instanceOf c ws) := ⟨j, k⟩
    rcases task_cases c ws t with ⟨a, ha⟩ | ⟨a, ha⟩
    · change σ t + taskLength _ t ≤ 2 * c + 1
      rw [ha]
      fin_cases a <;> simp [σ] <;> omega
    · change σ t + taskLength _ t ≤ 2 * c + 1
      rw [ha]
      simp only [σ, startTime_item, itemTask_length]
      have := h.1 a
      omega

private theorem sum_le_of_separated {ι : Type*} (u : Finset ι)
    (w s : ι → ℕ) (lo hi : ℕ) (hlo : ∀ j ∈ u, lo ≤ s j)
    (hhi : ∀ j ∈ u, s j + w j ≤ hi)
    (hsep : ∀ j k, j ≠ k → s j + w j ≤ s k ∨ s k + w k ≤ s j) :
    ∑ j ∈ u, w j ≤ hi - lo := by
  classical
  let slots := fun j => Ico (s j) (s j + w j)
  have hdis : (u : Set ι).PairwiseDisjoint slots := by
    intro j _ k _ hjk
    refine disjoint_left.mpr fun t hj hk => ?_
    have hj' := mem_Ico.mp hj
    have hk' := mem_Ico.mp hk
    have := hsep j k hjk
    omega
  have hsub : u.biUnion slots ⊆ Ico lo hi := by
    intro t ht
    obtain ⟨j, hj, htj⟩ := mem_biUnion.mp ht
    have htj' := mem_Ico.mp htj
    exact mem_Ico.mpr ⟨(hlo j hj).trans htj'.1, htj'.2.trans_le (hhi j hj)⟩
  simpa [card_biUnion hdis, slots, Nat.card_Ico] using card_le_card hsub

private theorem fits_of_sums {ι : Type*} [Fintype ι] [LinearOrder ι]
    (c : ℕ) (w : ι → ℕ) (u : Finset ι) (hu : ∑ j ∈ u, w j ≤ c)
    (hv : ∑ j ∈ uᶜ, w j ≤ c) : ∃ s, Fits c w s := by
  classical
  let side := fun j : ι => if j ∈ u then u else uᶜ
  let base := fun j : ι => if j ∈ u then 0 else c + 1
  let s := fun j : ι => base j + ∑ k ∈ (side j).filter (· < j), w k
  have insert_subset {v v' : Finset ι} {j : ι} (hj : j ∈ v') (hsub : v ⊆ v')
      (hne : j ∉ v) : (∑ k ∈ v, w k) + w j ≤ ∑ k ∈ v', w k := by
    rw [add_comm, ← sum_insert hne]
    exact sum_le_sum_of_subset (Finset.insert_subset hj hsub)
  have hend (j : ι) : s j + w j ≤ base j + c := by
    have hm : j ∈ side j := by by_cases h : j ∈ u <;> simp [side, h]
    have hh : ∑ k ∈ side j, w k ≤ c := by by_cases h : j ∈ u <;> simpa [side, h]
    have hsum := insert_subset hm (filter_subset (· < j) _) (by simp)
    dsimp only [s]
    omega
  have hlo (j : ι) : base j ≤ s j := Nat.le_add_right _ _
  have ordered (j k : ι) (hlt : j < k) (hm : (j ∈ u ↔ k ∈ u)) :
      s j + w j ≤ s k := by
    have hs : side j = side k := by simp [side, hm]
    have hb : base j = base k := by simp [base, hm]
    have hmem : j ∈ side k := by rw [← hs]; by_cases h : j ∈ u <;> simp [side, h]
    have hsum := insert_subset (v := (side j).filter (· < j))
      (v' := (side k).filter (· < k)) (mem_filter.mpr ⟨hmem, hlt⟩)
      (by
        intro i hi
        obtain ⟨him, hij⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hs ▸ him, hij.trans hlt⟩) (by simp)
    dsimp only [s]
    omega
  refine ⟨s, fun j => ?_, fun j k hne => ?_⟩
  · have he := hend j
    have hl := hlo j
    by_cases h : j ∈ u <;> simp only [base, h, ↓reduceIte] at he hl <;> omega
  · by_cases hj : j ∈ u <;> by_cases hk : k ∈ u
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (ordered j k hlt (by simp [hj, hk]))
      · exact Or.inr (ordered k j hgt (by simp [hj, hk]))
    · have hl := hlo k
      have he := hend j
      simp only [base, hj, hk, ↓reduceIte] at hl he
      omega
    · have hl := hlo j
      have he := hend k
      simp only [base, hj, hk, ↓reduceIte] at hl he
      omega
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (ordered j k hlt (by simp [hj, hk]))
      · exact Or.inr (ordered k j hgt (by simp [hj, hk]))

private theorem feasible_iff_sublist (c : ℕ) (ws : List ℕ) (hp : ∀ a ∈ ws, 0 < a)
    (hsize : ws.sum = 2 * c) :
    TwoProcessorNoWaitJobShopFeasible (instanceOf c ws) ↔
      ∃ l : List ℕ, l.Sublist ws ∧ l.sum = c := by
  classical
  have hsub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange ws.length) ws.get c
  simp only [List.map_get_finRange, List.mem_finRange, implies_true, true_and] at hsub
  rw [hsub]
  have htotal (u : Finset (Fin ws.length)) :
      (∑ j ∈ u, ws.get j) + (∑ j ∈ uᶜ, ws.get j) = 2 * c := by
    rw [sum_add_sum_compl, ← List.sum_ofFn, List.ofFn_get, hsize]
  constructor
  · intro hf
    obtain ⟨s, h, hd⟩ := fits_of_feasible hf
    let u := univ.filter (fun j : Fin ws.length => s j + ws.get j ≤ c)
    have hleft : ∑ j ∈ u, ws.get j ≤ c := by
      simpa using sum_le_of_separated u ws.get s 0 c (fun _ _ => Nat.zero_le _)
        (fun j hj => (mem_filter.mp hj).2) hd
    have hright : ∑ j ∈ uᶜ, ws.get j ≤ c := by
      have hr (j : Fin ws.length) (hj : j ∈ uᶜ) :
          c + 1 ≤ s j ∧ s j + ws.get j ≤ 2 * c + 1 :=
        (h j).resolve_left (by simpa [u] using hj)
      have hs := sum_le_of_separated uᶜ ws.get s (c + 1) (2 * c + 1)
        (fun j hj => (hr j hj).1) (fun j hj => (hr j hj).2) hd
      omega
    exact ⟨u, by have := htotal u; omega⟩
  · rintro ⟨u, hu⟩
    obtain ⟨s, hs⟩ := fits_of_sums c ws.get u hu.le (by have := htotal u; omega)
    exact feasible_of_fits (fun j => hp _ (ws.get_mem j)) hs

-- Dropping zeros preserves every sublist sum and gives the item jobs positive lengths.
private def positiveWeights (ws : List ℕ) : List ℕ := ws.filter (0 < ·)

private theorem positiveWeights_sum (ws : List ℕ) : (positiveWeights ws).sum = ws.sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [positiveWeights] at ih ⊢
    cases w <;> simp [ih]

private theorem exists_sublist_positiveWeights (ws : List ℕ) (c : ℕ) :
    (∃ l : List ℕ, l.Sublist (positiveWeights ws) ∧ l.sum = c) ↔
      ∃ l : List ℕ, l.Sublist ws ∧ l.sum = c := by
  constructor
  · rintro ⟨l, hl, hs⟩
    exact ⟨l, hl.trans List.filter_sublist, hs⟩
  · rintro ⟨l, hl, hs⟩
    exact ⟨positiveWeights l, hl.filter _, (positiveWeights_sum l).trans hs⟩

open Computability
open Cslib.Complexity (isPolyTime_id isPolyTime_const)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.Emit3 (encodeNat_bit1 encodeNat_eq_nil)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop (firstFrame afterFrame firstFrame_delimit
  afterFrame_delimit polyFirstFrame polyAfterFrame polyDecodable_list polyDecodable_nat polyIte)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)

private def taskCode (w : List Bool) (p : ℕ) : List Bool := delimit (delimit w ++ encodeNat p)

-- Each length bit lies inside the length, task and job delimiters.
private def itemBit (b : Bool) : List Bool := [true, true, true, true, true, true, true, b]

private def itemCodes : List Bool → List Bool :=
  blocks [] itemBit fun last => if last.isSome then delimit (taskCode [] 1) else []

private theorem itemCode_eq (p : List Bool) :
    delimit (taskCode p 1) = p.flatMap itemBit ++ delimit (taskCode [] 1) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change itemBit b ++ delimit (taskCode p 1) =
      itemBit b ++ (p.flatMap itemBit ++ delimit (taskCode [] 1))
    rw [ih]

private theorem getLast?_present (w : ℕ) (hw : w ≠ 0) :
    (encodeNat w).getLast?.isSome = true := by
  have he : encodeNat w ≠ [] := fun h => hw (encodeNat_eq_nil.mp h)
  cases hp : encodeNat w with
  | nil => exact (he hp).elim
  | cons b bs => simp

private theorem itemCodes_eq (ws : List ℕ) :
    itemCodes (ws.flatMap fun w => delimit (encodeNat w)) =
      (positiveWeights ws).flatMap fun w => delimit (taskCode (encodeNat w) 1) := by
  induction ws with
  | nil => simp [itemCodes, positiveWeights]
  | cons w ws ih =>
    simp only [List.flatMap_cons, itemCodes, blocks_frame, List.nil_append] at ih ⊢
    rw [ih]
    cases w with
    | zero => rfl
    | succ w =>
      simp only [getLast?_present _ (Nat.succ_ne_zero _), ↓reduceIte, ← itemCode_eq]
      simp [positiveWeights]

private def guardCode (c : List Bool) : List Bool :=
  delimit (taskCode c 2 ++ taskCode (encodeNat 1) 1 ++ taskCode c 2)

private def reframe (y : List Bool) : List Bool :=
  delimit (encodeNat 2) ++
    (delimit (guardCode (firstFrame y) ++ itemCodes (afterFrame y)) ++
      (true :: firstFrame y))

private theorem polyTaskCode (p : ℕ) : IsPolyTime (fun w : List Bool => taskCode w p) :=
  (polyAppend polyDelimit (isPolyTime_const (encodeNat p))).comp polyDelimit

private theorem polyReframe : IsPolyTime reframe := by
  have hg : IsPolyTime guardCode :=
    (polyAppend (polyAppend (polyTaskCode 2) (isPolyTime_const (taskCode (encodeNat 1) 1)))
      (polyTaskCode 2)).comp polyDelimit
  have hi : IsPolyTime itemCodes := polyBlocks _ _ _
  have hj := (polyAppend (polyFirstFrame.comp hg) (polyAfterFrame.comp hi)).comp polyDelimit
  exact polyAppend (isPolyTime_const (delimit (encodeNat 2)))
    (polyAppend hj (polyAppend (isPolyTime_const [true]) polyFirstFrame))

private theorem reframe_encode (ws : List ℕ) (c : ℕ) :
    reframe (encodeSS ws c) = bitEncode (instanceOf c (positiveWeights ws)) := by
  rw [reframe, encodeSS, firstFrame_delimit, afterFrame_delimit, itemCodes_eq, ← encodeNat_bit1]
  have task (w p : ℕ) : delimit (bitEncode (w, p)) = taskCode (encodeNat w) p := by
    change delimit (delimit (bitEncode w) ++ bitEncode p) = _
    simp only [BinaryNatEncoding.bitEncode_nat, taskCode]
  have emp : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
  have single (w : ℕ) : bitEncode (itemJob w) = taskCode (encodeNat w) 1 := by
    rw [itemJob, bitEncode_cons, task, emp, List.append_nil]
  have guard : guardCode (encodeNat c) = delimit
      (bitEncode ([(c, 2), (1, 1), (c, 2)] : List (ℕ × ℕ))) := by
    simp only [bitEncode_cons, task, emp, List.append_nil, guardCode, List.append_assoc]
  have tailCode (xs : List ℕ) :
      bitEncode (xs.map itemJob) =
        xs.flatMap fun w => delimit (taskCode (encodeNat w) 1) := by
    induction xs with
    | nil => rfl
    | cons w xs ih =>
      rw [List.map_cons, bitEncode_cons, single, ih, List.flatMap_cons]
  rw [← tailCode, guard]
  change _ = delimit (bitEncode (2 : ℕ)) ++ (delimit (bitEncode
    ([(c, 2), (1, 1), (c, 2)] :: (positiveWeights ws).map itemJob)) ++ bitEncode (2 * c + 1))
  simp only [bitEncode_cons, BinaryNatEncoding.bitEncode_nat]

private def reduce (x : List Bool) : List Bool :=
  if (bitDecode (α := List ℕ) x).isSome then reframe (reduceToSubsetSum x) else []

private theorem polyReduce : IsPolyTime reduce :=
  polyIte (polyDecodable_list polyDecodable_nat id isPolyTime_id)
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyReframe) (isPolyTime_const [])

private theorem partition_reduction :
    Cslib.Complexity.PolyManyOneRed partitionDec twoProcessorNoWaitJobShopDec := by
  classical
  refine ⟨reduce, polyReduce, fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, hx, reduce, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some as =>
    let ws := positiveWeights (as.map (· * 2))
    have hp : ∀ w ∈ ws, 0 < w := fun w hw => of_decide_eq_true (List.mem_filter.mp hw).2
    have hs : ws.sum = 2 * as.sum := by
      rw [positiveWeights_sum]
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    simp only [partitionDec, hx, reduce, Option.isSome_some, ↓reduceIte, reduceToSubsetSum,
      reframe_encode, twoProcessorNoWaitJobShopDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    change PartitionFeasible as ↔ WellFormed (instanceOf as.sum ws) ∧
      TwoProcessorNoWaitJobShopFeasible (instanceOf as.sum ws)
    rw [and_iff_right (wellFormed_instanceOf _ _), feasible_iff_sublist _ _ hp hs]
    exact (feasible_iff_doubled_sublist as).trans (exists_sublist_positiveWeights _ _).symm

/-- **SAT reduces to TWO-PROCESSOR NO-WAIT JOB-SHOP SCHEDULING.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS16], comment, with [SS18];
Sahni and Cho (1979). -/
public theorem satDec_polyManyOneRed_twoProcessorNoWaitJobShop :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorNoWaitJobShopDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ cook_levin_SAT_np_complete.1) partition_reduction

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop
