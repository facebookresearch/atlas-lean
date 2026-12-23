/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopConstantTransportDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.PartitionSizes
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.GetD
import MathlibExt.Data.List.SublistSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to two-machine robot flow shop with constant transport time

The theorem `satDec_polyManyOneRed_robotFlowShopConstantTransport` factors the reduction
through PARTITION. Setting the deadline equal to the total transport time forces the robot
to run without idle time. The middle control job then splits the ordinary jobs into two
groups of equal weight.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport

open Finset
open scoped BigOperators

private def Separated {J : Type} (s d : J → ℕ) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → s i + d i ≤ s j ∨ s j + d j ≤ s i

private def Schedulable {J : Type} (a b : J → ℕ) (T K : ℕ) : Prop :=
  ∃ s r u : J → ℕ, Separated s a ∧ Separated r (fun _ => T) ∧ Separated u b ∧
    ∀ j, s j + a j ≤ r j ∧ r j + T ≤ u j ∧ u j + b j ≤ K

private theorem capacity {J : Type} (A : Finset J) {s d : J → ℕ} (h : Separated s d)
    {l u : ℕ} (hb : ∀ j ∈ A, l ≤ s j ∧ s j + d j ≤ u) :
    ∑ j ∈ A, d j ≤ u - l := by
  classical
  let occupied (j : J) := Ico (s j) (s j + d j)
  have hd : (A.biUnion occupied).card = ∑ j ∈ A, d j := by
    rw [card_biUnion]
    · simp [occupied]
    · intro i hi j hj hij
      refine disjoint_left.mpr fun k hk₁ hk₂ => ?_
      have h₁ := mem_Ico.mp hk₁
      have h₂ := mem_Ico.mp hk₂
      rcases h hij with h | h <;> omega
  rw [← hd, ← Nat.card_Ico]
  exact card_le_card fun k hk => by
    obtain ⟨j, hj, hk⟩ := mem_biUnion.mp hk
    have h₁ := mem_Ico.mp hk
    have h₂ := hb j hj
    exact mem_Ico.mpr ⟨by omega, by omega⟩

private def before {J κ : Type} [Fintype J] [LinearOrder κ] (key : J → κ) (j : J) :
    Finset J :=
  univ.filter fun i => key i < key j

private def through {J κ : Type} [Fintype J] [LinearOrder κ] (key : J → κ) (j : J) :
    Finset J :=
  univ.filter fun i => key i ≤ key j

private theorem mem_before {J κ : Type} [Fintype J] [LinearOrder κ] {key : J → κ} {i j : J} :
    i ∈ before key j ↔ key i < key j := by simp [before]

private theorem mem_through {J κ : Type} [Fintype J] [LinearOrder κ] {key : J → κ} {i j : J} :
    i ∈ through key j ↔ key i ≤ key j := by simp [through]

private theorem through_eq_insert {J κ : Type} [Fintype J] [DecidableEq J] [LinearOrder κ]
    {key : J → κ} (hk : Function.Injective key) (j : J) :
    through key j = insert j (before key j) := by
  ext i
  simp only [mem_through, mem_insert, mem_before]
  rw [le_iff_lt_or_eq, hk.eq_iff, or_comm]

private theorem rank_sum {J κ : Type} [Fintype J] [LinearOrder κ] {key : J → κ}
    (hk : Function.Injective key) (j : J) :
    (before key j).card + (before (κ := κᵒᵈ) key j).card + 1 = Fintype.card J := by
  classical
  have hd : Disjoint (before key j) (before (κ := κᵒᵈ) key j) :=
    disjoint_left.mpr fun _ hi hj =>
      (mem_before.mp hi).not_gt ((mem_before (κ := κᵒᵈ)).mp hj)
  have hu : before key j ∪ before (κ := κᵒᵈ) key j = univ.erase j := by
    ext i
    simp only [mem_union, mem_before, mem_erase, mem_univ, and_true]
    constructor
    · rintro (hl | hr)
      · exact ne_of_apply_ne key hl.ne
      · have hr' : key j < key i := (mem_before (κ := κᵒᵈ)).mp hr
        exact ne_of_apply_ne key hr'.ne.symm
    · intro hij
      exact (lt_or_gt_of_ne (hk.ne hij)).imp id (mem_before (κ := κᵒᵈ)).mpr
  rw [← card_union_of_disjoint hd, hu, card_erase_of_mem (mem_univ _), card_univ]
  have := Fintype.card_pos_iff.mpr ⟨j⟩
  omega

-- Run the first machine from time zero and pack the last machine back from the deadline.
private theorem scheduleOfOrder {J κ : Type} [Fintype J] [LinearOrder κ] {key : J → κ}
    (hk : Function.Injective key) {a b : J → ℕ} {T : ℕ}
    (ha : ∀ j, ∑ i ∈ through key j, a i ≤ (before key j).card * T)
    (hb : ∀ j, ∑ i ∈ through (κ := κᵒᵈ) key j, b i ≤
      (before (κ := κᵒᵈ) key j).card * T) :
    Schedulable a b T (Fintype.card J * T) := by
  classical
  let K := Fintype.card J * T
  let r j := (before key j).card * T
  let s j := ∑ i ∈ before key j, a i
  let v j := ∑ i ∈ through (κ := κᵒᵈ) key j, b i
  have sum_through {κ' : Type} [LinearOrder κ'] {k : J → κ'} (hf : Function.Injective k)
      (f : J → ℕ) (j : J) : ∑ i ∈ through k j, f i = (∑ i ∈ before k j, f i) + f j := by
    rw [through_eq_insert hf, sum_insert (by simp [mem_before]), add_comm]
  have gap (j : J) : r j + T + (before (κ := κᵒᵈ) key j).card * T = K := by
    simpa [r, K, Nat.add_mul, add_right_comm] using congrArg (· * T) (rank_sum hk j)
  have left {i j} (hij : key i < key j) : s i + a i ≤ s j := by
    dsimp only [s]
    rw [← sum_through hk]
    exact sum_le_sum_of_subset fun x hx => mem_before.mpr ((mem_through.mp hx).trans_lt hij)
  have middle {i j} (hij : key i < key j) : r i + T ≤ r j := by
    have hs : insert i (before key i) ⊆ before key j := by
      rw [← through_eq_insert hk]
      exact fun x hx => mem_before.mpr ((mem_through.mp hx).trans_lt hij)
    have hc := card_le_card hs
    rw [card_insert_of_notMem (by simp [mem_before])] at hc
    simpa [r, Nat.add_mul] using Nat.mul_le_mul_right T hc
  have right {i j} (hij : key i < key j) : K - v i + b i ≤ K - v j := by
    have hv : v i = (∑ x ∈ before (κ := κᵒᵈ) key i, b x) + b i :=
      sum_through (κ' := κᵒᵈ) hk b i
    have hs : v j ≤ ∑ x ∈ before (κ := κᵒᵈ) key i, b x :=
      sum_le_sum_of_subset fun _ hx => (mem_before (κ := κᵒᵈ)).mpr
        (hij.trans_le ((mem_through (κ := κᵒᵈ)).mp hx))
    have bound : v i ≤ (before (κ := κᵒᵈ) key i).card * T := hb i
    have time := gap i
    omega
  refine ⟨s, r, fun j => K - v j, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact (lt_or_gt_of_ne (hk.ne h)).imp left left
  · intro i j h
    exact (lt_or_gt_of_ne (hk.ne h)).imp middle middle
  · intro i j h
    exact (lt_or_gt_of_ne (hk.ne h)).imp right right
  · intro j
    have h₁ := ha j
    rw [sum_through hk] at h₁
    have h₂ := hb j
    have h₃ := gap j
    have h₄ := sum_through (κ' := κᵒᵈ) hk b j
    change s j + a j ≤ r j ∧ r j + T ≤ K - v j ∧ K - v j + b j ≤ K
    change v j ≤ _ at h₂
    change v j = _ at h₄
    exact ⟨h₁, by omega, by omega⟩

-- The deadline leaves exactly one transport slot per job.
private theorem robotRank {J : Type} [Fintype J] {r : J → ℕ} {T : ℕ} (hT : 0 < T)
    (hr : Separated r (fun _ => T)) (hK : ∀ j, r j + T ≤ Fintype.card J * T) :
    Function.Injective r ∧ ∀ j,
      (before r j).card * T = r j ∧
      r j + T + (before (κ := ℕᵒᵈ) r j).card * T = Fintype.card J * T := by
  have hinj : Function.Injective r := by
    intro i j he
    by_contra h
    have disj : r i + T ≤ r j ∨ r j + T ≤ r i := hr h
    omega
  refine ⟨hinj, fun j => ?_⟩
  have h₁ := capacity (before r j) hr (l := 0) (u := r j) fun i hi => by
    have h := mem_before.mp hi
    have disj : r i + T ≤ r j ∨ r j + T ≤ r i := hr (ne_of_apply_ne r h.ne)
    exact ⟨Nat.zero_le _, by omega⟩
  have h₂ := capacity (before (κ := ℕᵒᵈ) r j) hr (l := r j + T)
    (u := Fintype.card J * T) fun i hi => by
    have h : r j < r i := (mem_before (κ := ℕᵒᵈ)).mp hi
    have h₃ := hK i
    have disj : r j + T ≤ r i ∨ r i + T ≤ r j := hr (ne_of_apply_ne r h.ne)
    exact ⟨by omega, h₃⟩
  simp only [sum_const, smul_eq_mul, Nat.sub_zero] at h₁ h₂
  have hs := congrArg (· * T) (rank_sum hinj j)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hs
  have := hK j
  omega

private theorem accounting {J : Type} [DecidableEq J] {a w : J → ℕ} {T B : ℕ} {f m z : J}
    (h : ∀ j, a j + w j + (if j = f then T else 0) =
      T + (if j = m then B else 0) + (if j = z then B else 0)) (S : Finset J) :
    (∑ j ∈ S, a j) + (∑ j ∈ S, w j) + (if f ∈ S then T else 0) =
      S.card * T + (if m ∈ S then B else 0) + (if z ∈ S then B else 0) := by
  have he := sum_congr (rfl : S = S) fun j _ => h j
  simpa only [sum_add_distrib, sum_ite_eq', sum_const, smul_eq_mul] using he

private theorem prefixCapacity {J κ : Type} [Fintype J] [LinearOrder κ] [DecidableEq J]
    {key : J → κ} {a w : J → ℕ} {T B : ℕ} {f m z : J}
    (hk : Function.Injective key) (hf : ∀ j, key f ≤ key j) (hz : ∀ j, key j ≤ key z)
    (h : ∀ j, a j + w j + (if j = f then T else 0) =
      T + (if j = m then B else 0) + (if j = z then B else 0))
    (hm : B ≤ ∑ j ∈ through key m, w j) (hw : ∑ j, w j = 2 * B) (j : J) :
    ∑ i ∈ through key j, a i ≤ (before key j).card * T := by
  have he := accounting h (through key j)
  have hc : (through key j).card = (before key j).card + 1 := by
    rw [through_eq_insert hk, card_insert_of_notMem (by simp [mem_before])]
  have hmem : f ∈ through key j := mem_through.mpr (hf j)
  rw [hc, Nat.add_mul, Nat.one_mul, ite_eq_left hmem] at he
  by_cases htop : z ∈ through key j
  · have hu : through key j = univ :=
      eq_univ_of_forall fun i => mem_through.mpr ((hz i).trans (mem_through.mp htop))
    have hs : ∑ i ∈ through key j, w i = 2 * B := by rw [hu, hw]
    simp only [ite_eq_left htop] at he
    split at he <;> omega
  · rw [ite_eq_right htop, add_zero] at he
    split at he
    · rename_i hmj
      have hs : (∑ i ∈ through key m, w i) ≤ ∑ i ∈ through key j, w i :=
        sum_le_sum_of_subset fun _ hi => mem_through.mpr
          ((mem_through.mp hi).trans (mem_through.mp hmj))
      omega
    · omega

-- The three control jobs precede, separate, and follow the two parts of the partition.
private def endpoint (rev : Bool) : Fin 3 := if rev then 2 else 0

private def duration {n : ℕ} (w : Fin n → ℕ) (T B : ℕ) (rev : Bool) : Fin 3 ⊕ Fin n → ℕ
  | .inl j => if j = endpoint rev then 0 else T + B
  | .inr j => T - w j

private def weight {n : ℕ} (w : Fin n → ℕ) : Fin 3 ⊕ Fin n → ℕ
  | .inl _ => 0
  | .inr j => w j

private theorem duration_account {n : ℕ} {w : Fin n → ℕ} {T B : ℕ}
    (hlt : ∀ j, w j < T) (rev : Bool) (j : Fin 3 ⊕ Fin n) :
    duration w T B rev j + weight w j + (if j = Sum.inl (endpoint rev) then T else 0) =
      T + (if j = Sum.inl 1 then B else 0) +
        (if j = Sum.inl (endpoint (!rev)) then B else 0) := by
  cases j with
  | inl j => cases rev <;> fin_cases j <;> simp [duration, endpoint, weight]
  | inr j => simpa [duration, weight] using Nat.sub_add_cancel (hlt j).le

private theorem zero_duration {n : ℕ} {w : Fin n → ℕ} {T B : ℕ}
    (hT : 0 < T) (hlt : ∀ j, w j < T) (rev : Bool) (j : Fin 3 ⊕ Fin n)
    (h : duration w T B rev j = 0) : j = Sum.inl (endpoint rev) := by
  cases j with
  | inl j =>
    by_cases he : j = endpoint rev
    · simp [he]
    · simp [duration, he, Nat.ne_of_gt hT] at h
  | inr j => have := hlt j; simp only [duration] at h; omega

private theorem through_weight {n : ℕ} {w : Fin n → ℕ} {κ : Type} [LinearOrder κ]
    (key : Fin 3 ⊕ Fin n → κ) (j : Fin 3 ⊕ Fin n) :
    ∑ i ∈ through key j, weight w i = ∑ i : Fin n, if key (.inr i) ≤ key j then w i else 0 := by
  simp [through, sum_filter, Fintype.sum_sum_type, weight]

private theorem gadget_forward {n T B : ℕ} {w : Fin n → ℕ} (hlt : ∀ j, w j < T)
    (hw : ∑ j, w j = 2 * B) (S : Finset (Fin n)) (hS : ∑ j ∈ S, w j = B) :
    Schedulable (duration w T B false) (duration w T B true) T ((3 + n) * T) := by
  classical
  let k : Fin 3 ⊕ Fin n → ℕ
    | .inl j => ![0, n + 1, 2 * n + 2] j
    | .inr j => if j ∈ S then j.val + 1 else n + 2 + j.val
  have hfirst (j) : k (.inl 0) ≤ k j := by
    change 0 ≤ _
    exact Nat.zero_le _
  have hlast (j) : k j ≤ k (.inl 2) := by
    cases j with
    | inl j =>
      fin_cases j <;> simp [k]
      omega
    | inr j =>
      have := j.isLt
      change (if j ∈ S then _ else _) ≤ 2 * n + 2
      split <;> omega
  have hleft (j : Fin n) : k (.inr j) ≤ k (.inl 1) ↔ j ∈ S := by
    have := j.isLt
    by_cases hj : j ∈ S <;> simp [k, hj]
    omega
  have hright (j : Fin n) : k (.inl 1) ≤ k (.inr j) ↔ j ∉ S := by
    have := j.isLt
    by_cases hj : j ∈ S <;> simp [k, hj]
    omega
  have hk : Function.Injective k := by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        fin_cases i <;> fin_cases j <;> first | rfl | exfalso
        all_goals simp [k] at h
        all_goals omega
      | inr j =>
        exfalso
        have := j.isLt
        fin_cases i <;> simp [k] at h <;> split at h <;> omega
    | inr i =>
      have hi := i.isLt
      cases j with
      | inl j =>
        exfalso
        fin_cases j <;> simp [k] at h <;> split at h <;> omega
      | inr j =>
        have hj := j.isLt
        apply congrArg Sum.inr
        apply Fin.ext
        simp only [k] at h
        split at h <;> split at h <;> omega
  have total : ∑ j : Fin 3 ⊕ Fin n, weight w j = 2 * B := by
    simpa [Fintype.sum_sum_type, weight] using hw
  have h₁ : ∑ j ∈ through k (.inl 1), weight w j = B := by
    simp [through_weight, hleft, sum_ite_mem, hS]
  have h₂ : ∑ j ∈ through (κ := ℕᵒᵈ) k (.inl 1), weight w j = B := by
    refine (through_weight (κ := ℕᵒᵈ) (w := w) k (.inl 1)).trans ?_
    change (∑ j : Fin n, if k (.inl 1) ≤ k (.inr j) then w j else 0) = B
    simp only [hright, ← mem_compl, sum_ite_mem, univ_inter]
    have h := sum_add_sum_compl S w
    rw [hS, hw] at h
    omega
  have hs := scheduleOfOrder hk
    (prefixCapacity (key := k) (f := .inl 0) (z := .inl 2) hk hfirst hlast
      (duration_account (B := B) hlt false) h₁.ge total)
    (prefixCapacity (κ := ℕᵒᵈ) (key := k) (f := .inl 2) (z := .inl 0) hk hlast hfirst
      (duration_account (B := B) hlt true) h₂.ge total)
  simpa [Fintype.card_sum] using hs

private theorem gadget_backward {n T B : ℕ} {w : Fin n → ℕ} (hT : 0 < T)
    (hlt : ∀ j, w j < T) (hw : ∑ j, w j = 2 * B)
    (h : Schedulable (duration w T B false) (duration w T B true) T ((3 + n) * T)) :
    ∃ S : Finset (Fin n), ∑ j ∈ S, w j = B := by
  classical
  let K := Fintype.card (Fin 3 ⊕ Fin n) * T
  have hK : K = (3 + n) * T := by simp [K, Fintype.card_sum]
  rw [← hK] at h
  obtain ⟨s, r, u, hs, hr, hu, hchain⟩ := h
  have hfinish (j) : r j + T ≤ K := by have := hchain j; omega
  obtain ⟨hinj, hrank⟩ := robotRank hT hr hfinish
  obtain ⟨f, hf⟩ : ∃ j, r j = 0 := by
    by_contra! hn
    have h := capacity univ hr (l := 1) fun j _ => ⟨by have := hn j; omega, hfinish j⟩
    simp only [sum_const, card_univ, smul_eq_mul] at h
    have hpos : 0 < K := by rw [hK]; exact Nat.mul_pos (by omega) hT
    omega
  obtain ⟨z, hz⟩ : ∃ j, r j + T = K := by
    by_contra! hn
    have h := capacity univ hr (l := 0) (u := K - 1) fun j _ => by
      have := hfinish j
      have := hn j
      exact ⟨Nat.zero_le _, by omega⟩
    simp only [sum_const, card_univ, smul_eq_mul, Nat.sub_zero] at h
    have hpos : 0 < K := by rw [hK]; exact Nat.mul_pos (by omega) hT
    omega
  have hf' : f = Sum.inl 0 :=
    zero_duration (B := B) hT hlt false f (by have := (hchain f).1; omega)
  have hz' : z = Sum.inl 2 :=
    zero_duration (B := B) hT hlt true z (by have := hchain z; omega)
  subst f
  subst z
  let m : Fin 3 ⊕ Fin n := .inl 1
  have lower {κ : Type} [LinearOrder κ] (k : Fin 3 ⊕ Fin n → κ) (hk : Function.Injective k)
      (rev : Bool) (he : Sum.inl (endpoint rev) ∈ through k m)
      (hb : ∑ j ∈ through k m, duration w T B rev j ≤ (before k m).card * T) :
      B ≤ ∑ j ∈ through k m, weight w j := by
    have h := accounting (duration_account (B := B) hlt rev) (through k m)
    have hc : (through k m).card = (before k m).card + 1 := by
      rw [through_eq_insert hk, card_insert_of_notMem (by simp [mem_before])]
    have hm : m ∈ through k m := mem_through.mpr le_rfl
    change _ + _ + (if _ then T else 0) =
      _ + (if m ∈ _ then B else 0) + _ at h
    rw [ite_eq_left he, ite_eq_left hm, hc, Nat.add_mul, Nat.one_mul] at h
    omega
  have hL := lower r hinj false (mem_through.mpr (by change r (.inl 0) ≤ r m; omega)) (by
    have h := capacity (through r m) hs (l := 0) (u := r m) fun j hj => by
      have := (hchain j).1
      have := mem_through.mp hj
      exact ⟨Nat.zero_le _, by omega⟩
    simpa [(hrank m).1] using h)
  have hR := lower (κ := ℕᵒᵈ) r hinj true
    (mem_through.mpr (by change r m ≤ r (.inl 2); have := hfinish m; omega)) (by
    have h := capacity (through (κ := ℕᵒᵈ) r m) hu (l := r m + T) (u := K) fun j hj => by
      have hle : r m ≤ r j := (mem_through (κ := ℕᵒᵈ)).mp hj
      have := hchain j
      exact ⟨by omega, by omega⟩
    have he := (hrank m).2
    have hq : K - (r m + T) = (before (κ := ℕᵒᵈ) r m).card * T := by omega
    rwa [hq] at h)
  let S : Finset (Fin n) := univ.filter (fun j => r (.inr j) ≤ r m)
  have hout (j : Fin n) : r m ≤ r (.inr j) ↔ j ∉ S := by
    have ht : r (.inr j) ≠ r m := hinj.ne (by simp [m])
    simp [S]
    omega
  rw [through_weight] at hL
  have hR' : B ≤ ∑ j : Fin n, (if r m ≤ r (.inr j) then w j else 0) :=
    hR.trans_eq (through_weight (κ := ℕᵒᵈ) (w := w) r m)
  simp only [hout] at hR'
  have hsumL : (∑ j ∈ S, w j) = ∑ j : Fin n, (if r (.inr j) ≤ r m then w j else 0) :=
    sum_filter ..
  have hsumR : (∑ j ∈ Sᶜ, w j) = ∑ j : Fin n, (if j ∉ S then w j else 0) := by
    simp only [← mem_compl, sum_ite_mem, univ_inter]
  rw [← hsumL] at hL
  rw [← hsumR] at hR'
  have he := sum_add_sum_compl S w
  rw [hw] at he
  exact ⟨S, by omega⟩

private def rows (xs : List ℕ) (T B : ℕ) : List (ℕ × ℕ) :=
  [(0, T + B), (T + B, T + B), (T + B, 0)] ++ xs.map (fun x => (T - x, T - x))

private theorem rows_ofFn (xs : List ℕ) (T B : ℕ) :
    rows xs T B = List.ofFn (n := 3 + xs.length) (fun j =>
      let i := finSumFinEquiv.symm j
      (duration xs.get T B false i, duration xs.get T B true i)) := by
  rw [List.ofFn_add]
  simp only [rows, ← finSumFinEquiv_apply_right,
    Equiv.symm_apply_apply, duration]
  congr 1
  simpa only [List.ofFn_get, Function.comp_def] using
    (List.map_ofFn (f := xs.get) (g := fun x => (T - x, T - x)))

private theorem flowShop_ofFn {n : ℕ} (a b : Fin n → ℕ) (T K : ℕ) :
    RobotFlowShopConstantTransportFeasible (List.ofFn (fun j => (a j, b j)), T, K) ↔
      Schedulable a b T K := by
  let I := toFlowShop (List.ofFn (fun j => (a j, b j)), T, K)
  have hn : I.2.1.length = n := by simp [I, toFlowShop]
  let e : Fin I.2.1.length ≃ Fin n := finCongr hn
  have lengths (j : Fin I.2.1.length) (p : Fin 3) :
      FlowShopScheduling.len I p j = (![a (e j), T, b (e j)] : Fin 3 → ℕ) p := by
    unfold FlowShopScheduling.len
    rw [List.getD_eq_getElem _ _ j.isLt]
    simp only [I, toFlowShop, List.getElem_map, List.getElem_ofFn]
    fin_cases p <;> rfl
  change (∃ σ : Fin 3 → Fin I.2.1.length → ℕ,
    (∀ p j, σ p j + FlowShopScheduling.len I p j ≤ K) ∧
    (∀ p j k, j ≠ k → σ p j + FlowShopScheduling.len I p j ≤ σ p k ∨
      σ p k + FlowShopScheduling.len I p k ≤ σ p j) ∧
    ∀ (p : Fin 3) (hp : p.val + 1 < 3) j,
      σ p j + FlowShopScheduling.len I p j ≤ σ ⟨p.val + 1, hp⟩ j) ↔ _
  simp only [lengths]
  constructor
  · rintro ⟨σ, hD, hseparate, hroute⟩
    refine ⟨fun j => σ 0 (e.symm j), fun j => σ 1 (e.symm j),
      fun j => σ 2 (e.symm j), ?_, ?_, ?_, ?_⟩
    · intro j k h
      simpa using hseparate 0 _ _ (e.symm.injective.ne h)
    · intro j k h
      simpa using hseparate 1 _ _ (e.symm.injective.ne h)
    · intro j k h
      simpa using hseparate 2 _ _ (e.symm.injective.ne h)
    · intro j
      exact ⟨by simpa using hroute 0 (by decide) (e.symm j),
        by simpa using hroute 1 (by decide) (e.symm j),
        by simpa using hD 2 (e.symm j)⟩
  · rintro ⟨s, r, u, hs, hr, hu, hchain⟩
    let σ : Fin 3 → Fin I.2.1.length → ℕ := fun p j => ![s (e j), r (e j), u (e j)] p
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro p j
      have h := hchain (e j)
      fin_cases p <;> simp [σ] <;> omega
    · intro p j k h
      have hne := e.injective.ne h
      fin_cases p
      · simpa [σ] using hs hne
      · simpa [σ] using hr hne
      · simpa [σ] using hu hne
    · intro p hp j
      fin_cases p
      · simpa [σ] using (hchain (e j)).1
      · simpa [σ] using (hchain (e j)).2.1
      · exact (by decide : ¬ (2 + 1 < 3)) hp |>.elim

private theorem schedulable_equiv {J J' : Type} (e : J ≃ J') (a b : J' → ℕ) (T K : ℕ) :
    Schedulable (a ∘ e) (b ∘ e) T K ↔ Schedulable a b T K := by
  constructor
  · rintro ⟨s, r, u, hs, hr, hu, hh⟩
    exact ⟨s ∘ e.symm, r ∘ e.symm, u ∘ e.symm,
      fun ⦃i j⦄ h => by simpa using hs (e.symm.injective.ne h),
      fun ⦃i j⦄ h => hr (e.symm.injective.ne h),
      fun ⦃i j⦄ h => by simpa using hu (e.symm.injective.ne h),
      fun j => by simpa using hh (e.symm j)⟩
  · rintro ⟨s, r, u, hs, hr, hu, hh⟩
    exact ⟨s ∘ e, r ∘ e, u ∘ e,
      fun ⦃i j⦄ h => hs (e.injective.ne h), fun ⦃i j⦄ h => hr (e.injective.ne h),
      fun ⦃i j⦄ h => hu (e.injective.ne h), fun j => hh (e j)⟩

private def instanceOf (xs : List ℕ) (B : ℕ) : RobotFlowShopConstantTransportInstance :=
  let T := xs.sum + 1
  (rows xs T B, T, (3 + xs.length) * T)

private theorem instance_iff (xs : List ℕ) (B : ℕ) (hxs : xs.sum = 2 * B) :
    RobotFlowShopConstantTransportFeasible (instanceOf xs B) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = B := by
  let T := xs.sum + 1
  have hsum : ∑ j, xs.get j = 2 * B := (Fin.sum_univ_getElem xs).trans hxs
  have hlt (j : Fin xs.length) : xs.get j < T :=
    Nat.lt_succ_of_le (by simpa using List.sum_getElem_le_sum xs {j})
  have hs := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange xs.length) xs.get B
  simp only [← List.ofFn_eq_map, List.ofFn_get, List.mem_finRange, implies_true, true_and] at hs
  rw [hs]
  change RobotFlowShopConstantTransportFeasible (rows xs T B, T, (3 + xs.length) * T) ↔ _
  rw [rows_ofFn, flowShop_ofFn]
  change Schedulable (duration xs.get T B false ∘ finSumFinEquiv.symm)
    (duration xs.get T B true ∘ finSumFinEquiv.symm) _ _ ↔ _
  rw [schedulable_equiv]
  exact ⟨gadget_backward (Nat.succ_pos _) hlt hsum,
    fun ⟨S, hS⟩ => gadget_forward hlt hsum S hS⟩

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize)

private theorem sumParts {s : Bits} {xs : List ℕ} (h : bitDecode s = some xs) :
    Partition.reduceToSubsetSum s =
      delimit (encodeNat xs.sum) ++ bitEncode (xs.map (· * 2)) := by
  rw [Partition.reduceToSubsetSum, h]
  simp only [encodeSS, bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat]

private theorem partitionSum (xs : List ℕ) :
    firstFrame (Partition.reduceToSubsetSum (bitEncode xs)) = encodeNat xs.sum := by
  rw [sumParts (bitDecode_bitEncode xs), firstFrame_delimit]

private def sameRow (x : Bits) : Bits := delimit (delimit x ++ x)

private theorem polySameRow {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => sameRow (f s) := (polyPack hf hf).comp polyDelimit

private def workspace (seen todo out pad : Bits) : Bits :=
  delimit seen ++ (delimit todo ++ (delimit out ++ pad))

private def workField : ℕ → Bits → Bits
  | 0, s => firstFrame s
  | n + 1, s => workField n (afterFrame s)

private theorem polyWorkField (n : ℕ) : IsPolyTime (workField n) := by
  induction n with
  | zero => exact polyFirstFrame
  | succ n ih => exact polyAfterFrame.comp ih

-- Each pass emits one ordinary job. Summing the other weights and one gives its
-- processing time on both machines. Padding keeps the state length fixed during iteration.
private def ordinaryRow (seen remaining : Bits) : Bits :=
  sameRow (firstFrame (Partition.reduceToSubsetSum (delimit (encodeNat 1) ++ (seen ++ remaining))))

private def complementStep (s : Bits) : Bits :=
  if (workField 1 s).isEmpty then s else
    let rest := workField 1 s
    let tail := afterFrame rest
    let seen := firstFrame s
    (workspace (seen ++ delimit (firstFrame rest)) tail
      (workField 2 s ++ ordinaryRow seen tail) s).take s.length

private theorem polyTakeLength {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => (f s).take s.length := by
  have hp := (polyPair (polySize Polynomial.X) hf).comp ZipXor.isPolyTime_zipWith_xor
  have he (xs : Bits) (n : ℕ) : List.zipWith xor (List.replicate n false) xs = xs.take n := by
    induction xs generalizing n with
    | nil => simp
    | cons b xs ih => cases n <;> simp [List.replicate_succ, ih]
  simpa only [Function.comp_def, Polynomial.eval_X, he] using hp

private theorem run_complements (seen todo : List ℕ) (out pad : Bits) (k : ℕ)
    (hk : todo.length ≤ k) (hp : todo.length * (12 * (bitEncode (seen ++ todo)).length + 42) ≤
      pad.length) :
    let T := (seen ++ todo).sum + 1
    workField 2 (complementStep^[k] (workspace (bitEncode seen) (bitEncode todo) out pad)) =
      out ++ bitEncode (todo.map (fun a => (T - a, T - a))) := by
  induction todo generalizing seen out pad k with
  | nil =>
    have he : complementStep (workspace (bitEncode seen) [] out pad) =
        workspace (bitEncode seen) [] out pad := by simp [complementStep, workField, workspace]
    change workField 2 (complementStep^[k] (workspace (bitEncode seen) [] out pad)) = out ++ []
    rw [Function.iterate_fixed he, List.append_nil]
    simp [workField, workspace]
  | cons a todo ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      dsimp only
      let T := (seen ++ a :: todo).sum + 1
      let s := workspace (bitEncode seen) (bitEncode (a :: todo)) out pad
      let out' := out ++ sameRow (encodeNat (T - a))
      let pre := workspace (bitEncode (seen ++ [a])) (bitEncode todo) out' []
      have hsum : (1 :: (seen ++ todo)).sum = T - a := by
        simp only [T, List.sum_append, List.sum_cons]
        omega
      have hw : (encodeNat (T - a)).length ≤ (bitEncode (seen ++ a :: todo)).length + 3 := by
        rw [← hsum]
        have h := Partition.sum_encoding_length_le (1 :: (seen ++ todo))
        rw [bitEncode_cons, List.length_append, length_delimit] at h
        have hlen : (bitEncode (1 : ℕ)).length = 1 := by decide
        rw [hlen] at h
        simp only [bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_cons,
          List.length_append] at h ⊢
        omega
      have hlen : (bitEncode (seen ++ [a])).length + (bitEncode todo).length =
          (bitEncode seen).length + (bitEncode (a :: todo)).length := by
        simp [bitEncode_eq_flatMap, Nat.add_assoc]
      have room : pre.length + todo.length * (12 * (bitEncode (seen ++ a :: todo)).length + 42)
          ≤ s.length := by
        rw [List.length_cons, Nat.succ_mul] at hp
        simp only [pre, s, out', workspace, sameRow, List.length_append, length_delimit,
          List.length_nil]
        omega
      have hstep : complementStep s = workspace (bitEncode (seen ++ [a])) (bitEncode todo) out'
          (s.take (s.length - pre.length)) := by
        have hex : (bitEncode (a :: todo)).isEmpty = false := by
          rw [bitEncode_cons]
          cases bitEncode a <;> rfl
        have hhead : firstFrame (bitEncode (a :: todo)) = encodeNat a := by
          rw [bitEncode_cons]
          exact firstFrame_delimit _ _
        have htail : afterFrame (bitEncode (a :: todo)) = bitEncode todo := by
          rw [bitEncode_cons, afterFrame_delimit]
        have hother : delimit (encodeNat 1) ++ (bitEncode seen ++ bitEncode todo) =
            bitEncode (1 :: (seen ++ todo)) := by
          simp [bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat]
        have hmove : bitEncode seen ++ delimit (encodeNat a) = bitEncode (seen ++ [a]) := by
          simp [bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat]
        have hs : complementStep s = (pre ++ s).take s.length := by
          simp [complementStep, s, workField, workspace, hex, hhead, htail,
            ordinaryRow, hother, partitionSum, hsum, hmove, pre, out', List.append_assoc]
        rw [hs, List.take_append, List.take_of_length_le (by omega : pre.length ≤ s.length)]
        simp [pre, workspace, List.append_assoc]
      rw [Function.iterate_succ_apply]
      change workField 2 (complementStep^[k] (complementStep s)) = _
      rw [hstep, ih _ out' _ k (by simpa using hk)]
      · have he : seen ++ [a] ++ todo = seen ++ a :: todo := by simp [List.append_assoc]
        rw [he, List.map_cons, bitEncode_cons]
        change out' ++ _ = out ++ (sameRow (encodeNat (T - a)) ++ _)
        simp [out', List.append_assoc]
      · rw [List.length_take]
        simp only [List.append_assoc, List.singleton_append]
        omega

private noncomputable def padding : Polynomial ℕ :=
  Polynomial.X * (Polynomial.C 12 * Polynomial.X + Polynomial.C 42)

private noncomputable def initialWork (xs : Bits) : Bits :=
  workspace [] xs [] (List.replicate (padding.eval xs.length) false)

private noncomputable def complementRows (xs : Bits) : Bits :=
  workField 2 (complementStep^[(bitEncode (initialWork xs)).length + 1] (initialWork xs))

private theorem polyComplementRows : IsPolyTime complementRows := by
  have self : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have step : IsPolyTime complementStep := by
    have todo := polyWorkField 1
    have remaining := todo.comp polyAfterFrame
    have seen := polyAppend polyFirstFrame ((todo.comp polyFirstFrame).comp polyDelimit)
    have otherWeights := polyAppend (polyConst (delimit (encodeNat 1)))
      (polyAppend polyFirstFrame remaining)
    have time := (otherWeights.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
      polyFirstFrame
    have output := polyAppend (polyWorkField 2) (polySameRow time)
    exact polyIte (todo.comp polyIsEmpty) self
      (polyTakeLength (polyPack seen (polyPack remaining (polyPack output self))))
  have hinit := polyPack (polyConst []) (polyPack self (polyPack (polyConst []) (polySize padding)))
  have hloop := step.iterate 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [complementStep]
    split
    · omega
    · rw [List.length_take]
      omega
  exact (hinit.comp hloop).comp (polyWorkField 2)

private theorem complementRows_encode (xs : List ℕ) :
    complementRows (bitEncode xs) =
      bitEncode (xs.map (fun a => (xs.sum + 1 - a, xs.sum + 1 - a))) := by
  have hn : xs.length ≤ (bitEncode xs).length := by
    change xs.length ≤ ((xs.map encodeNat).map delimit).flatten.length
    simpa only [List.length_map] using length_le_length_flatten_delimit (xs.map encodeNat)
  let pad := List.replicate (padding.eval (bitEncode xs).length) false
  let initial := workspace (bitEncode ([] : List ℕ)) (bitEncode xs) [] pad
  change workField 2 (complementStep^[(bitEncode initial).length + 1] initial) = _
  apply (run_complements [] xs [] pad ((bitEncode initial).length + 1) ?_ ?_).trans
  · simp
  · rw [length_bitEncode_bits]
    simp only [initial, workspace, List.length_append, length_delimit, List.length_nil]
    omega
  · simp only [pad, List.nil_append, List.length_replicate, padding, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact Nat.mul_le_mul_right _ hn

-- Marking each weight with a unit frame lets the same sum machine count the ordinary jobs.
private def countFrames (s : Bits) : Bits :=
  firstFrame (Partition.reduceToSubsetSum (marks (delimit (encodeNat 1)) s))

private theorem countFrames_encode (xs : List ℕ) :
    countFrames (bitEncode xs) = encodeNat xs.length := by
  have hm : marks (delimit (encodeNat 1)) (bitEncode xs) =
      bitEncode (List.replicate xs.length (1 : ℕ)) := by
    change marks _ (((xs.map encodeNat).map delimit).flatten) =
      (((List.replicate xs.length (1 : ℕ)).map encodeNat).map delimit).flatten
    rw [marks_frames]
    simp
  rw [countFrames, hm, partitionSum]
  simp

private def controlJobs (h : Bits) : Bits :=
  delimit (delimit [] ++ h) ++ sameRow h ++ delimit (delimit h)

private theorem controlJobs_poly {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => controlJobs (f x)) :=
  polyAppend (polyAppend ((polyPack (polyConst []) hf).comp polyDelimit) (polySameRow hf))
    ((hf.comp polyDelimit).comp polyDelimit)

private theorem encodeJobRows (xs : List ℕ) (B : ℕ) :
    bitEncode (rows xs (xs.sum + 1) B) =
      controlJobs (encodeNat (xs.sum + 1 + B)) ++ complementRows (bitEncode xs) := by
  rw [complementRows_encode]
  simp only [rows, List.cons_append, List.nil_append, bitEncode_cons]
  change delimit (delimit [] ++ _) ++ (delimit (delimit _ ++ _) ++
    (delimit (delimit _ ++ []) ++ _)) = _
  simp [controlJobs, sameRow, List.append_assoc]

-- Compute the doubled weights and the partition target once. On every decodable input
-- the resulting map writes the three control jobs, the ordinary jobs, and the time bounds.
private theorem encoder_exists :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ (s : Bits) (xs : List ℕ), bitDecode s = some xs →
      f s = bitEncode (instanceOf (xs.map (· * 2)) xs.sum) := by
  have splitInput := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  have total := splitInput.comp polyFirstFrame
  have weights := splitInput.comp polyAfterFrame
  have count : IsPolyTime countFrames :=
    (polyBlocks [] (fun _ => []) (fun _ => delimit (encodeNat 1))).comp total
  have transport := polyEncodeAdd (weights.comp total) (polyConst (encodeNat 1))
  have numJobs := polyEncodeAdd (weights.comp count) (polyConst (encodeNat 3))
  refine ⟨_, polyPack
    (polyAppend (controlJobs_poly (polyEncodeAdd transport total))
      (weights.comp polyComplementRows))
    (polyPack transport (polyEncodeMul numJobs transport)), ?_⟩
  intro s xs hs
  simp only [Function.comp_def, sumParts hs, firstFrame_delimit, afterFrame_delimit, partitionSum,
    countFrames_encode, decode_encodeNat, instanceOf]
  let ws := xs.map (· * 2)
  change _ = delimit (bitEncode (rows ws (ws.sum + 1) xs.sum)) ++
    (delimit (encodeNat (ws.sum + 1)) ++ encodeNat ((3 + ws.length) * (ws.sum + 1)))
  rw [encodeJobRows, Nat.add_comm 3 ws.length]

/-- **SAT reduces to F2;R1|t_j=T|C_max.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Hurink and Knust (2001), Theorem 1; Kise (1991). -/
public theorem satDec_polyManyOneRed_robotFlowShopConstantTransport :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopConstantTransportDec
    := by
  have h := Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨encode, he, hencode⟩ := encoder_exists
  refine h.trans ⟨_, polyIte polyUndelimitBlocksIsSome he (polyConst []), ?_⟩
  intro s
  have hv : (undelimitBlocks s).isSome = (bitDecode (α := List ℕ) s).isSome := by
    rw [decode_list_nat, Option.isSome_map]
  simp only [hv, Partition.partitionDec]
  cases hs : bitDecode (α := List ℕ) s with
  | none => rfl
  | some xs =>
    have hsum : (xs.map (· * 2)).sum = 2 * xs.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right xs id 2
    classical
    rw [Bool.eq_iff_iff]
    simp only [Option.isSome_some, ↓reduceIte, hencode _ _ hs, robotFlowShopConstantTransportDec,
      bitDecode_bitEncode, decide_eq_true_eq, WellFormed, true_and, instance_iff _ _ hsum,
      Partition.feasible_iff_doubled_sublist]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport
