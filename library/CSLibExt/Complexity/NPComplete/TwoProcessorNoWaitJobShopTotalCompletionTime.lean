/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTimeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionHardness
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to two-processor no-wait job-shop total completion time

We reduce through SUBSET-SUM and PARTITION. A single job visits processor one three
times for one unit each. Its two intervening tasks on processor two leave equal windows
on processor one. The other jobs have one task each on processor one. We double the
weights, pad with zeros and add a common offset larger than the total slack in the
completion bound. Starting the first job late enough to run an item before it, or
finishing an item after its last visit, would exhaust that slack. Thus the items fill
both windows exactly.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime

open Finset
open JobShopScheduling (JobShopSchedulingInstance Task taskProcessor taskLength)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp

private abbrev Job := List (ℕ × ℕ)

private def gate (H : ℕ) : Job := [(1, 1), (H, 2), (1, 1), (H, 2), (1, 1)]

private def item (w : ℕ) : Job := [(w, 1)]

-- A row gives start times at natural indices, so it can be reused across equal job lists.
private def Row (a : Job) (s : ℕ → ℕ) (c : ℕ) : Prop :=
  (∀ k l : Fin a.length, l.val = k.val + 1 → s l = s k + (a.get k).1) ∧
  ∀ k : Fin a.length, k.val + 1 = a.length → c = s k + (a.get k).1

private def Compatible (same : Prop) (a b : Job) (s t : ℕ → ℕ) : Prop :=
  ∀ (k : Fin a.length) (l : Fin b.length), (a.get k).2 = (b.get l).2 →
    (same ∧ k.val = l.val) ∨
    (s k < t l ∧ s k + (a.get k).1 ≤ t l) ∨
    (t l < s k ∧ t l + (b.get l).1 ≤ s k)

private lemma Compatible.swap {p : Prop} {a b : Job} {s t : ℕ → ℕ}
    (h : Compatible p a b s t) : Compatible p b a t s := by
  intro i j e
  rcases h j i e.symm with ⟨hp, he⟩ | h₁ | h₂
  · exact .inl ⟨hp, he.symm⟩
  · exact .inr (.inr h₁)
  · exact .inr (.inl h₂)

private lemma rows_iff (i : JobShopSchedulingInstance) :
    TwoProcessorNoWaitJobShopTotalCompletionTimeFeasible i ↔
      ∃ (s : Fin i.2.1.length → ℕ → ℕ) (c : Fin i.2.1.length → ℕ),
        (∀ j, Row (i.2.1.get j) (s j) (c j)) ∧
        (∀ j j', Compatible (j = j') (i.2.1.get j) (i.2.1.get j') (s j) (s j')) ∧
        ∑ j, c j ≤ i.2.2 := by
  constructor
  · rintro ⟨σ, hi, ho, -, he, c, hc, ht⟩
    let s (j : Fin i.2.1.length) (k : ℕ) :=
      if h : k < (i.2.1.get j).length then σ ⟨j, ⟨k, h⟩⟩ else 0
    have hs (j) (k : Fin (i.2.1.get j).length) : s j k = σ ⟨j, k⟩ := dite_eq_left k.isLt
    refine ⟨s, c, fun j => ⟨fun k l h => ?_, fun k h => ?_⟩, ?_, ht⟩
    · rw [hs, hs, he j k l h]
      rfl
    · rw [hs, hc j k h]
      rfl
    · intro j j' k l ep
      rw [hs, hs]
      rcases lt_trichotomy (σ ⟨j, k⟩) (σ ⟨j', l⟩) with h | h | h
      · exact .inr (.inl ⟨h, ho _ _ (Eq.symm ep) h⟩)
      · have e := hi ⟨j, k⟩ ⟨j', l⟩ ep h
        exact .inl ⟨congrArg Sigma.fst e, congrArg (fun t : Task i => t.2.val) e⟩
      · exact .inr (.inr ⟨h, ho _ _ ep h⟩)
  · rintro ⟨s, c, hr, hp, ht⟩
    refine ⟨fun t => s t.1 t.2, ?_, ?_, fun j k l h => ((hr j).1 k l h).ge,
      fun j => (hr j).1, c, fun j => (hr j).2, ht⟩
    · rintro ⟨j, k⟩ ⟨j', l⟩ ep e
      change s j k = s j' l at e
      rcases hp j j' k l ep with ⟨rfl, h⟩ | h | h
      · rw [Fin.ext h]
      · exact (h.1.ne e).elim
      · exact (h.1.ne e.symm).elim
    · rintro ⟨j, k⟩ ⟨j', l⟩ ep h
      change s j' l < s j k at h
      rcases hp j j' k l ep with ⟨rfl, e⟩ | hab | hba
      · rw [e] at h
        exact (lt_irrefl _ h).elim
      · exact (not_lt_of_ge hab.1.le h).elim
      · exact hba.2

private def Window (H b s w : ℕ) : Prop :=
  s + w ≤ b ∨ (b + 1 ≤ s ∧ s + w ≤ b + H + 1) ∨
    (b + H + 2 ≤ s ∧ s + w ≤ b + 2 * H + 2) ∨ b + 2 * H + 3 ≤ s

private lemma visits {H c : ℕ} {s : ℕ → ℕ} (h : Row (gate H) s c) :
    s 2 = s 0 + H + 1 ∧ s 4 = s 0 + 2 * H + 2 ∧ c = s 0 + 2 * H + 3 := by
  have h₁ : s 1 = s 0 + 1 := h.1 ⟨0, by simp [gate]⟩ ⟨1, by simp [gate]⟩ rfl
  have h₂ : s 2 = s 1 + H := h.1 ⟨1, by simp [gate]⟩ ⟨2, by simp [gate]⟩ rfl
  have h₃ : s 3 = s 2 + 1 := h.1 ⟨2, by simp [gate]⟩ ⟨3, by simp [gate]⟩ rfl
  have h₄ : s 4 = s 3 + H := h.1 ⟨3, by simp [gate]⟩ ⟨4, by simp [gate]⟩ rfl
  have h₅ : c = s 4 + 1 := h.2 ⟨4, by simp [gate]⟩ rfl
  omega

private def times (H : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => H + 1
  | 3 => H + 2
  | _ => 2 * H + 2

private lemma gate_valid (H : ℕ) :
    Row (gate H) (times H) (2 * H + 3) ∧
      Compatible True (gate H) (gate H) (times H) (times H) := by
  unfold Row Compatible gate
  simp only [List.length_cons, List.length_nil]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [times] <;> omega
  · intro i
    fin_cases i <;> simp [times]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [times] <;> omega

private lemma window_iff {H w c : ℕ} {s t : ℕ → ℕ} {p : Prop}
    (hw : 0 < w) (hr : Row (gate H) s c) (hp : ¬p) :
    Compatible p (gate H) (item w) s t ↔ Window H (s 0) (t 0) w := by
  obtain ⟨h₂, h₄, -⟩ := visits hr
  unfold Compatible gate item
  simp [Fin.forall_fin_succ, hp, Window]
  omega

private def Separate {m : ℕ} (w s : Fin m → ℕ) (A : Finset (Fin m)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → s i + w i ≤ s j ∨ s j + w j ≤ s i

private def Packing {m : ℕ} (w : Fin m → ℕ) (H K : ℕ) : Prop :=
  ∃ (b : ℕ) (s : Fin m → ℕ), Separate w s univ ∧
    (∀ i, Window H b (s i) (w i)) ∧ b + 2 * H + 3 + ∑ i, (s i + w i) ≤ K

private lemma singles {a b : ℕ} {p : Prop} {s t : ℕ → ℕ} (ha : 0 < a) (hb : 0 < b) :
    Compatible p (item a) (item b) s t ↔
      (¬p → s 0 + a ≤ t 0 ∨ t 0 + b ≤ s 0) := by
  simp [Compatible, item]
  by_cases h : p <;> simp [h]
  omega

private lemma packing_iff (jobs : List Job) (w : Fin jobs.length → ℕ)
    (hw : ∀ i, 0 < w i) (hj : ∀ i, jobs.get i = item (w i)) (H K : ℕ) :
    TwoProcessorNoWaitJobShopTotalCompletionTimeFeasible (2, gate H :: jobs, K) ↔
      Packing w H K := by
  rw [rows_iff]
  let a : Fin (jobs.length + 1) → Job := (gate H :: jobs).get
  have haz : a 0 = gate H := rfl
  have has (i : Fin jobs.length) : a i.succ = item (w i) := hj i
  change (∃ (s : Fin (jobs.length + 1) → ℕ → ℕ) (c : Fin (jobs.length + 1) → ℕ),
    (∀ j, Row (a j) (s j) (c j)) ∧
    (∀ j j', Compatible (j = j') (a j) (a j') (s j) (s j')) ∧ ∑ j, c j ≤ K) ↔ _
  constructor
  · rintro ⟨s, c, hr, hp, ht⟩
    have hz := hr 0
    rw [haz] at hz
    refine ⟨s 0 0, fun i => s i.succ 0, ?_, ?_, ?_⟩
    · intro i _ j _ h
      have e := hp i.succ j.succ
      rw [has, has, singles (hw i) (hw j)] at e
      exact e (fun he => h (Fin.succ_injective _ he))
    · intro i
      have e := hp 0 i.succ
      rw [haz, has] at e
      exact (window_iff (hw i) hz (Fin.succ_ne_zero i).symm).mp e
    · have hc (i : Fin jobs.length) : c i.succ = s i.succ 0 + w i := by
        have r := hr i.succ
        rw [has] at r
        exact r.2 ⟨0, by simp [item]⟩ rfl
      rw [Fin.sum_univ_succ, (visits hz).2.2] at ht
      simpa only [hc] using ht
  · rintro ⟨b, s, hs, hwin, ht⟩
    let u := fun k => b + times H k
    have hu : Row (gate H) u (b + 2 * H + 3) := by
      obtain ⟨he, hc⟩ := (gate_valid H).1
      refine ⟨fun k l h => ?_, fun k h => ?_⟩
      · simp only [u, he k l h, add_assoc]
      · have := hc k h
        unfold u
        omega
    have huu : Compatible True (gate H) (gate H) u u := by
      intro k l h
      have := (gate_valid H).2 k l h
      simpa only [u, add_assoc, Nat.add_lt_add_iff_left, Nat.add_le_add_iff_left] using this
    refine ⟨Fin.cons u (fun i _ => s i),
      Fin.cons (b + 2 * H + 3) (fun i => s i + w i), ?_, ?_, ?_⟩
    · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, haz, has]
      exact ⟨hu, fun i => by simp [Row, item]⟩
    · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, haz, has,
        Fin.succ_inj, Fin.succ_ne_zero, eq_self]
      have hwc (i : Fin jobs.length) :
          Compatible False (gate H) (item (w i)) u (fun _ => s i) :=
        (window_iff (hw i) hu id).mpr (by simpa [u, times] using hwin i)
      refine ⟨⟨huu, fun i => ?_⟩, fun i => ⟨?_, fun j => ?_⟩⟩
      · simpa [(Fin.succ_ne_zero i).symm] using hwc i
      · simpa using (hwc i).swap
      · exact (singles (hw i) (hw j)).mpr (hs i (mem_univ _) j (mem_univ _))
    · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using ht

/-! ## Completion costs and window capacities -/

section
variable {m : ℕ} {w s : Fin m → ℕ} {B : ℕ}

private lemma lower (A : Finset (Fin m)) (hw : ∀ i, B ≤ w i) (hb : 0 < B)
    (hs : Separate w s A) :
    A.card * (A.card + 1) * B ≤ 2 * ∑ i ∈ A, (s i + w i) ∧
    ∀ l r, (∀ i ∈ A, l ≤ s i ∧ s i + w i ≤ r) → l ≤ r → l + ∑ i ∈ A, w i ≤ r := by
  induction A using Finset.induction_on_max_value s with
  | empty => simp
  | insert i A hi hmax ih =>
    obtain ⟨cost, span⟩ := ih fun j hj k hk =>
      hs j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    have ends (j) (hj : j ∈ A) : s j + w j ≤ s i := by
      have e := hs j (mem_insert_of_mem hj) i (mem_insert_self ..) (by rintro rfl; contradiction)
      have := hmax j hj
      have := hw i
      omega
    have le : A.card * B ≤ ∑ j ∈ A, w j := by
      simpa using sum_le_sum (s := A) (fun j _ => hw j)
    rw [card_insert_of_notMem hi, sum_insert hi, sum_insert hi]
    constructor
    · have h := span 0 (s i) (fun j hj => ⟨Nat.zero_le _, ends j hj⟩) (Nat.zero_le _)
      nlinarith [hw i]
    · intro l r h _
      obtain ⟨hl, hr⟩ := h i (mem_insert_self ..)
      have := span l (s i) (fun j hj => ⟨(h j (mem_insert_of_mem hj)).1, ends j hj⟩) hl
      omega

private def budget (n B S : ℕ) : ℕ :=
  2 * (n * B + S) + 3 + n * (2 * n + 1) * B + 2 * n * (2 * S + 2)

private lemma recover {n S : ℕ} (hm : m = 2 * n) (hw : ∀ i, B ≤ w i)
    (ht : ∑ i, w i = 2 * (n * B + S)) (hb : 2 * n * (2 * S + 2) < B)
    (hp : Packing w (n * B + S) (budget n B S)) :
    ∃ A : Finset (Fin m), ∑ i ∈ A, w i = n * B + S := by
  obtain ⟨b, s, hs, hwin, hc⟩ := hp
  unfold budget at hc
  have hpos : 0 < B := by omega
  obtain ⟨hcost, -⟩ := lower univ hw hpos hs
  subst m
  rw [card_univ, Fintype.card_fin] at hcost
  have hstart : b < B := by nlinarith
  let H := n * B + S
  have inside (i) : (b + 1 ≤ s i ∧ s i + w i ≤ b + H + 1) ∨
      (b + H + 2 ≤ s i ∧ s i + w i ≤ b + 2 * H + 2) := by
    have hw' := hw i
    have hrest := (lower (univ.erase i) hw hpos (s := s)
      (fun j _ k _ => hs j (mem_univ _) k (mem_univ _))).1
    have he := card_erase_add_one (mem_univ i)
    rw [card_univ, Fintype.card_fin] at he
    rw [← add_sum_erase _ _ (mem_univ i)] at hc
    rw [he] at hrest
    have hc' : (univ.erase i).card * (2 * n) * B + 2 * n * B = 2 * n * (2 * n) * B := by
      calc
        _ = ((univ.erase i).card + 1) * (2 * n) * B := by ring
        _ = _ := by rw [he]
    have hv := hwin i
    unfold Window at hv
    unfold H
    have hlast : s i < b + 2 * (n * B + S) + 3 := by nlinarith
    omega
  let A := univ.filter fun i => s i + w i ≤ b + H + 1
  have cap (D : Finset (Fin (2 * n))) (l : ℕ)
      (hd : ∀ i ∈ D, l ≤ s i ∧ s i + w i ≤ l + H) : ∑ i ∈ D, w i ≤ H :=
    Nat.le_of_add_le_add_left ((lower D hw hpos (s := s)
      (fun j _ k _ => hs j (mem_univ _) k (mem_univ _))).2 l (l + H) hd (by omega))
  have ha := cap A (b + 1) fun i hi => by
    have := (mem_filter.mp hi).2
    have := inside i
    omega
  have hd := cap Aᶜ (b + H + 2) fun i hi => by
    simp [A] at hi
    have := inside i
    omega
  have hall : ∑ i ∈ A, w i + ∑ i ∈ Aᶜ, w i = 2 * H := (sum_add_sum_compl A w).trans ht
  exact ⟨A, show ∑ i ∈ A, w i = H by omega⟩

-- Pack any batch serially, charging its total excess over the offset at each completion.
private lemma batch (A : Finset (Fin m)) (l S : ℕ) (hw : ∀ i, B ≤ w i)
    (ha : ∑ i ∈ A, w i ≤ A.card * B + S) :
    ∃ t, Separate w t A ∧ (∀ i ∈ A, l ≤ t i ∧ t i + w i ≤ l + ∑ j ∈ A, w j) ∧
      2 * ∑ i ∈ A, (t i + w i) ≤ A.card * (A.card + 1) * B + 2 * A.card * (l + S) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [Separate]⟩
  | @insert i A hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul] at ha
    obtain ⟨t, hs, hl, hc⟩ := ih (by have := hw i; omega)
    let u (j : Fin m) := if j = i then l + ∑ k ∈ A, w k else t j
    have ui : u i = l + ∑ k ∈ A, w k := ite_eq_left rfl
    have ua (j) (hj : j ∈ A) : u j = t j :=
      ite_eq_right (by rintro rfl; contradiction)
    refine ⟨u, ?_, ?_, ?_⟩
    · intro j hj k hk hne
      rcases mem_insert.mp hj with rfl | hj₁ <;> rcases mem_insert.mp hk with rfl | hk₁
      · contradiction
      · rw [ui, ua k hk₁]
        exact .inr (hl k hk₁).2
      · rw [ui, ua j hj₁]
        exact .inl (hl j hj₁).2
      · rw [ua j hj₁, ua k hk₁]
        exact hs j hj₁ k hk₁ hne
    · intro j hj
      rw [sum_insert hi]
      rcases mem_insert.mp hj with rfl | hj
      · rw [ui]
        omega
      · rw [ua j hj]
        have := hl j hj
        omega
    · have he : ∑ j ∈ A, (u j + w j) = ∑ j ∈ A, (t j + w j) :=
        sum_congr rfl fun j hj => by rw [ua j hj]
      rw [sum_insert hi, he, ui, card_insert_of_notMem hi]
      nlinarith

private lemma construct {n S : ℕ} (hm : m = 2 * n) (hw : ∀ i, B ≤ w i)
    (ht : ∑ i, w i = 2 * (n * B + S)) (hb : S < B)
    (A : Finset (Fin m)) (ha : ∑ i ∈ A, w i = n * B + S) :
    Packing w (n * B + S) (budget n B S) := by
  let H := n * B + S
  have hd : ∑ i ∈ Aᶜ, w i = n * B + S := by
    have := (sum_add_sum_compl A w).trans ht
    omega
  have small (D : Finset (Fin m)) (he : ∑ i ∈ D, w i = n * B + S) : D.card ≤ n := by
    have h : D.card * B ≤ ∑ i ∈ D, w i := by simpa using sum_le_sum (s := D) (fun i _ => hw i)
    by_contra! hn
    have := Nat.mul_le_mul_right B hn
    rw [Nat.succ_mul] at this
    omega
  have hcard : A.card + Aᶜ.card = 2 * n := by simp [← hm]
  have ca := small A ha
  have cd := small Aᶜ hd
  have ea : A.card = n := by omega
  have ed : Aᶜ.card = n := by omega
  obtain ⟨u, su, lu, cu⟩ := batch A 1 S hw (by rw [ha, ea])
  obtain ⟨v, sv, lv, cv⟩ := batch Aᶜ (H + 2) S hw (by rw [hd, ed])
  rw [ha] at lu
  rw [hd] at lv
  let t i := if i ∈ A then u i else v i
  have tu (i) (hi : i ∈ A) : t i = u i := ite_eq_left hi
  have tv (i) (hi : i ∈ Aᶜ) : t i = v i := ite_eq_right (mem_compl.mp hi)
  refine ⟨0, t, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · rw [tu i hi, tu j hj]
      exact su i hi j hj hij
    · rw [tu i hi, tv j (mem_compl.mpr hj)]
      exact .inl (by have := lu i hi; have := lv j (mem_compl.mpr hj); unfold H at *; omega)
    · rw [tv i (mem_compl.mpr hi), tu j hj]
      exact .inr (by have := lu j hj; have := lv i (mem_compl.mpr hi); unfold H at *; omega)
    · rw [tv i (mem_compl.mpr hi), tv j (mem_compl.mpr hj)]
      exact sv i (mem_compl.mpr hi) j (mem_compl.mpr hj) hij
  · intro i
    unfold Window
    by_cases hi : i ∈ A
    · rw [tu i hi]
      have := lu i hi
      omega
    · rw [tv i (mem_compl.mpr hi)]
      have := lv i (mem_compl.mpr hi)
      unfold H at *
      omega
  · rw [← sum_add_sum_compl A, sum_congr (s₂ := A) rfl
      (show ∀ i ∈ A, t i + w i = u i + w i from fun i hi => by rw [tu i hi]),
      sum_congr (s₂ := Aᶜ) rfl
      (show ∀ i ∈ Aᶜ, t i + w i = v i + w i from fun i hi => by rw [tv i hi])]
    rw [ea] at cu
    rw [ed] at cv
    unfold budget
    unfold H at cv
    nlinarith

end

/-! ## The reduction on lists -/

private def offset (n S : ℕ) := 2 * n * (2 * S + 2) + S + 1

private def pool (xs : List ℕ) := xs.map (· * 2) ++ List.replicate xs.length 0

private def shop (xs : List ℕ) : JobShopSchedulingInstance :=
  let B := offset xs.length xs.sum
  (2, gate (xs.length * B + xs.sum) :: ((pool xs).map (B + ·)).map item,
    budget xs.length B xs.sum)

private lemma pool_sum (xs : List ℕ) : (pool xs).sum = xs.sum * 2 := by
  simpa [pool] using List.sum_map_mul_right xs id 2

private lemma shifted (xs : List ℕ) (B : ℕ) :
    (xs.map (B + ·)).sum = xs.length * B + xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.length_cons, List.sum_cons, ih, Nat.succ_mul]
    omega

private lemma balanced (xs : List ℕ) {B : ℕ} (hb : xs.sum < B) :
    (∃ ys : List ℕ, ys.Sublist ((pool xs).map (B + ·)) ∧
      ys.sum = xs.length * B + xs.sum) ↔ Partition.PartitionFeasible xs := by
  rw [Partition.feasible_iff_doubled_sublist]
  constructor
  · rintro ⟨ys, hys, he⟩
    obtain ⟨zs, hz, rfl⟩ := List.sublist_map_iff.mp hys
    rw [shifted] at he
    have hle := hz.sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [pool_sum] at hle
    have hc : zs.length = xs.length := by
      rcases lt_trichotomy zs.length xs.length with h | h | h
      · have := Nat.mul_le_mul_right B h
        rw [Nat.succ_mul] at this
        omega
      · exact h
      · have := Nat.mul_le_mul_right B h
        rw [Nat.succ_mul] at this
        omega
    rw [hc] at he
    obtain ⟨a, b, rfl, ha, hzero⟩ := List.sublist_append_iff.mp hz
    have hz' := hzero.sum_le_sum (fun _ _ => Nat.zero_le _)
    simp at hz'
    rw [List.sum_append] at he
    exact ⟨a, ha, by omega⟩
  · rintro ⟨a, ha, he⟩
    let r := xs.length - a.length
    have hlen := ha.length_le
    rw [List.length_map] at hlen
    have hl : a.length + r = xs.length := by unfold r; omega
    refine ⟨_, (ha.append ((List.replicate_sublist_replicate 0).mpr
      (Nat.sub_le xs.length a.length))).map (B + ·), ?_⟩
    rw [shifted, List.length_append, List.length_replicate, List.sum_append, he]
    simp only [List.sum_replicate, smul_eq_mul, mul_zero, add_zero]
    rw [show a.length + (xs.length - a.length) = xs.length from hl]

private lemma realizable (ys : List ℕ) (H K : ℕ) (hy : ∀ a ∈ ys, 0 < a) :
    TwoProcessorNoWaitJobShopTotalCompletionTimeFeasible (2, gate H :: ys.map item, K) ↔
      Packing ys.get H K := by
  have aux {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 0 < w i)
      (js : List Job) (e : List.ofFn (item ∘ w) = js) :
      TwoProcessorNoWaitJobShopTotalCompletionTimeFeasible (2, gate H :: js, K) ↔
        Packing w H K := by
    have hl : m = js.length := by rw [← e, List.length_ofFn]
    subst m
    apply packing_iff js w hw
    have h : item ∘ w = js.get := List.ofFn_injective (e.trans (List.ofFn_get js).symm)
    exact fun i => congrFun h.symm i
  apply aux ys.get (fun i => hy _ (ys.get_mem i))
  rw [← List.map_ofFn, List.ofFn_get]

private lemma shop_correct (xs : List ℕ) :
    twoProcessorNoWaitJobShopTotalCompletionTimeDec (bitEncode (shop xs)) = true ↔
      Partition.PartitionFeasible xs := by
  let n := xs.length
  let S := xs.sum
  let B := offset n S
  let ys := (pool xs).map (B + ·)
  have hb : 2 * n * (2 * S + 2) < B := by unfold B offset; omega
  have hS : S < B := by unfold B offset; omega
  have hm : ys.length = 2 * n := by simp [ys, pool, n]; omega
  have hw : ∀ a ∈ ys, B ≤ a := by simp [ys]
  have hget (i) : B ≤ ys.get i := hw _ (ys.get_mem i)
  have ht : ∑ i, ys.get i = 2 * (n * B + S) := by
    have hh : (pool xs).length = 2 * n := by simpa [ys] using hm
    calc
      _ = ys.sum := Fin.sum_univ_getElem ys
      _ = _ := by rw [shifted, hh, pool_sum]; unfold S; ring
  have wf : WellFormed (shop xs) := by
    simp only [WellFormed, JobShopScheduling.WellFormed, shop, List.forall_mem_cons,
      List.forall_mem_map, item, gate]
    simp [List.isChain_cons_cons, budget]
  rw [twoProcessorNoWaitJobShopTotalCompletionTimeDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, wf, true_and]
  change TwoProcessorNoWaitJobShopTotalCompletionTimeFeasible
    (2, gate (n * B + S) :: ys.map item, budget n B S) ↔ _
  rw [realizable ys _ _ (fun a ha => lt_of_lt_of_le (by omega) (hw a ha)),
    ← balanced xs hS]
  have sub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange ys.length)
    ys.get (n * B + S)
  rw [List.map_get_finRange] at sub
  simp only [List.mem_finRange, implies_true, true_and] at sub
  exact Iff.trans ⟨recover hm hget ht hb, fun ⟨A, ha⟩ => construct hm hget ht hS A ha⟩ sub.symm

/-! ## Emitting the single-task jobs -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyConst polyLengthLe)

private abbrev Bits := List Bool

private def taskBits (w : Bits) : Bits :=
  delimit (delimit (delimit w ++ encodeNat 1))

-- The first frame of p holds the common offset. Each iteration removes the frame
-- after it and emits a complete job, with three levels of framing. Quadratic padding
-- pays for repeating the offset even when it has many more bits than an item.
private def buffer (p out : Bits) :=
  delimit p ++ (delimit out ++ List.replicate (64 * p.length ^ 2) false)

private lemma polyBuffer {p out : Bits → Bits} (hp : IsPolyTime p) (ho : IsPolyTime out) :
    IsPolyTime fun x => buffer (p x) (out x) := by
  have pad := hp.comp (polySize (Polynomial.C 64 * Polynomial.X ^ 2))
  simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at pad
  exact polyPack hp (polyPack ho pad)

private def emit (x : Bits) : Bits :=
  let p := firstFrame x
  let b := firstFrame p
  let q := afterFrame p
  let w := encodeNat (decodeNat b + decodeNat (firstFrame q))
  buffer (delimit b ++ afterFrame q) (firstFrame (afterFrame x) ++ taskBits w)

private def tick (x : Bits) : Bits :=
  if (emit x).length ≤ x.length then emit x else x

private lemma polyTick : IsPolyTime tick := by
  have first := polyFirstFrame.comp polyFirstFrame
  have tail := polyFirstFrame.comp polyAfterFrame
  have add := polyEncodeAdd first (tail.comp polyFirstFrame)
  have job := ((polyPack add (polyConst (encodeNat 1))).comp polyDelimit).comp polyDelimit
  have he : IsPolyTime emit :=
    polyBuffer (polyPack first (tail.comp polyAfterFrame))
      (polyAppend (polyAfterFrame.comp polyFirstFrame) job)
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  have hc := (polyPair hi he).comp polyLengthLe
  convert polyIte hc he hi using 2 with x
  simp [tick]

private lemma tick_job (B a : ℕ) (xs : List ℕ) (out : Bits) :
    tick (buffer (bitEncode (B :: a :: xs)) out) =
      buffer (bitEncode (B :: xs)) (out ++ taskBits (encodeNat (B + a))) := by
  have step : emit (buffer (bitEncode (B :: a :: xs)) out) =
      buffer (bitEncode (B :: xs)) (out ++ taskBits (encodeNat (B + a))) := by
    simp only [bitEncode_cons, BinaryNatEncoding.bitEncode_nat, emit, buffer,
      firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
  rw [tick, step, ite_eq_left]
  have len := Partition.sum_encoding_length_le [B, a]
  simp only [List.sum_cons, List.sum_nil, add_zero] at len
  have smaller : (bitEncode (B :: xs)).length + 1 ≤ (bitEncode (B :: a :: xs)).length := by
    change (delimit (encodeNat B) ++ bitEncode xs).length + 1 ≤
      (delimit (encodeNat B) ++ (delimit (encodeNat a) ++ bitEncode xs)).length
    simp only [List.length_append, length_delimit]
    omega
  have pair : (bitEncode [B, a]).length ≤ (bitEncode (B :: a :: xs)).length := by
    change (delimit (encodeNat B) ++ (delimit (encodeNat a) ++ [])).length ≤
      (delimit (encodeNat B) ++ (delimit (encodeNat a) ++ bitEncode xs)).length
    simp
  have sq : (bitEncode (B :: xs)).length ^ 2 + (bitEncode (B :: a :: xs)).length ≤
      (bitEncode (B :: a :: xs)).length ^ 2 := by
    rw [sq, sq]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_succ_le smaller)) _).trans
      (by simpa only [Nat.mul_succ] using
        Nat.mul_le_mul_left (bitEncode (B :: a :: xs)).length smaller)
  simp only [buffer, taskBits, List.length_append, length_delimit, List.length_replicate,
    show (encodeNat 1).length = 1 from rfl]
  omega

private lemma tick_done (B : ℕ) (out : Bits) :
    tick (buffer (bitEncode [B]) out) = buffer (bitEncode [B]) out := by
  rw [bitEncode_cons, show bitEncode ([] : List ℕ) = [] from rfl, tick]
  refine ite_eq_right ?_
  simp only [emit, buffer, firstFrame_delimit, afterFrame_delimit, afterFrame_nil,
    List.length_append, length_delimit, List.length_replicate, taskBits]
  omega

private def render (p : Bits) : Bits :=
  let x := buffer p []
  firstFrame (afterFrame (tick^[(bitEncode x).length + 1] x))

private lemma polyRender : IsPolyTime render := by
  have loop := polyTick.iterate 0 fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold tick
    split <;> omega
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  exact ((polyBuffer hi (polyConst [])).comp loop).comp
    (polyAfterFrame.comp polyFirstFrame)

private lemma render_jobs (B : ℕ) (xs : List ℕ) :
    render (bitEncode (B :: xs)) = bitEncode ((xs.map (B + ·)).map item) := by
  have run (ys : List ℕ) (k : ℕ) (out : Bits) (hk : ys.length ≤ k) :
      firstFrame (afterFrame (tick^[k] (buffer (bitEncode (B :: ys)) out))) =
        out ++ bitEncode ((ys.map (B + ·)).map item) := by
    induction ys generalizing k out with
    | nil =>
      rw [Function.iterate_fixed (tick_done B out)]
      simp only [buffer, afterFrame_delimit, firstFrame_delimit]
      exact (List.append_nil _).symm
    | cons a ys ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply, tick_job, ih k _ (by simpa using hk), List.append_assoc]
        have ht : taskBits (encodeNat (B + a)) = delimit (bitEncode (item (B + a))) := by
          have pair (w k : ℕ) : bitEncode (w, k) = delimit (bitEncode w) ++ bitEncode k :=
            rfl
          rw [item, bitEncode_cons, show bitEncode ([] : Job) = [] from rfl, List.append_nil]
          rw [pair, BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat, taskBits]
        rw [ht]
        rfl
  apply run xs _ []
  have h := length_le_length_flatten_delimit ((B :: xs).map encodeNat)
  rw [List.length_map, List.length_cons] at h
  change xs.length + 1 ≤ (bitEncode (B :: xs)).length at h
  simp only [length_bitEncode_bits, buffer, List.length_append, length_delimit]
  omega

/-! ## Computing the parameters and assembling the instance -/

-- The map from SUBSET-SUM always returns a canonical list, including on invalid input.
-- We only need to specify what each total bit-string computation does on such lists.
private def Produces {α : Type} [BitstringEncoding α] (f : List ℕ → α) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ xs : List ℕ, g (bitEncode xs) = bitEncode (f xs)

namespace Produces

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private lemma const (a : α) : Produces (fun _ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ => rfl⟩

private lemma pair {f : List ℕ → α} {g : List ℕ → β} (hf : Produces f) (hg : Produces g) :
    Produces (fun xs => (f xs, g xs)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyPack hu hv, fun xs => ?_⟩
  rw [eu, ev]
  rfl

private lemma cons {f : List ℕ → α} {g : List ℕ → List α} (hf : Produces f)
    (hg : Produces g) : Produces (fun xs => f xs :: g xs) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, polyPack hu hv, fun xs => by rw [eu, ev, bitEncode_cons]⟩

private lemma add {f g : List ℕ → ℕ} (hf : Produces f) (hg : Produces g) :
    Produces (fun xs => f xs + g xs) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyEncodeAdd hu hv, fun xs => ?_⟩
  simp only [eu, ev, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]

private lemma mul {f g : List ℕ → ℕ} (hf : Produces f) (hg : Produces g) :
    Produces (fun xs => f xs * g xs) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyEncodeMul hu hv, fun xs => ?_⟩
  simp only [eu, ev, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]

private lemma copies (a : ℕ) : Produces (fun xs => List.replicate xs.length a) := by
  let block := delimit (encodeNat a)
  refine ⟨marks block, polyBlocks [] (fun _ => []) (fun _ => block), fun xs => ?_⟩
  change marks block ((xs.map encodeNat).map delimit).flatten =
    (((List.replicate xs.length a).map encodeNat).map delimit).flatten
  rw [marks_frames, List.length_map, List.map_replicate, List.map_replicate]

-- The PARTITION membership machine computes the sum followed by all the doubled entries.
private lemma sumDouble {f : List ℕ → List ℕ} (hf : Produces f) :
    Produces (fun xs => (f xs).sum) ∧ Produces (fun xs => (f xs).map (· * 2)) := by
  obtain ⟨u, hu, eu⟩ := hf
  have hm := hu.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  have e (xs : List ℕ) :
      (Partition.reduceToSubsetSum ∘ u) (bitEncode xs) =
        delimit (encodeNat (f xs).sum) ++ bitEncode ((f xs).map (· * 2)) := by
    rw [Function.comp_apply, eu, Partition.reduceToSubsetSum, bitDecode_bitEncode]
    simp only [encodeSS, bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat]
  constructor
  · refine ⟨_, hm.comp polyFirstFrame, fun xs => ?_⟩
    rw [Function.comp_apply, e, firstFrame_delimit, BinaryNatEncoding.bitEncode_nat]
  · refine ⟨_, hm.comp polyAfterFrame, fun xs => ?_⟩
    rw [Function.comp_apply, e, afterFrame_delimit]

private lemma jobs {b : List ℕ → ℕ} (hb : Produces b) (hp : Produces pool) :
    Produces (fun xs => ((pool xs).map (b xs + ·)).map item) := by
  obtain ⟨u, hu, eu⟩ := hb.cons hp
  exact ⟨_, hu.comp polyRender, fun xs => by rw [Function.comp_apply, eu, render_jobs]⟩

end Produces

private lemma produces_shop : Produces shop := by
  have input : Produces (fun xs => xs) :=
    ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ => rfl⟩
  obtain ⟨hs, hd⟩ := input.sumDouble
  have hn : Produces (fun xs => xs.length) := by
    simpa using (Produces.copies 1).sumDouble.1
  have hp : Produces pool := by
    obtain ⟨u, hu, eu⟩ := hd
    obtain ⟨v, hv, ev⟩ := Produces.copies 0
    refine ⟨_, polyAppend hu hv, fun xs => ?_⟩
    rw [eu, ev]
    simp only [pool, bitEncode_eq_flatMap, List.flatMap_append]
  have one := Produces.const (1 : ℕ)
  have two := Produces.const (2 : ℕ)
  have slack := (two.mul hn).mul ((two.mul hs).add two)
  have hb : Produces (fun xs => offset xs.length xs.sum) := (slack.add hs).add one
  have window := (hn.mul hb).add hs
  have visit := one.pair one
  have gap := window.pair two
  have hg : Produces (fun xs => gate (xs.length * offset xs.length xs.sum + xs.sum)) :=
    visit.cons (gap.cons (visit.cons (gap.cons (visit.cons (Produces.const ([] : Job))))))
  have cost := ((two.mul window).add (Produces.const 3)).add
    ((hn.mul ((two.mul hn).add one)).mul hb)
  exact two.pair ((hg.cons (hb.jobs hp)).pair (cost.add slack))

/-- **SAT reduces to TWO-PROCESSOR NO-WAIT JOB-SHOP TOTAL COMPLETION TIME.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Röck (1984); Brucker and Knust, class table "Job-shop
problems with nowait"; Garey and Johnson (1979), [SS16] and [SS18]. -/
public theorem satDec_polyManyOneRed_twoProcessorNoWaitJobShopTotalCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorNoWaitJobShopTotalCompletionTimeDec
    := by
  refine (subsetSumDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans ?_
  obtain ⟨g, hg, eg⟩ := produces_shop
  refine ⟨_, Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp hg, fun x => ?_⟩
  have canonical : ∃ xs : List ℕ, Partition.reduceFromSubsetSum x = bitEncode xs := by
    unfold Partition.reduceFromSubsetSum
    cases SSVerify.decodeSS x with
    | none => exact ⟨[1], rfl⟩
    | some p => exact ⟨Partition.fromSubsetSum p.1 p.2, rfl⟩
  obtain ⟨xs, hxs⟩ := canonical
  rw [Function.comp_apply, Partition.reduceFromSubsetSum_correct, hxs, eg, Bool.eq_iff_iff,
    Partition.partitionDec_bitEncode, shop_correct]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime
