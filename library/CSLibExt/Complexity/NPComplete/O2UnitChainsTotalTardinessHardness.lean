/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O2UnitChainsTotalTardinessDefs

import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# SAT reduces to two-machine unit-time open shop with chains and total tardiness

Use the polynomially bounded four-item bins from the three-coloring reduction. Each item
becomes a chain with a generous first half and a zero-deadline second half. A lower bound
on the sum of completion times makes the tardiness budget tight. In particular, it rules
out waiting between a job's two operations and pins independent jobs to their due dates.
The pinned jobs leave one lane for items, interrupted by a separator after each bin.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsTotalTardiness

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open BitstringEncoding ComplexityTheory Finset

private structure Plan where
  p : ℕ
  width : ℕ
  sizes : List ℕ

namespace Plan

variable (s : Plan)

private def period := 2 * s.width + 1
private def ticks := s.p * s.period
private abbrev Item := Fin s.sizes.length
private def half (i : s.Item) := s.sizes.get i
private abbrev Pos (i : s.Item) := Fin (s.half i + s.half i)
private abbrev Part := Σ i : s.Item, s.Pos i
private abbrev Job := s.Part ⊕ Fin s.p ⊕ Fin s.ticks

-- The second column marks jobs with an immediate successor.
private def chain (h : ℕ) : List (ℕ × Bool) :=
  (List.range (h + h)).map fun j => (if j < h then 2 * s.ticks else 0, decide (j + 1 < h + h))

private def rows : List (ℕ × Bool) :=
  s.sizes.flatMap s.chain ++
    ((List.range s.p).map (fun b => (2 * (b + 1) * s.period, false)) ++
      (List.range s.ticks).map fun r => (2 * (r + 1), false))

private def arcs (l : List (ℕ × Bool)) : List (ℕ × ℕ) :=
  l.zipIdx.flatMap fun x => if x.1.2 then [(x.2, x.2 + 1)] else []

private def bound :=
  (s.ticks * (s.ticks + 1) - s.p * (s.p + 1) * s.period +
    2 * (s.sizes.map fun h => h * h).sum) / 2

private def shop : F3UnitChainsLateJobsInstance := (s.rows.map Prod.fst, arcs s.rows, s.bound)

private theorem mem_arcs (l : List (ℕ × Bool)) (a b : ℕ) :
    (a, b) ∈ arcs l ↔ ∃ ha : a < l.length, l[a].2 = true ∧ b = a + 1 := by
  constructor
  · intro h
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hk' : k < l.length := by simpa using hk
    simp only [List.getElem_zipIdx, zero_add] at h
    split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hk', by assumption, rfl⟩
    · simp at h
  · rintro ⟨ha, h, rfl⟩
    have hk : a < l.zipIdx.length := by simpa using ha
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hk, by simp [h]⟩

private theorem arcs_nodup (l : List (ℕ × Bool)) : (arcs l).Nodup := by
  unfold arcs List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro x _
    split <;> simp
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij a ha b hb
    simp only [List.getElem_zipIdx, zero_add] at ha hb
    split at ha <;> split at hb <;> simp_all [Prod.mk.injEq, ne_of_lt hij]

private theorem map_sum {α : Type} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  conv => lhs; rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem chain_length (h : ℕ) : (s.chain h).length = h + h := by simp [chain]

private theorem parts_length : (s.sizes.flatMap s.chain).length = ∑ i, (s.half i + s.half i) := by
  rw [List.length_flatMap, map_sum]
  simp [chain_length, half]

private theorem shop_length : s.shop.1.length = (∑ i, (s.half i + s.half i)) + (s.p + s.ticks) := by
  simp only [shop, rows, List.length_map, List.length_append, parts_length, List.length_range]

private noncomputable def idx : s.Job ≃ Fin s.shop.1.length :=
  ((Equiv.sumCongr finSigmaFinEquiv finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr s.shop_length.symm)

private def row : s.Job → ℕ × Bool
  | .inl ⟨i, j⟩ => (if j.val < s.half i then 2 * s.ticks else 0,
      decide (j.val + 1 < s.half i + s.half i))
  | .inr (.inl b) => (2 * (b.val + 1) * s.period, false)
  | .inr (.inr r) => (2 * (r.val + 1), false)

private theorem idx_part (i : s.Item) (j : s.Pos i) :
    (s.idx (.inl ⟨i, j⟩)).val = ((s.sizes.take i.val).flatMap s.chain).length + j.val := by
  change (finSigmaFinEquiv (n := fun k => s.half k + s.half k) ⟨i, j⟩).val = _
  rw [finSigmaFinEquiv_apply, List.length_flatMap, map_sum]
  congr 1
  have hl : (s.sizes.take i.val).length = i.val := by simp
  apply Fintype.sum_equiv (finCongr hl.symm)
  intro k
  simp [List.get_eq_getElem, chain_length, half]

private theorem row_idx (x : s.Job) (hx : (s.idx x).val < s.rows.length) :
    s.rows[(s.idx x).val] = s.row x := by
  match x with
  | .inl ⟨i, j⟩ =>
    have hj : j.val < (s.chain s.sizes[i.val]).length := by rw [chain_length]; exact j.isLt
    have split : s.rows = (s.sizes.take i.val).flatMap s.chain ++
        (s.chain s.sizes[i.val] ++ ((s.sizes.drop (i.val + 1)).flatMap s.chain ++
        ((List.range s.p).map (fun b => (2 * (b + 1) * s.period, false)) ++
          (List.range s.ticks).map fun r => (2 * (r + 1), false)))) := by
      unfold rows
      conv => lhs; arg 1; arg 2; rw [← List.take_append_drop i.val s.sizes,
        List.drop_eq_getElem_cons i.isLt]
      simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    simp only [split, idx_part, List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem_append_left hj]
    simp only [chain, List.getElem_map, List.getElem_range, row]
    rfl
  | .inr (.inl b) =>
    have e : (s.idx (.inr (.inl b))).val = (s.sizes.flatMap s.chain).length + b.val := by
      rw [parts_length]; rfl
    simp only [rows, e, List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    rw [List.getElem_append_left (by simp)]
    simp [row]
  | .inr (.inr r) =>
    have e : (s.idx (.inr (.inr r))).val = (s.sizes.flatMap s.chain).length + (s.p + r.val) := by
      rw [parts_length]; rfl
    simp only [rows, e, List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    rw [List.getElem_append_right (by simp)]
    simp [row]

private theorem arc_iff (x : s.Job) (b : ℕ) :
    ((s.idx x).val, b) ∈ s.shop.2.1 ↔
      ∃ (i : s.Item) (j k : s.Pos i), x = .inl ⟨i, j⟩ ∧ k.val = j.val + 1 ∧
        b = (s.idx (.inl ⟨i, k⟩)).val := by
  rw [show s.shop.2.1 = arcs s.rows by rfl, mem_arcs]
  constructor
  · rintro ⟨hx, ht, rfl⟩
    rw [row_idx s x hx] at ht
    rcases x with ⟨i, j⟩ | (b | r)
    · have h := of_decide_eq_true ht
      refine ⟨i, j, ⟨j.val + 1, h⟩, rfl, rfl, ?_⟩
      rw [idx_part, idx_part, Nat.add_assoc]
    · contradiction
    · contradiction
  · rintro ⟨i, j, k, rfl, hk, rfl⟩
    have hx : (s.idx (.inl ⟨i, j⟩)).val < s.rows.length := by
      simpa only [shop, List.length_map] using (s.idx (.inl ⟨i, j⟩)).isLt
    refine ⟨hx, ?_, ?_⟩
    · rw [row_idx s _ hx]
      exact decide_eq_true (hk ▸ k.isLt : j.val + 1 < s.half i + s.half i)
    · rw [idx_part, idx_part, hk, Nat.add_assoc]

private theorem wellFormed : WellFormed s.shop := by
  have step (a b : ℕ) (h : (a, b) ∈ arcs s.rows) := (mem_arcs _ _ _ |>.mp h)
  refine ⟨arcs_nodup _, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, _⟩ := step a b hab
    have h : a < s.shop.1.length := by simpa only [shop, List.length_map] using ha
    obtain ⟨x, hx⟩ := s.idx.surjective ⟨a, h⟩
    have e := congrArg Fin.val hx
    change (a, b) ∈ s.shop.2.1 at hab
    rw [← show (s.idx x).val = a from e, arc_iff] at hab
    obtain ⟨i, j, k, _, _, rfl⟩ := hab
    exact ⟨h, (s.idx _).isLt⟩
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h' e
    obtain ⟨_, _, rfl⟩ := step a b h
    obtain ⟨_, _, rfl⟩ := step c d h'
    simp only [Prod.mk.injEq] at *
    exact ⟨e, congrArg Nat.succ e⟩
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h' e
    obtain ⟨_, _, rfl⟩ := step a b h
    obtain ⟨_, _, rfl⟩ := step c d h'
    exact Prod.ext (Nat.succ.inj e) e
  · have inc {a b : ℕ} (h : Relation.TransGen (fun i j => (i, j) ∈ arcs s.rows) a b) : a < b := by
      induction h with
      | single h => obtain ⟨_, _, rfl⟩ := step _ _ h; omega
      | tail _ h ih => obtain ⟨_, _, rfl⟩ := step _ _ h; omega
    exact fun i h => (lt_irrefl i) (inc h)

private abbrev Schedule := Fin 2 → s.Job → ℕ

private def Legal (f : s.Schedule) : Prop :=
  (∀ a, Function.Injective (f a)) ∧ (∀ x, f 0 x ≠ f 1 x) ∧
    ∀ (i : s.Item) (j k : s.Pos i), k.val = j.val + 1 → ∀ a b,
      f a (.inl ⟨i, j⟩) + 1 ≤ f b (.inl ⟨i, k⟩)

private def finish (f : s.Schedule) (x : s.Job) := max (f 0 x) (f 1 x) + 1

private def cost (f : s.Schedule) := ∑ x, (s.finish f x - (s.row x).1)

private theorem feasible_iff : O2UnitChainsTotalTardinessFeasible s.shop ↔
    ∃ f : s.Schedule, s.Legal f ∧ s.cost f ≤ s.bound := by
  have cost_eq (σ : Fin 2 → Fin s.shop.1.length → ℕ) :
      (∑ j, (max (σ 0 j) (σ 1 j) + 1 - s.shop.1.get j)) = s.cost (fun a => σ a ∘ s.idx) := by
    rw [← s.idx.sum_comp]
    apply sum_congr rfl
    intro x _
    have h : (s.idx x).val < s.rows.length := by
      simpa only [shop, List.length_map] using (s.idx x).isLt
    have e : s.shop.1.get (s.idx x) = (s.row x).1 := by
      change (s.rows.map Prod.fst)[(s.idx x).val] = _
      rw [List.getElem_map, row_idx s x h]
    rw [e]; rfl
  constructor
  · rintro ⟨σ, ⟨hm, hj, ha⟩, hb⟩
    rw [cost_eq] at hb
    refine ⟨_, ⟨fun a => (hm a).comp s.idx.injective,
      fun x h => zero_ne_one (hj (s.idx x) h), ?_⟩, hb⟩
    intro i j k hjk a b
    exact ha _ _ ((s.arc_iff _ _).mpr ⟨i, j, k, rfl, hjk, rfl⟩) a b
  · rintro ⟨f, ⟨hm, hj, ha⟩, hb⟩
    refine ⟨fun a => f a ∘ s.idx.symm, ⟨fun a => (hm a).comp s.idx.symm.injective, ?_, ?_⟩, ?_⟩
    · intro x a b h
      have := hj (s.idx.symm x)
      change f a _ = f b _ at h
      have cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega
      rcases cases a with rfl | rfl <;> rcases cases b with rfl | rfl <;> simp_all
    · intro x y h a b
      obtain ⟨u, rfl⟩ := s.idx.surjective x
      obtain ⟨i, j, k, rfl, e, he⟩ := (s.arc_iff _ _).mp h
      rw [show y = _ from Fin.ext he]
      simpa using ha i j k e a b
    · rw [cost_eq (fun a => f a ∘ s.idx.symm)]
      simp only [Function.comp_def, Equiv.symm_apply_apply]
      exact hb

/-! ### Lower bounds and their equality cases -/

private theorem slot_bound {J : Type} [Fintype J] {n : ℕ} (hn : Fintype.card J = n)
    (g : J → ℕ) (hg : Function.Injective g) :
    n * (n - 1) ≤ (∑ j, g j) * 2 ∧
      (n * (n - 1) = (∑ j, g j) * 2 → ∀ j, g j < n) := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  let a := (Tuple.sort (g ∘ e)).trans e
  have mono : StrictMono (g ∘ a) := (Tuple.monotone_sort (g ∘ e)).strictMono_of_injective
    ((hg.comp e.injective).comp (Tuple.sort _).injective)
  have le (i : Fin n) : i.val ≤ g (a i) := by
    rcases i with ⟨i, hi⟩
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : g (a ⟨i, by omega⟩) < g (a ⟨i + 1, hi⟩) := mono (Fin.mk_lt_mk.mpr (by omega))
      exact (ih (by omega)).trans_lt hlt
  rw [← sum_range_id_mul_two, ← Fin.sum_univ_eq_sum_range (fun k => k), ← a.sum_comp g]
  exact ⟨Nat.mul_le_mul_right 2 (sum_le_sum fun i _ => le i), fun he j => by
    obtain ⟨i, rfl⟩ := a.surjective j
    have eq := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => le i)).mp
      (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) he) i (mem_univ _)
    exact eq ▸ i.isLt⟩

private theorem card_jobs (hs : ∑ i, s.half i = s.p * s.width) :
    Fintype.card s.Job = 2 * s.ticks := by
  rw [Fintype.card_congr s.idx, Fintype.card_fin, shop_length, sum_add_distrib, hs]
  unfold ticks period
  ring

private theorem slot_identity (t : ℕ) :
    2 * t * (2 * t - 1) + 2 * t * 3 = 4 * (t * (t + 1)) := by
  cases t with
  | zero => simp
  | succ n => rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; ring

-- Distinct slots x and y give x + y + 3 ≤ 2C. Equality rules out a wait.
private theorem machines (hs : ∑ i, s.half i = s.p * s.width) (f : s.Schedule) (hf : s.Legal f) :
    2 * (s.ticks * (s.ticks + 1)) ≤ ∑ x, s.finish f x ∧
      ((∑ x, s.finish f x) = 2 * (s.ticks * (s.ticks + 1)) →
        ∀ x, s.finish f x ≤ 2 * s.ticks ∧ f 0 x + f 1 x + 3 = 2 * s.finish f x) := by
  have hc := s.card_jobs hs
  obtain ⟨h₀, e₀⟩ := slot_bound hc (f 0) (hf.1 0)
  obtain ⟨h₁, e₁⟩ := slot_bound hc (f 1) (hf.1 1)
  have h (x : s.Job) : f 0 x + f 1 x + 3 ≤ 2 * s.finish f x := by
    have := hf.2.1 x
    unfold finish; omega
  have b := sum_le_sum (s := univ) fun x _ => h x
  have eq := (sum_eq_sum_iff_of_le (s := univ) fun x _ => h x).mp
  simp only [sum_add_distrib, sum_const, card_univ, hc, smul_eq_mul, ← mul_sum] at b eq
  have id := slot_identity s.ticks
  refine ⟨by omega, fun he x => ⟨?_, eq (by omega) x (mem_univ _)⟩⟩
  have a := e₀ (by omega) x
  have b := e₁ (by omega) x
  unfold finish; omega

private theorem gap (f : s.Schedule) (hf : s.Legal f) (i : s.Item)
    (j k : s.Pos i) (h : j.val ≤ k.val) :
    s.finish f (.inl ⟨i, j⟩) + 2 * k.val ≤ s.finish f (.inl ⟨i, k⟩) + 2 * j.val := by
  rcases k with ⟨k, hk⟩
  change j.val ≤ k at h
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hprev : k < s.half i + s.half i := by omega
    have prev := ih hprev
    have lt := hf.2.2 i ⟨k, hprev⟩ ⟨k + 1, hk⟩ rfl
    have d := hf.2.1 (.inl ⟨i, ⟨k + 1, hk⟩⟩)
    have a := lt 0 0
    have b := lt 1 0
    have c := lt 0 1
    have e := lt 1 1
    simp only [finish] at prev ⊢
    omega

private def first (i : s.Item) (j : Fin (s.half i)) : s.Job :=
  .inl ⟨i, Fin.castAdd (s.half i) j⟩

private def last (i : s.Item) (j : Fin (s.half i)) : s.Job :=
  .inl ⟨i, Fin.natAdd (s.half i) j⟩

private def Tight (f : s.Schedule) : Prop :=
  (∀ i j, s.finish f (s.last i j) = s.finish f (s.first i j) + 2 * s.half i ∧
    s.finish f (s.first i j) ≤ 2 * s.ticks) ∧
  (∀ b : Fin s.p, s.finish f (.inr (.inl b)) = 2 * (b.val + 1) * s.period) ∧
  ∀ r : Fin s.ticks, s.finish f (.inr (.inr r)) = 2 * (r.val + 1)

private theorem sum_dates (n : ℕ) : (∑ i : Fin n, 2 * (i.val + 1)) = n * (n + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (i + 1))]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

private def credit := s.p * (s.p + 1) * s.period + s.ticks * (s.ticks + 1)
private def bonus := 2 * (s.sizes.map fun h => h * h).sum

-- Charge each item pair its two completion times plus twice the half-length.
-- For a filler the due date offsets the charge, with equality only at that date.
private theorem ledger (f : s.Schedule) (hf : s.Legal f) :
    (∑ x, s.finish f x) + s.bonus ≤ 2 * s.cost f + s.credit ∧
    ((∑ x, s.finish f x) + s.bonus = 2 * s.cost f + s.credit ↔ s.Tight f) := by
  let c := s.finish f
  let d (x : s.Job) := c x - (s.row x).1
  let u (i : s.Item) (j : Fin (s.half i)) := c (s.first i j) + c (s.last i j) + 2 * s.half i
  let v (i : s.Item) (j : Fin (s.half i)) := 2 * (d (s.first i j) + d (s.last i j))
  have pair (i : s.Item) (j : Fin (s.half i)) : u i j ≤ v i j ∧
      (u i j = v i j ↔ c (s.last i j) = c (s.first i j) + 2 * s.half i ∧
        c (s.first i j) ≤ 2 * s.ticks) := by
    have h := s.gap f hf i (Fin.castAdd (s.half i) j) (Fin.natAdd (s.half i) j)
      (by simp)
    change c (s.first i j) + 2 * (s.half i + j.val) ≤ c (s.last i j) + 2 * j.val at h
    have h₁ : (s.row (s.first i j)).1 = 2 * s.ticks := by simp [first, row]
    have h₂ : (s.row (s.last i j)).1 = 0 := by simp [last, row]
    simp only [u, v, d, h₁, h₂]
    omega
  have items (i : s.Item) : ∑ j, u i j ≤ ∑ j, v i j := sum_le_sum fun j _ => (pair i j).1
  let l (b : Fin s.p) := c (.inr (.inl b))
  let r (b : Fin s.p) := 2 * d (.inr (.inl b)) + 2 * (b.val + 1) * s.period
  let a (t : Fin s.ticks) := c (.inr (.inr t))
  let b (t : Fin s.ticks) := 2 * d (.inr (.inr t)) + 2 * (t.val + 1)
  have sep (i : Fin s.p) : l i ≤ r i ∧ (l i = r i ↔ l i = 2 * (i.val + 1) * s.period) := by
    simp only [l, r, d, row]; omega
  have fill (i : Fin s.ticks) : a i ≤ b i ∧ (a i = b i ↔ a i = 2 * (i.val + 1)) := by
    simp only [a, b, d, row]; omega
  have lhs : (∑ x, c x) + s.bonus = (∑ i, ∑ j, u i j) + ((∑ i, l i) + ∑ i, a i) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sum_type, bonus, map_sum]
    simp only [Pos, Fin.sum_univ_add, u, first, last, sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul, l, a]
    simp only [half, Item, mul_left_comm _ 2, ← mul_sum]
    ring
  have rhs : 2 * s.cost f + s.credit = (∑ i, ∑ j, v i j) + ((∑ i, r i) + ∑ i, b i) := by
    change 2 * (∑ x, d x) + _ = _
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sum_type]
    simp only [Pos, Fin.sum_univ_add, v, first, last, r, b, sum_add_distrib, ← mul_sum,
      ← sum_mul, credit]
    have dates (n : ℕ) : 2 * ((∑ i : Fin n, i.val) + ∑ _ : Fin n, (1 : ℕ)) = n * (n + 1) := by
      rw [← sum_add_distrib, mul_sum, sum_dates]
    rw [dates, dates]
    ring
  change (∑ x, c x) + _ ≤ _ ∧ ((∑ x, c x) + _ = _ ↔ _)
  rw [lhs, rhs]
  have hu := sum_le_sum (s := univ) fun i _ => items i
  have hl := sum_le_sum (s := univ) fun i _ => (sep i).1
  have ha := sum_le_sum (s := univ) fun i _ => (fill i).1
  refine ⟨by omega, ?_⟩
  rw [show ((∑ i, ∑ j, u i j) + ((∑ i, l i) + ∑ i, a i) =
      (∑ i, ∑ j, v i j) + ((∑ i, r i) + ∑ i, b i)) ↔
      (∑ i, ∑ j, u i j) = (∑ i, ∑ j, v i j) ∧ (∑ i, l i) = (∑ i, r i) ∧
        (∑ i, a i) = ∑ i, b i by omega,
    sum_eq_sum_iff_of_le (fun i _ => items i), sum_eq_sum_iff_of_le (fun i _ => (sep i).1),
    sum_eq_sum_iff_of_le (fun i _ => (fill i).1)]
  simp only [mem_univ, forall_true_left, sum_eq_sum_iff_of_le (fun j _ => (pair _ j).1),
    (pair _ _).2, (sep _).2, (fill _).2]
  rfl

private theorem budget (f : s.Schedule) : s.cost f ≤ s.bound ↔
    2 * s.cost f + s.credit ≤ 2 * (s.ticks * (s.ticks + 1)) + s.bonus := by
  have hp : s.p ≤ s.ticks := Nat.le_mul_of_pos_right _ (by unfold period; omega)
  have h : s.p * (s.p + 1) * s.period ≤ s.ticks * (s.ticks + 1) := by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_left s.ticks (by omega)
  unfold bound credit bonus
  omega

private theorem tight_of_cost (hs : ∑ i, s.half i = s.p * s.width)
    (f : s.Schedule) (hf : s.Legal f) (hb : s.cost f ≤ s.bound) :
    s.Tight f ∧ ∀ x, s.finish f x ≤ 2 * s.ticks ∧ f 0 x + f 1 x + 3 = 2 * s.finish f x := by
  obtain ⟨hm, em⟩ := s.machines hs f hf
  obtain ⟨hl, el⟩ := s.ledger f hf
  rw [budget] at hb
  exact ⟨el.mp (by omega), em (by omega)⟩

private theorem cost_of_tight (hs : ∑ i, s.half i = s.p * s.width)
    (f : s.Schedule) (hf : s.Legal f) (ht : s.Tight f)
    (h : ∀ x, s.finish f x ≤ 2 * s.ticks ∧ f 0 x + f 1 x + 3 = 2 * s.finish f x) :
    s.cost f ≤ s.bound := by
  have upper (k : Fin 2) : (∑ x, f k x) * 2 ≤ 2 * s.ticks * (2 * s.ticks - 1) := by
    rw [← sum_range_id_mul_two]
    apply Nat.mul_le_mul_right
    have sub : univ.image (f k) ⊆ range (2 * s.ticks) := by
      intro j hj
      obtain ⟨x, _, rfl⟩ := mem_image.mp hj
      have := (h x).1
      unfold finish at this
      rw [mem_range]
      rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> omega
    simpa only [sum_image (hf.1 k).injOn] using sum_le_sum_of_subset (f := fun j => j) sub
  have eq := sum_congr (s₁ := univ) rfl (fun x _ => (h x).2)
  simp only [sum_add_distrib, sum_const, card_univ, card_jobs s hs, smul_eq_mul, ← mul_sum] at eq
  have id := slot_identity s.ticks
  rw [budget, ← (s.ledger f hf).2.mpr ht]
  have h₀ := upper 0
  have h₁ := upper 1
  omega

/-! ### Recovering the open ticks -/

private theorem contiguous (f : s.Schedule) (hf : s.Legal f) (ht : s.Tight f)
    (i : s.Item) (j k : s.Pos i) :
    s.finish f (.inl ⟨i, j⟩) + 2 * k.val = s.finish f (.inl ⟨i, k⟩) + 2 * j.val := by
  have hp : 0 < s.half i := by have := j.isLt; omega
  let a : Fin (s.half i) := ⟨0, hp⟩
  let b : Fin (s.half i) := ⟨s.half i - 1, by omega⟩
  let lo := Fin.castAdd (s.half i) a
  let mid := Fin.natAdd (s.half i) a
  let hi := Fin.natAdd (s.half i) b
  let pre := Fin.castAdd (s.half i) b
  have e := (ht.1 i a).1
  have e' := (ht.1 i b).1
  have m := s.gap f hf i pre mid (by simp [pre, mid, a, b])
  have outer (x : s.Pos i) := And.intro (s.gap f hf i lo x (by simp [lo, a]))
    (s.gap f hf i x hi (by simp [hi, b]; omega))
  have l := outer j
  have r := outer k
  simp only [first, last, lo, mid, pre, hi, Fin.val_castAdd, Fin.val_natAdd, a, b] at e e' m l r
  omega

private def Placement (r : s.Part → ℕ) : Prop :=
  Function.Injective r ∧ (∀ x, r x < s.ticks) ∧
  (∀ x (b : Fin s.p), r x + 1 ≠ (b.val + 1) * s.period) ∧
  ∀ (i : s.Item) (j k : s.Pos i), r ⟨i, j⟩ + k.val = r ⟨i, k⟩ + j.val

private theorem placement_of_feasible (hs : ∑ i, s.half i = s.p * s.width)
    (h : O2UnitChainsTotalTardinessFeasible s.shop) : ∃ r, s.Placement r := by
  obtain ⟨f, hf, hb⟩ := s.feasible_iff.mp h
  obtain ⟨ht, hn⟩ := s.tight_of_cost hs f hf hb
  let tick (x : s.Job) := (s.finish f x - 1) / 2
  have bound (x : s.Job) : tick x < s.ticks := by
    have := (hn x).1
    unfold tick
    unfold finish at this ⊢
    omega
  -- Each job uses the even slot in its tick, on one of the two machines.
  have even (x : s.Job) : ∃ a, f a x = 2 * tick x := by
    have e := (hn x).2
    by_cases h : f 0 x = 2 * tick x
    · exact ⟨0, h⟩
    · refine ⟨1, ?_⟩
      unfold tick at h ⊢
      unfold finish at e h ⊢
      omega
  have uniq (x y : s.Job) (hx : ∀ r, x ≠ .inr (.inr r)) (hy : ∀ r, y ≠ .inr (.inr r))
      (e : tick x = tick y) : x = y := by
    let r : Fin s.ticks := ⟨tick x, bound x⟩
    have er : tick (.inr (.inr r)) = tick x := by
      change (s.finish f _ - 1) / 2 = _
      rw [ht.2.2]; change (2 * (tick x + 1) - 1) / 2 = _; omega
    obtain ⟨a, ha⟩ := even x
    obtain ⟨b, hb⟩ := even y
    obtain ⟨c, hc⟩ := even (.inr (.inr r))
    have ac : a ≠ c := by intro h; subst c; exact hx r (hf.1 a (by omega))
    have bc : b ≠ c := by intro h; subst c; exact hy r (hf.1 b (by omega))
    have ab : a = b := by omega
    subst b
    exact hf.1 a (by omega)
  refine ⟨fun x => tick (.inl x), fun x y e => Sum.inl.inj
    (uniq _ _ (by simp) (by simp) e), fun x => bound _, ?_, ?_⟩
  · intro x b e
    have h := ht.2.1 b
    have eq : tick (.inl x) = tick (.inr (.inl b)) := by
      rw [mul_assoc] at h
      change tick _ + 1 = _ at e
      unfold tick; rw [h]; unfold tick at e; omega
    exact Sum.inl_ne_inr (uniq _ _ (by simp) (by simp) eq)
  · intro i j k
    have := s.contiguous f hf ht i j k
    dsimp only [tick, finish] at this ⊢
    omega

private theorem feasible_of_placement (hs : ∑ i, s.half i = s.p * s.width)
    (r : s.Part → ℕ) (hr : s.Placement r) : O2UnitChainsTotalTardinessFeasible s.shop := by
  have hp : 0 < s.period := by unfold period; omega
  have hp' (b : Fin s.p) : 0 < (b.val + 1) * s.period := Nat.mul_pos (by omega) hp
  let t : s.Job → ℕ
    | .inl x => r x
    | .inr (.inl b) => (b.val + 1) * s.period - 1
    | .inr (.inr j) => j.val
  let lane : s.Job → ℕ
    | .inr (.inr _) => 1
    | _ => 0
  have lt (x : s.Job) : t x < s.ticks := by
    rcases x with x | (b | j)
    · exact hr.2.1 x
    · have h : (b.val + 1) * s.period ≤ s.p * s.period := Nat.mul_le_mul_right s.period b.isLt
      have := hp' b
      dsimp only [t, ticks]; omega
    · exact j.isLt
  have unique (x y : s.Job) (eq : t x = t y) (el : lane x = lane y) : x = y := by
    rcases x with x | (b | j) <;> rcases y with y | (c | k) <;> simp only [t, lane] at eq el
      <;> try contradiction
    · exact congrArg Sum.inl (hr.1 eq)
    · have := hr.2.2.1 x c; have := hp' c; omega
    · have := hr.2.2.1 y b; have := hp' b; omega
    · have := hp' b; have := hp' c
      have h := Nat.eq_of_mul_eq_mul_right hp
        (show (b.val + 1) * s.period = (c.val + 1) * s.period by omega)
      rw [show b = c from Fin.ext (Nat.succ.inj h)]
    · rw [show j = k from Fin.ext eq]
  -- Swap the two operations on the permanent lane.
  let f : s.Schedule := fun a x => 2 * t x + if a.val = lane x then 0 else 1
  have hl (x : s.Job) : lane x ≤ 1 := by rcases x with x | (b | j) <;> simp [lane]
  have hf : s.Legal f := by
    refine ⟨?_, ?_, ?_⟩
    · intro a x y h
      have := hl x; have := hl y
      apply unique <;> unfold f at h <;> split_ifs at h <;> omega
    · intro x
      have := hl x
      simp only [f, Fin.val_zero, Fin.val_one]; split_ifs <;> omega
    · intro i j k h a b
      have := hr.2.2.2 i j k
      simp only [f, t, lane]; split_ifs <;> omega
  have fin (x : s.Job) : s.finish f x = 2 * (t x + 1) ∧
      f 0 x + f 1 x + 3 = 2 * s.finish f x := by
    have := hl x
    simp only [finish, f, Fin.val_zero, Fin.val_one]; split_ifs <;> omega
  have hn (x : s.Job) := And.intro (show s.finish f x ≤ 2 * s.ticks by
    rw [(fin x).1]; have := lt x; omega) (fin x).2
  refine s.feasible_iff.mpr ⟨f, hf, s.cost_of_tight hs f hf ?_ hn⟩
  refine ⟨fun i j => ⟨?_, (hn _).1⟩, fun b => ?_, fun j => (fin _).1⟩
  · have e := hr.2.2.2 i (Fin.castAdd (s.half i) j) (Fin.natAdd (s.half i) j)
    rw [(fin _).1, (fin _).1]
    simp only [t, first, last, Fin.val_natAdd, Fin.val_castAdd] at e ⊢
    omega
  · rw [(fin _).1, mul_assoc 2 (b.val + 1)]
    have := hp' b
    dsimp only [t]; omega

/-! ### Packing the chains in the gaps between separators -/

private def Packing : Prop :=
  ∃ bin : s.Item → Fin s.p, ∀ b, (∑ i ∈ univ.filter (fun i => bin i = b), s.half i) = s.width

private theorem packing_of_placement (hs : ∑ i, s.half i = s.p * s.width)
    (hp : ∀ i, 0 < s.half i) (r : s.Part → ℕ) (hr : s.Placement r) : s.Packing := by
  have hd : 0 < s.period := by unfold period; omega
  let zero (i : s.Item) : s.Pos i := ⟨0, by have := hp i; omega⟩
  let start (i : s.Item) := r ⟨i, zero i⟩
  let bin (i : s.Item) : Fin s.p := ⟨start i / s.period,
    (Nat.div_lt_iff_lt_mul hd).mpr (hr.2.1 _)⟩
  have base (i : s.Item) : (bin i).val * s.period ≤ start i := Nat.div_mul_le_self _ _
  have in_bin (i : s.Item) (j : s.Pos i) : r ⟨i, j⟩ = start i + j.val := by
    simpa [start, zero] using hr.2.2.2 i j (zero i)
  have stop (i : s.Item) :
      start i + (s.half i + s.half i) ≤ (bin i).val * s.period + 2 * s.width := by
    have lt : start i < ((bin i).val + 1) * s.period :=
      (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul] at lt
    by_contra! h
    let k := (bin i).val * s.period + 2 * s.width - start i
    have per : s.period = 2 * s.width + 1 := rfl
    have hk : k < s.half i + s.half i := by unfold k; omega
    apply hr.2.2.1 ⟨i, ⟨k, hk⟩⟩ (bin i)
    rw [in_bin, Nat.succ_mul]
    dsimp only [k]; omega
  have cap (b : Fin s.p) : (∑ i ∈ univ.filter (fun i => bin i = b), s.half i) ≤ s.width := by
    let A := univ.filter fun i => bin i = b
    have sub : Set.MapsTo r (A.sigma fun i => (univ : Finset (s.Pos i)))
        (Ico (b.val * s.period) (b.val * s.period + 2 * s.width) : Finset ℕ) := by
      rintro ⟨i, j⟩ h
      have e : bin i = b := (mem_filter.mp (mem_sigma.mp h).1).2
      apply mem_Ico.mpr
      rw [← e, in_bin]
      have := base i; have := stop i; have := j.isLt; omega
    have card := card_le_card_of_injOn r sub hr.1.injOn
    simp only [card_sigma, card_univ, Pos, Fintype.card_fin, sum_add_distrib, Nat.card_Ico,
      Nat.add_sub_cancel_left, A] at card
    omega
  refine ⟨bin, fun b => (sum_eq_sum_iff_of_le (s := univ) (fun b _ => cap b)).mp ?_ b (mem_univ b)⟩
  rw [sum_fiberwise, hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private theorem placement_of_packing (h : s.Packing) : ∃ r, s.Placement r := by
  obtain ⟨bin, full⟩ := h
  let before (i : s.Item) := univ.filter fun j => bin j = bin i ∧ j < i
  let off (i : s.Item) := ∑ j ∈ before i, s.half j
  have offset (i : s.Item) (A : Finset s.Item) (hi : i ∈ A) (sub : before i ⊆ A) :
      off i + s.half i ≤ ∑ j ∈ A, s.half j := by
    have hi' : i ∉ before i := by simp [before]
    rw [add_comm, show s.half i + off i = ∑ j ∈ insert i (before i), s.half j from
      (sum_insert hi').symm]
    exact sum_le_sum_of_subset (insert_subset hi sub)
  have cap (i : s.Item) : off i + s.half i ≤ s.width := by
    rw [← full (bin i)]
    exact offset i _ (by simp) fun j h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
  have order {i j : s.Item} (e : bin i = bin j) (lt : i < j) : off i + s.half i ≤ off j := by
    apply offset i (before j) (mem_filter.mpr ⟨mem_univ _, e, lt⟩)
    intro a ha
    obtain ⟨_, he, hl⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_univ _, he.trans e, hl.trans lt⟩
  let r (x : s.Part) := (bin x.1).val * s.period + 2 * off x.1 + x.2.val
  have limits (x : s.Part) : (bin x.1).val * s.period ≤ r x ∧
      r x + 1 < ((bin x.1).val + 1) * s.period := by
    have := cap x.1; have := x.2.isLt
    rw [Nat.succ_mul]
    unfold r period; omega
  have div (x : s.Part) : r x / s.period = (bin x.1).val :=
    Nat.div_eq_of_lt_le (limits x).1 (Nat.lt_of_succ_lt (limits x).2)
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ ⟨k, l⟩ e
    have he : bin i = bin k := Fin.ext ((div ⟨i, j⟩).symm.trans (e ▸ div ⟨k, l⟩))
    dsimp only [r] at e
    rw [he] at e
    rcases lt_trichotomy i k with h | rfl | h
    · have := order he h; have := j.isLt; omega
    · rw [show j = l from Fin.ext (by omega)]
    · have := order he.symm h; have := l.isLt; omega
  · intro x
    have := (limits x).2
    exact Nat.lt_of_succ_lt (lt_of_lt_of_le this (Nat.mul_le_mul_right _ (bin x.1).isLt))
  · intro x b e
    have := (limits x).2
    have := (limits x).1
    rcases le_or_gt (bin x.1).val b.val with h | h
    · have := Nat.mul_le_mul_right s.period (show (bin x.1).val + 1 ≤ b.val + 1 by omega)
      omega
    · have := Nat.mul_le_mul_right s.period (show b.val + 1 ≤ (bin x.1).val by omega)
      omega
  · intro i j k
    dsimp only [r]; omega

private theorem feasible_iff_packing (hs : ∑ i, s.half i = s.p * s.width)
    (hp : ∀ i, 0 < s.half i) : O2UnitChainsTotalTardinessFeasible s.shop ↔ s.Packing := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := s.placement_of_feasible hs h
    exact s.packing_of_placement hs hp r hr
  · intro h
    obtain ⟨r, hr⟩ := s.placement_of_packing h
    exact s.feasible_of_placement hs r hr

end Plan

-- The common offset makes five items too long for any one bin.
private def calendar (p B : ℕ) (as : List ℕ) : Plan :=
  ⟨p, B + 4 * (B + 1), as.map fun a => a + (B + 1)⟩

private theorem calendar_iff (p B : ℕ) (as : List ℕ) (hlen : as.length = 4 * p)
    (hsum : as.sum = p * B) : O2UnitChainsTotalTardinessFeasible (calendar p B as).shop ↔
      ExactFourBin p B as := by
  let s := calendar p B as
  let e : Fin as.length ≃ s.Item := finCongr (List.length_map _).symm
  have val (i : Fin as.length) : s.half (e i) = as.get i + (B + 1) := by
    simp [s, Plan.half, calendar, e]
    rfl
  have hs : ∑ i, s.half i = s.p * s.width := by
    rw [← e.sum_comp, sum_congr rfl (fun i _ => val i), sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul, ← List.sum_ofFn, List.ofFn_get, hsum, hlen]
    change _ = p * (B + 4 * (B + 1))
    ring
  have hp (i : s.Item) : 0 < s.half i := by
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [val]; omega
  have fiber (g : s.Item → Fin p) (b : Fin p) :
      (∑ i ∈ univ.filter (fun i => g i = b), s.half i) =
        (∑ i ∈ univ.filter (fun i => g (e i) = b), as.get i) +
        (univ.filter fun i => g (e i) = b).card * (B + 1) := by
    rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib, sum_filter, sum_filter]
    exact (Fintype.sum_equiv e _ _ fun i => by rw [val]).symm
  rw [s.feasible_iff_packing hs hp]
  constructor
  · rintro ⟨g, hg⟩
    let f : Fin as.length → Fin p := g ∘ e
    have he (b : Fin p) : (∑ i ∈ univ.filter (fun i => f i = b), as.get i) +
        (univ.filter fun i => f i = b).card * (B + 1) = B + 4 * (B + 1) :=
      (fiber g b).symm.trans (hg b)
    have le (b : Fin p) : (univ.filter fun i => f i = b).card ≤ 4 := by
      have := he b
      by_contra! h
      have := Nat.mul_le_mul_right (B + 1) (show 5 ≤ _ from h)
      omega
    have eq (b : Fin p) : (univ.filter fun i => f i = b).card = 4 := by
      refine (sum_eq_sum_iff_of_le (s := univ) (fun b _ => le b)).mp ?_ b (mem_univ b)
      have total := sum_fiberwise univ f (fun _ => (1 : ℕ))
      simpa [hlen, mul_comm] using total
    refine ⟨f, eq, fun b => ?_⟩
    have := he b
    rw [eq] at this
    omega
  · rintro ⟨f, hf, hg⟩
    refine ⟨f ∘ e.symm, fun b => ?_⟩
    change Fin p at b
    refine (fiber (f ∘ e.symm) b).trans ?_
    have eq : (fun i => (f ∘ e.symm) (e i)) = f := by funext i; simp
    have eq' (i : Fin as.length) : (f ∘ e.symm) (e i) = f i := congrFun eq i
    simp only [eq', hg, hf]
    rfl

/-! ### Coordinate counts for the three-coloring instance

Test the three projections against arbitrary functions. This gives the bounds and all
three multiplicities by specializing to indicator functions.
-/

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Edges := List (ℕ × ℕ)

private theorem blocks (m n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (m * n), f i) = ∑ j ∈ range m, ∑ k ∈ range n, f (j * n + k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem cyclic (m : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range m, f ((i + 1) % m)) = ∑ i ∈ range m, f i := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ, sum_range_succ' f, Nat.mod_self]
    congr 1
    exact sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (mem_range.mp hi))]

private theorem grid_sum {α : Type} (n m : ℕ) (z : ℕ → ℕ → α) (F : α → ℕ) :
    (((List.range n).flatMap (fun v => (List.range m).map (z v))).map F).sum =
      ∑ v ∈ range n, ∑ e ∈ range m, F (z v e) := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten]
  simp only [List.map_map, Function.comp_def, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]

private def score (f g h : ℕ → ℕ) (t : Triple) := f t.1 + g t.2.1 + h t.2.2

-- For each edge the two endpoints occupy the first two ports. The other vertices
-- occupy the remaining ports in order after the free port at offset two.
private theorem ports (n a b l c : ℕ) (ha : a < n) (hb : b < n) (hne : a ≠ b)
    (f g : ℕ → ℕ) :
    (∑ v ∈ range n, if v = a then f l + g (l + c) else if v = b then f (l + 1) + g (l + c)
      else f (l + 3 + dummyRank a b v) + g (l + 3 + dummyRank a b v)) =
      f l + f (l + 1) + 2 * g (l + c) +
        ∑ d ∈ range (n - 2), (f (l + 3 + d) + g (l + 3 + d)) := by
  let S := ((range n).erase a).erase b
  have mem (v : ℕ) : v ∈ S ↔ v ≠ b ∧ v ≠ a ∧ v < n := by simp [S]
  have am := mem_range.mpr ha
  have bm := mem_erase.mpr ⟨hne.symm, mem_range.mpr hb⟩
  have inj : Set.InjOn (dummyRank a b) S := by
    intro v hv w hw e
    obtain ⟨_, _, _⟩ := (mem v).mp hv
    obtain ⟨_, _, _⟩ := (mem w).mp hw
    unfold dummyRank at e; split_ifs at e <;> omega
  have image : S.image (dummyRank a b) = range (n - 2) := by
    apply eq_of_subset_of_card_le
    · intro d hd
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hd
      obtain ⟨_, _, _⟩ := (mem v).mp hv
      rw [mem_range]; unfold dummyRank; split_ifs <;> omega
    · rw [card_image_of_injOn inj, card_range]
      simp only [S, card_erase_of_mem bm, card_erase_of_mem am, card_range, Nat.sub_sub]
      exact le_rfl
  rw [← image, sum_image inj, ← add_sum_erase _ _ am, ← add_sum_erase _ _ bm]
  simp only [ite_eq_right hne.symm, ↓reduceIte]
  have u (v : ℕ) (hv : v ∈ S) := (mem v).mp hv
  rw [show 2 * g (l + c) = g (l + c) + g (l + c) from two_mul _]
  rw [← add_assoc, show f l + g (l + c) + (f (l + 1) + g (l + c)) =
      f l + f (l + 1) + (g (l + c) + g (l + c)) by omega]
  congr 1
  exact sum_congr rfl fun v hv => by rw [ite_eq_right (u v hv).2.1, ite_eq_right (u v hv).1]

private def weight (n m c : ℕ) (f g h : ℕ → ℕ) (e : ℕ) :=
  let l := 3 * n * m + e * (n + 1)
  2 * (∑ v ∈ range n, (f (3 * (e * n + v) + c) + g (3 * (e * n + v) + c) +
    h (3 * (e * n + v) + c))) +
    (f l + f (l + 1) + f (l + 2) + 3 * g (l + c) +
      (∑ d ∈ range (n - 2), (f (l + 3 + d) + g (l + 3 + d))) + ∑ v ∈ range (n + 1), h (l + v))

private theorem color_weight (n : ℕ) (es : Edges)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (c : ℕ) (f g h : ℕ → ℕ) :
    ((freeTriples n es.length c).map (score f g h)).sum +
      ((passTriples n es.length c).map (score f g h)).sum +
      ((absorbTriples n es.length c).map (score f g h)).sum +
      ((portTriples n es c).map (score f g h)).sum =
        ∑ e ∈ range es.length, weight n es.length c f g h e := by
  let m := es.length
  let x (v e : ℕ) := 3 * (e * n + v) + c
  let l (e : ℕ) := 3 * n * m + e * (n + 1)
  let P (v e : ℕ) :=
    let uv := es.getD e (0, 0)
    if v = uv.1 then f (l e) + g (l e + c)
    else if v = uv.2 then f (l e + 1) + g (l e + c)
    else f (l e + 3 + dummyRank uv.1 uv.2 v) + g (l e + 3 + dummyRank uv.1 uv.2 v)
  have abs : ((absorbTriples n m c).map (score f g h)).sum =
      ∑ e ∈ range m, ∑ v ∈ range n, (f (x v e) + g (x v e) + h (x v e)) := by
    unfold absorbTriples
    rw [grid_sum, sum_comm (s := range m)]
    apply sum_congr rfl
    intro v _
    simp only [score, x, sum_add_distrib]
    rw [cyclic m (fun e => g (3 * (e * n + v) + c))]
  have port : ((portTriples n es c).map (score f g h)).sum =
      ∑ e ∈ range m, ∑ v ∈ range n, (P v e + h (x v e)) := by
    unfold portTriples
    rw [grid_sum, sum_comm (s := range m)]
    refine sum_congr rfl fun v _ => sum_congr rfl fun e _ => ?_
    dsimp only [score, P, x, l, m]
    split_ifs <;> rfl
  unfold freeTriples passTriples
  rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, grid_sum,
    sum_comm (s := range n), abs, port, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he'
  have hi := mem_range.mp he'
  have hmem : es.getD e (0, 0) ∈ es := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨ha, hb, hn⟩ := he _ hmem
  have pp : (∑ v ∈ range n, P v e) = f (l e) + f (l e + 1) + 2 * g (l e + c) +
      ∑ d ∈ range (n - 2), (f (l e + 3 + d) + g (l e + 3 + d)) :=
    ports _ _ _ _ _ ha hb hn f g
  simp only [weight, Function.comp_apply, score, sum_add_distrib, pp]
  simp only [l, x, m]
  rw [sum_range_succ (fun v => h (3 * n * es.length + e * (n + 1) + v))]
  omega

private theorem sum_three (f : ℕ → ℕ) : (∑ i ∈ range 3, f i) = f 0 + f 1 + f 2 := by
  rw [sum_range_succ, sum_range_succ, sum_range_one]

private theorem edge_weight (n m e : ℕ) (hn : 3 ≤ n) (f g h : ℕ → ℕ) :
    weight n m 0 f g h e + weight n m 1 f g h e + weight n m 2 f g h e =
    let F := fun i => f i + g i + h i
    2 * (∑ v ∈ range n, ∑ c ∈ range 3, F ((e * n + v) * 3 + c)) +
      3 * ∑ v ∈ range (n + 1), F (3 * n * m + (e * (n + 1) + v)) := by
  have top (u : ℕ → ℕ) (b : ℕ) : (∑ v ∈ range (n + 1), u (b + v)) =
      u b + u (b + 1) + u (b + 2) + ∑ d ∈ range (n - 2), u (b + 3 + d) := by
    rw [show n + 1 = 3 + (n - 2) by omega, sum_range_add, sum_three]
    simp only [add_zero, add_assoc]
  dsimp only [weight]
  simp only [sum_three, mul_comm _ 3, ← add_assoc (3 * n * m), sum_add_distrib,
    top f, top g, add_zero]
  omega

private theorem coord_sum (n : ℕ) (es : Edges) (hn : 3 ≤ n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (f g h : ℕ → ℕ) :
    ((colorTriples n es).map (fun t => score f g h t)).sum =
      2 * (∑ i ∈ range (3 * n * es.length), (f i + g i + h i)) +
      3 * ∑ i ∈ range (es.length * (n + 1)),
        (f (3 * n * es.length + i) + g (3 * n * es.length + i) + h (3 * n * es.length + i)) := by
  have all : ((colorTriples n es).map (score f g h)).sum =
      ∑ e ∈ range es.length, (weight n es.length 0 f g h e + weight n es.length 1 f g h e +
        weight n es.length 2 f g h e) := by
    simp only [colorTriples, List.map_append, List.sum_append, sum_add_distrib,
      ← color_weight n es he]
    omega
  rw [all]
  have low (F : ℕ → ℕ) : (∑ i ∈ range (3 * n * es.length), F i) =
      ∑ e ∈ range es.length, ∑ v ∈ range n, ∑ c ∈ range 3, F ((e * n + v) * 3 + c) := by
    rw [show 3 * n * es.length = es.length * n * 3 by ring, blocks, blocks]
  rw [low, blocks es.length (n + 1), mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => edge_weight _ _ _ hn f g h

private theorem count_coord (ts : List Triple) (u : Triple → ℕ) (q cut k : ℕ)
    (hq : q = cut + k)
    (sum : ∀ f : ℕ → ℕ, (ts.map (fun t => f (u t))).sum =
      2 * (∑ i ∈ range cut, f i) + 3 * ∑ i ∈ range k, f (cut + i)) :
    (∀ t ∈ ts, u t < q) ∧
    ∀ i < q, (ts.filter fun t => decide (u t = i)).length = if i < cut then 2 else 3 := by
  have counts (i : ℕ) : (ts.filter fun t => decide (u t = i)).length =
      if i < cut then 2 else if i < q then 3 else 0 := by
    let f (a : ℕ) := if a = i then 1 else 0
    have count (l : List Triple) : (l.filter fun t => decide (u t = i)).length =
        (l.map fun t => f (u t)).sum := by
      induction l with
      | nil => rfl
      | cons a l ih => by_cases h : u a = i <;> simp [h, ih, f, add_comm]
    have one (n : ℕ) : (∑ a ∈ range n, f a) = if i < n then 1 else 0 := by simp [f]
    have eq := one q
    rw [hq, sum_range_add, one] at eq
    rw [count, sum f, one]
    split_ifs at * <;> omega
  constructor
  · intro t ht
    have hm : t ∈ ts.filter (fun x => decide (u x = u t)) := List.mem_filter.mpr ⟨ht, by simp⟩
    have h := List.length_pos_of_mem hm
    rw [counts] at h
    split_ifs at h <;> omega
  · intro i hi
    rw [counts, ite_eq_left hi]

private def fromGraph (n : ℕ) (es : Edges) : Plan :=
  calendar (colorTriples n es).length (binTarget ((4 * n + 1) * es.length)) (colorItems n es)

private theorem graph_iff (n : ℕ) (es : Edges) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (fromGraph n es).sizes.sum = (fromGraph n es).p * (fromGraph n es).width ∧
      ((edgeGraph n es).Colorable 3 ↔
        O2UnitChainsTotalTardinessFeasible (fromGraph n es).shop) := by
  let ts := colorTriples n es
  let q := (4 * n + 1) * es.length
  let cut := 3 * n * es.length
  have eq : q = cut + es.length * (n + 1) := by unfold q cut; ring
  have hq : 1 ≤ q := Nat.mul_pos (by omega) hm
  have hcut : cut ≤ q := by omega
  have hx := count_coord ts Prod.fst q cut _ eq (fun f => by
    simpa only [score, add_zero] using coord_sum n es hn he f (fun _ => 0) (fun _ => 0))
  have hy := count_coord ts (·.2.1) q cut _ eq (fun g => by
    simpa only [score, zero_add, add_zero] using coord_sum n es hn he (fun _ => 0) g (fun _ => 0))
  have hz := count_coord ts (·.2.2) q cut _ eq (fun h => by
    simpa only [score, zero_add] using coord_sum n es hn he (fun _ => 0) (fun _ => 0) h)
  have hw (t : Triple) (ht : t ∈ ts) := And.intro (hx.1 t ht) (And.intro (hy.1 t ht) (hz.1 t ht))
  have hp : ts.length = 3 * q - cut := by
    have length := coord_sum n es hn he (fun _ => 1) (fun _ => 0) (fun _ => 0)
    simp only [score, add_zero, Plan.map_sum, sum_const, card_univ, Fintype.card_fin,
      card_range, smul_eq_mul, mul_one] at length
    unfold ts cut at *
    omega
  have hl := fourBinItems_length_and_pos q cut ts hq hcut hp
  have hs := fourBinItems_sum q cut ts hq hcut hp hw hx.2 hy.2 hz.2
  constructor
  · change ((fourBinItems q cut ts).map fun a => a + (binTarget q + 1)).sum =
      ts.length * (binTarget q + 4 * (binTarget q + 1))
    rw [List.sum_map_add, show (fourBinItems q cut ts).map (fun a => a) = _ from
      List.map_id (fourBinItems q cut ts), hs, Plan.map_sum, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, hl.1]
    ring
  exact (colorable_iff_threeDM n es hn hm he).trans
    ((threeDM_iff_exactFourBin q cut ts hq hw hx.2 hy.2 hz.2).trans
      (calendar_iff ts.length (binTarget q) (colorItems n es) hl.1 hs).symm)

/-! ### Polynomial-time enumeration

In addition to computing a binary number, keep track of when its entire range can be
emitted in polynomial time. This property is preserved by addition and multiplication.
In the inner loop over item sizes, cap the range by the calendar length: a binary size
in isolation need not have a polynomial-length expansion.
-/

section Enumeration

variable {α : Type} [BitstringEncoding α] {u v : α → ℕ}

private def Enumerable (u : α → ℕ) := PolyRaw (fun a => List.range (u a))

private theorem Enumerable.num (hu : Enumerable u) : PolyRaw u :=
  (PolyRaw.comp hu PolyRaw.length).congr fun _ => List.length_range

private theorem Enumerable.const (n : ℕ) : Enumerable (fun _ : α => n) :=
  PolyRaw.const (List.range n)

private theorem Enumerable.add (hu : Enumerable u) (hv : Enumerable v) :
    Enumerable fun a => u a + v a :=
  ((PolyRaw.append hu hv).comp PolyRaw.rangeLength).congr fun a => by simp

private theorem Enumerable.mul (hu : Enumerable u) (hv : Enumerable v) :
    Enumerable fun a => u a * v a := by
  have prod := PolyRaw.listFlatMap (f := fun a _ => List.range (v a)) hu (PolyRaw.fst.comp hv)
  exact (prod.comp PolyRaw.rangeLength).congr fun a => by
    simp [List.length_flatMap]

private theorem Enumerable.cap (hu : Enumerable u) (hv : PolyRaw v) :
    Enumerable fun a => min (v a) (u a) := by
  have keep (n k : ℕ) : ((List.range n).flatMap fun i => if i < k then [i] else []) =
      List.range (min k n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      by_cases h : n < k
      · rw [min_eq_right h.le, min_eq_right h, List.range_succ]; simp [h]
      · rw [min_eq_left (by omega), min_eq_left (by omega)]; simp [h]
  refine (PolyRaw.listFlatMap (f := fun a i => if i < v a then [i] else []) hu ?_).congr
    fun a => keep _ _
  have cmp : PolyRaw (fun x : α × ℕ => decide (x.2 < v x.1)) :=
    (PolyRaw.snd.pair (PolyRaw.fst.comp hv)).comp PolyRaw.natLt
  exact (cmp.ite PolyRaw.snd.singleton PolyRaw.nil).congr fun x => by simp

private theorem Enumerable.pred (hu : Enumerable u) : Enumerable fun a => u a - 1 :=
  PolyRaw.congr (hu.cap (hu.num.natSub (.const 1))) fun a => by simp

private theorem Enumerable.left {β : Type} [BitstringEncoding β] (hu : Enumerable u) :
    Enumerable fun a : α × β => u a.1 := PolyRaw.fst.comp hu

private theorem Enumerable.target (hu : Enumerable u) : Enumerable fun a => binTarget (u a) := by
  have r := (Enumerable.const 4).mul hu
  have q := hu.pred
  have t := (Enumerable.const 9).mul r
  have x := (Enumerable.const 85).mul ((Enumerable.const 9).mul ((r.mul r).mul r))
  have y := q.mul ((Enumerable.const 9).mul (r.mul r))
  simpa only [binTarget, binVal, pow_succ, pow_zero, one_mul] using
    ((((x.add y).add (q.mul t)).add (q.mul (.const 9))).add (.const 5))

-- The sum fold increases the binary accumulator length by at most the length of the
-- next list entry's frame. See also the sum fold in GraphPartitioningHardness.
private theorem poly_sum : PolyRaw fun l : List ℕ => l.sum := by
  have size (c a : ℕ) : (c + a).size ≤ c.size + a.size + 1 := by
    rw [Nat.size_le, pow_succ]
    have h₁ := Nat.lt_size_self c
    have h₂ := Nat.lt_size_self a
    have h₃ : 2 ^ c.size ≤ (2 : ℕ) ^ (c.size + a.size) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h₄ : 2 ^ a.size ≤ (2 : ℕ) ^ (c.size + a.size) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have bound (l : List ℕ) (c : ℕ) : (l.foldl (· + ·) c).size ≤ c.size + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih =>
      have h := size c a
      have ih' := ih (c + a)
      rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode]
      omega
  have fold := PolyRaw.foldl BinaryNatArith.natAdd_raw Polynomial.X fun c l => by
    simp only [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    have := bound l c
    omega
  exact (((PolyRaw.const 0).pair PolyRaw.id).comp fold).congr fun l => by simp [List.sum_eq_foldl]

private theorem poly_arcs : PolyRaw Plan.arcs := by
  unfold Plan.arcs
  exact PolyRaw.listFlatMapIdx PolyRaw.id (PolyRaw.ite (PolyRaw.snd_fst.comp PolyRaw.snd)
    (PolyRaw.snd_snd.pair (PolyRaw.snd_snd.comp PolyRaw.succ)).singleton PolyRaw.nil)

private def cappedShop (s : Plan) : F3UnitChainsLateJobsInstance :=
  let cap := fun h => min h s.ticks
  ({ s with sizes := s.sizes.map cap } : Plan).shop

private theorem capped_eq (s : Plan) (hs : s.sizes.sum = s.p * s.width) :
    cappedShop s = s.shop := by
  have hmap : (s.sizes.map fun h => min h s.ticks) = s.sizes := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro h hh
    apply min_eq_left
    have le : h ≤ s.sizes.sum := by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hh
      have sum : s.sizes.sum = ∑ j, s.sizes.get j := by rw [← List.sum_ofFn, List.ofFn_get]
      rw [sum]
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact le.trans (hs.trans_le (Nat.mul_le_mul_left _ (by unfold Plan.period; omega)))
  simp only [cappedShop, hmap]

private theorem poly_shop (s : α → Plan) (hp : Enumerable fun a => (s a).p)
    (hw : Enumerable fun a => (s a).width) (hs : PolyRaw fun a => (s a).sizes) :
    PolyRaw fun a => cappedShop (s a) := by
  have hd : Enumerable fun a => (s a).period := ((Enumerable.const 2).mul hw).add (.const 1)
  have ht : Enumerable fun a => (s a).ticks := hp.mul hd
  have hi : PolyRaw (fun x : α × ℕ => x.2) := PolyRaw.snd
  have hcap : Enumerable (fun x : α × ℕ => min x.2 (s x.1).ticks) := ht.left.cap hi
  have hdates : PolyRaw (fun x : α × ℕ => (s x.1).chain (min x.2 (s x.1).ticks)) := by
    let β := (α × ℕ) × ℕ
    have j : PolyRaw (fun x : β => x.2) := PolyRaw.snd
    have k : PolyRaw (fun x : β => min x.1.2 (s x.1.1).ticks) := PolyRaw.fst.comp hcap.num
    have t : PolyRaw (fun x : β => (s x.1.1).ticks) := PolyRaw.fst.comp (PolyRaw.fst.comp ht.num)
    unfold Plan.chain
    refine PolyRaw.listMap (hcap.add hcap) (PolyRaw.pair ?_ ?_)
    · exact (((j.pair k).comp PolyRaw.natLt).ite ((PolyRaw.const 2).natMul t) (.const 0)).congr
        fun _ => by simp
    · exact ((j.comp PolyRaw.succ).pair (k.natAdd k)).comp PolyRaw.natLt
  let cropped (a : α) := { s a with sizes := (s a).sizes.map fun h => min h (s a).ticks }
  have rows : PolyRaw fun a => (cropped a).rows := by
    have chain := PolyRaw.listFlatMap (f := fun a h => (s a).chain (min h (s a).ticks)) hs hdates
    have due := (PolyRaw.const 2).natMul (hi.comp PolyRaw.succ)
    have sep := PolyRaw.listMap (f := fun a i => (2 * (i + 1) * (s a).period, false)) hp
      ((due.natMul (PolyRaw.fst.comp hd.num)).pair (.const false))
    have fill := PolyRaw.listMap (f := fun _ i => (2 * (i + 1), false)) ht (due.pair (.const false))
    exact (chain.append (sep.append fill)).congr fun a => by
      simp only [cropped, Plan.rows, List.flatMap_map]
      rfl
  have bound : PolyRaw fun a => (cropped a).bound := by
    have tri {f : α → ℕ} (h : PolyRaw f) := h.natMul (h.natAdd (.const 1))
    have squares := PolyRaw.listMap (f := fun a h => min h (s a).ticks * min h (s a).ticks) hs
      (hcap.num.natMul hcap.num)
    have extra := (PolyRaw.const 2).natMul (squares.comp poly_sum)
    refine ((((tri ht.num).natSub ((tri hp.num).natMul hd.num)).natAdd extra).natDiv
      (.const 2)).congr fun a => ?_
    simp only [cropped, Plan.bound, List.map_map]
    rfl
  exact (PolyRaw.listMap (f := fun _ => Prod.fst) rows PolyRaw.snd_fst).pair
    ((rows.comp poly_arcs).pair bound)

private theorem poly_val {q a b c d e : α → ℕ} (hq : PolyRaw q) (ha : PolyRaw a) (hb : PolyRaw b)
    (hc : PolyRaw c) (hd : PolyRaw d) (he : PolyRaw e) :
    PolyRaw (fun x => binVal (q x) (a x) (b x) (c x) (d x) (e x)) := by
  have r := (PolyRaw.const 4).natMul hq
  have r₂ := r.natMul r
  have t {f : α → ℕ} (hf : PolyRaw f) := (PolyRaw.const 9).natMul hf
  simpa only [binVal, pow_succ, pow_zero, one_mul] using
    ((((ha.natMul (t (r₂.natMul r))).natAdd (hb.natMul (t r₂))).natAdd
      (hc.natMul (t r))).natAdd (hd.natMul (.const 9))).natAdd he

private theorem poly_items {q cut : α → ℕ} {ts : α → List Triple} (hq : Enumerable q)
    (hc : PolyRaw cut) (ht : PolyRaw ts) : PolyRaw fun a => fourBinItems (q a) (cut a) (ts a) := by
  have Q : PolyRaw (fun p : α × ℕ => q p.1) := PolyRaw.fst.comp hq.num
  have i : PolyRaw (fun p : α × ℕ => p.2) := PolyRaw.snd
  have j := (Q.natSub (.const 1)).natSub i
  have cmp := (i.pair (PolyRaw.fst.comp hc)).comp PolyRaw.natLt
  have emit {f g : α → ℕ → ℕ} (hf : PolyRaw (fun p : α × ℕ => f p.1 p.2))
      (hg : PolyRaw (fun p : α × ℕ => g p.1 p.2)) :
      PolyRaw (fun a => (List.range (q a)).flatMap fun k =>
        if k < cut a then [f a k, g a k] else [f a k, g a k, g a k]) := by
    refine PolyRaw.listFlatMap hq ?_
    exact (cmp.ite (hf.cons hg.singleton) (hf.cons (hg.cons hg.singleton))).congr fun _ => by simp
  have x : PolyRaw (fun a => xItems (q a) (cut a)) := by
    unfold xItems
    exact emit (poly_val Q (.const 1) (.const 0) (.const 0) j (.const 2))
      (poly_val Q (.const 1) (.const 0) (.const 0) j (.const 1))
  have y : PolyRaw (fun a => yItems (q a) (cut a)) := by
    unfold yItems
    exact emit (poly_val Q (.const 4) (.const 0) j (.const 0) (.const 2))
      (poly_val Q (.const 4) (.const 0) j (.const 0) (.const 1))
  have z : PolyRaw (fun a => zItems (q a) (cut a)) := by
    unfold zItems
    exact emit (poly_val Q (.const 16) j (.const 0) (.const 0) (.const 0))
      (poly_val Q (.const 16) j (.const 0) (.const 0) (.const 2))
  have t : PolyRaw (fun a => tItems (q a) (ts a)) := by
    unfold tItems
    exact PolyRaw.listMap ht (poly_val (PolyRaw.fst.comp hq.num) (.const 64)
      (PolyRaw.snd_snd.comp PolyRaw.snd) (PolyRaw.snd_snd.comp PolyRaw.fst) PolyRaw.snd_fst
      (.const 1))
  exact ((x.append y).append z).append t

end Enumeration

/-! ### Compiling the coloring gadget

As in `ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets`, frame the unary vertex
and endpoint runs, then use indexed maps to supply each port with its edge's endpoints.
-/

private abbrev GraphData := List Bool × Edges
private abbrev Cell := (GraphData × ℕ) × (ℕ × ℕ) × ℕ

private theorem poly_triples : PolyRaw fun a : GraphData => colorTriples a.1.length a.2 := by
  have grid (F : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ → Triple)
      (h : PolyRaw fun x : Cell => F x.1.1.1.length x.1.1.2.length x.1.2 x.2.2 x.2.1) :
      PolyRaw (fun a : GraphData => (List.range a.1.length).flatMap fun v =>
        (List.range a.2.length).map fun i => F a.1.length a.2.length v i (a.2.getD i (0, 0))) := by
    have aux : PolyRaw (fun a : GraphData => (List.range a.1.length).flatMap fun v =>
        a.2.zipIdx.map fun x => F a.1.length a.2.length v x.2 x.1) := by
      exact PolyRaw.listFlatMap (PolyRaw.fst.comp PolyRaw.rangeLength)
        (PolyRaw.listMapIdx (PolyRaw.fst.comp PolyRaw.snd) h)
    refine aux.congr fun a => ?_
    congr 1
    funext v
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < a.2.length := by simpa using hi
    simp [List.getElem?_eq_getElem hi']
  have n : PolyRaw fun x : Cell => x.1.1.1.length :=
    PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.length))
  have m : PolyRaw fun x : Cell => x.1.1.2.length :=
    PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.length))
  have v : PolyRaw fun x : Cell => x.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have i : PolyRaw fun x : Cell => x.2.2 := PolyRaw.snd_snd
  have l := (((PolyRaw.const 3).natMul n).natMul m).natAdd (i.natMul (n.natAdd (.const 1)))
  have all (c : ℕ) :
      PolyRaw (fun a : GraphData => freeTriples a.1.length a.2.length c) ∧
      PolyRaw (fun a : GraphData => passTriples a.1.length a.2.length c) ∧
      PolyRaw (fun a : GraphData => absorbTriples a.1.length a.2.length c) ∧
      PolyRaw (fun a : GraphData => portTriples a.1.length a.2 c) := by
    have low {e : Cell → ℕ} (he : PolyRaw e) :=
      ((PolyRaw.const 3).natMul ((he.natMul n).natAdd v)).natAdd (.const c)
    have z := low i
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold freeTriples
      refine PolyRaw.listMap (PolyRaw.snd.comp PolyRaw.rangeLength) ?_
      have a : PolyRaw (fun x : GraphData × ℕ => x.1.1.length) :=
        PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.length)
      have b : PolyRaw (fun x : GraphData × ℕ => x.1.2.length) :=
        PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.length)
      have d := (((PolyRaw.const 3).natMul a).natMul b).natAdd
        (PolyRaw.snd.natMul (a.natAdd (.const 1)))
      exact (d.natAdd (.const 2)).pair ((d.natAdd (.const c)).pair (d.natAdd a))
    · exact grid (fun n m v i _ => (3 * (i * n + v) + c, 3 * (i * n + v) + c,
        3 * n * m + i * (n + 1) + v)) (z.pair (z.pair (l.natAdd v)))
    · have next := ((i.comp PolyRaw.succ).pair m).comp BinaryNatArith.natMod_raw
      exact grid (fun n m v i _ => (3 * (i * n + v) + c, 3 * (((i + 1) % m) * n + v) + c,
        3 * (i * n + v) + c)) (z.pair ((low next).pair z))
    · apply grid (fun n m v i e =>
        let L := 3 * n * m + i * (n + 1)
        let Z := 3 * (i * n + v) + c
        let D := L + 3 + dummyRank e.1 e.2 v
        if v = e.1 then (L, L + c, Z) else if v = e.2 then (L + 1, L + c, Z) else (D, D, Z))
      have a : PolyRaw (fun x : Cell => x.2.1.1) := PolyRaw.snd_fst.comp PolyRaw.fst
      have b : PolyRaw (fun x : Cell => x.2.1.2) := PolyRaw.snd_fst.comp PolyRaw.snd
      have bit {u : Cell → ℕ} (hu : PolyRaw u) :
          PolyRaw (fun x => if u x < x.1.2 then 1 else 0) :=
        (((hu.pair v).comp PolyRaw.natLt).ite (.const 1) (.const 0)).congr fun x => by simp
      have d := (l.natAdd (.const 3)).natAdd ((v.natSub (bit a)).natSub (bit b))
      have yz := (l.natAdd (.const c)).pair z
      have right := ((v.pair b).comp PolyRaw.natEq).ite ((l.natAdd (.const 1)).pair yz)
        (d.pair (d.pair z))
      exact (((v.pair a).comp PolyRaw.natEq).ite (l.pair yz) right).congr fun x => by
        simp only [decide_eq_true_eq, dummyRank]
  have colors {f : ℕ → GraphData → List Triple} (hf : ∀ c, PolyRaw (f c)) :=
    ((hf 0).append (hf 1)).append (hf 2)
  exact (((colors (fun c => (all c).1)).append (colors (fun c => (all c).2.1))).append
    (colors (fun c => (all c).2.2.1))).append (colors (fun c => (all c).2.2.2))

private theorem poly_calendar {α : Type} [BitstringEncoding α] {p B : α → ℕ} {as : α → List ℕ}
    (hp : Enumerable p) (hB : Enumerable B) (hs : PolyRaw as) :
    PolyRaw (fun a => cappedShop (calendar (p a) (B a) (as a))) := by
  have shift := hB.add (.const 1)
  refine poly_shop (fun a => calendar (p a) (B a) (as a)) hp
    (hB.add ((Enumerable.const 4).mul shift)) ?_
  exact PolyRaw.listMap (f := fun a i => i + (B a + 1)) hs
    (PolyRaw.snd.natAdd (PolyRaw.fst.comp shift.num))

private theorem poly_graph :
    PolyRaw (fun a : GraphData => cappedShop (fromGraph a.1.length a.2)) := by
  have n : Enumerable (fun a : GraphData => a.1.length) := PolyRaw.fst.comp PolyRaw.rangeLength
  have m : Enumerable (fun a : GraphData => a.2.length) := PolyRaw.snd.comp PolyRaw.rangeLength
  have q := (((Enumerable.const 4).mul n).add (.const 1)).mul m
  have cut := ((PolyRaw.const 3).natMul n.num).natMul m.num
  have p : Enumerable (fun a : GraphData => (colorTriples a.1.length a.2).length) :=
    poly_triples.comp PolyRaw.rangeLength
  exact poly_calendar p q.target (poly_items q cut poly_triples)

-- A vertex-count run and a second endpoint need one frame. A first endpoint is nested
-- one frame deeper. Each false bit terminates one run.
private def frame : Option Bool → Bool → Option Bool × List Bool
  | some true, true => (some true, List.replicate 11 true ++ [false])
  | s, true => (s, List.replicate 5 true ++ [false])
  | some true, false => (some false, [true, false])
  | _, false => (some true, [false])

private def unary (n : ℕ) := List.replicate n true

private def tallies (n : ℕ) (es : Edges) :=
  (unary n, es.map fun e => (unary e.1, unary e.2))

open StreamScan in
private theorem scan_graph (n : ℕ) (es : Edges) :
    scan frame (fun _ => []) none (encodeE n es) = bitEncode (tallies n es) := by
  let read := scan frame (fun _ => [])
  have run (s : Option Bool) (hs : s ≠ some true) (k : ℕ) (r : List Bool) :
      read s (unary k ++ false :: r) = delimit (bitEncode (unary k)) ++ read (some true) r := by
    induction k with
    | zero => rcases s with _ | (_ | _) <;> first | rfl | contradiction
    | succ k ih =>
      rw [show unary (k + 1) = true :: unary k from List.replicate_succ,
        List.cons_append, PolyRaw.encode_cons, PolyRaw.encode_bool]
      rcases s with _ | (_ | _) <;> first | contradiction |
        exact congrArg (fun l => (List.replicate 5 true ++ [false]) ++ l) ih
  have pair (a b : ℕ) (r : List Bool) :
      read (some true) (unary a ++ false :: (unary b ++ false :: r)) =
        delimit (bitEncode (unary a, unary b)) ++ read (some true) r := by
    rw [PolyRaw.encode_pair]
    induction a with
    | zero => exact congrArg ([true, false] ++ ·) (run (some false) (by decide) b r)
    | succ a ih =>
      rw [show unary (a + 1) = true :: unary a from List.replicate_succ,
        List.cons_append, PolyRaw.encode_cons, PolyRaw.encode_bool]
      exact congrArg (fun l => (List.replicate 11 true ++ [false]) ++ l) ih
  change read none (encodeE n es) = _
  rw [encodeE_eq, tallies, PolyRaw.encode_pair, ← show unary n = List.replicate n true from rfl,
    run none (by decide)]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, PolyRaw.encode_cons, ← ih]
    simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact pair e.1 e.2 _

private abbrev UnaryGraph := List Bool × List (List Bool × List Bool)

private def dataOf (a : UnaryGraph) : GraphData := (a.1, a.2.map fun e => (e.1.length, e.2.length))

private theorem poly_data : PolyRaw dataOf := by
  unfold dataOf
  refine PolyRaw.pair PolyRaw.fst (PolyRaw.listMap (f := fun _ (e : List Bool × List Bool) =>
    (e.1.length, e.2.length)) PolyRaw.snd ?_)
  exact (PolyRaw.snd_fst.comp PolyRaw.length).pair (PolyRaw.snd_snd.comp PolyRaw.length)

/-- **SAT reduces to OPEN SHOP `O2|p_ij=1;chains|ΣT_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003), as recorded in the Brucker-Knust
classification of scheduling problems. -/
public theorem satDec_polyManyOneRed_o2UnitChainsTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec o2UnitChainsTotalTardinessDec := by
  obtain ⟨emit, hpoly, encode⟩ := poly_data.comp poly_graph
  let read := StreamScan.scan frame (fun _ => []) none
  have correct (n : ℕ) (es : Edges) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
      (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
      col3Dec (encodeE n es) = o2UnitChainsTotalTardinessDec (emit (read (encodeE n es))) := by
    have data : dataOf (tallies n es) = (unary n, es) := by
      simp [dataOf, tallies, unary, List.map_map, Function.comp_def]
    obtain ⟨hs, iff⟩ := graph_iff n es hn hm he
    unfold read
    rw [scan_graph, encode, Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
    simp only [data, show (unary n).length = n from List.length_replicate, capped_eq _ hs,
      o2UnitChainsTotalTardinessDec, bitDecode_bitEncode, decide_eq_true_eq,
      Plan.wellFormed, true_and, ← iff]
    exact and_iff_right fun e h => ⟨(he e h).1, (he e h).2.1⟩
  refine ⟨emit ∘ read ∘ reduceCol, isPolyTime_reduceCol.comp
    ((StreamScan.polyScan frame (fun _ => []) none).comp hpoly), fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply]
  unfold reduceCol
  split
  · rename_i φ _
    have good := colGood_colSt φ
    apply correct _ _ good.three_le
    · rw [List.length_reverse]; exact List.length_pos_of_mem good.palette.1
    · simpa only [List.mem_reverse] using good.em_lt
  · unfold noCol
    exact correct _ _ (by decide) (by decide) (by decide)

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsTotalTardiness
