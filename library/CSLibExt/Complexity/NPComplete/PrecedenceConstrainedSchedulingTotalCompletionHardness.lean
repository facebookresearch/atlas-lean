/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingSatDecPolyManyOneRedPrecedenceConstrainedScheduling
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Intervals

/-!
# SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING with total completion time

This module proves that SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING with total completion
time, `P|prec;p_i=1|ΣC_i` (`satDec_polyManyOneRed_precedenceConstrainedSchedulingTotalCompletion`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance Task taskLength Prec running WellFormed
    PrecedenceConstrainedSchedulingFeasible precedenceConstrainedSchedulingDec)

-- The reduction follows the library's reduction from SAT to PRECEDENCE CONSTRAINED SCHEDULING
-- (deadline `D`) by a map to total completion time. A feasible schedule of `n` unit tasks can be
-- compressed to meet `D' = min D n`. The map puts a chain of `N = n D' + 1` unit tasks after every
-- original task and asks for total completion time at most `K = n D' + N D' + N (N + 1) / 2`:
-- the chain fits after a schedule that meets `D'`, and one late original task makes the chain
-- alone too expensive. The chain tasks come first in the task list, so that the original pairs are
-- shifted and stay in range exactly when they were, and `K = 0` when `D = 0`: the map keeps
-- well-formedness both ways.

/-! ### The instance map -/

/-- The deadline of a precedence-constrained scheduling instance, capped at its number of tasks. -/
@[expose] public def cap (i : PrecedenceConstrainedSchedulingInstance) : ℕ :=
  min i.2.2.2 i.1.length

-- The length of the added chain.
private def chain (i : PrecedenceConstrainedSchedulingInstance) : ℕ := i.1.length * cap i + 1

-- The pairs `(t + N, k)` that put every original task `t < n` before every chain task `k < N`.
private def crossPairs (n N : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun t => (List.range N).map fun k => (t + N, k)

-- The pairs `(k, l)` with `k < l < N` that order the chain.
private def chainPairs (N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun k => (List.range N).flatMap fun l => if k < l then [(k, l)] else []

-- The bound on the total completion time, and `0` when `D = 0`.
private def bound (i : PrecedenceConstrainedSchedulingInstance) : ℕ :=
  if 0 < i.2.2.2 then i.1.length * cap i + chain i * cap i + chain i * (chain i + 1) / 2 else 0

private def toTotal (i : PrecedenceConstrainedSchedulingInstance) :
    PrecedenceConstrainedSchedulingInstance :=
  ((List.range (chain i)).map (fun _ => 1) ++ i.1, i.2.1,
    i.2.2.1.map (fun p => (p.1 + chain i, p.2 + chain i)) ++ crossPairs i.1.length (chain i) ++
      chainPairs (chain i), bound i)

private theorem length_toTotal (i : PrecedenceConstrainedSchedulingInstance) :
    (toTotal i).1.length = chain i + i.1.length := by
  simp [toTotal]

private theorem mem_pairs_toTotal {i : PrecedenceConstrainedSchedulingInstance} {a b : ℕ} :
    (a, b) ∈ (toTotal i).2.2.1 ↔
      (chain i ≤ a ∧ chain i ≤ b ∧ (a - chain i, b - chain i) ∈ i.2.2.1) ∨
        (chain i ≤ a ∧ a < chain i + i.1.length ∧ b < chain i) ∨ (a < b ∧ b < chain i) := by
  simp only [toTotal, crossPairs, chainPairs, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range, List.mem_ite_nil_right, List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ((⟨p, hp, h1, h2⟩ | ⟨t, ht, k, hk, h1, h2⟩) | ⟨k, hk, l, hl, hkl, h1, h2⟩)
    · subst h1 h2
      exact Or.inl ⟨by omega, by omega, by simpa using hp⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro (⟨ha, hb, h⟩ | ⟨ha, ha', hb⟩ | ⟨hab, hb⟩)
    · exact Or.inl (Or.inl ⟨(a - chain i, b - chain i), h, by omega, by omega⟩)
    · exact Or.inl (Or.inr ⟨a - chain i, by omega, b, hb, by omega, rfl⟩)
    · exact Or.inr ⟨a, by omega, b, hb, hab, rfl, rfl⟩

private theorem taskLength_toTotal {i : PrecedenceConstrainedSchedulingInstance}
    (hl : ∀ l ∈ i.1, l = 1) (x : Task (toTotal i)) : taskLength (toTotal i) x = 1 := by
  have h : ∀ l ∈ (toTotal i).1, l = 1 := by
    intro l hl'
    simp only [toTotal, List.mem_append, List.mem_map, List.mem_range] at hl'
    rcases hl' with ⟨_, _, rfl⟩ | h
    · rfl
    · exact hl l h
  exact h _ (List.get_mem _ x)

/-! ### Well-formedness -/

private theorem wellFormed_toTotal_iff (i : PrecedenceConstrainedSchedulingInstance) :
    WellFormed (toTotal i) ↔ WellFormed i := by
  have hlen := length_toTotal i
  have hN : 0 < chain i := Nat.succ_pos _
  constructor
  · rintro ⟨hl, hm, hp, ho, hD⟩
    have hp' : ∀ p ∈ i.2.2.1, p.1 < i.1.length ∧ p.2 < i.1.length := fun p h => by
      have := hp (p.1 + chain i, p.2 + chain i)
        (mem_pairs_toTotal.mpr (Or.inl ⟨by omega, by omega, by simpa using h⟩))
      rw [hlen] at this
      omega
    let e : Task i → Task (toTotal i) := fun t => ⟨t.val + chain i, by rw [hlen]; omega⟩
    have he (t t' : Task i) : Prec i t t' ↔ Prec (toTotal i) (e t) (e t') := by
      change _ ↔ (t.val + chain i, t'.val + chain i) ∈ (toTotal i).2.2.1
      rw [mem_pairs_toTotal]
      simp only [Nat.add_sub_cancel, Prec]
      constructor
      · exact fun h => Or.inl ⟨by omega, by omega, h⟩
      · rintro (⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩) <;> first | exact h | omega
    refine ⟨fun l h => hl l (List.mem_append_right _ h), hm, hp', ?_, ?_⟩
    · exact { irrefl := fun a h => ho.irrefl (e a) ((he a a).mp h)
              trans := fun a b c hab hbc =>
                (he a c).mpr (ho.trans _ _ _ ((he a b).mp hab) ((he b c).mp hbc)) }
    · by_contra h
      simp [toTotal, bound, h] at hD
  · rintro ⟨hl, hm, hp, ho, hD⟩
    -- Positions of a listed pair of the image.
    have hin {a b : ℕ} (h : (a, b) ∈ (toTotal i).2.2.1) :
        a < chain i + i.1.length ∧ b < chain i + i.1.length := by
      rcases mem_pairs_toTotal.mp h with ⟨ha, hb, h⟩ | ⟨ha, ha', hb⟩ | ⟨hab, hb⟩
      · have := hp _ h
        simp only at this
        omega
      · omega
      · omega
    -- An original pair, shifted.
    have horig {a b : ℕ} (ha : chain i ≤ a) (hb : chain i ≤ b)
        (h : (a - chain i, b - chain i) ∈ i.2.2.1) :
        Prec i ⟨a - chain i, (hp _ h).1⟩ ⟨b - chain i, (hp _ h).2⟩ := h
    refine ⟨fun l h => ?_, hm, fun p h => ?_, ?_, ?_⟩
    · simp only [toTotal, List.mem_append, List.mem_map, List.mem_range] at h
      rcases h with ⟨_, _, rfl⟩ | h
      · rfl
      · exact hl l h
    · rw [hlen]
      exact hin h
    · refine { irrefl := fun a h => ?_, trans := fun a b c hab hbc => ?_ }
      · rcases mem_pairs_toTotal.mp h with ⟨ha, -, h⟩ | ⟨ha, -, hb⟩ | ⟨hab, -⟩
        · exact ho.irrefl _ (horig ha ha h)
        · omega
        · omega
      · change (a.val, c.val) ∈ (toTotal i).2.2.1
        rw [mem_pairs_toTotal]
        rcases mem_pairs_toTotal.mp hab with ⟨ha, hb, h⟩ | ⟨ha, ha', hb⟩ | ⟨hab', hb⟩ <;>
          rcases mem_pairs_toTotal.mp hbc with ⟨hb', hc, h'⟩ | ⟨hb', hb'', hc⟩ | ⟨hbc', hc⟩
        · exact Or.inl ⟨ha, hc, ho.trans _ _ _ (horig ha hb h) (horig hb' hc h')⟩
        · have := (hp _ h).1
          simp only at this
          exact Or.inr (Or.inl ⟨ha, by omega, hc⟩)
        · omega
        · omega
        · omega
        · exact Or.inr (Or.inl ⟨ha, ha', by omega⟩)
        · omega
        · omega
        · exact Or.inr (Or.inr ⟨by omega, hc⟩)
    · have hpos : 0 < chain i * (chain i + 1) / 2 :=
        Nat.div_pos (Nat.le_trans (by omega) (Nat.mul_le_mul hN (Nat.succ_le_succ hN)))
          two_pos
      simp only [toTotal, bound, ite_eq_left hD]
      omega

/-! ### Compressing a schedule -/

/-- If a precedence-constrained instance with unit tasks is feasible, it admits a schedule
respecting the processor and precedence constraints and finishing by the capped deadline. -/
public theorem compress {i : PrecedenceConstrainedSchedulingInstance}
    (hl : ∀ l ∈ i.1, l = 1) (hf : PrecedenceConstrainedSchedulingFeasible i) :
    ∃ σ : Task i → ℕ, (∀ u, (running i σ u).card ≤ i.2.1) ∧ (∀ t, σ t + 1 ≤ cap i) ∧
      ∀ t t', Prec i t t' → σ t + 1 ≤ σ t' := by
  classical
  obtain ⟨τ, hcap, hdl, hprec⟩ := hf
  have hunit (t : Task i) : taskLength i t = 1 := hl _ (List.get_mem _ t)
  let S := Finset.univ.image τ
  let σ : Task i → ℕ := fun t => (S.filter (· < τ t)).card
  have hmemS (t : Task i) : τ t ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ t)
  have hlt {t t' : Task i} (h : τ t < τ t') : σ t < σ t' := by
    refine Finset.card_lt_card ⟨fun v hv => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, hv.2.trans h⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hmemS t, h⟩))).2
  have hle (t : Task i) : σ t ≤ τ t :=
    (Finset.card_le_card fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2).trans
      (Finset.card_range _).le
  have hn (t : Task i) : σ t < i.1.length :=
    calc σ t < S.card := Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub =>
          lt_irrefl (τ t) (Finset.mem_filter.mp (hsub (hmemS t))).2⟩
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = i.1.length := by simp
  have heq {t t' : Task i} (h : σ t = σ t') : τ t = τ t' := by
    rcases lt_trichotomy (τ t) (τ t') with h' | h' | h'
    · exact absurd h (hlt h').ne
    · exact h'
    · exact absurd h (hlt h').ne'
  refine ⟨σ, fun u => ?_, fun t => ?_, fun t t' h => ?_⟩
  · by_cases hu : ∃ t₀, σ t₀ = u
    · obtain ⟨t₀, rfl⟩ := hu
      refine (Finset.card_le_card fun t ht => ?_).trans (hcap (τ t₀))
      simp only [running, hunit, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have := heq (show σ t = σ t₀ by omega)
      omega
    · rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun t ht => hu ⟨t, ?_⟩)]
      · exact Nat.zero_le _
      · simp only [running, hunit, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        omega
  · have h1 := hdl t
    rw [hunit] at h1
    have := hle t
    have := hn t
    simp only [cap]
    omega
  · have h1 := hprec t t' h
    rw [hunit] at h1
    have := hlt (show τ t < τ t' by omega)
    omega

/-! ### Feasibility -/

private theorem sum_succ_range (N : ℕ) : ∑ j ∈ Finset.range N, (j + 1) = N * (N + 1) / 2 := by
  have h := Finset.sum_range_id_mul_two (N + 1)
  rw [Finset.sum_range_succ'] at h
  simp only [add_zero, Nat.add_sub_cancel] at h
  rw [Nat.mul_comm N, ← h, Nat.mul_div_cancel _ two_pos]

-- The total completion time of a schedule of the image, on positions.
private theorem sum_toTotal {i : PrecedenceConstrainedSchedulingInstance}
    (hl : ∀ l ∈ i.1, l = 1) (s : ℕ → ℕ) :
    ∑ x : Task (toTotal i), (s x.val + taskLength (toTotal i) x) =
      ∑ j ∈ Finset.range (chain i), (s j + 1) +
        ∑ j ∈ Finset.range i.1.length, (s (chain i + j) + 1) := by
  simp only [taskLength_toTotal hl]
  rw [Fin.sum_univ_eq_sum_range (fun j => s j + 1), length_toTotal, Finset.sum_range_add]

private theorem feasible_toTotal {i : PrecedenceConstrainedSchedulingInstance} (hw : WellFormed i)
    (hf : PrecedenceConstrainedSchedulingFeasible i) :
    PrecedenceConstrainedSchedulingTotalCompletionFeasible (toTotal i) := by
  classical
  obtain ⟨hl, hm, hp, -, hD⟩ := hw
  obtain ⟨σ, hcap, hdl, hprec⟩ := compress hl hf
  have hunit (t : Task i) : taskLength i t = 1 := hl _ (List.get_mem _ t)
  have hlen := length_toTotal i
  -- Original task `t` keeps its start time; chain task `k` starts at `cap i + k`.
  let orig : ℕ → ℕ := fun t => if h : t < i.1.length then σ ⟨t, h⟩ else 0
  let s : ℕ → ℕ := fun j => if j < chain i then cap i + j else orig (j - chain i)
  have horig (t : ℕ) (ht : t < i.1.length) : orig t + 1 ≤ cap i := by
    simp only [orig, dite_eq_left ht]
    exact hdl _
  have hrun {u : ℕ} {x : Task (toTotal i)} (hx : x ∈ running (toTotal i) (fun x => s x.val) u) :
      s x.val = u := by
    simp only [running, taskLength_toTotal hl, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    omega
  refine ⟨fun x => s x.val, fun u => ?_, fun x y hxy => ?_, ?_⟩
  · by_cases hu : u < cap i
    · -- Only original tasks run before `cap i`.
      have hmap : ((running i σ u).map Fin.valEmbedding).card ≤ (toTotal i).2.1 := by
        rw [Finset.card_map]
        exact hcap u
      refine le_trans (Finset.card_le_card_of_injOn (fun x => x.val - chain i) ?_ ?_) hmap
      · intro x hx
        have hsx := hrun hx
        have hx' : chain i ≤ x.val := by
          by_contra h
          simp only [s, ite_eq_left (not_le.mp h)] at hsx
          omega
        have hlt : x.val - chain i < i.1.length := by have := x.isLt; omega
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Fin.valEmbedding_apply]
        refine ⟨⟨x.val - chain i, hlt⟩, ?_, rfl⟩
        simp only [s, ite_eq_right (not_lt.mpr hx'), orig, dite_eq_left hlt] at hsx
        simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, hunit]
        omega
      · intro x hx y hy hxy
        have hsx := hrun hx
        have hsy := hrun hy
        have hx' : chain i ≤ x.val := by
          by_contra h
          simp only [s, ite_eq_left (not_le.mp h)] at hsx
          omega
        have hy' : chain i ≤ y.val := by
          by_contra h
          simp only [s, ite_eq_left (not_le.mp h)] at hsy
          omega
        exact Fin.ext (by simp only at hxy; omega)
    · -- At most one chain task runs from `cap i` on.
      refine (Finset.card_le_one.mpr fun x hx y hy => ?_).trans hm
      have hsx := hrun hx
      have hsy := hrun hy
      have hx' : x.val < chain i := by
        by_contra h
        have := horig (x.val - chain i) (by have := x.isLt; omega)
        simp only [s, ite_eq_right h] at hsx
        omega
      have hy' : y.val < chain i := by
        by_contra h
        have := horig (y.val - chain i) (by have := y.isLt; omega)
        simp only [s, ite_eq_right h] at hsy
        omega
      simp only [s, ite_eq_left hx', ite_eq_left hy'] at hsx hsy
      exact Fin.ext (by omega)
  · rw [taskLength_toTotal hl]
    rcases mem_pairs_toTotal.mp hxy with ⟨hx, hy, h⟩ | ⟨hx, hx', hy⟩ | ⟨hxy', hy⟩
    · have hpr := hp _ h
      simp only at hpr
      have := hprec ⟨x.val - chain i, hpr.1⟩ ⟨y.val - chain i, hpr.2⟩ h
      simp only [s, ite_eq_right (not_lt.mpr hx), ite_eq_right (not_lt.mpr hy), orig,
        dite_eq_left hpr.1, dite_eq_left hpr.2]
      exact this
    · have := horig (x.val - chain i) (by omega)
      simp only [s, ite_eq_right (not_lt.mpr hx), ite_eq_left hy]
      omega
    · simp only [s, ite_eq_left hy, ite_eq_left (hxy'.trans hy)]
      omega
  · rw [sum_toTotal hl s]
    have h1 : ∑ j ∈ Finset.range (chain i), (s j + 1) =
        chain i * cap i + chain i * (chain i + 1) / 2 := by
      rw [Finset.sum_congr rfl fun j hj => by
        rw [show s j = cap i + j from ite_eq_left (Finset.mem_range.mp hj)]]
      rw [show (fun j => cap i + j + 1) = fun j => cap i + (j + 1) from funext fun _ => rfl,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        sum_succ_range]
    have h2 : ∑ j ∈ Finset.range i.1.length, (s (chain i + j) + 1) ≤ i.1.length * cap i := by
      have := Finset.sum_le_card_nsmul (Finset.range i.1.length) (fun j => s (chain i + j) + 1)
        (cap i) fun j hj => by
          have := horig j (Finset.mem_range.mp hj)
          simp only [s, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
            Nat.add_sub_cancel_left]
          exact this
      simpa using this
    change _ ≤ bound i
    simp only [bound, ite_eq_left hD]
    omega

private theorem feasible_of_toTotal {i : PrecedenceConstrainedSchedulingInstance}
    (hw : WellFormed i)
    (hf : PrecedenceConstrainedSchedulingTotalCompletionFeasible (toTotal i)) :
    PrecedenceConstrainedSchedulingFeasible i := by
  classical
  obtain ⟨hl, hm, hp, -, hD⟩ := hw
  obtain ⟨τ, hcap, hprec, hsum⟩ := hf
  have hunit (t : Task i) : taskLength i t = 1 := hl _ (List.get_mem _ t)
  have hlen := length_toTotal i
  -- The schedule on positions; original task `t` sits at position `chain i + t`.
  let s : ℕ → ℕ := fun j => if h : j < (toTotal i).1.length then τ ⟨j, h⟩ else 0
  have hs (x : Task (toTotal i)) : τ x = s x.val := by simp [s, x.isLt]
  have hpos {a b : ℕ} (hab : (a, b) ∈ (toTotal i).2.2.1) : s a + 1 ≤ s b := by
    have hin : a < (toTotal i).1.length ∧ b < (toTotal i).1.length := by
      rw [hlen]
      rcases mem_pairs_toTotal.mp hab with ⟨ha, hb, h⟩ | ⟨ha, ha', hb⟩ | ⟨hab', hb⟩
      · have := hp _ h
        simp only at this
        omega
      · omega
      · omega
    have := hprec ⟨a, hin.1⟩ ⟨b, hin.2⟩ hab
    rw [taskLength_toTotal hl, hs, hs] at this
    exact this
  let σ : Task i → ℕ := fun t => s (chain i + t.val)
  -- Every original task ends by `cap i`: a late one would make the chain too expensive.
  have hend (t : Task i) : σ t + 1 ≤ cap i := by
    by_contra hlate
    have hchain : ∀ k, k < chain i → σ t + 1 + k ≤ s k := by
      intro k hk
      induction k with
      | zero =>
        have := hpos (a := chain i + t.val) (b := 0)
          (mem_pairs_toTotal.mpr (Or.inr (Or.inl ⟨by omega, by have := t.isLt; omega, hk⟩)))
        simpa using this
      | succ k ih =>
        have := hpos (a := k) (b := k + 1) (mem_pairs_toTotal.mpr (Or.inr (Or.inr ⟨by omega, hk⟩)))
        have := ih (by omega)
        omega
    have h1 : chain i * (cap i + 1) + chain i * (chain i + 1) / 2 ≤
        ∑ j ∈ Finset.range (chain i), (s j + 1) :=
      calc chain i * (cap i + 1) + chain i * (chain i + 1) / 2
          = ∑ j ∈ Finset.range (chain i), (cap i + 1 + (j + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
              sum_succ_range]
        _ ≤ ∑ j ∈ Finset.range (chain i), (s j + 1) := Finset.sum_le_sum fun j hj => by
            have := hchain j (Finset.mem_range.mp hj)
            omega
    have h2 : i.1.length ≤ ∑ j ∈ Finset.range i.1.length, (s (chain i + j) + 1) := by
      have := Finset.card_nsmul_le_sum (Finset.range i.1.length) (fun j => s (chain i + j) + 1) 1
        fun j _ => Nat.le_add_left _ _
      simpa using this
    have h3 := hsum
    change _ ≤ bound i at h3
    rw [show (∑ t, (τ t + taskLength (toTotal i) t)) =
        ∑ x : Task (toTotal i), (s x.val + taskLength (toTotal i) x) from
      Finset.sum_congr rfl fun x _ => by rw [hs], sum_toTotal hl s] at h3
    simp only [bound, ite_eq_left hD] at h3
    have hN : chain i = i.1.length * cap i + 1 := rfl
    nlinarith
  refine ⟨σ, fun u => ?_, fun t => ?_, fun t t' h => ?_⟩
  · refine le_trans (Finset.card_le_card_of_injOn
      (fun t => (⟨chain i + t.val, by rw [hlen]; have := t.isLt; omega⟩ : Task (toTotal i)))
      (fun t ht => ?_) (fun t _ t' _ h => Fin.ext (by simpa using h))) (hcap u)
    simp only [running, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      hunit] at ht ⊢
    rw [taskLength_toTotal hl, hs]
    exact ht
  · have := hend t
    rw [hunit]
    simp only [cap] at this
    omega
  · have := hpos (a := chain i + t.val) (b := chain i + t'.val)
      (mem_pairs_toTotal.mpr (Or.inl ⟨by omega, by omega, by
        simp only [Nat.add_sub_cancel_left]
        exact h⟩))
    rw [hunit]
    exact this

/-! ### Polynomial time -/

private theorem polyCap : PolyRaw cap := by
  have hrest : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => i.2 := PolyRaw.snd
  have hD := PolyRaw.comp hrest PolyRaw.snd_snd
  have hn := PolyRaw.comp (PolyRaw.fst (β := ℕ × List (ℕ × ℕ) × ℕ)) (PolyRaw.length (α := ℕ))
  refine (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hD hn) PolyRaw.natLt) hD hn).congr fun i => ?_
  simp only [cap, min_def, decide_eq_true_eq]
  split_ifs <;> omega

private theorem polyChain : PolyRaw chain := by
  have hn := PolyRaw.comp (PolyRaw.fst (β := ℕ × List (ℕ × ℕ) × ℕ)) (PolyRaw.length (α := ℕ))
  exact (PolyRaw.comp (PolyRaw.natMul hn polyCap) PolyRaw.succ).congr fun _ => rfl

private theorem polyRange : PolyRaw fun i => List.range (chain i) := by
  refine PolyRaw.range polyChain (Polynomial.X ^ 2 + 1) fun i => ?_
  have h1 : i.1.length ≤ (bitEncode i).length := by
    have := PolyRaw.length_le_encode_list i.1
    rw [show bitEncode i = delimit (bitEncode i.1) ++ bitEncode i.2 from rfl,
      List.length_append, length_delimit]
    omega
  have h2 : cap i ≤ i.1.length := min_le_right _ _
  simp only [chain, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  nlinarith

private theorem polyPairs : PolyRaw fun i => (toTotal i).2.2.1 := by
  have hrest : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => i.2 := PolyRaw.snd
  have hprs := PolyRaw.comp hrest PolyRaw.snd_fst
  have hp : PolyRaw fun q : PrecedenceConstrainedSchedulingInstance × (ℕ × ℕ) => q.1 :=
    PolyRaw.fst
  have hNp := PolyRaw.comp hp polyChain
  have hshift := PolyRaw.listMap (f := fun i p => (p.1 + chain i, p.2 + chain i)) hprs
    (PolyRaw.pair (PolyRaw.natAdd (PolyRaw.comp PolyRaw.snd PolyRaw.fst) hNp)
      (PolyRaw.natAdd (PolyRaw.comp PolyRaw.snd PolyRaw.snd) hNp))
  have hq : PolyRaw fun q : PrecedenceConstrainedSchedulingInstance × ℕ => q.1 := PolyRaw.fst
  have hNq := PolyRaw.comp hq polyChain
  have hRq := PolyRaw.comp hq polyRange
  have hr : PolyRaw fun r : (PrecedenceConstrainedSchedulingInstance × ℕ) × ℕ => r.1 :=
    PolyRaw.fst
  have hNr := PolyRaw.comp hr hNq
  have htr := PolyRaw.comp hr PolyRaw.snd
  have hcross := PolyRaw.listFlatMap
    (f := fun i t => (List.range (chain i)).map fun k => (t + chain i, k))
    (PolyRaw.comp (PolyRaw.fst (β := ℕ × List (ℕ × ℕ) × ℕ)) (PolyRaw.rangeLength (α := ℕ)))
    (PolyRaw.listMap (f := fun q k => (q.2 + chain q.1, k)) hRq
      (PolyRaw.pair (PolyRaw.natAdd htr hNr) PolyRaw.snd))
  have hlt := PolyRaw.comp (PolyRaw.pair htr PolyRaw.snd) PolyRaw.natLt
  have hinner := (PolyRaw.listFlatMap (f := fun q l => if decide (q.2 < l) then [(q.2, l)] else [])
    hRq (PolyRaw.ite hlt (PolyRaw.singleton (PolyRaw.pair htr PolyRaw.snd)) PolyRaw.nil))
  have hchainPairs := PolyRaw.listFlatMap
    (f := fun i k =>
      (List.range (chain i)).flatMap fun l => if decide (k < l) then [(k, l)] else [])
    polyRange hinner
  refine (PolyRaw.append (PolyRaw.append hshift hcross) hchainPairs).congr fun i => ?_
  simp only [toTotal, crossPairs, chainPairs, decide_eq_true_eq]

private theorem polyBound : PolyRaw bound := by
  have hrest : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => i.2 := PolyRaw.snd
  have hD := PolyRaw.comp hrest PolyRaw.snd_snd
  have hn := PolyRaw.comp (PolyRaw.fst (β := ℕ × List (ℕ × ℕ) × ℕ)) (PolyRaw.length (α := ℕ))
  refine (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) hD) PolyRaw.natLt)
    (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul hn polyCap) (PolyRaw.natMul polyChain polyCap))
      (PolyRaw.natDiv (PolyRaw.natMul polyChain (PolyRaw.comp polyChain PolyRaw.succ))
        (PolyRaw.const 2)))
    (PolyRaw.const 0)).congr fun i => ?_
  simp only [bound, decide_eq_true_eq]

private theorem polyToTotal : PolyRaw toTotal := by
  have hrest : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => i.2 := PolyRaw.snd
  have hm := PolyRaw.comp hrest PolyRaw.fst
  have hlens := PolyRaw.append (PolyRaw.listMap (f := fun _ _ => 1) polyRange (PolyRaw.const 1))
    (PolyRaw.fst (β := ℕ × List (ℕ × ℕ) × ℕ))
  exact (PolyRaw.pair hlens (PolyRaw.pair hm (PolyRaw.pair polyPairs polyBound))).congr
    fun i => rfl

/-! ### The reduction -/

-- An instance with no processors, malformed in both problems.
private def junk : PrecedenceConstrainedSchedulingInstance := ([], 0, [], 0)

private theorem pcs_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed precedenceConstrainedSchedulingDec
      precedenceConstrainedSchedulingTotalCompletionDec := by
  have hc : PolyCanonical PrecedenceConstrainedSchedulingInstance :=
    polyCanonical_prod (polyCanonical_list polyCanonical_nat) (polyCanonical_prod
      polyCanonical_nat (polyCanonical_prod (polyCanonical_list (polyCanonical_prod
        polyCanonical_nat polyCanonical_nat)) polyCanonical_nat))
  have hd : PolyDecodable PrecedenceConstrainedSchedulingInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod (polyDecodable_list (polyDecodable_prod
        polyDecodable_nat polyDecodable_nat)) polyDecodable_nat))
  refine ⟨fun x => bitEncode ((bitDecode (α := PrecedenceConstrainedSchedulingInstance) x).elim
    junk toTotal), (PolyRaw.decodeElim hc hd polyToTotal junk).comp polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := PrecedenceConstrainedSchedulingInstance) x with
  | none =>
    simp [precedenceConstrainedSchedulingDec, precedenceConstrainedSchedulingTotalCompletionDec,
      hx, junk, WellFormed]
  | some i =>
    simp only [precedenceConstrainedSchedulingDec,
      precedenceConstrainedSchedulingTotalCompletionDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    refine decide_eq_decide.mpr ?_
    rw [wellFormed_toTotal_iff]
    exact ⟨fun h => ⟨h.1, feasible_toTotal h.1 h.2⟩, fun h => ⟨h.1, feasible_of_toTotal h.1 h.2⟩⟩

/-- **SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING with total completion time
(`P|prec;p_i=1|ΣC_i`).** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Lenstra and Rinnooy Kan (1978); Graham, Lawler, Lenstra and
Rinnooy Kan (1979), Section 4.2.2. -/
public theorem satDec_polyManyOneRed_precedenceConstrainedSchedulingTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precedenceConstrainedSchedulingTotalCompletionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    PrecedenceConstrainedScheduling.satDec_polyManyOneRed_precedenceConstrainedScheduling
    pcs_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletion
