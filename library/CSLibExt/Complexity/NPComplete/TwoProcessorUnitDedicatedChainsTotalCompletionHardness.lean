/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|ΣC_i`

The reduction starts from INDEPENDENT SET. With `2T` unit tasks on two processors, the bound
`T(T + 1)` on the total completion time forces both processors to be busy in each of the first
`T` slots, so a chain of `T` tasks fixes the free processor of each slot.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion

open TwoProcessorUnitDedicatedChainsMakespan (TwoProcessorUnitDedicatedChainsInstance WellFormed
  IsSchedule)
open Finset

/-! ### Instances with numbered tasks -/

-- Task `i < C` needs the single processor `proc i`; when `act i` holds, task `nx i` follows it.
private def build (C K : ℕ) (proc nx : ℕ → ℕ) (act : ℕ → Bool) :
    TwoProcessorUnitDedicatedChainsInstance :=
  ((2, (List.range C).map fun i => [proc i], K),
    (List.range C).filterMap fun i => if act i then some (i, nx i) else none)

section build

variable {C K : ℕ} {proc nx : ℕ → ℕ} {act : ℕ → Bool}

private theorem mem_arcs {a : ℕ × ℕ} :
    a ∈ (build C K proc nx act).2 ↔ a.1 < C ∧ act a.1 ∧ a.2 = nx a.1 := by
  obtain ⟨i, j⟩ := a
  simp only [build, List.mem_filterMap, List.mem_range, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h, ha, rfl, rfl⟩
    exact ⟨h, ha, rfl⟩
  · rintro ⟨h, ha, rfl⟩
    exact ⟨i, h, ha, rfl, rfl⟩

private theorem build_wf (hK : 0 < K) (hp : ∀ i, proc i < 2)
    (hn : ∀ i < C, act i → i < nx i ∧ nx i < C)
    (inj : ∀ i < C, ∀ j < C, act i → act j → nx i = nx j → i = j) :
    WellFormed (build C K proc nx act) := by
  have len : (build C K proc nx act).1.2.1.length = C := by simp [build]
  refine ⟨⟨Nat.succ_pos 1, ?_, hK⟩, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨by simp, by simp, fun k hk => List.mem_singleton.mp hk ▸ hp i⟩
  · refine List.Nodup.filterMap (fun i j b hi hj => ?_) List.nodup_range
    simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hi hj
    exact congrArg Prod.fst (hi.2.trans hj.2.symm)
  · intro a ha
    obtain ⟨h, h', e⟩ := mem_arcs.mp ha
    rw [len, e]
    exact ⟨h, (hn _ h h').2⟩
  · intro a ha b hb e
    exact Prod.ext e (by rw [(mem_arcs.mp ha).2.2, (mem_arcs.mp hb).2.2, e])
  · intro a ha b hb e
    obtain ⟨h, h', ea⟩ := mem_arcs.mp ha
    obtain ⟨g, g', eb⟩ := mem_arcs.mp hb
    exact Prod.ext (inj _ h _ g h' g' (ea ▸ eb ▸ e)) e
  · intro i h
    suffices key : ∀ {a b}, Relation.TransGen (fun i j => (i, j) ∈ (build C K proc nx act).2) a b →
        a < b from lt_irrefl i (key h)
    intro a b h
    have up {a b : ℕ} (h : (a, b) ∈ (build C K proc nx act).2) : a < b := by
      obtain ⟨h, h', e⟩ := mem_arcs.mp h
      exact (hn _ h h').1.trans_eq e.symm
    induction h with
    | single h => exact up h
    | tail _ h ih => exact ih.trans (up h)

private theorem build_iff (hn : ∀ i < C, act i → nx i < C) :
    TwoProcessorUnitDedicatedChainsTotalCompletionFeasible (build C K proc nx act) ↔
      ∃ s : ℕ → ℕ, (∀ i < C, ∀ j < C, proc i = proc j → s i = s j → i = j) ∧
        (∀ i < C, act i → s i < s (nx i)) ∧ ∑ i ∈ range C, (s i + 1) ≤ K := by
  let N := (build C K proc nx act).1.2.1.length
  have len : N = C := by simp [N, build]
  have clash (i j : Fin N) : (∃ k ∈ (build C K proc nx act).1.2.1.get i,
      k ∈ (build C K proc nx act).1.2.1.get j) ↔ proc i = proc j := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp [build]
  have total (s : ℕ → ℕ) : ∑ j : Fin N, (s j + 1) = ∑ i ∈ range C, (s i + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => s i + 1), len]
  constructor
  · rintro ⟨s, ⟨sep, arc⟩, tot⟩
    obtain ⟨s, rfl⟩ : ∃ s' : ℕ → ℕ, s = fun j : Fin N => s' j :=
      ⟨fun i => if h : i < N then s ⟨i, h⟩ else 0, funext fun j => by simp [N]⟩
    refine ⟨s, fun i hi j hj hp e => ?_, fun i hi ha => ?_, (total s).symm.le.trans tot⟩
    · by_contra ne
      have h := sep ⟨i, hi.trans_eq len.symm⟩ ⟨j, hj.trans_eq len.symm⟩
        (fun h => ne (congrArg Fin.val h)) ((clash _ _).mpr hp)
      dsimp only at h
      omega
    · exact arc ⟨i, hi.trans_eq len.symm⟩ ⟨nx i, (hn i hi ha).trans_eq len.symm⟩
        (mem_arcs.mpr ⟨hi, ha, rfl⟩)
  · rintro ⟨s, sep, arc, tot⟩
    refine ⟨fun j => s j, ⟨fun i j ne h => ?_, fun i j h => ?_⟩, (total s).le.trans tot⟩
    · have : s i ≠ s j := fun e => ne (Fin.ext (sep i (i.isLt.trans_eq len) j
        (j.isLt.trans_eq len) ((clash i j).mp h) e))
      dsimp only
      omega
    · obtain ⟨h, ha, e⟩ := mem_arcs.mp h
      exact (arc _ h ha).trans_eq (congrArg s e.symm)

end build

/-! ### Total completion time of `2T` unit tasks on two processors -/

private theorem gauss (T : ℕ) : 2 * ∑ x ∈ range T, (x + 1) = T * (T + 1) := by
  induction T with
  | zero => rfl
  | succ T ih => rw [sum_range_succ, Nat.mul_add, ih]; ring

-- Two tasks on one processor never share a slot, so each slot is counted at most twice.
private theorem sum_slots {C T : ℕ} {proc s g : ℕ → ℕ} (hp : ∀ i, proc i < 2)
    (inj : ∀ i < C, ∀ j < C, proc i = proc j → s i = s j → i = j)
    (hg : ∀ x, T ≤ x → g x = 0) :
    ∑ i ∈ range C, g (s i) ≤ 2 * ∑ x ∈ range T, g x := by
  have h : ∑ i ∈ range C with s i < T, g (s i) ≤ ∑ a ∈ range 2 ×ˢ range T, g a.2 := by
    refine sum_le_sum_of_injOn (fun i => (proc i, s i)) ?_ ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => Nat.zero_le _)
    · intro i hi j hj e
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi hj
      exact inj i hi.1 j hj.1 (congrArg Prod.fst e) (congrArg Prod.snd e)
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      simp only [mem_filter, mem_range, mem_product] at hi ⊢
      exact ⟨hp i, hi.2⟩
  simp only [sum_product, sum_const, card_range, smul_eq_mul] at h
  rwa [sum_filter_of_ne fun i _ hne => lt_of_not_ge fun h => hne (hg _ h)] at h

-- The bound is met exactly when both processors are busy in each of the first `T` slots.
private theorem total_iff {T : ℕ} {proc s : ℕ → ℕ} (hp : ∀ i, proc i < 2)
    (inj : ∀ i < 2 * T, ∀ j < 2 * T, proc i = proc j → s i = s j → i = j) :
    ∑ i ∈ range (2 * T), (s i + 1) ≤ T * (T + 1) ↔ ∀ i < 2 * T, s i < T := by
  constructor
  · intro h i hi
    by_contra! hT
    let g (x : ℕ) := 2 * T - 1 - 2 * x
    have low : ∑ _i ∈ range (2 * T), (2 * T + 1) < ∑ i ∈ range (2 * T), (2 * (s i + 1) + g (s i)) :=
      sum_lt_sum (fun j _ => by dsimp only [g]; omega) ⟨i, mem_range.mpr hi, by
        dsimp only [g]; omega⟩
    have high := sum_slots (g := g) (T := T) hp inj fun x hx => by dsimp only [g]; omega
    have even : 2 * ∑ x ∈ range T, (x + 1) + ∑ x ∈ range T, g x = T * (2 * T + 1) := by
      rw [mul_sum, ← sum_add_distrib, sum_congr rfl (g := fun _ => 2 * T + 1) fun x hx => by
        have := mem_range.mp hx; dsimp only [g]; omega]
      simp
    rw [gauss] at even
    rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, ← mul_sum] at low
    nlinarith
  · intro h
    let g (x : ℕ) := if x < T then x + 1 else 0
    have hg {x : ℕ} (hx : x < T) : g x = x + 1 := ite_eq_left hx
    have := sum_slots (g := g) (T := T) hp inj fun x hx => ite_eq_right (Nat.not_lt.mpr hx)
    rwa [sum_congr rfl fun i hi => hg (h i (mem_range.mp hi)),
      sum_congr rfl fun x hx => hg (mem_range.mp hx), gauss] at this

/-! ### The slots and the tasks of the reduction -/

private theorem pair_inj {d x y a b : ℕ} (ha : a < d) (hb : b < d) (h : d * x + a = d * y + b) :
    x = y ∧ a = b := by
  have hd : 0 < d := by omega
  have e := congrArg (· / d) h
  simp only [Nat.mul_add_div hd, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.add_zero] at e
  subst e
  exact ⟨rfl, Nat.add_left_cancel h⟩

private theorem steady {T : ℕ} {s : ℕ → ℕ} (up : ∀ i, i + 1 < T → s i < s (i + 1))
    (lt : ∀ i < T, s i < T) (i : ℕ) (hi : i < T) : s i = i := by
  have far (i k : ℕ) (h : i + k < T) : s i + k ≤ s (i + k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have := ih (by omega)
      have := up (i + k) h
      change s i + (k + 1) ≤ s (i + k + 1)
      omega
  have h₁ := far 0 i (by omega)
  have h₂ := far i (T - 1 - i) (by omega)
  have h₃ := lt (i + (T - 1 - i)) (by omega)
  rw [Nat.zero_add] at h₁
  omega

-- There are `V` rows and `R` columns; `q + 1` rows are to be selected.
private structure Layout where
  V : ℕ
  q : ℕ
  R : ℕ

namespace Layout

variable (d : Layout)

-- A row has `P` blocks of padding and one block per column, of three tasks each.
private def P := d.R * (d.q + 1) + 1
private def L := 3 * (d.P + d.R)
private def T := d.L * d.V

-- The rows selected first use the slots before `E`. From slot `Z` on, these form `R` blocks of
-- `w` slots, of which the first `q + 1` are on processor `0`.
private def w := 2 * d.q + 3
private def Z := 3 * d.P * (d.q + 1) + d.q * d.R
private def E := d.L * (d.q + 1)

-- Task `i` of a row, and the task of a row that runs in slot `t`, are on processor `0`.
private def low (i : ℕ) : Bool := decide (3 * d.P ≤ i) && decide (i % 3 = 0)
private def slot (t : ℕ) : Bool :=
  if decide (t < d.E) then decide (d.Z ≤ t) && decide ((t - d.Z) % d.w ≤ d.q)
  else d.low (t % d.L)

-- The first `T` tasks form the clock, which leaves the processor `slot t` prescribes free.
private def proc (i : ℕ) : ℕ :=
  if (if decide (i < d.T) then d.slot i else !d.low ((i - d.T) % d.L)) then 1 else 0

-- The third task of a block is in the chain of its row in the padding, and where `link` says so.
private def linked (link : ℕ → Bool) (t : ℕ) : Bool :=
  decide (t % 3 ≤ 1) || (decide (t % d.L < 3 * d.P) || link t)

private def act (link : ℕ → Bool) (i : ℕ) : Bool :=
  if decide (i < d.T) then decide (i + 1 < d.T)
  else d.linked link (i - d.T) && decide ((i - d.T) % d.L + 2 < d.L)

private def nx (link : ℕ → Bool) (i : ℕ) : ℕ :=
  if decide (i < d.T) || d.linked link (i - d.T + 1) then i + 1 else i + 2

private def inst (link : ℕ → Bool) : TwoProcessorUnitDedicatedChainsInstance :=
  build (2 * d.T) (d.T * (d.T + 1)) d.proc (d.nx link) (d.act link)

private theorem E_eq : d.E = d.Z + d.w * d.R := by unfold E L Z w; ring

private theorem L_pos : 0 < d.L := by unfold L P; omega

private theorem cell_lt {v i : ℕ} (hv : v < d.V) (hi : i < d.L) : d.L * v + i < d.T := by
  have := Nat.mul_le_mul_left d.L (Nat.succ_le_of_lt hv)
  rw [Nat.mul_succ] at this
  unfold T
  omega

private theorem cell_mod {v i : ℕ} (hi : i < d.L) : (d.L * v + i) % d.L = i := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

private theorem cell_mod_three (v i : ℕ) : (d.L * v + i) % 3 = i % 3 := by
  rw [L, Nat.mul_assoc, Nat.mul_add_mod]

private theorem exists_cell {t : ℕ} (ht : t < d.T) :
    ∃ v < d.V, ∃ i < d.L, t = d.L * v + i :=
  ⟨t / d.L, Nat.div_lt_of_lt_mul ht, t % d.L, Nat.mod_lt _ d.L_pos, (Nat.div_add_mod _ _).symm⟩

private theorem linked_cell {link : ℕ → Bool} {v i : ℕ} (hi : i < d.L) :
    d.linked link (d.L * v + i) = true ↔ i % 3 ≤ 1 ∨ i < 3 * d.P ∨ link (d.L * v + i) = true := by
  simp only [linked, d.cell_mod hi, d.cell_mod_three, Bool.or_eq_true, decide_eq_true_eq]

private theorem proc_cell {v i : ℕ} (hi : i < d.L) :
    d.proc (d.T + (d.L * v + i)) = if d.low i then 0 else 1 := by
  simp only [proc, Nat.not_lt.mpr (Nat.le_add_right _ _), decide_false, Bool.false_eq_true,
    ↓reduceIte, Nat.add_sub_cancel_left, d.cell_mod hi]
  cases d.low i <;> rfl

private theorem act_cell {link : ℕ → Bool} {v i : ℕ} (hi : i < d.L) :
    d.act link (d.T + (d.L * v + i)) = true ↔
      d.linked link (d.L * v + i) = true ∧ i + 2 < d.L := by
  simp only [act, Nat.not_lt.mpr (Nat.le_add_right _ _), decide_false, Bool.false_eq_true,
    ↓reduceIte, Nat.add_sub_cancel_left, d.cell_mod hi, Bool.and_eq_true, decide_eq_true_eq]

private theorem nx_cell (link : ℕ → Bool) (v i : ℕ) :
    d.nx link (d.T + (d.L * v + i)) =
      d.T + (d.L * v + if d.linked link (d.L * v + (i + 1)) then i + 1 else i + 2) := by
  simp only [nx, Nat.not_lt.mpr (Nat.le_add_right _ _), decide_false, Bool.false_or,
    Nat.add_sub_cancel_left, Nat.add_assoc]
  split <;> rfl

private theorem proc_lt (i : ℕ) : d.proc i < 2 := by
  unfold proc
  split_ifs <;> omega

private theorem act_nx {link : ℕ → Bool} {i : ℕ} (hi : i < 2 * d.T) (h : d.act link i) :
    i < d.nx link i ∧ d.nx link i < 2 * d.T := by
  unfold act at h
  unfold nx
  by_cases hT : i < d.T
  · simp only [hT, decide_true, ↓reduceIte, decide_eq_true_eq, Bool.true_or] at h ⊢
    omega
  · simp only [hT, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨v, hv, j, hj, e⟩ := d.exists_cell (t := i - d.T) (by omega)
    rw [e, d.cell_mod hj] at h
    have := d.cell_lt hv h.2
    split <;> omega

private theorem inst_wf (hV : 0 < d.V) (link : ℕ → Bool) : WellFormed (d.inst link) := by
  have hT : 0 < d.T := Nat.mul_pos d.L_pos hV
  refine build_wf (Nat.mul_pos hT (Nat.succ_pos _)) d.proc_lt (fun i hi h => d.act_nx hi h) ?_
  -- Task `i + 1` is skipped only when it is not in a chain.
  have skip (i j : ℕ) (hj : d.act link j) (e : i + 2 = j + 1)
      (h : ¬(decide (i < d.T) || d.linked link (i - d.T + 1)) = true) : False := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
    have : ¬j < d.T := by omega
    simp only [act, this, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hj
    exact h.2 (by rw [show i - d.T + 1 = j - d.T by omega]; exact hj.1)
  intro i _ j _ hi hj e
  unfold nx at e
  split at e <;> split at e
  · omega
  · exact (skip j i hi e.symm (by assumption)).elim
  · exact (skip i j hj e (by assumption)).elim
  · omega

-- `x v i` is the slot of task `i` of row `v`. In column `e` the row must run its third task
-- between the other two and the next block when `hit v e` holds.
private structure Runs (hit : ℕ → ℕ → Prop) (x : ℕ → ℕ → ℕ) : Prop where
  lt : ∀ v < d.V, ∀ i < d.L, x v i < d.T
  kind : ∀ v < d.V, ∀ i < d.L, d.slot (x v i) = d.low i
  inj : ∀ v < d.V, ∀ i < d.L, ∀ u < d.V, ∀ j < d.L, x v i = x u j → v = u ∧ i = j
  first : ∀ v < d.V, ∀ g < d.P + d.R, x v (3 * g) < x v (3 * g + 1)
  next : ∀ v < d.V, ∀ g, g + 1 < d.P + d.R → x v (3 * g + 1) < x v (3 * g + 3)
  third : ∀ v < d.V, ∀ g, g + 1 < d.P + d.R → (g < d.P ∨ hit v (g - d.P)) →
    x v (3 * g + 1) < x v (3 * g + 2) ∧ x v (3 * g + 2) < x v (3 * g + 3)

private def Hit (link : ℕ → Bool) (v e : ℕ) : Prop :=
  link (d.L * v + (3 * (d.P + e) + 2)) = true

variable {d}

private theorem runs_of_feasible {link : ℕ → Bool}
    (h : TwoProcessorUnitDedicatedChainsTotalCompletionFeasible (d.inst link)) :
    ∃ x, d.Runs (d.Hit link) x := by
  obtain ⟨s, sep, arc, tot⟩ := (build_iff fun i hi h => (d.act_nx hi h).2).mp h
  have lt := (total_iff d.proc_lt sep).mp tot
  have clock : ∀ i < d.T, s i = i := by
    refine steady (fun i hi => ?_) fun i hi => lt i (by omega)
    have hi' : i < d.T := by omega
    simpa [nx, hi'] using arc i (by omega) (by simp [act, hi', hi])
  have hc {v i : ℕ} (hv : v < d.V) (hi : i < d.L) : d.T + (d.L * v + i) < 2 * d.T := by
    have := d.cell_lt hv hi; omega
  have kind : ∀ v < d.V, ∀ i < d.L, d.slot (s (d.T + (d.L * v + i))) = d.low i := by
    intro v hv i hi
    have ht := lt _ (hc hv hi)
    by_contra ne
    have := sep _ (by omega) _ (hc hv hi) (by
      rw [d.proc_cell hi, proc, ite_eq_left (decide_eq_true ht)]
      revert ne
      cases d.slot _ <;> cases d.low i <;> decide) (clock _ ht)
    omega
  have step {v i : ℕ} (hv : v < d.V) (hi : i + 2 < d.L)
      (h : d.linked link (d.L * v + i) = true) : s (d.T + (d.L * v + i)) <
        s (d.T + (d.L * v + if d.linked link (d.L * v + (i + 1)) then i + 1 else i + 2)) :=
    d.nx_cell link v i ▸ arc _ (hc hv (by omega)) ((d.act_cell (by omega)).mpr ⟨h, hi⟩)
  have hL : d.L = 3 * (d.P + d.R) := rfl
  have on {v i : ℕ} (hi : i < d.L) (h : i % 3 ≤ 1) : d.linked link (d.L * v + i) = true :=
    (d.linked_cell hi).mpr (.inl h)
  refine ⟨fun v i => s (d.T + (d.L * v + i)), fun v hv i hi => lt _ (hc hv hi), kind,
    ?_, ?_, ?_, ?_⟩
  · intro v hv i hi u hu j hj e
    have := sep _ (hc hv hi) _ (hc hu hj) (by
      rw [d.proc_cell hi, d.proc_cell hj, ← kind v hv i hi, ← kind u hu j hj, e]) e
    exact pair_inj hi hj (by omega)
  · intro v hv g hg
    have := step hv (i := 3 * g) (by omega) (on (by omega) (by omega))
    rwa [ite_eq_left (on (by omega) (by omega))] at this
  · intro v hv g hg
    have := step hv (i := 3 * g + 1) (by omega) (on (by omega) (by omega))
    split at this
    · rename_i h
      have h' := step hv (i := 3 * g + 2) (by omega) h
      rw [ite_eq_left (on (by omega) (by omega))] at h'
      exact this.trans h'
    · exact this
  · intro v hv g hg h
    have hl : d.linked link (d.L * v + (3 * g + 2)) = true := by
      refine (d.linked_cell (by omega)).mpr (.inr ?_)
      by_cases hP : g < d.P
      · exact .inl (by omega)
      · have := h.resolve_left hP
        rw [Hit, Nat.add_sub_of_le (Nat.not_lt.mp hP)] at this
        exact .inr this
    have h₁ := step hv (i := 3 * g + 1) (by omega) (on (by omega) (by omega))
    have h₂ := step hv (i := 3 * g + 2) (by omega) hl
    rw [ite_eq_left hl] at h₁
    rw [ite_eq_left (on (by omega) (by omega))] at h₂
    exact ⟨h₁, h₂⟩

private theorem feasible_of_runs {link : ℕ → Bool} {x : ℕ → ℕ → ℕ} (h : d.Runs (d.Hit link) x) :
    TwoProcessorUnitDedicatedChainsTotalCompletionFeasible (d.inst link) := by
  let s (i : ℕ) := if i < d.T then i else x ((i - d.T) / d.L) ((i - d.T) % d.L)
  have clock {i : ℕ} (hi : i < d.T) : s i = i := ite_eq_left hi
  have row {v i : ℕ} (hi : i < d.L) : s (d.T + (d.L * v + i)) = x v i := by
    simp only [s, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left,
      d.cell_mod hi, Nat.mul_add_div d.L_pos, Nat.div_eq_of_lt hi, Nat.add_zero]
  have cases {i : ℕ} (hi : i < 2 * d.T) :
      i < d.T ∨ ∃ v < d.V, ∃ k < d.L, i = d.T + (d.L * v + k) := by
    by_cases hT : i < d.T
    · exact .inl hT
    · obtain ⟨v, hv, k, hk, e⟩ := d.exists_cell (t := i - d.T) (by omega)
      exact .inr ⟨v, hv, k, hk, by omega⟩
  have clash {i v k : ℕ} (hi : i < d.T) (hv : v < d.V) (hk : k < d.L) (e : i = x v k) :
      d.proc i ≠ d.proc (d.T + (d.L * v + k)) := by
    rw [d.proc_cell hk, ← h.kind v hv k hk, ← e, proc, ite_eq_left (decide_eq_true hi)]
    cases d.slot i <;> decide
  have sep : ∀ i < 2 * d.T, ∀ j < 2 * d.T, d.proc i = d.proc j → s i = s j → i = j := by
    intro i hi j hj e e'
    rcases cases hi with hi | ⟨v, hv, k, hk, rfl⟩ <;> rcases cases hj with hj | ⟨u, hu, l, hl, rfl⟩
    · rwa [clock hi, clock hj] at e'
    · rw [clock hi, row hl] at e'
      exact (clash hi hu hl e' e).elim
    · rw [clock hj, row hk] at e'
      exact (clash hj hv hk e'.symm e.symm).elim
    · rw [row hk, row hl] at e'
      obtain ⟨rfl, rfl⟩ := h.inj v hv k hk u hu l hl e'
      rfl
  refine (build_iff fun i hi h => (d.act_nx hi h).2).mpr ⟨s, sep, fun i hi ha => ?_,
    (total_iff d.proc_lt sep).mpr fun i hi => ?_⟩
  · rcases cases hi with hi | ⟨v, hv, k, hk, rfl⟩
    · have hi' : i + 1 < d.T := by simpa [act, hi] using ha
      have : d.nx link i = i + 1 := by simp [nx, hi]
      rw [this, clock hi, clock hi']
      exact Nat.lt_succ_self i
    · obtain ⟨hl, hk'⟩ := (d.act_cell hk).mp ha
      have hL : d.L = 3 * (d.P + d.R) := rfl
      rw [d.nx_cell, row hk, row (by split <;> omega)]
      have on {i : ℕ} (hi : i < d.L) (h : i % 3 ≤ 1) : d.linked link (d.L * v + i) = true :=
        (d.linked_cell hi).mpr (.inl h)
      have third {g : ℕ} (hg : 3 * g + 2 < d.L)
          (hl : d.linked link (d.L * v + (3 * g + 2)) = true) :
          g < d.P ∨ d.Hit link v (g - d.P) := by
        by_cases hP : g < d.P
        · exact .inl hP
        · have := (d.linked_cell hg).mp hl
          rw [Hit, Nat.add_sub_of_le (Nat.not_lt.mp hP)]
          exact .inr ((this.resolve_left (by omega)).resolve_left (by omega))
      obtain ⟨g, c, hc, rfl⟩ : ∃ g c, c < 3 ∧ k = 3 * g + c :=
        ⟨k / 3, k % 3, Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
      interval_cases c
      · rw [ite_eq_left (on (by omega) (by omega))]
        exact h.first v hv g (by omega)
      · split
        · rename_i hl'
          exact (h.third v hv g (by omega) (third (by omega) hl')).1
        · exact h.next v hv g (by omega)
      · rw [ite_eq_left (on (by omega) (by omega))]
        exact (h.third v hv g (by omega) (third (by omega) hl)).2
  · rcases cases hi with hi | ⟨v, hv, k, hk, rfl⟩
    · rwa [clock hi]
    · rw [row hk]
      exact h.lt v hv k hk

/-! ### From a schedule to independent rows -/

-- `q + 1` rows, no two of which are hit in the same column. The last column is blank.
variable (d) in
private def Choice (hit : ℕ → ℕ → Prop) (S : Finset ℕ) : Prop :=
  S ⊆ range d.V ∧ S.card = d.q + 1 ∧
    ∀ e, e + 1 < d.R → ∀ u ∈ S, ∀ v ∈ S, hit u e → hit v e → u = v

variable (d) in
private theorem E_add : d.E + 3 = (d.q + 2) * (3 * d.P) := by unfold E L P; ring

variable (d) in
private theorem block_lt {e r : ℕ} (he : e < d.R) (hr : r < d.w) : d.Z + (d.w * e + r) < d.E := by
  have := Nat.mul_le_mul_left d.w (Nat.succ_le_of_lt he)
  rw [Nat.mul_succ] at this
  rw [d.E_eq]
  omega

variable (d) in
private theorem slot_block {e r : ℕ} (he : e < d.R) (hr : r < d.w) :
    d.slot (d.Z + (d.w * e + r)) = decide (r ≤ d.q) := by
  simp [slot, d.block_lt he hr, Nat.mod_eq_of_lt hr]

private theorem of_slot {t : ℕ} (ht : t < d.E) (h : d.slot t = true) :
    ∃ e < d.R, ∃ r ≤ d.q, t = d.Z + (d.w * e + r) := by
  simp only [slot, ht, decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [d.E_eq] at ht
  exact ⟨(t - d.Z) / d.w, Nat.div_lt_of_lt_mul (by omega), _, h.2, by
    have := Nat.div_add_mod (t - d.Z) d.w
    omega⟩

-- A slot of processor `1` between two slots of processor `0` separates their blocks.
private theorem gap {b b' r r' t : ℕ} (hb : b' < d.R) (hr' : r' ≤ d.q)
    (h₁ : d.Z + (d.w * b + r) < t) (h₂ : t < d.Z + (d.w * b' + r')) (ht : d.slot t = false) :
    b < b' ∧ d.Z + (d.w * b + (d.q + 1)) ≤ t ∧ t < d.Z + d.w * b' := by
  have hw : d.w = 2 * d.q + 3 := rfl
  have ne {c k : ℕ} (hc : c < d.R) (hk : k ≤ d.q) (e : t = d.Z + (d.w * c + k)) : False := by
    rw [e, d.slot_block hc (by omega), decide_eq_false_iff_not] at ht
    exact ht hk
  have h₃ : t < d.Z + d.w * b' := by
    by_contra! hge
    exact ne hb (k := t - (d.Z + d.w * b')) (by omega) (by omega)
  have h₄ : b < b' := Nat.lt_of_mul_lt_mul_left (a := d.w) (by omega)
  refine ⟨h₄, ?_, h₃⟩
  by_contra! hlt
  exact ne (h₄.trans hb) (k := t - (d.Z + d.w * b)) (by omega) (by omega)

private theorem exists_choice {hit : ℕ → ℕ → Prop} {x : ℕ → ℕ → ℕ} (h : d.Runs hit x)
    (hV : 0 < d.V) (hR : 0 < d.R) : ∃ S, d.Choice hit S := by
  have hL : d.L = 3 * (d.P + d.R) := rfl
  have hw : d.w = 2 * d.q + 3 := rfl
  have low_iff {g : ℕ} : d.low (3 * g) = true ↔ d.P ≤ g := by simp [low]
  -- The blocks of a row run in order, so its padding comes before its first column.
  have succ {v g : ℕ} (hv : v < d.V) (hg : g + 1 < d.P + d.R) :
      x v (3 * g) < x v (3 * (g + 1)) :=
    (h.first v hv g (by omega)).trans (h.next v hv g hg)
  have mono {v g k : ℕ} (hv : v < d.V) (hk : g + k < d.P + d.R) :
      x v (3 * g) ≤ x v (3 * (g + k)) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (succ hv (by omega)).le
  have pad {v i : ℕ} (hv : v < d.V) (hi : i < 3 * d.P) : x v i < x v (3 * d.P) := by
    obtain ⟨g, c, hc, rfl⟩ : ∃ g c, c < 3 ∧ i = 3 * g + c :=
      ⟨i / 3, i % 3, Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
    have hg := mono (g := g + 1) (k := d.P - (g + 1)) hv (by omega)
    rw [Nat.add_sub_of_le (by omega)] at hg
    refine lt_of_lt_of_le ?_ hg
    interval_cases c
    · exact succ hv (by omega)
    · exact h.next v hv g (by omega)
    · exact (h.third v hv g (by omega) (.inl (by omega))).2
  -- Too few rows would leave no slot below `T` for the first column of any row.
  have wide : d.q + 1 ≤ d.V := by
    by_contra! hq
    have h₁ : d.L * d.V + d.L ≤ d.E := Nat.mul_le_mul_left d.L hq
    have h₂ : 3 * d.P * d.V + 3 * d.P ≤ 3 * d.P * (d.q + 1) := Nat.mul_le_mul_left _ hq
    have h₃ : d.R * d.V ≤ d.R * (d.q + 1) := Nat.mul_le_mul_left _ hq.le
    have h₄ : d.T = 3 * d.P * d.V + 3 * (d.R * d.V) := by rw [T, hL]; ring
    have lt := h.lt 0 hV (3 * d.P) (by omega)
    have hT : d.T = d.L * d.V := rfl
    obtain ⟨e, _, r, _, ht⟩ := of_slot (d := d) (t := x 0 (3 * d.P)) (by omega)
      (by rw [h.kind 0 hV _ (by omega)]; exact low_iff.mpr le_rfl)
    have hP : d.P = d.R * (d.q + 1) + 1 := rfl
    have hZ : d.Z = 3 * d.P * (d.q + 1) + d.q * d.R := rfl
    omega
  have hET : d.E ≤ d.T := Nat.mul_le_mul_left d.L wide
  have surj {t : ℕ} (ht : t < d.T) : ∃ v < d.V, ∃ i < d.L, x v i = t := by
    have := eq_of_subset_of_card_le (s := (range d.V ×ˢ range d.L).image fun a => x a.1 a.2)
      (t := range d.T) (fun t ht => by
        obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
        rw [mem_product, mem_range, mem_range] at ha
        exact mem_range.mpr (h.lt _ ha.1 _ ha.2)) (by
        rw [card_image_of_injOn fun a ha b hb e => ?_, card_product, card_range, card_range,
          card_range, T, Nat.mul_comm]
        simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at ha hb
        exact Prod.ext_iff.mpr (h.inj _ ha.1 _ ha.2 _ hb.1 _ hb.2 e))
    obtain ⟨a, ha, e⟩ := mem_image.mp (this.symm ▸ mem_range.mpr ht)
    rw [mem_product, mem_range, mem_range] at ha
    exact ⟨_, ha.1, _, ha.2, e⟩
  -- Select the rows that reach their first column before `E`.
  let S := (range d.V).filter fun v => x v (3 * d.P) < d.E
  have hS {v : ℕ} (hv : v ∈ S) : v < d.V ∧ x v (3 * d.P) < d.E := by simpa [S] using hv
  have few : S.card ≤ d.q + 1 := by
    by_contra! hc
    have := card_le_card_of_injOn (s := S ×ˢ range (3 * d.P)) (t := range d.E)
      (fun a => x a.1 a.2) (fun a ha => by
        rw [mem_coe, mem_product, mem_range] at ha
        exact mem_coe.mpr (mem_range.mpr ((pad (hS ha.1).1 ha.2).trans (hS ha.1).2)))
      (fun a ha b hb e => by
        rw [mem_coe, mem_product, mem_range] at ha hb
        exact Prod.ext_iff.mpr (h.inj _ (hS ha.1).1 _ (by omega) _ (hS hb.1).1 _ (by omega) e))
    rw [card_product, card_range, card_range] at this
    have h₁ : (d.q + 2) * (3 * d.P) ≤ _ := Nat.mul_le_mul_right (3 * d.P) hc
    have h₂ := d.E_add
    omega
  -- Counting shows that the slots of processor `0` before `E` run exactly the first tasks of the
  -- column blocks of these rows, so there are `q + 1` rows, each with one such task per block.
  let U := (range d.R ×ˢ range (d.q + 1)).image fun a => d.Z + (d.w * a.1 + a.2)
  let I := (S ×ˢ range d.R).image fun a => x a.1 (3 * (d.P + a.2))
  have hU : U.card = d.R * (d.q + 1) := by
    rw [card_image_of_injOn fun a ha b hb e => ?_, card_product, card_range, card_range]
    rw [mem_coe, mem_product, mem_range, mem_range] at ha hb
    exact Prod.ext_iff.mpr (pair_inj (d := d.w) (by omega) (by omega) (Nat.add_left_cancel e))
  have hUI : U ⊆ I := by
    intro t ht
    obtain ⟨⟨e, r⟩, ha, rfl⟩ := mem_image.mp ht
    rw [mem_product, mem_range, mem_range] at ha
    have lt := d.block_lt ha.1 (r := r) (by omega)
    obtain ⟨v, hv, i, hi, hx⟩ := surj (lt.trans_le hET)
    have low : d.low i = true := by
      rw [← h.kind v hv i hi, hx, d.slot_block ha.1 (by omega)]
      exact decide_eq_true (by omega)
    simp only [Layout.low, Bool.and_eq_true, decide_eq_true_eq] at low
    obtain ⟨g, rfl⟩ : ∃ g, i = 3 * (d.P + g) := ⟨i / 3 - d.P, by omega⟩
    exact mem_image.mpr ⟨(v, g), mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hv,
      (mono hv (by omega)).trans_lt (hx ▸ lt)⟩, mem_range.mpr (by omega)⟩, hx⟩
  have hI : I.card ≤ d.R * S.card :=
    card_image_le.trans_eq (by rw [card_product, card_range, Nat.mul_comm])
  have hIU : U = I := eq_of_subset_of_card_le hUI
    (hI.trans ((Nat.mul_le_mul_left _ few).trans_eq hU.symm))
  have hc : S.card = d.q + 1 :=
    le_antisymm few (Nat.le_of_mul_le_mul_left (hU ▸ hIU ▸ hI) hR)
  have head {v : ℕ} (hv : v ∈ S) :
      ∀ e < d.R, ∃ r ≤ d.q, x v (3 * (d.P + e)) = d.Z + (d.w * e + r) := by
    have loc : ∀ e < d.R, ∃ b < d.R, ∃ r ≤ d.q, x v (3 * (d.P + e)) = d.Z + (d.w * b + r) := by
      intro e he
      have : x v (3 * (d.P + e)) ∈ I :=
        mem_image.mpr ⟨(v, e), mem_product.mpr ⟨hv, mem_range.mpr he⟩, rfl⟩
      rw [← hIU] at this
      obtain ⟨a, ha, e'⟩ := mem_image.mp this
      rw [mem_product, mem_range, mem_range] at ha
      exact ⟨_, ha.1, _, Nat.le_of_lt_succ ha.2, e'.symm⟩
    choose! b hb r hr hx using loc
    have := steady (s := b) (fun e he => (gap (hb _ he) (hr _ he)
      (t := x v (3 * (d.P + e) + 1))
      (by rw [← hx e (by omega)]; exact h.first v (hS hv).1 _ (by omega))
      (by rw [← hx _ he]; exact h.next v (hS hv).1 _ (by omega))
      (by rw [h.kind v (hS hv).1 _ (by omega)]; simp [low])).1) hb
    exact fun e he => ⟨r e, hr e he, by rw [hx e he, this e he]⟩
  -- Two rows hit in one column would need `q + 3` of the `q + 2` slots of processor `1` there.
  refine ⟨S, filter_subset _ _, hc, fun e he u hu v hv hue hve => ?_⟩
  by_contra ne
  have inside {z c : ℕ} (hz : z ∈ S) (hc : c = 1 ∨ c = 2 ∧ hit z e) :
      x z (3 * (d.P + e) + c) ∈ Ico (d.Z + (d.w * e + (d.q + 1))) (d.Z + (d.w * e + d.w)) := by
    have hz' := (hS hz).1
    obtain ⟨r, hr, h₁⟩ := head hz e (by omega)
    obtain ⟨r', hr', h₂⟩ := head hz (e + 1) he
    have f := h₁ ▸ h.first z hz' (d.P + e) (by omega)
    have n := (h.next z hz' (d.P + e) (by omega)).trans_eq h₂
    have := gap he hr' (t := x z (3 * (d.P + e) + c)) (by
        rcases hc with rfl | ⟨rfl, hc⟩
        · exact f
        · exact f.trans (h.third z hz' _ (by omega) (.inr (by rwa [Nat.add_sub_cancel_left]))).1)
      (by
        rcases hc with rfl | ⟨rfl, hc⟩
        · exact n
        · exact (h.third z hz' (d.P + e) (by omega)
            (.inr (by rwa [Nat.add_sub_cancel_left]))).2.trans_eq h₂)
      (by
        rw [h.kind z hz' _ (by omega), low, Bool.and_eq_false_iff]
        exact .inr (decide_eq_false (by omega)))
    exact mem_Ico.mpr ⟨this.2.1, this.2.2⟩
  let D := S ×ˢ {1} ∪ {u, v} ×ˢ {2}
  have hD {a : ℕ × ℕ} (ha : a ∈ D) : a.1 ∈ S ∧ (a.2 = 1 ∨ a.2 = 2 ∧ hit a.1 e) := by
    simp only [D, mem_union, mem_product, mem_singleton, mem_insert] at ha
    rcases ha with ha | ⟨ha | ha, hb⟩
    · exact ⟨ha.1, .inl ha.2⟩
    · exact ha ▸ ⟨hu, .inr ⟨hb, hue⟩⟩
    · exact ha ▸ ⟨hv, .inr ⟨hb, hve⟩⟩
  have := card_le_card_of_injOn (s := D) (fun a => x a.1 (3 * (d.P + e) + a.2))
    (fun a ha => mem_coe.mpr (inside (hD ha).1 (hD ha).2)) (fun a ha b hb eq => by
      have hc := hD ha
      have hc' := hD hb
      have := h.inj _ (hS hc.1).1 _ (by omega) _ (hS hc'.1).1 _ (by omega) eq
      exact Prod.ext this.1 (Nat.add_left_cancel this.2))
  rw [Nat.card_Ico, card_union_of_disjoint (disjoint_left.mpr fun a ha hb => by
    simp only [mem_product, mem_singleton] at ha hb
    omega), card_product, card_product, card_singleton, card_singleton, card_pair ne, hc] at this
  omega

/-! ### From independent rows to a schedule -/

-- An order of the rows that starts with the selected ones.
private theorem exists_rank {S : Finset ℕ} (hS : S ⊆ range d.V) (hc : S.card = d.q + 1) :
    ∃ σ : ℕ → ℕ, (∀ v < d.V, σ v < d.V) ∧ (∀ u < d.V, ∀ v < d.V, σ u = σ v → u = v) ∧
      ∀ v < d.V, (σ v ≤ d.q ↔ v ∈ S) := by
  let l := S.toList ++ (range d.V \ S).toList
  have mem {v : ℕ} (hv : v < d.V) : v ∈ l := by
    by_cases h : v ∈ S <;> simp [l, h, hv]
  have len : l.length = d.V := by
    have := card_sdiff_add_card_eq_card hS
    rw [card_range] at this
    simpa [l, Nat.add_comm] using this
  refine ⟨fun v => l.idxOf v, fun v hv => len ▸ List.idxOf_lt_length_iff.mpr (mem hv),
    fun u hu v _ h => (List.idxOf_inj (mem hu)).mp h, fun v _ => ?_⟩
  simp only [l, List.idxOf_append, mem_toList, length_toList, hc]
  split
  · rename_i h
    have := List.idxOf_lt_length_iff.mpr (mem_toList.mpr h)
    rw [length_toList, hc] at this
    exact iff_of_true (by omega) h
  · rename_i h
    exact iff_of_false (by omega) h

variable (d) in
-- The slot of task `i` in the row of rank `z`; `pos e` is the rank of the row hit in column `e`.
private def place (pos : ℕ → ℕ) (z i : ℕ) : ℕ :=
  if d.q < z then d.L * z + i
  else if i < 3 * d.P then 3 * d.P * z + i
  else if i % 3 = 0 then d.Z + (d.w * (i / 3 - d.P) + z)
  else if i % 3 = 1 then d.Z + (d.w * (i / 3 - d.P) + (d.q + 1 + z))
  else if z = pos (i / 3 - d.P) then d.Z + (d.w * (i / 3 - d.P) + (2 * d.q + 2))
  else 3 * d.P * (d.q + 1) + (d.q * (i / 3 - d.P) + if z < pos (i / 3 - d.P) then z else z - 1)

section place

variable {pos : ℕ → ℕ} {z i e c r : ℕ}

private theorem place_late (hz : d.q < z) : d.place pos z i = d.L * z + i := ite_eq_left hz

private theorem place_pad (hz : z ≤ d.q) (hi : i < 3 * d.P) :
    d.place pos z i = 3 * d.P * z + i := by
  rw [place, ite_eq_right (Nat.not_lt.mpr hz), ite_eq_left hi]

private theorem place_col (hz : z ≤ d.q)
    (h : c = 0 ∧ r = z ∨ c = 1 ∧ r = d.q + 1 + z ∨ c = 2 ∧ z = pos e ∧ r = 2 * d.q + 2) :
    d.place pos z (3 * (d.P + e) + c) = d.Z + (d.w * e + r) := by
  have he : (3 * (d.P + e) + c) / 3 - d.P = e := by omega
  have hc : (3 * (d.P + e) + c) % 3 = c := by omega
  rw [place, ite_eq_right (Nat.not_lt.mpr hz), ite_eq_right (by omega), he, hc]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h, rfl⟩
  · rfl
  · rfl
  · simp [← h]

private theorem place_first (hz : z ≤ d.q) :
    d.place pos z (3 * (d.P + e)) = d.Z + (d.w * e + z) :=
  place_col (c := 0) hz (.inl ⟨rfl, rfl⟩)

private theorem place_free (hz : z ≤ d.q) (h : z ≠ pos e) :
    d.place pos z (3 * (d.P + e) + 2) =
      3 * d.P * (d.q + 1) + (d.q * e + if z < pos e then z else z - 1) := by
  have he : (3 * (d.P + e) + 2) / 3 - d.P = e := by omega
  have hc : (3 * (d.P + e) + 2) % 3 = 2 := by omega
  rw [place, ite_eq_right (Nat.not_lt.mpr hz), ite_eq_right (by omega), he, hc]
  simp [h]

private theorem place_cases (hpos : ∀ e, pos e ≤ d.q) (hi : i < d.L) :
    (d.q < z ∧ d.place pos z i = d.L * z + i ∧ d.E ≤ d.place pos z i) ∨
    (z ≤ d.q ∧ i < 3 * d.P ∧ d.place pos z i = 3 * d.P * z + i ∧
      d.place pos z i < 3 * d.P * (d.q + 1)) ∨
    (z ≤ d.q ∧ ∃ e < d.R, ∃ c, ∃ r < d.w, i = 3 * (d.P + e) + c ∧
      (c = 0 ∧ r = z ∨ c = 1 ∧ r = d.q + 1 + z ∨ c = 2 ∧ z = pos e ∧ r = 2 * d.q + 2) ∧
      d.place pos z i = d.Z + (d.w * e + r) ∧ d.place pos z i < d.E) ∨
    (z ≤ d.q ∧ ∃ e < d.R, ∃ r < d.q, i = 3 * (d.P + e) + 2 ∧ z ≠ pos e ∧
      r = (if z < pos e then z else z - 1) ∧
      d.place pos z i = 3 * d.P * (d.q + 1) + (d.q * e + r) ∧ d.place pos z i < d.Z) := by
  have hw : d.w = 2 * d.q + 3 := rfl
  have hL : d.L = 3 * (d.P + d.R) := rfl
  by_cases hz : d.q < z
  · rw [place_late hz]
    exact .inl ⟨hz, rfl, (Nat.mul_le_mul_left d.L hz).trans (Nat.le_add_right _ _)⟩
  rw [Nat.not_lt] at hz
  by_cases hP : i < 3 * d.P
  · have : 3 * d.P * z + 3 * d.P ≤ 3 * d.P * (d.q + 1) :=
      Nat.mul_le_mul_left (3 * d.P) (Nat.succ_le_succ hz)
    rw [place_pad hz hP]
    exact .inr (.inl ⟨hz, hP, rfl, by omega⟩)
  obtain ⟨e, c, hc, rfl⟩ : ∃ e c, c < 3 ∧ i = 3 * (d.P + e) + c :=
    ⟨i / 3 - d.P, i % 3, Nat.mod_lt _ (by decide), by omega⟩
  have he : e < d.R := by omega
  by_cases h : c = 2 ∧ z ≠ pos e
  · obtain ⟨rfl, h⟩ := h
    have hr : (if z < pos e then z else z - 1) < d.q := by
      have := hpos e
      split <;> omega
    have := Nat.mul_le_mul_left d.q (Nat.succ_le_of_lt he)
    rw [Nat.mul_succ] at this
    have hZ : d.Z = 3 * d.P * (d.q + 1) + d.q * d.R := rfl
    rw [place_free hz h]
    exact .inr (.inr (.inr ⟨hz, e, he, _, hr, rfl, h, rfl, rfl, by omega⟩))
  · obtain ⟨r, hr, h⟩ : ∃ r < d.w, c = 0 ∧ r = z ∨ c = 1 ∧ r = d.q + 1 + z ∨
        c = 2 ∧ z = pos e ∧ r = 2 * d.q + 2 := by
      interval_cases c
      · exact ⟨z, by omega, by simp⟩
      · exact ⟨d.q + 1 + z, by omega, by simp⟩
      · exact ⟨2 * d.q + 2, by omega, by simpa using h⟩
    rw [place_col hz h]
    exact .inr (.inr (.inl ⟨hz, e, he, c, r, hr, rfl, h, rfl, d.block_lt he hr⟩))

end place

private theorem runs_of_choice {hit : ℕ → ℕ → Prop} {S : Finset ℕ} (h : d.Choice hit S) :
    ∃ x, d.Runs hit x := by
  obtain ⟨hS, hc, free⟩ := h
  obtain ⟨σ, hσ, inj, sel⟩ := exists_rank hS hc
  -- The rank of the selected row hit in column `e`, or `0`.
  have hpos : ∀ e, ∃ k ≤ d.q, ∀ v ∈ S, e + 1 < d.R → hit v e → σ v = k := by
    intro e
    by_cases h : e + 1 < d.R ∧ ∃ v ∈ S, hit v e
    · obtain ⟨he, v, hv, hve⟩ := h
      exact ⟨σ v, (sel v (mem_range.mp (hS hv))).mpr hv, fun u hu _ hue =>
        congrArg σ (free e he u hu v hv hue hve)⟩
    · exact ⟨0, Nat.zero_le _, fun v hv he hve => (h ⟨he, v, hv, hve⟩).elim⟩
  choose pos hpos hit' using hpos
  have hw : d.w = 2 * d.q + 3 := rfl
  have hL : d.L = 3 * (d.P + d.R) := rfl
  have hZ : 3 * d.P * (d.q + 1) ≤ d.Z := Nat.le_add_right _ _
  have hE : d.Z ≤ d.E := d.E_eq ▸ Nat.le_add_right _ _
  have wide : d.E ≤ d.T := Nat.mul_le_mul_left d.L (by simpa [hc] using card_le_card hS)
  have cases {v i : ℕ} (hi : i < d.L) := place_cases (z := σ v) hpos hi
  have up {z g c : ℕ} (hz : z ≤ d.q) (hg : g + 1 < d.P + d.R)
      (h : c = 1 ∨ c = 2 ∧ (g < d.P ∨ z = pos (g - d.P))) :
      d.place pos z (3 * g + c) < d.place pos z (3 * g + 3) := by
    by_cases hP : g + 1 < d.P
    · rw [place_pad hz (by omega), place_pad hz (by omega)]
      omega
    · obtain ⟨e, he⟩ : ∃ e, g + 1 = d.P + e := Nat.exists_eq_add_of_le (Nat.not_lt.mp hP)
      rw [show 3 * g + 3 = 3 * (d.P + e) by omega, place_first hz]
      rcases e with _ | e
      · have : 3 * d.P * z + 3 * d.P ≤ 3 * d.P * (d.q + 1) :=
          Nat.mul_le_mul_left (3 * d.P) (Nat.succ_le_succ hz)
        rw [place_pad hz (by omega)]
        omega
      · obtain rfl : g = d.P + e := by omega
        rw [Nat.add_sub_cancel_left] at h
        rcases h with rfl | ⟨rfl, h⟩
        · rw [place_col hz (.inr (.inl ⟨rfl, rfl⟩)), Nat.mul_succ]
          omega
        · rw [place_col hz (.inr (.inr ⟨rfl, h.resolve_left (by omega), rfl⟩)), Nat.mul_succ]
          omega
  refine ⟨fun v i => d.place pos (σ v) i, fun v hv i hi => ?_, fun v hv i hi => ?_,
    fun v hv i hi u hu j hj e => ?_, fun v hv g hg => ?_, fun v hv g hg => ?_,
    fun v hv g hg h => ?_⟩
  · rcases cases (v := v) hi with ⟨_, e, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h⟩
    · exact e ▸ d.cell_lt (hσ v hv) hi
    all_goals omega
  · rcases cases (v := v) hi with ⟨_, e, h⟩ | ⟨_, hP, _, h⟩ | ⟨_, e, he, c, r, hr, rfl, hc, h, _⟩ |
      ⟨_, _, _, _, _, rfl, _, _, _, h⟩
    · rw [slot, ite_eq_right (by simpa using h), e, d.cell_mod hi]
    · simp [slot, low, h.trans_le (hZ.trans hE), Nat.not_le.mpr (h.trans_le hZ),
        Nat.not_le.mpr hP]
    · rw [h, d.slot_block he hr, low, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    · simp [slot, low, h.trans_le hE, h]
  · suffices σ v = σ u ∧ i = j from ⟨inj v hv u hu this.1, this.2⟩
    rcases cases (v := v) hi with ⟨_, e₁, _⟩ | ⟨_, hi', e₁, _⟩ |
      ⟨_, a, _, c, r, hr, rfl, hc, e₁, _⟩ | ⟨_, a, _, r, hr, rfl, ne, hr', e₁, _⟩ <;>
    rcases cases (v := u) hj with ⟨_, e₂, _⟩ | ⟨_, hj', e₂, _⟩ |
      ⟨_, b, _, c', k, hk, rfl, hc', e₂, _⟩ | ⟨_, b, _, k, hk, rfl, ne', hk', e₂, _⟩ <;>
    try omega
    · exact pair_inj hi hj (by omega)
    · exact pair_inj hi' hj' (by omega)
    · obtain ⟨rfl, rfl⟩ := pair_inj (x := a) (y := b) hr hk (by omega)
      omega
    · obtain ⟨rfl, rfl⟩ := pair_inj (x := a) (y := b) hr hk (by omega)
      split_ifs at hr' hk' <;> omega
  all_goals
    by_cases hz : d.q < σ v
    · simp only [place_late hz]
      omega
    rw [Nat.not_lt] at hz
  · by_cases hP : g < d.P
    · rw [place_pad hz (by omega), place_pad hz (by omega)]
      omega
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hP)
      rw [place_first hz, place_col hz (.inr (.inl ⟨rfl, rfl⟩))]
      omega
  · exact up hz hg (.inl rfl)
  · have h' : g < d.P ∨ σ v = pos (g - d.P) := or_iff_not_imp_left.mpr fun hP =>
      hit' _ v ((sel v hv).mp hz) (by omega) (h.resolve_left hP)
    refine ⟨?_, up hz hg (.inr ⟨rfl, h'⟩)⟩
    by_cases hP : g < d.P
    · rw [place_pad hz (by omega), place_pad hz (by omega)]
      omega
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hP)
      have := h'.resolve_left hP
      rw [Nat.add_sub_cancel_left] at this
      rw [place_col hz (.inr (.inl ⟨rfl, rfl⟩)), place_col hz (.inr (.inr ⟨rfl, this, rfl⟩))]
      omega

end Layout

/-! ### The reduction from INDEPENDENT SET -/

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode bitDecode_bitEncode)
open DensestKSubgraph (DensestKSubgraphInstance)
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

-- In column `e` the third tasks of the two ends of edge `e` stay in the chains of their rows.
private def links (d : Layout) (es : List (ℕ × ℕ)) : List ℕ :=
  es.zipIdx.flatMap fun p => [d.L * p.1.1 + (3 * (d.P + p.2) + 2),
    d.L * p.1.2 + (3 * (d.P + p.2) + 2)]

private def graphInst (d : Layout) (es : List (ℕ × ℕ)) : TwoProcessorUnitDedicatedChainsInstance :=
  d.inst fun t => decide (t ∈ links d es)

private theorem hit_iff {d : Layout} {es : List (ℕ × ℕ)} {v e : ℕ} (hR : es.length < d.R)
    (he : e < d.R) : d.Hit (fun t => decide (t ∈ links d es)) v e ↔
      ∃ h : e < es.length, v = es[e].1 ∨ v = es[e].2 := by
  have hL : d.L = 3 * (d.P + d.R) := rfl
  simp only [Layout.Hit, links, decide_eq_true_eq, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨p, i⟩, hp, h⟩
    obtain ⟨hi, hp⟩ := List.mem_zipIdx' hp
    change p = es[i] at hp
    subst hp
    have := h.imp (pair_inj (by omega) (by omega)) (pair_inj (by omega) (by omega))
    obtain rfl : e = i := by omega
    exact ⟨hi, this.imp And.left And.left⟩
  · rintro ⟨h, hv⟩
    refine ⟨(es[e], e), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h), ?_⟩
    rcases hv with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

-- Row `n` is an isolated vertex, so `k + 1` rows are selected. The last column is no edge.
private theorem graphInst_iff {d : Layout} {n : ℕ} {es : List (ℕ × ℕ)} (hV : d.V = n + 1)
    (hR : d.R = es.length + 1) (hes : ∀ p ∈ es, p.1 < p.2 ∧ p.2 < n) :
    twoProcessorUnitDedicatedChainsTotalCompletionDec (bitEncode (graphInst d es)) = true ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ S.card = d.q ∧ ∀ p ∈ es, p.1 ∈ S → p.2 ∉ S := by
  rw [twoProcessorUnitDedicatedChainsTotalCompletionDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨x, hx⟩ := Layout.runs_of_feasible h
    obtain ⟨S, hS, hc, free⟩ := Layout.exists_choice hx (by omega) (by omega)
    obtain ⟨S', hS', hc'⟩ := exists_subset_card_eq (s := S.erase n) (n := d.q)
      ((Nat.sub_le_sub_right hc.ge 1).trans pred_card_le_card_erase)
    refine ⟨S', fun v hv => ?_, hc', fun p hp h₁ h₂ => ?_⟩
    · obtain ⟨hv, hv'⟩ := mem_erase.mp (hS' hv)
      have := mem_range.mp (hS hv')
      omega
    · obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hp
      exact (hes _ hp).1.ne (free e (by omega) _ (mem_of_mem_erase (hS' h₁)) _
        (mem_of_mem_erase (hS' h₂)) ((hit_iff (by omega) (by omega)).mpr ⟨he, .inl rfl⟩)
        ((hit_iff (by omega) (by omega)).mpr ⟨he, .inr rfl⟩))
  · rintro ⟨S, hS, hc, free⟩
    refine ⟨d.inst_wf (by omega) _, ?_⟩
    suffices h : d.Choice (d.Hit fun t => decide (t ∈ links d es)) (insert n S) by
      obtain ⟨x, hx⟩ := Layout.runs_of_choice h
      exact Layout.feasible_of_runs hx
    refine ⟨fun v hv => mem_range.mpr ?_, ?_, fun e he u hu v hv hue hve => ?_⟩
    · rcases mem_insert.mp hv with rfl | hv
      · omega
      · have := hS v hv
        omega
    · rw [card_insert_of_notMem fun h => lt_irrefl _ (hS n h), hc]
    · obtain ⟨h, hue⟩ := (hit_iff (by omega) (by omega)).mp hue
      obtain ⟨_, hve⟩ := (hit_iff (by omega) (by omega)).mp hve
      have hp := hes _ (List.getElem_mem h)
      have hf := free _ (List.getElem_mem h)
      have old {w : ℕ} (hw : w ∈ insert n S) (h : w < n) : w ∈ S :=
        (mem_insert.mp hw).resolve_left h.ne
      by_contra ne
      rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
      · exact ne rfl
      · exact hf (old hu (by omega)) (old hv (by omega))
      · exact hf (old hv (by omega)) (old hu (by omega))
      · exact ne rfl

/-! ### The map on bit strings -/

-- The input bounds the numbers `n` and `k`, which the graph data hold in binary.
private abbrev Input := List Bool × DensestKSubgraphInstance

private def layout (x : Input) : Layout where
  V := min x.2.1 (x.1.length + 1) + 1
  q := min x.2.2.2.1 (x.1.length + 1)
  R := x.2.2.1.length + 1

-- Malformed graph encodings become the graph without vertices and the target `1`.
private def parse (x : List Bool) : Input :=
  (x, (bitDecode (cliqueToDensest x)).elim (0, [], 1, 0) id)

private def reduce (x : List Bool) : List Bool :=
  bitEncode (graphInst (layout (parse x)) (parse x).2.2.1)

private theorem indep_iff {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔ ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ S.card = k ∧
      ∀ p ∈ edgesOfBits n bits, p.1 ∈ S → p.2 ∉ S := by
  simp only [← SimpleGraph.isNClique_compl, ← toGraph_map_not hb, exists_natClique_iff]
  refine exists_congr fun S => and_congr_right fun hS => and_congr_right fun _ => ?_
  constructor
  · intro h p hp h₁ h₂
    have hlt := edge_increasing hp
    have := h _ h₁ _ h₂ hlt.1
    rw [adjBits_map_not hb hlt.1.ne (hS _ h₁) hlt.2, (mem_edges hb hlt.1 hlt.2).mp hp] at this
    exact Bool.false_ne_true this
  · intro h u hu v hv huv
    rw [adjBits_map_not hb huv.ne (hS u hu) (hS v hv), Bool.not_eq_true', ← Bool.not_eq_true,
      ← mem_edges hb huv (hS v hv)]
    exact fun hp => h _ hp hu hv

private theorem reduce_correct (x : List Bool) :
    indSetDec x = twoProcessorUnitDedicatedChainsTotalCompletionDec (reduce x) := by
  have bad (h : cliqueToDensest x = []) :
      twoProcessorUnitDedicatedChainsTotalCompletionDec (reduce x) = false := by
    have hp : parse x = (x, 0, [], 1, 0) := by
      rw [parse, h]; rfl
    rw [← Bool.not_eq_true, reduce, hp, graphInst_iff (n := 0) (by simp [layout]) rfl (by simp)]
    rintro ⟨S, hS, hc, _⟩
    rw [eq_empty_of_forall_notMem fun v hv => Nat.not_lt_zero v (hS v hv)] at hc
    simp [layout] at hc
  cases hx : decodeKG x with
  | none => rw [indSetDec, kgDec_of_decodeKG_eq_none hx, bad (by rw [cliqueToDensest, hx])]
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    have hs : indSetDec x = true ↔ bits.length = (pairs n).length ∧
        ∃ s, (toGraph n bits).IsNIndepSet k s := by
      rw [decodeKG_eq_some_iff.mp hx, indSetDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · have hp : parse x = (x, n, edgesOfBits n bits, k, k.choose 2) := by
        simp [parse, cliqueToDensest, hx, hb, bitDecode_bitEncode]
      have hl : n ≤ x.length + 1 ∧ k ≤ x.length + 1 := by
        rw [decodeKG_eq_some_iff.mp hx, encodeKG]
        simp only [List.length_append, List.length_cons, List.length_replicate]
        omega
      have hq : (layout (x, n, edgesOfBits n bits, k, k.choose 2)).q = k := min_eq_left hl.2
      rw [Bool.eq_iff_iff, hs, and_iff_right hb, indep_iff hb, reduce, hp, graphInst_iff
        (n := n) (congrArg (· + 1) (min_eq_left hl.1)) rfl fun p => edge_increasing, hq]
    · rw [bad (by simp [cliqueToDensest, hx, hb]), ← Bool.not_eq_true, hs]
      exact fun h => hb h.1

/-! ### Polynomial time -/

open ComplexityTheory (IsPolyTime)
open Cslib.Complexity.PolynomialEncoding
open PolyRaw (const fst snd natLt natEq succ boolOp)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

section poly

variable {α : Type} [BitstringEncoding α]

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp natLt

private theorem polyLe {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a ≤ g a) := (hf.pair hg).comp BinaryNatArith.natLe_raw

private theorem polyMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a := (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem polyMem {t : α → ℕ} {l : α → List ℕ} (ht : PolyRaw t) (hl : PolyRaw l) :
    PolyRaw fun a => decide (t a ∈ l a) := by
  have h := PolyRaw.listFlatMap (f := fun a y => if decide (t a = y) then [y] else []) hl
    ((((fst.comp ht).pair snd).comp natEq).ite snd.singleton PolyRaw.nil)
  refine (polyLt (const 0) (h.comp PolyRaw.length)).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.length_pos_iff_exists_mem]
  simp

private structure PolyLayout (D : α → Layout) : Prop where
  V : PolyRaw fun a => (D a).V
  q : PolyRaw fun a => (D a).q
  R : PolyRaw fun a => (D a).R

namespace PolyLayout

variable {D : α → Layout} (h : PolyLayout D)
include h

private theorem before {β : Type} [BitstringEncoding β] :
    PolyLayout fun a : α × β => D a.1 := ⟨fst.comp h.V, fst.comp h.q, fst.comp h.R⟩

private theorem P : PolyRaw fun a => (D a).P := (h.R.natMul (h.q.comp succ)).comp succ

private theorem L : PolyRaw fun a => (D a).L := (const 3).natMul (h.P.natAdd h.R)

private theorem T : PolyRaw fun a => (D a).T := h.L.natMul h.V

private theorem Z : PolyRaw fun a => (D a).Z :=
  (((const 3).natMul h.P).natMul (h.q.comp succ)).natAdd (h.q.natMul h.R)

private theorem low {i : α → ℕ} (hi : PolyRaw i) : PolyRaw fun a => (D a).low (i a) :=
  boolOp Bool.and (polyLe ((const 3).natMul h.P) hi)
    (((polyMod hi (const 3)).pair (const 0)).comp natEq)

private theorem slot {t : α → ℕ} (ht : PolyRaw t) : PolyRaw fun a => (D a).slot (t a) :=
  (polyLt ht (h.L.natMul (h.q.comp succ))).ite
    (boolOp Bool.and (polyLe h.Z ht)
      (polyLe (polyMod (ht.natSub h.Z) (((const 2).natMul h.q).natAdd (const 3))) h.q))
    (h.low (polyMod ht h.L))

private theorem proc {i : α → ℕ} (hi : PolyRaw i) : PolyRaw fun a => (D a).proc (i a) :=
  have hl := h.low (polyMod (hi.natSub h.T) h.L)
  ((polyLt hi h.T).ite (h.slot hi) (boolOp (fun b _ => !b) hl hl)).ite (const 1) (const 0)

section inst

variable {l : α → List ℕ} (hl : PolyRaw l)
include hl

private theorem linked {t : α → ℕ} (ht : PolyRaw t) :
    PolyRaw fun a => (D a).linked (fun t => decide (t ∈ l a)) (t a) :=
  boolOp Bool.or (polyLe (polyMod ht (const 3)) (const 1))
    (boolOp Bool.or (polyLt (polyMod ht h.L) ((const 3).natMul h.P)) (polyMem ht hl))

private theorem act {i : α → ℕ} (hi : PolyRaw i) :
    PolyRaw fun a => (D a).act (fun t => decide (t ∈ l a)) (i a) :=
  (polyLt hi h.T).ite (polyLt (hi.comp succ) h.T)
    (boolOp Bool.and (h.linked hl (hi.natSub h.T))
      (polyLt ((polyMod (hi.natSub h.T) h.L).natAdd (const 2)) h.L))

private theorem nx {i : α → ℕ} (hi : PolyRaw i) :
    PolyRaw fun a => (D a).nx (fun t => decide (t ∈ l a)) (i a) :=
  (boolOp Bool.or (polyLt hi h.T) (h.linked hl ((hi.natSub h.T).comp succ))).ite
    (hi.comp succ) (hi.natAdd (const 2))

private theorem inst (hr : PolyRaw fun a => List.range (2 * (D a).T)) :
    PolyRaw fun a => (D a).inst fun t => decide (t ∈ l a) := by
  have hl' : PolyRaw fun p : α × ℕ => l p.1 := fst.comp hl
  have procs := PolyRaw.listMap (f := fun a i => [(D a).proc i]) hr (h.before.proc snd).singleton
  have arcs := PolyRaw.listFlatMap (f := fun a i => if (D a).act (fun t => decide (t ∈ l a)) i then
    [(i, (D a).nx (fun t => decide (t ∈ l a)) i)] else []) hr
    ((h.before.act hl' snd).ite (snd.pair (h.before.nx hl' snd)).singleton PolyRaw.nil)
  refine (((const 2).pair (procs.pair (h.T.natMul (h.T.comp succ)))).pair arcs).congr fun a => ?_
  rw [Layout.inst, build, List.filterMap_eq_flatMap_toList]
  congr 2
  funext i
  split <;> rfl

end inst

private theorem graphInst {es : α → List (ℕ × ℕ)} (he : PolyRaw es)
    (hr : PolyRaw fun a => List.range (2 * (D a).T)) :
    PolyRaw fun a => graphInst (D a) (es a) := by
  have hp {f : (ℕ × ℕ) × ℕ → ℕ} (hf : PolyRaw f) : PolyRaw fun a : α × ((ℕ × ℕ) × ℕ) =>
      (D a.1).L * f a.2 + (3 * ((D a.1).P + a.2.2) + 2) :=
    (h.before.L.natMul (snd.comp hf)).natAdd (((const 3).natMul
      (h.before.P.natAdd (snd.comp snd))).natAdd (const 2))
  have hl : PolyRaw fun a => links (D a) (es a) := PolyRaw.listFlatMapIdx
    (f := fun a (p : (ℕ × ℕ) × ℕ) => [(D a).L * p.1.1 + (3 * ((D a).P + p.2) + 2),
      (D a).L * p.1.2 + (3 * ((D a).P + p.2) + 2)]) he
    ((hp (fst.comp fst)).cons (hp (fst.comp snd)).singleton)
  exact h.inst hl hr

end PolyLayout

private theorem polyMin {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => min (f a) (g a) :=
  (hf.natSub (hf.natSub hg)).congr fun _ => Nat.sub_sub_eq_min _ _

end poly

private theorem polyParse : PolyRaw parse := by
  have hc := PolyRaw.decodeElim (g := id) (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        FrameLoop.polyDecodable_nat)) (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
          FrameLoop.polyDecodable_nat))) PolyRaw.id ((0, [], 1, 0) : DensestKSubgraphInstance)
  exact PolyRaw.id.pair (PolyRaw.of_bits (isPolyTime_cliqueToDensest.comp hc))

private theorem polyLayout : PolyLayout layout := by
  have hn := (fst (α := List Bool) (β := DensestKSubgraphInstance)).comp PolyRaw.length
  exact ⟨(polyMin PolyRaw.snd_fst (hn.comp succ)).comp succ,
    polyMin (snd.comp (snd.comp PolyRaw.snd_fst)) (hn.comp succ),
    ((snd.comp PolyRaw.snd_fst).comp PolyRaw.length).comp succ⟩

open Polynomial in
private theorem polyRange : PolyRaw fun x => List.range (2 * (layout x).T) := by
  have hT : PolyRaw fun x => 2 * (layout x).T := (const 2).natMul polyLayout.T
  refine PolyRaw.range hT (2 * (3 * ((X + 1) * (X + 2) + 1 + (X + 1)) * (X + 2))) fun x => ?_
  have hx := PolyRaw.length_le_encode_list x.1
  have he := PolyRaw.length_le_encode_list x.2.2.1
  have hz : (bitEncode x.1).length + (bitEncode x.2.2.1).length ≤ (bitEncode x).length := by
    simp only [PolyRaw.encode_prod, List.length_append, BitstringEncoding.length_delimit]
    omega
  have hV : (layout x).V ≤ (bitEncode x).length + 2 := by
    dsimp only [layout]
    omega
  have hq : (layout x).q + 1 ≤ (bitEncode x).length + 2 := by
    dsimp only [layout]
    omega
  have hR : (layout x).R ≤ (bitEncode x).length + 1 := by
    dsimp only [layout]
    omega
  simp only [eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  unfold Layout.T Layout.L Layout.P
  gcongr

private theorem polyReduce : IsPolyTime reduce := by
  have he : PolyRaw fun x : Input => x.2.2.1 := snd.comp PolyRaw.snd_fst
  exact (polyParse.comp (polyLayout.graphInst he polyRange)).isPolyTime.comp polyEncode

/-- **SAT reduces to DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|ΣC_i`.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Hoogeveen, van de Velde and Veltman (1994), Theorem 3.6. -/
public theorem satDec_polyManyOneRed_twoProcessorUnitDedicatedChainsTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorUnitDedicatedChainsTotalCompletionDec :=
  satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans ⟨reduce, polyReduce, reduce_correct⟩)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion
