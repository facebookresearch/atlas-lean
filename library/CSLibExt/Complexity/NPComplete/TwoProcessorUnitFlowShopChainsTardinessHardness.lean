/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS

This module proves the NP-hardness half of the NP-completeness of `F2|pᵢⱼ = 1; chains|∑ Tᵢ`, the
problem of `TwoProcessorUnitFlowShopChainsTardinessDefs`, whose docstring gives its instances, its
encoding and its sources.

## Main results

* `satDec_polyManyOneRed_twoProcessorUnitFlowShopChainsTardiness`: SAT reduces to TWO-PROCESSOR
  UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS by a polynomial-time many-one reduction.

The reduction composes the one from SAT to EXACT COVER BY 3-SETS with one from EXACT COVER BY
3-SETS, which is derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness

open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)

/-! ### The instance built from an exact cover instance -/

-- The reduction maps an instance `(q, C)` of EXACT COVER BY 3-SETS with `n` sets to `n` chains of
-- sixteen jobs, one for each set, and independent filler jobs. A job in slot `t` starts at `t` on
-- `M₁` and at `t + 1` on `M₂`, so it is completed at `t + 2`. A job with due date `d + 2` has due
-- slot `d`: it is on time in the slots `t ≤ d`.

-- The elements of a three-element list in increasing order.
private def low (s : List ℕ) : ℕ := min (s.headD 0) (min (s.tail.headD 0) (s.tail.tail.headD 0))

private def high (s : List ℕ) : ℕ := max (s.headD 0) (max (s.tail.headD 0) (s.tail.tail.headD 0))

private def middle (s : List ℕ) : ℕ :=
  s.headD 0 + s.tail.headD 0 + s.tail.tail.headD 0 - low s - high s

-- The list `s` has three distinct entries, all less than `3 q`; see `good_iff`.
private def good (q : ℕ) (s : List ℕ) : Prop :=
  s.length = 3 ∧ low s < middle s ∧ middle s < high s ∧ high s < 3 * q

-- The time line has `6 q + 1` walls, each of `wall n` slots. Four slots separate consecutive walls.
private def wall (n : ℕ) : ℕ := 400 * (n + 1) ^ 2

private def period (n : ℕ) : ℕ := wall n + 4

-- The first slot of the wall `r`.
private def start (n q r : ℕ) : ℕ := 8 * q + r * period n

-- The end of the time line of the walls.
private def horizon (n q : ℕ) : ℕ := start n q (6 * q + 1)

-- A slot after all the slots that are needed: a job due then is never late.
private def forever (n q : ℕ) : ℕ := horizon n q + 32 * n + horizon n q

-- The slots reserved for fillers: the odd slots and the walls. The other slots below the horizon
-- are free. There are `4 q` of them before the wall `0` and two between consecutive walls.
private def filler (n q u : ℕ) : Prop :=
  u % 2 = 1 ∨ 8 * q ≤ u ∧ (u - 8 * q) % period n < wall n

private instance instDecidableFiller (n q u : ℕ) : Decidable (filler n q u) := by
  unfold filler; infer_instance

-- The due slots of the sixteen jobs of the chain of `s`. After four jobs come six pairs of element
-- jobs: one pair for each element of `s` in increasing order, then one for each element in
-- decreasing order. The second job of a pair of `x` is due at the wall `x + 1` in the first pass
-- and at the wall `6 q - x` in the second.
private def chainDue (n q : ℕ) (s : List ℕ) : List ℕ :=
  let z := forever n q
  [z, z, start n q 0, start n q 0, z, start n q (low s + 1), z, start n q (middle s + 1),
    z, start n q (high s + 1), z, start n q (6 * q - high s), z, start n q (6 * q - middle s),
    z, start n q (6 * q - low s)]

-- The due slot of the job `i`: job `16 v + a` is the job `a` of the chain of the set `v`, and job
-- `16 n + u` is the filler of the slot `u`, or a job that is never late if `u` is not reserved.
private def slotDue (q : ℕ) (C : List (List ℕ)) (i : ℕ) : ℕ :=
  if i < 16 * C.length then (chainDue C.length q (C.getD (i / 16) [])).getD (i % 16) 0
  else if filler C.length q (i - 16 * C.length) then i - 16 * C.length else forever C.length q

-- The arcs of the `n` chains.
private def arcs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (16 * n)).flatMap fun i => if i % 16 + 1 < 16 then [(i, i + 1)] else []

-- The bound on the total tardiness.
private def bound (n q : ℕ) : ℕ := (n - q) * (5 * (6 * q + 1) * period n + 256 * n)

-- The instance built from `(q, C)`, for `q` at most the number of sets.
private def shop (q : ℕ) (C : List (List ℕ)) : TwoProcessorUnitFlowShopChainsTardinessInstance :=
  ((List.range (16 * C.length + horizon C.length q)).map fun i => slotDue q C i + 2,
    arcs C.length, bound C.length q)

private theorem mem_arcs (n x y : ℕ) :
    (x, y) ∈ arcs n ↔ x < 16 * n ∧ x % 16 + 1 < 16 ∧ y = x + 1 := by
  simp only [arcs, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · rename_i h16
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨hi, h16, rfl⟩
    · simp at h
  · rintro ⟨hx, h, rfl⟩
    exact ⟨x, hx, by simp [h]⟩

private theorem shop_length (q : ℕ) (C : List (List ℕ)) :
    (shop q C).1.length = 16 * C.length + horizon C.length q := by simp [shop]

private theorem shop_wellFormed (q : ℕ) (C : List (List ℕ)) : WellFormed (shop q C) := by
  have hA : ∀ a ∈ (shop q C).2.1, a.1 < 16 * C.length ∧ a.1 % 16 + 1 < 16 ∧ a.2 = a.1 + 1 :=
    fun a ha => (mem_arcs _ a.1 a.2).mp ha
  refine ⟨fun a ha => ?_, fun a ha b hb h => ?_, fun a ha b hb h => ?_, fun j hj => ?_⟩
  · have := hA a ha
    rw [shop_length]
    omega
  · have := hA a ha
    have := hA b hb
    exact Prod.ext h (by omega)
  · have := hA a ha
    have := hA b hb
    exact Prod.ext (by omega) h
  · have hlt : ∀ x y, Relation.TransGen (Arc (shop q C)) x y → x.val < y.val := by
      intro x y h
      induction h with
      | single h => have := (hA _ h).2.2; simp only at this; omega
      | tail _ h ih => have := (hA _ h).2.2; simp only at this; omega
    exact lt_irrefl _ (hlt j j hj)

/-! ### Schedules of the instance -/

-- The jobs of the instance, as jobs of chains and fillers.
private abbrev Piece (q : ℕ) (C : List (List ℕ)) : Type :=
  (Fin C.length × Fin 16) ⊕ Fin (horizon C.length q)

-- The due slot of a job.
private def due (q : ℕ) (C : List (List ℕ)) : Piece q C → ℕ
  | .inl p => (chainDue C.length q (C.get p.1)).getD p.2 0
  | .inr u => if filler C.length q u then u else forever C.length q

-- The index of a job.
private def place (q : ℕ) (C : List (List ℕ)) : Piece q C ≃ Job (shop q C) :=
  ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (by rw [shop_length, Nat.mul_comm]))

private theorem place_inl (q : ℕ) (C : List (List ℕ)) (v : Fin C.length) (a : Fin 16) :
    (place q C (.inl (v, a))).val = a.val + 16 * v.val := by
  simp [place]

private theorem place_inr (q : ℕ) (C : List (List ℕ)) (u : Fin (horizon C.length q)) :
    (place q C (.inr u)).val = C.length * 16 + u.val := by
  simp [place]

private theorem dueDate_place (q : ℕ) (C : List (List ℕ)) (x : Piece q C) :
    dueDate (shop q C) (place q C x) = due q C x + 2 := by
  have h : ∀ j : Job (shop q C), dueDate (shop q C) j = slotDue q C j + 2 := fun j =>
    (List.getElem_map _).trans (by rw [List.getElem_range])
  rw [h]
  rcases x with ⟨v, a⟩ | u
  · rw [place_inl]
    have hv := v.isLt
    have ha := a.isLt
    have h₁ : (a.val + 16 * v.val) / 16 = v.val := by omega
    have h₂ : (a.val + 16 * v.val) % 16 = a.val := by omega
    simp only [slotDue, due, h₁, h₂]
    rw [ite_eq_left (by omega)]
    simp
  · rw [place_inr]
    simp only [slotDue, due]
    rw [ite_eq_right (by omega), show C.length * 16 + u.val - 16 * C.length = u.val by omega]

-- Feasibility in terms of slots.
private theorem feasible_iff (q : ℕ) (C : List (List ℕ)) :
    TwoProcessorUnitFlowShopChainsTardinessFeasible (shop q C) ↔
      ∃ s : Piece q C → ℕ, Function.Injective s ∧
        (∀ v (a : Fin 15), s (.inl (v, a.castSucc)) + 2 ≤ s (.inl (v, a.succ))) ∧
        ∑ x, (s x - due q C x) ≤ bound C.length q := by
  let e := place q C
  constructor
  · rintro ⟨s₁, s₂, -, h₂, h₁₂, hA, hK⟩
    refine ⟨fun x => s₂ (e x) - 1, fun x y hxy => ?_, fun v a => ?_, ?_⟩
    · by_contra hne
      have := h₂ (e x) (e y) (e.injective.ne hne)
      have := h₁₂ (e x)
      have := h₁₂ (e y)
      dsimp only at hxy
      omega
    · have hv := v.isLt
      have ha := a.isLt
      have harc : Arc (shop q C) (e (.inl (v, a.castSucc))) (e (.inl (v, a.succ))) := by
        refine (mem_arcs _ _ _).mpr ?_
        simp only [e, place_inl, Fin.val_castSucc, Fin.val_succ]
        omega
      have := hA _ _ harc
      have := h₁₂ (e (.inl (v, a.castSucc)))
      have := h₁₂ (e (.inl (v, a.succ)))
      dsimp only
      omega
    · refine le_of_eq_of_le ?_ hK
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := h₁₂ (e x)
      dsimp only
      rw [dueDate_place]
      omega
  · rintro ⟨s, hs, hc, hK⟩
    have hne : ∀ j k, j ≠ k → s (e.symm j) ≠ s (e.symm k) := fun j k h =>
      hs.ne (e.symm.injective.ne h)
    refine ⟨fun j => s (e.symm j), fun j => s (e.symm j) + 1, fun j k h => ?_, fun j k h => ?_,
      fun j => le_rfl, fun j k h => ?_, ?_⟩
    · have := hne j k h
      dsimp only
      omega
    · have := hne j k h
      dsimp only
      omega
    · obtain ⟨x, rfl⟩ := e.surjective j
      obtain ⟨y, rfl⟩ := e.surjective k
      simp only [Equiv.symm_apply_apply]
      obtain ⟨hx, h16, hxy⟩ := (mem_arcs _ _ _).mp h
      rcases x with ⟨v, a⟩ | u
      · rcases y with ⟨w, b⟩ | u'
        · simp only [e, place_inl] at hx h16 hxy
          have ha := a.isLt
          have hb := b.isLt
          have hvw : v = w := Fin.ext (by omega)
          subst hvw
          have := hc v ⟨a.val, by omega⟩
          have e₁ : (⟨a.val, by omega⟩ : Fin 15).castSucc = a := Fin.ext rfl
          have e₂ : (⟨a.val, by omega⟩ : Fin 15).succ = b := Fin.ext (by simp; omega)
          rw [e₁, e₂] at this
          omega
        · simp only [e, place_inl, place_inr] at hx h16 hxy
          have := v.isLt
          omega
      · simp only [e, place_inr] at hx
        omega
    · refine le_of_eq_of_le ?_ hK
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [dueDate_place, Equiv.symm_apply_apply]
      omega

/-! ### A cheap schedule gives an exact cover -/

-- Number of the six element jobs of the chain of `s` that are due by the wall `r`.
private def numDue (q : ℕ) (s : List ℕ) (r : ℕ) : ℕ :=
  ((if low s < r then 1 else 0) + if 6 * q ≤ r + low s then 1 else 0) +
    ((if middle s < r then 1 else 0) + if 6 * q ≤ r + middle s then 1 else 0) +
    ((if high s < r then 1 else 0) + if 6 * q ≤ r + high s then 1 else 0)

private theorem numDue_cases {q : ℕ} {s : List ℕ} (h : good q s) (r : ℕ) :
    numDue q s r = 0 ∧ r ≤ low s ∨ numDue q s r = 1 ∧ low s < r ∧ r ≤ middle s ∨
      numDue q s r = 2 ∧ middle s < r ∧ r ≤ high s ∨
      numDue q s r = 3 ∧ high s < r ∧ r + high s < 6 * q ∨
      numDue q s r = 4 ∧ 6 * q ≤ r + high s ∧ r + middle s < 6 * q ∨
      numDue q s r = 5 ∧ 6 * q ≤ r + middle s ∧ r + low s < 6 * q ∨
      numDue q s r = 6 ∧ 6 * q ≤ r + low s := by
  obtain ⟨-, h₁, h₂, h₃⟩ := h
  unfold numDue
  split_ifs <;> omega

-- Job `a` of a chain is due by a wall by which `k` of its element jobs are due; see
-- `chainDue_le_iff`.
private def IsDue (k a : ℕ) : Prop := a = 2 ∨ a = 3 ∨ 5 ≤ a ∧ a % 2 = 1 ∧ a < 5 + 2 * k

private instance instDecidableIsDue (k a : ℕ) : Decidable (IsDue k a) := by
  unfold IsDue; infer_instance

-- If the first `y` jobs of a chain are done, at least `2 + k - y / 2` of its due jobs are late.
private theorem chain_count : ∀ k ≤ 6, ∀ y ≤ 16,
    let late := (Finset.univ.filter fun a : Fin 16 => IsDue k a ∧ y ≤ a.val).card
    4 + 2 * k ≤ 2 * late + y ∧
      (2 * late + y = 4 + 2 * k → y = 0 ∨ 4 ≤ y ∧ y ≤ 4 + 2 * k) := by
  decide

-- The values at most `t` of a monotone map on `Fin m` are taken on an initial segment.
private theorem le_iff_lt_card {m : ℕ} {f : Fin m → ℕ} (hf : Monotone f) (t : ℕ) (a : Fin m) :
    f a ≤ t ↔ a.val < (Finset.univ.filter fun b => f b ≤ t).card := by
  constructor
  · intro h
    have hsub : Finset.Iic a ⊆ Finset.univ.filter fun b => f b ≤ t := fun b hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf (Finset.mem_Iic.mp hb)).trans h⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hn
    have hsub : (Finset.univ.filter fun b => f b ≤ t) ⊆ Finset.Iio a := fun b hb =>
      Finset.mem_Iio.mpr (lt_of_not_ge fun hab => hn ((hf hab).trans (Finset.mem_filter.mp hb).2))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

private theorem start_le_iff {n q x r o : ℕ} (ho : o < wall n) :
    start n q x ≤ start n q r + o ↔ x ≤ r := by
  unfold start period
  constructor
  · intro h
    by_contra! hx
    have := Nat.mul_le_mul_right (wall n + 4) (Nat.succ_le_of_lt hx)
    rw [Nat.succ_mul] at this
    omega
  · intro h
    have := Nat.mul_le_mul_right (wall n + 4) h
    omega

private theorem chainDue_le_iff {n q r o : ℕ} {s : List ℕ} (h : good q s) (hr : r ≤ 6 * q)
    (ho : o < wall n) (a : Fin 16) :
    (chainDue n q s).getD a 0 ≤ start n q r + o ↔ IsDue (numDue q s r) a := by
  have hz : ¬ forever n q ≤ start n q r + o := by
    have : ¬ start n q (6 * q + 1) ≤ start n q r + o := by
      rw [start_le_iff ho]
      omega
    unfold forever horizon
    omega
  have hk := numDue_cases h r
  obtain ⟨-, h₁, h₂, h₃⟩ := h
  fin_cases a <;> simp [chainDue, IsDue, start_le_iff ho, hz] <;> omega

private theorem period_even (n : ℕ) : ∃ c, period n = 2 * c :=
  ⟨200 * (n + 1) ^ 2 + 2, by unfold period wall; ring⟩

-- At most `4 q + 2 r` slots up to a slot of the wall `r` are free.
private theorem card_free_le {n q r o : ℕ} (ho : o < wall n) :
    ((Finset.range (start n q r + o + 1)).filter fun u => ¬ filler n q u).card ≤
      4 * q + 2 * r := by
  let g (i : ℕ) : ℕ := if i < 4 * q then 2 * i else
    8 * q + (i - 4 * q) / 2 * period n + wall n + 2 * ((i - 4 * q) % 2)
  have hsub : ((Finset.range (start n q r + o + 1)).filter fun u => ¬ filler n q u) ⊆
      (Finset.range (4 * q + 2 * r)).image g := by
    intro u hu
    obtain ⟨hut, hf⟩ := Finset.mem_filter.mp hu
    have hut := Finset.mem_range.mp hut
    simp only [filler, not_or, not_and, not_lt] at hf
    obtain ⟨hodd, hw⟩ := hf
    by_cases hq : u < 8 * q
    · exact Finset.mem_image.mpr ⟨u / 2, Finset.mem_range.mpr (by omega), by
        simp only [g]
        rw [ite_eq_left (by omega)]
        omega⟩
    · have hw := hw (by omega)
      have hdiv := Nat.div_add_mod' (u - 8 * q) (period n)
      have hlt := Nat.mod_lt (u - 8 * q) (show 0 < period n by unfold period; omega)
      set k := (u - 8 * q) / period n
      set m := (u - 8 * q) % period n
      obtain ⟨c, hc⟩ := period_even n
      have hkc : k * period n = 2 * (k * c) := by rw [hc]; ring
      have hk : k < r := by
        by_contra! hrk
        have := Nat.mul_le_mul_right (period n) hrk
        unfold start at hut
        omega
      have hp : period n = wall n + 4 := rfl
      refine Finset.mem_image.mpr
        ⟨4 * q + 2 * k + (m - wall n) / 2, Finset.mem_range.mpr (by omega), ?_⟩
      have e₁ : (4 * q + 2 * k + (m - wall n) / 2 - 4 * q) / 2 = k := by omega
      have e₂ : (4 * q + 2 * k + (m - wall n) / 2 - 4 * q) % 2 = (m - wall n) / 2 := by omega
      simp only [g]
      rw [ite_eq_right (by omega), e₁, e₂]
      omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

-- Jobs that are due but not done at the slot `t`, and jobs of the chain `v` that are done.
private def late {q : ℕ} {C : List (List ℕ)} (s : Piece q C → ℕ) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun x => due q C x ≤ t ∧ t < s x).card

private def done {q : ℕ} {C : List (List ℕ)} (s : Piece q C → ℕ) (t : ℕ) (v : Fin C.length) : ℕ :=
  (Finset.univ.filter fun a : Fin 16 => s (.inl (v, a)) ≤ t).card

-- A lower bound on the number of late jobs at a slot of the wall `r`, and the case of equality.
private theorem count_at_wall {q : ℕ} {C : List (List ℕ)} (hC : ∀ v, good q (C.get v))
    {s : Piece q C → ℕ} (hs : Function.Injective s)
    (hc : ∀ v (a : Fin 15), s (.inl (v, a.castSucc)) + 2 ≤ s (.inl (v, a.succ)))
    {r o : ℕ} (hr : r ≤ 6 * q) (ho : o < wall C.length) :
    ∑ v, (2 + numDue q (C.get v) r) ≤ late s (start C.length q r + o) + (2 * q + r) ∧
      (∑ v, (2 + numDue q (C.get v) r) = late s (start C.length q r + o) + (2 * q + r) →
        ∑ v, done s (start C.length q r + o) v = 4 * q + 2 * r ∧
          ∀ v, done s (start C.length q r + o) v = 0 ∨
            4 ≤ done s (start C.length q r + o) v ∧
              done s (start C.length q r + o) v ≤ 4 + 2 * numDue q (C.get v) r) := by
  set n := C.length
  set t := start n q r + o with ht
  let lateIn (v : Fin n) : ℕ :=
    (Finset.univ.filter fun a : Fin 16 => due q C (.inl (v, a)) ≤ t ∧ t < s (.inl (v, a))).card
  let fillLate : ℕ :=
    (Finset.univ.filter fun u : Fin (horizon n q) => due q C (.inr u) ≤ t ∧ t < s (.inr u)).card
  let fillDone : ℕ := (Finset.univ.filter fun u : Fin (horizon n q) => s (.inr u) ≤ t).card
  let fillDue : ℕ := (Finset.univ.filter fun u : Fin (horizon n q) => due q C (.inr u) ≤ t).card
  have hlate : late s t = ∑ v, lateIn v + fillLate := by
    simp only [late, lateIn, fillLate, Finset.card_filter, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    rfl
  -- One chain.
  have hchain (v : Fin n) : 4 + 2 * numDue q (C.get v) r ≤ 2 * lateIn v + done s t v ∧
      (2 * lateIn v + done s t v = 4 + 2 * numDue q (C.get v) r →
        done s t v = 0 ∨ 4 ≤ done s t v ∧ done s t v ≤ 4 + 2 * numDue q (C.get v) r) := by
    have hmono : Monotone fun a : Fin 16 => s (.inl (v, a)) :=
      (Fin.strictMono_iff_lt_succ.mpr fun a => by have := hc v a; omega).monotone
    have h16 : done s t v ≤ 16 := (Finset.card_le_univ _).trans (by simp)
    have h6 : numDue q (C.get v) r ≤ 6 := by
      have := numDue_cases (hC v) r
      omega
    have heq : lateIn v = (Finset.univ.filter fun a : Fin 16 =>
        IsDue (numDue q (C.get v) r) a ∧ done s t v ≤ a.val).card := by
      refine congrArg Finset.card (Finset.filter_congr fun a _ => ?_)
      have h₁ := chainDue_le_iff (hC v) hr ho a
      have h₂ := le_iff_lt_card hmono t a
      change (chainDue n q (C.get v)).getD a 0 ≤ t ∧ _ ↔ _
      rw [h₁, ← not_le, h₂, not_lt]
      rfl
    rw [heq]
    exact chain_count _ h6 _ h16
  -- The fillers.
  have hfill : fillDue ≤ fillLate + fillDone := by
    refine (Finset.card_le_card fun u hu => ?_).trans (Finset.card_union_le _ _)
    have hu := (Finset.mem_filter.mp hu).2
    rcases lt_or_ge t (s (.inr u)) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have htH : t < horizon n q := by
    have : ¬ start n q (6 * q + 1) ≤ start n q r + o := by
      rw [start_le_iff ho]
      omega
    unfold horizon
    omega
  have hdue : t + 1 ≤ fillDue + (4 * q + 2 * r) := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range (t + 1))
      fun u => filler n q u
    rw [Finset.card_range] at hsplit
    have hle : ((Finset.range (t + 1)).filter fun u => filler n q u).card ≤ fillDue := by
      refine (Finset.card_le_card (t := (Finset.univ.filter fun u : Fin (horizon n q) =>
        due q C (.inr u) ≤ t).image Fin.val) fun u hu => ?_).trans Finset.card_image_le
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hu
      have h₁ := Finset.mem_range.mp h₁
      refine Finset.mem_image.mpr
        ⟨⟨u, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp only [due]
      rw [ite_eq_left h₂]
      omega
    have := card_free_le (q := q) (r := r) ho
    rw [← ht] at this
    omega
  -- At most `t + 1` jobs are done.
  have hdone : ∑ v, done s t v + fillDone ≤ t + 1 := by
    have h : (Finset.univ.filter fun x => s x ≤ t).card = ∑ v, done s t v + fillDone := by
      simp only [done, fillDone, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
      rfl
    rw [← h]
    refine (Finset.card_le_card_of_injOn s (t := Finset.range (t + 1)) (fun x hx => ?_)
      hs.injOn).trans (Finset.card_range _).le
    have := (Finset.mem_filter.mp hx).2
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  have hsum : ∑ v, (4 + 2 * numDue q (C.get v) r) ≤ ∑ v, (2 * lateIn v + done s t v) :=
    Finset.sum_le_sum fun v _ => (hchain v).1
  have e₁ : ∑ v, (4 + 2 * numDue q (C.get v) r) = 2 * ∑ v, (2 + numDue q (C.get v) r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have e₂ : ∑ v, (2 * lateIn v + done s t v) = 2 * ∑ v, lateIn v + ∑ v, done s t v := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨by omega, fun heq => ⟨by omega, fun v => (hchain v).2 ?_⟩⟩
  have hall : ∑ v, (4 + 2 * numDue q (C.get v) r) = ∑ v, (2 * lateIn v + done s t v) := by omega
  exact ((Finset.sum_eq_sum_iff_of_le fun v _ => (hchain v).1).mp hall v (Finset.mem_univ v)).symm

-- A late job costs one unit at every slot from its due slot to its own slot.
private theorem sum_late_le {q : ℕ} {C : List (List ℕ)} (s : Piece q C → ℕ) :
    ∑ r ∈ Finset.range (6 * q + 1), ∑ o ∈ Finset.range (wall C.length),
      late s (start C.length q r + o) ≤ ∑ x, (s x - due q C x) := by
  let g (p : ℕ × ℕ) : ℕ := start C.length q p.1 + p.2
  let P := Finset.range (6 * q + 1) ×ˢ Finset.range (wall C.length)
  have hinj : Set.InjOn g P := by
    rintro ⟨r, o⟩ hp ⟨r', o'⟩ hp' h
    have ho := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have ho' := Finset.mem_range.mp (Finset.mem_product.mp hp').2
    simp only [g] at h ho ho'
    have h₁ : r ≤ r' := (start_le_iff (q := q) ho').mp (by omega)
    have h₂ : r' ≤ r := (start_le_iff (q := q) ho).mp (by omega)
    obtain rfl := le_antisymm h₁ h₂
    exact Prod.ext rfl (Nat.add_left_cancel h)
  rw [← Finset.sum_product' (f := fun r o => late s (start C.length q r + o))]
  calc ∑ p ∈ P, late s (g p)
      = ∑ x, (P.filter fun p => due q C x ≤ g p ∧ g p < s x).card := by
        simp only [late, Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ x, (s x - due q C x) := Finset.sum_le_sum fun x _ => by
        rw [← Nat.card_Ico]
        refine Finset.card_le_card_of_injOn g (fun p hp => ?_)
          (hinj.mono fun p hp => (Finset.mem_filter.mp hp).1)
        exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hp).2

-- For each element of `s`, the numbers of walls by which its two jobs are due add up to `6 q + 1`.
private theorem sum_numDue {q : ℕ} {s : List ℕ} (h : good q s) :
    ∑ r ∈ Finset.range (6 * q + 1), numDue q s r = 3 * (6 * q + 1) := by
  have key (x : ℕ) (hx : x ≤ 6 * q) : ∑ r ∈ Finset.range (6 * q + 1),
      ((if x < r then 1 else 0) + if 6 * q ≤ r + x then 1 else 0) = 6 * q + 1 := by
    rw [Finset.sum_add_distrib,
      ← Finset.sum_range_reflect (fun r => if 6 * q ≤ r + x then 1 else 0),
      ← Finset.sum_add_distrib, Finset.sum_congr rfl fun r hr => (?_ : _ = 1)]
    · simp
    · have := Finset.mem_range.mp hr
      split_ifs <;> omega
  obtain ⟨-, h₁, h₂, h₃⟩ := h
  simp only [numDue]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, key _ (by omega), key _ (by omega),
    key _ (by omega)]
  ring

-- Each wall has a slot at which `count_at_wall` holds with equality.
private theorem exists_tight {q : ℕ} {C : List (List ℕ)} (hq : q ≤ C.length)
    (hC : ∀ v, good q (C.get v)) {s : Piece q C → ℕ} (hs : Function.Injective s)
    (hc : ∀ v (a : Fin 15), s (.inl (v, a.castSucc)) + 2 ≤ s (.inl (v, a.succ)))
    (hK : ∑ x, (s x - due q C x) ≤ bound C.length q) {r₀ : ℕ} (hr₀ : r₀ ≤ 6 * q) :
    ∃ o < wall C.length, ∑ v, (2 + numDue q (C.get v) r₀) =
      late s (start C.length q r₀ + o) + (2 * q + r₀) := by
  by_contra! hne
  let G (r : ℕ) : ℕ := ∑ v, (2 + numDue q (C.get v) r)
  let f (r o : ℕ) : ℕ := late s (start C.length q r + o) + (2 * q + r)
  have hlow : ∑ r ∈ Finset.range (6 * q + 1),
      (wall C.length * G r + if r = r₀ then wall C.length else 0) ≤
        ∑ r ∈ Finset.range (6 * q + 1), ∑ o ∈ Finset.range (wall C.length), f r o := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr := Finset.mem_range.mp hr
    have hle (o : ℕ) (ho : o ∈ Finset.range (wall C.length)) :
        G r + (if r = r₀ then 1 else 0) ≤ f r o := by
      have ho := Finset.mem_range.mp ho
      have h := (count_at_wall hC hs hc (r := r) (by omega) ho).1
      split_ifs with h₀
      · subst h₀
        exact Nat.succ_le_of_lt (lt_of_le_of_ne h (hne o ho))
      · exact h
    have h := Finset.sum_le_sum hle
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_add] at h
    refine le_of_eq_of_le ?_ h
    split_ifs <;> simp
  have hG : ∑ r ∈ Finset.range (6 * q + 1), G r = C.length * (5 * (6 * q + 1)) := by
    simp only [G]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun v _ => (?_ : _ = 5 * (6 * q + 1))]
    · simp
    · rw [Finset.sum_add_distrib, sum_numDue (hC v)]
      simp
      ring
  have hline : ∑ r ∈ Finset.range (6 * q + 1), (2 * q + r) = q * (5 * (6 * q + 1)) := by
    have h := Finset.sum_range_id_mul_two (6 * q + 1)
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.add_sub_cancel] at h ⊢
    linarith
  have hup : ∑ r ∈ Finset.range (6 * q + 1), ∑ o ∈ Finset.range (wall C.length), f r o ≤
      bound C.length q + wall C.length * (q * (5 * (6 * q + 1))) := by
    have hf (r : ℕ) : ∑ o ∈ Finset.range (wall C.length), f r o =
        ∑ o ∈ Finset.range (wall C.length), late s (start C.length q r + o) +
          wall C.length * (2 * q + r) := by
      simp only [f]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    simp only [hf]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hline]
    exact Nat.add_le_add_right ((sum_late_le s).trans hK) _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hG, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (by omega))] at hlow
  have h := hlow.trans hup
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hq
  have hW : wall C.length ≤ d * (20 * (6 * q + 1) + 256 * C.length) := by
    unfold bound period at h
    rw [show C.length - q = d by omega] at h
    rw [show C.length * (5 * (6 * q + 1)) = q * (5 * (6 * q + 1)) + d * (5 * (6 * q + 1)) by
      rw [hd]; ring] at h
    nlinarith
  have hd' : d * (20 * (6 * q + 1) + 256 * C.length) ≤
      C.length * (20 * (6 * C.length + 1) + 256 * C.length) :=
    Nat.mul_le_mul (by omega) (by omega)
  have := hW.trans hd'
  unfold wall at this
  nlinarith

-- The chains started before the wall `0` are the chosen sets. No other chain starts later.
private theorem selection_of_schedule {q : ℕ} {C : List (List ℕ)} (hq : q ≤ C.length)
    (hC : ∀ v, good q (C.get v)) {s : Piece q C → ℕ} (hs : Function.Injective s)
    (hc : ∀ v (a : Fin 15), s (.inl (v, a.castSucc)) + 2 ≤ s (.inl (v, a.succ)))
    (hK : ∑ x, (s x - due q C x) ≤ bound C.length q) :
    ∃ S : Finset (Fin C.length), S.card = q ∧
      ∀ r ≤ 6 * q, r ≤ ∑ v ∈ S, numDue q (C.get v) r := by
  choose! o ho htight using fun r (hr : r ≤ 6 * q) => exists_tight hq hC hs hc hK hr
  let t (r : ℕ) : ℕ := start C.length q r + o r
  have hsum (r : ℕ) (hr : r ≤ 6 * q) : ∑ v, done s (t r) v = 4 * q + 2 * r :=
    ((count_at_wall hC hs hc hr (ho r hr)).2 (htight r hr)).1
  have hval (r : ℕ) (hr : r ≤ 6 * q) (v : Fin C.length) : done s (t r) v = 0 ∨
      4 ≤ done s (t r) v ∧ done s (t r) v ≤ 4 + 2 * numDue q (C.get v) r :=
    ((count_at_wall hC hs hc hr (ho r hr)).2 (htight r hr)).2 v
  have hmono (r : ℕ) (hr : r + 1 ≤ 6 * q) (v : Fin C.length) :
      done s (t r) v ≤ done s (t (r + 1)) v := by
    have htt : t r ≤ t (r + 1) := by
      have := ho r (by omega)
      simp only [t, start, period, Nat.succ_mul]
      omega
    refine Finset.card_le_card fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha.trans htt
  let S : Finset (Fin C.length) := Finset.univ.filter fun v => done s (t 0) v ≠ 0
  have hout (r : ℕ) (hr : r ≤ 6 * q) (v : Fin C.length) (hv : v ∉ S) : done s (t r) v = 0 := by
    induction r with
    | zero => simpa [S] using hv
    | succ r ih =>
      have h₀ := ih (by omega)
      have h₁ := hsum r (by omega)
      have h₂ := hsum (r + 1) hr
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at h₁ h₂
      have h₃ := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ.erase v) => hmono r hr w
      have := hval (r + 1) hr v
      omega
  have hin (r : ℕ) (hr : r ≤ 6 * q) : ∑ v ∈ S, done s (t r) v = 4 * q + 2 * r := by
    rw [← hsum r hr]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hout r hr v hv
  have hcard : S.card = q := by
    have h : ∑ v ∈ S, done s (t 0) v = ∑ v ∈ S, 4 := Finset.sum_congr rfl fun v hv => by
      have h₀ := (Finset.mem_filter.mp hv).2
      have h₁ := hval 0 (by omega) v
      have h₂ := numDue_cases (hC v) 0
      obtain ⟨-, h₃, h₄, h₅⟩ := hC v
      omega
    rw [hin 0 (by omega), Finset.sum_const, smul_eq_mul] at h
    omega
  refine ⟨S, hcard, fun r hr => ?_⟩
  have h : ∑ v ∈ S, done s (t r) v ≤ ∑ v ∈ S, (4 + 2 * numDue q (C.get v) r) :=
    Finset.sum_le_sum fun v _ => by
      have := hval r hr v
      omega
  rw [hin r hr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hcard] at h
  omega

private theorem mem_iff {q x : ℕ} {s : List ℕ} (h : good q s) :
    x ∈ s ↔ x = low s ∨ x = middle s ∨ x = high s := by
  obtain ⟨h₀, h₁, h₂, -⟩ := h
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp h₀
  simp only [low, middle, high, List.headD_cons, List.tail_cons, List.mem_cons,
    List.not_mem_nil, or_false] at h₁ h₂ ⊢
  omega

private theorem cover_of_selection {q : ℕ} {C : List (List ℕ)} (hC : ∀ v, good q (C.get v))
    {S : Finset (Fin C.length)} (hS : S.card = q)
    (hr : ∀ r ≤ 6 * q, r ≤ ∑ v ∈ S, numDue q (C.get v) r) :
    ∀ x < 3 * q, ∃! v, v ∈ S ∧ x ∈ C.get v := by
  -- `small r v` is the number of elements less than `r` of the set `v`.
  let small (r : ℕ) (v : Fin C.length) : ℕ := (if low (C.get v) < r then 1 else 0) +
    (if middle (C.get v) < r then 1 else 0) + if high (C.get v) < r then 1 else 0
  have hle (r : ℕ) (h : r ≤ 3 * q) : r ≤ ∑ v ∈ S, small r v := by
    refine (hr r (by omega)).trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    obtain ⟨-, h₁, h₂, h₃⟩ := hC v
    simp only [numDue, small]
    split_ifs <;> omega
  have hge (r : ℕ) (h : r ≤ 3 * q) : ∑ v ∈ S, small r v ≤ r := by
    have h₀ := hr (6 * q - r) (by omega)
    have h₁ : ∑ v ∈ S, numDue q (C.get v) (6 * q - r) + ∑ v ∈ S, small r v = ∑ v ∈ S, 6 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      obtain ⟨-, h₁, h₂, h₃⟩ := hC v
      simp only [numDue, small]
      split_ifs <;> omega
    rw [Finset.sum_const, smul_eq_mul, hS] at h₁
    omega
  intro x hx
  have hone : ∑ v ∈ S, (if x ∈ C.get v then 1 else 0) = 1 := by
    have h₁ : ∑ v ∈ S, small (x + 1) v =
        ∑ v ∈ S, small x v + ∑ v ∈ S, (if x ∈ C.get v then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h₀ := mem_iff (x := x) (hC v)
      obtain ⟨-, h₁, h₂, h₃⟩ := hC v
      simp only [small]
      by_cases h : x ∈ C.get v
      · rw [ite_eq_left h]
        have := h₀.mp h
        split_ifs <;> omega
      · rw [ite_eq_right h]
        have := mt h₀.mpr h
        split_ifs <;> omega
    have := hle x (by omega)
    have := hge x (by omega)
    have := hle (x + 1) (by omega)
    have := hge (x + 1) (by omega)
    omega
  rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one] at hone
  obtain ⟨v, hv⟩ := hone
  refine ⟨v, Finset.mem_filter.mp (hv ▸ Finset.mem_singleton_self v), fun w hw => ?_⟩
  exact Finset.mem_singleton.mp (hv ▸ Finset.mem_filter.mpr hw)

/-! ### An exact cover gives a cheap schedule -/

private theorem card_of_cover {q : ℕ} {C : List (List ℕ)} (hC : ∀ v, good q (C.get v))
    {S : Finset (Fin C.length)} (hx : ∀ x < 3 * q, ∃! v, v ∈ S ∧ x ∈ C.get v) : S.card = q := by
  have h : ∑ x ∈ Finset.range (3 * q), (S.filter fun v => x ∈ C.get v).card =
      ∑ v ∈ S, ((Finset.range (3 * q)).filter fun x => x ∈ C.get v).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h₁ : ∀ x ∈ Finset.range (3 * q), (S.filter fun v => x ∈ C.get v).card = 1 := fun x hr => by
    obtain ⟨v, hv, hu⟩ := hx x (Finset.mem_range.mp hr)
    refine Finset.card_eq_one.mpr ⟨v, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr hv, fun w hw => hu w (Finset.mem_filter.mp hw)⟩⟩
  have h₂ : ∀ v ∈ S, ((Finset.range (3 * q)).filter fun x => x ∈ C.get v).card = 3 := fun v _ => by
    have he : ((Finset.range (3 * q)).filter fun x => x ∈ C.get v) =
        {low (C.get v), middle (C.get v), high (C.get v)} := by
      ext x
      have h₀ := mem_iff (x := x) (hC v)
      obtain ⟨-, h₁, h₂, h₃⟩ := hC v
      simp only [Finset.mem_filter, Finset.mem_range, h₀, Finset.mem_insert, Finset.mem_singleton]
      omega
    obtain ⟨-, h₁, h₂, -⟩ := hC v
    rw [he, Finset.card_eq_three]
    exact ⟨_, _, _, h₁.ne, (h₁.trans h₂).ne, h₂.ne, rfl⟩
  rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂] at h
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h
  omega

-- An exact cover as a set of `q` indices.
private theorem exactCover_iff {q : ℕ} {C : List (List ℕ)} (hC : ∀ v, good q (C.get v)) :
    ExactCoverBy3SetsFeasible (q, C) ↔ ∃ S : Finset (Fin C.length), S.card = q ∧
      ∀ x < 3 * q, ∃! v, v ∈ S ∧ x ∈ C.get v := by
  constructor
  · rintro ⟨sub, hsub, hx⟩
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
      ((List.dedup_sublist sub).trans hsub)
    have hcover : ∀ x < 3 * q, ∃! v, v ∈ Finset.univ.map f.toEmbedding ∧ x ∈ C.get v := by
      intro x hq
      obtain ⟨t, ⟨ht, hxt⟩, hu⟩ := hx x hq
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_dedup.mpr ht)
      refine ⟨f i, ⟨Finset.mem_map_of_mem _ (Finset.mem_univ i), hf i ▸ hxt⟩, ?_⟩
      rintro w ⟨hw, hxw⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hw
      refine congrArg f ((List.nodup_iff_injective_get.mp (List.nodup_dedup sub)) ?_)
      exact hu _ ⟨List.mem_dedup.mp (List.get_mem _ _), (hf j).symm ▸ hxw⟩
    exact ⟨_, card_of_cover hC hcover, hcover⟩
  · rintro ⟨S, -, hx⟩
    refine ⟨((List.finRange C.length).filter (· ∈ S)).map C.get, ?_, fun x hq => ?_⟩
    · have h := (List.filter_sublist (p := (· ∈ S)) (l := List.finRange C.length)).map C.get
      rwa [List.map_get_finRange] at h
    · obtain ⟨v, ⟨hv, hxv⟩, hu⟩ := hx x hq
      refine ⟨C.get v, ⟨List.mem_map_of_mem (List.mem_filter.mpr
        ⟨List.mem_finRange v, by simpa using hv⟩), hxv⟩, ?_⟩
      rintro t ⟨ht, hxt⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
      exact congrArg C.get (hu w ⟨by simpa using (List.mem_filter.mp hw).2, hxt⟩)

private theorem start_succ (n q r : ℕ) : start n q (r + 1) = start n q r + wall n + 4 := by
  unfold start period
  ring

private theorem start_mono {n q r r' : ℕ} (h : r ≤ r') : start n q r ≤ start n q r' :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

private theorem wall_ge (n : ℕ) : 400 ≤ wall n := by
  unfold wall
  exact Nat.le_mul_of_pos_right _ (by positivity)

-- The wall after which the `i`-th pair of element jobs of a chosen set runs.
private def step (q : ℕ) (s : List ℕ) : ℕ → ℕ
  | 0 => low s
  | 1 => middle s
  | 2 => high s
  | 3 => 6 * q - 1 - high s
  | 4 => 6 * q - 1 - middle s
  | _ => 6 * q - 1 - low s

private theorem step_facts {q : ℕ} {s : List ℕ} (h : good q s) {i : ℕ} (hi : i < 6) :
    step q s i < 6 * q ∧ (i < 5 → step q s i < step q s (i + 1)) ∧
      (if step q s i < 3 * q then step q s i else 6 * q - 1 - step q s i) ∈ s := by
  rw [mem_iff h]
  obtain ⟨-, h₁, h₂, h₃⟩ := h
  interval_cases i <;> refine ⟨?_, fun _ => ?_, ?_⟩ <;> simp only [step, Nat.reduceAdd] <;>
    (try split_ifs) <;> omega

-- The slots of the chain of the chosen set `s` that is the `k`-th one to start.
private def chosen (n q k : ℕ) (s : List ℕ) (a : ℕ) : ℕ :=
  if a < 4 then 8 * k + 2 * a else start n q (step q s ((a - 4) / 2)) + wall n + 2 * (a % 2)

private theorem chainDue_getD {n q a : ℕ} {s : List ℕ} (h : good q s) (ha : a < 16) :
    (chainDue n q s).getD a 0 = if a < 2 then forever n q else if a < 4 then start n q 0
      else if a % 2 = 0 then forever n q else start n q (step q s ((a - 4) / 2) + 1) := by
  obtain ⟨-, h₁, h₂, h₃⟩ := h
  interval_cases a <;> simp [chainDue, step] <;> congr 1 <;> omega

private theorem chosen_le {n q k a : ℕ} {s : List ℕ} (h : good q s) (hk : k < q) (ha : a < 16) :
    chosen n q k s a ≤ (chainDue n q s).getD a 0 ∧ chosen n q k s a < horizon n q := by
  have hlt : chosen n q k s a < horizon n q := by
    unfold chosen horizon
    split_ifs
    · unfold start
      omega
    · have h₁ := (step_facts h (show (a - 4) / 2 < 6 by omega)).1
      have h₂ := start_mono (n := n) (q := q)
        (show step q s ((a - 4) / 2) + 1 ≤ 6 * q + 1 by omega)
      rw [start_succ] at h₂
      omega
  have hz : chosen n q k s a ≤ forever n q := by
    unfold forever
    omega
  refine ⟨?_, hlt⟩
  rw [chainDue_getD h ha]
  split_ifs with h₂ h₄ h₆
  · exact hz
  · unfold chosen start
    rw [ite_eq_left h₄]
    omega
  · exact hz
  · unfold chosen
    rw [ite_eq_right h₄, start_succ]
    omega

private theorem chosen_not_filler {n q k a : ℕ} {s : List ℕ} (hk : k < q) :
    ¬ filler n q (chosen n q k s a) := by
  obtain ⟨c, hc⟩ := period_even n
  have hp : period n = wall n + 4 := rfl
  unfold filler chosen
  split_ifs
  · omega
  · set r := step q s ((a - 4) / 2)
    have hr : r * period n = 2 * (r * c) := by rw [hc]; ring
    have hmod : (start n q r + wall n + 2 * (a % 2) - 8 * q) % period n =
        wall n + 2 * (a % 2) := by
      rw [show start n q r + wall n + 2 * (a % 2) - 8 * q =
        wall n + 2 * (a % 2) + r * period n by unfold start; omega, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    unfold start
    omega

private theorem chosen_step {n q k a : ℕ} {s : List ℕ} (h : good q s) (hk : k < q)
    (ha : a + 1 < 16) : chosen n q k s a + 2 ≤ chosen n q k s (a + 1) := by
  unfold chosen
  rcases lt_trichotomy a 3 with h₃ | rfl | h₃
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    omega
  · simp only [start]
    simp
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases Nat.mod_two_eq_zero_or_one a with h₂ | h₂
    · rw [show (a + 1 - 4) / 2 = (a - 4) / 2 by omega, show (a + 1) % 2 = 1 by omega, h₂]
    · rw [show (a + 1 - 4) / 2 = (a - 4) / 2 + 1 by omega, show (a + 1) % 2 = 0 by omega, h₂]
      have h₁ := (step_facts h (show (a - 4) / 2 < 6 by omega)).2.1 (by omega)
      have h₄ := start_mono (n := n) (q := q) (Nat.succ_le_of_lt h₁)
      rw [Nat.succ_eq_add_one, start_succ] at h₄
      omega

private theorem step_injective {q : ℕ} {s : List ℕ} (h : good q s) {i j : ℕ} (hi : i < 6)
    (hj : j < 6) (hij : step q s i = step q s j) : i = j := by
  obtain ⟨-, h₁, h₂, h₃⟩ := h
  interval_cases i <;> interval_cases j <;> simp [step] at hij ⊢ <;> omega

-- Two chosen slots agree only for the same job.
private theorem chosen_eq {n q k k' a a' : ℕ} {s s' : List ℕ} (hk : k < q) (hk' : k' < q)
    (h : chosen n q k s a = chosen n q k' s' a') :
    a < 4 ∧ k = k' ∧ a = a' ∨ 4 ≤ a ∧ 4 ≤ a' ∧ a % 2 = a' % 2 ∧
      step q s ((a - 4) / 2) = step q s' ((a' - 4) / 2) := by
  have hw := wall_ge n
  have hge (r : ℕ) : 8 * q ≤ start n q r := Nat.le_add_right _ _
  unfold chosen at h
  split_ifs at h
  · omega
  · have := hge (step q s' ((a' - 4) / 2))
    omega
  · have := hge (step q s ((a - 4) / 2))
    omega
  · have h₁ := (start_le_iff (n := n) (q := q) (x := step q s ((a - 4) / 2))
      (r := step q s' ((a' - 4) / 2)) (o := 2 * (a' % 2)) (by omega)).mp (by omega)
    have h₂ := (start_le_iff (n := n) (q := q) (x := step q s' ((a' - 4) / 2))
      (r := step q s ((a - 4) / 2)) (o := 2 * (a % 2)) (by omega)).mp (by omega)
    have h₃ := le_antisymm h₁ h₂
    rw [h₃] at h
    omega

-- The tardiness of a chain that runs between the horizon and the slot `horizon n q + 32 n`.
private theorem idle_cost {n q : ℕ} {s : List ℕ} (h : good q s) {f : Fin 16 → ℕ}
    (hf : ∀ a, f a ≤ horizon n q + 32 * n) :
    ∑ a, (f a - (chainDue n q s).getD a 0) ≤ 5 * (6 * q + 1) * period n + 256 * n := by
  refine (Finset.sum_le_sum fun a _ => Nat.sub_le_sub_right (hf a) _).trans ?_
  have hpair (x : ℕ) (hx : x < 3 * q) :
      start n q (x + 1) + start n q (6 * q - x) = 16 * q + (6 * q + 1) * period n := by
    unfold start
    rw [show 6 * q + 1 = (x + 1) + (6 * q - x) by omega]
    ring
  obtain ⟨-, h₁, h₂, h₃⟩ := h
  have e₁ := hpair (low s) (by omega)
  have e₂ := hpair (middle s) (by omega)
  have e₃ := hpair (high s) (by omega)
  have hH : horizon n q = 8 * q + (6 * q + 1) * period n := rfl
  have h₀ : start n q 0 = 8 * q := by simp [start]
  have hz : horizon n q + 32 * n ≤ forever n q := Nat.le_add_right _ _
  have hge (r : ℕ) : 8 * q ≤ start n q r := Nat.le_add_right _ _
  have := hge (low s + 1)
  have := hge (middle s + 1)
  have := hge (high s + 1)
  have := hge (6 * q - low s)
  have := hge (6 * q - middle s)
  have := hge (6 * q - high s)
  have e₄ : 5 * (6 * q + 1) * period n = 5 * ((6 * q + 1) * period n) := by ring
  simp only [Fin.sum_univ_succ, chainDue]
  simp
  omega

-- The chosen chains run in the free slots below the horizon, and the others after it.
private theorem schedule_of_cover {q : ℕ} {C : List (List ℕ)} (hC : ∀ v, good q (C.get v))
    {S : Finset (Fin C.length)} (hS : S.card = q)
    (hx : ∀ x < 3 * q, ∃! v, v ∈ S ∧ x ∈ C.get v) :
    ∃ s : Piece q C → ℕ, Function.Injective s ∧
      (∀ v (a : Fin 15), s (.inl (v, a.castSucc)) + 2 ≤ s (.inl (v, a.succ))) ∧
      ∑ x, (s x - due q C x) ≤ bound C.length q := by
  classical
  -- `k v` numbers the chosen sets.
  let e := S.equivFinOfCardEq hS
  let k (v : Fin C.length) : ℕ := if h : v ∈ S then (e ⟨v, h⟩).val else 0
  have hk (v : Fin C.length) (hv : v ∈ S) : k v < q := by
    simp only [k, dite_eq_left hv]
    exact (e ⟨v, hv⟩).isLt
  have hkinj (v w : Fin C.length) (hv : v ∈ S) (hw : w ∈ S) (h : k v = k w) : v = w := by
    simp only [k, dite_eq_left hv, dite_eq_left hw] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  let slot (v : Fin C.length) (a : ℕ) : ℕ :=
    if v ∈ S then chosen C.length q (k v) (C.get v) a
    else horizon C.length q + 2 * (16 * v.val + a)
  let rest (u : ℕ) : ℕ :=
    if filler C.length q u then u else horizon C.length q + 32 * C.length + u
  have hslot (v : Fin C.length) (a : ℕ) (ha : a < 16) :
      ¬ (slot v a < horizon C.length q ∧ filler C.length q (slot v a)) ∧
        slot v a < horizon C.length q + 32 * C.length := by
    have hv := v.isLt
    simp only [slot]
    split_ifs with h
    · have := (chosen_le (n := C.length) (hC v) (hk v h) ha).2
      exact ⟨fun hf => chosen_not_filler (hk v h) hf.2, by omega⟩
    · omega
  have hinj (v w : Fin C.length) (a b : ℕ) (ha : a < 16) (hb : b < 16)
      (h : slot v a = slot w b) : v = w ∧ a = b := by
    simp only [slot] at h
    split_ifs at h with hv hw hw
    · rcases chosen_eq (hk v hv) (hk w hw) h with ⟨-, h₁, h₂⟩ | ⟨h₄, h₄', h₂, hstep⟩
      · exact ⟨hkinj v w hv hw h₁, h₂⟩
      · have f₁ := step_facts (hC v) (show (a - 4) / 2 < 6 by omega)
        have f₂ := step_facts (hC w) (show (b - 4) / 2 < 6 by omega)
        rw [← hstep] at f₂
        have hvw : v = w := by
          refine (hx _ ?_).unique ⟨hv, f₁.2.2⟩ ⟨hw, f₂.2.2⟩
          split_ifs <;> omega
        subst hvw
        have := step_injective (hC v) (by omega) (by omega) hstep
        exact ⟨rfl, by omega⟩
    · have := (chosen_le (n := C.length) (hC v) (hk v hv) ha).2
      omega
    · have := (chosen_le (n := C.length) (hC w) (hk w hw) hb).2
      omega
    · exact ⟨Fin.ext (by omega), by omega⟩
  let s : Piece q C → ℕ
    | .inl p => slot p.1 p.2
    | .inr u => rest u
  refine ⟨s, ?_, fun v a => ?_, ?_⟩
  · rintro (⟨v, a⟩ | u) (⟨w, b⟩ | u') h
    · obtain ⟨rfl, hab⟩ := hinj v w a b a.isLt b.isLt h
      rw [Fin.ext hab]
    · have := hslot v a a.isLt
      change slot v a = rest u' at h
      rw [h] at this
      simp only [rest] at this
      split_ifs at this with hf
      · exact absurd ⟨u'.isLt, hf⟩ this.1
      · omega
    · have := hslot w b b.isLt
      change rest u = slot w b at h
      rw [← h] at this
      simp only [rest] at this
      split_ifs at this with hf
      · exact absurd ⟨u.isLt, hf⟩ this.1
      · omega
    · change rest u = rest u' at h
      have h₁ := u.isLt
      have h₂ := u'.isLt
      simp only [rest] at h
      refine congrArg _ (Fin.ext ?_)
      split_ifs at h <;> omega
  · change slot v a.val + 2 ≤ slot v (a.val + 1)
    have ha := a.isLt
    simp only [slot]
    split_ifs with h
    · exact chosen_step (hC v) (hk v h) (by omega)
    · omega
  · have hfill : ∑ u : Fin (horizon C.length q), (s (.inr u) - due q C (.inr u)) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have hu := u.isLt
      simp only [s, rest, due, forever]
      split_ifs <;> omega
    have hchain (v : Fin C.length) : ∑ a : Fin 16, (s (.inl (v, a)) - due q C (.inl (v, a))) ≤
        if v ∈ S then 0 else 5 * (6 * q + 1) * period C.length + 256 * C.length := by
      split_ifs with h
      · refine (Finset.sum_eq_zero fun a _ => ?_).le
        have := (chosen_le (n := C.length) (hC v) (hk v h) a.isLt).1
        simp only [s, slot, due]
        rw [ite_eq_left h]
        omega
      · exact idle_cost (hC v) fun a => (hslot v a a.isLt).2.le
    rw [Fintype.sum_sum_type, hfill, Nat.add_zero, Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun v _ => hchain v).trans (le_of_eq ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, Nat.zero_add, Finset.sum_const, smul_eq_mul]
    unfold bound
    congr 1
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin C.length)))
      (· ∈ S)
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hS, Finset.card_univ, Fintype.card_fin] at h
    omega

/-! ### The reduction -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

section PolynomialTime

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

-- Raw polynomial-time maps for the operations that the reduction uses.

private theorem rawHeadD (d : β) : PolyRaw fun l : List β => l.headD d :=
  ⟨fun x => if x.isEmpty then bitEncode d else firstFrame x,
    polyIte polyIsEmpty (polyConst _) polyFirstFrame, fun l => by
      cases l with
      | nil => rfl
      | cons a l =>
        have h : (delimit (bitEncode a) ++ bitEncode l).isEmpty = false := by
          cases h : delimit (bitEncode a) ++ bitEncode l with
          | nil =>
            have := congrArg List.length h
            simp at this
          | cons => rfl
        simp [PolyRaw.encode_cons, h]⟩

private theorem rawTail : PolyRaw fun l : List β => l.tail :=
  ⟨afterFrame, polyAfterFrame, fun l => by
    cases l with
    | nil => rfl
    | cons a l => exact afterFrame_delimit _ _⟩

private theorem rawGetD {l : α → List β} {i : α → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) (d : β) :
    PolyRaw fun a => (l a).getD (i a) d :=
  (((hl.pair hi).comp PolyRaw.dropTakeOne).comp (rawHeadD d)).congr fun a => by
    rw [List.getD_eq_getElem?_getD]
    rcases lt_or_ge (i a) (l a).length with h | h
    · rw [List.drop_eq_getElem_cons h, List.getElem?_eq_getElem h]
      rfl
    · rw [List.drop_eq_nil_of_le h, List.getElem?_eq_none h]
      rfl

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp .natLt

private theorem rawIte {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PolyRaw fun a => decide (p a)) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if p a then f a else g a :=
  (hp.ite hf hg).congr fun a => by simp

private theorem rawLe {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a ≤ g a) := (hf.pair hg).comp BinaryNatArith.natLe_raw

private theorem rawMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a := (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem rawAnd {p r : α → Prop} [DecidablePred p] [DecidablePred r]
    (hp : PolyRaw fun a => decide (p a)) (hr : PolyRaw fun a => decide (r a)) :
    PolyRaw fun a => decide (p a ∧ r a) :=
  (PolyRaw.boolOp Bool.and hp hr).congr fun a => by simp

private theorem rawMin {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => min (f a) (g a) := by
  simpa only [min_def] using rawIte (rawLe hf hg) hf hg

private theorem rawMax {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => max (f a) (g a) := by
  simpa only [max_def] using rawIte (rawLe hf hg) hg hf

variable {n q r : α → ℕ} {s : α → List ℕ}

private theorem rawWall (hn : PolyRaw n) : PolyRaw fun a => wall (n a) :=
  ((PolyRaw.const 400).natMul ((hn.comp .succ).natMul (hn.comp .succ))).congr fun a => by
    simp only [wall, pow_two]

private theorem rawPeriod (hn : PolyRaw n) : PolyRaw fun a => period (n a) :=
  (rawWall hn).natAdd (.const 4)

private theorem rawStart (hn : PolyRaw n) (hq : PolyRaw q) (hr : PolyRaw r) :
    PolyRaw fun a => start (n a) (q a) (r a) :=
  ((PolyRaw.const 8).natMul hq).natAdd (hr.natMul (rawPeriod hn))

private theorem rawHorizon (hn : PolyRaw n) (hq : PolyRaw q) :
    PolyRaw fun a => horizon (n a) (q a) :=
  rawStart hn hq (((PolyRaw.const 6).natMul hq).natAdd (.const 1))

private theorem rawForever (hn : PolyRaw n) (hq : PolyRaw q) :
    PolyRaw fun a => forever (n a) (q a) :=
  ((rawHorizon hn hq).natAdd ((PolyRaw.const 32).natMul hn)).natAdd (rawHorizon hn hq)

private theorem rawElements (hs : PolyRaw s) :
    PolyRaw (fun a => low (s a)) ∧ PolyRaw (fun a => middle (s a)) ∧
      PolyRaw fun a => high (s a) := by
  have h₁ := hs.comp (rawHeadD 0)
  have h₂ := (hs.comp rawTail).comp (rawHeadD 0)
  have h₃ := ((hs.comp rawTail).comp rawTail).comp (rawHeadD 0)
  have hl : PolyRaw fun a => low (s a) := rawMin h₁ (rawMin h₂ h₃)
  have hh : PolyRaw fun a => high (s a) := rawMax h₁ (rawMax h₂ h₃)
  exact ⟨hl, (((h₁.natAdd h₂).natAdd h₃).natSub hl).natSub hh, hh⟩

private theorem rawChainDue (hn : PolyRaw n) (hq : PolyRaw q) (hs : PolyRaw s) :
    PolyRaw fun a => chainDue (n a) (q a) (s a) := by
  obtain ⟨hl, hm, hh⟩ := rawElements hs
  have hz := rawForever hn hq
  have h₀ := rawStart hn hq (PolyRaw.const 0)
  have up {x : α → ℕ} (hx : PolyRaw x) : PolyRaw fun a => start (n a) (q a) (x a + 1) :=
    rawStart hn hq (hx.natAdd (.const 1))
  have down {x : α → ℕ} (hx : PolyRaw x) : PolyRaw fun a => start (n a) (q a) (6 * q a - x a) :=
    rawStart hn hq (((PolyRaw.const 6).natMul hq).natSub hx)
  exact hz.cons <| hz.cons <| h₀.cons <| h₀.cons <| hz.cons <| (up hl).cons <| hz.cons <|
    (up hm).cons <| hz.cons <| (up hh).cons <| hz.cons <| (down hh).cons <| hz.cons <|
    (down hm).cons <| hz.cons <| (down hl).cons .nil

private theorem rawFiller (hn : PolyRaw n) (hq : PolyRaw q) (hr : PolyRaw r) :
    PolyRaw fun a => decide (filler (n a) (q a) (r a)) := by
  have h₈ := (PolyRaw.const 8).natMul hq
  refine (PolyRaw.boolOp Bool.or
    (((rawMod hr (.const 2)).pair (PolyRaw.const 1)).comp .natEq)
    (rawAnd (rawLe h₈ hr) (rawLt (rawMod (hr.natSub h₈) (rawPeriod hn)) (rawWall hn)))).congr
      fun a => ?_
  simp [filler]

end PolynomialTime

private instance instDecidableGood (q : ℕ) (s : List ℕ) : Decidable (good q s) := by
  unfold good; infer_instance

-- A loop at the job `0` for each reason why `(q, C)` cannot have an exact cover.
private def flaws (q : ℕ) (C : List (List ℕ)) : List (ℕ × ℕ) :=
  (if q ≤ C.length then [] else [(0, 0)]) ++ C.flatMap fun s => if good q s then [] else [(0, 0)]

-- The reduction on decoded instances.
private def build (i : ExactCoverBy3SetsInstance) :
    TwoProcessorUnitFlowShopChainsTardinessInstance :=
  let I := shop (min i.1 i.2.length) i.2
  (I.1, I.2.1 ++ flaws i.1 i.2, I.2.2)

private theorem rawBuild : PolyRaw build := by
  have hn : PolyRaw fun i : ExactCoverBy3SetsInstance => i.2.length := PolyRaw.snd.comp .length
  have hq : PolyRaw fun i : ExactCoverBy3SetsInstance => min i.1 i.2.length :=
    rawMin .fst hn
  have h16 := (PolyRaw.const (α := ExactCoverBy3SetsInstance) 16).natMul hn
  have hsize (i : ExactCoverBy3SetsInstance) : i.2.length ≤ (bitEncode i).length := by
    have := PolyRaw.length_le_encode_list i.2
    rw [PolyRaw.encode_prod, List.length_append]
    omega
  -- The due dates.
  have hdates : PolyRaw fun i : ExactCoverBy3SetsInstance =>
      (shop (min i.1 i.2.length) i.2).1 := by
    have hrange := PolyRaw.range (h16.natAdd (rawHorizon hn hq))
      (Polynomial.C 2448 * (Polynomial.X + 1) ^ 3) fun i => by
        have hle : min i.1 i.2.length ≤ i.2.length := min_le_right _ _
        have hb : 16 * i.2.length + horizon i.2.length (min i.1 i.2.length) ≤
            2448 * (i.2.length + 1) ^ 3 := by
          have h₁ : (6 * min i.1 i.2.length + 1) * period i.2.length ≤
              (6 * i.2.length + 1) * period i.2.length := Nat.mul_le_mul_right _ (by omega)
          unfold horizon start
          unfold period wall at h₁ ⊢
          nlinarith
        refine hb.trans ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (hsize i)) 3)
    refine PolyRaw.listMap (f := fun i j => slotDue (min i.1 i.2.length) i.2 j + 2) hrange ?_
    have hn' := (PolyRaw.fst (β := ℕ)).comp hn
    have hq' := (PolyRaw.fst (β := ℕ)).comp hq
    have h16' := (PolyRaw.fst (β := ℕ)).comp h16
    have hC : PolyRaw fun p : ExactCoverBy3SetsInstance × ℕ => p.1.2 := PolyRaw.fst.comp .snd
    have hj : PolyRaw fun p : ExactCoverBy3SetsInstance × ℕ => p.2 := .snd
    exact (rawIte (rawLt hj h16')
      (rawGetD (rawChainDue hn' hq' (rawGetD hC (hj.natDiv (.const 16)) []))
        (rawMod hj (.const 16)) 0)
      (rawIte (rawFiller hn' hq' (hj.natSub h16')) (hj.natSub h16')
        (rawForever hn' hq'))).natAdd (.const 2)
  -- The arcs.
  have harcs : PolyRaw fun i : ExactCoverBy3SetsInstance => arcs i.2.length := by
    have hrange := PolyRaw.range h16 (Polynomial.C 16 * Polynomial.X) fun i => by
      simpa using hsize i
    refine PolyRaw.listFlatMap (f := fun _ j => if j % 16 + 1 < 16 then [(j, j + 1)] else [])
      hrange ?_
    have hj : PolyRaw fun p : ExactCoverBy3SetsInstance × ℕ => p.2 := .snd
    exact rawIte (rawLt ((rawMod hj (.const 16)).natAdd (.const 1)) (.const 16))
      (hj.pair (hj.natAdd (.const 1))).singleton .nil
  have hflaws : PolyRaw fun i : ExactCoverBy3SetsInstance => flaws i.1 i.2 := by
    refine (rawIte (rawLe .fst hn) .nil (.const _)).append
      (PolyRaw.listFlatMap (f := fun i s => if good i.1 s then [] else [(0, 0)]) .snd ?_)
    have hs : PolyRaw fun p : ExactCoverBy3SetsInstance × List ℕ => p.2 := .snd
    have hQ : PolyRaw fun p : ExactCoverBy3SetsInstance × List ℕ => p.1.1 := PolyRaw.fst.comp .fst
    obtain ⟨hl, hm, hh⟩ := rawElements hs
    exact rawIte (rawAnd (((hs.comp .length).pair (.const 3)).comp .natEq)
      (rawAnd (rawLt hl hm) (rawAnd (rawLt hm hh) (rawLt hh ((PolyRaw.const 3).natMul hQ)))))
      .nil (.const _)
  have hbound : PolyRaw fun i : ExactCoverBy3SetsInstance =>
      bound i.2.length (min i.1 i.2.length) :=
    (hn.natSub hq).natMul (((((PolyRaw.const 5).natMul (((PolyRaw.const 6).natMul hq).natAdd
      (.const 1))).natMul (rawPeriod hn))).natAdd ((PolyRaw.const 256).natMul hn))
  exact hdates.pair ((harcs.append hflaws).pair hbound)

private theorem good_iff (q : ℕ) (s : List ℕ) :
    good q s ↔ s.length = 3 ∧ s.Nodup ∧ ∀ x ∈ s, x < 3 * q := by
  refine and_congr_right fun h => ?_
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp h
  simp [low, middle, high]
  omega

private theorem of_not_mem_flaws {q : ℕ} {C : List (List ℕ)} (h : (0, 0) ∉ flaws q C) :
    q ≤ C.length ∧ ∀ s ∈ C, good q s := by
  simp only [flaws, List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at h
  refine ⟨by_contra fun hq => h.1 (by simp [hq]), fun s hs => by_contra fun hg => ?_⟩
  exact h.2 s hs (by simp [hg])

private theorem build_correct (i : ExactCoverBy3SetsInstance) :
    ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3SetsFeasible i ↔
      WellFormed (build i) ∧ TwoProcessorUnitFlowShopChainsTardinessFeasible (build i) := by
  obtain ⟨q, C⟩ := i
  have hwf : ExactCoverBy3Sets.WellFormed (q, C) ↔ ∀ s ∈ C, good q s :=
    forall₂_congr fun s _ => (good_iff q s).symm
  rw [hwf]
  by_cases h : q ≤ C.length ∧ ∀ s ∈ C, good q s
  · obtain ⟨hq, hall⟩ := h
    have hflaws : flaws q C = [] := by
      simp only [flaws, ite_eq_left hq, List.nil_append, List.flatMap_eq_nil_iff]
      exact fun s hs => ite_eq_left (hall s hs)
    have hb : build (q, C) = shop q C := by
      simp only [build, hflaws, List.append_nil, Nat.min_eq_left hq]
    have hC : ∀ v, good q (C.get v) := fun v => hall _ (List.get_mem _ _)
    rw [hb, and_iff_right hall, and_iff_right (shop_wellFormed q C), exactCover_iff hC,
      feasible_iff]
    constructor
    · rintro ⟨S, hS, hx⟩
      exact schedule_of_cover hC hS hx
    · rintro ⟨s, hs, hc, hK⟩
      obtain ⟨S, hS, hr⟩ := selection_of_schedule hq hC hs hc hK
      exact ⟨S, hS, cover_of_selection hC hS hr⟩
  · refine iff_of_false (fun ⟨hall, hf⟩ => h ⟨?_, hall⟩) fun ⟨hw, _⟩ => ?_
    · obtain ⟨S, hS, -⟩ := (exactCover_iff fun v => hall _ (List.get_mem _ v)).mp hf
      rw [← hS]
      exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
    · have hmem : (0, 0) ∈ (build (q, C)).2.1 :=
        List.mem_append_right _ (by_contra fun hn => h (of_not_mem_flaws hn))
      exact hw.2.2.2 ⟨0, (hw.1 _ hmem).1⟩ (.single hmem)

private theorem reduction : Cslib.Complexity.PolyManyOneRed exactCoverBy3SetsDec
    twoProcessorUnitFlowShopChainsTardinessDec := by
  let reject : TwoProcessorUnitFlowShopChainsTardinessInstance := ([], [(0, 0)], 0)
  have hpoly : IsPolyTime fun x : List Bool =>
      (bitDecode (α := ExactCoverBy3SetsInstance) x).elim reject build :=
    PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat (polyCanonical_list
      (polyCanonical_list polyCanonical_nat))) (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))) rawBuild reject
  refine ⟨_, hpoly.comp polyEncode, fun x => ?_⟩
  simp only [exactCoverBy3SetsDec, twoProcessorUnitFlowShopChainsTardinessDec,
    Function.comp_apply, bitDecode_bitEncode]
  cases bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none =>
    rw [eq_comm, decide_eq_false_iff_not]
    rintro ⟨h, -⟩
    exact absurd (h.1 (0, 0) (List.mem_singleton_self _)).1 (Nat.not_lt_zero _)
  | some i => exact decide_eq_decide.mpr (build_correct i)

/-- **SAT reduces to TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust (1999); Brucker and Knust's
classification (`F2|pᵢⱼ = 1; chains|∑ Tᵢ`). -/
public theorem satDec_polyManyOneRed_twoProcessorUnitFlowShopChainsTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorUnitFlowShopChainsTardinessDec :=
  ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans reduction

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness
