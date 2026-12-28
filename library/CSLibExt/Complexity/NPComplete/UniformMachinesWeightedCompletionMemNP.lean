/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UniformMachinesWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# UNIFORM PARALLEL MACHINE SCHEDULING, total weighted completion time, belongs to NP

* `uniformMachinesWeightedCompletion_mem_NP_of_any`: for every number `m` of machines, the
  decision problem `uniformMachinesWeightedCompletionDec m` belongs to `Cslib.Complexity.NP`.
* `uniformMachinesWeightedCompletion_mem_NP`: the same for every `m ≥ 2`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree (decode_shift)
open MultiprocessorScheduling (Task taskLength)
open MultiprocessorSchedulingSpeedFactors (MultiprocessorSchedulingSpeedFactorsInstance
  toMultiprocessorScheduling speed)
open UniformMachinesReleaseMakespan (completion IsNonOverlapping)

-- The term of a row `(k, P, p, w, σ)`: its weight times its completion `P + p` in processing units,
-- scaled by the factor `X_k` of its machine.
private def term (Xs : List ℕ) (r : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  r.2.2.2.1 * (r.2.1 + r.2.2.1) * Xs.getD r.1 0

section
variable {m : ℕ} {i : UniformMachinesWeightedCompletionInstance} {L : ℕ} {Xs : List ℕ}
  {rows : List (ℕ × ℕ × ℕ × ℕ × ℕ)}

-- The suffix sums strictly decrease along the rows.
private theorem sigma_lt (hpos : ∀ t (ht : t < rows.length), 0 < term Xs rows[t])
    (hchain : ∀ t (ht : t < rows.length),
      (rows[t]).2.2.2.2 = term Xs rows[t] + (rows.getD (t + 1) (0, 0, 0, 0, 0)).2.2.2.2) :
    ∀ t u (ht : t < u) (hu : u < rows.length),
      (rows[u]).2.2.2.2 < (rows[t]'(ht.trans hu)).2.2.2.2 := by
  intro t u htu hu
  induction u, htu using Nat.le_induction with
  | base =>
    have h := hchain t (by omega)
    have h' : rows.getD (t + 1) (0, 0, 0, 0, 0) = rows[t + 1] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
    rw [h'] at h
    have := hpos t (by omega)
    change rows[t + 1].2.2.2.2 < rows[t].2.2.2.2
    omega
  | succ u hle ih =>
    have h := hchain u (by omega)
    have h' : rows.getD (u + 1) (0, 0, 0, 0, 0) = rows[u + 1] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
    rw [h'] at h
    have := hpos u (by omega)
    have := ih (by omega)
    omega

-- The first suffix sum is the sum of all terms.
private theorem sigma_eq_sum (hchain : ∀ t (ht : t < rows.length),
      (rows[t]).2.2.2.2 = term Xs rows[t] + (rows.getD (t + 1) (0, 0, 0, 0, 0)).2.2.2.2) :
    ∀ t, (rows.getD t (0, 0, 0, 0, 0)).2.2.2.2 = ((rows.drop t).map (term Xs)).sum := by
  intro t
  induction h : rows.length - t generalizing t with
  | zero =>
    have : rows.length ≤ t := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this, List.drop_eq_nil_of_le this]
  | succ d ih =>
    have ht : t < rows.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some,
      hchain t ht, ih (t + 1) (by omega), List.drop_eq_getElem_cons ht, List.map_cons,
      List.sum_cons]

end

section
variable {m : ℕ} {i : UniformMachinesWeightedCompletionInstance} {L : ℕ} {Xs : List ℕ}
  {rows : List (ℕ × ℕ × ℕ × ℕ × ℕ)}

-- Dividing by the speed is multiplying by `X_k / L`.
private theorem div_speed (hsp : ∀ s ∈ i.1.2.1, 0 < s.1 ∧ 0 < s.2) (hL : 0 < L)
    (hX : ∀ j (hj : j < i.1.2.1.length), Xs.getD j 0 * (i.1.2.1[j]).1 = (i.1.2.1[j]).2 * L)
    (p : Fin i.1.2.1.length) (q : ℚ) :
    q / speed i.1 p = q * Xs.getD p 0 / L := by
  obtain ⟨ha, hb⟩ := hsp _ (List.get_mem _ _)
  have h := hX p p.2
  have h' : (Xs.getD p 0 : ℚ) * ((i.1.2.1.get p).1 : ℚ) = ((i.1.2.1.get p).2 : ℚ) * L := by
    exact_mod_cast h
  unfold speed
  have ha' : (0 : ℚ) < (i.1.2.1.get p).1 := by exact_mod_cast ha
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  rw [div_div_eq_mul_div, mul_div_assoc, mul_div_assoc]
  congr 1
  rw [div_eq_div_iff (ne_of_gt ha') (ne_of_gt hL')]
  exact h'.symm

private theorem feasible_of_rows (hwf : WellFormed m i) (hL : 0 < L)
    (hX : ∀ j (hj : j < i.1.2.1.length), Xs.getD j 0 * (i.1.2.1[j]).1 = (i.1.2.1[j]).2 * L)
    (hlen : rows.length = i.1.1.length)
    (hp : ∀ t (ht : t < rows.length), (rows[t]).2.2.1 = i.1.1.getD t 0)
    (hw : ∀ t (ht : t < rows.length), (rows[t]).2.2.2.1 = i.2.getD t 0)
    (hk : ∀ r ∈ rows, r.1 < i.1.2.1.length)
    (hchain : ∀ t (ht : t < rows.length),
      (rows[t]).2.2.2.2 = term Xs rows[t] + (rows.getD (t + 1) (0, 0, 0, 0, 0)).2.2.2.2)
    (hdisj : ∀ r ∈ rows, ∀ r' ∈ rows, r.2.2.2.2 = r'.2.2.2.2 ∨ r.1 ≠ r'.1 ∨
      r.2.1 + r.2.2.1 ≤ r'.2.1 ∨ r'.2.1 + r'.2.2.1 ≤ r.2.1)
    (hbud : (rows.getD 0 (0, 0, 0, 0, 0)).2.2.2.2 ≤ i.1.2.2 * L) :
    UniformMachinesWeightedCompletionFeasible i := by
  obtain ⟨⟨hpp, -, hsp, hwl⟩, hwp, -⟩ := hwf
  have hspd (p : Fin i.1.2.1.length) : 0 < speed i.1 p := by
    obtain ⟨ha, hb⟩ := hsp _ (List.get_mem _ _)
    unfold speed
    positivity
  have hX0 : ∀ j (hj : j < i.1.2.1.length), 0 < Xs.getD j 0 := by
    intro j hj
    have h := hX j hj
    have hb := (hsp _ (List.getElem_mem hj)).2
    have : 0 < Xs.getD j 0 * (i.1.2.1[j]).1 := by rw [h]; positivity
    exact Nat.pos_of_mul_pos_right this
  have hpos : ∀ t (ht : t < rows.length), 0 < term Xs rows[t] := by
    intro t ht
    unfold term
    have hwt : 0 < (rows[t]).2.2.2.1 := by
      rw [hw t ht, List.getD_eq_getElem _ _ (by omega)]
      exact hwp _ (List.getElem_mem _)
    have hpt : 0 < (rows[t]).2.2.1 := by
      rw [hp t ht, List.getD_eq_getElem _ _ (by omega)]
      exact hpp _ (List.getElem_mem _)
    have := hX0 _ (hk _ (List.getElem_mem ht))
    positivity
  have hlt := sigma_lt hpos hchain
  -- the schedule
  let row (t : Task (toMultiprocessorScheduling i.1)) : ℕ × ℕ × ℕ × ℕ × ℕ := rows[t.1]'(by
    have := t.2; change (t : ℕ) < i.1.1.length at this; omega)
  have hrow_mem (t : Task (toMultiprocessorScheduling i.1)) : row t ∈ rows :=
    List.getElem_mem _
  let μ (t : Task (toMultiprocessorScheduling i.1)) : Fin i.1.2.1.length :=
    ⟨(row t).1, hk _ (hrow_mem t)⟩
  let S (t : Task (toMultiprocessorScheduling i.1)) : ℚ := ((row t).2.1 : ℚ) / speed i.1 (μ t)
  have hlenT (t : Task (toMultiprocessorScheduling i.1)) :
      (taskLength (toMultiprocessorScheduling i.1) t : ℚ) = (row t).2.2.1 := by
    have := t.2
    change (t : ℕ) < i.1.1.length at this
    rw [hp t (by omega), List.getD_eq_getElem _ _ this]
    rfl
  have hcomp (t : Task (toMultiprocessorScheduling i.1)) :
      completion i.1 μ S t = (((row t).2.1 + (row t).2.2.1 : ℕ) : ℚ) / speed i.1 (μ t) := by
    simp only [completion, S, hlenT, Nat.cast_add, add_div]
  refine ⟨μ, S, ?_, ?_, ?_⟩
  · intro t u htu hμ
    have hne : (t : ℕ) ≠ u := fun h => htu (Fin.ext h)
    have hk' : (row t).1 = (row u).1 := congrArg Fin.val hμ
    rcases hdisj _ (hrow_mem t) _ (hrow_mem u) with h | h | h | h
    · exfalso
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · have := hlt t u h' (by have := u.2; change (u : ℕ) < i.1.1.length at this; omega)
        exact absurd h (Nat.ne_of_gt this)
      · have := hlt u t h' (by have := t.2; change (t : ℕ) < i.1.1.length at this; omega)
        exact absurd h (Nat.ne_of_lt this)
    · exact absurd hk' h
    · left
      rw [hcomp]
      change _ ≤ ((row u).2.1 : ℚ) / speed i.1 (μ u)
      rw [← hμ]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) (hspd _).le
    · right
      rw [hcomp]
      change _ ≤ ((row t).2.1 : ℚ) / speed i.1 (μ t)
      rw [hμ]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) (hspd _).le
  · intro t
    exact div_nonneg (by positivity) (hspd _).le
  · have hterm (t : Task (toMultiprocessorScheduling i.1)) :
        (weight i t : ℚ) * completion i.1 μ S t = (term Xs (row t) : ℚ) / L := by
      have := t.2
      change (t : ℕ) < i.1.1.length at this
      rw [hcomp, div_speed hsp hL hX]
      simp only [weight, term, ← hw t (by omega), μ, row]
      push_cast
      ring
    simp_rw [hterm, ← Finset.sum_div]
    rw [div_le_iff₀ (by exact_mod_cast hL)]
    have hsum : (∑ t : Task (toMultiprocessorScheduling i.1), (term Xs (row t) : ℚ)) =
        (((rows.map (term Xs)).sum : ℕ) : ℚ) := by
      rw [← Fin.sum_univ_fun_getElem, Nat.cast_sum]
      exact Fintype.sum_equiv (finCongr hlen.symm) _ _ (fun _ => rfl)
    rw [hsum]
    have h0 := sigma_eq_sum hchain 0
    rw [List.drop_zero] at h0
    rw [← h0]
    exact_mod_cast hbud
end

/-! ### Schedules with no idle time -/

section
variable {i : UniformMachinesWeightedCompletionInstance}
  {μ : Task (toMultiprocessorScheduling i.1) → Fin i.1.2.1.length}
  {S : Task (toMultiprocessorScheduling i.1) → ℚ}

/-- The jobs that start before `t` on the machine of `t`. -/
private def before (μ : Task (toMultiprocessorScheduling i.1) → Fin i.1.2.1.length)
    (S : Task (toMultiprocessorScheduling i.1) → ℚ) (t : Task (toMultiprocessorScheduling i.1)) :
    Finset (Task (toMultiprocessorScheduling i.1)) :=
  Finset.univ.filter fun u => μ u = μ t ∧ S u < S t

/-- The total processing time of the jobs before `t` on its machine. -/
private def packed (μ : Task (toMultiprocessorScheduling i.1) → Fin i.1.2.1.length)
    (S : Task (toMultiprocessorScheduling i.1) → ℚ) (t : Task (toMultiprocessorScheduling i.1)) :
    ℕ :=
  ∑ u ∈ before μ S t, taskLength (toMultiprocessorScheduling i.1) u

private theorem lt_completion (hpp : ∀ p ∈ i.1.1, 0 < p) (hsp : ∀ s ∈ i.1.2.1, 0 < s.1 ∧ 0 < s.2)
    (t : Task (toMultiprocessorScheduling i.1)) : S t < completion i.1 μ S t := by
  unfold completion
  have : 0 < taskLength (toMultiprocessorScheduling i.1) t := hpp _ (List.get_mem _ _)
  have : 0 < speed i.1 (μ t) := by
    obtain ⟨ha, hb⟩ := hsp _ (List.get_mem _ _)
    unfold speed
    positivity
  have : (0 : ℚ) < (taskLength (toMultiprocessorScheduling i.1) t : ℚ) / speed i.1 (μ t) := by
    positivity
  linarith

private theorem start_ne (hno : IsNonOverlapping i.1 μ S) (hpp : ∀ p ∈ i.1.1, 0 < p)
    (hsp : ∀ s ∈ i.1.2.1, 0 < s.1 ∧ 0 < s.2) {t u : Task (toMultiprocessorScheduling i.1)}
    (htu : t ≠ u) (hμ : μ t = μ u) : S t ≠ S u := by
  intro he
  rcases hno t u htu hμ with h | h
  · have := lt_completion (μ := μ) (S := S) hpp hsp t
    linarith
  · have := lt_completion (μ := μ) (S := S) hpp hsp u
    linarith

private theorem packed_add_le {t u : Task (toMultiprocessorScheduling i.1)}
    (hμ : μ u = μ t) (hS : S u < S t) :
    packed μ S u + taskLength (toMultiprocessorScheduling i.1) u ≤ packed μ S t := by
  have hsub : insert u (before μ S u) ⊆ before μ S t := by
    intro v hv
    simp only [Finset.mem_insert, before, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with rfl | ⟨h1, h2⟩
    · exact ⟨hμ, hS⟩
    · exact ⟨h1.trans hμ, h2.trans hS⟩
  have hnot : u ∉ before μ S u := by simp [before]
  unfold packed
  rw [add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset hsub

private theorem packed_div_le (hno : IsNonOverlapping i.1 μ S) (hpp : ∀ p ∈ i.1.1, 0 < p)
    (hsp : ∀ s ∈ i.1.2.1, 0 < s.1 ∧ 0 < s.2) (hS0 : ∀ t, 0 ≤ S t) :
    ∀ t, (packed μ S t : ℚ) / speed i.1 (μ t) ≤ S t := by
  intro t
  induction h : (before μ S t).card using Nat.strong_induction_on generalizing t with
  | _ c ih =>
  rcases (before μ S t).eq_empty_or_nonempty with he | hne
  · simp [packed, he, hS0 t]
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (before μ S t) S hne
  have hu' := hu
  simp only [before, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
  obtain ⟨hμ, hSu⟩ := hu'
  have hut : u ≠ t := fun e => by rw [e] at hSu; exact lt_irrefl _ hSu
  have heq : before μ S t = insert u (before μ S u) := by
    ext v
    simp only [Finset.mem_insert, before, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hv : v = u
      · exact Or.inl hv
      · right
        have hle := hmax v (by simp [before, h1, h2])
        have hne' := start_ne hno hpp hsp hv (h1.trans hμ.symm)
        exact ⟨h1.trans hμ.symm, lt_of_le_of_ne hle hne'⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hμ, hSu⟩
      · exact ⟨h1.trans hμ, h2.trans hSu⟩
  have hnot : u ∉ before μ S u := by simp [before]
  have hcard : (before μ S u).card < c := by
    rw [← h, heq, Finset.card_insert_of_notMem hnot]
    omega
  have ih' := ih _ hcard u rfl
  have hpk : packed μ S t = taskLength (toMultiprocessorScheduling i.1) u + packed μ S u := by
    unfold packed
    rw [heq, Finset.sum_insert hnot]
  -- `u` ends before `t` starts
  have hend : completion i.1 μ S u ≤ S t := by
    rcases hno u t hut hμ with h' | h'
    · exact h'
    · have := lt_completion (μ := μ) (S := S) hpp hsp t
      linarith
  rw [hpk, Nat.cast_add, add_div, ← hμ]
  unfold completion at hend
  linarith
end


-- On raw rows `r` and `r'` (fields machine, start, length, weight, suffix sum): the same suffix
-- sum, other machines, or disjoint processing intervals.
private def apartRaw (r r' : List Bool) : Bool :=
  decide (decodeNat (afterFrame (afterFrame (afterFrame (afterFrame r)))) =
      decodeNat (afterFrame (afterFrame (afterFrame (afterFrame r'))))) ||
    !decide (decodeNat (firstFrame r) = decodeNat (firstFrame r')) ||
    !decide (decodeNat (firstFrame (afterFrame r')) <
      decodeNat (encodeNat (decodeNat (firstFrame (afterFrame r)) +
        decodeNat (firstFrame (afterFrame (afterFrame r)))))) ||
    !decide (decodeNat (firstFrame (afterFrame r)) <
      decodeNat (encodeNat (decodeNat (firstFrame (afterFrame r')) +
        decodeNat (firstFrame (afterFrame (afterFrame r'))))))

-- The suffix sum of row `r` adds its term, with the scale factors `c` of the machines, to the
-- suffix sum of the next row `r'`.
private def linkRaw (c r r' : List Bool) : Bool :=
  frameLt (firstFrame r) c &&
  decide (decodeNat (afterFrame (afterFrame (afterFrame (afterFrame r)))) =
    decodeNat (encodeNat (decodeNat (encodeNat
      (decodeNat (encodeNat (decodeNat (firstFrame (afterFrame (afterFrame (afterFrame r)))) *
        decodeNat (encodeNat (decodeNat (firstFrame (afterFrame r)) +
          decodeNat (firstFrame (afterFrame (afterFrame r))))))) *
      decodeNat (frameAt (firstFrame r) c))) +
      decodeNat (afterFrame (afterFrame (afterFrame (afterFrame r')))))))

-- The scale factor `x` of a machine with speed `s = (a, b)` for the scale `c`: `x a = b c`.
private def scaleRaw (c x s : List Bool) : Bool :=
  decide (decodeNat (encodeNat (decodeNat x * decodeNat (firstFrame s))) =
    decodeNat (encodeNat (decodeNat (afterFrame s) * decodeNat c)))

private theorem polyApart : IsPolyTime fun s => apartRaw (firstFrame s) (afterFrame s) := by
  have hr := polyFirstFrame
  have hr' := polyAfterFrame
  have h4 {g : List Bool → List Bool} (hg : IsPolyTime g) :
      IsPolyTime fun s => afterFrame (afterFrame (afterFrame (afterFrame (g s)))) :=
    (((hg.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have hP {g : List Bool → List Bool} (hg : IsPolyTime g) :
      IsPolyTime fun s => firstFrame (afterFrame (g s)) :=
    (hg.comp polyAfterFrame).comp polyFirstFrame
  have hp {g : List Bool → List Bool} (hg : IsPolyTime g) :
      IsPolyTime fun s => firstFrame (afterFrame (afterFrame (g s))) :=
    ((hg.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hk {g : List Bool → List Bool} (hg : IsPolyTime g) :
      IsPolyTime fun s => firstFrame (g s) := hg.comp polyFirstFrame
  refine combine Bool.or (combine Bool.or (combine Bool.or
    (polyNatEq (h4 hr) (h4 hr')) (polyNotB (polyNatEq (hk hr) (hk hr'))))
    (polyNotB (polyNatLt (hP hr') (polyEncodeAdd (hP hr) (hp hr)))))
    (polyNotB (polyNatLt (hP hr) (polyEncodeAdd (hP hr') (hp hr'))))

private theorem polyLink :
    IsPolyTime fun s => linkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hc := polyFirstFrame
  have hr := polyAfterFrame.comp polyFirstFrame
  have hr' := polyAfterFrame.comp polyAfterFrame
  have h4 {g : List Bool → List Bool} (hg : IsPolyTime g) :
      IsPolyTime fun s => afterFrame (afterFrame (afterFrame (afterFrame (g s)))) :=
    (((hg.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have hP := (hr.comp polyAfterFrame).comp polyFirstFrame
  have hp := ((hr.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hw := (((hr.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyFirstFrame
  have hk := hr.comp polyFirstFrame
  exact combine Bool.and (polyFrameLt hk hc)
    (polyNatEq (h4 hr) (polyEncodeAdd (polyEncodeMul (polyEncodeMul hw (polyEncodeAdd hP hp))
      (polyFrameAt hk hc)) (h4 hr')))

private theorem polyScale :
    IsPolyTime fun s => scaleRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hc := polyFirstFrame
  have hx := polyAfterFrame.comp polyFirstFrame
  have hs := polyAfterFrame.comp polyAfterFrame
  exact polyNatEq (polyEncodeMul hx (hs.comp polyFirstFrame))
    (polyEncodeMul (hs.comp polyAfterFrame) hc)

-- The check of a raw instance `x` and a raw certificate `w`. The certificate gives each job its
-- machine, its start in processing units and a suffix sum of the weighted completion times over
-- the common denominator `L`, checked by the frame loops of
-- `Cslib.Complexity.PolynomialEncoding.FrameLoop`. The check asks only that jobs on one machine do
-- not overlap; the certificate built by `exists_rows` runs the jobs of each machine back to back.
private def checkRaw (m : ℕ) (x w : List Bool) : Bool :=
  (bitDecode (α := (List ℕ × List (ℕ × ℕ) × ℕ) × List ℕ) x).isSome &&
  (bitDecode (α := ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) w).isSome &&
  allF (fun _ b => decide (decodeNat [] < decodeNat b)) [] (firstFrame (firstFrame x)) &&
  frameCountEq (encodeNat m) (firstFrame (afterFrame (firstFrame x))) &&
  allF (fun _ s => decide (decodeNat [] < decodeNat (firstFrame s)) &&
      decide (decodeNat [] < decodeNat (afterFrame s))) []
    (firstFrame (afterFrame (firstFrame x))) &&
  all2 (fun _ _ _ => true) [] (afterFrame x) (firstFrame (firstFrame x)) &&
  allF (fun _ b => decide (decodeNat [] < decodeNat b)) [] (afterFrame x) &&
  decide (decodeNat [] < decodeNat (afterFrame (afterFrame (firstFrame x)))) &&
  decide (decodeNat [] < decodeNat (firstFrame w)) &&
  all2 scaleRaw (firstFrame w) (firstFrame (afterFrame w))
    (firstFrame (afterFrame (firstFrame x))) &&
  all2 (fun _ p r => decide (decodeNat p = decodeNat (firstFrame (afterFrame (afterFrame r))))) []
    (firstFrame (firstFrame x)) (afterFrame (afterFrame w)) &&
  all2 (fun _ v r => decide (decodeNat v =
      decodeNat (firstFrame (afterFrame (afterFrame (afterFrame r)))))) []
    (afterFrame x) (afterFrame (afterFrame w)) &&
  (frameCountEq [] (afterFrame (afterFrame w)) ||
    all2 linkRaw (firstFrame (afterFrame w)) (afterFrame (afterFrame w))
      (afterFrame (afterFrame (afterFrame w)) ++
        delimit (bitEncode ((0, 0, 0, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ)))) &&
  allF (fun c r => allF apartRaw r c) (afterFrame (afterFrame w)) (afterFrame (afterFrame w)) &&
  allF (fun c r => !decide (decodeNat c <
      decodeNat (afterFrame (afterFrame (afterFrame (afterFrame r))))))
    (encodeNat (decodeNat (afterFrame (afterFrame (firstFrame x))) * decodeNat (firstFrame w)))
    (afterFrame (afterFrame w))

private theorem isPolyTime_checkRaw (m : ℕ) :
    IsPolyTime fun q : List Bool × List Bool => checkRaw m q.1 q.2 := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hJ := hx.comp polyFirstFrame
  have hWS := hx.comp polyAfterFrame
  have hPS := hJ.comp polyFirstFrame
  have hSP := (hJ.comp polyAfterFrame).comp polyFirstFrame
  have hK := (hJ.comp polyAfterFrame).comp polyAfterFrame
  have hL := hw.comp polyFirstFrame
  have hXs := (hw.comp polyAfterFrame).comp polyFirstFrame
  have hR := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hpos : IsPolyTime fun s : List Bool => decide (decodeNat [] < decodeNat (afterFrame s)) :=
    polyNatLt (polyConst []) polyAfterFrame
  have hpair : IsPolyTime fun s : List Bool =>
      decide (decodeNat [] < decodeNat (firstFrame (afterFrame s))) &&
        decide (decodeNat [] < decodeNat (afterFrame (afterFrame s))) :=
    combine Bool.and (polyNatLt (polyConst []) (polyAfterFrame.comp polyFirstFrame))
      (polyNatLt (polyConst []) (polyAfterFrame.comp polyAfterFrame))
  have hdI : PolyDecodable ((List ℕ × List (ℕ × ℕ) × ℕ) × List ℕ) :=
    polyDecodable_prod (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat)) (polyDecodable_list polyDecodable_nat)
  have hdC : PolyDecodable (ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        polyDecodable_nat (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
          polyDecodable_nat polyDecodable_nat))))))
  have h3 : IsPolyTime fun s : List Bool => decide (decodeNat (firstFrame (afterFrame s)) =
      decodeNat (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))) :=
    polyNatEq (polyAfterFrame.comp polyFirstFrame)
      ((((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
        polyFirstFrame)
  have h4 : IsPolyTime fun s : List Bool => decide (decodeNat (firstFrame (afterFrame s)) =
      decodeNat (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))))) :=
    polyNatEq (polyAfterFrame.comp polyFirstFrame)
      ((((((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
        polyAfterFrame).comp polyFirstFrame))
  have happ : IsPolyTime fun s : List Bool =>
      allF apartRaw (afterFrame s) (firstFrame s) :=
    polyAllF polyApart polyAfterFrame polyFirstFrame
  have hsent := polyConst (delimit (bitEncode ((0, 0, 0, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ)))
  have htrue : IsPolyTime fun _ : List Bool => true := polyHead (polyConst [true])
  have hbud : IsPolyTime fun s : List Bool => !decide (decodeNat (firstFrame s) <
      decodeNat (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))) :=
    polyNotB (polyNatLt polyFirstFrame
      ((((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
        polyAfterFrame))
  have c1 := combine Bool.and (hdI _ hx)
    (hdC _ hw)
  have c2 := combine Bool.and c1
    (polyAllF (P := fun _ b => decide (decodeNat [] < decodeNat b)) hpos (polyConst []) hPS)
  have c3 := combine Bool.and c2
    (polyFrameCountEq (polyConst (encodeNat m)) hSP)
  have c4 := combine Bool.and c3
    (polyAllF (P := fun _ s => decide (decodeNat [] < decodeNat (firstFrame s)) &&
      decide (decodeNat [] < decodeNat (afterFrame s))) hpair (polyConst []) hSP)
  have c5 := combine Bool.and c4
    (polyAll2 (P := fun _ _ _ => true) htrue (polyConst []) hWS hPS)
  have c6 := combine Bool.and c5
    (polyAllF (P := fun _ b => decide (decodeNat [] < decodeNat b)) hpos (polyConst []) hWS)
  have c7 := combine Bool.and c6
    (polyNatLt (polyConst []) hK)
  have c8 := combine Bool.and c7
    (polyNatLt (polyConst []) hL)
  have c9 := combine Bool.and c8
    (polyAll2 polyScale hL hXs hSP)
  have c10 := combine Bool.and c9
    (polyAll2 (P := fun _ p r => decide (decodeNat p =
      decodeNat (firstFrame (afterFrame (afterFrame r))))) h3 (polyConst []) hPS hR)
  have c11 := combine Bool.and c10
    (polyAll2 (P := fun _ v r => decide (decodeNat v =
      decodeNat (firstFrame (afterFrame (afterFrame (afterFrame r)))))) h4 (polyConst []) hWS hR)
  have c12 := combine Bool.and c11
    (combine Bool.or (polyFrameCountEq (polyConst []) hR)
      (polyAll2 polyLink hXs hR (StreamScan.polyAppend (hR.comp polyAfterFrame) hsent)))
  have c13 := combine Bool.and c12
    (polyAllF (P := fun c r => allF apartRaw r c) happ hR hR)
  have hf := combine Bool.and c13
    (polyAllF (P := fun c r => !decide (decodeNat c <
      decodeNat (afterFrame (afterFrame (afterFrame (afterFrame r)))))) hbud
      (polyEncodeMul hK hL) hR)
  refine polyFromRaw hf fun q => ?_
  obtain ⟨x, w⟩ := q
  have hq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, checkRaw]


/-! ### The check on decoded data -/

private theorem shift_getElem {l : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {t : ℕ} (ht : t < l.length) :
    (l.tail ++ [(0, 0, 0, 0, 0)])[t]'(by cases l <;> simp_all) =
      l.getD (t + 1) (0, 0, 0, 0, 0) := by
  cases l with
  | nil => simp at ht
  | cons a l =>
    simp only [List.tail_cons]
    by_cases h : t < l.length
    · rw [List.getElem_append_left h]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    · have ht' : t = l.length := by simp at ht; omega
      subst ht'
      simp [List.getD_eq_getElem?_getD]

/-! ### Certificates of feasible instances -/

-- The scale factor of machine `j` times its speed numerator is its speed denominator times the
-- product `L` of all speed numerators.
private theorem scale_mul (sp : List (ℕ × ℕ)) (j : ℕ) (hj : j < sp.length) :
    (sp.map fun s => s.2 * ((sp.map Prod.fst).prod / s.1)).getD j 0 * sp[j].1 =
      sp[j].2 * (sp.map Prod.fst).prod := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, mul_assoc,
    Nat.div_mul_cancel]
  exact List.dvd_prod (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)

private theorem exists_rows {m : ℕ} {i : UniformMachinesWeightedCompletionInstance}
    (hwf : WellFormed m i) (hf : UniformMachinesWeightedCompletionFeasible i) :
    ∃ rows : List (ℕ × ℕ × ℕ × ℕ × ℕ),
      rows.length = i.1.1.length ∧
      (∀ t (ht : t < rows.length), (rows[t]).2.2.1 = i.1.1.getD t 0) ∧
      (∀ t (ht : t < rows.length), (rows[t]).2.2.2.1 = i.2.getD t 0) ∧
      (∀ r ∈ rows, r.1 < i.1.2.1.length) ∧
      (∀ t (ht : t < rows.length), (rows[t]).2.2.2.2 =
        term (i.1.2.1.map fun s => s.2 * ((i.1.2.1.map Prod.fst).prod / s.1)) rows[t] +
          (rows.getD (t + 1) (0, 0, 0, 0, 0)).2.2.2.2) ∧
      (∀ r ∈ rows, ∀ r' ∈ rows, r.2.2.2.2 = r'.2.2.2.2 ∨ r.1 ≠ r'.1 ∨
        r.2.1 + r.2.2.1 ≤ r'.2.1 ∨ r'.2.1 + r'.2.2.1 ≤ r.2.1) ∧
      (∀ r ∈ rows, r.2.2.2.2 ≤ i.1.2.2 * (i.1.2.1.map Prod.fst).prod ∧ r.2.1 ≤ i.1.1.sum) := by
  obtain ⟨⟨hpp, -, hsp, -⟩, -, -⟩ := hwf
  obtain ⟨μ, S, hno, hS0, hsum⟩ := hf
  have hX := scale_mul i.1.2.1
  set L := (i.1.2.1.map Prod.fst).prod with hL
  set Xs := i.1.2.1.map fun s => s.2 * (L / s.1) with hXs
  have hLpos : 0 < L := List.prod_pos fun a ha => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact (hsp s hs).1
  have hn : (toMultiprocessorScheduling i.1).1.length = i.1.1.length := rfl
  let tm (t : Task (toMultiprocessorScheduling i.1)) : ℕ :=
    weight i t * (packed μ S t + taskLength (toMultiprocessorScheduling i.1) t) * Xs.getD (μ t) 0
  let terms : List ℕ := List.ofFn tm
  let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ) := List.ofFn fun t => ((μ t : ℕ), packed μ S t,
    taskLength (toMultiprocessorScheduling i.1) t, weight i t, (terms.drop t).sum)
  have hlen : rows.length = i.1.1.length := List.length_ofFn
  have hget (t : ℕ) (ht : t < rows.length) : rows[t] = ((μ ⟨t, by omega⟩ : ℕ),
      packed μ S ⟨t, by omega⟩, taskLength (toMultiprocessorScheduling i.1) ⟨t, by omega⟩,
      weight i ⟨t, by omega⟩, (terms.drop t).sum) := List.getElem_ofFn ..
  have htlen : terms.length = i.1.1.length := List.length_ofFn
  -- the budget
  have hbudget : terms.sum ≤ i.1.2.2 * L := by
    have hq : ((terms.sum : ℕ) : ℚ) =
        ∑ t : Task (toMultiprocessorScheduling i.1), (tm t : ℚ) := by
      simp only [terms, List.sum_ofFn, Nat.cast_sum]
    have hle : ∀ t : Task (toMultiprocessorScheduling i.1),
        (tm t : ℚ) ≤ L * ((weight i t : ℚ) * completion i.1 μ S t) := by
      intro t
      have hd := div_speed (L := L) (Xs := Xs) hsp hLpos hX (μ t)
        (((packed μ S t + taskLength (toMultiprocessorScheduling i.1) t : ℕ) : ℚ))
      have hpk := packed_div_le hno hpp hsp hS0 t
      have hLq : (0 : ℚ) < L := by exact_mod_cast hLpos
      have hc : ((packed μ S t + taskLength (toMultiprocessorScheduling i.1) t : ℕ) : ℚ) /
          speed i.1 (μ t) ≤ completion i.1 μ S t := by
        rw [Nat.cast_add, add_div]
        unfold completion
        linarith
      have heq : (tm t : ℚ) = L * ((weight i t : ℚ) *
          (((packed μ S t + taskLength (toMultiprocessorScheduling i.1) t : ℕ) : ℚ) /
            speed i.1 (μ t))) := by
        rw [hd]
        simp only [tm]
        push_cast
        field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) hLq.le
    have h1 : (((terms.sum : ℕ) : ℚ)) ≤ L * i.1.2.2 := by
      rw [hq]
      calc ∑ t, (tm t : ℚ) ≤ ∑ t, (L : ℚ) * ((weight i t : ℚ) * completion i.1 μ S t) :=
            Finset.sum_le_sum fun t _ => hle t
        _ = L * ∑ t, (weight i t : ℚ) * completion i.1 μ S t := by rw [Finset.mul_sum]
        _ ≤ L * i.1.2.2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    have : ((terms.sum : ℕ) : ℚ) ≤ ((i.1.2.2 * L : ℕ) : ℚ) := by rw [Nat.cast_mul]; linarith
    exact_mod_cast this
  refine ⟨rows, hlen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hget t ht, List.getD_eq_getElem _ _ (by omega)]
    rfl
  · intro t ht
    rw [hget t ht]
    rfl
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [hget t ht]
    exact (μ _).2
  · intro t ht
    have hdrop : (terms.drop t).sum = terms[t]'(by omega) + (terms.drop (t + 1)).sum := by
      rw [List.drop_eq_getElem_cons (by omega), List.sum_cons]
    have hnext : (rows.getD (t + 1) (0, 0, 0, 0, 0)).2.2.2.2 = (terms.drop (t + 1)).sum := by
      by_cases h : t + 1 < rows.length
      · rw [List.getD_eq_getElem _ _ h, hget _ h]
      · rw [List.getD_eq_default _ _ (by omega)]
        rw [List.drop_eq_nil_of_le (by omega)]
        rfl
    rw [hnext, hget t ht, hdrop]
    simp only [term, terms, List.getElem_ofFn, tm]
  · intro r hr r' hr'
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hr'
    rw [hget t ht, hget u hu]
    by_cases htu : t = u
    · subst htu
      exact Or.inl rfl
    by_cases hμ : μ ⟨t, by omega⟩ = μ ⟨u, by omega⟩
    · have hne : (⟨t, by omega⟩ : Task (toMultiprocessorScheduling i.1)) ≠ ⟨u, by omega⟩ :=
        fun h => htu (congrArg Fin.val h)
      have hS := start_ne hno hpp hsp hne hμ
      rcases lt_or_gt_of_ne hS with h | h
      · exact Or.inr (Or.inr (Or.inl (packed_add_le hμ h)))
      · exact Or.inr (Or.inr (Or.inr (packed_add_le hμ.symm h)))
    · exact Or.inr (Or.inl fun h => hμ (Fin.ext h))
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [hget t ht]
    refine ⟨le_trans ?_ hbudget, ?_⟩
    · exact (List.drop_sublist t terms).sum_le_sum (fun _ _ => Nat.zero_le _)
    · simp only
      unfold packed
      calc ∑ u ∈ before μ S ⟨t, by omega⟩, taskLength (toMultiprocessorScheduling i.1) u
          ≤ ∑ u, taskLength (toMultiprocessorScheduling i.1) u :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = i.1.1.sum := by
          simp only [taskLength, toMultiprocessorScheduling]
          exact Fin.sum_univ_fun_getElem i.1.1 id |>.trans (by simp)


private theorem checkRaw_eq {m : ℕ} {x w : List Bool} {ps : List ℕ} {sp : List (ℕ × ℕ)} {K : ℕ}
    {ws : List ℕ} {L : ℕ} {Xs : List ℕ} {rows : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hx : bitDecode (α := UniformMachinesWeightedCompletionInstance) x = some ((ps, sp, K), ws))
    (hwd : bitDecode (α := ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) w = some (L, Xs, rows)) :
    checkRaw m x w = ((ps.all fun p => decide (0 < p)) && decide (sp.length = m) &&
      (sp.all fun s => decide (0 < s.1) && decide (0 < s.2)) &&
      (decide (ws.length = ps.length) && (ws.zip ps).all fun _ => true) &&
      (ws.all fun p => decide (0 < p)) && decide (0 < K) && decide (0 < L) &&
      (decide (Xs.length = sp.length) && (Xs.zip sp).all fun p =>
        decide (p.1 * p.2.1 = p.2.2 * L)) &&
      (decide (ps.length = rows.length) && (ps.zip rows).all fun p => decide (p.1 = p.2.2.2.1)) &&
      (decide (ws.length = rows.length) && (ws.zip rows).all fun p => decide (p.1 = p.2.2.2.2.1)) &&
      (decide (rows.length = 0) ||
        (decide (rows.length = (rows.tail ++ [(0, 0, 0, 0, 0)]).length) &&
          (rows.zip (rows.tail ++ [(0, 0, 0, 0, 0)])).all fun p =>
            decide (p.1.1 < Xs.length) && decide (p.1.2.2.2.2 = term Xs p.1 + p.2.2.2.2.2))) &&
      (rows.all fun rv => rows.all fun rv' => decide (rv.2.2.2.2 = rv'.2.2.2.2) ||
        !decide (rv.1 = rv'.1) || !decide (rv'.2.1 < rv.2.1 + rv.2.2.1) ||
        !decide (rv.2.1 < rv'.2.1 + rv'.2.2.1)) &&
      (rows.all fun rv => !decide (K * L < rv.2.2.2.2))) := by
  obtain ⟨hJ, hWS⟩ := decode_pair_fields hx
  obtain ⟨hPS, hSK⟩ := decode_pair_fields hJ
  obtain ⟨hSP, hKd⟩ := decode_pair_fields hSK
  obtain ⟨hLd, hXR⟩ := decode_pair_fields hwd
  obtain ⟨hXd, hRd⟩ := decode_pair_fields hXR
  have hKv : decodeNat (afterFrame (afterFrame (firstFrame x))) = K := Option.some.inj hKd
  have hLv : decodeNat (firstFrame w) = L := Option.some.inj hLd
  have h0 : decodeNat [] = 0 := rfl
  have hsent : bitDecode (bitEncode ((0, 0, 0, 0, 0) : ℕ × ℕ × ℕ × ℕ × ℕ)) =
      some (0, 0, 0, 0, 0) := bitDecode_bitEncode _
  have happQ : ∀ rv rv' : ℕ × ℕ × ℕ × ℕ × ℕ, ∀ rr rr' : List Bool, bitDecode rr = some rv →
      bitDecode rr' = some rv' → apartRaw rr rr' = (decide (rv.2.2.2.2 = rv'.2.2.2.2) ||
        !decide (rv.1 = rv'.1) || !decide (rv'.2.1 < rv.2.1 + rv.2.2.1) ||
        !decide (rv.2.1 < rv'.2.1 + rv'.2.2.1)) := by
    rintro ⟨k, P, p', v, σ⟩ ⟨k', P', p'', v', σ'⟩ rr rr' hr hr'
    obtain ⟨h1, h2⟩ := decode_pair_fields hr
    obtain ⟨h3, h4⟩ := decode_pair_fields h2
    obtain ⟨h5, h6⟩ := decode_pair_fields h4
    obtain ⟨-, h8⟩ := decode_pair_fields h6
    obtain ⟨h1', h2'⟩ := decode_pair_fields hr'
    obtain ⟨h3', h4'⟩ := decode_pair_fields h2'
    obtain ⟨h5', h6'⟩ := decode_pair_fields h4'
    obtain ⟨-, h8'⟩ := decode_pair_fields h6'
    simp only [apartRaw, Option.some.inj h1, Option.some.inj h3, Option.some.inj h5,
      Option.some.inj h8, Option.some.inj h1', Option.some.inj h3', Option.some.inj h5',
      Option.some.inj h8', decode_encodeNat]
  unfold checkRaw
  rw [hx, hwd, allF_decode (Q := fun p => decide (0 < p)) hPS (fun b a hb => by
      rw [(Option.some.inj hb : decodeNat b = a), h0]),
    frameCountEq_decode hSP, decode_encodeNat,
    allF_decode (Q := fun s : ℕ × ℕ => decide (0 < s.1) && decide (0 < s.2)) hSP
      (fun b a hb => by
        obtain ⟨h1, h2⟩ := decode_pair_fields hb
        rw [(Option.some.inj h1 : decodeNat (firstFrame b) = a.1),
          (Option.some.inj h2 : decodeNat (afterFrame b) = a.2), h0]),
    all2_decode (Q := fun (_ : ℕ) (_ : ℕ) => true) hWS hPS (fun _ _ _ _ _ _ => rfl),
    allF_decode (Q := fun p => decide (0 < p)) hWS (fun b a hb => by
      rw [(Option.some.inj hb : decodeNat b = a), h0]),
    all2_decode (Q := fun (xv : ℕ) (s : ℕ × ℕ) => decide (xv * s.1 = s.2 * L)) hXd hSP
      (fun xr sr xv sv hxv hs => by
        obtain ⟨h1, h2⟩ := decode_pair_fields hs
        simp only [scaleRaw, decode_encodeNat, (Option.some.inj hxv : decodeNat xr = xv),
          (Option.some.inj h1 : decodeNat (firstFrame sr) = sv.1),
          (Option.some.inj h2 : decodeNat (afterFrame sr) = sv.2), hLv]),
    all2_decode (Q := fun (pv : ℕ) (rv : ℕ × ℕ × ℕ × ℕ × ℕ) => decide (pv = rv.2.2.1)) hPS hRd
      (fun pr rr pv ⟨k, P, p', v, σ⟩ hpv hr => by
        obtain ⟨-, h2⟩ := decode_pair_fields hr
        obtain ⟨-, h4⟩ := decode_pair_fields h2
        obtain ⟨h5, -⟩ := decode_pair_fields h4
        simp only [(Option.some.inj hpv : decodeNat pr = pv), Option.some.inj h5]),
    all2_decode (Q := fun (wv : ℕ) (rv : ℕ × ℕ × ℕ × ℕ × ℕ) => decide (wv = rv.2.2.2.1)) hWS hRd
      (fun wr rr wv ⟨k, P, p', v, σ⟩ hwv hr => by
        obtain ⟨-, h2⟩ := decode_pair_fields hr
        obtain ⟨-, h4⟩ := decode_pair_fields h2
        obtain ⟨-, h6⟩ := decode_pair_fields h4
        obtain ⟨h7, -⟩ := decode_pair_fields h6
        simp only [(Option.some.inj hwv : decodeNat wr = wv), Option.some.inj h7]),
    frameCountEq_decode hRd, all2_decode (Q := fun (rv rv' : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      decide (rv.1 < Xs.length) && decide (rv.2.2.2.2 = term Xs rv + rv'.2.2.2.2)) hRd
      (decode_shift hRd hsent) (fun rr rr' ⟨k, P, p', v, σ⟩ ⟨k', P', p'', v', σ'⟩ hr hr' => by
        obtain ⟨d1, d2⟩ := decode_pair_fields hr
        obtain ⟨d3, d4⟩ := decode_pair_fields d2
        obtain ⟨d5, d6⟩ := decode_pair_fields d4
        obtain ⟨d7, d8⟩ := decode_pair_fields d6
        obtain ⟨-, d2'⟩ := decode_pair_fields hr'
        obtain ⟨-, d4'⟩ := decode_pair_fields d2'
        obtain ⟨-, d6'⟩ := decode_pair_fields d4'
        obtain ⟨-, d8'⟩ := decode_pair_fields d6'
        have h1 : decodeNat (firstFrame rr) = k := Option.some.inj d1
        simp only [linkRaw, frameLt_decode hXd, h1]
        by_cases hk : k < Xs.length
        · have hfa := frameAt_decode hXd (j := firstFrame rr) (by rw [h1]; exact hk)
          have hfa' : decodeNat (frameAt (firstFrame rr) (firstFrame (afterFrame w))) = Xs[k] := by
            rw [(Option.some.inj hfa : decodeNat (frameAt (firstFrame rr) _) = _)]
            simp only [h1]
          simp only [hk, decide_true, Bool.true_and, decode_encodeNat, hfa', Option.some.inj d3,
            Option.some.inj d5, Option.some.inj d7, Option.some.inj d8, Option.some.inj d8', term,
            List.getD_eq_getElem _ _ hk]
        · simp [hk]),
    allF_decode (P := fun c r => allF apartRaw r c) (Q := fun rv => rows.all fun rv' =>
        decide (rv.2.2.2.2 = rv'.2.2.2.2) || !decide (rv.1 = rv'.1) ||
        !decide (rv'.2.1 < rv.2.1 + rv.2.2.1) || !decide (rv.2.1 < rv'.2.1 + rv'.2.2.1)) hRd
      (fun rr rv hr => allF_decode (P := apartRaw) (c := rr) hRd
        (fun rr' rv' hr' => happQ rv rv' rr rr' hr hr')),
    allF_decode (Q := fun rv : ℕ × ℕ × ℕ × ℕ × ℕ => !decide (K * L < rv.2.2.2.2)) hRd
      (fun rr ⟨k, P, p', v, σ⟩ hr => by
        obtain ⟨-, h2⟩ := decode_pair_fields hr
        obtain ⟨-, h4⟩ := decode_pair_fields h2
        obtain ⟨-, h6⟩ := decode_pair_fields h4
        obtain ⟨-, h8⟩ := decode_pair_fields h6
        simp only [decode_encodeNat, hKv, hLv, Option.some.inj h8])]
  simp only [Option.isSome_some, Bool.true_and, hKv, hLv, h0]


private theorem sound_of_checkRaw {m : ℕ} {x w : List Bool} (h : checkRaw m x w = true) :
    ∃ i : UniformMachinesWeightedCompletionInstance, bitDecode x = some i ∧ WellFormed m i ∧
      UniformMachinesWeightedCompletionFeasible i := by
  cases hdx : bitDecode (α := UniformMachinesWeightedCompletionInstance) x with
  | none => simp [checkRaw, hdx] at h
  | some i =>
  cases hdw : bitDecode (α := ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) w with
  | none => simp [checkRaw, hdw] at h
  | some c =>
  obtain ⟨⟨ps, sp, K⟩, ws⟩ := i
  obtain ⟨L, Xs, rows⟩ := c
  rw [checkRaw_eq hdx hdw] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hps, hm⟩, hsp⟩, hlw⟩, hws⟩, hK⟩, hL⟩, hscale⟩, hp⟩, hw⟩, hchain⟩, happ⟩,
    hbud⟩ := h
  simp only [List.all_eq_true, decide_eq_true_eq] at hps hsp hws
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, decide_eq_true_eq] at happ hbud
  have hwf : WellFormed m ((ps, sp, K), ws) := ⟨⟨hps, hm, fun s hs => by
    simpa using hsp s hs, hlw.1⟩, hws, hK⟩
  refine ⟨_, rfl, hwf, feasible_of_rows (L := L) (Xs := Xs) (rows := rows) hwf hL ?_ hp.1.symm ?_ ?_
    ?_ ?_ ?_ ?_⟩
  · intro j hj
    dsimp only at hj ⊢
    have h := List.all_eq_true.mp hscale.2 _
      (List.mem_iff_getElem.mpr ⟨j, by rw [List.length_zip]; omega, List.getElem_zip⟩)
    simp only [decide_eq_true_eq] at h
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h
  · intro t ht
    dsimp only
    have h := List.all_eq_true.mp hp.2 _
      (List.mem_iff_getElem.mpr ⟨t, by rw [List.length_zip]; omega, List.getElem_zip⟩)
    simp only [decide_eq_true_eq] at h
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h.symm
  · intro t ht
    dsimp only
    have h := List.all_eq_true.mp hw.2 _
      (List.mem_iff_getElem.mpr ⟨t, by rw [List.length_zip]; omega, List.getElem_zip⟩)
    simp only [decide_eq_true_eq] at h
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h.symm
  · intro r hr
    rcases hchain with h0' | ⟨hl, hall⟩
    · simp [List.length_eq_zero_iff.mp h0'] at hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hr
      have h := List.all_eq_true.mp hall _
        (List.mem_iff_getElem.mpr ⟨t, by rw [List.length_zip]; omega, List.getElem_zip⟩)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only
      exact hscale.1 ▸ h.1
  · intro t ht
    rcases hchain with h0' | ⟨hl, hall⟩
    · rw [h0'] at ht
      exact absurd ht (Nat.not_lt_zero _)
    · have h := List.all_eq_true.mp hall _
        (List.mem_iff_getElem.mpr ⟨t, by rw [List.length_zip]; omega, List.getElem_zip⟩)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.2, shift_getElem ht]
  · intro r hr r' hr'
    rcases happ r hr r' hr' with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · cases rows with
    | nil => simp
    | cons r rs => simpa using hbud r (List.mem_cons_self ..)


/-! ### The length of the certificate -/

private theorem cert_length {x : List Bool} {ps : List ℕ} {sp : List (ℕ × ℕ)} {K : ℕ} {ws : List ℕ}
    (hx : bitDecode (α := UniformMachinesWeightedCompletionInstance) x = some ((ps, sp, K), ws))
    {rows : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (hlen : rows.length = ps.length)
    (hp : ∀ t (ht : t < rows.length), (rows[t]).2.2.1 = ps.getD t 0)
    (hw : ∀ t (ht : t < rows.length), (rows[t]).2.2.2.1 = ws.getD t 0)
    (hwl : ws.length = ps.length) (hk : ∀ r ∈ rows, r.1 < sp.length)
    (hsz : ∀ r ∈ rows, r.2.2.2.2 ≤ K * (sp.map Prod.fst).prod ∧ r.2.1 ≤ ps.sum) :
    (bitEncode (((sp.map Prod.fst).prod, sp.map fun s => s.2 * ((sp.map Prod.fst).prod / s.1),
      rows) : ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ))).length ≤
      (Polynomial.C 100 * (Polynomial.X + 1) ^ 3).eval x.length := by
  set B := x.length + 1 with hB
  set L := (sp.map Prod.fst).prod with hL
  -- the raw fields and their lengths
  obtain ⟨hJ, hWS⟩ := decode_pair_fields hx
  obtain ⟨hPS, hSK⟩ := decode_pair_fields hJ
  obtain ⟨hSP, hKd⟩ := decode_pair_fields hSK
  have l1 := length_frames x
  have l2 := length_frames (firstFrame x)
  have l3 := length_frames (afterFrame (firstFrame x))
  have size_le_of_decode {b : List Bool} {a : ℕ} (h : bitDecode (α := ℕ) b = some a) :
      a.size ≤ b.length + 1 :=
    (Option.some.inj h : decodeNat b = a) ▸ MinimumEquivalentDigraph.size_decodeNat_le b
  -- every input number has at most `B` bits
  have hpsz : ∀ p ∈ ps, p < 2 ^ B := by
    intro p hpm
    have hs := sum_le_of_decode (fun a : ℕ => a.size - 1)
      (fun b a hb => by have := size_le_of_decode hb; omega) hPS
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ => a.size - 1) hpm)
    exact Nat.size_le.mp (by omega)
  have hspsz : ∀ s ∈ sp, s.1 < 2 ^ B ∧ s.2 < 2 ^ B := by
    intro s hsm
    have h1 := sum_le_of_decode (fun s : ℕ × ℕ => s.1.size - 1) (fun b s hb => by
      have := size_le_of_decode (decode_pair_fields (a := s.1) (b := s.2) hb).1
      have := length_frames b
      omega) hSP
    have h2 := sum_le_of_decode (fun s : ℕ × ℕ => s.2.size - 1) (fun b s hb => by
      have := size_le_of_decode (decode_pair_fields (a := s.1) (b := s.2) hb).2
      have := length_frames b
      omega) hSP
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun s : ℕ × ℕ => s.1.size - 1) hsm)
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun s : ℕ × ℕ => s.2.size - 1) hsm)
    exact ⟨Nat.size_le.mp (by omega), Nat.size_le.mp (by omega)⟩
  have hwsz : ∀ v ∈ ws, v < 2 ^ B := by
    intro v hvm
    have hs := sum_le_of_decode (fun a : ℕ => a.size - 1)
      (fun b a hb => by have := size_le_of_decode hb; omega) hWS
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ => a.size - 1) hvm)
    exact Nat.size_le.mp (by omega)
  have hKsz : K < 2 ^ B := by
    have := size_le_of_decode hKd
    exact Nat.size_le.mp (by omega)
  have hpsl : ps.length ≤ B := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hPS
    omega
  have hspl : sp.length ≤ B := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hSP
    omega
  have hB1 : 1 ≤ B := by omega
  -- every certificate number has at most `S` bits
  set S := B * B + 2 * B with hS
  have hLle : L ≤ 2 ^ (B * B) := by
    have h1 : L ≤ (2 ^ B) ^ (sp.map Prod.fst).length :=
      List.prod_le_pow_length _ _ fun a ha => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
        exact (hspsz s hs).1.le
    rw [List.length_map] at h1
    calc L ≤ (2 ^ B) ^ sp.length := h1
      _ ≤ (2 ^ B) ^ B := Nat.pow_le_pow_right (Nat.one_le_two_pow) hspl
      _ = 2 ^ (B * B) := by rw [← pow_mul]
  have hpow : ∀ a b : ℕ, a < 2 ^ B → b ≤ 2 ^ (B * B) → a * b < 2 ^ S := by
    intro a b ha hb
    calc a * b < 2 ^ B * (2 ^ (B * B) + 1) := by
          rcases Nat.eq_zero_or_pos a with rfl | ha0
          · simp
          · exact Nat.mul_lt_mul_of_lt_of_le ha (by omega) (by positivity)
      _ ≤ 2 ^ B * (2 ^ (B * B) * 2) := by
          apply Nat.mul_le_mul_left
          have := Nat.one_le_two_pow (n := B * B)
          omega
      _ = 2 ^ (B * B + B + 1) := by rw [pow_add, pow_add, pow_one]; ring
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLsz : L.size ≤ S := Nat.size_le.mpr (by
    have := hpow 1 L (Nat.one_lt_two_pow (by omega)) hLle
    simpa using this)
  have hXsz : ∀ a ∈ sp.map (fun s => s.2 * (L / s.1)), a.size ≤ S := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact Nat.size_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
      (hpow _ _ (hspsz s hs).2 hLle))
  have hBS : 2 ^ B ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hrow : ∀ r ∈ rows, (bitEncode r).length ≤ 9 * S + 4 := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hr
    have hkt : (rows[t]).1.size ≤ S := Nat.size_le.mpr (by
      have := hk _ hr
      have := Nat.lt_two_pow_self (n := B)
      calc (rows[t]).1 < B := by omega
        _ < 2 ^ B := this
        _ ≤ 2 ^ S := hBS)
    have hPt : (rows[t]).2.1.size ≤ S := Nat.size_le.mpr (by
      have h1 := (hsz _ hr).2
      have h2 : ps.sum ≤ ps.length • 2 ^ B :=
        List.sum_le_length_nsmul _ _ fun a ha => (hpsz a ha).le
      rw [smul_eq_mul] at h2
      have h3 : ps.length * 2 ^ B < 2 ^ B * 2 ^ B := Nat.mul_lt_mul_of_lt_of_le
        (lt_of_le_of_lt hpsl Nat.lt_two_pow_self) le_rfl (by positivity)
      calc (rows[t]).2.1 ≤ ps.sum := h1
        _ < 2 ^ B * 2 ^ B := lt_of_le_of_lt h2 h3
        _ = 2 ^ (B + B) := (pow_add 2 B B).symm
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    have hpt : (rows[t]).2.2.1.size ≤ S := Nat.size_le.mpr (by
      rw [hp t ht, List.getD_eq_getElem _ _ (by omega)]
      exact lt_of_lt_of_le (hpsz _ (List.getElem_mem _)) hBS)
    have hwt : (rows[t]).2.2.2.1.size ≤ S := Nat.size_le.mpr (by
      rw [hw t ht, List.getD_eq_getElem _ _ (by omega)]
      exact lt_of_lt_of_le (hwsz _ (List.getElem_mem _)) hBS)
    have hσt : (rows[t]).2.2.2.2.size ≤ S := Nat.size_le.mpr
      (lt_of_le_of_lt (hsz _ hr).1 (hpow _ _ hKsz hLle))
    have he : (bitEncode rows[t]).length = 2 * (rows[t]).1.size + 1 +
        (2 * (rows[t]).2.1.size + 1 + (2 * (rows[t]).2.2.1.size + 1 +
          (2 * (rows[t]).2.2.2.1.size + 1 + (rows[t]).2.2.2.2.size))) := by
      change (delimit (bitEncode (rows[t]).1) ++ (delimit (bitEncode (rows[t]).2.1) ++
        (delimit (bitEncode (rows[t]).2.2.1) ++ (delimit (bitEncode (rows[t]).2.2.2.1) ++
          bitEncode (rows[t]).2.2.2.2)))).length = _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_nat,
        BinaryNatEncoding.length_encodeNat]
    rw [he]
    omega
  have hXl := list_nat_encode_length_le _ S hXsz
  have hRl := MaximumLeafSpanningTree.length_encode_list_le rows hrow
  have htot : (bitEncode ((L, sp.map fun s => s.2 * (L / s.1), rows) :
      ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ))).length =
      2 * L.size + 1 + (2 * (bitEncode (sp.map fun s => s.2 * (L / s.1))).length + 1 +
        (bitEncode rows).length) := by
    change (delimit (bitEncode L) ++ (delimit (bitEncode (sp.map fun s => s.2 * (L / s.1))) ++
      bitEncode rows)).length = _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_nat,
      BinaryNatEncoding.length_encodeNat]
  rw [htot]
  rw [List.length_map] at hXl
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have hS3 : S ≤ 3 * (B * B) := by nlinarith
  have hxB : (x.length : ℕ) + 1 = B := rfl
  rw [hxB]
  have e1 : sp.length * (2 * S + 1) ≤ B * (6 * (B * B) + 1) :=
    Nat.mul_le_mul hspl (by omega)
  have e2 : rows.length * (2 * (9 * S + 4) + 1) ≤ B * (54 * (B * B) + 9) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith


/-- **UNIFORM PARALLEL MACHINE SCHEDULING, total weighted completion time, belongs to NP for every
number of machines.** Fix a number $m$ of machines. An instance lists the processing times
$p_1, \dots, p_n$ of $n$ jobs, $m$ speeds $s_k = a_k / b_k$ given as pairs $(a_k, b_k)$ of natural
numbers, a budget $K$ and weights $w_1, \dots, w_n$. It is well formed when every $p_i$, $a_k$,
$b_k$ and $w_i$ is positive, exactly $m$ speeds and one weight per job are listed, and $K$ is
positive. It is feasible when each job $i$ can be given a machine $\mu(i)$ and a rational start
time $S_i \ge 0$ such that two different jobs on the same machine occupy disjoint intervals
$[S_i, C_i)$, where $C_i = S_i + p_i / s_{\mu(i)}$ is the completion time of job $i$, and such that
$\sum_i w_i C_i \le K$. The decision problem accepts a bit string exactly when it decodes, under
the canonical bit-string encoding, to a well-formed feasible instance. It belongs to the class NP:
there are a polynomial $q$ and a polynomial-time check of pairs of bit strings such that a bit
string $x$ is accepted exactly when some certificate $y$ with $|y| \le q(|x|)$ passes the check
together with $x$.

The problem statement fixes $m \ge 2$, as in the notation $Qm \| \sum w_i C_i$; this theorem holds
for every $m$. For $m = 0$ no job can be given a machine, so only instances without jobs are
accepted; for $m = 1$ all jobs run on one machine.

Source: derived here. -/
public theorem uniformMachinesWeightedCompletion_mem_NP_of_any (m : ℕ) :
    uniformMachinesWeightedCompletionDec m ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, fun q => checkRaw m q.1 q.2,
    isPolyTime_checkRaw m, fun x => ⟨fun hx => ?_, fun ⟨w, _, hw⟩ => ?_⟩⟩
  · cases hdx : bitDecode (α := UniformMachinesWeightedCompletionInstance) x with
    | none => simp [uniformMachinesWeightedCompletionDec, hdx] at hx
    | some i =>
    obtain ⟨⟨ps, sp, K⟩, ws⟩ := i
    simp only [uniformMachinesWeightedCompletionDec, hdx, decide_eq_true_eq] at hx
    obtain ⟨hwf, hf⟩ := hx
    obtain ⟨rows, hlen, hp, hw, hk, hchain, hdisj, hsz⟩ := exists_rows hwf hf
    obtain ⟨⟨hpp, hml, hsp, hwl⟩, hwp, hK⟩ := hwf
    refine ⟨_, cert_length hdx hlen hp hw hwl hk hsz, ?_⟩
    beta_reduce
    rw [checkRaw_eq hdx (bitDecode_bitEncode _)]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.length_map]
    have hX := scale_mul sp
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, hml⟩, ?_⟩, ⟨hwl, ?_⟩⟩, ?_⟩, hK⟩, ?_⟩, ⟨trivial, ?_⟩⟩,
      ⟨hlen.symm, ?_⟩⟩, ⟨by rw [hwl, hlen], ?_⟩⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa using hpp
    · simpa using hsp
    · simp
    · simpa using hwp
    · exact List.prod_pos fun a ha => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
        exact (hsp s hs).1
    · refine List.all_eq_true.mpr fun q hq => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      obtain ⟨h1, h2⟩ := Nat.lt_min.mp (List.length_zip ▸ hj)
      rw [List.getElem_zip]
      have h := hX j h2
      rw [List.getD_eq_getElem _ _ h1] at h
      simpa using h
    · refine List.all_eq_true.mpr fun q hq => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hq
      obtain ⟨h1, h2⟩ := Nat.lt_min.mp (List.length_zip ▸ ht)
      rw [List.getElem_zip]
      dsimp only
      rw [hp t h2, List.getD_eq_getElem _ _ h1]
      simp
    · refine List.all_eq_true.mpr fun q hq => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hq
      obtain ⟨h1, h2⟩ := Nat.lt_min.mp (List.length_zip ▸ ht)
      rw [List.getElem_zip]
      dsimp only
      rw [hw t h2, List.getD_eq_getElem _ _ h1]
      simp
    · rcases Nat.eq_zero_or_pos rows.length with h0 | hpos
      · exact Or.inl h0
      · refine Or.inr ⟨by cases rows <;> simp_all, List.all_eq_true.mpr fun q hq => ?_⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hq
        obtain ⟨h1, -⟩ := Nat.lt_min.mp (List.length_zip ▸ ht)
        rw [List.getElem_zip]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hk _ (List.getElem_mem h1), ?_⟩
        rw [hchain t h1, shift_getElem h1]
    · simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        not_lt, decide_eq_true_eq]
      intro r hr r' hr'
      rcases hdisj r hr r' hr' with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      exact fun r hr => (hsz r hr).1
  · obtain ⟨i, hi, hwf, hf⟩ := sound_of_checkRaw hw
    simp [uniformMachinesWeightedCompletionDec, hi, hwf, hf]

-- `uniformMachinesWeightedCompletion_mem_NP_of_any` holds without the bound `2 ≤ m`.
set_option linter.unusedVariables false in
/-- **UNIFORM PARALLEL MACHINE SCHEDULING, total weighted completion time (`Qm||Σw_iC_i`), belongs
to NP for every fixed number `m ≥ 2` of machines.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
@[nolint unusedArguments]
public theorem uniformMachinesWeightedCompletion_mem_NP (m : ℕ) (hm : 2 ≤ m) :
    uniformMachinesWeightedCompletionDec m ∈ Cslib.Complexity.NP :=
  uniformMachinesWeightedCompletion_mem_NP_of_any m

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedCompletion
