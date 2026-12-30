/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobsDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to job shop with a fixed number of jobs and weighted late jobs

The reduction uses PARTITION. Two jobs each have a gap in every stage of their routes.
An operation of the third job fits in either gap by adding idle time equal to the item size.
The two due dates bound the total idle time available on the respective routes.
Extra jobs have weight zero and run on a separate machine.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs

open JobShopFixedJobsWeightedTardiness (JobShopFixedJobsWeightedTardinessInstance dueDate weight
  IsSchedule)
open scoped BigOperators

private def portion (as : List ℕ) (side : ℕ → Bool) (v : Bool) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if side j = v then as.getD j 0 else 0

private theorem portion_succ (as : List ℕ) (side : ℕ → Bool) (v : Bool) (n : ℕ) :
    portion as side v (n + 1) =
      portion as side v n + (if side n = v then as.getD n 0 else 0) :=
  Finset.sum_range_succ _ _

private theorem portion_cons (a : ℕ) (as : List ℕ) (side : ℕ → Bool) (v : Bool) (n : ℕ) :
    portion (a :: as) side v (n + 1) =
      (if side 0 = v then a else 0) + portion as (fun j => side (j + 1)) v n := by
  simp [portion, Finset.sum_range_succ', Nat.add_comm]

private theorem portion_split (as : List ℕ) (side : ℕ → Bool) :
    portion as side false as.length + portion as side true as.length = as.sum := by
  induction as generalizing side with
  | nil => simp [portion]
  | cons a as ih =>
    simp only [List.length_cons, List.sum_cons, portion_cons]
    have h := ih (fun j => side (j + 1))
    cases he : side 0 <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]
      <;> omega

private theorem portion_sublist (as : List ℕ) (side : ℕ → Bool) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = portion as side false as.length := by
  induction as generalizing side with
  | nil => exact ⟨[], .slnil, by simp [portion]⟩
  | cons a as ih =>
    obtain ⟨s, hs, he⟩ := ih (fun j => side (j + 1))
    cases h : side 0
    · exact ⟨a :: s, hs.cons_cons a, by simp [portion_cons, h, he]⟩
    · exact ⟨s, hs.cons a, by simp [portion_cons, h, he]⟩

private theorem sublist_portion {s as : List ℕ} (h : s.Sublist as) :
    ∃ side : ℕ → Bool, portion as side false as.length = s.sum := by
  induction h with
  | slnil => exact ⟨fun _ => false, by simp [portion]⟩
  | cons a _ ih =>
    obtain ⟨side, hs⟩ := ih
    exact ⟨fun j => match j with | 0 => true | j + 1 => side j, by simp [portion_cons, hs]⟩
  | cons_cons a _ ih =>
    obtain ⟨side, hs⟩ := ih
    exact ⟨fun j => match j with | 0 => false | j + 1 => side j, by simp [portion_cons, hs]⟩

private theorem portion_monotone (as : List ℕ) (side : ℕ → Bool) (v : Bool) :
    Monotone (portion as side v) :=
  monotone_nat_of_le_succ fun n => by rw [portion_succ]; omega

private abbrev Op := ℕ × ℕ

private def carrier (u : ℕ) (v : Bool) : List Op :=
  if v then [(u, 1), (4 * u, 3), (8 * u, 1), (15 * u, 3)]
  else [(8 * u, 1), (4 * u, 2), (u, 1), (15 * u, 2)]

private def itemBlock (u a : ℕ) : List Op := [(4 * u + a, 1), (5 * u, 4)]

private def endOp (j : ℕ) : Op := (1, j + 5)

private def runRow (as : List ℕ) (f : ℕ → List Op) (j : ℕ) : List Op :=
  as.flatMap f ++ [endOp j]

private theorem runRow_length (as : List ℕ) (f : ℕ → List Op) (j d : ℕ)
    (h : ∀ a, (f a).length = d) : (runRow as f j).length = d * as.length + 1 := by
  induction as with
  | nil => simp [runRow]
  | cons a as ih =>
    rw [runRow, List.flatMap_cons, List.append_assoc]
    change (f a ++ runRow as f j).length = d * (as.length + 1) + 1
    rw [List.length_append, h, ih, Nat.mul_add]
    omega

private theorem runRow_get (as : List ℕ) (f : ℕ → List Op) (j d : ℕ)
    (h : ∀ a, (f a).length = d) {i r : ℕ} (hi : i < as.length) (hr : r < d) :
    (runRow as f j).getD (d * i + r) (0, 0) =
      (f (as.getD i 0)).getD r (0, 0) := by
  induction as generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [runRow, List.flatMap_cons, List.append_assoc, Nat.mul_zero, Nat.zero_add,
        List.getD_cons_zero]
      exact List.getD_append _ _ _ _ (by simpa [h] using hr)
    | succ i =>
      simp only [runRow, List.flatMap_cons, List.append_assoc, List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by rw [h, Nat.mul_succ]; omega), h, Nat.mul_succ]
      simpa only [runRow, show d * i + d + r - d = d * i + r by omega] using
        ih (Nat.lt_of_succ_lt_succ hi)

private theorem runRow_end (as : List ℕ) (f : ℕ → List Op) (j d : ℕ)
    (h : ∀ a, (f a).length = d) : (runRow as f j).getD (d * as.length) (0, 0) = endOp j := by
  have hlen : (as.flatMap f).length = d * as.length := by
    have hh := runRow_length as f j d h
    simp only [runRow, List.length_append, List.length_singleton] at hh
    omega
  rw [runRow, List.getD_append_right _ _ _ _ hlen.le, hlen, Nat.sub_self]
  rfl

private def carrierId (v : Bool) : ℕ := v.toNat

private def carrierRow (as : List ℕ) (u : ℕ) (v : Bool) : List Op :=
  runRow as (fun _ => carrier u v) (carrierId v)

private def selectorRow (as : List ℕ) (u : ℕ) : List Op := runRow as (itemBlock u) 2

private theorem carrierRow_length (as : List ℕ) (u : ℕ) (v : Bool) :
    (carrierRow as u v).length = 4 * as.length + 1 :=
  runRow_length _ _ _ _ (fun _ => by cases v <;> rfl)

private theorem selectorRow_length (as : List ℕ) (u : ℕ) :
    (selectorRow as u).length = 2 * as.length + 1 :=
  runRow_length _ _ _ _ (fun _ => rfl)

private theorem carrierRow_get (as : List ℕ) (u : ℕ) (v : Bool) {i r : ℕ}
    (hi : i < as.length) (hr : r < 4) :
    (carrierRow as u v).getD (4 * i + r) (0, 0) = (carrier u v).getD r (0, 0) :=
  runRow_get _ _ _ _ (fun _ => by cases v <;> rfl) hi hr

private theorem carrierRow_end (as : List ℕ) (u : ℕ) (v : Bool) :
    (carrierRow as u v).getD (4 * as.length) (0, 0) = endOp (carrierId v) :=
  runRow_end _ _ _ _ (fun _ => by cases v <;> rfl)

private theorem selectorRow_get (as : List ℕ) (u : ℕ) {i r : ℕ}
    (hi : i < as.length) (hr : r < 2) :
    (selectorRow as u).getD (2 * i + r) (0, 0) =
      (itemBlock u (as.getD i 0)).getD r (0, 0) :=
  runRow_get as (itemBlock u) 2 2 (fun _ => rfl) hi hr

private theorem selectorRow_end (as : List ℕ) (u : ℕ) :
    (selectorRow as u).getD (2 * as.length) (0, 0) = endOp 2 :=
  runRow_end _ _ _ _ (fun _ => rfl)

private def phase (u : ℕ) (v : Bool) (r : ℕ) : ℕ :=
  (if v then [14 * u, 15 * u, 19 * u, 27 * u]
    else [0, 8 * u, 12 * u, 13 * u]).getD r 0

private def base (u : ℕ) (v : Bool) (l : ℕ) := l / 4 * (28 * u) + phase u v (l % 4)

private theorem base_at (u : ℕ) (v : Bool) (i : ℕ) {r : ℕ} (hr : r < 4) :
    base u v (4 * i + r) = i * (28 * u) + phase u v r := by
  have hd : (4 * i + r) / 4 = i := by omega
  have hm : (4 * i + r) % 4 = r := by omega
  simp [base, hd, hm]
private theorem base_zero (u : ℕ) (v : Bool) (i : ℕ) :
    base u v (4 * i) = i * (28 * u) + phase u v 0 := base_at u v i (by decide : 0 < 4)

private theorem base_step (as : List ℕ) (u : ℕ) (v : Bool) {l : ℕ}
    (hl : l < 4 * as.length) : base u v (l + 1) = base u v l +
      ((carrierRow as u v).getD l (0, 0)).1 := by
  let i := l / 4
  let r := l % 4
  have he : l = 4 * i + r := by dsimp [i, r]; omega
  have hi : i < as.length := by dsimp [i]; omega
  have hr : r < 4 := by dsimp [r]; omega
  rw [he, base_at u v i hr, carrierRow_get as u v hi hr]
  interval_cases r
  · rw [base_at u v i (r := 1) (by decide)]
    cases v <;> simp [phase, carrier]; omega
  · rw [base_at u v i (r := 2) (by decide)]
    cases v <;> simp [phase, carrier] <;> omega
  · rw [base_at u v i (r := 3) (by decide)]
    cases v <;> simp [phase, carrier] <;> omega
  · rw [show 4 * i + 3 + 1 = 4 * (i + 1) + 0 by omega, base_at u v _ (by decide)]
    cases v <;> simp [phase, carrier, Nat.succ_mul] <;> omega

private theorem monotone_prefix {f : ℕ → ℕ} {n : ℕ}
    (h : ∀ l < n, f l ≤ f (l + 1)) {a z : ℕ} (haz : a ≤ z) (hz : z ≤ n) :
    f a ≤ f z := by
  induction z with
  | zero => simp [show a = 0 by omega]
  | succ z ih =>
    by_cases ha : a ≤ z
    · exact (ih ha (by omega)).trans (h z (by omega))
    · simp [show a = z + 1 by omega]

private def leftEdge (u : ℕ) (s : Bool → ℕ → ℕ) (v : Bool) (i : ℕ) :=
  i * (28 * u) + (if v then 15 * u else 8 * u) + s v (4 * i)

private def rightEdge (u : ℕ) (s : Bool → ℕ → ℕ) (v : Bool) (i : ℕ) :=
  i * (28 * u) + (if v then 19 * u else 12 * u) + s v (4 * i + 2)

private def barStart (u : ℕ) (s : Bool → ℕ → ℕ) (v : Bool) (i : ℕ) (second : Bool) :=
  base u v (4 * i + if second then 2 else 0) + s v (4 * i + if second then 2 else 0)

private def barEnd (u : ℕ) (s : Bool → ℕ → ℕ) (v : Bool) (i : ℕ) (second : Bool) :=
  barStart u s v i second + if v = second then 8 * u else u

private theorem stage_of_item {u b n t a : ℕ} (hub : b < u) (ht : t + (4 * u + a) ≤
    n * (28 * u) + b) (s : Bool → ℕ → ℕ) (hs : ∀ v l, s v l ≤ b)
    (hbar : ∀ v i, i < n → ∀ q, t + (4 * u + a) ≤ barStart u s v i q ∨
      barEnd u s v i q ≤ t) :
    t / (28 * u) < n ∧ ∃ v,
      leftEdge u s v (t / (28 * u)) ≤ t ∧ t + (4 * u + a) ≤
        rightEdge u s v (t / (28 * u)) := by
  let i := t / (28 * u)
  change i < n ∧ ∃ v, leftEdge u s v i ≤ t ∧ t + (4 * u + a) ≤ rightEdge u s v i
  have hp : 0 < 28 * u := by omega
  have hlo : i * (28 * u) ≤ t := Nat.div_mul_le_self t _
  have hhi : t < (i + 1) * (28 * u) := by
    have hm := Nat.mod_lt t hp
    have he := Nat.mod_add_div t (28 * u)
    rw [Nat.mul_comm (28 * u), ← show i = t / (28 * u) from rfl] at he
    rw [Nat.add_mul]
    omega
  have hi : i < n := by
    by_contra! h
    have := Nat.mul_le_mul_right (28 * u) h
    omega
  have ha₀ := hbar false i hi false
  have ha₂ := hbar false i hi true
  have hb₀ := hbar true i hi false
  have hb₂ := hbar true i hi true
  have hsa₀ := hs false (4 * i)
  have hsa₂ := hs false (4 * i + 2)
  have hsb₀ := hs true (4 * i)
  have hsb₂ := hs true (4 * i + 2)
  have start₀ (v : Bool) : barStart u s v i false = i * (28 * u) +
      phase u v 0 + s v (4 * i) := by simp [barStart, base_zero]
  have start₂ (v : Bool) : barStart u s v i true = i * (28 * u) +
      phase u v 2 + s v (4 * i + 2) := by simp [barStart, base_at _ _ _ (by decide : 2 < 4)]
  simp only [barEnd, start₀, start₂] at ha₀ ha₂ hb₀ hb₂
  dsimp [phase] at ha₀ ha₂ hb₀ hb₂
  simp only [List.getD_cons_succ, List.getD_cons_zero] at ha₀ ha₂ hb₀ hb₂
  refine ⟨hi, ?_⟩
  rcases ha₂ with h | h
  · refine ⟨false, ?_, ?_⟩ <;> simp [leftEdge, rightEdge] <;> omega
  rcases hb₂ with h' | h'
  · refine ⟨true, ?_, ?_⟩ <;> simp [leftEdge, rightEdge] <;> omega
  exfalso
  by_cases hn : i + 1 < n
  · have hn' := hbar false (i + 1) hn false
    have hnext := hs false (4 * (i + 1))
    simp [barStart, barEnd, base_zero, phase, Nat.add_mul] at hn'
    rw [Nat.add_mul] at hhi
    omega
  · have he : n = i + 1 := by omega
    rw [he, Nat.add_mul] at ht
    omega

private theorem strict_index_eq {f : ℕ → ℕ} {n : ℕ}
    (hb : ∀ j < n, f j < n) (hi : ∀ j, j + 1 < n → f j < f (j + 1))
    {j : ℕ} (hj : j < n) : f j = j := by
  have hlo (j : ℕ) (hj : j < n) : j ≤ f j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := hi j hj
      have := ih (by omega)
      omega
  have hsum (d j : ℕ) (hj : j + d < n) : f j + d ≤ f (j + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have := hi (j + d) (by omega)
      have := ih (by omega)
      have he : j + (d + 1) = j + d + 1 := by omega
      rw [he]
      omega
  have := hsum (n - 1 - j) j (by omega)
  have := hb (j + (n - 1 - j)) (by omega)
  have := hlo j hj
  omega

private theorem partition_of_times {as : List ℕ} {u b : ℕ} (hub : b < u)
    (hsum : as.sum = 2 * b) (s : Bool → ℕ → ℕ) (t : ℕ → ℕ)
    (hs : ∀ v l, s v l ≤ b)
    (hm : ∀ v l, l < 4 * as.length → s v l ≤ s v (l + 1))
    (ht : ∀ j < as.length, t j + (4 * u + as.getD j 0) ≤ as.length * (28 * u) + b)
    (hspace : ∀ j, j + 1 < as.length → t j + 9 * u ≤ t (j + 1))
    (hbar : ∀ j < as.length, ∀ v i, i < as.length → ∀ q,
      t j + (4 * u + as.getD j 0) ≤ barStart u s v i q ∨ barEnd u s v i q ≤ t j) :
    ∃ r : List ℕ, r.Sublist as ∧ r.sum = b := by
  let index (j : ℕ) := t j / (28 * u)
  have hstage (j : ℕ) (hj : j < as.length) :=
    stage_of_item hub (ht j hj) s hs (hbar j hj)
  have hstep (j : ℕ) (hj : j + 1 < as.length) : index j < index (j + 1) := by
    have hsep := hspace j hj
    have hle : index j ≤ index (j + 1) := Nat.div_le_div_right (by omega)
    by_contra! h
    have he : index j = index (j + 1) := by omega
    obtain ⟨_, v, hl, hr⟩ := hstage j (by omega)
    obtain ⟨_, w, hl', hr'⟩ := hstage (j + 1) hj
    change leftEdge u s v (index j) ≤ t j at hl
    change t (j + 1) + _ ≤ rightEdge u s w (index (j + 1)) at hr'
    rw [← he] at hr'
    have hb := hs w (4 * index j + 2)
    cases v <;> cases w <;> simp [leftEdge, rightEdge] at hl hr' <;> omega
  have he (j : ℕ) (hj : j < as.length) : index j = j :=
    strict_index_eq (fun l hl => (hstage l hl).1) hstep hj
  have hp (j : ℕ) (hj : j < as.length) :
      ∃ v, s v (4 * j) + as.getD j 0 ≤ s v (4 * j + 2) := by
    obtain ⟨_, v, hl, hr⟩ := hstage j hj
    change leftEdge u s v (index j) ≤ t j at hl
    change t j + _ ≤ rightEdge u s v (index j) at hr
    rw [he j hj] at hl hr
    exact ⟨v, by cases v <;> dsimp [leftEdge, rightEdge] at hl hr <;> omega⟩
  let side (j : ℕ) := if s false (4 * j) + as.getD j 0 ≤ s false (4 * j + 2)
    then false else true
  have hside (j : ℕ) (hj : j < as.length) :
      s (side j) (4 * j) + as.getD j 0 ≤ s (side j) (4 * j + 2) := by
    obtain ⟨v, hv⟩ := hp j hj
    cases v
    · simpa only [side, ite_eq_left hv] using hv
    · by_cases h : s false (4 * j) + as.getD j 0 ≤ s false (4 * j + 2)
      · simpa only [side, ite_eq_left h] using h
      · simpa only [side, ite_eq_right h] using hv
  have hbudget (v : Bool) (j : ℕ) (hj : j ≤ as.length) :
      portion as side v j ≤ s v (4 * j) := by
    induction j with
    | zero => simp [portion]
    | succ j ih =>
      rw [portion_succ]
      have hi := ih (by omega)
      have h₂ := monotone_prefix (hm v) (a := 4 * j + 2) (z := 4 * (j + 1))
        (by omega) (by omega)
      have h₀ := monotone_prefix (hm v) (a := 4 * j) (z := 4 * (j + 1))
        (by omega) (by omega)
      split
      · rename_i h
        have hw := hside j (by omega)
        rw [h] at hw
        omega
      · omega
  obtain ⟨r, hr, he⟩ := portion_sublist as side
  have hf := (hbudget false as.length le_rfl).trans (hs false (4 * as.length))
  have hg := (hbudget true as.length le_rfl).trans (hs true (4 * as.length))
  have htotal := portion_split as side
  exact ⟨r, hr, by omega⟩

private def shop (k : ℕ) (as : List ℕ) (b : ℕ) :
    JobShopFixedJobsWeightedTardinessInstance :=
  let u := b + 1
  let d := as.length * (28 * u) + b + 1
  ((8, [carrierRow as u false, carrierRow as u true, selectorRow as u] ++
      List.replicate (k - 3) [(1, 8)], 0),
    [(0, d, 1), (14 * u, d + 14 * u, 1), (0, d, 1)] ++
      List.replicate (k - 3) (0, 0, 0), [])

private def row (i : JobShopFixedJobsWeightedTardinessInstance) (j : ℕ) : List Op :=
  i.1.2.1.getD j []

private def op (i : JobShopFixedJobsWeightedTardinessInstance) (j l : ℕ) : Op :=
  (row i j).getD l (0, 0)

private def dataAt (i : JobShopFixedJobsWeightedTardinessInstance) (j : ℕ) : ℕ × ℕ × ℕ :=
  i.2.1.getD j (0, 0, 0)

private def Valid (i : JobShopFixedJobsWeightedTardinessInstance) (j l : ℕ) : Prop :=
  j < i.1.2.1.length ∧ l < (row i j).length

private def Separate (t p t' p' : ℕ) : Prop :=
  t + p ≤ t' ∨ t' + p' ≤ t

private theorem Separate.symm {t p t' p' : ℕ} (h : Separate t p t' p') :
    Separate t' p' t p := Or.symm h

private structure Timetable (i : JobShopFixedJobsWeightedTardinessInstance)
    (s : ℕ → ℕ → ℕ) : Prop where
  chain : ∀ j l, Valid i j (l + 1) → s j l + (op i j l).1 ≤ s j (l + 1)
  separate : ∀ j l j' l', Valid i j l → Valid i j' l' → (j, l) ≠ (j', l') →
    (op i j l).2 = (op i j' l').2 → Separate (s j l) (op i j l).1 (s j' l') (op i j' l').1
  released : ∀ j, Valid i j 0 → (dataAt i j).1 ≤ s j 0
  timely : ∀ j l, Valid i j l → l + 1 = (row i j).length → 0 < (dataAt i j).2.2 →
    s j l + (op i j l).1 ≤ (dataAt i j).2.1

open JobShopScheduling (Task taskLength taskProcessor)

private def mkJob (i : JobShopFixedJobsWeightedTardinessInstance) (j : ℕ)
    (h : j < i.1.2.1.length) : JobShopFixedJobsWeightedTardiness.Job i := ⟨j, h⟩

private theorem row_mkJob (i : JobShopFixedJobsWeightedTardinessInstance) (j : ℕ)
    (h : j < i.1.2.1.length) : row i j = i.1.2.1.get (mkJob i j h) :=
  List.getD_eq_get _ [] (mkJob i j h)

private def mkTask (i : JobShopFixedJobsWeightedTardinessInstance) (j l : ℕ)
    (h : Valid i j l) : Task i.1 :=
  ⟨mkJob i j h.1, ⟨l, by rw [← row_mkJob]; exact h.2⟩⟩

private theorem valid_task (i : JobShopFixedJobsWeightedTardinessInstance) (x : Task i.1) :
    Valid i x.1.val x.2.val :=
  ⟨x.1.isLt, by rw [row_mkJob i _ x.1.isLt]; exact x.2.isLt⟩

private theorem mkTask_eq (i : JobShopFixedJobsWeightedTardinessInstance) (x : Task i.1) :
    mkTask i x.1.val x.2.val (valid_task i x) = x := by
  obtain ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ := x
  rfl

private theorem task_op (i : JobShopFixedJobsWeightedTardinessInstance) (x : Task i.1) :
    op i x.1.val x.2.val = (taskLength i.1 x, taskProcessor i.1 x) := by
  rw [op, row_mkJob i _ x.1.isLt]
  change (i.1.2.1.get x.1).getD x.2.val (0, 0) = _
  exact List.getD_eq_get _ (0, 0) x.2

private theorem timetable_of_feasible (i : JobShopFixedJobsWeightedTardinessInstance)
    (hi : i.1.2.2 = 0) (h : JobShopFixedJobsWeightedLateJobsFeasible i) :
    ∃ s, Timetable i s := by
  classical
  obtain ⟨σ, C, ⟨hinj, hmachine, hchain, hr, hend, _⟩, hbudget⟩ := h
  let s (j l : ℕ) := if h : Valid i j l then σ (mkTask i j l h) else 0
  have hs (x : Task i.1) : s x.1.val x.2.val = σ x := by
    simp [s, valid_task, mkTask_eq]
  refine ⟨s, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro j l h
    let x := mkTask i j l ⟨h.1, by have := h.2; omega⟩
    let y := mkTask i j (l + 1) h
    change s x.1.val x.2.val + (op i x.1.val x.2.val).1 ≤ s y.1.val y.2.val
    rw [hs x, hs y, task_op]
    exact hchain x.1 x.2 y.2 rfl
  · intro j l j' l' h h' hne he
    let x := mkTask i j l h
    let y := mkTask i j' l' h'
    have hm : taskProcessor i.1 x = taskProcessor i.1 y :=
      (congrArg Prod.snd (task_op i x)).symm.trans
        (he.trans (congrArg Prod.snd (task_op i y)))
    have hxy : x ≠ y := fun e => hne (congrArg (fun t : Task i.1 => (t.1.val, t.2.val)) e)
    change Separate (s x.1.val x.2.val) (op i x.1.val x.2.val).1
      (s y.1.val y.2.val) (op i y.1.val y.2.val).1
    rw [hs x, hs y, task_op, task_op]
    rcases lt_trichotomy (σ x) (σ y) with hlt | heq | hgt
    · exact .inl (hmachine y x hm.symm hlt)
    · exact (hxy (hinj x y hm heq)).elim
    · exact .inr (hmachine x y hm hgt)
  · intro j h
    let x := mkTask i j 0 h
    exact (hr x.1 x.2 rfl).trans_eq (hs x).symm
  · intro j l h hlast hw
    let x := mkTask i j l h
    have hh : C x.1 = σ x + taskLength i.1 x := hend x.1 x.2 (by
      exact hlast.trans (congrArg List.length (row_mkJob i j h.1)))
    have ht : C x.1 ≤ dueDate i x.1 := by
      by_contra! hn
      have hmem : x.1 ∈ Finset.univ.filter (fun j => dueDate i j < C j) := by simp [hn]
      have hle := Finset.single_le_sum (f := weight i) (fun _ _ => Nat.zero_le _) hmem
      change 0 < weight i x.1 at hw
      omega
    change s x.1.val x.2.val + (op i x.1.val x.2.val).1 ≤ dueDate i x.1
    rwa [hs x, task_op, ← hh]

private theorem timetable_feasible (i : JobShopFixedJobsWeightedTardinessInstance)
    (hi : i.2.2 = []) (hnonempty : ∀ j < i.1.2.1.length, 0 < (row i j).length)
    (hp : ∀ j l, Valid i j l → 0 < (op i j l).1)
    {s : ℕ → ℕ → ℕ} (h : Timetable i s) :
    JobShopFixedJobsWeightedLateJobsFeasible i := by
  classical
  let σ (x : Task i.1) := s x.1.val x.2.val
  let C (j : JobShopFixedJobsWeightedTardiness.Job i) :=
    let l := (row i j).length - 1
    s j l + (op i j l).1
  have hsep (x y : Task i.1) (hne : x ≠ y) (hm : taskProcessor i.1 x = taskProcessor i.1 y) :
      Separate (σ x) (taskLength i.1 x) (σ y) (taskLength i.1 y) := by
    have hn : (x.1.val, x.2.val) ≠ (y.1.val, y.2.val) := by
      intro he
      obtain ⟨ex, ey⟩ := Prod.mk.inj he
      have e₁ : x.1 = y.1 := Fin.ext ex
      obtain ⟨a, c⟩ := x
      obtain ⟨b, d⟩ := y
      change a = b at e₁
      subst b
      exact hne (congrArg (Sigma.mk a) (Fin.ext ey))
    have hh := h.separate _ _ _ _ (valid_task i x) (valid_task i y) hn
      (by simpa only [task_op] using hm)
    simpa only [task_op] using hh
  refine ⟨σ, C, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y hm he
    by_contra hn
    have hh := hsep x y hn hm
    have hx := hp _ _ (valid_task i x)
    have hy := hp _ _ (valid_task i y)
    rw [task_op] at hx hy
    unfold Separate at hh
    omega
  · intro x y hm hlt
    have hh := hsep x y (fun e => by subst y; exact (lt_irrefl _ hlt)) hm
    unfold Separate at hh
    omega
  · intro j l l' he
    have hv := valid_task i (⟨j, l'⟩ : Task i.1)
    rw [he] at hv
    have hh := h.chain j l hv
    rw [← he, task_op i (⟨j, l⟩ : Task i.1)] at hh
    exact hh
  · intro j l he
    have hv := valid_task i (⟨j, l⟩ : Task i.1)
    rw [he] at hv
    exact (h.released j hv).trans_eq (congrArg (s j) he.symm)
  · intro j l he
    have hl : (row i j).length - 1 = l.val := by
      have hrow : row i j = i.1.2.1.get j := row_mkJob i _ j.isLt
      rw [hrow]
      omega
    simp [C, σ, hl, task_op i (⟨j, l⟩ : Task i.1)]
  · simp [hi, MultipurposeFlowShopPrecedenceMakespan.Prec]
  · suffices hz : ∀ j ∈ Finset.univ.filter (fun j => dueDate i j < C j), weight i j = 0 by
      rw [Finset.sum_eq_zero hz]
      exact Nat.zero_le _
    intro j hj
    by_contra! hn
    have hp' : 0 < weight i j := by omega
    have hlate := (Finset.mem_filter.mp hj).2
    let l := (row i j).length - 1
    have hlen := hnonempty j j.isLt
    have hv : Valid i j l := ⟨j.isLt, by dsimp [l]; omega⟩
    have := h.timely j l hv (by dsimp [l]; omega) hp'
    exact (not_lt_of_ge this) hlate

private theorem shop_length (k : ℕ) (as : List ℕ) (b : ℕ) :
    (shop k as b).1.2.1.length = 3 + (k - 3) := by simp [shop]; omega

private theorem row_carrier (k : ℕ) (as : List ℕ) (b : ℕ) (v : Bool) :
    row (shop k as b) (carrierId v) = carrierRow as (b + 1) v := by
  cases v <;> rfl

private theorem row_selector (k : ℕ) (as : List ℕ) (b : ℕ) :
    row (shop k as b) 2 = selectorRow as (b + 1) := rfl

private theorem row_padding (k : ℕ) (as : List ℕ) (b j : ℕ) (hj : 3 ≤ j)
    (h : j < (shop k as b).1.2.1.length) : row (shop k as b) j = [(1, 8)] := by
  have hb : j - 3 < k - 3 := by rw [shop_length] at h; omega
  have he : j = (j - 3) + 1 + 1 + 1 := by omega
  unfold row shop
  rw [he]
  change (List.replicate (k - 3) [(1, 8)]).getD (j - 3) [] = _
  rw [List.getD_eq_getElem _ _ (by simpa using hb)]
  simp

private theorem data_carrier (k : ℕ) (as : List ℕ) (b : ℕ) (v : Bool) :
    dataAt (shop k as b) (carrierId v) =
      (phase (b + 1) v 0, base (b + 1) v (4 * as.length) + b + 1, 1) := by
  rw [base_zero]
  cases v <;> simp [dataAt, shop, carrierId, phase]; omega

private theorem data_selector (k : ℕ) (as : List ℕ) (b : ℕ) :
    dataAt (shop k as b) 2 = (0, as.length * (28 * (b + 1)) + b + 1, 1) := rfl

private theorem data_padding (k : ℕ) (as : List ℕ) (b j : ℕ) (hj : 3 ≤ j)
    (h : j < (shop k as b).1.2.1.length) : dataAt (shop k as b) j = (0, 0, 0) := by
  have hb : j - 3 < k - 3 := by rw [shop_length] at h; omega
  have he : j = (j - 3) + 1 + 1 + 1 := by omega
  unfold dataAt shop
  rw [he]
  change (List.replicate (k - 3) ((0, 0, 0) : ℕ × ℕ × ℕ)).getD (j - 3) _ = _
  rw [List.getD_eq_getElem _ _ (by simpa using hb)]
  simp

private theorem carrier_valid (k : ℕ) (as : List ℕ) (b : ℕ) (v : Bool) {l : ℕ}
    (h : l ≤ 4 * as.length) : Valid (shop k as b) (carrierId v) l := by
  constructor
  · rw [shop_length]
    cases v <;> simp [carrierId]; omega
  · rw [row_carrier, carrierRow_length]
    omega

private theorem selector_valid (k : ℕ) (as : List ℕ) (b : ℕ) {l : ℕ}
    (h : l ≤ 2 * as.length) : Valid (shop k as b) 2 l := by
  exact ⟨by rw [shop_length]; omega, by rw [row_selector, selectorRow_length]; omega⟩

private theorem op_bar (k : ℕ) (as : List ℕ) (b : ℕ) (v : Bool) {i : ℕ}
    (hi : i < as.length) (q : Bool) :
    op (shop k as b) (carrierId v) (4 * i + if q then 2 else 0) =
      ((if v = q then 8 * (b + 1) else b + 1), 1) := by
  unfold op
  rw [row_carrier, carrierRow_get _ _ _ hi (by cases q <;> decide)]
  cases v <;> cases q <;> rfl

private theorem op_item (k : ℕ) (as : List ℕ) (b : ℕ) {i : ℕ} (hi : i < as.length) :
    op (shop k as b) 2 (2 * i) = (4 * (b + 1) + as.getD i 0, 1) := by
  have h := selectorRow_get as (b + 1) hi (r := 0) (by decide)
  rw [op, row_selector]
  exact h

private theorem op_spacer (k : ℕ) (as : List ℕ) (b : ℕ) {i : ℕ} (hi : i < as.length) :
    op (shop k as b) 2 (2 * i + 1) = (5 * (b + 1), 4) :=
  selectorRow_get as (b + 1) hi (by decide)

private theorem nonempty_shop (k : ℕ) (as : List ℕ) (b j : ℕ)
    (hj : j < (shop k as b).1.2.1.length) : 0 < (row (shop k as b) j).length := by
  by_cases h : j < 3
  · interval_cases j
    · change 0 < (carrierRow as _ false).length
      rw [carrierRow_length]; omega
    · change 0 < (carrierRow as _ true).length
      rw [carrierRow_length]; omega
    · rw [row_selector, selectorRow_length]; omega
  · rw [row_padding _ _ _ _ (by omega) hj]
    decide

private theorem row_properties (as : List ℕ) {u : ℕ} (hu : 0 < u) :
    (∀ v, (carrierRow as u v).IsChain (fun t t' => t.2 ≠ t'.2) ∧
      ∀ t ∈ carrierRow as u v, 0 < t.1 ∧ 1 ≤ t.2 ∧ t.2 ≤ 8) ∧
    ((selectorRow as u).IsChain (fun t t' => t.2 ≠ t'.2) ∧
      ∀ t ∈ selectorRow as u, 0 < t.1 ∧ 1 ≤ t.2 ∧ t.2 ≤ 8) := by
  constructor
  · intro v
    cases v <;> induction as with
    | nil => simp [carrierRow, runRow, carrierId, endOp]
    | cons a as ih =>
      cases as <;>
        simp [carrierRow, runRow, carrierId, carrier, endOp, List.isChain_cons_cons,
          hu, List.mem_flatMap] at ih ⊢
      grind
  · induction as with
    | nil => simp [selectorRow, runRow, endOp]
    | cons a as ih =>
      cases as <;>
        simp [selectorRow, runRow, itemBlock, endOp, List.isChain_cons_cons, hu,
          List.mem_flatMap] at ih ⊢
      grind

private theorem shop_properties (k : ℕ) (as : List ℕ) (b : ℕ) :
    ∀ r ∈ (shop k as b).1.2.1, r.IsChain (fun t t' => t.2 ≠ t'.2) ∧
      ∀ t ∈ r, 0 < t.1 ∧ 1 ≤ t.2 ∧ t.2 ≤ 8 := by
  intro r hr
  have h := row_properties as (u := b + 1) (by omega)
  simp only [shop, List.cons_append, List.nil_append, List.mem_cons, List.mem_replicate] at hr
  rcases hr with rfl | rfl | rfl | ⟨_, rfl⟩
  · exact h.1 false
  · exact h.1 true
  · exact h.2
  · simp

private theorem shop_wellFormed (k : ℕ) (hk : 3 ≤ k) (as : List ℕ) (b : ℕ) :
    JobShopFixedJobsWeightedTardiness.WellFormed k (shop k as b) := by
  refine ⟨by rw [shop_length]; omega, by change 0 < 8; decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr he
    simp only [shop, List.cons_append, List.nil_append, List.mem_cons, List.mem_replicate] at hr
    rcases hr with rfl | rfl | rfl | ⟨_, rfl⟩
    all_goals first | simp at he | have h := congrArg List.length he
                                   simp [carrierRow_length, selectorRow_length] at h
  · exact fun r hr t ht => (shop_properties k as b r hr |>.2 t ht).2
  · exact fun r hr => (shop_properties k as b r hr).1
  · simp [shop]
  · simp only [shop, MultipurposeFlowShopPrecedenceMakespan.PrecedenceWellFormed,
      List.not_mem_nil, false_implies, implies_true, true_and]
    exact { irrefl := fun _ => List.not_mem_nil
            trans := fun _ _ _ h => (List.not_mem_nil h).elim }

private theorem shop_positive (k : ℕ) (as : List ℕ) (b j l : ℕ)
    (h : Valid (shop k as b) j l) : 0 < (op (shop k as b) j l).1 := by
  have hr : row (shop k as b) j ∈ (shop k as b).1.2.1 := by
    rw [row_mkJob _ _ h.1]
    exact List.getElem_mem h.1
  have ho : op (shop k as b) j l ∈ row (shop k as b) j := by
    rw [op, List.getD_eq_getElem _ _ h.2]
    exact List.getElem_mem h.2
  exact (shop_properties k as b _ hr).2 _ ho |>.1

private theorem row_time_mono {i : JobShopFixedJobsWeightedTardinessInstance}
    {s : ℕ → ℕ → ℕ} (h : Timetable i s) {j l l' : ℕ}
    (hv : Valid i j l') (hle : l ≤ l') : s j l ≤ s j l' :=
  monotone_prefix (n := l') (fun m hm => by
    have hh := h.chain j m ⟨hv.1, by have := hv.2; omega⟩
    omega) hle le_rfl

private theorem partition_of_shop {k b : ℕ} {as : List ℕ} (hsum : as.sum = 2 * b)
    (h : JobShopFixedJobsWeightedLateJobsFeasible (shop k as b)) :
    ∃ r : List ℕ, r.Sublist as ∧ r.sum = b := by
  obtain ⟨s, hs⟩ := timetable_of_feasible _ rfl h
  let u := b + 1
  let delta (v : Bool) (l : ℕ) := s (carrierId v) (min l (4 * as.length)) -
    base u v (min l (4 * as.length))
  have hc (v : Bool) (l : ℕ) (hl : l < 4 * as.length) :
      s (carrierId v) l + ((carrierRow as u v).getD l (0, 0)).1 ≤ s (carrierId v) (l + 1) := by
    have h' := hs.chain _ _ (carrier_valid k as b v (by omega : l + 1 ≤ 4 * as.length))
    simpa only [op, row_carrier] using h'
  have hlower (v : Bool) (l : ℕ) (hl : l ≤ 4 * as.length) :
      base u v l ≤ s (carrierId v) l := by
    induction l with
    | zero =>
      have h' := hs.released _ (carrier_valid k as b v (Nat.zero_le _))
      rw [data_carrier] at h'
      simpa [base, u] using h'
    | succ l ih =>
      rw [base_step as u v (by omega)]
      have := hc v l (by omega)
      have := ih (by omega)
      omega
  have hrep (v : Bool) (l : ℕ) (hl : l ≤ 4 * as.length) :
      s (carrierId v) l = base u v l + delta v l := by
    simp only [delta, min_eq_left hl]
    have := hlower v l hl
    omega
  have hmono (v : Bool) (l : ℕ) (hl : l < 4 * as.length) :
      delta v l ≤ delta v (l + 1) := by
    have h' := hc v l hl
    rw [hrep v l hl.le, hrep v (l + 1) (by omega), base_step as u v hl] at h'
    omega
  have hbudget (v : Bool) (l : ℕ) : delta v l ≤ b := by
    have hlast := hs.timely _ _ (carrier_valid k as b v le_rfl)
      (by rw [row_carrier, carrierRow_length]) (by rw [data_carrier]; exact Nat.zero_lt_one)
    simp only [op, row_carrier, carrierRow_end, endOp, data_carrier] at hlast
    rw [hrep v (4 * as.length) le_rfl] at hlast
    have hle := monotone_prefix (hmono v) (a := min l (4 * as.length)) (z := 4 * as.length)
      (min_le_right _ _) le_rfl
    have heq : delta v (min l (4 * as.length)) = delta v l := by simp [delta]
    dsimp only [u] at hlast
    omega
  let t (j : ℕ) := s 2 (2 * j)
  refine partition_of_times (u := u) (by dsimp [u]; omega) hsum delta t hbudget hmono ?_ ?_ ?_
  · intro j hj
    have hfirst := hs.chain _ _ (selector_valid k as b (by omega : 2 * j + 1 ≤ 2 * as.length))
    rw [op_item k as b hj] at hfirst
    have hlast := hs.timely _ _ (selector_valid k as b le_rfl)
      (by rw [row_selector, selectorRow_length]) (by rw [data_selector]; exact Nat.zero_lt_one)
    simp only [op, row_selector, selectorRow_end, endOp, data_selector] at hlast
    have hmon := row_time_mono hs (selector_valid k as b le_rfl)
      (by omega : 2 * j + 1 ≤ 2 * as.length)
    change s 2 (2 * j) + _ ≤ _
    dsimp [u]
    omega
  · intro j hj
    have h₁ := hs.chain _ _ (selector_valid k as b (by omega : 2 * j + 1 ≤ 2 * as.length))
    have h₂ := hs.chain _ _ (selector_valid k as b (by omega : 2 * j + 1 + 1 ≤ 2 * as.length))
    rw [op_item k as b (by omega)] at h₁
    rw [op_spacer k as b (by omega), show 2 * j + 1 + 1 = 2 * (j + 1) by omega] at h₂
    dsimp [t, u]
    omega
  · intro j hj v i hi q
    have hq : 4 * i + (if q then 2 else 0) ≤ 4 * as.length := by split <;> omega
    have hz := hs.separate _ _ _ _ (selector_valid k as b (by omega : 2 * j ≤ 2 * as.length))
      (carrier_valid k as b v hq)
      (by intro e; have hh := congrArg Prod.fst e; cases v <;> simp [carrierId] at hh)
      (by rw [op_item k as b hj, op_bar k as b v hi])
    rw [op_item k as b hj, op_bar k as b v hi, hrep v _ hq] at hz
    exact hz

private theorem op_mem {i : JobShopFixedJobsWeightedTardinessInstance} {j l : ℕ}
    (h : Valid i j l) : op i j l ∈ row i j := by
  rw [op, List.getD_eq_getElem _ _ h.2]
  exact List.getElem_mem h.2

private theorem machine_options {k b j l : ℕ} {as : List ℕ} (hj : j < 3)
    (h : Valid (shop k as b) j l) :
    (op (shop k as b) j l).2 = 1 ∨ (op (shop k as b) j l).2 = j + 2 ∨
      (op (shop k as b) j l).2 = j + 5 := by
  have hh := op_mem h
  interval_cases j
  · change op (shop k as b) 0 l ∈ carrierRow as (b + 1) false at hh
    simp [carrierRow, runRow, endOp, carrier, carrierId, List.mem_flatMap] at hh
    grind
  · change op (shop k as b) 1 l ∈ carrierRow as (b + 1) true at hh
    simp [carrierRow, runRow, endOp, carrier, carrierId, List.mem_flatMap] at hh
    grind
  · change op (shop k as b) 2 l ∈ selectorRow as (b + 1) at hh
    simp [selectorRow, runRow, endOp, itemBlock, List.mem_flatMap] at hh
    grind

private theorem padding_op {k b j l : ℕ} {as : List ℕ} (hj : 3 ≤ j)
    (h : Valid (shop k as b) j l) : l = 0 ∧ op (shop k as b) j l = (1, 8) := by
  have he := row_padding k as b j hj h.1
  have hl := h.2
  rw [he] at hl
  have he' : l = 0 := by simpa using hl
  exact ⟨he', by simp [op, he, he']⟩

private theorem carrier_of_machine {k b l : ℕ} {as : List ℕ} {v : Bool}
    (h : Valid (shop k as b) (carrierId v) l) (hm : (op (shop k as b) (carrierId v) l).2 = 1) :
    ∃ i < as.length, ∃ q : Bool, l = 4 * i + if q then 2 else 0 := by
  have hl := h.2
  rw [row_carrier, carrierRow_length] at hl
  have hm' := hm
  rw [op, row_carrier] at hm'
  by_cases he : l = 4 * as.length
  · rw [he, carrierRow_end] at hm'
    cases v <;> contradiction
  let i := l / 4
  let r := l % 4
  have hi : i < as.length := by dsimp [i]; omega
  have hr : r < 4 := by dsimp [r]; omega
  have he' : l = 4 * i + r := by dsimp [i, r]; omega
  rw [he', carrierRow_get as (b + 1) v hi hr] at hm'
  interval_cases r
  · exact ⟨i, hi, false, he'⟩
  · cases v <;> simp [carrier] at hm'
  · exact ⟨i, hi, true, he'⟩
  · cases v <;> simp [carrier] at hm'

private theorem selector_of_machine {k b l : ℕ} {as : List ℕ}
    (h : Valid (shop k as b) 2 l) (hm : (op (shop k as b) 2 l).2 = 1) :
    ∃ i < as.length, l = 2 * i := by
  have hl := h.2
  rw [row_selector, selectorRow_length] at hl
  have hm' := hm
  rw [op, row_selector] at hm'
  by_cases he : l = 2 * as.length
  · rw [he, selectorRow_end] at hm'
    contradiction
  let i := l / 2
  have hi : i < as.length := by dsimp [i]; omega
  rcases (show l = 2 * i ∨ l = 2 * i + 1 by dsimp [i]; omega) with h | h
  · exact ⟨i, hi, h⟩
  · rw [h, selectorRow_get as (b + 1) hi (by decide : 1 < 2)] at hm'
    simp [itemBlock] at hm'

private theorem separate_stages {u t p t' p' i i' : ℕ}
    (hlo : i * (28 * u) ≤ t) (hhi : t + p ≤ (i + 1) * (28 * u))
    (hlo' : i' * (28 * u) ≤ t') (hhi' : t' + p' ≤ (i' + 1) * (28 * u))
    (hne : i ≠ i') : Separate t p t' p' := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact .inl (hhi.trans ((Nat.mul_le_mul_right _ h).trans hlo'))
  · exact .inr (hhi'.trans ((Nat.mul_le_mul_right _ h).trans hlo))

private theorem bar_bounds {u b : ℕ} (hub : b < u) {delta : Bool → ℕ → ℕ}
    (hd : ∀ v l, delta v l ≤ b) (v q : Bool) (i : ℕ) :
    i * (28 * u) ≤ barStart u delta v i q ∧ barEnd u delta v i q ≤ (i + 1) * (28 * u) := by
  have h₀ := hd v (4 * i)
  have h₂ := hd v (4 * i + 2)
  cases v <;> cases q <;>
    simp [barStart, barEnd, base_zero,
      base_at _ _ _ (by decide : 2 < 4), phase, Nat.add_mul] <;> omega

private theorem cross_bars {u b : ℕ} (hub : b < u) {delta : Bool → ℕ → ℕ}
    (hd : ∀ v l, delta v l ≤ b) (q q' : Bool) (i : ℕ) :
    barEnd u delta false i q ≤ barStart u delta true i q' := by
  have h₀ := hd false (4 * i)
  have h₂ := hd false (4 * i + 2)
  cases q <;> cases q' <;>
    simp [barStart, barEnd, base_zero,
      base_at _ _ _ (by decide : 2 < 4), phase] <;> omega

private theorem separate_item_bar {u b a t : ℕ} (hub : b < u) {delta : Bool → ℕ → ℕ}
    (hd : ∀ v l, delta v l ≤ b) (v w q : Bool) (i : ℕ)
    (hl : leftEdge u delta v i ≤ t) (hr : t + (4 * u + a) ≤ rightEdge u delta v i) :
    Separate t (4 * u + a) (barStart u delta w i q)
      (if w = q then 8 * u else u) := by
  have hf := hd false (4 * i + 2)
  have hg := hd false (4 * i)
  have hh := hd true (4 * i)
  have hk := hd true (4 * i + 2)
  cases v <;> cases w <;> cases q <;>
    simp [leftEdge, rightEdge, barStart, Separate, base_zero,
      base_at _ _ _ (by decide : 2 < 4), phase] at * <;> omega

private theorem shop_of_partition {k b : ℕ} {as : List ℕ} (hsum : as.sum = 2 * b)
    (h : ∃ r : List ℕ, r.Sublist as ∧ r.sum = b) :
    JobShopFixedJobsWeightedLateJobsFeasible (shop k as b) := by
  obtain ⟨r, hr, hrb⟩ := h
  obtain ⟨side, hside⟩ := sublist_portion hr
  let u := b + 1
  let d := as.length * (28 * u)
  let delta (v : Bool) (l : ℕ) := portion as side v (min ((l + 2) / 4) as.length)
  let t (i : ℕ) := leftEdge u delta (side i) i
  let itemTime (l : ℕ) := if l / 2 < as.length then
      t (l / 2) + if l % 2 = 0 then 0 else 4 * u + as.getD (l / 2) 0
    else d
  let time (j l : ℕ) := if j = 0 then base u false l + delta false l
    else if j = 1 then base u true l + delta true l
    else if j = 2 then itemTime l else j
  have hm (v : Bool) : Monotone (delta v) :=
    fun _ _ h => portion_monotone as side v (min_le_min (Nat.div_le_div_right (by omega)) le_rfl)
  have htotal := portion_split as side
  have hd (v : Bool) (l : ℕ) : delta v l ≤ b := by
    have hle := portion_monotone as side v
      (min_le_right ((l + 2) / 4) as.length)
    change delta v l ≤ portion as side v as.length at hle
    cases v <;> omega
  have hcar (v : Bool) (l : ℕ) : time (carrierId v) l = base u v l + delta v l := by
    cases v <;> rfl
  have hcarrier (v : Bool) (l : ℕ) (hl : l < 4 * as.length) :
      time (carrierId v) l + (op (shop k as b) (carrierId v) l).1 ≤ time (carrierId v) (l + 1) := by
    rw [hcar, hcar, op, row_carrier, base_step as u v hl]
    have := hm v (by omega : l ≤ l + 1)
    dsimp only [u] at *
    omega
  have hitem (i : ℕ) (hi : i < as.length) : time 2 (2 * i) = t i := by
    have he : (2 * i) / 2 = i := by omega
    have hp : (2 * i) % 2 = 0 := by omega
    simp [time, itemTime, he, hp, hi]
  have hspacer (i : ℕ) (hi : i < as.length) :
      time 2 (2 * i + 1) = t i + (4 * u + as.getD i 0) := by
    have he : (2 * i + 1) / 2 = i := by omega
    have hp : (2 * i + 1) % 2 = 1 := by omega
    simp [time, itemTime, he, hp, hi]
  have hend : time 2 (2 * as.length) = d := by
    have he : (2 * as.length) / 2 = as.length := by omega
    simp [time, itemTime, he]
  have hfit (i : ℕ) (hi : i < as.length) :
      t i + (4 * u + as.getD i 0) ≤ rightEdge u delta (side i) i := by
    have h₀ : (4 * i + 2) / 4 = i := by omega
    have h₂ : (4 * i + 2 + 2) / 4 = i + 1 := by omega
    have he : delta (side i) (4 * i + 2) = delta (side i) (4 * i) + as.getD i 0 := by
      simp [delta, h₀, h₂, min_eq_left hi.le, min_eq_left (by omega : i + 1 ≤ as.length),
        portion_succ]
    cases h : side i <;> simp [t, leftEdge, rightEdge, h] at he ⊢ <;> omega
  have hilo (i : ℕ) : i * (28 * u) ≤ t i := by dsimp [t, leftEdge]; omega
  have hihi (i : ℕ) (hi : i < as.length) :
      t i + (4 * u + as.getD i 0) + 5 * u ≤ (i + 1) * (28 * u) := by
    have h := hfit i hi
    have hd' := hd (side i) (4 * i + 2)
    simp only [rightEdge, Nat.add_mul] at h ⊢
    split at h <;> dsimp [u] at * <;> omega
  have hchain : ∀ j l, Valid (shop k as b) j (l + 1) →
      time j l + (op (shop k as b) j l).1 ≤ time j (l + 1) := by
    intro j l hv
    by_cases hj : j < 3
    · interval_cases j
      · have hl := hv.2
        change l + 1 < (carrierRow as u false).length at hl
        rw [carrierRow_length] at hl
        exact hcarrier false l (by omega)
      · have hl := hv.2
        change l + 1 < (carrierRow as u true).length at hl
        rw [carrierRow_length] at hl
        exact hcarrier true l (by omega)
      · have hl := hv.2
        rw [row_selector, selectorRow_length] at hl
        let i := l / 2
        have hi : i < as.length := by dsimp [i]; omega
        rcases (show l = 2 * i ∨ l = 2 * i + 1 by dsimp [i]; omega) with hl₀ | hl₁
        · rw [hl₀, hitem i hi, op_item _ _ _ hi, hspacer i hi]
        · rw [hl₁, hspacer i hi, op_spacer _ _ _ hi, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
          by_cases hn : i + 1 < as.length
          · rw [hitem _ hn]
            exact (hihi i hi).trans (hilo _)
          · rw [show i + 1 = as.length by omega, hend]
            simpa [show i + 1 = as.length by omega] using hihi i hi
    · exfalso
      have := (padding_op (by omega : 3 ≤ j) hv).1
      omega
  have hsame (j l l' : ℕ) (hv : Valid (shop k as b) j l')
      (hlt : l < l') : time j l + (op (shop k as b) j l).1 ≤ time j l' := by
    have hstep := hchain j l ⟨hv.1, by have := hv.2; omega⟩
    exact hstep.trans (monotone_prefix (n := l') (fun i hi => by
      have h' := hchain j i ⟨hv.1, by have := hv.2; omega⟩
      omega) (by omega) le_rfl)
  have hbar (v : Bool) (i : ℕ) (hi : i < as.length) (q : Bool) :
      time (carrierId v) (4 * i + if q then 2 else 0) =
        barStart u delta v i q ∧
      (op (shop k as b) (carrierId v) (4 * i + if q then 2 else 0)).1 =
        (if v = q then 8 * u else u) := by
    rw [hcar, op_bar _ _ _ _ hi]
    exact ⟨rfl, rfl⟩
  have hbc (v w : Bool) (hv : v ≠ w) {i i' : ℕ} (hi : i < as.length)
      (hi' : i' < as.length) (q q' : Bool) :
      Separate (time (carrierId v) (4 * i + if q then 2 else 0))
        (op (shop k as b) (carrierId v) (4 * i + if q then 2 else 0)).1
        (time (carrierId w) (4 * i' + if q' then 2 else 0))
        (op (shop k as b) (carrierId w) (4 * i' + if q' then 2 else 0)).1 := by
    rw [(hbar v i hi q).1, (hbar v i hi q).2, (hbar w i' hi' q').1, (hbar w i' hi' q').2]
    obtain ⟨hv₀, hv₁⟩ := bar_bounds (u := u) (by dsimp [u]; omega) hd v q i
    obtain ⟨hw₀, hw₁⟩ := bar_bounds (u := u) (by dsimp [u]; omega) hd w q' i'
    by_cases he : i = i'
    · subst i'
      cases v <;> cases w
      · contradiction
      · exact .inl (cross_bars (by dsimp [u]; omega) hd _ _ _)
      · exact .inr (cross_bars (by dsimp [u]; omega) hd _ _ _)
      · contradiction
    · exact separate_stages hv₀ hv₁ hw₀ hw₁ he
  have hci (v : Bool) {i i' : ℕ} (hi : i < as.length) (hi' : i' < as.length) (q : Bool) :
      Separate (time 2 (2 * i)) (op (shop k as b) 2 (2 * i)).1
        (time (carrierId v) (4 * i' + if q then 2 else 0))
        (op (shop k as b) (carrierId v) (4 * i' + if q then 2 else 0)).1 := by
    rw [hitem i hi, op_item _ _ _ hi, (hbar v i' hi' q).1, (hbar v i' hi' q).2]
    obtain ⟨hv₀, hv₁⟩ := bar_bounds (u := u) (by dsimp [u]; omega) hd v q i'
    by_cases he : i = i'
    · subst i'
      exact separate_item_bar (u := u) (Nat.lt_succ_self b) hd (side i) v q i le_rfl (hfit i hi)
    · exact separate_stages (hilo _) (by have := hihi i hi; omega) hv₀ hv₁ he
  apply timetable_feasible _ rfl (nonempty_shop k as b) (shop_positive k as b)
  refine ⟨hchain, ?_, ?_, ?_⟩
  · intro j l j' l' hv hv' hne hmach
    by_cases he : j = j'
    · subst j'
      have hl : l ≠ l' := fun hh => hne (by rw [hh])
      exact (lt_or_gt_of_ne hl).elim (fun h => .inl (hsame j l l' hv' h))
        (fun h => .inr (hsame j l' l hv h))
    by_cases hj : j < 3 <;> by_cases hj' : j' < 3
    · have hm₁ := machine_options hj hv
      have hm₂ := machine_options hj' hv'
      have hc : (op (shop k as b) j l).2 = 1 := by
        rcases hm₁ with h | h | h <;> rcases hm₂ with h' | h' | h' <;> omega
      have hc' := hmach.symm.trans hc
      interval_cases j <;> interval_cases j' <;> try contradiction
      · obtain ⟨i, hi, q, rfl⟩ := carrier_of_machine (v := false) hv hc
        obtain ⟨i', hi', q', rfl⟩ := carrier_of_machine (v := true) hv' hc'
        exact hbc false true (by decide) hi hi' q q'
      · obtain ⟨i, hi, q, rfl⟩ := carrier_of_machine (v := false) hv hc
        obtain ⟨i', hi', rfl⟩ := selector_of_machine hv' hc'
        exact (hci false hi' hi q).symm
      · obtain ⟨i, hi, q, rfl⟩ := carrier_of_machine (v := true) hv hc
        obtain ⟨i', hi', q', rfl⟩ := carrier_of_machine (v := false) hv' hc'
        exact hbc true false (by decide) hi hi' q q'
      · obtain ⟨i, hi, q, rfl⟩ := carrier_of_machine (v := true) hv hc
        obtain ⟨i', hi', rfl⟩ := selector_of_machine hv' hc'
        exact (hci true hi' hi q).symm
      · obtain ⟨i, hi, rfl⟩ := selector_of_machine hv hc
        obtain ⟨i', hi', q, rfl⟩ := carrier_of_machine (v := false) hv' hc'
        exact hci false hi hi' q
      · obtain ⟨i, hi, rfl⟩ := selector_of_machine hv hc
        obtain ⟨i', hi', q, rfl⟩ := carrier_of_machine (v := true) hv' hc'
        exact hci true hi hi' q
    · rw [(padding_op (by omega : 3 ≤ j') hv').2] at hmach
      rcases machine_options hj hv with h | h | h <;> simp at hmach <;> omega
    · rw [(padding_op (by omega : 3 ≤ j) hv).2] at hmach
      rcases machine_options hj' hv' with h | h | h <;> simp at hmach <;> omega
    · rw [(padding_op (by omega : 3 ≤ j) hv).2, (padding_op (by omega : 3 ≤ j') hv').2]
      have he₀ : time j l = j := by simp [time, show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega]
      have he₁ : time j' l' = j' := by simp [time, show j' ≠ 0 by omega, show j' ≠ 1 by omega,
        show j' ≠ 2 by omega]
      simp only [Separate, he₀, he₁]
      omega
  · intro j hv
    by_cases hj : j < 3
    · interval_cases j
      · exact Nat.zero_le _
      · change 14 * u ≤ base u true 0 + delta true 0
        simp [base, phase]
      · exact Nat.zero_le _
    · rw [data_padding _ _ _ _ (by omega) hv.1]
      exact Nat.zero_le _
  · intro j l hv hl hw
    have hfinish (v : Bool) (he : l = 4 * as.length) :
        time (carrierId v) l + (op (shop k as b) (carrierId v) l).1 ≤
          (dataAt (shop k as b) (carrierId v)).2.1 := by
      rw [he, hcar, op, row_carrier, carrierRow_end, data_carrier, endOp]
      have := hd v (4 * as.length)
      dsimp [u] at *
      omega
    by_cases hj : j < 3
    · interval_cases j
      · change l + 1 = (carrierRow as u false).length at hl
        rw [carrierRow_length] at hl
        exact hfinish false (by omega)
      · change l + 1 = (carrierRow as u true).length at hl
        rw [carrierRow_length] at hl
        exact hfinish true (by omega)
      · rw [row_selector, selectorRow_length] at hl
        rw [show l = 2 * as.length by omega, hend, op, row_selector, selectorRow_end,
          data_selector, endOp]
        dsimp [d, u]
        omega
    · rw [data_padding _ _ _ _ (by omega) hv.1] at hw
      exact (Nat.lt_irrefl 0 hw).elim

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Complexity.KeyTheorems.PHCollapse (Bits polyConst polyLengthLe polySize)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private theorem polyInput : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem encode_append {α : Type} [BitstringEncoding α] (as bs : List α) :
    bitEncode (as ++ bs) = bitEncode as ++ bitEncode bs := by
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

noncomputable section

private def reserve (p : Polynomial ℕ) := Polynomial.X * (p + p)

private def emitState (p : Polynomial ℕ) (b r acc : Bits) : Bits :=
  delimit b ++ (delimit r ++ (delimit acc ++
    List.replicate ((reserve p).eval (delimit b ++ r).length) false))

private def remaining (s : Bits) : Bits := firstFrame (afterFrame s)

private def accumulated (s : Bits) : Bits := firstFrame (afterFrame (afterFrame s))

private def advance (p : Polynomial ℕ) (chunk : Bits → Bits) (s : Bits) : Bits :=
  emitState p (firstFrame s) (afterFrame (remaining s))
    (accumulated s ++ chunk (delimit (firstFrame s) ++ firstFrame (remaining s)))

-- Recompute the reserve from the unprocessed suffix. The length test also gives the
-- iteration bound on raw states that do not have the intended framing.
private def emitStep (p : Polynomial ℕ) (chunk : Bits → Bits) (s : Bits) : Bits :=
  if (remaining s).isEmpty then s
  else if (advance p chunk s).length ≤ s.length then advance p chunk s else s

private theorem polyEmitState (p : Polynomial ℕ) {b r a : Bits → Bits}
    (hb : IsPolyTime b) (hr : IsPolyTime r) (ha : IsPolyTime a) :
    IsPolyTime (fun x => emitState p (b x) (r x) (a x)) :=
  polyPack hb (polyPack hr (polyPack ha ((polyPack hb hr).comp (polySize (reserve p)))))

private theorem polyEmitStep (p : Polynomial ℕ) {chunk : Bits → Bits} (h : IsPolyTime chunk) :
    IsPolyTime (emitStep p chunk) := by
  have hr : IsPolyTime remaining := polyAfterFrame.comp polyFirstFrame
  have ha : IsPolyTime accumulated := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hf := polyPack polyFirstFrame (hr.comp polyFirstFrame)
  have hc : IsPolyTime (advance p chunk) :=
    polyEmitState p polyFirstFrame (hr.comp polyAfterFrame) (polyAppend ha (hf.comp h))
  have ht := (polyPair polyInput hc).comp polyLengthLe
  have hh : IsPolyTime (fun s => if (advance p chunk s).length ≤ s.length
      then advance p chunk s else s) := by
    simpa only [Function.comp_apply, decide_eq_true_eq] using (polyIte ht hc polyInput)
  exact polyIte (hr.comp polyIsEmpty) polyInput hh

private theorem emit_length {p : Polynomial ℕ} {chunk : Bits → Bits}
    (hp : ∀ s, (chunk s).length ≤ p.eval s.length) (b a r acc : Bits) :
    (emitState p b r (acc ++ chunk (delimit b ++ a))).length ≤
      (emitState p b (delimit a ++ r) acc).length := by
  let n := (delimit b ++ r).length
  let m := (delimit b ++ (delimit a ++ r)).length
  have hnm : n + 1 ≤ m := by
    simp [n, m, length_delimit]
  have hm : (delimit b ++ a).length ≤ m := by
    simp [m, length_delimit]
    omega
  have hp' := (hp (delimit b ++ a)).trans (TM2Composition.eval_mono p hm)
  have hmono := TM2Composition.eval_mono p (by omega : n ≤ m)
  have hres : (reserve p).eval n + 2 * (chunk (delimit b ++ a)).length ≤
      (reserve p).eval m := by
    simp only [reserve, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X]
    have h₁ := Nat.mul_le_mul_left n (Nat.add_le_add hmono hmono)
    have h₂ := Nat.mul_le_mul_right (p.eval m + p.eval m) hnm
    rw [Nat.add_mul, one_mul] at h₂
    omega
  simp only [emitState, n, m, List.length_append, List.length_replicate, length_delimit]
    at hres ⊢
  omega

private theorem emit_run (p : Polynomial ℕ) (chunk : Bits → Bits)
    (hp : ∀ s, (chunk s).length ≤ p.eval s.length) (b : Bits)
    (xs : List ℕ) (acc : Bits) (n : ℕ) (hn : xs.length ≤ n) :
    accumulated ((emitStep p chunk)^[n] (emitState p b (bitEncode xs) acc)) =
      acc ++ xs.flatMap (fun a => chunk (delimit b ++ encodeNat a)) := by
  induction xs generalizing n acc with
  | nil =>
    have hfixed : emitStep p chunk (emitState p b (bitEncode ([] : List ℕ)) acc) =
        emitState p b (bitEncode ([] : List ℕ)) acc := by
      rw [emitStep, ite_eq_left]
      change (firstFrame (afterFrame (emitState p b [] acc))).isEmpty = true
      simp only [emitState, afterFrame_delimit, firstFrame_delimit]
      rfl
    rw [Function.iterate_fixed hfixed]
    change accumulated (emitState p b [] acc) = acc ++ []
    simp only [accumulated, emitState, afterFrame_delimit, firstFrame_delimit, List.append_nil]
  | cons a xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hnext : emitStep p chunk (emitState p b (bitEncode (a :: xs)) acc) =
          emitState p b (bitEncode xs) (acc ++ chunk (delimit b ++ encodeNat a)) := by
        rw [bitEncode_cons, BinaryNatEncoding.bitEncode_nat]
        have hne : (delimit (encodeNat a) ++ bitEncode xs).isEmpty = false := by
          cases encodeNat a <;> rfl
        have he := emit_length hp b (encodeNat a) (bitEncode xs) acc
        simp only [emitStep, advance, remaining, accumulated, emitState, firstFrame_delimit,
          afterFrame_delimit, hne, Bool.false_eq_true, ite_false]
        exact ite_eq_left he
      rw [Function.iterate_succ_apply, hnext]
      rw [ih _ _ (by simpa using hn)]
      simp [List.append_assoc]

private theorem length_list_code (as : List ℕ) : as.length ≤ (bitEncode as).length := by
  induction as with
  | nil => simp
  | cons a as ih => simp only [bitEncode_cons, List.length_append, length_delimit,
      List.length_cons]; omega

private theorem polyEmit {chunk : Bits → Bits} (h : IsPolyTime chunk) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ b : Bits, ∀ xs : List ℕ,
      f (delimit b ++ bitEncode xs) =
        xs.flatMap (fun a => chunk (delimit b ++ encodeNat a)) := by
  obtain ⟨p, hp⟩ := h.length_bound
  let start (x : Bits) := emitState p (firstFrame x) (afterFrame x) []
  have hstart : IsPolyTime start := polyEmitState p polyFirstFrame polyAfterFrame (polyConst [])
  have hit := (polyEmitStep p h).iterate 0 (by
    intro s
    simp only [length_bitEncode_bits, Nat.add_zero, emitStep]
    split_ifs <;> omega)
  have hout : IsPolyTime accumulated := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  refine ⟨_, (hstart.comp hit).comp hout, ?_⟩
  intro b xs
  simp only [Function.comp_apply, start, firstFrame_delimit, afterFrame_delimit]
  rw [emit_run p chunk hp]
  · simp
  · rw [length_bitEncode_bits]
    have := length_list_code xs
    simp only [emitState, List.length_append, length_delimit]
    omega

private theorem polyLit (n : ℕ) : IsPolyTime (fun _ : Bits => encodeNat n) :=
  polyConst _

private theorem polyScale (n : ℕ) {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime (fun x => encodeNat (n * decodeNat (f x))) := by
  simpa using polyEncodeMul (polyLit n) h

private theorem polyUnit {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime (fun x => encodeNat (decodeNat (f x) + 1)) := by
  simpa using polyEncodeAdd h (polyLit 1)

private theorem polyScaleSucc (n : ℕ) {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime (fun x => encodeNat (n * (decodeNat (f x) + 1))) := by
  simpa using polyScale n (polyUnit h)

private theorem polyOp {f : Bits → Bits} (h : IsPolyTime f) (m : ℕ) :
    IsPolyTime (fun x => delimit (delimit (f x) ++ encodeNat m)) :=
  (polyPack h (polyLit m)).comp polyDelimit

private theorem polyConsOp {f : Bits → ℕ} {g : Bits → List Op} {m : ℕ}
    (hf : IsPolyTime (fun x => encodeNat (f x))) (hg : IsPolyTime (fun x => bitEncode (g x))) :
    IsPolyTime (fun x => bitEncode ((f x, m) :: g x)) :=
  polyAppend (polyOp hf m) hg

private theorem polyCarrier (v : Bool) :
    IsPolyTime (fun x => bitEncode (carrier (decodeNat (firstFrame x) + 1) v)) := by
  cases v
  · exact polyConsOp (polyScaleSucc 8 polyFirstFrame)
      (polyConsOp (polyScaleSucc 4 polyFirstFrame) (polyConsOp (polyUnit polyFirstFrame)
        (polyConsOp (polyScaleSucc 15 polyFirstFrame) (polyConst []))))
  · exact polyConsOp (polyUnit polyFirstFrame)
      (polyConsOp (polyScaleSucc 4 polyFirstFrame) (polyConsOp (polyScaleSucc 8 polyFirstFrame)
        (polyConsOp (polyScaleSucc 15 polyFirstFrame) (polyConst []))))

private theorem polyItem :
    IsPolyTime (fun x => bitEncode (itemBlock (decodeNat (firstFrame x) + 1)
      (decodeNat (afterFrame x)))) := by
  have h := polyEncodeAdd (polyScaleSucc 4 polyFirstFrame) polyAfterFrame
  apply polyConsOp (g := fun x => [(5 * (decodeNat (firstFrame x) + 1), 4)])
  · simpa using h
  · exact polyConsOp (polyScaleSucc 5 polyFirstFrame) (polyConst [])

private theorem polyPeriods :
    IsPolyTime (fun x => bitEncode ([28 * (decodeNat (firstFrame x) + 1)] : List ℕ)) := by
  change IsPolyTime (fun x => delimit (encodeNat (28 * (decodeNat (firstFrame x) + 1))) ++ [])
  simpa only [List.append_nil, Function.comp_def] using
    (polyScaleSucc 28 polyFirstFrame).comp polyDelimit

private theorem encode_flatMap {α β : Type} [BitstringEncoding β] (as : List α)
    (f : α → List β) :
    bitEncode (as.flatMap f) = as.flatMap (fun a => bitEncode (f a)) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [encode_append, ih]

private theorem polyShop (k : ℕ) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ (b : ℕ) (as : List ℕ),
      f (delimit (encodeNat b) ++ bitEncode as) = bitEncode (shop k as b) := by
  obtain ⟨a, ha, hae⟩ := polyEmit (polyCarrier false)
  obtain ⟨b, hb, hbe⟩ := polyEmit (polyCarrier true)
  obtain ⟨c, hc, hce⟩ := polyEmit polyItem
  obtain ⟨r, hr, hre⟩ := polyEmit polyPeriods
  have hr' := (hr.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame
  have hdead := polyEncodeAdd hr' (polyUnit polyFirstFrame)
  have hrel := polyScaleSucc 14 polyFirstFrame
  have hdead' := polyEncodeAdd hdead hrel
  have hrows := polyPack (polyAppend ha (polyConst (bitEncode [endOp 0])))
    (polyPack (polyAppend hb (polyConst (bitEncode [endOp 1])))
      (polyPack (polyAppend hc (polyConst (bitEncode [endOp 2])))
        (polyConst (bitEncode (List.replicate (k - 3) ([(1, 8)] : List Op))))))
  have hcore := polyPack (polyLit 8) (polyPack hrows (polyLit 0))
  have hdate := polyPack (polyLit 0) (polyPack hdead (polyLit 1))
  have hdate' := polyPack hrel (polyPack hdead' (polyLit 1))
  have hdates := polyPack hdate (polyPack hdate' (polyPack hdate
    (polyConst (bitEncode (List.replicate (k - 3) ((0, 0, 0) : ℕ × ℕ × ℕ))))))
  refine ⟨_, polyPack hcore (polyPack hdates (polyConst [])), ?_⟩
  intro target as
  let x := delimit (encodeNat target) ++ bitEncode as
  let p := 28 * (target + 1)
  have h₁ : a x = bitEncode (as.flatMap (fun _ => carrier (target + 1) false)) := by
    rw [hae, encode_flatMap]
    simp [firstFrame_delimit, decode_encodeNat]
  have h₂ : b x = bitEncode (as.flatMap (fun _ => carrier (target + 1) true)) := by
    rw [hbe, encode_flatMap]
    simp [firstFrame_delimit, decode_encodeNat]
  have h₃ : c x = bitEncode (as.flatMap (itemBlock (target + 1))) := by
    rw [hce, encode_flatMap]
    simp [firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
  have h₄ : r x = bitEncode (as.flatMap (fun _ => [p])) := by
    rw [hre, encode_flatMap]
    simp [firstFrame_delimit, decode_encodeNat, p]
  have sum_periods (ys : List ℕ) : (ys.flatMap (fun _ => [p])).sum = ys.length * p := by
    induction ys with
    | nil => simp
    | cons n ys ih =>
      simp only [List.flatMap_cons, List.singleton_append, List.sum_cons, List.length_cons,
        Nat.succ_mul, ih, Nat.add_comm]
  have he : firstFrame (Partition.reduceToSubsetSum (r x)) =
      encodeNat (as.length * p) := by
    simp only [h₄, Partition.reduceToSubsetSum, bitDecode_bitEncode, Cslib.Complexity.Karp.encodeSS,
      firstFrame_delimit, sum_periods]
  change _ = bitEncode (shop k as target)
  simp only [Function.comp_apply, h₁, h₂, h₃, ← encode_append, he, x,
    firstFrame_delimit, decode_encodeNat]
  rw [show as.length * p + (target + 1) = as.length * (28 * (target + 1)) + target + 1 by
    simp [p, Nat.add_assoc]]
  have encProd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  have encNil {α : Type} [BitstringEncoding α] : bitEncode ([] : List α) = [] := rfl
  simp only [shop, carrierRow, selectorRow, runRow, List.cons_append, List.nil_append,
    encProd, bitEncode_cons, encNil, BinaryNatEncoding.bitEncode_nat, carrierId,
    Bool.toNat_false, Bool.toNat_true]

private theorem partition_polyManyOneRed_shop (k : ℕ) (hk : 3 ≤ k) :
    Cslib.Complexity.PolyManyOneRed Partition.partitionDec
      (jobShopFixedJobsWeightedLateJobsDec k) := by
  obtain ⟨f, hf, hfe⟩ := polyShop k
  have hd := polyDecodable_list polyDecodable_nat _ polyInput
  let g (x : Bits) := if (bitDecode (α := List ℕ) x).isSome
    then f (Partition.reduceToSubsetSum x) else []
  refine ⟨g, polyIte hd (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp hf)
    (polyConst []), ?_⟩
  intro x
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    have hn : bitDecode (α := JobShopFixedJobsWeightedTardinessInstance) [] = none := rfl
    simp [g, h, hn, Partition.partitionDec, jobShopFixedJobsWeightedLateJobsDec]
  | some as =>
    have he : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm 2] using List.sum_map_mul_right as id 2
    have hf' : g x = bitEncode (shop k (as.map (· * 2)) as.sum) := by
      simpa only [g, h, Option.isSome_some, ite_true, Partition.reduceToSubsetSum,
        Cslib.Complexity.Karp.encodeSS, bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat]
        using hfe as.sum (as.map (· * 2))
    rw [hf', Bool.eq_iff_iff]
    simp only [Partition.partitionDec, h, jobShopFixedJobsWeightedLateJobsDec, bitDecode_bitEncode,
      decide_eq_true_eq]
    rw [Partition.feasible_iff_doubled_sublist]
    exact ⟨fun h => ⟨shop_wellFormed k hk _ _, shop_of_partition he h⟩,
      fun h => partition_of_shop he h.2⟩
end

/-- **SAT reduces to JOB SHOP WITH `k` JOBS, WEIGHTED NUMBER OF LATE JOBS `J|prec;r_i;n=k|Σw_iU_i`
for every fixed `k ≥ 3`.** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: per Brucker and Knust, *Complexity results for scheduling
problems*, class "Job-shop problems without preemption", $J3|n = 3|C_{\max}$ is NP-hard, citing
Sotskov and Shakhlevich (1995) (the special case with $m = 3$ machines and $k = 3$ jobs, common due
dates, unit weights and bound $K = 0$). -/
public theorem satDec_polyManyOneRed_jobShopFixedJobsWeightedLateJobs (k : ℕ) (_hk : 3 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (jobShopFixedJobsWeightedLateJobsDec k)
    := by
  obtain ⟨f, hf, hcorrect⟩ :=
    Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨g, hg, hcorrect'⟩ := partition_polyManyOneRed_shop k _hk
  exact ⟨g ∘ f, hf.comp hg, fun x => (hcorrect x).trans (hcorrect' (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs
