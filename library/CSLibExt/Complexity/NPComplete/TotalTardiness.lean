/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TotalTardinessDefs
public import CSLibExt.Complexity.NPComplete.TotalTardinessMemNP

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to TOTAL TARDINESS

`MetaMathlibExt.Complexity.NPComplete.TotalTardiness.satDec_polyManyOneRed_totalTardiness`
composes the reduction from SAT to PARTITION with a scheduling construction. There are two
jobs for each partition entry and one pivot job. Moving the pivot fixes the number of jobs
on either side. The tardiness bound forces the jobs after the pivot to come from distinct
pairs, in pair order, with their selected weights summing to half the input weight.

References for the result are M. R. Garey and D. S. Johnson, *Computers and Intractability*
(1979), TOTAL TARDINESS (1||sum T_j), and J. Du and J. Y.-T. Leung,
"Minimizing total tardiness on one machine is NP-hard" (1990).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalTardiness

open BitstringEncoding Cslib.Complexity

private abbrev Job := ℕ × ℕ
private abbrev Item := ℕ × ℕ

private def elapsed (l : List Job) : ℕ := (l.map Prod.fst).sum

private def cost (t : ℕ) : List Job → ℕ
  | [] => 0
  | j :: l => (t + j.1 - j.2) + cost (t + j.1) l

private theorem cost_append (t : ℕ) (l r : List Job) :
    cost t (l ++ r) = cost t l + cost (t + elapsed l) r := by
  induction l generalizing t with
  | nil => simp [cost, elapsed]
  | cons j l ih => simp [cost, elapsed, ih, Nat.add_assoc]

private theorem fold_cost (jobs : List Job) (order : List ℕ) (t s : ℕ) :
    (order.foldl (TardinessStep jobs) (t, s)).2 =
      s + cost t (order.map (fun i => jobs.getD i (0, 0))) := by
  induction order generalizing t s with
  | nil => simp [cost]
  | cons i order ih => simp [TardinessStep, cost, ih, Nat.add_assoc]

-- A permutation of the images lifts to a permutation of the original occurrences.
private theorem lift_perm {α β : Type} (f : α → β) {u v : List β} (h : u.Perm v)
    (l : List α) (he : l.map f = u) : ∃ l' : List α, l'.Perm l ∧ l'.map f = v := by
  induction h generalizing l with
  | nil =>
    have hl : l = [] := by simpa using he
    subst l
    exact ⟨[], .nil, rfl⟩
  | cons b h ih =>
    cases l with
    | nil => simp at he
    | cons a l =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨l', hl', he'⟩ := ih l he.2
      exact ⟨a :: l', hl'.cons a, by simp [he.1, he']⟩
  | swap b c t =>
    rcases l with _ | ⟨a, _ | ⟨a', l⟩⟩
    · simp at he
    · simp at he
    · simp only [List.map_cons, List.cons.injEq] at he
      exact ⟨a' :: a :: l, .swap a a' l, by simp [he.1, he.2.1, he.2.2]⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨l', hl', he'⟩ := ih₁ l he
    obtain ⟨l'', hl'', he''⟩ := ih₂ l' he'
    exact ⟨l'', hl''.trans hl', he''⟩

private theorem feasible_iff_perm (jobs : List Job) (K : ℕ) :
    TotalTardinessFeasible (jobs, K) ↔
      ∃ schedule : List Job, schedule.Perm jobs ∧ cost 0 schedule ≤ K := by
  have hmap : (List.range jobs.length).map (fun i => jobs.getD i (0, 0)) = jobs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem?_eq_getElem hj]
  constructor
  · rintro ⟨order, ho, hc⟩
    refine ⟨_, hmap ▸ ho.map _, ?_⟩
    simpa [TotalTardinessValue, fold_cost] using hc
  · rintro ⟨schedule, hs, hc⟩
    have hm := (hmap ▸ hs).symm
    obtain ⟨order, ho, rfl⟩ := lift_perm _ hm (List.range jobs.length) rfl
    exact ⟨order, ho, by simpa [TotalTardinessValue, fold_cost] using hc⟩

-- An item stores its pair index and its contribution to the partition sum.
private def itemsFrom (k : ℕ) : List ℕ → List Item
  | [] => []
  | a :: l => (k, 0) :: (k, a) :: itemsFrom (k + 1) l

private theorem length_itemsFrom (k : ℕ) (as : List ℕ) :
    (itemsFrom k as).length = 2 * as.length := by
  induction as generalizing k with
  | nil => rfl
  | cons a as ih => simp [itemsFrom, ih]; omega

private theorem mem_itemsFrom {k : ℕ} {as : List ℕ} {x : Item} (hx : x ∈ itemsFrom k as) :
    ∃ i : ℕ, ∃ h : i < as.length,
      x.1 = k + i ∧ (x.2 = 0 ∨ x.2 = as[i]) := by
  induction as generalizing k with
  | nil => simp [itemsFrom] at hx
  | cons a as ih =>
    simp only [itemsFrom, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, he, hw⟩ := ih hx
      exact ⟨i + 1, by simpa, by omega, by simpa using hw⟩

private def base (B M k : ℕ) (as : List ℕ) : ℕ :=
    ((List.range' k as.length).map (fun i => B + M * i)).sum

private def weight (B M : ℕ) (x : Item) : ℕ := B + M * x.1 + 2 * x.2

private def totalWeight (B M : ℕ) (l : List Item) : ℕ := (l.map (weight B M)).sum

private theorem totalWeight_itemsFrom (B M k : ℕ) (as : List ℕ) :
    totalWeight B M (itemsFrom k as) = 2 * (base B M k as + as.sum) := by
  induction as generalizing k with
  | nil => simp [itemsFrom, totalWeight, base]
  | cons a as ih =>
    simp only [itemsFrom, totalWeight, List.map_cons, List.sum_cons]
    rw [← totalWeight, ih]
    simp only [base, List.length_cons, List.range'_succ, List.map_cons, List.sum_cons, weight]
    omega

private def deficit (M : ℕ) (x : Item) : ℕ := M * x.1 * (x.1 + 1) + (2 * x.1 + 1) * (2 * x.2)

private def itemJob (B M D : ℕ) (x : Item) : Job := (2 * weight B M x, D - deficit M x)

private theorem elapsed_items (B M D : ℕ) (l : List Item) :
    elapsed (l.map (itemJob B M D)) = 2 * totalWeight B M l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, elapsed, totalWeight, List.sum_cons, itemJob] at ih ⊢
    simp only [List.map_map] at ih ⊢
    omega

private def reward (B M D j : ℕ) (x : Item) : ℕ :=
    (2 * j + 1) * weight B M x + (itemJob B M D x).2

private def cap (B M D j : ℕ) : ℕ := (2 * j + 1) * B + D + M * j * j

-- The deficit makes a job from pair i lose at rank j by a quadratic in j - i.
private theorem reward_le_cap {B M D j : ℕ} {x : Item}
    (hd : deficit M x ≤ D) (ha : 4 * x.2 < M) :
    reward B M D j x ≤ cap B M D j ∧
      (reward B M D j x = cap B M D j ↔ x.1 = j) := by
  have hex : (itemJob B M D x).2 + deficit M x = D :=
    Nat.sub_add_cancel hd
  have hexZ : ((itemJob B M D x).2 : ℤ) + (deficit M x : ℤ) = D := by
    exact_mod_cast hex
  have hsign : (4 : ℤ) * x.2 < M := by exact_mod_cast ha
  have hdiff : (reward B M D j x : ℤ) - cap B M D j =
      ((j : ℤ) - x.1) * (4 * x.2 - M * ((j : ℤ) - x.1)) := by
    simp only [deficit, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hexZ
    simp only [reward, cap, weight, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linear_combination hexZ
  by_cases he : x.1 = j
  · subst j
    have hz : reward B M D x.1 x = cap B M D x.1 := by
      simp only [sub_self, zero_mul] at hdiff
      omega
    simp [hz]
  · have hneg : (reward B M D j x : ℤ) - cap B M D j < 0 := by
      rw [hdiff]
      rcases lt_or_gt_of_ne he with h | h
      · have hi : 1 ≤ (j : ℤ) - x.1 := by omega
        have hp := mul_nonneg (show (0 : ℤ) ≤ M by positivity)
          (show 0 ≤ (j : ℤ) - x.1 - 1 by omega)
        exact mul_neg_of_pos_of_neg (by omega) (by linarith)
      · have hi : (j : ℤ) - x.1 < 0 := by omega
        have hm : (0 : ℤ) < M := by omega
        have hp := mul_neg_of_pos_of_neg hm hi
        exact mul_neg_of_neg_of_pos hi (by omega)
    have hlt : reward B M D j x < cap B M D j := by omega
    exact ⟨hlt.le, iff_of_false hlt.ne he⟩

private def spacing (as : List ℕ) : ℕ := 4 * as.sum + 1

private def spread (as : List ℕ) : ℕ := spacing as * as.length + 2 * as.sum

private def margin (as : List ℕ) : ℕ := (4 * as.length + 4) * (spread as + 1)

private def unit (as : List ℕ) : ℕ := 4 * margin as

private def itemDate (as : List ℕ) : ℕ := as.length * (2 * unit as) + 2 * margin as

private def targetWeight (as : List ℕ) : ℕ := base (unit as) (spacing as) 0 as + as.sum

private def pivot (as : List ℕ) : Job := (unit as, unit as + 2 * targetWeight as)

private def jobsOf (as : List ℕ) : List Item → List Job :=
    List.map (itemJob (unit as) (spacing as) (itemDate as))

private def capSum (B M D j n : ℕ) : ℕ := ((List.range' j n).map (cap B M D)).sum

private def budget (as : List ℕ) : ℕ :=
    as.length * ((pivot as).1 + 4 * targetWeight as) + targetWeight as -
      capSum (unit as) (spacing as) (itemDate as) 0 as.length

private def instanceOf (as : List ℕ) : TotalTardinessInstance :=
    (pivot as :: jobsOf as (itemsFrom 0 as), budget as)

section Geometry

variable (as : List ℕ)

local notation "N" => as.length
local notation "B" => unit as
local notation "M" => spacing as
local notation "E" => margin as
local notation "D" => itemDate as
local notation "T" => targetWeight as
local notation "X" => itemsFrom 0 as

private theorem margin_pos : 0 < E := by
  unfold margin
  positivity

private theorem item_bounds {x : Item} (hx : x ∈ X) :
    x.1 < N ∧ x.2 ≤ as.sum := by
  obtain ⟨i, hi, hix, hax⟩ := mem_itemsFrom hx
  refine ⟨by omega, ?_⟩
  rcases hax with hz | hz
  · omega
  · rw [hz]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getElem_mem hi)

private theorem offset_le {x : Item} (hx : x ∈ X) :
    M * x.1 + 2 * x.2 ≤ spread as := by
  obtain ⟨hi, ha⟩ := item_bounds as hx
  unfold spread
  gcongr

private theorem deficit_le {x : Item} (hx : x ∈ X) : deficit M x ≤ E := by
  obtain ⟨hi, ha⟩ := item_bounds as hx
  have h₁ : x.1 + 1 ≤ 2 * N + 1 := by omega
  have h₂ : 2 * x.1 + 1 ≤ 2 * N + 1 := by omega
  calc
    deficit M x ≤ M * x.1 * (2 * N + 1) + (2 * N + 1) * (2 * x.2) := by
      unfold deficit
      gcongr
    _ = (2 * N + 1) * (M * x.1 + 2 * x.2) := by ring
    _ ≤ E := by
      unfold margin
      exact Nat.mul_le_mul (by omega) (Nat.le_succ_of_le (offset_le as hx))

private theorem date_bounds {x : Item} (hx : x ∈ X) :
    N * (2 * B) + E ≤ (itemJob B M D x).2 ∧ (itemJob B M D x).2 ≤ D := by
  have h := deficit_le as hx
  change N * (2 * B) + E ≤ D - deficit M x ∧ D - deficit M x ≤ D
  unfold itemDate
  omega

private theorem time_bounds_aux (l : List Item) (hl : ∀ x ∈ l, x ∈ X) :
    l.length * (2 * B) ≤ elapsed (jobsOf as l) ∧
      elapsed (jobsOf as l) ≤ l.length * (2 * B + 2 * spread as) := by
  induction l with
  | nil => simp [jobsOf, elapsed]
  | cons x l ih =>
    obtain ⟨h₁, h₂⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have hx := offset_le as (hl x (by simp))
    simp only [jobsOf, List.map_cons, List.length_cons, elapsed, List.sum_cons,
      Nat.add_mul] at *
    simp only [itemJob, weight]
    omega

private theorem time_bounds (l : List Item) (hl : ∀ x ∈ l, x ∈ X)
    (hlen : l.length ≤ 2 * N) :
    l.length * (2 * B) ≤ elapsed (jobsOf as l) ∧
      elapsed (jobsOf as l) ≤ l.length * (2 * B) + E := by
  obtain ⟨h₁, h₂⟩ := time_bounds_aux as l hl
  refine ⟨h₁, h₂.trans ?_⟩
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  calc
    l.length * (2 * spread as) ≤ (2 * N) * (2 * spread as) :=
      Nat.mul_le_mul_right _ hlen
    _ ≤ E := by
      unfold margin
      calc
        (2 * N) * (2 * spread as) = (4 * N) * spread as := by ring
        _ ≤ (4 * N + 4) * (spread as + 1) := by gcongr <;> omega

private theorem total_time (l r : List Item) (h : (l ++ r).Perm X) :
    elapsed (jobsOf as l) + elapsed (jobsOf as r) = 4 * T := by
  have he := (h.map (weight B M)).sum_eq
  change totalWeight B M (l ++ r) = totalWeight B M X at he
  rw [totalWeight_itemsFrom] at he
  have he' : totalWeight B M (l ++ r) = totalWeight B M l + totalWeight B M r := by
    simp [totalWeight]
  change elapsed (l.map (itemJob B M D)) + elapsed (r.map (itemJob B M D)) = _
  rw [elapsed_items, elapsed_items, ← Nat.mul_add, ← he', he]
  unfold targetWeight
  omega

private theorem target_bounds : N * (2 * B) ≤ 2 * T ∧ 2 * T ≤ N * (2 * B) + E := by
  have h := time_bounds_aux as X (fun _ h => h)
  have he := total_time as X [] (by simp)
  simp only [jobsOf, List.map_nil, elapsed, List.sum_nil, Nat.add_zero] at he
  change elapsed (jobsOf as X) = 4 * T at he
  rw [he, length_itemsFrom] at h
  have hf : (2 * N) * (2 * B + 2 * spread as) ≤ 2 * (N * (2 * B) + E) := by
    have hg : (2 * N) * spread as ≤ E := by
      unfold margin
      gcongr <;> omega
    nlinarith only [hg]
  constructor
  · nlinarith only [h.1]
  · omega

private def scheduled (l r : List Item) : List Job := jobsOf as l ++ pivot as :: jobsOf as r

private theorem cost_swap (l r : List Item) (x : Item) :
    cost 0 (scheduled as l (x :: r)) + (elapsed (jobsOf as l) +
        (itemJob B M D x).1 - 2 * T) +
        (elapsed (jobsOf as l) + (itemJob B M D x).1 - (itemJob B M D x).2) =
      cost 0 (scheduled as (l ++ [x]) r) + (elapsed (jobsOf as l) - 2 * T) +
        (elapsed (jobsOf as l) + B + (itemJob B M D x).1 - (itemJob B M D x).2) := by
  simp only [scheduled, jobsOf, List.map_cons, List.map_append, List.map_nil, cost_append, cost,
    Nat.zero_add, elapsed, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, pivot]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  omega

-- With fewer than N jobs before the pivot, the next item can move ahead of it.
private theorem move_right (l r : List Item) (x : Item)
    (h : (l ++ x :: r).Perm X) (hk : l.length < N) :
    cost 0 (scheduled as (l ++ [x]) r) ≤ cost 0 (scheduled as l (x :: r)) := by
  have hx : x ∈ X := h.mem_iff.mp (by simp)
  have hl : ∀ q ∈ l ++ [x], q ∈ X := by
    intro q hq
    apply h.mem_iff.mp
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (by simpa using hq)))
  have ht := (time_bounds as (l ++ [x]) hl (by simp; omega))
  have he : elapsed (jobsOf as (l ++ [x])) =
      elapsed (jobsOf as l) + (itemJob B M D x).1 := by simp [jobsOf, elapsed]
  rw [he, List.length_append, List.length_singleton] at ht
  have hd := date_bounds as hx
  have hp := target_bounds as
  have hs := cost_swap as l r x
  have hB : B = 4 * E := rfl
  have hD : D = N * (2 * B) + 2 * E := rfl
  have hmul := Nat.mul_le_mul_right (2 * B) (show l.length + 1 ≤ N by omega)
  have hearly : elapsed (jobsOf as l) + (itemJob B M D x).1 ≤ (itemJob B M D x).2 := by
    omega
  by_cases hk' : l.length + 1 = N
  · rw [hk'] at ht
    omega
  · have hh := Nat.mul_le_mul_right (2 * B) (show l.length + 1 + 1 ≤ N by omega)
    rw [Nat.add_mul] at hh
    have := margin_pos as
    omega

-- With more than N jobs before the pivot, its saved tardiness pays for moving one item back.
private theorem move_left (l r : List Item) (x : Item)
    (h : (l ++ x :: r).Perm X) (hk : N ≤ l.length) :
    cost 0 (scheduled as l (x :: r)) ≤ cost 0 (scheduled as (l ++ [x]) r) := by
  have hx : x ∈ X := h.mem_iff.mp (by simp)
  have hl : ∀ q ∈ l, q ∈ X := fun q hq => h.mem_iff.mp (List.mem_append_left _ hq)
  have hlen := h.length_eq
  rw [List.length_append, List.length_cons, length_itemsFrom] at hlen
  have ht := (time_bounds as l hl (by omega)).1
  have hmul := Nat.mul_le_mul_right (2 * B) hk
  have hp := (target_bounds as).2
  have hjob : 2 * B ≤ (itemJob B M D x).1 := by simp [itemJob, weight]; omega
  have hs := cost_swap as l r x
  have hB : B = 4 * E := rfl
  omega

private theorem normalize (l r : List Item) (h : (l ++ r).Perm X) :
    ∃ l' r', l'.length = N ∧ (l' ++ r').Perm X ∧
      cost 0 (scheduled as l' r') ≤ cost 0 (scheduled as l r) := by
  generalize hdist : l.length - N + (N - l.length) = dist
  induction dist using Nat.strong_induction_on generalizing l r with
  | ind dist ih =>
    rcases lt_trichotomy l.length N with hl | hl | hl
    · cases r with
      | nil =>
        have hn := h.length_eq
        simp only [List.append_nil, length_itemsFrom] at hn
        omega
      | cons x r =>
        have he : (l ++ [x]) ++ r = l ++ x :: r := by simp
        obtain ⟨l', r', hlen, hperm, hcost⟩ := ih _ (by simp; omega)
          (l ++ [x]) r (he.symm ▸ h) rfl
        exact ⟨l', r', hlen, hperm, hcost.trans (move_right as l r x h hl)⟩
    · exact ⟨l, r, hl, h, le_rfl⟩
    · cases l using List.reverseRecOn with
      | nil => simp at hl
      | append_singleton l x =>
        have he : (l ++ [x]) ++ r = l ++ x :: r := by simp
        rw [he] at h
        obtain ⟨l', r', hlen, hperm, hcost⟩ := ih _ (by simp at hl hdist; omega)
          l (x :: r) h rfl
        exact ⟨l', r', hlen, hperm, hcost.trans (move_left as l r x h (by simpa using hl))⟩

end Geometry

private def rewardSum (B M D j : ℕ) (r : List Item) : ℕ :=
  (r.zipIdx j |>.map (fun (x, i) => reward B M D i x)).sum

private theorem rewardSum_le {B M D : ℕ} (r : List Item) (j : ℕ)
    (h : ∀ x ∈ r, deficit M x ≤ D ∧ 4 * x.2 < M) :
    rewardSum B M D j r ≤ capSum B M D j r.length ∧
      (rewardSum B M D j r = capSum B M D j r.length ↔
        r.map Prod.fst = List.range' j r.length) := by
  induction r generalizing j with
  | nil => simp [rewardSum, capSum]
  | cons x r ih =>
    obtain ⟨hd, ha⟩ := h x (by simp)
    obtain ⟨hx, hxe⟩ := reward_le_cap (B := B) (j := j) hd ha
    obtain ⟨hr, hre⟩ := ih (j + 1) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [rewardSum, List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
      capSum, List.range'_succ, List.cons.injEq]
    change reward B M D j x + rewardSum B M D (j + 1) r ≤
        cap B M D j + capSum B M D (j + 1) r.length ∧ _
    constructor
    · exact Nat.add_le_add hx hr
    · change (reward B M D j x + rewardSum B M D (j + 1) r =
        cap B M D j + capSum B M D (j + 1) r.length) ↔
          x.1 = j ∧ r.map Prod.fst = List.range' (j + 1) r.length
      rw [← hxe, ← hre]
      omega

private theorem cost_early (l : List Job) (t : ℕ)
    (h : ∀ x ∈ l, t + elapsed l ≤ x.2) : cost t l = 0 := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih =>
    have hh := h x (by simp)
    have he : elapsed (x :: l) = x.1 + elapsed l := by simp [elapsed]
    rw [cost, Nat.sub_eq_zero_of_le (by omega), ih, Nat.zero_add]
    intro y hy
    have h' := h y (List.mem_cons_of_mem _ hy)
    omega

private theorem cost_late (B M D : ℕ) (r : List Item) (t j : ℕ)
    (h : ∀ x ∈ r, (itemJob B M D x).2 ≤ t) :
    cost t (r.map (itemJob B M D)) + rewardSum B M D j r =
      r.length * (t + 2 * totalWeight B M r) + (2 * j + 1) * totalWeight B M r := by
  induction r generalizing t j with
  | nil => simp [cost, rewardSum, totalWeight]
  | cons x r ih =>
    have hn : (itemJob B M D x).2 ≤ t + 2 * weight B M x :=
      (h x (by simp)).trans (Nat.le_add_right _ _)
    have hi := ih (t + 2 * weight B M x) (j + 1)
      (fun y hy => (h y (List.mem_cons_of_mem _ hy)).trans (Nat.le_add_right _ _))
    change t + 2 * weight B M x - (itemJob B M D x).2 +
        cost (t + 2 * weight B M x) (r.map (itemJob B M D)) +
        (reward B M D j x + rewardSum B M D (j + 1) r) =
      (r.length + 1) * (t + 2 * (weight B M x + totalWeight B M r)) +
        (2 * j + 1) * (weight B M x + totalWeight B M r)
    unfold reward
    have hsub := Nat.sub_add_cancel hn
    nlinarith only [hi, hsub]

private theorem select_iff_sublist {as ws : List ℕ}
    (h : List.Forall₂ (fun w a : ℕ => w = 0 ∨ w = a) ws as) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = ws.sum := by
  induction h with
  | nil => exact ⟨[], .slnil, rfl⟩
  | @cons w a ws as hw _ ih =>
    obtain ⟨s, hs, he⟩ := ih
    rcases hw with hw | hw
    · subst w
      exact ⟨s, hs.cons _, by simpa using he⟩
    · subst w
      exact ⟨a :: s, hs.cons_cons _, by simp [he]⟩

private theorem extract {as : List ℕ} {r : List Item}
    (h : r.map Prod.fst = List.range' 0 as.length) (hr : ∀ x ∈ r, x ∈ itemsFrom 0 as) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = (r.map Prod.snd).sum := by
  apply select_iff_sublist
  have hl : r.length = as.length := by simpa using congrArg List.length h
  apply List.forall₂_iff_get.mpr
  refine ⟨by simpa, fun i hi hj => ?_⟩
  have hir : i < r.length := by simpa using hi
  have hm : r[i].1 = i := by
    have he := congrArg (fun l : List ℕ => l[i]?) h
    simpa [List.getElem?_eq_getElem, hir, hj, List.getElem_range'] using he
  obtain ⟨k, hk, he, hw⟩ := mem_itemsFrom (hr r[i] (List.getElem_mem hir))
  have : k = i := by omega
  subst k
  simpa using hw

private theorem choose_items {as s : List ℕ} (h : s.Sublist as) (k : ℕ) :
    ∃ l r : List Item, l.length = as.length ∧ (l ++ r).Perm (itemsFrom k as) ∧
      r.map Prod.fst = List.range' k as.length ∧ (r.map Prod.snd).sum = s.sum := by
  induction h generalizing k with
  | slnil => exact ⟨[], [], rfl, .nil, rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨l, r, hl, hp, hr, hs⟩ := ih (k + 1)
    refine ⟨(k, a) :: l, (k, 0) :: r, by simp [hl], ?_, ?_, by simpa using hs⟩
    · exact (List.perm_middle.cons (k, a)).trans
        ((List.Perm.swap (k, 0) (k, a) _).trans (hp.cons (k, a) |>.cons (k, 0)))
    · simp [hr, List.range'_succ]
  | cons_cons a _ ih =>
    obtain ⟨l, r, hl, hp, hr, hs⟩ := ih (k + 1)
    refine ⟨(k, 0) :: l, (k, a) :: r, by simp [hl], ?_, ?_, by simp [hs]⟩
    · exact (List.perm_middle.cons (k, 0)).trans (hp.cons (k, a) |>.cons (k, 0))
    · simp [hr, List.range'_succ]

private theorem weight_of_aligned {B M j : ℕ} {as : List ℕ} {r : List Item}
    (h : r.map Prod.fst = List.range' j as.length) :
    totalWeight B M r = base B M j as + 2 * (r.map Prod.snd).sum := by
  have he : (r.map (weight B M)).sum =
      (r.map (fun x => B + M * x.1)).sum + 2 * (r.map Prod.snd).sum := by
    clear h
    induction r with
    | nil => simp
    | cons x r ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx : weight B M x = B + M * x.1 + 2 * x.2 := rfl
      omega
  unfold base totalWeight
  rw [← h, List.map_map]
  exact he

section Correctness

variable (as : List ℕ)

local notation "N" => as.length
local notation "B" => unit as
local notation "M" => spacing as
local notation "E" => margin as
local notation "D" => itemDate as
local notation "T" => targetWeight as
local notation "X" => itemsFrom 0 as

private theorem budget_add_capSum :
    budget as + capSum B M D 0 N = N * (B + 4 * T) + T := by
  unfold budget
  change (N * (B + 4 * T) + T - capSum B M D 0 N) + capSum B M D 0 N = _
  apply Nat.sub_add_cancel
  refine le_trans ?_ (Nat.le_add_right _ _)
  unfold capSum
  simpa using
    (List.sum_le_length_nsmul ((List.range' 0 N).map (cap B M D)) (B + 4 * T)
      (fun c hc => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
        obtain ⟨i, hi, he⟩ := List.mem_range'.mp hj
        have hlt : j < N := by omega
        have h₁ : (2 * j + 1) * B ≤ (2 * N) * B := Nat.mul_le_mul_right _ (by omega)
        have h₂ : M * j * j ≤ E := by
          unfold margin
          have h₃ : M * j ≤ spread as := by
            unfold spread
            exact (Nat.mul_le_mul_left _ hlt.le).trans (Nat.le_add_right _ _)
          calc
            M * j * j ≤ spread as * j := Nat.mul_le_mul_right _ h₃
            _ = j * spread as := Nat.mul_comm _ _
            _ ≤ (4 * N + 4) * (spread as + 1) := by gcongr <;> omega
        have h₄ := (target_bounds as).1
        have hb : B = 4 * E := rfl
        unfold cap itemDate
        nlinarith only [h₁, h₂, h₄, hb]))

-- For a balanced job count, subtracting the maximum reward leaves the budget plus
-- the deviation of the suffix weight from T. The pivot accounts for the shortfall.
private theorem normalized_cost (l r : List Item) (hlen : l.length = N)
    (hp : (l ++ r).Perm X) :
    cost 0 (scheduled as l r) ≤ budget as ↔
      r.map Prod.fst = List.range' 0 N ∧ totalWeight B M r = T := by
  have hl : ∀ q ∈ l, q ∈ X := fun q hq => hp.mem_iff.mp (List.mem_append_left _ hq)
  have hr : ∀ q ∈ r, q ∈ X := fun q hq => hp.mem_iff.mp (List.mem_append_right _ hq)
  have hlenr : r.length = N := by
    have he := hp.length_eq
    rw [List.length_append, length_itemsFrom, hlen] at he
    omega
  have ht := time_bounds as l hl (by omega)
  rw [hlen] at ht
  have h₀ : cost 0 (jobsOf as l) = 0 := by
    apply cost_early
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hD := (date_bounds as (hl y hy)).1
    omega
  have hlate : ∀ x ∈ r, (itemJob B M D x).2 ≤ elapsed (jobsOf as l) + B := by
    intro x hx
    have hD := (date_bounds as (hr x hx)).2
    have hb : B = 4 * E := rfl
    have hDate : D = N * (2 * B) + 2 * E := rfl
    omega
  have hf := cost_late B M D r (elapsed (jobsOf as l) + B) 0 hlate
  have helapsed := total_time as l r hp
  have htw : elapsed (jobsOf as r) = 2 * totalWeight B M r :=
    elapsed_items B M D r
  rw [htw] at helapsed
  have hc : cost 0 (scheduled as l r) + rewardSum B M D 0 r =
      N * (B + 4 * T) + totalWeight B M r + (elapsed (jobsOf as l) - 2 * T) := by
    have hs : elapsed (jobsOf as l) + B + 2 * totalWeight B M r = B + 4 * T := by omega
    rw [hlenr, hs] at hf
    simp only [Nat.zero_add, Nat.mul_zero, Nat.one_mul] at hf
    simp only [scheduled, cost_append, h₀, Nat.zero_add, cost, pivot]
    change _ + cost (elapsed (jobsOf as l) + B) (jobsOf as r) + _ = _
    change cost (elapsed (jobsOf as l) + B) (jobsOf as r) + _ = _ at hf
    omega
  obtain ⟨hb, he⟩ := @rewardSum_le B M D r 0 (fun x hx => by
    have hD := deficit_le as (hr x hx)
    have hx' := (item_bounds as (hr x hx)).2
    have hDate : D = N * (2 * B) + 2 * E := rfl
    have hSpacing : M = 4 * as.sum + 1 := rfl
    exact ⟨by omega, by omega⟩)
  rw [hlenr] at hb he
  rw [← he]
  have hk := budget_add_capSum as
  omega

private theorem correct :
    TotalTardinessFeasible (instanceOf as) ↔ Partition.PartitionFeasible as := by
  unfold instanceOf
  rw [feasible_iff_perm]
  constructor
  · rintro ⟨schedule, hp, hc⟩
    let toJob : Option Item → Job := fun x =>
      x.elim (pivot as) (itemJob (unit as) (spacing as) (itemDate as))
    have hmap : (none :: (itemsFrom 0 as).map some).map toJob =
        pivot as :: jobsOf as (itemsFrom 0 as) := by simp [toJob, jobsOf]
    rw [← hmap] at hp
    obtain ⟨tags, htags, rfl⟩ := lift_perm toJob hp.symm _ rfl
    have hn : none ∈ tags := htags.mem_iff.mpr (by simp)
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hn
    have hcut := List.Perm.cons_inv (List.perm_middle.symm.trans htags)
    obtain ⟨l, r, hl, hr⟩ : ∃ l r : List Item,
        a = l.map some ∧ b = r.map some := by
      have hlist : (a ++ b).Perm ((itemsFrom 0 as).map some) := hcut
      obtain ⟨lr, _, he⟩ := lift_perm some hlist.symm _ rfl
      refine ⟨lr.take a.length, lr.drop a.length, ?_, ?_⟩
      · rw [List.map_take, he, List.take_left]
      · rw [List.map_drop, he, List.drop_left]
    subst a
    subst b
    rw [← List.map_append, List.map_perm_map_iff (Option.some_injective Item)] at hcut
    have hsched : (l.map some ++ none :: r.map some).map toJob = scheduled as l r := by
      simp [toJob, scheduled, jobsOf, Function.comp_def]
    rw [hsched] at hc
    obtain ⟨l', r', hlen, hperm, hcost⟩ := normalize as l r hcut
    obtain ⟨halign, hweight⟩ := (normalized_cost as l' r' hlen hperm).mp (hcost.trans hc)
    obtain ⟨s, hs, hsum⟩ := extract halign
      (fun x hx => hperm.mem_iff.mp (List.mem_append_right _ hx))
    have hw := @weight_of_aligned B M 0 as r' halign
    refine ⟨s, hs, ?_⟩
    unfold targetWeight at hweight
    omega
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨l, r, hlen, hp, halign, hweights⟩ := choose_items hs 0
    refine ⟨scheduled as l r, ?_, (normalized_cost as l r hlen hp).mpr ⟨halign, ?_⟩⟩
    · refine List.perm_middle.trans ?_
      simpa only [List.map_append, jobsOf] using
        (hp.map (itemJob B M D)).cons (pivot as)
    · rw [@weight_of_aligned B M 0 as r halign, hweights]
      unfold targetWeight
      omega

end Correctness

open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyDecodable_list polyDecodable_nat)

private theorem size_sum (c : ℕ) (l : List ℕ) :
    (c + l.sum).size ≤ c.size + (bitEncode l).length := by
  induction l generalizing c with
  | nil => simp [PolyRaw.encode_nil]
  | cons a l ih =>
    have hsize : (c + a).size ≤ c.size + a.size + 1 := by
      apply Nat.size_le.mpr
      have hc := (Nat.lt_size_self c).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right c.size a.size))
      have ha := (Nat.lt_size_self a).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left a.size c.size))
      rw [pow_succ]
      omega
    rw [List.sum_cons, ← Nat.add_assoc, PolyRaw.encode_cons, List.length_append,
      length_delimit, BinaryNatEncoding.length_bitEncode]
    have := ih (c + a)
    omega

private theorem polySum : PolyRaw (List.sum : List ℕ → ℕ) := by
  have hf : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := PolyRaw.fst.natAdd PolyRaw.snd
  have hfold := PolyRaw.foldl hf Polynomial.X (fun c l => by
    rw [Polynomial.eval_X, BinaryNatEncoding.length_bitEncode, PolyRaw.encode_pair,
      List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have he : l.foldl (· + ·) c = c + l.sum := by
      induction l generalizing c with
      | nil => simp
      | cons a l ih => simp [ih, Nat.add_assoc]
    rw [he]
    have := size_sum c l
    omega)
  exact ((PolyRaw.pair (PolyRaw.const 0) PolyRaw.id).comp hfold).congr fun l => by
    rw [List.sum_eq_foldl]

private theorem polySpacing : PolyRaw spacing :=
  ((PolyRaw.const 4).natMul polySum).natAdd (PolyRaw.const 1)

private theorem polySpread : PolyRaw spread :=
  (polySpacing.natMul PolyRaw.length).natAdd ((PolyRaw.const 2).natMul polySum)

private theorem polyMargin : PolyRaw margin :=
  (((PolyRaw.const 4).natMul PolyRaw.length).natAdd (PolyRaw.const 4)).natMul
    (polySpread.natAdd (PolyRaw.const 1))

private theorem polyUnit : PolyRaw unit := (PolyRaw.const 4).natMul polyMargin

private theorem polyDate : PolyRaw itemDate :=
  (PolyRaw.length.natMul ((PolyRaw.const 2).natMul polyUnit)).natAdd
    ((PolyRaw.const 2).natMul polyMargin)

private theorem polyIndices : PolyRaw (fun as : List ℕ => List.range' 0 as.length) := by
  refine (PolyRaw.rangeLength (α := ℕ)).congr fun as => ?_
  apply List.ext_getElem <;> simp

private theorem polyTarget : PolyRaw targetWeight := by
  have hbase : PolyRaw (fun p : List ℕ × ℕ => unit p.1 + spacing p.1 * p.2) :=
    (PolyRaw.fst.comp polyUnit).natAdd ((PolyRaw.fst.comp polySpacing).natMul PolyRaw.snd)
  exact ((PolyRaw.listMap polyIndices hbase).comp polySum).natAdd polySum

private theorem polyBudget : PolyRaw budget := by
  have hi : PolyRaw (fun p : List ℕ × ℕ => p.2) := PolyRaw.snd
  have hc : PolyRaw (fun p : List ℕ × ℕ => cap (unit p.1) (spacing p.1) (itemDate p.1) p.2) :=
    (((((PolyRaw.const 2).natMul hi).natAdd (PolyRaw.const 1)).natMul
      (PolyRaw.fst.comp polyUnit)).natAdd (PolyRaw.fst.comp polyDate)).natAdd
        (((PolyRaw.fst.comp polySpacing).natMul hi).natMul hi)
  have hscore := (PolyRaw.listMap
    (f := fun as i => cap (unit as) (spacing as) (itemDate as) i) polyIndices hc).comp polySum
  have hall := PolyRaw.length.natMul (polyUnit.natAdd ((PolyRaw.const 4).natMul polyTarget))
  exact (hall.natAdd polyTarget).natSub hscore

private theorem polyItemJob :
    PolyRaw (fun p : List ℕ × Item =>
      itemJob (unit p.1) (spacing p.1) (itemDate p.1) p.2) := by
  have hi : PolyRaw (fun p : List ℕ × Item => p.2.1) := PolyRaw.snd_fst
  have ha : PolyRaw (fun p : List ℕ × Item => 2 * p.2.2) :=
    (PolyRaw.const 2).natMul PolyRaw.snd_snd
  have hm := (PolyRaw.fst.comp polySpacing).natMul hi
  have hw := ((PolyRaw.fst.comp polyUnit).natAdd hm).natAdd ha
  have hd := (hm.natMul (hi.natAdd (PolyRaw.const 1))).natAdd
    ((((PolyRaw.const 2).natMul hi).natAdd (PolyRaw.const 1)).natMul ha)
  exact ((PolyRaw.const 2).natMul hw).pair ((PolyRaw.fst.comp polyDate).natSub hd)

private theorem itemsFrom_zipIdx (k : ℕ) (as : List ℕ) :
    itemsFrom k as = (as.zipIdx k).flatMap (fun (a, i) => [(i, 0), (i, a)]) := by
  induction as generalizing k with
  | nil => rfl
  | cons a as ih => simp [itemsFrom, List.zipIdx_cons, ih]

private theorem polyJobs : PolyRaw (fun as => jobsOf as (itemsFrom 0 as)) := by
  have hpair : PolyRaw (fun p : List ℕ × (ℕ × ℕ) => [(p.2.2, 0), (p.2.2, p.2.1)]) :=
    (PolyRaw.snd_snd.pair (PolyRaw.const 0)).cons
      (PolyRaw.snd_snd.pair PolyRaw.snd_fst).singleton
  have hitems := (PolyRaw.listFlatMapIdx PolyRaw.id hpair).congr
    (fun as => (itemsFrom_zipIdx 0 as).symm)
  exact PolyRaw.listMap hitems polyItemJob

private theorem polyInstance : PolyRaw instanceOf := by
  have hp : PolyRaw pivot :=
    polyUnit.pair (polyUnit.natAdd ((PolyRaw.const 2).natMul polyTarget))
  exact (hp.cons polyJobs).pair polyBudget

private def rejected : TotalTardinessInstance := ([(1, 0)], 0)

private theorem rejected_infeasible : ¬ TotalTardinessFeasible rejected := by
  rw [rejected, feasible_iff_perm]
  rintro ⟨l, hp, hc⟩
  have hlen := hp.length_eq
  rcases l with _ | ⟨j, _ | ⟨a, l⟩⟩ <;> simp at hlen
  have hj := hp.mem_iff.mp List.mem_cons_self
  have he : j = (1, 0) := by simpa using hj
  subst j
  simp [cost] at hc

private theorem partition_reduces :
    PolyManyOneRed Partition.partitionDec totalTardinessDec := by
  refine ⟨fun x => (bitDecode (α := List ℕ) x).elim (bitEncode rejected)
      (fun a => bitEncode (instanceOf a)), ?_, fun x => ?_⟩
  · have h : IsPolyTime (fun x : List Bool =>
        (bitDecode (α := List ℕ) x).elim rejected instanceOf) :=
      PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
        (polyDecodable_list polyDecodable_nat) polyInstance rejected
    have he : (fun x => bitEncode ((bitDecode (α := List ℕ) x).elim rejected instanceOf)) =
        (fun x => (bitDecode (α := List ℕ) x).elim (bitEncode rejected)
          (fun a => bitEncode (instanceOf a))) := by
      funext x
      cases bitDecode (α := List ℕ) x <;> rfl
    rw [← he]
    exact h.comp polyEncode
  · cases hx : bitDecode (α := List ℕ) x with
    | none => simp [Partition.partitionDec, totalTardinessDec, hx, rejected_infeasible]
    | some as =>
      simp [Partition.partitionDec, totalTardinessDec, hx, correct]

@[expose] public section

/-- **SAT reduces to TOTAL TARDINESS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), TOTAL TARDINESS (1||sum T_j); J. Du and J. Y.-T. Leung, "Minimizing total
tardiness on one machine is NP-hard" (1990). -/
public theorem satDec_polyManyOneRed_totalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec totalTardinessDec := by
  have hSat := Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact (Partition.partition_npComplete.2 _ hSat).trans partition_reduces

end

end MetaMathlibExt.Complexity.NPComplete.TotalTardiness
