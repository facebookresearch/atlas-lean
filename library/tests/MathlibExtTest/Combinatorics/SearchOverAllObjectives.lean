/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SearchOverAllObjectives

/-!
# Tests for search over all objectives

* Two settings and the values true and false: after zero trials the record is empty for all four
  objectives, and each full record is seen for exactly one objective.
* Three settings: an adaptive strategy, which chooses the second setting from the first value, and
  the fixed order both see each record of two values for exactly two objectives.
* The best value: over the $27$ objectives from three settings to three values, all values seen in
  two trials are at most $1$ for $12$ objectives.
* A closed class: the three objectives on three settings with exactly one true value; the
  adaptive strategy and the fixed order see each record equally often, and both equivalences of the
  characterization apply.
* Classes not closed under permutations: on the four objectives with the distinct values $0, 1, 2$
  whose value at the setting $1$ is not the smallest, two fixed orders see the record $(0, 1, 2)$
  once and never; a class with one objective that is not constant is not closed, and two fixed
  orders see its full record once and never.
* The example with structure: the sizes $4$ and $6$ and the totals $8$, $7$, $12$ and $12$, read off
  the theorem.
* One setting and the empty class.
-/

namespace MathlibExtTest.Combinatorics.SearchOverAllObjectives

open MathlibExt.Combinatorics.SearchOverAllObjectives Finset

/-- A strategy never repeats a setting when, along every objective, its first trials are
distinct as indices below the number of settings. -/
theorem noRepeat_of_fin {X Y : Type*} [Fintype X] {s : List Y → X}
    (h : ∀ f : X → Y, ∀ i j : Fin (Fintype.card X), s (seen s f i) = s (seen s f j) → i = j) :
    NoRepeat s :=
  fun f i j hi hj hij => congrArg Fin.val (h f ⟨i, hi⟩ ⟨j, hj⟩ hij)

/-! ### Two settings -/

/-- The strategy on two settings that tries the second setting first. -/
def backwards : List Bool → Fin 2 := fun l => if l.length = 0 then 1 else 0

/-- **The strategy that tries the second of two settings first never repeats a setting.** -/
theorem backwards_noRepeat : NoRepeat backwards := noRepeat_of_fin (by decide)

/-- **With two settings and the values true and false, after zero trials the record is empty for
all four objectives, and each full record of two values is seen for exactly one objective.** -/
theorem two_settings :
    (univ.filter fun f : Fin 2 → Bool => seen backwards f 0 = []).card = 4 ∧
      ∀ y : List Bool, y.length = 2 →
        (univ.filter fun f : Fin 2 → Bool => seen backwards f 2 = y).card = 1 := by
  refine ⟨by decide, fun y hy => ?_⟩
  rw [(all_objectives backwards_noRepeat (by simp)).1 y hy]
  simp

/-! ### Three settings -/

/-- The adaptive strategy on three settings that tries the first setting, then the second after
a success and the third after a failure, and then the setting left. -/
def adaptive : List Bool → Fin 3
  | [] => 0
  | [b] => if b then 1 else 2
  | b :: _ => if b then 2 else 1

/-- **The adaptive strategy on three settings never repeats a setting.** -/
theorem adaptive_noRepeat : NoRepeat adaptive := noRepeat_of_fin (by decide)

/-- The strategy on three settings that tries them in increasing order. -/
def inOrder : List Bool → Fin 3 := fun l =>
  if l.length = 0 then 0 else if l.length = 1 then 1 else 2

/-- **The strategy that tries three settings in increasing order never repeats a setting.** -/
theorem inOrder_noRepeat : NoRepeat inOrder := noRepeat_of_fin (by decide)

/-- **Over all objectives from three settings to the values true and false, the adaptive
strategy sees each record of two values for exactly two objectives, as the fixed order does.** -/
theorem adaptive_records (y : List Bool) (hy : y.length = 2) :
    (univ.filter fun f : Fin 3 → Bool => seen adaptive f 2 = y).card = 2 ∧
      (univ.filter fun f : Fin 3 → Bool => seen inOrder f 2 = y).card = 2 := by
  rw [(all_objectives adaptive_noRepeat (by simp)).1 y hy,
    (all_objectives inOrder_noRepeat (by simp)).1 y hy]
  simp

/-- **Over all objectives from three settings to the values true and false, the adaptive
strategy sees two successes in its first two trials for exactly two objectives.** -/
theorem adaptive_two_successes :
    (univ.filter fun f : Fin 3 → Bool => seen adaptive f 2 = [true, true]).card = 2 := by
  decide

/-! ### The best value -/

/-- The strategy on three settings with three values that tries the settings in increasing
order. -/
def inOrderThree : List (Fin 3) → Fin 3 := fun l =>
  if l.length = 0 then 0 else if l.length = 1 then 1 else 2

/-- **The strategy that tries three settings with three values in increasing order never repeats
a setting.** -/
theorem inOrderThree_noRepeat : NoRepeat inOrderThree := noRepeat_of_fin (by decide)

/-- **Over the $27$ objectives from three settings to the values $0, 1, 2$, the best value seen
in two trials is at most $1$ for $12$ objectives, a share $4/9 = (2/3)^2$.** -/
theorem best_of_two :
    (univ.filter fun f : Fin 3 → Fin 3 => ∀ v ∈ seen inOrderThree f 2, v ≤ 1).card = 12 := by
  convert best_value inOrderThree_noRepeat (n := 2) (by simp) (1 : Fin 3) using 1
  all_goals decide

/-! ### Classes not closed under permutations -/

/-- **On the four objectives on three settings with the distinct values $0, 1, 2$ whose value at the
setting $1$ is not the smallest, the order $0, 1, 2$ sees the record $(0, 1, 2)$ once, and the order
$1, 0, 2$ never sees it.** -/
theorem unimodal_records :
    let U := univ.filter fun f : Fin 3 → Fin 3 => f.Injective ∧ f 1 ≠ 0
    (U.filter fun f => seen inOrderThree f 3 = [0, 1, 2]).card = 1 ∧
      (U.filter fun f => seen (fun l : List (Fin 3) =>
        if l.length = 0 then (1 : Fin 3) else if l.length = 1 then 0 else 2) f 3 =
          [0, 1, 2]).card = 0 := by
  decide

/-- **A class with one objective that is not constant is not closed under permutations, and two
fixed orders see its full record a different number of times.** -/
theorem single_objective :
    let F : Finset (Fin 2 → Bool) := {fun i => decide (i = 0)}
    ¬ (∀ f ∈ F, ∀ σ : Equiv.Perm (Fin 2), f ∘ σ ∈ F) ∧
      (F.filter fun f => seen (fun l : List Bool => if l.length = 0 then (0 : Fin 2) else 1) f 2 =
          [true, false]).card = 1 ∧
      (F.filter fun f => seen backwards f 2 = [true, false]).card = 0 := by
  intro F
  refine ⟨fun h => ?_, by decide, by decide⟩
  have := h (fun i => decide (i = 0)) (mem_singleton_self _) (Equiv.swap 0 1)
  revert this
  decide

/-! ### A closed class -/

/-- The three objectives on three settings with exactly one true value. -/
def oneTrue : Finset (Fin 3 → Bool) :=
  univ.filter fun f => (univ.filter fun x => f x = true).card = 1

/-- **The objectives on three settings with exactly one true value form a class closed under
permutations of the settings, with three objectives.** -/
theorem oneTrue_closed :
    (∀ f ∈ oneTrue, ∀ σ : Equiv.Perm (Fin 3), f ∘ σ ∈ oneTrue) ∧ oneTrue.card = 3 := by
  decide

/-- **On the three objectives with exactly one true value, the adaptive strategy and the fixed
order see each record of two values for as many objectives, and the record (false, true) for
exactly one.** -/
theorem oneTrue_records :
    (∀ y : List Bool, (oneTrue.filter fun f => seen adaptive f 2 = y).card =
      (oneTrue.filter fun f => seen inOrder f 2 = y).card) ∧
    (oneTrue.filter fun f => seen adaptive f 2 = [false, true]).card = 1 ∧
    (oneTrue.filter fun f => seen inOrder f 2 = [false, true]).card = 1 := by
  refine ⟨fun y => ?_, by decide, by decide⟩
  exact (same_records oneTrue_closed.1 adaptive_noRepeat (by simp) (· = y)).2 inOrder
    inOrder_noRepeat

/-- The strategy on three settings that tries them in decreasing order. -/
def inReverse : List Bool → Fin 3 := fun l =>
  if l.length = 0 then 2 else if l.length = 1 then 1 else 0

/-- **The strategy that tries three settings in decreasing order never repeats a setting.** -/
theorem inReverse_noRepeat : NoRepeat inReverse := noRepeat_of_fin (by decide)

/-- **For the class of the three objectives with exactly one true value, closed under permutations,
the characterization gives equal counts of records of $n \le 3$ values for the adaptive strategy and
the fixed order, and equal counts of full records for the two fixed orders in increasing and in
decreasing order.** -/
theorem oneTrue_closed_iff :
    (∀ n ≤ 3, ∀ y : List Bool, (oneTrue.filter fun f => seen adaptive f n = y).card =
      (oneTrue.filter fun f => seen inOrder f n = y).card) ∧
    ∀ y : List Bool, (oneTrue.filter fun f => seen inOrder f 3 = y).card =
      (oneTrue.filter fun f => seen inReverse f 3 = y).card := by
  refine ⟨fun n hn y => ?_, fun y => ?_⟩
  · exact (closed_iff oneTrue).1.1 oneTrue_closed.1 adaptive inOrder adaptive_noRepeat
      inOrder_noRepeat n (by simpa using hn) y
  · exact (closed_iff oneTrue).2.1 oneTrue_closed.1 inOrder inReverse inOrder_noRepeat
      inReverse_noRepeat (fun l l' h => by simp [inOrder, h])
      (fun l l' h => by simp [inReverse, h]) y

/-- **For the class with one objective that is not constant, which is not closed under
permutations, the characterization shows that not every two fixed orders see each full record for
as many objectives.** -/
theorem single_objective_closed_iff :
    let F : Finset (Fin 2 → Bool) := {fun i => decide (i = 0)}
    ¬ ∀ s s' : List Bool → Fin 2, NoRepeat s → NoRepeat s' →
      (∀ l l' : List Bool, l.length = l'.length → s l = s l') →
      (∀ l l' : List Bool, l.length = l'.length → s' l = s' l') → ∀ y : List Bool,
        (F.filter fun f => seen s f 2 = y).card = (F.filter fun f => seen s' f 2 = y).card := by
  intro F h
  exact single_objective.1 ((closed_iff F).2.2 (by simpa using h))

/-! ### The example with structure -/

/-- **The sizes and totals of the example with structure: the class of the four objectives with
the distinct values $0, 1, 2$ whose value at the setting $1$ is not the smallest and the class of
the six objectives with distinct values, and the totals $8$, $7$, $12$ and $12$ of the trials until
the value $2$ is seen, for the orders $0, 1, 2$ and $1, 0, 2$.** -/
theorem structure_numbers :
    (univ.filter fun f : Fin 3 → Fin 3 => f.Injective ∧ f 1 ≠ 0).card = 4 ∧
      (univ.filter fun f : Fin 3 → Fin 3 => f.Injective).card = 6 ∧
      ∑ f ∈ univ.filter (fun f : Fin 3 → Fin 3 => f.Injective ∧ f 1 ≠ 0),
        ((seen inOrderThree f 3).idxOf 2 + 1) = 8 ∧
      ∑ f ∈ univ.filter (fun f : Fin 3 → Fin 3 => f.Injective ∧ f 1 ≠ 0),
        ((seen (fun l : List (Fin 3) => if l.length = 0 then (1 : Fin 3) else
          if l.length = 1 then 0 else 2) f 3).idxOf 2 + 1) = 7 ∧
      ∑ f ∈ univ.filter (fun f : Fin 3 → Fin 3 => f.Injective),
        ((seen inOrderThree f 3).idxOf 2 + 1) = 12 ∧
      ∑ f ∈ univ.filter (fun f : Fin 3 → Fin 3 => f.Injective),
        ((seen (fun l : List (Fin 3) => if l.length = 0 then (1 : Fin 3) else
          if l.length = 1 then 0 else 2) f 3).idxOf 2 + 1) = 12 :=
  let h := structure_helps
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-! ### One setting and the empty class -/

/-- The only strategy on one setting. -/
def onlyOne : List Bool → Fin 1 := fun _ => 0

/-- **On one setting the only strategy never repeats a setting, and over the two objectives each
record of one value is seen for exactly one objective.** -/
theorem one_setting (b : Bool) :
    NoRepeat onlyOne ∧ (univ.filter fun f : Fin 1 → Bool => seen onlyOne f 1 = [b]).card = 1 := by
  have h : NoRepeat onlyOne := noRepeat_of_fin (by decide)
  refine ⟨h, ?_⟩
  refine ((all_objectives h (n := 1) (by simp)).1 [b] rfl).trans ?_
  simp

/-- **The empty class is closed under permutations of the settings, and every strategy sees each
record for no objective of it.** -/
theorem empty_class (s : List Bool → Fin 2) (n : ℕ) (y : List Bool) :
    (∀ f ∈ (∅ : Finset (Fin 2 → Bool)), ∀ σ : Equiv.Perm (Fin 2), f ∘ σ ∈ (∅ : Finset _)) ∧
      ((∅ : Finset (Fin 2 → Bool)).filter fun f => seen s f n = y).card = 0 := by
  simp

end MathlibExtTest.Combinatorics.SearchOverAllObjectives
