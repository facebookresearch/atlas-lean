/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Collatz
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# First coalescence within finite windows of shortened Collatz trajectories
-/

namespace HailstoneWindows
open Finset Function
private def T (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def walk (x : ℕ) : ℕ → ℕ × ℕ × Bool
  | 0 => (x, 0, true)
  | k + 1 =>
    let (y, o, b) := walk x k
    (T y, o + y % 2, b && decide (y ≠ 1))

private lemma path (x k : ℕ) :
    (walk x k).1 = T^[k] x ∧
      (walk x k).2.1 = ∑ j ∈ range k, (T^[j] x) % 2 ∧
        ((walk x k).2.2 = true ↔ ∀ j < k, T^[j] x ≠ 1) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [iterate_succ_apply', sum_range_succ]
    simp only [walk, Bool.and_eq_true, decide_eq_true_eq, ih.1, ih.2.1, ih.2.2]
    simp only [true_and]
    exact
      ⟨fun h j hj => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l | rfl
        · exact h.1 j l
        · exact h.2, fun h => ⟨fun j hj => h j (by omega), h k (by omega)⟩⟩

private lemma ordinary (x k : ℕ) (h : (walk x k).2.2 = true) :
    Nat.collatzIterate (k + (walk x k).2.1) x = (walk x k).1 ∧
      ∀ j < k + (walk x k).2.1, Nat.collatzIterate j x ≠ 1 := by
  induction k with
  | zero => simp [walk, Nat.collatzIterate]
  | succ k ih =>
    let y := (walk x k).1; let o := (walk x k).2.1
    have e : (walk x k).2.2 = true ∧ y ≠ 1 := by
      simpa only [walk, Bool.and_eq_true, decide_eq_true_eq] using h
    have ne : y ≠ 1 := e.2; obtain ⟨a, b⟩ := ih e.1
    change Nat.collatzIterate (k + o) x = y at a
    change Nat.collatzIterate (k + 1 + (o + y % 2)) x = T y ∧ _; by_cases p : y % 2 = 0
    · have eq : k + 1 + (o + y % 2) = k + o + 1 := by omega
      rw [eq, Nat.collatzIterate, a]; refine ⟨by simp [Nat.collatzStep, T, p], ?_⟩
      intro j hj; change j < k + 1 + (o + y % 2) at hj; by_cases l : j < k + o
      · exact b j l
      · rw [show j = k + o by omega, a]; exact ne
    · have eq : k + 1 + (o + y % 2) = (k + o + 1) + 1 := by omega
      have mid : Nat.collatzIterate (k + o + 1) x = 3 * y + 1 := by
        rw [Nat.collatzIterate, a, Nat.collatzStep]; simp [p]
      rw [eq, Nat.collatzIterate, mid]
      refine ⟨by simp [Nat.collatzStep, T, p, show (3 * y + 1) % 2 = 0 by omega], ?_⟩
      intro j hj; change j < k + 1 + (o + y % 2) at hj; by_cases l : j < k + o
      · exact b j l
      · by_cases m : j = k + o
        · rw [m, a]; exact ne
        · rw [show j = k + o + 1 by omega, mid]; omega

private lemma stop (x k o : ℕ) (p : 0 < x) (h : walk x k = (1, o, true)) :
    Nat.collatzStoppingTime x = some (k + o) := by
  have a := (ordinary x k (by rw [h])); rw [h] at a
  change Nat.collatzIterate (k + o) x = 1 ∧ (∀ j < k + o, Nat.collatzIterate j x ≠ 1) at a
  have ex : ∃ j, Nat.collatzIterate j x = 1 := ⟨_, a.1⟩
  simp only [Nat.collatzStoppingTime, p.ne', ite_false, ex, ite_true, Option.some.injEq]
  apply le_antisymm (Nat.sInf_le a.1); apply le_csInf ⟨_, a.1⟩; intro j hj; by_contra! l
  exact a.2 j l hj

private abbrev I :=
  Fin 100

private abbrev J :=
  Fin 13

private def stats : J → ℕ × ℕ × ℕ × ℕ × ℕ :=
  ![(0, 481, 1, 230, 0), (0, 508, 19, 247, 117), (0, 573, 49, 288, 97),
    (0, 592, 10, 300, 443), (0, 836, 21, 454, 252), (1, 351, 1, 146, 0),
    (1, 467, 72, 219, 43), (1, 508, 21, 245, 205), (1, 519, 6, 252, 63),
    (2, 529, 38, 255, 339), (2, 659, 28, 337, 224), (2, 678, 7, 349, 133),
    (2, 846, 27, 455, 52)]

private def labels : Fin 3 → I → J :=
  ![![0, 2, 1, 1, 4, 4, 4, 1, 2, 1, 2, 4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 2, 2, 2, 4, 2, 4,
      2, 2, 2, 3, 1, 4, 2, 2, 2, 2, 2, 1, 1, 4, 1, 4, 2, 2, 2, 3, 1, 2, 2, 2, 1, 1, 3, 3,
      2, 4, 2, 4, 2, 2, 4, 4, 2, 2, 2, 2, 1, 1, 1, 3, 2, 3, 2, 1, 2, 2, 4, 4, 2, 2, 4, 4,
      2, 2, 2, 2, 1, 2, 1, 3, 1, 1, 3, 3, 2, 3, 2, 2],
    ![5, 8, 8, 8, 6, 6, 6, 8, 6, 8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7,
      6, 6, 6, 7, 6, 6, 6, 6, 6, 6, 6, 8, 6, 7, 6, 6, 6, 6, 6, 7, 6, 6, 6, 6, 6, 6, 7, 7,
      6, 6, 6, 6, 6, 6, 7, 7, 7, 6, 6, 6, 6, 6, 6, 7, 6, 7, 6, 6, 6, 6, 6, 6, 7, 6, 7, 7,
      7, 7, 6, 6, 6, 6, 6, 7, 6, 6, 7, 7, 7, 7, 6, 6],
    ![9, 10, 12, 12, 10, 10, 10, 9, 9, 9, 9, 10, 9, 9, 10, 10, 9, 9, 11, 11, 9, 9, 10, 10,
      10, 12, 10, 10, 10, 10, 11, 11, 9, 12, 12, 12, 12, 12, 12, 10, 9, 10, 9, 10, 11, 11,
      11, 10, 9, 9, 9, 9, 9, 9, 9, 9, 12, 10, 12, 9, 12, 12, 10, 10, 12, 9, 9, 9, 9, 9, 9,
      9, 12, 12, 12, 9, 12, 12, 9, 9, 12, 9, 9, 9, 12, 12, 10, 10, 12, 10, 12, 9, 10, 10,
      10, 10, 12, 9, 12, 12]]

private def bases : Fin 3 → ℕ :=
  ![10 ^ 35, 10 ^ 36, 31415926535897932384626433832795028800]

private def window (j : J) :=
  univ.filter (fun i : I => labels ⟨(stats j).1 % 3, by omega⟩ i = j)

private def start (j : J) (i : I) : ℕ :=
  bases ⟨(stats j).1 % 3, by omega⟩ + i

private def sync (j : J) (k : ℕ) : Prop :=
  ∀ i ∈ window j, ∀ z ∈ window j, T^[k] (start j i) = T^[k] (start j z)

private lemma persistent (j : J) (k l : ℕ) (h : k ≤ l) (eq : sync j k) : sync j l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; intro i hi z hz
  rw [add_comm, iterate_add_apply, iterate_add_apply, eq i hi z hz]

private def common : J → ℕ :=
  ![100000000000000000000000000000000000, 3888622213624907395924403,
    621477812265500822677766471, 330272930, 118765205654847255208910,
    1000000000000000000000000000000000000, 132133830788916384335607290267945,
    2435469159524079458759168, 66968283813755523879718278834617, 4021167237769361,
    6282068462155118951227443836, 21665540821022182783000994177747,
    218906018488724350868193909770207]

private def edge : J → I × I :=
  ![(0, 0), (2, 32), (1, 64), (31, 47), (4, 41), (0, 0), (4, 16), (27, 64), (1, 2),
    (0, 7), (1, 22), (18, 30), (2, 72)]

private def valid (b : Fin 3) (i : I) : Bool :=
  let j := labels b i
  let (a, h, _, o, k) := stats j
  decide
    (a = b.val ∧
      walk (bases b + i) h = (1, o, true) ∧ (walk (bases b + i) k).1 = common j)

set_option maxRecDepth 12000 in
private lemma cert0 : ∀ i : I, valid 0 i = true := by decide +kernel

set_option maxRecDepth 12000 in
private lemma cert1 : ∀ i : I, valid 1 i = true := by decide +kernel

set_option maxRecDepth 12000 in
private lemma cert2 : ∀ i : I, valid 2 i = true := by decide +kernel

private lemma verified (b : Fin 3) (i : I) : valid b i = true := by
  fin_cases b <;>
    first
    | exact cert0 i
    | exact cert1 i
    | exact cert2 i

private lemma groupCheck (j : J) :
    (window j).card = (stats j).2.2.1 ∧
      ((stats j).2.2.2.2 ≠ 0 →
        (edge j).1 ∈ window j ∧
          (edge j).2 ∈ window j ∧
            (walk (start j (edge j).1) ((stats j).2.2.2.2 - 1)).1 ≠
              (walk (start j (edge j).2) ((stats j).2.2.2.2 - 1)).1) :=
  by revert j; decide +kernel

private lemma coal (j : J) : IsLeast {k : ℕ | sync j k} (stats j).2.2.2.2 := by
  let k := (stats j).2.2.2.2; let b : Fin 3 := ⟨(stats j).1 % 3, by omega⟩
  have same (i : I) (hi : i ∈ window j) : T^[k] (start j i) = common j := by
    have g := of_decide_eq_true (verified b i)
    change
      (stats (labels b i)).1 = b.val ∧
        walk (bases b + i.val) (stats (labels b i)).2.1 =
            (1, (stats (labels b i)).2.2.2.1, true) ∧
          (walk (bases b + i.val) (stats (labels b i)).2.2.2.2).1 =
            common (labels b i) at g
    have e : labels b i = j := (mem_filter.mp hi).2; rw [e] at g
    exact (path _ _).1.symm.trans g.2.2
  refine ⟨fun i hi z hz => (same i hi).trans (same z hz).symm, ?_⟩; intro t ht
  change sync j t at ht; by_contra! lt; have wit := (groupCheck j).2 (by omega)
  have eq := (persistent j t (k - 1) (by omega) ht) _ wit.1 _ wit.2.1; apply wit.2.2
  rw [(path _ _).1, (path _ _).1]; exact eq

/-- **First coalescence in three finite hailstone windows.**
The shortened map halves an even input and sends an odd input to half
of its triple plus one. Take the one hundred consecutive starts beginning at each of $10^{35}$,
$10^{36}$ and $31415926535897932384626433832795028800$. Group the starts in each window by their
first hitting time at one. For each group the theorem gives its size, its odd-step count before
reaching one, and the first time at which all its members agree. For example, the 38 starts at the
third base that first reach one after 529 steps agree for the first time at step 339. For the
ordinary map, the first hitting time increases by one for each odd step. These assertions concern
only the three windows.

Source: Jeffrey C. Lagarias, [The 3x+1 problem: an overview](https://arxiv.org/pdf/2111.02635#page=7),
§§3.1–3.2, Tables 2.1–2.2, pp. 5–7. The survey gives the shortened
stopping times and frequencies; the synchronous coalescence times and
exact clock conversions are derived here. -/
public theorem coalescence_times_in_three_hundred_element_hailstone_windows :
    let T (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
    let bases : Fin 3 → ℕ := ![10 ^ 35, 10 ^ 36, 31415926535897932384626433832795028800]
    let L : Fin 3 → Fin 100 → Fin 13 :=
      ![![0, 2, 1, 1, 4, 4, 4, 1, 2, 1, 2, 4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 2, 2, 2, 4, 2,
          4, 2, 2, 2, 3, 1, 4, 2, 2, 2, 2, 2, 1, 1, 4, 1, 4, 2, 2, 2, 3, 1, 2, 2, 2, 1, 1,
          3, 3, 2, 4, 2, 4, 2, 2, 4, 4, 2, 2, 2, 2, 1, 1, 1, 3, 2, 3, 2, 1, 2, 2, 4, 4, 2,
          2, 4, 4, 2, 2, 2, 2, 1, 2, 1, 3, 1, 1, 3, 3, 2, 3, 2, 2],
        ![5, 8, 8, 8, 6, 6, 6, 8, 6, 8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
          7, 6, 6, 6, 7, 6, 6, 6, 6, 6, 6, 6, 8, 6, 7, 6, 6, 6, 6, 6, 7, 6, 6, 6, 6, 6, 6,
          7, 7, 6, 6, 6, 6, 6, 6, 7, 7, 7, 6, 6, 6, 6, 6, 6, 7, 6, 7, 6, 6, 6, 6, 6, 6, 7,
          6, 7, 7, 7, 7, 6, 6, 6, 6, 6, 7, 6, 6, 7, 7, 7, 7, 6, 6],
        ![9, 10, 12, 12, 10, 10, 10, 9, 9, 9, 9, 10, 9, 9, 10, 10, 9, 9, 11, 11, 9, 9, 10,
          10, 10, 12, 10, 10, 10, 10, 11, 11, 9, 12, 12, 12, 12, 12, 12, 10, 9, 10, 9, 10,
          11, 11, 11, 10, 9, 9, 9, 9, 9, 9, 9, 9, 12, 10, 12, 9, 12, 12, 10, 10, 12, 9, 9,
          9, 9, 9, 9, 9, 12, 12, 12, 9, 12, 12, 9, 9, 12, 9, 9, 9, 12, 12, 10, 10, 12, 10,
          12, 9, 10, 10, 10, 10, 12, 9, 12, 12]]
    let D : Fin 13 → ℕ × ℕ × ℕ × ℕ × ℕ :=
      ![(0, 481, 1, 230, 0), (0, 508, 19, 247, 117), (0, 573, 49, 288, 97),
        (0, 592, 10, 300, 443), (0, 836, 21, 454, 252), (1, 351, 1, 146, 0),
        (1, 467, 72, 219, 43), (1, 508, 21, 245, 205), (1, 519, 6, 252, 63),
        (2, 529, 38, 255, 339), (2, 659, 28, 337, 224), (2, 678, 7, 349, 133),
        (2, 846, 27, 455, 52)]
    (∀ b i,
        let (a, h, _, o, _) := D (L b i)
        let n := bases b + i.val
        a = b.val ∧
          T^[h] n = 1 ∧
            (∀ k < h, T^[k] n ≠ 1) ∧
              (∑ k ∈ range h, (T^[k] n) % 2) = o ∧
                Nat.collatzStoppingTime n = some (h + o)) ∧
      ∀ j,
        let (a, _, c, _, k) := D j
        let b : Fin 3 := ⟨a % 3, by omega⟩
        let G := univ.filter (fun i : Fin 100 => L b i = j)
        G.card = c ∧
          IsLeast
            {t : ℕ | ∀ i ∈ G, ∀ z ∈ G, T^[t] (bases b + i.val) = T^[t] (bases b + z.val)}
            k := by
  intro _ _ _ _; constructor
  · intro b i; let j := labels b i; let n := HailstoneWindows.bases b + i.val
    let h := (stats j).2.1; let o := (stats j).2.2.2.1
    change (stats j).1 = b.val ∧ HailstoneWindows.T^[h] n = 1 ∧ _ ∧ _ ∧ _
    have g := of_decide_eq_true (verified b i)
    change (stats j).1 = b.val ∧ walk n h = (1, o, true) ∧ _ at g; have facts := path n h
    rw [g.2.1] at facts
    exact
      ⟨g.1, facts.1.symm, facts.2.2.mp rfl, facts.2.1.symm,
        stop n h o
          (Nat.add_pos_left
            ((by decide +kernel : ∀ b : Fin 3, 0 < HailstoneWindows.bases b) b) _)
          g.2.1⟩
  · intro j; exact ⟨(groupCheck j).1, coal j⟩


end HailstoneWindows
