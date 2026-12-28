/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.CoalitionCounts
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Include–exclude recurrence for coalition counts

`CoalitionCounts.coalitionCount_include_exclude_recurrence` identifies each prefix table
with the counts by weight and size for the listed players. Splitting the powerset on
membership of the next player allows zero weights. The theorem also proves agreement
up to a weight cutoff and evaluates the examples with weights `(4, 2, 1)` and `(1, 1, 1)`.
-/

@[expose] public section

open scoped BigOperators

namespace CoalitionCounts

/-- One include–exclude dynamic-programming step with new-player weight `a`:
coalitions excluding the new player keep their count `F x c`, while coalitions
including that player are counted by deleting the player (weight `a`, one member). -/
public def includeExcludeStep (a : ℕ) (F : ℕ → ℕ → ℕ) (x c : ℕ) : ℕ :=
  if a ≤ x ∧ 1 ≤ c then F x c + F (x - a) (c - 1) else F x c

/-- The dynamic-programming table after processing $k$ players of weights
$a(0), \ldots, a(k - 1)$. The boundary table counts the empty coalition once. -/
public def includeExcludeTable (a : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun x c => if x = 0 ∧ c = 0 then 1 else 0)
    (fun k table => includeExcludeStep (a k) table) k

/-- The truncated table: at every step only the entries with $x \le B$ are computed
(entries with $B < x$ are left at $0$). -/
public def includeExcludeTableTrunc (a : ℕ → ℕ) (B : ℕ) (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun x c => if x = 0 ∧ c = 0 then 1 else 0)
    (fun k table x c => if x ≤ B then includeExcludeStep (a k) table x c else 0) k

/-- The first `k` players of the listing `j`. -/
public def listedPlayers {n : ℕ} (j : ℕ → Fin n) (k : ℕ) : Finset (Fin n) :=
  Finset.image j (Finset.range k)

/-- `j` lists the players other than `i` exactly once: its first `n - 1` values
avoid `i`, cover every other player, and are pairwise distinct. -/
public def IsPlayerListing {n : ℕ} (i : Fin n) (j : ℕ → Fin n) : Prop :=
  (∀ t : ℕ, t < n - 1 → j t ≠ i) ∧
    (∀ s ∈ Finset.univ.erase i, ∃ t : ℕ, t < n - 1 ∧ j t = s) ∧
    ∀ t₁ t₂ : ℕ, t₁ < n - 1 → t₂ < n - 1 → j t₁ = j t₂ → t₁ = t₂

private def countOn {n : ℕ} (w : Fin n → ℕ) (P : Finset (Fin n)) (x c : ℕ) : ℕ :=
  (P.powerset.filter (fun S => S.card = c ∧ ∑ s ∈ S, w s = x)).card

private lemma countOn_empty {n : ℕ} (w : Fin n → ℕ) :
    countOn w ∅ = fun x c => if x = 0 ∧ c = 0 then 1 else 0 := by
  funext x c
  simp [countOn, Finset.filter_singleton, eq_comm, and_comm]
  split <;> rfl

private lemma countOn_insert {n : ℕ} (w : Fin n → ℕ) {P : Finset (Fin n)} {p : Fin n}
    (hp : p ∉ P) : countOn w (insert p P) = includeExcludeStep (w p) (countOn w P) := by
  funext x c
  unfold includeExcludeStep countOn
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_powerset_insert hp,
    ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  split
  · apply congrArg (_ + ·)
    conv_rhs => rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S hS
    have h := Finset.notMem_mono (Finset.mem_powerset.mp hS) hp
    rw [Finset.card_insert_of_notMem h, Finset.sum_insert h]
    split <;> split <;> omega
  · apply Nat.add_eq_left.mpr
    apply Finset.sum_eq_zero
    intro S hS
    have h := Finset.notMem_mono (Finset.mem_powerset.mp hS) hp
    rw [Finset.card_insert_of_notMem h, Finset.sum_insert h, ite_eq_right (by omega)]

private lemma table_prefix {n : ℕ} (w : Fin n → ℕ) {i : Fin n} {j : ℕ → Fin n}
    (hj : IsPlayerListing i j) (k : ℕ) (hk : k ≤ n - 1) :
    includeExcludeTable (fun t => w (j t)) k = countOn w (listedPlayers j k) := by
  induction k with
  | zero =>
    rw [show listedPlayers j 0 = ∅ by simp [listedPlayers], countOn_empty]
    rfl
  | succ k ih =>
    have fresh : j k ∉ listedPlayers j k := by
      intro h
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp h
      have htk := Finset.mem_range.mp ht
      exact htk.ne (hj.2.2 t k (by omega) hk heq)
    have next : listedPlayers j (k + 1) = insert (j k) (listedPlayers j k) := by
      rw [listedPlayers, Finset.range_add_one, Finset.image_insert, listedPlayers]
    rw [next, countOn_insert w fresh, ← ih (by omega)]
    rfl

private lemma table_full {n : ℕ} (w : Fin n → ℕ) {i : Fin n} {j : ℕ → Fin n}
    (hj : IsPlayerListing i j) (x c : ℕ) :
    includeExcludeTable (fun t => w (j t)) (n - 1) x c = coalitionCount w i x c := by
  have hall : listedPlayers j (n - 1) = Finset.univ.erase i := by
    ext s
    simp only [listedPlayers, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Finset.mem_erase.mpr ⟨hj.1 t ht, Finset.mem_univ _⟩
    · exact hj.2.1 s
  rw [table_prefix w hj _ le_rfl, hall]
  exact ((coalitionCount_spec.1 n w i).1 x c).1.symm

private lemma step_agree (B a : ℕ) (F G : ℕ → ℕ → ℕ)
    (h : ∀ x c : ℕ, x ≤ B → F x c = G x c) (x c : ℕ) (hx : x ≤ B) :
    includeExcludeStep a F x c = includeExcludeStep a G x c := by
  unfold includeExcludeStep
  rw [h x c hx, h (x - a) (c - 1) ((Nat.sub_le x a).trans hx)]

private lemma trunc_agree (a : ℕ → ℕ) (B k x c : ℕ) (hx : x ≤ B) :
    includeExcludeTableTrunc a B k x c = includeExcludeTable a k x c := by
  induction k generalizing x c with
  | zero => rfl
  | succ k ih =>
    change (if x ≤ B then includeExcludeStep (a k) (includeExcludeTableTrunc a B k) x c
      else 0) = includeExcludeStep (a k) (includeExcludeTable a k) x c
    rw [ite_eq_left hx]
    exact step_agree B (a k) _ _ ih x c hx

private lemma first_step (a x c : ℕ) :
    includeExcludeStep a (fun y d => if y = 0 ∧ d = 0 then 1 else 0) x c =
      (if (x = 0 ∧ c = 0) ∨ (x = a ∧ c = 1) then 1 else 0) := by
  grind [includeExcludeStep]

private lemma first_two_steps (x c : ℕ) :
    includeExcludeStep 2
        (includeExcludeStep 4 (fun y d => if y = 0 ∧ d = 0 then 1 else 0)) x c =
      (if (x = 0 ∧ c = 0) ∨ (x = 2 ∧ c = 1) ∨ (x = 4 ∧ c = 1) ∨
          (x = 6 ∧ c = 2) then 1 else 0) := by
  rw [includeExcludeStep, first_step, first_step]
  grind

/-- Include–exclude recurrence for coalition counts by size and weight. The tables
`includeExcludeTable a` are defined by the boundary condition (the `(0, 0)` entry
is `1`, all others `0`) and the include–exclude step. For every listing `j` of the
players other than `i`, put `a t = w (j t)`. For `0 ≤ k ≤ n - 1`, the table after
`k` steps counts coalitions of the first `k` listed players by weight and size; at
`k = n - 1` it is `coalitionCount w i`. Truncation: entries with `x ≤ B` after one
step are determined by entries with `x ≤ B` before it, hence the truncated iteration
agrees with the full tables on `x ≤ B` and recovers `coalitionCount w i` there. The
final conjuncts give the examples: weights `(4, 2, 1)` processed in this order yield
one coalition each at `(0, 0)`, `(1, 1)`, `(2, 1)`, `(3, 2)`, `(4, 1)`, `(5, 2)`,
`(6, 2)`, `(7, 3)`; for weights `(1, 1, 1)` every excluded player gives
`H(0, 0) = 1`, `H(1, 1) = 2`, `H(2, 2) = 1`. Weights may be zero: the excluding
and including cases are disjoint even then.

Source: Staudacher et al., *Computing power indices for weighted voting games
via dynamic programming*, Operations Research and Decisions 31(2) (2021), §3,
Theorem 2 and Example 3 (p. 129),
https://real.mtak.hu/138847/1/157620-20published.pdf — the positive-weight prefix
recurrence and the `(4, 2, 1)` example.

Source: T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices
of weighted majority games*, Journal of the Operations Research Society of
Japan 43(1) (2000), §2 (p. 72) and §5.2 (pp. 78–79),
https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf — nonnegative
weights and the update by equal-weight classes below the quota. These passages do not
state the one-step agreement for arbitrary input tables and cutoffs, or the separate
`(1, 1, 1)` example. -/
public theorem coalitionCount_include_exclude_recurrence :
    (∀ (a : ℕ → ℕ) (x c : ℕ),
      includeExcludeTable a 0 x c = (if x = 0 ∧ c = 0 then 1 else 0) ∧
      ∀ k : ℕ,
        includeExcludeTable a (k + 1) x c =
          (if a k ≤ x ∧ 1 ≤ c
           then includeExcludeTable a k x c +
             includeExcludeTable a k (x - a k) (c - 1)
           else includeExcludeTable a k x c)) ∧
    (∀ (n : ℕ) (w : Fin n → ℕ) (i : Fin n) (j : ℕ → Fin n),
      IsPlayerListing i j →
        (∀ k : ℕ, k ≤ n - 1 →
          ∀ x c : ℕ,
            includeExcludeTable (fun t => w (j t)) k x c =
              (((listedPlayers j k).powerset).filter
                (fun S => S.card = c ∧ ∑ s ∈ S, w s = x)).card) ∧
        ∀ x c : ℕ,
          includeExcludeTable (fun t => w (j t)) (n - 1) x c =
            coalitionCount w i x c) ∧
    (∀ (B a₀ : ℕ) (F G : ℕ → ℕ → ℕ),
      (∀ x c : ℕ, x ≤ B → F x c = G x c) →
        ∀ x c : ℕ, x ≤ B → includeExcludeStep a₀ F x c = includeExcludeStep a₀ G x c) ∧
    (∀ (a : ℕ → ℕ) (B k x c : ℕ),
      x ≤ B → includeExcludeTableTrunc a B k x c = includeExcludeTable a k x c) ∧
    (∀ (n : ℕ) (w : Fin n → ℕ) (i : Fin n) (j : ℕ → Fin n) (B : ℕ),
      IsPlayerListing i j →
        ∀ x c : ℕ,
          x ≤ B →
            includeExcludeTableTrunc (fun t => w (j t)) B (n - 1) x c =
              coalitionCount w i x c) ∧
    (let a : ℕ → ℕ := fun t => if t = 0 then 4 else if t = 1 then 2 else 1
     ∀ x c : ℕ,
       includeExcludeTable a 3 x c =
         (if (x = 0 ∧ c = 0) ∨ (x = 1 ∧ c = 1) ∨ (x = 2 ∧ c = 1) ∨
             (x = 3 ∧ c = 2) ∨ (x = 4 ∧ c = 1) ∨ (x = 5 ∧ c = 2) ∨
             (x = 6 ∧ c = 2) ∨ (x = 7 ∧ c = 3) then 1 else 0)) ∧
    (let w : Fin 3 → ℕ := fun _ => 1
     ∀ (i : Fin 3) (x c : ℕ),
       coalitionCount w i x c =
         (if x = 0 ∧ c = 0 then 1 else if x = 1 ∧ c = 1 then 2
          else if x = 2 ∧ c = 2 then 1 else 0)) := by
  refine ⟨fun _ _ _ => ⟨rfl, fun _ => rfl⟩, ?_, step_agree, trunc_agree, ?_, ?_, ?_⟩
  · intro n w i j hj
    exact ⟨fun k hk x c => congrFun (congrFun (table_prefix w hj k hk) x) c,
      table_full w hj⟩
  · intro n w i j B hj x c hx
    rw [trunc_agree _ _ _ _ _ hx, table_full w hj]
  · intro a x c
    change includeExcludeStep 1 (includeExcludeStep 2
      (includeExcludeStep 4 (fun y d => if y = 0 ∧ d = 0 then 1 else 0))) x c = _
    rw [includeExcludeStep, first_two_steps, first_two_steps]
    grind (splits := 20)
  · intro w i x c
    have hcard : (Finset.univ.erase i).card = 2 := by
      simp [Finset.card_erase_of_mem]
    obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp hcard
    rw [((coalitionCount_spec.1 3 w i).1 x c).1]
    change countOn w (Finset.univ.erase i) x c = _
    rw [heq, countOn_insert w (show p ∉ ({q} : Finset (Fin 3)) by simp [hpq])]
    have hq : countOn w {q} = includeExcludeStep 1 (countOn w ∅) :=
      countOn_insert w (Finset.notMem_empty q)
    rw [hq, countOn_empty]
    rw [includeExcludeStep, first_step, first_step]
    dsimp [w]
    grind

end CoalitionCounts
