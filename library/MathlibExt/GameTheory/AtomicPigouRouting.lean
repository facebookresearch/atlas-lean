/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CongestionGameSingleton
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic

/-!
# Atomic routing on two parallel links

Profiles distinguish players; the load on the top link forgets their labels. The two counts
need not agree. Costs here are total latency, not mean latency or a nonatomic flow integral.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.10 and Figure 8.12, p. 168. The exercise asks about two units and bottom latency two. The parameter family, exact load tests, counting and optimization formulas, and numerical solution are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.AtomicPigou

open Finset PotentialGame NoRegretDynamics
open MathlibExt.GameTheory.CongestionGame (loadOf)
open scoped NNReal

/-- **Two parallel routes for labelled unit players.**
There are $n$ distinct players, with $n$ any natural number. Each chooses exactly one of two
links. On the top link (`true`) each user pays its integer load; on the other link each pays the
same finite real latency $c\ge 0$, independently of load.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.10, Figure 8.12, p. 168 (two units, bottom latency two). Results for the labelled singleton formulation with general population and constant latency are proved here. -/
noncomputable def game (n : ℕ) (c : ℝ≥0) :
    PotentialGame.CongestionGame (Fin n) Bool (fun _ => Bool) :=
  PotentialGame.CongestionGame.singleton (fun r k => if r then (k : ℝ) else c)

private abbrev topSet {n} (s : Fin n → Bool) := univ.filter fun i => s i = true
private abbrev load {n} (s : Fin n → Bool) := loadOf s true

private lemma players {n} (s : Fin n → Bool) : load s ≤ n := by
  simpa [loadOf] using card_le_univ (topSet s)

private lemma realize {n k : ℕ} (h : k ≤ n) : ∃ s : Fin n → Bool, load s = k := by
  obtain ⟨A, _, ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using h)
  refine ⟨fun i => decide (i ∈ A), ?_⟩
  change (univ.filter (fun i : Fin n => decide (i ∈ A) = true)).card = k
  convert ha using 2; ext; simp

private lemma individual {n} (c : ℝ≥0) (s : Fin n → Bool) (i : Fin n) :
    (game n c).cost i s = if s i then (load s : ℝ) else c := by
  rw [game, PotentialGame.CongestionGame.cost_singleton]; cases s i <;> simp [loadOf]

private lemma enter {n} (s : Fin n → Bool) (i : Fin n) (hi : s i = false) :
    load (Function.update s i true) = load s + 1 := by
  have setEq : topSet (Function.update s i true) = insert i (topSet s) := by
    ext j; by_cases e : j = i
    · subst j; simp [topSet]
    · simp [topSet, e]
  change (topSet _).card = _; rw [setEq, card_insert_of_notMem (by simp [topSet, hi])]; rfl

/-- **Pure equilibrium loads in the atomic Pigou network.**
For $n$ labelled unit players and finite constant bottom latency $c\ge0$, the top link charges
its load $k$ to each user. A profile is a pure Nash equilibrium precisely when $k\le c$ if the
top link is used, and $c\le k+1$ if the bottom link is used. Equality allows a player to be
indifferent; an empty link has no departing player.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.10 and Figure 8.12, p. 168 (equilibrium question for two units at bottom latency two). The characterization for every population and finite nonnegative constant is proved here. -/
theorem equilibrium_iff {n : ℕ} (c : ℝ≥0) (s : Fin n → Bool) :
    IsPureNash (game n c).cost s ↔
      (0 < loadOf s true → (loadOf s true : ℝ) ≤ c) ∧
      (loadOf s true < n → (c : ℝ) ≤ loadOf s true + 1) := by
  constructor
  · intro h; constructor
    · intro hk; obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (topSet s).card from hk)
      have ht := (mem_filter.mp hi).2
      simpa [individual, ht] using h i false
    · intro hk
      have ne : topSet s ≠ univ := (card_lt_iff_ne_univ _).mp (by
        simpa only [Fintype.card_fin, loadOf, topSet] using hk)
      obtain ⟨i, hi⟩ : ∃ i, i ∉ topSet s := by
        by_contra! h; exact ne (eq_univ_iff_forall.mpr h)
      have hb : s i = false := Bool.eq_false_of_not_eq_true fun e =>
        hi (mem_filter.mpr ⟨mem_univ _, e⟩)
      simpa [individual, hb, enter s i hb] using h i true
  · rintro ⟨ht, hb⟩ i r
    by_cases eq : r = s i
    · subst r; simp
    cases top : s i <;> cases r <;>
      simp_all only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true]
    · have hlt : (topSet s).card < Fintype.card (Fin n) := (card_lt_iff_ne_univ _).mpr
        (fun h => (show i ∉ topSet s by simp [topSet, top]) (h ▸ mem_univ _))
      have bot := hb (by simpa only [Fintype.card_fin, loadOf, topSet] using hlt)
      simpa [individual, top, enter s i top] using bot
    · have hpos : 0 < (topSet s).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, top⟩⟩
      simpa [individual, top] using ht hpos

/-- **Total latency at a given top load in atomic Pigou routing.**
For $n$ labelled unit players choosing between a top link that charges its load and a bottom
link that charges a finite constant $c\ge0$, a profile with $k$ top users has total latency
$k^2+(n-k)c$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.10 and Figure 8.12, p. 168 (two-unit total latency question). The formula for arbitrary population, load and finite nonnegative constant is proved here. -/
theorem total_latency {n : ℕ} (c : ℝ≥0) (s : Fin n → Bool) :
    socialCost (game n c).cost s = (loadOf s true : ℝ) ^ 2 + (n - (loadOf s true : ℝ)) * c := by
  have totals := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => s i = true)
  simp only [card_univ, Fintype.card_fin] at totals
  have sum := congrArg (Nat.cast : ℕ → ℝ) totals
  push_cast only [Nat.cast_add] at sum
  simp only [socialCost, individual, sum_ite, sum_const, nsmul_eq_mul]
  change ((topSet s).card : ℝ) * _ + _ * _ = _
  change ((topSet s).card : ℝ) + _ = _ at sum
  change ((topSet s).card : ℝ) * (topSet s).card + _ * _ =
    ((topSet s).card : ℝ) ^ 2 + (n - ((topSet s).card : ℝ)) * c
  rw [← sum]; ring

/-- **Number of labelled two-route profiles with a prescribed top load.**
If each of $n$ distinct unit players chooses one of two links, then for any natural $j$ exactly
$\binom{n}{j}$ profiles send $j$ players to the top link. This is zero if $j>n$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.10 and Figure 8.12, p. 168 (two units of traffic). The labelled-profile multiplicity by top load for general population is proved here. -/
theorem labelled_profile_count (n j : ℕ) :
    Nat.card {t : Fin n → Bool // loadOf t true = j} = n.choose j := by
  let A := (univ : Finset (Fin n)).powersetCard j
  let e : {t : Fin n → Bool // loadOf t true = j} ≃ A := {
    toFun t := ⟨topSet t.val, mem_powersetCard.mpr ⟨subset_univ _, t.property⟩⟩
    invFun a := ⟨fun i => decide (i ∈ a.val), by
      change (univ.filter (fun i => decide (i ∈ a.val) = true)).card = j
      rw [show univ.filter (fun i => decide (i ∈ a.val) = true) = a.val by ext; simp]
      exact (mem_powersetCard.mp a.property).2⟩
    left_inv t := by ext i; simp [topSet]
    right_inv a := by ext i; simp [topSet] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]; simp [A]

private def value (n : ℕ) (c : ℝ) (k : ℕ) := (k : ℝ) ^ 2 + (n - (k : ℝ)) * c

private lemma minimum_iff {n k : ℕ} (c : ℝ) (hk : k ≤ n) :
    (∀ j ≤ n, value n c k ≤ value n c j) ↔
    (0 < k → 2 * (k : ℝ) - 1 ≤ c) ∧ (k < n → c ≤ 2 * (k : ℝ) + 1) := by
  constructor
  · intro h; constructor
    · intro hp; have hl := h (k - 1) (by omega)
      simp only [value, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hl; linarith
    · intro hl; have hp := h (k + 1) (by omega)
      simp only [value, Nat.cast_add_one] at hp; linarith
  · rintro ⟨down, up⟩ j hj
    have factor : value n c j - value n c k = ((j : ℝ) - k) * (j + k - c) := by unfold value; ring
    rcases lt_trichotomy j k with lt | eq | gt
    · have h := down (by omega)
      have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast lt
      linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : (j : ℝ) - k ≤ 0)
        (by linarith : (j : ℝ) + k - c ≤ 0)]
    · simp [eq]
    · have h := up (by omega)
      have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast gt
      linarith [mul_nonneg (by linarith : 0 ≤ (j : ℝ) - k) (by linarith : 0 ≤ (j : ℝ) + k - c)]

/-- **Socially optimal loads and attained minimum latency on two parallel routes.**
For $n$ labelled unit players with finite bottom latency $c\ge0$ and top latency equal to its
load, a profile of top load $k$ minimizes total latency iff $2k-1\le c$ when $k>0$ and
$c\le 2k+1$ when $k<n$. Put $m=\min(n,\lfloor(c+1)/2\rfloor)$. The least cost over labelled
profiles is $m^2+(n-m)c$. The inequalities include both minimizing loads in a tie.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.10 and Figure 8.12, p. 168 (two-unit optimization question). The integer-load characterization, truncation at population size, and attained general cost formula are proved here. -/
theorem optimum {n : ℕ} (c : ℝ≥0) (s : Fin n → Bool) : let k := loadOf s true
    let m := min n ⌊((c : ℝ) + 1) / 2⌋₊
    ((∀ t, socialCost (game n c).cost s ≤ socialCost (game n c).cost t) ↔
      (0 < k → 2 * (k : ℝ) - 1 ≤ c) ∧ (k < n → (c : ℝ) ≤ 2 * k + 1)) ∧
      IsLeast (Set.range (socialCost (game n c).cost)) ((m : ℝ) ^ 2 + (n - (m : ℝ)) * c) := by
  let q := ⌊((c : ℝ) + 1) / 2⌋₊
  let m := min n q
  have val (t : Fin n → Bool) : socialCost (game n c).cost t = value n c (load t) :=
    total_latency c t
  have crit (k : ℕ) (hk : k ≤ n) := minimum_iff c hk
  constructor
  · rw [← crit _ (players s)]
    constructor
    · intro hs j hj; obtain ⟨t, ht⟩ := realize hj
      simpa only [val, ht] using hs t
    · intro hs t; rw [val, val]; exact hs _ (players t)
  · have hm : m ≤ n := min_le_left ..
    have lo := Nat.floor_le (show 0 ≤ ((c : ℝ) + 1) / 2 by positivity)
    have hi := Nat.lt_floor_add_one (((c : ℝ) + 1) / 2)
    change (q : ℝ) ≤ _ at lo; change _ < (q : ℝ) + 1 at hi
    have hmin : ∀ j ≤ n, value n c m ≤ value n c j := (crit m hm).mpr ⟨fun _ => by
      have h : (m : ℝ) ≤ q := by exact_mod_cast (min_le_right n q)
      linarith, fun h => by
      have e : m = q := min_eq_right (by dsimp [m] at h; omega)
      rw [e]; linarith⟩
    obtain ⟨t, ht⟩ := realize hm
    exact ⟨⟨t, (val t).trans (congrArg _ ht)⟩, fun _ ⟨a, ha⟩ => ha ▸ (val a) ▸ hmin _ (players a)⟩

/-- **Two atomic units: optimal latency and all pure equilibrium outcomes.**
Two labelled unit players independently select one of two parallel links. Each user of the top
link pays the number of its users, and each user of the bottom link pays two. The minimum total
latency is three. There are three labelled pure Nash equilibria but only two distinct pairs
(top load, total latency) among them: $(1,3)$ and $(2,4)$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.10 and Figure 8.12, p. 168 (problem statement only). The minimum, labelled count, and exact equilibrium load-cost pairs are proved here. -/
theorem two_unit_outcomes : let G := game 2 2
    IsLeast (Set.range (socialCost G.cost)) 3 ∧
      Nat.card {s : Fin 2 → Bool // IsPureNash G.cost s} = 3 ∧
      (fun s => (loadOf s true, socialCost G.cost s)) '' {s | IsPureNash G.cost s} =
        ({(1, 3), (2, 4)} : Set (ℕ × ℝ)) := by
  have eqv (s : Fin 2 → Bool) : IsPureNash (game 2 2).cost s ↔ load s = 1 ∨ load s = 2 := by
    rw [equilibrium_iff]; have h := players s
    dsimp only [load] at *
    generalize loadOf s true = k at *
    change k ≤ 2 at h
    change _ ↔ k = 1 ∨ k = 2
    interval_cases k <;> norm_num
  have cost (s : Fin 2 → Bool) := total_latency 2 s
  refine ⟨?_, ?_, ?_⟩
  · have h := (optimum (2 : ℝ≥0) (fun _ : Fin 2 => false)).2
    have fl : ⌊(3 / 2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    norm_num [fl] at h; exact h
  · rw [Nat.card_congr (Equiv.subtypeEquivRight eqv), Nat.card_eq_fintype_card]
    decide
  · ext z; constructor
    · rintro ⟨s, hs, rfl⟩
      rcases (eqv s).mp hs with e | e <;> change loadOf s true = _ at e <;>
        norm_num [cost, e]
    · rintro (rfl | rfl)
      · obtain ⟨s, h⟩ := realize (by decide : 1 ≤ 2)
        exact ⟨s, (eqv s).mpr (Or.inl h), by change loadOf s true = 1 at h; norm_num [cost, h]⟩
      · obtain ⟨s, h⟩ := realize (by decide : 2 ≤ 2)
        exact ⟨s, (eqv s).mpr (Or.inr h), by change loadOf s true = 2 at h; norm_num [cost, h]⟩

end MathlibExt.GameTheory.AtomicPigou
