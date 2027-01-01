/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyAdviceKernels
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import Mathlib.Data.Fintype.BigOperators
import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.HomDensity
import Mathlib.Tactic

/-!
# Choosing coordinates of a short answer

Conditioning a mask on one input bit gives two output distributions. A good coordinate
is one where the sum of the larger fiber sizes is close to the size of the mask space.
-/

@[expose] public section

namespace Cslib.Complexity.AndCompression

open Finset PolynomialEncoding

/-- Binary words with a specified length. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Number of input words queried at output length `m`. -/
def width (m : ℕ) := 128 * (m + 1)

/-- Input length `n` and answer length `m`, with one input per mask bit. -/
abbrev Table (n m : ℕ) := (Fin (width m) → Word n) → Word (width m) → Word m

/-- A tuple of inputs and the coordinate at which to substitute the query. -/
abbrev Slot (n m : ℕ) := (Fin (width m) → Word n) × Fin (width m)

variable {n m : ℕ}

/-- Substitute the query at the chosen position, forcing that mask bit to `b`. -/
def probe (A : Table n m) (s : Slot n m) (x : Word n) (b : Bool) (r : Word (width m)) :=
  A (Function.update s.1 s.2 x) (Function.update r s.2 b)

open Classical in
/-- The preimage of `y` in a finite domain. -/
noncomputable def fiber {R Y : Type} [Fintype R] (f : R → Y) (y : Y) :=
  univ.filter fun r => f r = y

/-- A bound on the sum of maximum fiber counts for the two forced bits. -/
def Close {t m : ℕ} (f : Bool → Word t → Word m) : Prop :=
  8 * (∑ y, max (fiber (f false) y).card (fiber (f true) y).card) ≤ 9 * 2 ^ t

/-- For every tuple of `width m` inputs of length `n` all accepted by `L`, replace any one
entry by an `n`-bit input rejected by `L`. For any two masks, equal probe outputs of `A` imply
equal bits forced at the replaced position. -/
def Separates (L : DecisionProblem) (A : Table n m) : Prop :=
  ∀ s : Slot n m, (∀ i, L (List.ofFn (s.1 i))) → ∀ x : Word n, ¬ L (List.ofFn x) →
    ∀ b b' r r', probe A s x b r = probe A s x b' r' → b = b'

/-- An upper bound on the number of all-positive slots in the cover. -/
def budget (n m : ℕ) := width m * (n + 1)

/-- The natural-count case of `MathlibExt.Combinatorics.SimpleGraph.GraphLimits.sum_sum_update`. -/
private theorem sum_update {t : ℕ} {U : Type} [Fintype U] (i : Fin t) (P : (Fin t → U) → ℕ) :
    (∑ r : Fin t → U, ∑ a, P (Function.update r i a)) = Fintype.card U * ∑ r, P r := by
  exact_mod_cast MathlibExt.Combinatorics.SimpleGraph.GraphLimits.sum_sum_update
    (fun r => (P r : ℝ)) i

private theorem votes {t : ℕ} (g : Word t → Word m) (i : Fin t) :
    ∃ p : Word m → Bool,
      (∑ y, max (fiber (fun r => g (Function.update r i false)) y).card
        (fiber (fun r => g (Function.update r i true)) y).card) =
        2 * #{r | p (g r) = r i} := by
  let G := fun b r => g (Function.update r i b)
  let p := fun y => decide ((fiber (G false) y).card ≤ (fiber (G true) y).card)
  let P := fun r => if p (g r) = r i then 1 else 0
  have he (y : Word m) : max (fiber (G false) y).card (fiber (G true) y).card =
      ∑ b, if p y = b then (fiber (G b) y).card else 0 := by
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    by_cases h : (fiber (G false) y).card ≤ (fiber (G true) y).card
    · simp [p, h]
    · simp [p, h, max_eq_left (le_of_not_ge h)]
  have hG (b : Bool) : (∑ y, if p y = b then (fiber (G b) y).card else 0) =
      ∑ r, P (Function.update r i b) := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := G b)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun y _ => ?_
    rw [show univ.filter (fun r => G b r = y) = fiber (G b) y by ext; simp [fiber]]
    have hh (r) (hr : r ∈ fiber (G b) y) : P (Function.update r i b) =
        if p y = b then 1 else 0 := by
      unfold P
      have hr' : G b r = y := by simpa [fiber] using hr
      rw [Function.update_self, show g (Function.update r i b) = y from hr']
    rw [sum_congr rfl hh]
    split <;> simp
  refine ⟨p, ?_⟩
  change (∑ y, max (fiber (G false) y).card (fiber (G true) y).card) = _
  simp_rw [he]
  rw [sum_comm]
  simp_rw [hG]
  rw [sum_comm, sum_update, Fintype.card_bool, card_filter]

private theorem tangent (a k : ℕ) :
    (5 / 4 : ℚ) ^ k * (1 + ((a : ℚ) - k) / 5) ≤ (5 / 4 : ℚ) ^ a := by
  rcases le_total k a with h | h
  · induction a, h using Nat.le_induction with
    | base => simp
    | succ a h ih =>
      have hk := pow_le_pow_right₀ (show (1 : ℚ) ≤ 5 / 4 by norm_num) h
      rw [pow_succ]
      push_cast
      linarith [show 0 ≤ (5 / 4 : ℚ) ^ k by positivity]
  · induction k, h using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      have hak : (a : ℚ) ≤ k := by exact_mod_cast h
      rw [pow_succ]
      push_cast
      nlinarith [mul_nonneg (show (0 : ℚ) ≤ (5 / 4 : ℚ) ^ k by positivity) (sub_nonneg.mpr hak)]

private def score {t : ℕ} (v r : Word t) := #{i | v i = r i}

private theorem score_sum {t : ℕ} (v : Word t) :
    (∑ r : Word t, (5 / 4 : ℚ) ^ score v r) = (9 / 4) ^ t := by
  let W (i : Fin t) (b : Bool) := if v i = b then (5 / 4 : ℚ) else 1
  have he (r : Word t) : (5 / 4 : ℚ) ^ score v r = ∏ i, W i (r i) := by
    simp [W, prod_ite, score, div_pow]
  have hW (i) : (∑ b, W i b) = 9 / 4 := by
    rw [Fintype.sum_bool]
    unfold W
    cases v i <;> norm_num
  simp_rw [he, ← Fintype.prod_sum, hW]
  simp [div_pow]

private theorem score_bound {t : ℕ} (ht : t = width m) (g : Word t → Word m)
    (p : Word m → Word t) :
    (∑ r, score (p (g r)) r) < 72 * (m + 1) * 2 ^ t := by
  let a := fun r => score (p (g r)) r
  let k := 72 * (m + 1)
  by_contra! hh
  have hl : (k : ℚ) * 2 ^ t ≤ ∑ r, (a r : ℚ) := by exact_mod_cast hh
  have hc : (Fintype.card (Word t) : ℚ) = 2 ^ t := by simp [Word]
  have hu : (∑ r, (5 / 4 : ℚ) ^ a r) ≤ 2 ^ m * (9 / 4) ^ t := by
    calc
      _ ≤ ∑ r : Word t, ∑ y : Word m, (5 / 4 : ℚ) ^ score (p y) r := by
        apply sum_le_sum
        intro r _
        exact single_le_sum (f := fun y => (5 / 4 : ℚ) ^ score (p y) r)
          (fun _ _ => by positivity) (mem_univ (g r))
      _ = _ := by rw [sum_comm]; simp [score_sum, Word]
  have hb : (5 / 4 : ℚ) ^ k * 2 ^ t ≤ 2 ^ m * (9 / 4) ^ t := by
    refine le_trans ?_ (le_trans (sum_le_sum (s := univ) (fun r _ => tangent (a r) k)) hu)
    rw [← mul_sum, sum_add_distrib, ← sum_div, sum_sub_distrib]
    simp only [sum_const, card_univ, nsmul_eq_mul, hc, mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hr : (2 : ℚ) * (9 / 8) ^ 128 < (5 / 4) ^ 72 := by norm_num
  have hpow := pow_lt_pow_left₀ hr (by positivity) (Nat.succ_ne_zero m)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have heq : (9 / 4 : ℚ) ^ t = (9 / 8) ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  rw [heq, ← mul_assoc] at hb
  apply not_le_of_gt hpow
  change (5 / 4 : ℚ) ^ k ≤ 2 ^ (m + 1) * (9 / 8) ^ width m
  rw [← ht]
  exact le_trans (le_of_mul_le_mul_right hb (by positivity))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))

private theorem close_coord (g : Word (width m) → Word m) :
    ∃ i : Fin (width m), Close (fun b r => g (Function.update r i b)) := by
  choose p hp using votes g
  by_contra! hn
  have hf (i : Fin (width m)) : 9 * 2 ^ width m ≤ 16 * #{r | p i (g r) = r i} := by
    have h := hn i
    unfold Close at h
    rw [hp] at h
    omega
  have hh := sum_le_sum (s := univ) (fun i _ => hf i)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at hh
  have he : (∑ i, #{r | p i (g r) = r i}) = ∑ r, score (fun i => p i (g r)) r := by
    simp only [score, card_filter]
    rw [sum_comm]
  rw [he] at hh
  have hbad := score_bound rfl g (fun y i => p i y)
  unfold width at hh hbad
  linarith

open Classical in
private theorem many_updates {U : Type} [Fintype U] [Nonempty U] {t : ℕ} (ht : 0 < t)
    (P : (Fin t → U) → Fin t → Prop) (hp : ∀ u, ∃ i, P u i) :
    ∃ u i, Fintype.card U ≤ t * #{x | P (Function.update u i x) i} := by
  let : NeZero t := ⟨ht.ne'⟩
  let val := fun z : (Fin t → U) × Fin t => #{x | P (Function.update z.1 z.2 x) z.2}
  obtain ⟨⟨u,i⟩, _, hmax⟩ := exists_max_image univ val univ_nonempty
  refine ⟨u, i, ?_⟩
  have he (j : Fin t) : (∑ v, val (v, j)) =
      Fintype.card U * ∑ v, if P v j then 1 else 0 := by
    simp only [val, card_filter]
    exact sum_update j (fun w => if P w j then 1 else 0)
  have hl (v) : 1 ≤ ∑ j, if P v j then 1 else 0 := by
    obtain ⟨j, hj⟩ := hp v
    exact le_trans (by simp [hj]) (single_le_sum (f := fun l => if P v l then 1 else (0 : ℕ))
      (fun _ _ => Nat.zero_le _) (mem_univ j))
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Fin t → U))
  calc
    _ = Fintype.card U * ∑ _ : Fin t → U, (1 : ℕ) := by simp
    _ ≤ Fintype.card U * ∑ v, ∑ j, if P v j then 1 else 0 := by
      exact Nat.mul_le_mul_left _ (sum_le_sum fun v _ => hl v)
    _ = ∑ j, ∑ v, val (v, j) := by rw [sum_comm, mul_sum]; simp_rw [he]
    _ ≤ ∑ _j : Fin t, ∑ _v : Fin t → U, val (u, i) := by
      exact sum_le_sum fun j _ => sum_le_sum fun v _ => hmax (v, j) (mem_univ _)
    _ = _ := by simp [val, mul_comm, mul_left_comm]

/-- A polynomial list of positive tuples covers every positive input by a close slot. -/
theorem exists_cover (L : DecisionProblem) (A : Table n m) :
    ∃ S : List (Slot n m), S.length ≤ budget n m ∧
      (∀ s ∈ S, ∀ i, L (List.ofFn (s.1 i))) ∧
      ∀ x : Word n, L (List.ofFn x) → ∃ s ∈ S, Close (probe A s x) := by
  classical
  let t := width m
  have ht : 0 < t := by unfold t width; positivity
  let Yes := fun x : Word n => L (List.ofFn x) = true
  have cut (Y : Finset (Word n)) (hy : Y.Nonempty) (hpos : ∀ x ∈ Y, Yes x) :
      ∃ s : Slot n m, (∀ i, Yes (s.1 i)) ∧
        (t + 1) * #{x ∈ Y | ¬ Close (probe A s x)} ≤ t * Y.card := by
    let : Nonempty Y := hy.to_subtype
    let P := fun (u : Fin t → Y) (i : Fin t) =>
      Close (fun b r => A (fun j => (u j).val) (Function.update r i b))
    obtain ⟨u, i, hi⟩ := many_updates ht P (fun u => close_coord (A fun j => (u j).val))
    let s : Slot n m := (fun j => (u j).val, i)
    refine ⟨s, fun j => hpos _ (u j).property, ?_⟩
    have hc : #{x | P (Function.update u i x) i} ≤ #{x ∈ Y | Close (probe A s x)} := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro x hx
      refine mem_filter.mpr ⟨x.property, ?_⟩
      have he : Function.update s.1 s.2 x.val = (fun j => (Function.update u i x j).val) := by
        funext j
        by_cases h : j = i
        · subst j; simp [s]
        · simp [s, Function.update_of_ne h]
      unfold probe
      rw [he]
      exact (mem_filter.mp hx).2
    rw [Fintype.card_coe] at hi
    have hb := hi.trans (Nat.mul_le_mul_left _ hc)
    have he := card_filter_add_card_filter_not (s := Y) (fun x => Close (probe A s x))
    nlinarith
  have cover (j : ℕ) (Y : Finset (Word n)) (hy : ∀ x ∈ Y, Yes x) :
      ∃ (S : List (Slot n m)) (Z : Finset (Word n)), S.length ≤ j ∧
        (∀ s ∈ S, ∀ i, Yes (s.1 i)) ∧ (t + 1) ^ j * Z.card ≤ t ^ j * Y.card ∧
        ∀ x ∈ Y, x ∉ Z → ∃ s ∈ S, Close (probe A s x) := by
    induction j generalizing Y with
    | zero => exact ⟨[], Y, by simp⟩
    | succ j ih =>
      by_cases h : Y.Nonempty
      · obtain ⟨s, hs, hc⟩ := cut Y h hy
        let U := Y.filter fun x => ¬ Close (probe A s x)
        obtain ⟨S, Z, hS, hp, hz, hu⟩ := ih U (fun x hx => hy x (mem_filter.mp hx).1)
        refine ⟨s :: S, Z, by simpa using hS, List.forall_mem_cons.mpr ⟨hs, hp⟩, ?_, ?_⟩
        · calc
            _ = (t + 1) * ((t + 1) ^ j * Z.card) := by ring
            _ ≤ (t + 1) * (t ^ j * U.card) := Nat.mul_le_mul_left _ hz
            _ = t ^ j * ((t + 1) * U.card) := by ring
            _ ≤ t ^ j * (t * Y.card) := Nat.mul_le_mul_left _ hc
            _ = _ := by ring
        · intro x hx hn
          by_cases ha : Close (probe A s x)
          · exact ⟨s, List.mem_cons_self, ha⟩
          · obtain ⟨r, hr, hclose⟩ := hu x (mem_filter.mpr ⟨hx, ha⟩) hn
            exact ⟨r, List.mem_cons_of_mem _ hr, hclose⟩
      · rw [not_nonempty_iff_eq_empty.mp h]
        exact ⟨[], ∅, by simp⟩
  let Y := univ.filter Yes
  obtain ⟨S, Z, hS, hp, hz, hcov⟩ := cover (budget n m) Y (fun _ h => (mem_filter.mp h).2)
  refine ⟨S, hS, hp, fun x hx => hcov x (mem_filter.mpr ⟨mem_univ _, hx⟩) ?_⟩
  intro hxZ
  have he : 2 * t ^ t ≤ (t + 1) ^ t := by
    have hb := pow_add_mul_le_add_pow (Nat.zero_le t) (Nat.zero_le (2 * t + 1)) t
    rw [Nat.cast_id, mul_one, ← pow_succ', Nat.sub_add_cancel ht, ← two_mul] at hb
    exact hb
  have hY : Y.card < 2 ^ (n + 1) := by
    have := card_le_univ Y
    simp [Word] at this
    rw [pow_succ]
    have : 0 < 2 ^ n := by positivity
    omega
  have hj : budget n m = t * (n + 1) := rfl
  have hpos : 0 < t ^ budget n m := pow_pos ht _
  apply (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left hY hpos))
  calc
    _ = (2 * t ^ t) ^ (n + 1) := by rw [hj, pow_mul, mul_pow, mul_comm]
    _ ≤ ((t + 1) ^ t) ^ (n + 1) := Nat.pow_le_pow_left he _
    _ = (t + 1) ^ budget n m := by rw [hj, pow_mul]
    _ ≤ _ := (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨x, hxZ⟩)).trans hz

/-- There exist a single polynomial `p` over the naturals and a single raw polynomial-time
evaluator `run` such that for each input length `n` there exist an output length
`m ≤ p.eval n` and a table `A : Table n m` separating `L`. For each slot `s` there exists
one advice tape of length at most `p.eval n` with which `run` computes `probe A s x b r`
for every query `x`, forced bit `b` and mask `r`, using lists of bits for words. -/
def Compressible (L : DecisionProblem) : Prop :=
  ∃ (p : Polynomial ℕ) (run : List Bool × List Bool × Bool × List Bool → List Bool),
    PolyRaw run ∧ ∀ n, ∃ m ≤ p.eval n, ∃ A : Table n m, Separates L A ∧
      ∀ s, ∃ a : List Bool, a.length ≤ p.eval n ∧ ∀ x b r,
        run (a, List.ofFn x, b, List.ofFn r) = List.ofFn (probe A s x b r)

end Cslib.Complexity.AndCompression
