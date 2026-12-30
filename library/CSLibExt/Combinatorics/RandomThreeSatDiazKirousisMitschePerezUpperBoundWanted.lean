/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper cutoff for random 3-SAT

`MathlibExt.Combinatorics.RandomThreeSatWanted.diazKirousisMitschePerezUpperBound_wanted`
shows that for every density $r > 4.49$, the probability of satisfiability tends to zero.
We bound this probability by $0.999^n$ when $n \ge 10000$ and $m/n \ge 4.49$.

Fix a partial assignment that has a satisfying extension. Let $t$ count the variables
on which all satisfying extensions agree. Each triple of these variables supports a clause
that rules out every extension. A tangent bound on the probability of surviving one more
clause is affine in $n-t$. Each of the other $n-t$ variables takes both values among the
extensions. Counting these choices relates adding a clause to fixing one more variable.

For $n \ge 10000$ and $k$ variables left unassigned, induction on the number $m$ of clauses
bounds the probability of a satisfying extension by
$\exp(-0.121m)(2-\exp(-0.28m/n))^k$. Taking $k=n$ gives the geometric bound above.
-/

namespace MathlibExt.Combinatorics.RandomThreeSatWanted

open CSLibExt.Combinatorics.RandomThreeSat
open Finset Real Filter

noncomputable section

private theorem choose_bounds (t : ℕ) :
    ((↑(t - 2) : ℝ) ^ 3 ≤ 6 * (t.choose 3 : ℝ)) ∧
    6 * (t.choose 3 : ℝ) ≤ (t : ℝ) ^ 3 := by
  have h : 6 * t.choose 3 = (t - 2) * ((t - 1) * t) := by
    have e := Nat.descFactorial_eq_factorial_mul_choose t 3
    norm_num [Nat.descFactorial_succ, Nat.factorial] at e
    exact e.symm
  have h₁ : t - 2 ≤ t - 1 := by omega
  have h₂ : t - 1 ≤ t := by omega
  constructor
  · exact_mod_cast (show (t - 2) ^ 3 ≤ 6 * t.choose 3 by
      rw [h, pow_succ', sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ (h₁.trans h₂)))
  · exact_mod_cast (show 6 * t.choose 3 ≤ t ^ 3 by
      rw [h, pow_succ', sq]
      exact Nat.mul_le_mul (h₁.trans h₂) (Nat.mul_le_mul_right _ h₂))

-- Tangent to the cubic at 5/6, allowing for the loss of two choices without replacement.
private theorem survival_bound {n : ℕ} (hn : 10000 ≤ n) (t : ℕ) :
    (8 * (n.choose 3 : ℝ)) - t.choose 3 ≤
      8 * (n.choose 3 : ℝ) * (0.8846 + 25 / 96 / n * (n - (t : ℝ))) := by
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let y := (↑(t - 2) : ℝ) / n
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y * n = (↑(t - 2) : ℝ) := div_mul_cancel₀ _ hn0.ne'
  have ht : (t : ℝ) ≤ (↑(t - 2) : ℝ) + 2 := by
    exact_mod_cast (show t ≤ t - 2 + 2 by omega)
  have hc : (n.choose 3 : ℝ) * y ^ 3 ≤ (t.choose 3 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (choose_bounds n).2 (pow_nonneg hy 3)
    rw [← mul_pow, mul_comm (n : ℝ), hy'] at h
    linarith [(choose_bounds t).1]
  have hlin : 1 - y ^ 3 / 8 ≤ 0.8846 + 25 / 96 / n * (n - (t : ℝ)) := by
    have htan : 1 - y ^ 3 / 8 ≤ 1 + (5 / 6 : ℝ) ^ 3 / 4 - 25 / 96 * y := by
      linarith [mul_nonneg (sq_nonneg (y - 5 / 6)) (show 0 ≤ y + 5 / 3 by linarith)]
    apply htan.trans
    field_simp
    linarith
  linarith [mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg (α := ℝ) (n.choose 3))]

variable {n m : ℕ}

private def mark (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

private theorem mark_yes {p : Prop} (h : p) : mark p = 1 := by simp [mark, h]

private theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by
  unfold mark
  split <;> norm_num

private theorem mark_sum {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ∑ x, mark (p x) = (Fintype.card {x // p x} : ℝ) := by
  rw [Fintype.card_subtype, ← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : p x <;> simp [mark, h]

private abbrev Assignment (n : ℕ) := Fin n → Bool

-- On any triple of frozen variables there is a polarity pattern that kills every solution.
private theorem blocking (P : Assignment n → Prop) (x : Assignment n)
    (T : Finset (Fin n)) (hT : ∀ i ∈ T, ∀ y, P y → y i = x i) :
    (∑ c : Clause n, mark (∃ y, P y ∧ clauseSat y c)) ≤
      (Fintype.card (Clause n) : ℝ) - T.card.choose 3 := by
  classical
  let dead := fun c : Clause n => ¬∃ y, P y ∧ clauseSat y c
  let f : ↥(T.powersetCard 3) → {c : Clause n // dead c} := fun s =>
    ⟨⟨(s.val, fun i => if i ∈ s.val then !(x i) else false),
      (mem_powersetCard.mp s.property).2, fun i hi => by simp [hi]⟩, by
      rintro ⟨y, hy, i, hi, he⟩
      change i ∈ s.val at hi
      have h := hT i ((mem_powersetCard.mp s.property).1 hi) y hy
      simp [hi, h] at he⟩
  have hf : Function.Injective f := by
    intro s u e
    exact Subtype.ext (congrArg (fun c : {c : Clause n // dead c} => c.val.val.1) e)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, card_powersetCard] at hc
  have hd : (T.card.choose 3 : ℝ) ≤ ∑ c, mark (dead c) := by
    rw [mark_sum]
    exact_mod_cast hc
  apply le_sub_iff_add_le.mpr
  refine (add_le_add_right hd _).trans ?_
  rw [← sum_add_distrib]
  have he : ∀ c : Clause n, mark (∃ y, P y ∧ clauseSat y c) + mark (dead c) = 1 := by
    intro c
    by_cases h : ∃ y, P y ∧ clauseSat y c <;> simp [dead, mark, h]
  simp [he]

private def fixedOutside (P : Assignment n → Prop) (s : Finset (Fin n)) : Prop :=
  ∀ i ∉ s, ∀ x y, P x → P y → x i = y i

private def branches (P : Assignment n → Prop) (i : Fin n) : ℝ :=
  mark (∃ x, P x ∧ x i = false) + mark (∃ x, P x ∧ x i = true)

-- Every coordinate on which two solutions differ contributes one extra branch.
private theorem branch_count {P : Assignment n → Prop} {s : Finset (Fin n)}
    (hs : fixedOutside P s) (x : Assignment n) (hx : P x) :
    ∃ T : Finset (Fin n), (∀ i ∈ T, ∀ y, P y → y i = x i) ∧
      (s.card : ℝ) + (n - (T.card : ℝ)) ≤ ∑ i ∈ s, branches P i := by
  classical
  let T := univ.filter (fun i : Fin n => ∀ y, P y → y i = x i)
  refine ⟨T, fun i hi => (mem_filter.mp hi).2, ?_⟩
  have sub : univ \ T ⊆ s := by
    intro i hi
    by_contra h
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, fun y hy => hs i h y x hy hx⟩)
  have hb (i : Fin n) : 1 + (if i ∉ T then 1 else 0 : ℝ) ≤ branches P i := by
    have he (z : Assignment n) (hz : P z) (b : Bool) (h : z i = b) :
        mark (∃ w, P w ∧ w i = b) = 1 := mark_yes ⟨z, hz, h⟩
    unfold branches
    by_cases hi : i ∈ T
    · rw [ite_eq_right (not_not.mpr hi), add_zero]
      cases e : x i
      · rw [he x hx false e]
        exact le_add_of_nonneg_right (mark_nonneg _)
      · rw [he x hx true e]
        exact le_add_of_nonneg_left (mark_nonneg _)
    rw [ite_eq_left hi]
    have h : ¬∀ y, P y → y i = x i := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    push Not at h
    obtain ⟨y, hy, hne⟩ := h
    cases e : x i
    · have ey : y i = true := by cases e' : y i <;> simp_all only [ne_eq, not_true_eq_false]
      rw [he x hx false e, he y hy true ey]
    · have ey : y i = false := by cases e' : y i <;> simp_all only [ne_eq, not_true_eq_false]
      rw [he y hy false ey, he x hx true e]
  have eq : s.filter (fun i => i ∉ T) = univ \ T := by
    ext i
    exact ⟨fun h => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨sub h, (mem_sdiff.mp h).2⟩⟩
  refine le_trans ?_ (sum_le_sum (s := s) (fun i _ => hb i))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_boole, eq,
    card_sdiff_of_subset (subset_univ T), Nat.cast_sub (card_le_card (subset_univ T))]
  simp

private theorem one_step {P : Assignment n → Prop} {s : Finset (Fin n)}
    (hn : 10000 ≤ n) (hs : fixedOutside P s) :
    (∑ c : Clause n, mark (∃ y, P y ∧ clauseSat y c)) ≤
      (Fintype.card (Clause n) : ℝ) *
        ((0.8846 - 25 / 96 / n * s.card) * mark (∃ y, P y) +
          25 / 96 / n * ∑ i ∈ s, branches P i) := by
  by_cases h : ∃ y, P y
  · rw [mark_yes h, mul_one]
    obtain ⟨x, hx⟩ := h
    obtain ⟨T, ht, hc⟩ := branch_count hs x hx
    refine (blocking P x T ht).trans ?_
    rw [card_clause, Nat.cast_mul, Nat.cast_ofNat]
    refine (survival_bound hn T.card).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 25 / 96 / n by positivity)]
  · have hp : ∀ y, ¬P y := not_exists.mp h
    simp [branches, mark, hp]

private def solutions (P : Assignment n → Prop) (F : Formula n m) (x : Assignment n) : Prop :=
  P x ∧ ∀ j, clauseSat x (F j)

private def count (m : ℕ) (P : Assignment n → Prop) : ℝ :=
  ∑ F : Formula n m, mark (∃ x, solutions P F x)

private def pin (P : Assignment n → Prop) (i : Fin n) (b : Bool) (x : Assignment n) : Prop :=
  P x ∧ x i = b

-- Sum over the remaining formula after separating its first clause.
private theorem count_step (m : ℕ) {P : Assignment n → Prop} {s : Finset (Fin n)}
    (hn : 10000 ≤ n) (hs : fixedOutside P s) :
    count (m + 1) P ≤ (Fintype.card (Clause n) : ℝ) *
      ((0.8846 - 25 / 96 / n * s.card) * count m P +
        25 / 96 / n * ∑ i ∈ s, (count m (pin P i false) + count m (pin P i true))) := by
  let e := Fin.consEquiv (fun _ : Fin (m + 1) => Clause n)
  have he (c : Clause n) (F : Formula n m) (x : Assignment n) :
      solutions P (e (c, F)) x ↔ solutions P F x ∧ clauseSat x c := by
    change (P x ∧ ∀ j, clauseSat x (Fin.cons (α := fun _ => Clause n) c F j)) ↔ _
    rw [Fin.forall_fin_succ]
    simp [solutions, and_left_comm, and_comm]
  have hbranch (F : Formula n m) (i : Fin n) (b : Bool) :
      (∃ x, solutions P F x ∧ x i = b) ↔ ∃ x, solutions (pin P i b) F x := by
    simp only [solutions, pin, and_assoc, and_left_comm, and_comm]
  unfold count
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  simp only [he]
  refine (sum_le_sum (fun F _ => one_step (P := solutions P F) (s := s) hn
    (fun i hi x y hx hy => hs i hi x y hx.1 hy.1))).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  simp only [branches, hbranch, sum_add_distrib, le_refl]

-- A rational lower bound, used for the two exponential comparisons below.
private theorem exp_lower (x : ℝ) (h : -2 ≤ x) :
    (x / 128 + 1) ^ 128 ≤ exp x := by
  calc
    _ ≤ exp (x / 128) ^ 128 :=
      pow_le_pow_left₀ (by linarith) (add_one_le_exp _) _
    _ = exp x := by rw [← exp_nat_mul]; norm_num; ring_nf

private theorem tangent {x : ℝ} (hx : 0 ≤ x) :
    0.8846 + 25 / 96 * x ≤ exp (-0.121 + 0.2799 * x) := by
  have he : 0.9304 ≤ exp (-0.072) := by
    refine le_trans ?_ (exp_lower _ (by norm_num))
    norm_num
  rw [show -0.121 + 0.2799 * x = -0.072 + (-0.049 + 0.2799 * x) by ring, exp_add]
  refine le_trans ?_ (mul_le_mul he (add_one_le_exp _) (by linarith) (exp_pos _).le)
  linarith

private theorem small_step {N z : ℝ} (hN : 10000 ≤ N) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    exp (0.2799 * z / N) ≤ 1 + z * (1 - exp (-0.28 / N)) := by
  have hN0 : 0 < N := by linarith
  have h : 0.27995 / N ≤ 1 - exp (-0.28 / N) := by
    rw [neg_div, exp_neg, le_sub_comm, inv_le_iff_one_le_mul₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) ?_)
    · field_simp
      linarith
    · rw [sub_nonneg, div_le_iff₀ hN0]
      linarith
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h hz) 1)
  have hlt : 0.2799 * z / N < 1 := by rw [div_lt_iff₀ hN0]; linarith
  refine (exp_bound_div_one_sub_of_interval (by positivity) hlt).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr hlt)]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hz' hz,
    mul_le_mul_of_nonneg_right hN hz]

private def weight (n m : ℕ) : ℝ := 2 - exp (-0.28 * m / n)

private theorem weight_bounds (n m : ℕ) : 1 ≤ weight n m ∧ weight n m ≤ 2 := by
  have h : -0.28 * (m : ℝ) / n ≤ 0 := by
    rw [neg_mul, neg_div]
    exact neg_nonpos.mpr (by positivity)
  unfold weight
  constructor
  · linarith [exp_le_one_iff.mpr h]
  · linarith [exp_pos (-0.28 * (m : ℝ) / n)]

private theorem weight_step (m : ℕ) (hn : 10000 ≤ n) :
    weight n m * exp (0.2799 * (2 / weight n m - 1) / n) ≤ weight n (m + 1) := by
  obtain ⟨h₁, h₂⟩ := weight_bounds n m
  have hw : 0 < weight n m := by linarith
  have hz : 0 ≤ 2 / weight n m - 1 := by rw [sub_nonneg, le_div_iff₀ hw]; linarith
  have hz' : 2 / weight n m - 1 ≤ 1 := by rw [sub_le_iff_le_add, div_le_iff₀ hw]; linarith
  refine (mul_le_mul_of_nonneg_left (small_step (by exact_mod_cast hn) hz hz') hw.le).trans ?_
  rw [mul_add, ← mul_assoc, mul_sub (weight n m), mul_div_cancel₀ _ hw.ne']
  unfold weight
  rw [Nat.cast_add, Nat.cast_one, mul_add (-0.28 : ℝ), mul_one (-0.28 : ℝ), add_div, exp_add]
  exact le_of_eq (by ring)

-- The number of formulas is included so that no conditional probabilities are needed.
private def envelope (n m k : ℕ) : ℝ :=
  (Fintype.card (Clause n) : ℝ) ^ m * exp (-0.121 * m) * weight n m ^ k

-- Fixing a free variable divides the bound by its weight. The two choices then contribute
-- a factor of 2 / weight, so the relative gain per free variable is z = 2 / weight - 1.
private theorem envelope_step (m k : ℕ) (hn : 10000 ≤ n) :
    (Fintype.card (Clause n) : ℝ) *
      ((0.8846 - 25 / 96 / n * k) * envelope n m k +
        25 / 96 / n * (k * (2 * (envelope n m k / weight n m)))) ≤
      envelope n (m + 1) k := by
  let z := 2 / weight n m - 1
  have hw : 0 < weight n m := lt_of_lt_of_le zero_lt_one (weight_bounds n m).1
  have hz : 0 ≤ z := by
    unfold z
    rw [sub_nonneg, le_div_iff₀ hw, one_mul]
    exact (weight_bounds n m).2
  have hk := pow_le_pow_left₀ (mul_nonneg hw.le (exp_pos _).le) (weight_step m hn) k
  let C : ℝ := Fintype.card (Clause n)
  have hc : 0 ≤ C := Nat.cast_nonneg _
  have he : 0 ≤ envelope n m k := by unfold envelope; positivity
  calc
    _ = C * envelope n m k * (0.8846 + 25 / 96 * (k * z / n)) := by
      unfold C z
      ring
    _ ≤ C * envelope n m k * exp (-0.121 + 0.2799 * (k * z / n)) :=
      mul_le_mul_of_nonneg_left (tangent (by positivity)) (mul_nonneg hc he)
    _ = C ^ (m + 1) * exp (-0.121 * ((m : ℝ) + 1)) *
        (weight n m * exp (0.2799 * z / n)) ^ k := by
      change C * (C ^ m * exp (-0.121 * m) * weight n m ^ k) * _ = _
      rw [mul_pow, ← exp_nat_mul, pow_succ, mul_add, mul_one, exp_add,
        show 0.2799 * ((k : ℝ) * z / n) = k * (0.2799 * z / n) by ring, exp_add]
      ring
    _ ≤ envelope n (m + 1) k := by
      unfold envelope
      rw [Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left hk (by positivity)

private theorem count_le (hn : 10000 ≤ n) (m : ℕ) (P : Assignment n → Prop)
    (s : Finset (Fin n)) (hs : fixedOutside P s) :
    count m P ≤ envelope n m s.card := by
  induction m generalizing P s with
  | zero =>
    have h : count 0 P ≤ ∑ _ : Formula n 0, (1 : ℝ) := by
      unfold count
      refine sum_le_sum fun F _ => ?_
      unfold mark
      split <;> norm_num
    simpa [Formula, Fintype.card_fun, envelope, weight, show (2 : ℝ) - 1 = 1 by norm_num] using h
  | succ m ih =>
    refine (count_step m hn hs).trans (le_trans ?_ (envelope_step m s.card hn))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hk : (s.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ s).trans_eq (Fintype.card_fin n)
    have ha : (0 : ℝ) ≤ 0.8846 - 25 / 96 / n * s.card := by
      field_simp
      linarith
    refine add_le_add (mul_le_mul_of_nonneg_left (ih P s hs) ha)
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hp (i : Fin n) (hi : i ∈ s) (b : Bool) :
        count m (pin P i b) ≤ envelope n m s.card / weight n m := by
      have hpin : fixedOutside (pin P i b) (s.erase i) := by
        intro j hj x y hx hy
        by_cases he : j = i
        · subst j
          exact hx.2.trans hy.2.symm
        · exact hs j (fun h => hj (mem_erase.mpr ⟨he, h⟩)) x y hx.1 hy.1
      refine (ih _ _ hpin).trans ?_
      rw [le_div_iff₀ (lt_of_lt_of_le zero_lt_one (weight_bounds n m).1)]
      unfold envelope
      rw [mul_assoc, ← pow_succ, card_erase_add_one hi]
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    rw [two_mul]
    exact add_le_add (hp i hi false) (hp i hi true)

private theorem decay {r : ℝ} (hr : 449 / 100 ≤ r) :
    exp (-0.121 * r) * (2 - exp (-0.28 * r)) ≤ 0.999 := by
  have h₁ : 0.2825 ≤ exp (-1.2572) := by
    refine le_trans ?_ (exp_lower _ (by norm_num))
    norm_num
  have h₂ : 1.7195 ≤ exp 0.54329 := by
    refine le_trans ?_ (exp_lower _ (by norm_num))
    norm_num
  have h₃ : 0.2825 * (-0.28 * (r - 4.49) + 1) ≤ exp (-0.28 * r) := by
    by_cases h : 0 ≤ -0.28 * (r - 4.49) + 1
    · rw [show -0.28 * r = -1.2572 + -0.28 * (r - 4.49) by ring, exp_add]
      exact mul_le_mul h₁ (add_one_le_exp _) h (exp_pos _).le
    · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge h)).trans
        (exp_pos _).le
  have h₄ : 1.7195 * (0.121 * (r - 4.49) + 1) ≤ exp (0.121 * r) := by
    rw [show 0.121 * r = 0.54329 + 0.121 * (r - 4.49) by ring, exp_add]
    exact mul_le_mul h₂ (add_one_le_exp _) (by linarith) (exp_pos _).le
  rw [neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  linarith

private theorem geometric_bound (hn : 10000 ≤ n) (hm : 449 / 100 ≤ (m : ℝ) / n) :
    satProb n m ≤ 0.999 ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := count_le hn m (fun _ => True) univ (by
    intro i hi
    exact (hi (mem_univ i)).elim)
  have hc : count m (fun _ : Assignment n => True) =
      (Fintype.card {F : Formula n m // Satisfiable F} : ℝ) := by
    rw [← mark_sum]
    simp only [count, solutions, true_and, Satisfiable]
  rw [hc, card_univ, Fintype.card_fin, envelope] at h
  have he : exp (-0.121 * m) * weight n m ^ n ≤ 0.999 ^ n := by
    have hw := (weight_bounds n m).1
    have hd : exp (-0.121 * ((m : ℝ) / n)) * weight n m ≤ 0.999 := by
      simpa only [weight, ← mul_div_assoc] using decay hm
    have hp := pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (zero_le_one.trans hw)) hd n
    rw [mul_pow, ← exp_nat_mul, show (n : ℝ) * (-0.121 * (m / (n : ℝ))) =
      -0.121 * m by field_simp] at hp
    exact hp
  rw [satProb, div_le_iff₀ (by exact_mod_cast formula_card_pos (n := n) (m := m) (by omega))]
  refine h.trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_assoc, mul_comm (0.999 ^ n)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end

/-- **Díaz–Kirousis–Mitsche–Pérez-Giménez upper bound for random 3-SAT.** The number $4.49$ is an
upper threshold cutoff for random 3-SAT: for every real $r > 4.49$, the probability that a
uniformly random formula with $\lfloor r n \rfloor$ clauses on $n$ variables is satisfiable tends
to $0$ as $n \to \infty$.

Source: Díaz, Kirousis, Mitsche, and Pérez-Giménez, *On the
satisfiability threshold of formulas with three literals per clause*
(2009), catalogue upper bound `4.490`. Known literature result; its
proof is not supplied here. -/
public theorem diazKirousisMitschePerezUpperBound_wanted :
    IsUpperCutoff (449 / 100 : ℝ)
    := by
  intro r hr
  have hd : 0 < r - 449 / 100 := sub_pos.mpr hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 0.999 by norm_num) (by norm_num)) ?_ ?_
  · exact Eventually.of_forall fun n => by unfold satProb; positivity
  · filter_upwards [eventually_ge_atTop 10000,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / (r - 449 / 100)))]
      with n hn h
    apply geometric_bound hn
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)]
    have h' : 1 ≤ (n : ℝ) * (r - 449 / 100) := (div_le_iff₀ hd).mp h
    linarith [Nat.lt_floor_add_one (r * n)]

end MathlibExt.Combinatorics.RandomThreeSatWanted
