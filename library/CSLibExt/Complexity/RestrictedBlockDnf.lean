/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-!
# Random restrictions of disjoint-block DNFs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.4(2), pp. 270–271; Theorem 7.29, p. 237. The book asks for multiplicative
approximate counting for equal-width DNF and supplies a bounded-depth generator. The exact
restriction law under disjointness is proved here, not a switching lemma or a quasipolynomial
runtime result.
-/

@[expose] public section
open Finset
open scoped BigOperators

namespace RestrictedBlockDnf

variable {m w : ℕ}
local notation "Block" w => Fin w → Option Bool
local notation "Mask" m "," w => Fin m → Fin w → Option Bool

/-- **Remaining literals.** Collect the free positions (`none`) in a restricted term.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.4(2), pp. 270–271. The cited passage does not treat random restrictions;
this notion of a restricted term is defined here. -/
def free (r : Block w) : Finset (Fin w) := univ.filter fun j => r j = none

/-- **Surviving term.** No literal is fixed false; a width-zero survivor is forced true.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.4(2), pp. 270–271. The cited passage does not treat random restrictions;
this survival criterion is defined here. -/
def live (r : Block w) : Bool := decide (∀ j, r j ≠ some false)

/-- **Evaluate after restriction.** Complete free slots from `x`, respecting all fixed slots,
and OR the `m` conjunctions of width `w`. Empty conjunctions are true; the empty DNF is false.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.4(2), pp. 270–271. The cited passage does not treat random restrictions;
this evaluation of a restricted disjoint DNF is defined here. -/
def eval (r : Mask m,w) (x : Fin m → Fin w → Bool) : Bool :=
  decide (∃ i, ∀ j, (r i j).getD (x i j) = true)

private theorem slot (v : Option Bool) (b : Bool) : v.getD b = true ↔
    v ≠ some false ∧ (v = none → b = true) := by cases v with
  | none => simp
  | some c => cases c <;> simp

/-- **Simplified disjoint clauses.** An assignment satisfies the restriction iff some surviving
term has every one of its free literals true. Thus false-fixed terms disappear and true-fixed
literals disappear from surviving terms. An empty surviving term forces the entire DNF true.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.4(2), pp. 270–271, asks about DNF counting. This exact normal form is proved here
for restrictions of disjoint positive terms. -/
theorem eval_iff (r : Mask m,w) (x : Fin m → Fin w → Bool) : eval r x = true ↔
    ∃ i, live (r i) = true ∧ ∀ j ∈ free (r i), x i j = true := by
  simp [eval, slot, live, free, forall_and]

private def forced (r : Block w) := decide (∀ j, r j = some true)

private theorem forced_eq (r : Block w) : forced r = true ↔ ∀ j, (r j).getD false = true := by
  simp only [forced, decide_eq_true_eq]
  have he (v : Option Bool) : v.getD false = true ↔ v = some true := by cases v <;> simp_all
  simp only [he]

/-- **Semantic constants.** A restriction is constantly true precisely when some block has
only true-fixed variables. It is constantly false precisely when every block has a false-fixed
variable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Theorem 7.29, p. 237, concerns fooling shallow circuits. The exact restricted-function
classification here is not a claim of that theorem. -/
theorem constants (r : Mask m,w) :
    ((∀ x, eval r x = true) ↔ ∃ i, ∀ j, r i j = some true) ∧
    ((∀ x, eval r x = false) ↔ ∀ i, live (r i) = false) := by
  constructor <;> constructor
  · intro h; simpa only [eval, decide_eq_true_eq, ← forced_eq, forced] using h (fun _ _ => false)
  · rintro ⟨i, hi⟩ x; exact decide_eq_true ⟨i, fun j => by simp [hi j]⟩
  · intro h i
    by_contra! hl
    have he := (eval_iff r (fun _ _ => true)).2 ⟨i, by simpa using hl, by simp⟩
    rw [h] at he; contradiction
  · intro h x; apply Bool.eq_false_iff.mpr; intro he
    obtain ⟨i, hi, _⟩ := (eval_iff r x).1 he
    rw [h i] at hi; contradiction

/-- **Single-slot restriction law.** For rational `0≤u≤1`, leave the variable free with
probability `u` and otherwise fix it to either Boolean value with probability `(1-u)/2`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Theorem 7.29, p. 237. This independent restriction model is chosen here to study exact
behavior rather than pseudorandomness. -/
def weight (u : ℚ) : Option Bool → ℚ
  | none => u
  | some _ => (1 - u) / 2

/-- **Weighted sum.** Average a statistic `f` with finite weights `p`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, p. 237. The cited passage does not treat random restrictions; this weighted sum
for finite restriction laws is defined here. -/
def avg {X : Type} [Fintype X] (p f : X → ℚ) : ℚ := ∑ x, p x * f x

/-- **Independent restrictions.** Multiply the per-slot weights over all positions in all
blocks. `none` entries are counted as free, not as false.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, p. 237, motivates shallow-circuit analysis. This explicit product law and its exact
consequences are separate from Theorem 7.29. -/
def law (u : ℚ) (r : Mask m,w) : ℚ := ∏ i, ∏ j, weight u (r i j)

private theorem factor {X : Type} [Fintype X] {n : ℕ} (p : X → ℚ) (f : Fin n → X → ℚ) :
    avg (fun r : Fin n → X => ∏ i, p (r i)) (fun r => ∏ i, f i (r i)) = ∏ i, avg p (f i) := by
  simp only [avg, ← prod_mul_distrib]; exact (Fintype.prod_sum (fun i x => p x * f i x)).symm

private def row (u : ℚ) (r : Block w) := ∏ j, weight u (r j)

private theorem norm_slot (u : ℚ) : ∑ b, weight u b = 1 := by
  rw [Fintype.sum_option]; simp [weight]; ring

private theorem norm_row (u : ℚ) : ∑ r : Block w, row u r = 1 := by
  rw [show (∑ r : Block w, row u r) = ∏ _ : Fin w, ∑ b, weight u b from (Fintype.prod_sum _).symm]
  simp only [norm_slot, prod_const_one]

/-- **Normalization and positivity.** For any legal free probability the weights of all
restrictions sum to one and are nonnegative, also when `m` or `w` is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, p. 237. The cited passage does not treat random restrictions; the restriction
measure and its normalization are derived here. -/
theorem probability_law (u : ℚ) (hu : u ∈ Set.Icc (0 : ℚ) 1) :
    (∑ r : Mask m,w, law u r) = 1 ∧ ∀ r : Mask m,w, 0 ≤ law u r := by
  constructor
  · rw [show (∑ r : Mask m,w, law u r) = ∏ _ : Fin m, ∑ s : Block w, row u s from
      (Fintype.prod_sum (fun _ : Fin m => row (w := w) u)).symm]
    simp only [norm_row, prod_const_one]
  · intro r; apply prod_nonneg; intro i _; apply prod_nonneg; intro j _
    cases r i j <;> simp [weight] <;> linarith [hu.1, hu.2]

private def monoTerm (z : ℚ) (r : Block w) := if live r then z ^ (free r).card else 0

private theorem mono_eq (z : ℚ) (r : Block w) : monoTerm z r =
    ∏ j, (match r j with | none => z | some true => 1 | some false => 0) := by
  classical
  by_cases h : ∀ j, r j ≠ some false
  · have e (j : Fin w) : (match r j with | none => z | some true => 1 | some false => 0) =
        (if r j = none then z else 1) := by
      cases he : r j with
      | none => simp
      | some b => cases b <;> simp_all
    simp [monoTerm, live, h, e, prod_ite, free]
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hz : r j = some false := by simpa using hj
    simp only [monoTerm, live, h, decide_false, Bool.false_eq_true, ite_false]
    exact (prod_eq_zero (mem_univ j) (by simp [hz])).symm

private theorem row_pgf (u z : ℚ) :
    avg (row (w := w) u) (monoTerm z) = ((1 - u) / 2 + u * z) ^ w := by
  let f (v : Option Bool) : ℚ := match v with | none => z | some true => 1 | some false => 0
  have h : avg (weight u) f = (1 - u) / 2 + u * z := by simp [f, avg, weight]; ring
  have e := factor (weight u) (fun _ : Fin w => f)
  have eqf : monoTerm (w := w) z = fun r => ∏ j, f (r j) := funext (mono_eq z)
  rw [eqf]; exact e.trans (by simp only [h, prod_const, card_univ, Fintype.card_fin])

private theorem linear_row (u A B z : ℚ) :
    avg (row (w := w) u) (fun r => A + B * monoTerm z r) = A + B * ((1 - u) / 2 + u * z) ^ w := by
  simp only [avg, mul_add, sum_add_distrib, ← sum_mul, norm_row, one_mul]
  have h := row_pgf (w := w) u z
  unfold avg at h; rw [← h, mul_sum]; congr 1
  apply sum_congr rfl; intro r _; ring

/-- **Joint generating function of surviving widths.** Give a surviving term of width `h` in
block `i` a marker `y i * (z i)^h`, and a killed term the marker one. The expected product is
exactly the product over blocks of `1 - ((1-u)/2+u)^w + y i * ((1-u)/2+u*z i)^w`. A forced
term is a live term of width zero, not a killed term.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Theorem 7.29, p. 237, fools bounded-depth circuits; §7.8, Problem 7.4(2), pp. 270–271,
asks for counting. This exact joint generating law is proved here. -/
theorem width_profile (u : ℚ) (y z : Fin m → ℚ) :
    avg (law (m := m) (w := w) u) (fun r => ∏ i, if live (r i) then
      y i * z i ^ (free (r i)).card else 1) =
    ∏ i, (1 - ((1 - u) / 2 + u) ^ w + y i * ((1 - u) / 2 + u * z i) ^ w) := by
  rw [show (fun r : Mask m,w => ∏ i, if live (r i) then y i * z i ^ (free (r i)).card else 1) =
      (fun r => ∏ i, (1 - monoTerm 1 (r i) + y i * monoTerm (z i) (r i))) by
        funext r; apply prod_congr rfl; intro i _; cases h : live (r i) <;> simp [h, monoTerm]]
  refine (factor (row (w := w) u) (fun i r => 1 - monoTerm 1 r + y i * monoTerm (z i) r)).trans ?_
  apply prod_congr rfl; intro i _
  have h₁ := linear_row (w := w) u 1 (-1) 1
  have h₂ := linear_row (w := w) u 0 (y i) (z i)
  unfold avg at *
  simp only [mul_add, sum_add_distrib]
  simp only [neg_one_mul, ← sub_eq_add_neg, mul_one] at h₁
  simp only [zero_add] at h₂
  rw [h₁, h₂]

private theorem all_bits {X : Type} [Fintype X] (f : X → Bool) :
    (if ∀ i, f i = true then (1 : ℚ) else 0) = ∏ i, if f i then 1 else 0 := by
  by_cases h : ∀ i, f i = true
  · simp [h]
  · obtain ⟨j, hj⟩ := not_forall.mp h
    simpa only [h, ite_false] using (prod_eq_zero (s := univ) (f := fun i =>
      if f i then (1 : ℚ) else 0) (mem_univ j) (by simp [hj])).symm

private theorem complement {X : Type} [Fintype X] (p : X → ℚ) (hp : ∑ x, p x = 1) (F : X → ℚ) :
    avg p (fun x => 1 - F x) = 1 - avg p F := by simp [avg, mul_sub, sum_sub_distrib, hp]

private theorem forced_mass (u : ℚ) : avg (row (w := w) u) (fun r => if forced r then 1 else 0) =
    ((1 - u) / 2) ^ w := by
  let f (x : Option Bool) : ℚ := if x = some true then 1 else 0
  have step : avg (weight u) f = (1 - u) / 2 := by simp [avg, weight, f]
  have e (r : Block w) : (if forced r then (1 : ℚ) else 0) = ∏ j, f (r j) := by
    simpa [forced, f] using all_bits (fun j => decide (r j = some true))
  simp_rw [e]
  exact (factor (weight u) (fun _ : Fin w => f)).trans (by simp only [step, prod_const, card_univ,
    Fintype.card_fin])

private theorem avoid (u : ℚ) (p : (Block w) → Bool) :
    avg (law (m := m) u) (fun r => if ∀ i, p (r i) = false then 1 else 0) =
      (1 - avg (row u) (fun s => if p s then 1 else 0)) ^ m := by
  have e (r : Mask m,w) : (if ∀ i, p (r i) = false then (1 : ℚ) else 0) =
      ∏ i, (1 - (if p (r i) then 1 else 0)) := by
    have hh := all_bits (fun i => !(p (r i)))
    simp only [Bool.not_eq_true'] at hh
    refine hh.trans ?_
    apply prod_congr rfl; intro i _; cases p (r i) <;> norm_num
  simp_rw [e]
  refine (factor (row u) (fun _ : Fin m => fun s => 1 - (if p s then 1 else 0))).trans ?_
  simp only [complement _ (norm_row u), prod_const, card_univ, Fintype.card_fin]

/-- **Exact trichotomy probabilities.** For `m` disjoint terms of width `w`, put `a=(1-u)/2`.
Constant true has probability $1-(1-a^w)^m$, constant false has probability
$(1-(a+u)^w)^m$, and the remaining probability is genuinely nonconstant. These events refer
to the restricted Boolean function on *all* completions, not its value on a random filling.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.3, Theorem 7.29, p. 237, concerns a pseudorandom generator. The exact restriction trichotomy
is proved here for disjoint blocks. -/
theorem trichotomy (u : ℚ) (hu : u ∈ Set.Icc (0 : ℚ) 1) :
    let T (r : Mask m,w) : ℚ := if ∀ x, eval r x = true then 1 else 0
    let F (r : Mask m,w) : ℚ := if ∀ x, eval r x = false then 1 else 0
    let a := (1 - u) / 2
    avg (law u) T = 1 - (1 - a ^ w) ^ m ∧ avg (law u) F = (1 - (a + u) ^ w) ^ m ∧
    avg (law u) (fun r : Mask m,w => if (∃ x, eval r x = true) ∧ (∃ x, eval r x = false)
      then 1 else 0) =
      (1 - a ^ w) ^ m - (1 - (a + u) ^ w) ^ m := by
  intro T F a
  have hn := (probability_law (m := m) (w := w) u hu).1
  have ht (r : Mask m,w) : T r = 1 - (if ∀ i, forced (r i) = false then 1 else 0) := by
    have eq : (∀ i, forced (r i) = false) ↔ ¬∃ i, ∀ j, r i j = some true := by
      simp only [forced, decide_eq_false_iff_not, not_exists]
    rw [if_congr eq rfl rfl]; dsimp [T]; rw [if_congr (constants r).1 rfl rfl]
    split_ifs <;> simp_all
  have tr : avg (law u) T = 1 - (1 - a ^ w) ^ m := by
    rw [funext ht, complement _ hn, avoid, forced_mass]
  have fr : avg (law u) F = (1 - (a + u) ^ w) ^ m := by
    have e : F = fun r => if ∀ i, live (r i) = false then 1 else 0 := by
      funext r; exact if_congr (constants r).2 rfl rfl
    rw [e, avoid]
    have hh := row_pgf (w := w) u 1
    have one : monoTerm (w := w) 1 = fun s => if live s then 1 else 0 := by
      funext r; simp [monoTerm]
    rw [one] at hh
    simpa [a] using congrArg (fun x : ℚ => (1 - x) ^ m) hh
  refine ⟨tr, fr, ?_⟩
  have e (r : Mask m,w) :
      (if (∃ x, eval r x = true) ∧ (∃ x, eval r x = false) then (1 : ℚ) else 0) =
      1 - T r - F r := by
    cases hx : eval r (fun _ _ => false) <;> dsimp [T, F] <;> split_ifs <;> grind
  simp_rw [e]
  have sub (f g : (Mask m,w) → ℚ) : avg (law u) (fun r => f r - g r) =
      avg (law u) f - avg (law u) g := by simp [avg, mul_sub, sum_sub_distrib]
  rw [sub, complement _ hn, tr, fr]; ring

private theorem uniform_product {X : Type} [Fintype X] {n : ℕ} (f : Fin n → X → ℚ) :
    (𝔼 r : Fin n → X, ∏ i, f i (r i)) = ∏ i, 𝔼 a, f i a := by
  simp only [expect, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    NNRat.smul_def, NNRat.cast_inv, NNRat.cast_pow, inv_pow, ← Fintype.prod_sum,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-- **Satisfaction after a particular restriction.** Complete the free positions by independent
fair bits. A live block with `h` free variables succeeds with probability `2⁻ʰ`; a dead block
cannot succeed. The disjoint blocks remain independent under this conditional experiment, so
the conditional acceptance is one minus the product of their failure probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.4(2), pp. 270–271, asks about approximate DNF counts. Here disjointness yields an
exact conditional satisfaction formula, not a general algorithm. -/
theorem completion (r : Mask m,w) :
    (𝔼 x, if eval r x then (1 : ℚ) else 0) = 1 - ∏ i,
      (1 - (if live (r i) then (1 / 2 : ℚ) ^ (free (r i)).card else 0)) := by
  let hit (i : Fin m) (x : Fin w → Bool) := decide (∀ j, (r i j).getD (x j) = true)
  have single (i : Fin m) : (𝔼 x, if hit i x then (1 : ℚ) else 0) = monoTerm (1 / 2) (r i) := by
    let F (j : Fin w) (b : Bool) : ℚ := if (r i j).getD b then 1 else 0
    have eq (x : Fin w → Bool) : (if hit i x then (1 : ℚ) else 0) = ∏ j, F j (x j) := by
      have hh := all_bits (fun j => (r i j).getD (x j))
      by_cases ha : ∀ j, (r i j).getD (x j) = true
      · simp [hit, F, ha]
      · simpa [hit, F, ha] using hh
    simp_rw [eq]; rw [uniform_product F, mono_eq]; dsimp only [F]
    apply prod_congr rfl; intro j _
    cases h : r i j with
    | none => norm_num [expect, Fintype.sum_bool, NNRat.smul_def]
    | some b => cases b <;> norm_num [expect, NNRat.smul_def]
  have e (x : Fin m → Fin w → Bool) : (if eval r x then (1 : ℚ) else 0) =
      1 - ∏ i, (1 - (if hit i (x i) then (1 : ℚ) else 0)) := by
    by_cases h : ∃ i, hit i (x i) = true
    · obtain ⟨i, hi⟩ := h
      have he : eval r x = true := decide_eq_true ⟨i, of_decide_eq_true hi⟩
      simp [he, prod_eq_zero (s := univ) (f := fun i => 1 - if hit i (x i) then (1 : ℚ) else 0)
        (mem_univ i) (by simp [hi])]
    · have hz (i : Fin m) : hit i (x i) = false := Bool.eq_false_iff.mpr fun hi => h ⟨i, hi⟩
      have he : eval r x = false := by simpa only [eval, decide_eq_false_iff_not, hit,
        decide_eq_true_eq] using h
      simp [he, hz]
  simp only [e, expect_sub_distrib, Fintype.expect_const]
  rw [uniform_product (fun i x => 1 - if hit i x then (1 : ℚ) else 0)]
  simp only [expect_sub_distrib, Fintype.expect_const, single, monoTerm]

/-- **First moment.** Completing the restriction fairly recovers the original Tribes acceptance
in expectation at every legal free probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.4(2), pp. 270–271. The cited passage does not treat random restrictions;
this first-moment identity is derived here. -/
theorem mean_completion (u : ℚ) (hu : u ∈ Set.Icc (0 : ℚ) 1) :
    avg (law u) (fun r : Mask m,w => 𝔼 x, if eval r x then (1 : ℚ) else 0) =
      1 - (1 - (1 / 2 : ℚ) ^ w) ^ m := by
  simp_rw [completion]; rw [complement _ (probability_law u hu).1]
  have h := linear_row (w := w) u 1 (-1) (1 / 2)
  have e : (1 - u) / 2 + u * (1 / 2) = 1 / 2 := by ring
  simp only [neg_one_mul, ← sub_eq_add_neg, e] at h
  exact congrArg (1 - ·) ((factor (row (w := w) u) (fun _ : Fin m => fun r =>
    1 - monoTerm (1 / 2) r)).trans (by simp only [h, prod_const, card_univ, Fintype.card_fin]))

end RestrictedBlockDnf
