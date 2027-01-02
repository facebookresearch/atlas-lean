/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Bounded five-branch valencies by generalized Pell descent
-/
namespace FiveBranchPellCriterion
open Finset
private abbrev J :=
  Fin 3

private def seed : J → ℕ × ℕ :=
  ![(7, 0), (13, 2), (23, 4)]

private def step (z : ℕ × ℕ) : ℕ × ℕ :=
  (11 * z.1 + 60 * z.2, 2 * z.1 + 11 * z.2)

private def sol (j : J) : ℕ → ℕ × ℕ
  | 0 => seed j
  | n + 1 => step (sol j n)

private def normP (z : ℕ × ℕ) : Prop :=
  z.1 ^ 2 = 30 * z.2 ^ 2 + 49

private lemma forward (z : ℕ × ℕ) (h : normP z) : normP (step z) := by
  unfold normP step at *; dsimp only; nlinarith only [h]

private lemma allNorm (j : J) (n : ℕ) : normP (sol j n) := by
  induction n with
  | zero => unfold normP; fin_cases j <;> decide
  | succ n ih => exact forward _ ih

private lemma reduce (x y : ℕ) (h : x ^ 2 = 30 * y ^ 2 + 49) (hy : 14 ≤ y) :
    ∃ a b : ℕ, b < y ∧ a ^ 2 = 30 * b ^ 2 + 49 ∧ step (a, b) = (x, y) := by
  have p : 60 * y ≤ 11 * x := by
    by_contra! e; have bad := Nat.mul_self_lt_mul_self e
    nlinarith only [h, bad]
  have q : 2 * x ≤ 11 * y := by
    by_contra! e; have bad := Nat.mul_self_lt_mul_self e
    have bound := Nat.mul_self_le_mul_self hy; nlinarith only [h, bad, bound]
  have v : 5 * y < x := by
    by_contra! e; have bad := Nat.mul_self_le_mul_self e
    nlinarith only [h, bad]
  let a := 11 * x - 60 * y; let b := 11 * y - 2 * x
  have ha : a + 60 * y = 11 * x := Nat.sub_add_cancel p
  have hb : b + 2 * x = 11 * y := Nat.sub_add_cancel q
  refine ⟨a, b, by omega, ?_, ?_⟩
  · zify at ha hb h ⊢
    have ae : (a : ℤ) = 11 * x - 60 * y := by omega
    have be : (b : ℤ) = 11 * y - 2 * x := by omega
    rw [ae, be]; linear_combination h
  · apply Prod.ext <;> dsimp only [step] <;> omega

private lemma seeds (x y : ℕ) (h : x ^ 2 = 30 * y ^ 2 + 49) (hy : y < 14) :
    ∃ j : J, seed j = (x, y) := by
  have hx : x < 74 := by
    by_contra! e; have b := Nat.mul_self_le_mul_self e
    have c := Nat.mul_self_le_mul_self (show y ≤ 13 by omega); nlinarith only [b, c, h]
  have f :
    ∀ u : Fin 74,
      ∀ v : Fin 14, u.val ^ 2 = 30 * v.val ^ 2 + 49 → ∃ j : J, seed j = (u.val, v.val) :=
    by decide +kernel
  exact f ⟨x, hx⟩ ⟨y, hy⟩ h

private lemma descent (x y : ℕ) (h : x ^ 2 = 30 * y ^ 2 + 49) :
    ∃ j : J, ∃ n : ℕ, sol j n = (x, y) := by
  induction y using Nat.strong_induction_on generalizing x with
  | ind y ih =>
    by_cases low : y < 14
    · obtain ⟨j, hj⟩ := seeds x y h low; exact ⟨j, 0, hj⟩
    · obtain ⟨a, b, lt, eq, e⟩ := reduce x y h (by omega)
      obtain ⟨j, n, en⟩ := ih b lt a eq; exact ⟨j, n + 1, by rw [sol, en, e]⟩

private lemma square (e : ℕ) :
    (∃ k : ℕ, 120 * e * (e + 14) = k ^ 2) ↔ ∃ v : ℕ, (e + 7) ^ 2 = 30 * v ^ 2 + 49 := by
  constructor
  · rintro ⟨k, h⟩
    have z : k ^ 2 % 120 = 0 := by
      rw [← h, show 120 * e * (e + 14) = 120 * (e * (e + 14)) by ring, Nat.mul_mod_right]
    have z' : (k % 120) ^ 2 % 120 = 0 := by rw [← Nat.pow_mod]; exact z
    have check : ∀ r : Fin 120, r.val ^ 2 % 120 = 0 → r.val % 60 = 0 := by decide +kernel
    have div := check ⟨k % 120, Nat.mod_lt _ (by decide)⟩ z'
    rw [Nat.mod_mod_of_dvd _ (by decide : 60 ∣ 120)] at div
    obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero div; exact ⟨v, by nlinarith only [h]⟩
  · rintro ⟨v, h⟩; exact ⟨60 * v, by nlinarith only [h]⟩

private lemma mono (j : J) : Monotone (fun n => (sol j n).1) := by
  apply monotone_nat_of_le_succ; intro n
  change (sol j n).1 ≤ 11 * (sol j n).1 + 60 * (sol j n).2; omega

private def stage (j : J) (a : Fin 13) : ℕ :=
  a.val + (if j = 0 then 1 else 0)

private def val (q : J × Fin 13) : ℕ :=
  (sol q.1 (stage q.1 q.2)).1 - 7

private def vals : Finset ℕ :=
  univ.image val

private lemma finiteList :
    (∀ q : J × Fin 13,
        5 < val q ∧ val q ≤ 10 ^ 18 ∧ (sol q.1 (stage q.1 q.2)).1 = val q + 7) ∧
      Function.Injective val ∧
        (∀ j : J, 10 ^ 18 + 7 < (sol j (13 + (if j = 0 then 1 else 0))).1) ∧
          (∀ q : J × Fin 13, 6 ≤ val q ∧ val q ≤ 963522014983688230) ∧
            6 ∈ vals ∧ 963522014983688230 ∈ vals :=
  by decide +kernel

private lemma memV (e : ℕ) :
    e ∈ vals ↔ 5 < e ∧ e ≤ 10 ^ 18 ∧ ∃ k : ℕ, 120 * e * (e + 14) = k ^ 2 := by
  constructor
  · intro he; obtain ⟨q, _, rfl⟩ := mem_image.mp he
    obtain ⟨hl, hh, eq⟩ := finiteList.1 q; refine ⟨hl, hh, (square _).mpr ?_⟩
    have h := allNorm q.1 (stage q.1 q.2); unfold normP at h; rw [eq] at h; exact ⟨_, h⟩
  · rintro ⟨hl, hh, h⟩; obtain ⟨y, hy⟩ := (square _).mp h
    obtain ⟨j, n, eq⟩ := descent (e + 7) y hy
    have ex : (sol j n).1 = e + 7 := congrArg Prod.fst eq
    let d := if j = 0 then 1 else 0
    have b : n < 13 + d := by
      by_contra! ne
      have m : (sol j (13 + d)).1 ≤ (sol j n).1 := mono j ne
      have u := finiteList.2.2.1 j; change 10 ^ 18 + 7 < (sol j (13 + d)).1 at u; omega
    have low : d ≤ n := by
      by_contra! ne; have ej : j = 0 := by by_contra v; simp [d, v] at ne
      have nn : n = 0 := by simpa [d, ej] using ne
      subst n; subst j; change 7 = e + 7 at ex; omega
    let a : Fin 13 := ⟨n - d, by omega⟩
    have atn : stage j a = n := Nat.sub_add_cancel low
    refine mem_image.mpr ⟨(j, a), mem_univ _, ?_⟩; change (sol j (stage j a)).1 - 7 = e
    rw [atn, ex]; omega

/-- **Thirty-nine valencies satisfying a square condition.**
For a five-branch tree with white valencies $2,3,4,5,e$, take $5<e\le10^{18}$.
Exactly 39 integers make $120e(e+14)$ a square. The smallest is 6 and the largest
is 963522014983688230. There are thirteen terms from each of three Pell families.
Their starting values are $7$, $13+2\sqrt{30}$ and $23+4\sqrt{30}$; multiply
by powers of $11+2\sqrt{30}$ and subtract seven from the rational coefficient.
The first family uses exponents one through thirteen; the others use zero through twelve.
Indeed $x=e+7$ satisfies $x^2-30y^2=49$. When $y\ge14$, multiplication by the
inverse unit gives a smaller nonnegative coefficient of $\sqrt{30}$.

Source: Leila Schneps,
[Grothendieck-Teichmüller Theory, Moduli Spaces and Multizeta Values](https://swc-math.github.io/aws/2005/05SchnepsNotes.pdf#page=9),
§I.4.2, p. 9. The valency criterion is from the lecture. The bounded count and
three-family parametrization are derived here. -/
public theorem thirty_nine_white_valencies_passing_the_five_branch_square_criterion :
    let seed : Fin 3 → ℕ × ℕ := ![(7, 0), (13, 2), (23, 4)]
    let step (z : ℕ × ℕ) : ℕ × ℕ := (11 * z.1 + 60 * z.2, 2 * z.1 + 11 * z.2)
    let value (q : Fin 3 × Fin 13) : ℕ :=
      ((step^[q.2.val + (if q.1 = 0 then 1 else 0)]) (seed q.1)).1 - 7
    ∃ S : Finset ℕ,
      S.card = 39 ∧
        (∀ e : ℕ, e ∈ S ↔ 5 < e ∧ e ≤ 10 ^ 18 ∧ ∃ k : ℕ, 120 * e * (e + 14) = k ^ 2) ∧
          S = univ.image value ∧
            Function.Injective value ∧
              6 ∈ S ∧ 963522014983688230 ∈ S ∧ ∀ e ∈ S, 6 ≤ e ∧ e ≤ 963522014983688230 := by
  intro seed step value
  have it (j : J) (n : ℕ) : step^[n] (seed j) = sol j n := by
    induction n with
    | zero => rfl
    | succ n h => rw [Function.iterate_succ_apply', h]; rfl
  have eq : value = val := by
    funext q
    exact congrArg (fun z : ℕ × ℕ => z.1 - 7) (it q.1 _)
  rw [eq]
  refine
    ⟨vals, ?_, memV, rfl, finiteList.2.1, finiteList.2.2.2.2.1, finiteList.2.2.2.2.2, ?_⟩
  · rw [vals, card_image_of_injective _ finiteList.2.1, card_univ]; decide
  · intro e he; obtain ⟨q, _, rfl⟩ := mem_image.mp he; exact finiteList.2.2.2.1 q


end FiveBranchPellCriterion
