/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.WordProblemSolvableShared

/-!
# Solvable word problem versus solvable conjugacy problem (Kourovka Notebook Problem 5.21)

`torsionFreeSolvableWordProblemEmbeds` states that every finitely generated torsion-free group with
solvable word problem embeds in a finitely generated group with solvable conjugacy problem, a
question of D. J. Collins. `torsionFreeSolvableWordProblemEmbeds_refuted` disproves it with a
torsion-free group on five generators. Finite presentability of this group is not claimed.

## The group

Let `W` be the wreath product `(ℚ ⋊ ℤ) ≀ ℤ`, where the generator of the inner `ℤ` doubles `ℚ`. For
natural numbers `n`, `m` and `κ`, map the free group on five generators to `W` by sending the
generators to the shift, to the doubling at position `0`, and to the translations by `1`, `m` and
`κ m ^ 2` at position `n`. The parameters `m` and `κ` are hidden in a computation: for `n = 2 e`,
program number `e` runs on input `e`. If it stops, then `m = 2 ^ i`, where `i` counts the step
bounds that are too small for it to stop, and `κ` is `2` if its value is `1` and `1` otherwise. If
it never stops, or if `n` is odd, all pairs `m = 2 ^ j`, `κ = 1` are used. The group is the image of
the free group in the product of these copies of `W`.

* It is torsion-free because `W` is.
* Its word problem is solvable. A word of length `L` depends only on the positions at distance at
  most `L` from its starting position, so the values `n ≤ 2 L + 1` and finitely many starting
  positions suffice. Up to a power of `2`, its translation is `X + m Y + κ m ^ 2 Z` for integers
  `X`, `Y` and `Z` with `|X| < 2 ^ (2 L)` and `|Y| < 2 ^ (2 L)`. For `m = 2 ^ i` with `i ≥ 2 L` this
  vanishes only if `X = Y = Z = 0`, so running each program with step bound `2 L` suffices.
* Let `a`, `b` and `c` be the commutators of the doubling, moved to position `n`, with the three
  translations. If the computation for `n` stops, then `b = a ^ m` and `c = b ^ (κ m)`, and `a` is
  conjugate to `b`. In every overgroup, `t a t⁻¹ = b` implies `t b t⁻¹ = b ^ m`, and this is `c`
  exactly when `κ = 1`.

Suppose that the group embeds in a finitely generated group with solvable conjugacy problem. Given
`e`, decide there whether `a` and `b` are conjugate for `n = 2 e`. If they are, search for `t` with
`t a t⁻¹ = b` and return `1` if `t b t⁻¹ = c` and `0` otherwise; if they are not, return `0`. This
program always stops. On its own number it returns `1` if `κ = 1` and `0` if `κ = 2`, against the
choice of `κ`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.21 (D. J.
Collins) (not read; unverified). UnsolvedMath record UM-00700305 (`KOU-5.21`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Groups are finitely generated, the setting in which the word and conjugacy problems are defined and
the setting of Darbinyan's theorem. A finitely generated group is written `F ⧸ N` for a normal
subgroup `N` of a free group `F` of finite rank; its word problem is solvable when membership of
words (lists of letters) in `N` is computable, and its conjugacy problem is solvable when conjugacy
of pairs of words modulo `N` is computable (`WordProblemSolvable` and `ConjugacyProblemSolvable` of
the Kourovka 12.98 entry, reused here). Both notions do not depend on the finite generating set.
Torsion-free: no non-trivial element of finite order.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TorsionFreeWordProblemConjugacyEmbeddingKourovka5Problem21Wanted

open MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted
  (WordProblemSolvable ConjugacyProblemSolvable)
open MathlibExt.GroupTheory.WordProblemSolvableShared (Word exists_computable_word_translation)

/-- Kourovka 5.21 (D. J. Collins): every finitely generated torsion-free group with solvable word
problem embeds in a finitely generated group with solvable conjugacy problem. Finitely generated
groups are written `F ⧸ N` for a normal subgroup `N` of a free group `F` of finite rank. -/
def torsionFreeSolvableWordProblemEmbeds : Prop :=
  ∀ (n : ℕ) (M : Subgroup (FreeGroup (Fin n))) [M.Normal],
    (∀ g : FreeGroup (Fin n) ⧸ M, g ≠ 1 → ¬ IsOfFinOrder g) → WordProblemSolvable M →
      ∃ (m : ℕ) (N : Subgroup (FreeGroup (Fin m))) (_ : N.Normal), ConjugacyProblemSolvable N ∧
        ∃ f : FreeGroup (Fin n) ⧸ M →* FreeGroup (Fin m) ⧸ N, Function.Injective f

/-! ### The ambient group -/

/-- The wreath product `(ℚ ⋊ ℤ) ≀ ℤ` in coordinates. An element moves the position by `shift`, and
at position `p` it carries the affine map `x ↦ 2 ^ scale p * x + trans p`. A product is read from
left to right: its second factor starts where the first one ends. -/
@[ext]
private structure Motion where
  shift : ℤ
  scale : ℤ → ℤ
  trans : ℤ → ℚ

namespace Motion

private instance instMul : Mul Motion where
  mul a b := ⟨a.shift + b.shift, fun p => a.scale p + b.scale (p + a.shift),
    fun p => a.trans p + 2 ^ a.scale p * b.trans (p + a.shift)⟩

private instance instOne : One Motion := ⟨⟨0, 0, 0⟩⟩

private instance instInv : Inv Motion where
  inv a := ⟨-a.shift, fun p => -a.scale (p - a.shift),
    fun p => -(2 ^ (-a.scale (p - a.shift)) * a.trans (p - a.shift))⟩

private theorem one_def : (1 : Motion) = ⟨0, 0, 0⟩ := rfl

private theorem mul_def (a b : Motion) : a * b =
    ⟨a.shift + b.shift, fun p => a.scale p + b.scale (p + a.shift),
      fun p => a.trans p + 2 ^ a.scale p * b.trans (p + a.shift)⟩ := rfl

private theorem inv_def (a : Motion) : a⁻¹ = ⟨-a.shift, fun p => -a.scale (p - a.shift),
    fun p => -(2 ^ (-a.scale (p - a.shift)) * a.trans (p - a.shift))⟩ := rfl

private instance instGroup : Group Motion where
  mul_assoc a b c := by
    simp only [mul_def, mk.injEq]
    refine ⟨add_assoc .., funext fun p => ?_, funext fun p => ?_⟩
    · rw [add_assoc, add_assoc p]
    · rw [zpow_add₀ two_ne_zero, add_assoc p]
      ring
  one_mul a := by simp [mul_def, one_def]
  mul_one a := by simp [mul_def, one_def]
  inv_mul_cancel a := by simp [mul_def, inv_def, one_def, Pi.zero_def, sub_eq_add_neg]

private theorem scale_pow (e : ℤ → ℤ) (k : ℕ) :
    (⟨0, e, 0⟩ : Motion) ^ k = ⟨0, fun p => k * e p, 0⟩ := by
  induction k with
  | zero => simp [one_def, Pi.zero_def]
  | succ k ih => rw [pow_succ, ih]; ext <;> simp [mul_def, add_mul]

private theorem trans_pow (t : ℤ → ℚ) (k : ℕ) :
    (⟨0, 0, t⟩ : Motion) ^ k = ⟨0, 0, fun p => k * t p⟩ := by
  induction k with
  | zero => simp [one_def, Pi.zero_def]
  | succ k ih => rw [pow_succ, ih]; ext <;> simp [mul_def, add_mul]

/-- The group is torsion-free: the shift, then the exponents, then the translations vanish. -/
private theorem eq_one_of_pow_eq_one (a : Motion) {k : ℕ} (hk : k ≠ 0) (h : a ^ k = 1) :
    a = 1 := by
  have hshift (j : ℕ) : (a ^ j).shift = j * a.shift := by
    induction j with
    | zero => simp [one_def]
    | succ j ih => simp [pow_succ, mul_def, ih, add_mul]
  have hs : a.shift = 0 := by simpa [h, one_def, hk] using hshift k
  have hscale (j : ℕ) (p : ℤ) : (a ^ j).scale p = j * a.scale p := by
    induction j with
    | zero => simp [one_def]
    | succ j ih => simp [pow_succ, mul_def, ih, hshift, hs, add_mul]
  have he : a.scale = 0 := funext fun p => by simpa [h, one_def, hk] using hscale k p
  obtain ⟨_, _, t⟩ := a
  obtain rfl : _ = 0 := hs
  obtain rfl : _ = 0 := he
  rw [trans_pow] at h
  have ht : t = 0 := funext fun p => by simpa [one_def, hk] using congrFun (congrArg trans h) p
  rw [ht, one_def]

end Motion

/-! ### Words as motions -/

private def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The size of the translation made by each generator. -/
private def weight (m κ : ℕ) (i : Fin 5) : ℕ :=
  if i = 2 then 1 else if i = 3 then m else if i = 4 then κ * m ^ 2 else 0

/-- Generator `0` moves one step, generator `1` doubles at position `0`, and the others translate at
position `n`. The letter `(i, false)` stands for the inverse of generator `i`. -/
private def letter (n m κ : ℕ) (a : Fin 5 × Bool) : Motion where
  shift := if a.1 = 0 then sgn a.2 else 0
  scale p := if a.1 = 1 ∧ p = 0 then sgn a.2 else 0
  trans p := if p = n then sgn a.2 * weight m κ a.1 else 0

/-- The motion of a word for the parameters `n`, `m` and `κ`. -/
private def walk (n m κ : ℕ) : FreeGroup (Fin 5) →* Motion :=
  FreeGroup.lift fun i => letter n m κ (i, true)

private theorem walk_nil (n m κ : ℕ) : walk n m κ (FreeGroup.mk []) = 1 := map_one _

private theorem walk_append (n m κ : ℕ) (u v : Word 5) : walk n m κ (FreeGroup.mk (u ++ v)) =
    walk n m κ (FreeGroup.mk u) * walk n m κ (FreeGroup.mk v) := by
  rw [← FreeGroup.mul_mk, map_mul]

private theorem walk_cons (n m κ : ℕ) (a : Fin 5 × Bool) (w : Word 5) :
    walk n m κ (FreeGroup.mk (a :: w)) = letter n m κ a * walk n m κ (FreeGroup.mk w) := by
  obtain ⟨i, b⟩ := a
  rw [← List.singleton_append, walk_append]
  congr 1
  cases b
  · rw [FreeGroup.mk_eq_inv_of, map_inv, walk, FreeGroup.lift_apply_of, Motion.inv_def]
    ext p <;> fin_cases i <;> simp [letter, sgn, weight, neg_ite]
  · rw [FreeGroup.mk_eq_of, walk, FreeGroup.lift_apply_of]

private theorem walk_shift (n m κ n' m' κ' : ℕ) (w : Word 5) :
    (walk n m κ (FreeGroup.mk w)).shift = (walk n' m' κ' (FreeGroup.mk w)).shift := by
  induction w with
  | nil => rw [walk_nil, walk_nil]
  | cons a w ih => simp only [walk_cons, Motion.mul_def, letter, ih]

/-- A word of length `L` only depends on which positions at distance at most `L` from its start are
the two special positions `0` and `n`. -/
private theorem walk_congr (m κ : ℕ) {n n' : ℕ} (w : Word 5) {p p' : ℤ}
    (h₀ : ∀ q : ℤ, |q| ≤ w.length → (p + q = 0 ↔ p' + q = 0))
    (h₁ : ∀ q : ℤ, |q| ≤ w.length → (p + q = n ↔ p' + q = n')) :
    (walk n m κ (FreeGroup.mk w)).scale p = (walk n' m κ (FreeGroup.mk w)).scale p' ∧
    (walk n m κ (FreeGroup.mk w)).trans p = (walk n' m κ (FreeGroup.mk w)).trans p' := by
  induction w generalizing p p' with
  | nil => simp [walk_nil, Motion.one_def]
  | cons a w ih =>
    have hd : |if a.1 = 0 then sgn a.2 else 0| ≤ 1 := by cases a.2 <;> split_ifs <;> simp [sgn]
    simp only [walk_cons, Motion.mul_def, letter]
    generalize (if a.1 = 0 then sgn a.2 else 0) = d at hd ⊢
    have hq (q : ℤ) (hq : |q| ≤ w.length) : |d + q| ≤ (a :: w).length := by
      rw [List.length_cons]
      push_cast
      linarith [abs_add_le d q]
    have h0 : p = 0 ↔ p' = 0 := by simpa using h₀ 0 (by rw [abs_zero]; positivity)
    have h1 : p = n ↔ p' = n' := by simpa using h₁ 0 (by rw [abs_zero]; positivity)
    obtain ⟨he, ht⟩ := ih (p := p + d) (p' := p' + d)
      (fun q h => by simpa only [add_assoc] using h₀ (d + q) (hq q h))
      (fun q h => by simpa only [add_assoc] using h₁ (d + q) (hq q h))
    simp only [he, ht, h0, h1, and_self]

/-- The exponent of a word does not depend on `m` and `κ`, and its translation is an integer
combination of `1`, `m` and `κ m ^ 2`, up to a power of `2`. -/
private theorem walk_eq_combination (n : ℕ) (w : Word 5) (p : ℤ) (E : ℕ) (hE : w.length ≤ E) :
    ∃ X Y Z e : ℤ, |X| < 2 ^ (E + w.length) ∧ |Y| < 2 ^ (E + w.length) ∧
      ∀ m κ : ℕ, (walk n m κ (FreeGroup.mk w)).scale p = e ∧
        2 ^ E * (walk n m κ (FreeGroup.mk w)).trans p = X + m * Y + κ * m ^ 2 * Z := by
  induction w generalizing p E with
  | nil => exact ⟨0, 0, 0, 0, by simp, by simp, by simp [walk_nil, Motion.one_def]⟩
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    rw [List.length_cons] at hE ⊢
    by_cases hi : i = 1 ∧ p = 0
    · obtain ⟨E', hE', h₁, h₂⟩ : ∃ E' : ℕ, (E' : ℤ) = E + sgn b ∧ w.length ≤ E' ∧ E' ≤ E + 1 := by
        cases b
        · exact ⟨E - 1, by simp only [sgn, Bool.false_eq_true, ite_false]; omega, by omega,
            by omega⟩
        · exact ⟨E + 1, by simp [sgn], by omega, le_rfl⟩
      obtain ⟨X, Y, Z, e, hX, hY, h⟩ := ih p E' h₁
      have hpow : (2 : ℤ) ^ (E' + w.length) ≤ 2 ^ (E + (w.length + 1)) :=
        pow_le_pow_right₀ one_le_two (by omega)
      refine ⟨X, Y, Z, sgn b + e, hX.trans_le hpow, hY.trans_le hpow, fun m κ => ?_⟩
      obtain ⟨he, ht⟩ := h m κ
      refine ⟨by simp [walk_cons, Motion.mul_def, letter, hi, ← he], ?_⟩
      rw [← ht, ← zpow_natCast (2 : ℚ) E', hE', zpow_add₀ two_ne_zero, zpow_natCast]
      simp [walk_cons, Motion.mul_def, letter, hi, weight, mul_assoc]
    · obtain ⟨X, Y, Z, e, hX, hY, h⟩ := ih (p + if i = 0 then sgn b else 0) E (by omega)
      let u : ℤ := if p = n then sgn b * 2 ^ E else 0
      have hu : |u| ≤ 2 ^ E := by
        cases b <;> simp only [u, sgn] <;> split_ifs <;> simp
      have hpow : (2 : ℤ) ^ (E + w.length) + 2 ^ E ≤ 2 ^ (E + (w.length + 1)) := by
        have : (2 : ℤ) ^ E ≤ 2 ^ (E + w.length) := pow_le_pow_right₀ one_le_two (by omega)
        rw [← add_assoc, pow_succ]
        linarith
      have bound (T : ℤ) (hT : |T| < 2 ^ (E + w.length)) (c : Prop) [Decidable c] :
          |T + if c then u else 0| < 2 ^ (E + (w.length + 1)) := by
        refine lt_of_lt_of_le ?_ hpow
        refine (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hT ?_)
        split_ifs
        · exact hu
        · simp
      refine ⟨X + if i = 2 then u else 0, Y + if i = 3 then u else 0, Z + if i = 4 then u else 0,
        e, bound X hX _, bound Y hY _, fun m κ => ?_⟩
      obtain ⟨he, ht⟩ := h m κ
      refine ⟨by simp [walk_cons, Motion.mul_def, letter, hi, he], ?_⟩
      simp only [walk_cons, Motion.mul_def, letter, hi, ite_false, zpow_zero, one_mul, mul_add, ht]
      by_cases hp : p = n <;> fin_cases i <;> simp [u, hp, weight] <;> ring

private theorem eq_zero_of_combination {X Y Z : ℤ} {a b κ : ℕ} (hX : |X| < 2 ^ b)
    (hY : |Y| < 2 ^ b) (hab : b ≤ a) (hκ : κ ≠ 0)
    (h : X + 2 ^ a * Y + κ * (2 ^ a) ^ 2 * Z = 0) : X = 0 ∧ Y = 0 ∧ Z = 0 := by
  have hp : (2 : ℤ) ^ b ≤ 2 ^ a := pow_le_pow_right₀ one_le_two hab
  have hX0 : X = 0 := Int.eq_zero_of_abs_lt_dvd
    ⟨-(Y + κ * 2 ^ a * Z), by linear_combination h⟩ (hX.trans_le hp)
  have h2 : (2 : ℤ) ^ a ≠ 0 := by positivity
  have hYZ : Y + κ * 2 ^ a * Z = 0 := by
    apply (mul_eq_zero.mp (?_ : (2 : ℤ) ^ a * (Y + κ * 2 ^ a * Z) = 0)).resolve_left h2
    linear_combination h - hX0
  have hY0 : Y = 0 := Int.eq_zero_of_abs_lt_dvd
    ⟨-(κ * Z), by linear_combination hYZ⟩ (hY.trans_le hp)
  rw [hY0, zero_add] at hYZ
  exact ⟨hX0, hY0, (mul_eq_zero.mp hYZ).resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.mpr hκ) h2)⟩

/-- A word that is trivial at a position for one large power `m = 2 ^ a` is trivial there for all
`m` and `κ`. -/
private theorem walk_eq_zero_of_large {n a κ : ℕ} {w : Word 5} {p : ℤ} (ha : 2 * w.length ≤ a)
    (hκ : κ ≠ 0) (he : (walk n (2 ^ a) κ (FreeGroup.mk w)).scale p = 0)
    (ht : (walk n (2 ^ a) κ (FreeGroup.mk w)).trans p = 0) (m' κ' : ℕ) :
    (walk n m' κ' (FreeGroup.mk w)).scale p = 0 ∧
      (walk n m' κ' (FreeGroup.mk w)).trans p = 0 := by
  obtain ⟨X, Y, Z, e, hX, hY, h⟩ := walk_eq_combination n w p w.length le_rfl
  obtain ⟨h₁, h₂⟩ := h (2 ^ a) κ
  obtain ⟨h₃, h₄⟩ := h m' κ'
  rw [ht, mul_zero] at h₂
  obtain ⟨rfl, rfl, rfl⟩ := eq_zero_of_combination (a := a) hX hY (by omega) hκ
    (by exact_mod_cast h₂.symm)
  exact ⟨by rw [h₃, ← h₁, he], by simpa using h₄⟩

/-! ### The hidden parameters -/

open Nat.Partrec (Code)

/-- The value of program number `n / 2` on its own number under the step bound `j`, for even `n`. -/
private def reply (n j : ℕ) : Option ℕ :=
  if n % 2 = 0 then Code.evaln j (Denumerable.ofNat Code (n / 2)) (n / 2) else none

/-- The number of step bounds below `j` under which the program does not stop. -/
private def stage (n j : ℕ) : ℕ := ((List.range j).filter fun k => reply n k = none).length

/-- The parameter `κ`: `2` if the program returns `1` under the step bound `j`, `1` otherwise. -/
private def kind (n j : ℕ) : ℕ := if reply n j = some 1 then 2 else 1

/-- The reply no longer changes after the step bound `j`. -/
private def Settled (n j : ℕ) : Prop := ∀ k, j ≤ k → reply n k = reply n j

private theorem kind_ne_zero (n j : ℕ) : kind n j ≠ 0 := by
  unfold kind
  split_ifs <;> simp

private theorem settled_of_ne_none {n j : ℕ} (h : reply n j ≠ none) : Settled n j := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h
  intro k hk
  rw [hv]
  unfold reply at hv ⊢
  split_ifs at hv ⊢
  exact Code.evaln_mono hk hv

private theorem stage_succ (n j : ℕ) :
    stage n (j + 1) = stage n j + if reply n j = none then 1 else 0 := by
  unfold stage
  rw [List.range_succ, List.filter_append, List.length_append]
  split_ifs with h <;> simp [h]

private theorem stage_mono (n : ℕ) : Monotone (stage n) :=
  monotone_nat_of_le_succ fun j => by rw [stage_succ]; exact Nat.le_add_right _ _

private theorem stage_of_none {n j : ℕ} (h : reply n j = none) : stage n j = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj : reply n j = none := by
      by_contra hj
      exact hj ((settled_of_ne_none hj _ j.le_succ).symm.trans h)
    rw [stage_succ, ih hj, ite_eq_left hj]

private theorem stage_eq {n j k : ℕ} (hjk : j ≤ k) (h : reply n j ≠ none) :
    stage n k = stage n j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [stage_succ, ih, ite_eq_right, add_zero]
    rwa [settled_of_ne_none h k hk]

private theorem settled_eq {n j k : ℕ} (hj : Settled n j) (hk : reply n k ≠ none) :
    stage n j = stage n k ∧ kind n j = kind n k := by
  rcases le_total j k with hle | hle
  · have hr := hj k hle
    exact ⟨(stage_eq hle (hr ▸ hk)).symm, by unfold kind; rw [hr]⟩
  · have hr := settled_of_ne_none hk j hle
    exact ⟨stage_eq hle hk, by unfold kind; rw [hr]⟩

/-! ### The group and its word problem -/

/-- The motion of a word for the parameters found under the step bound `j`. -/
private abbrev factor (n j : ℕ) : FreeGroup (Fin 5) →* Motion :=
  walk n (2 ^ stage n j) (kind n j)

/-- The relations of the group: the words that are trivial for all settled parameters. -/
private def relations : Subgroup (FreeGroup (Fin 5)) :=
  ⨅ (n) (j) (_ : Settled n j), (factor n j).ker

private theorem mem_relations {x : FreeGroup (Fin 5)} :
    x ∈ relations ↔ ∀ n j, Settled n j → factor n j x = 1 := by
  simp [relations, Subgroup.mem_iInf, MonoidHom.mem_ker]

private instance instNormalRelations : relations.Normal where
  conj_mem x hx g := mem_relations.mpr fun n j h => by simp [mem_relations.mp hx n j h]

private theorem not_isOfFinOrder (g : FreeGroup (Fin 5) ⧸ relations) (hg : g ≠ 1) :
    ¬ IsOfFinOrder g := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, h⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_relations] at h
  refine hg ((QuotientGroup.eq_one_iff _).mpr (mem_relations.mpr fun n j hj => ?_))
  exact Motion.eq_one_of_pow_eq_one _ hk.ne' (by rw [← map_pow]; exact h n j hj)

/-- One step of the evaluation of a word. The state is the position, moved by `B` to make it a
natural number, an exponent, and the positive and negative parts of a translation. -/
private def step (B n m κ : ℕ) (S : ℕ × ℕ × ℕ × ℕ) (a : Fin 5 × Bool) : ℕ × ℕ × ℕ × ℕ :=
  (if a.1 = 0 then (if a.2 = true then S.1 + 1 else S.1 - 1) else S.1,
    if a.1 = 1 ∧ S.1 = B then (if a.2 = true then S.2.1 + 1 else S.2.1 - 1) else S.2.1,
    if S.1 = B + n ∧ a.2 = true then S.2.2.1 + weight m κ a.1 * 2 ^ S.2.1 else S.2.2.1,
    if S.1 = B + n ∧ a.2 = false then S.2.2.2 + weight m κ a.1 * 2 ^ S.2.1 else S.2.2.2)

private theorem foldl_step (B n m κ : ℕ) (w : Word 5) (S : ℕ × ℕ × ℕ × ℕ)
    (hP : w.length ≤ S.1) (hE : w.length ≤ S.2.1) :
    ((w.foldl (step B n m κ) S).1 : ℤ) = S.1 + (walk n m κ (FreeGroup.mk w)).shift ∧
    ((w.foldl (step B n m κ) S).2.1 : ℤ) =
      S.2.1 + (walk n m κ (FreeGroup.mk w)).scale (S.1 - B) ∧
    ((w.foldl (step B n m κ) S).2.2.1 : ℚ) - (w.foldl (step B n m κ) S).2.2.2 =
      S.2.2.1 - S.2.2.2 + 2 ^ S.2.1 * (walk n m κ (FreeGroup.mk w)).trans (S.1 - B) := by
  induction w generalizing S with
  | nil => simp [walk_nil, Motion.one_def]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    obtain ⟨P, E, V, V'⟩ := S
    simp only [List.length_cons] at hP hE
    have hB : (P : ℤ) - B = 0 ↔ P = B := by omega
    have hn : (P : ℤ) - B = n ↔ P = B + n := by omega
    have h₁ : ((step B n m κ (P, E, V, V') (i, b)).1 : ℤ) = P + if i = 0 then sgn b else 0 := by
      cases b <;> simp only [step, sgn] <;> split_ifs <;> simp_all; omega
    have h₂ : ((step B n m κ (P, E, V, V') (i, b)).2.1 : ℤ) =
        E + if i = 1 ∧ (P : ℤ) - B = 0 then sgn b else 0 := by
      cases b <;> simp only [step, sgn, hB] <;> split_ifs <;> simp_all; omega
    have h₃ : ((step B n m κ (P, E, V, V') (i, b)).2.2.1 : ℚ) -
        (step B n m κ (P, E, V, V') (i, b)).2.2.2 =
        V - V' + 2 ^ E * if (P : ℤ) - B = n then (sgn b : ℚ) * weight m κ i else 0 := by
      cases b <;> simp only [step, sgn, hn] <;> split_ifs <;> simp_all <;> ring
    have hsgn (c : Prop) [Decidable c] : -1 ≤ if c then sgn b else 0 := by
      cases b <;> split_ifs <;> simp [sgn]
    have hP' := hsgn (i = 0)
    have hE' := hsgn (i = 1 ∧ (P : ℤ) - B = 0)
    obtain ⟨g₁, g₂, g₃⟩ := ih (step B n m κ (P, E, V, V') (i, b)) (by omega) (by omega)
    rw [List.foldl_cons, walk_cons, Motion.mul_def, letter, g₁, g₂, g₃, h₁, h₂, h₃,
      ← zpow_natCast (2 : ℚ) (step B n m κ (P, E, V, V') (i, b)).2.1, h₂, zpow_add₀ two_ne_zero,
      zpow_natCast, add_sub_right_comm]
    exact ⟨by ring, by ring, by ring⟩

/-- The word `w` is trivial for the parameters found under the step bound `2 * w.length`, when it is
read from position `r - w.length - 1`. -/
private def Check (w : Word 5) (n r : ℕ) : Prop :=
  let S := w.foldl (step (2 * w.length + 1) n (2 ^ stage n (2 * w.length))
    (kind n (2 * w.length))) (w.length + r, w.length, 0, 0)
  S.1 = w.length + r ∧ S.2.1 = w.length ∧ S.2.2.1 = S.2.2.2

private theorem check_iff (w : Word 5) (n r : ℕ) : Check w n r ↔
    (factor n (2 * w.length) (FreeGroup.mk w)).shift = 0 ∧
    (factor n (2 * w.length) (FreeGroup.mk w)).scale (r - w.length - 1) = 0 ∧
    (factor n (2 * w.length) (FreeGroup.mk w)).trans (r - w.length - 1) = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := foldl_step (2 * w.length + 1) n (2 ^ stage n (2 * w.length))
    (kind n (2 * w.length)) w (w.length + r, w.length, 0, 0) (Nat.le_add_right _ _) le_rfl
  have hp : ((w.length + r : ℕ) : ℤ) - (2 * w.length + 1 : ℕ) = r - w.length - 1 := by
    push_cast; ring
  simp only [hp, Nat.cast_zero, sub_zero, zero_add] at h₁ h₂ h₃
  unfold Check factor
  refine and_congr (by omega) (and_congr (by omega) ?_)
  rw [← Nat.cast_inj (R := ℚ), ← sub_eq_zero, h₃, mul_eq_zero, or_iff_right (by positivity)]

/-- Every position can be replaced by one of finitely many that look the same within distance `L`,
after replacing a large `n` by `2 * L + 1`. -/
private theorem exists_window (L n : ℕ) (p : ℤ) : ∃ n' r : ℕ, n' < 2 * L + 2 ∧ r < 4 * L + 3 ∧
    (n' = n ∨ n' = 2 * L + 1) ∧
    (∀ q : ℤ, |q| ≤ L → (p + q = 0 ↔ (r - L - 1 : ℤ) + q = 0)) ∧
    (∀ q : ℤ, |q| ≤ L → (p + q = n ↔ (r - L - 1 : ℤ) + q = n')) := by
  simp only [abs_le]
  by_cases hn : n ≤ 2 * L + 1
  · by_cases hp : -L - 1 ≤ p ∧ p ≤ 3 * L + 1
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = p + L + 1 := ⟨(p + L + 1).toNat, by omega⟩
      exact ⟨n, r, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨n, 0, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hp : -L ≤ p ∧ p ≤ L
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = p + L + 1 := ⟨(p + L + 1).toNat, by omega⟩
      exact ⟨2 * L + 1, r, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hp' : -L ≤ p - n ∧ p - n ≤ L
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = 3 * L + 2 + (p - n) :=
          ⟨(3 * L + 2 + (p - n)).toNat, by omega⟩
        exact ⟨2 * L + 1, r, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨2 * L + 1, 0, by omega, by omega, by omega, by omega, by omega⟩

private theorem mem_relations_iff (w : Word 5) : FreeGroup.mk w ∈ relations ↔
    ∀ n < 2 * w.length + 2, ∀ r < 4 * w.length + 3, Check w n r := by
  rw [mem_relations]
  constructor
  · intro h n _ r _
    rw [check_iff]
    by_cases hs : Settled n (2 * w.length)
    · simp [h n _ hs, Motion.one_def]
    · -- The program stops later, so the word is trivial for a larger power of `2`.
      have hnone : reply n (2 * w.length) = none := by
        by_contra hne
        exact hs (settled_of_ne_none hne)
      obtain ⟨k, hk, hne⟩ : ∃ k, 2 * w.length ≤ k ∧ reply n k ≠ none := by
        by_contra! hcon
        exact hs fun k hk => by rw [hcon k hk, hnone]
      have h1 := h n k (settled_of_ne_none hne)
      refine ⟨?_, walk_eq_zero_of_large (a := stage n k) ?_ (kind_ne_zero n k) ?_ ?_ _ _⟩
      · rw [walk_shift _ _ _ n (2 ^ stage n k) (kind n k), h1]; rfl
      · exact (stage_of_none hnone).symm.le.trans (stage_mono n hk)
      · rw [h1]; rfl
      · rw [h1]; rfl
  · intro h n j hj
    obtain ⟨hshift, -⟩ := (check_iff w 0 0).mp (h 0 (by omega) 0 (by omega))
    suffices hp : ∀ p : ℤ, (factor n j (FreeGroup.mk w)).scale p = 0 ∧
        (factor n j (FreeGroup.mk w)).trans p = 0 by
      ext p
      · rw [walk_shift _ _ _ 0 (2 ^ stage 0 (2 * w.length)) (kind 0 (2 * w.length)), hshift]; rfl
      · rw [(hp p).1]; rfl
      · rw [(hp p).2]; rfl
    intro p
    obtain ⟨n', r, hn', hr, hcase, h₀, h₁⟩ := exists_window w.length n p
    obtain ⟨-, he, ht⟩ := (check_iff w n' r).mp (h n' hn' r hr)
    obtain ⟨hce, hct⟩ := walk_congr (2 ^ stage n j) (kind n j) w h₀ h₁
    rw [hce, hct]
    by_cases hnone : reply n' (2 * w.length) = none
    · exact walk_eq_zero_of_large (stage_of_none hnone).symm.le (kind_ne_zero _ _) he ht _ _
    · obtain rfl : n' = n := hcase.resolve_right fun hodd => hnone (by
        unfold reply
        rw [ite_eq_right (by omega)])
      obtain ⟨hs, hk⟩ := settled_eq hj hnone
      rw [hs, hk]
      exact ⟨he, ht⟩

/-! ### The check is primitive recursive -/

section Primrec

open Primrec

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private theorem primrec_weight :
    Primrec fun q : (ℕ × ℕ) × Fin 5 => weight q.1.1 q.1.2 q.2 := by
  have hc (i : Fin 5) : PrimrecPred fun q : (ℕ × ℕ) × Fin 5 => q.2 = i :=
    Primrec.eq.comp snd (const i)
  exact ite (hc 2) (const 1) (ite (hc 3) (fst.comp fst) (ite (hc 4)
    (nat_mul.comp (snd.comp fst) (primrec_pow.comp (fst.comp fst) (const 2))) (const 0)))

private theorem primrec_step :
    Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (Fin 5 × Bool) =>
      step q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2 := by
  let Q := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (Fin 5 × Bool)
  have hB : Primrec fun q : Q => q.1.1 := fst.comp fst
  have hn : Primrec fun q : Q => q.1.2.1 := fst.comp (snd.comp fst)
  have hc : Primrec fun q : Q => q.1.2.2 := snd.comp (snd.comp fst)
  have hS : Primrec fun q : Q => q.2.1 := fst.comp snd
  have ha : Primrec fun q : Q => q.2.2 := snd.comp snd
  have hE := fst.comp (snd.comp hS)
  have hV := snd.comp (snd.comp hS)
  have hb (b : Bool) := Primrec.eq.comp (snd.comp ha) (const b)
  have hi (i : Fin 5) := Primrec.eq.comp (fst.comp ha) (const i)
  have ht := nat_mul.comp (primrec_weight.comp (pair hc (fst.comp ha)))
    (primrec_pow.comp (const 2) hE)
  have hp := Primrec.eq.comp (fst.comp hS) (nat_add.comp hB hn)
  have hpm {f : Q → ℕ} (hf : Primrec f) :=
    ite (hb true) (nat_add.comp hf (const 1)) (nat_sub.comp hf (const 1))
  exact pair (ite (hi 0) (hpm (fst.comp hS)) (fst.comp hS))
    (pair (ite ((hi 1).and (Primrec.eq.comp (fst.comp hS) hB)) (hpm hE) hE)
      (pair (ite (hp.and (hb true)) (nat_add.comp (fst.comp hV) ht) (fst.comp hV))
        (ite (hp.and (hb false)) (nat_add.comp (snd.comp hV) ht) (snd.comp hV))))

private theorem primrec_reply : Primrec₂ reply :=
  have he := nat_div.comp fst (const 2)
  ite (Primrec.eq.comp (nat_mod.comp fst (const 2)) (const 0))
    (Code.primrec_evaln.comp (pair (pair snd ((Primrec.ofNat Code).comp he)) he)) (const none)

private theorem primrec_stage : Primrec₂ stage := by
  have h : PrimrecRel fun k n : ℕ => reply n k = none :=
    Primrec.eq.comp (primrec_reply.comp snd fst) (const none)
  exact list_length.comp (h.listFilter.comp (list_range.comp snd) fst)

private theorem primrec_kind : Primrec₂ kind :=
  ite (Primrec.eq.comp primrec_reply (const (some 1))) (const 2) (const 1)

private theorem primrec_check : PrimrecRel fun (r : ℕ) (q : Word 5 × ℕ) => Check q.1 q.2 r := by
  have hL : Primrec fun q : ℕ × Word 5 × ℕ => q.2.1.length := list_length.comp (fst.comp snd)
  have hn : Primrec fun q : ℕ × Word 5 × ℕ => q.2.2 := snd.comp snd
  have hP := nat_add.comp hL fst
  have hJ := nat_mul.comp (const 2) hL
  have hpar := pair (nat_add.comp hJ (const 1)) (pair hn
    (pair (primrec_pow.comp (const 2) (primrec_stage.comp hn hJ)) (primrec_kind.comp hn hJ)))
  have hf := list_foldl (fst.comp snd) (pair hP (pair hL (const ((0, 0) : ℕ × ℕ))))
    (primrec_step.comp (pair (hpar.comp fst) snd)).to₂
  exact (Primrec.eq.comp (fst.comp hf) hP).and ((Primrec.eq.comp (fst.comp (snd.comp hf)) hL).and
    (Primrec.eq.comp (fst.comp (snd.comp (snd.comp hf))) (snd.comp (snd.comp (snd.comp hf)))))

private theorem wordProblemSolvable_relations : WordProblemSolvable relations := by
  have hL : Primrec fun w : Word 5 => w.length := list_length
  have h₁ : PrimrecRel fun (n : ℕ) (w : Word 5) => ∀ r ∈ List.range (4 * w.length + 3),
      Check w n r :=
    primrec_check.forall_mem_list.comp (list_range.comp (nat_add.comp (nat_mul.comp (const 4)
      (hL.comp snd)) (const 3))) (pair snd fst)
  have h₂ : PrimrecPred fun w : Word 5 => ∀ n ∈ List.range (2 * w.length + 2),
      ∀ r ∈ List.range (4 * w.length + 3), Check w n r :=
    h₁.forall_mem_list.comp (list_range.comp (nat_add.comp (nat_mul.comp (const 2) hL)
      (const 2))) Primrec.id
  exact h₂.computablePred.of_eq fun w => by simp [mem_relations_iff]

end Primrec

/-! ### Conjugate elements with hidden exponents -/

/-- The doubling, or its inverse, moved to position `n`. -/
private def double (n : ℕ) (b : Bool) : Word 5 :=
  List.replicate n (0, false) ++ (1, b) :: List.replicate n (0, true)

/-- The commutator of the doubling at position `n` with generator `i`. -/
private def probe (i : Fin 5) (n : ℕ) : Word 5 :=
  double n true ++ (i, true) :: (double n false ++ [(i, false)])

private theorem walk_replicate (n m κ k : ℕ) (b : Bool) :
    walk n m κ (FreeGroup.mk (List.replicate k (0, b))) = ⟨k * sgn b, 0, 0⟩ := by
  induction k with
  | zero => simp [walk_nil, Motion.one_def]
  | succ k ih =>
    rw [List.replicate_succ, walk_cons, ih]
    ext <;> simp [Motion.mul_def, letter, weight, add_mul, add_comm]

private theorem walk_double (n' m κ n : ℕ) (b : Bool) :
    walk n' m κ (FreeGroup.mk (double n b)) = ⟨0, fun p => if p = n then sgn b else 0, 0⟩ := by
  rw [double, walk_append, walk_cons, walk_replicate, walk_replicate]
  ext p <;> simp [Motion.mul_def, letter, weight, sgn, ← sub_eq_add_neg, sub_eq_zero]

private theorem walk_probe (n' m κ n : ℕ) {i : Fin 5} (h₀ : i ≠ 0) (h₁ : i ≠ 1) :
    walk n' m κ (FreeGroup.mk (probe i n)) =
      ⟨0, 0, fun p => if p = n ∧ n = n' then (weight m κ i : ℚ) else 0⟩ := by
  rw [probe, walk_append, walk_cons, walk_append, walk_cons, walk_nil, walk_double, walk_double]
  ext p
  · simp [Motion.mul_def, Motion.one_def, letter, h₀]
  · by_cases hp : p = n <;> simp [Motion.mul_def, Motion.one_def, letter, h₀, h₁, hp, sgn]
  · rcases eq_or_ne n n' with rfl | hn
    · by_cases hp : p = n <;> simp [Motion.mul_def, Motion.one_def, letter, h₀, h₁, hp, sgn]
      ring
    · rcases eq_or_ne p n with rfl | hp
      · simp [Motion.mul_def, Motion.one_def, letter, h₀, h₁, hn, sgn]
      · by_cases hp' : p = n' <;>
          simp [Motion.mul_def, Motion.one_def, letter, h₀, h₁, hn, hn.symm, hp, hp', sgn]

/-- The class of a word in the group. -/
private abbrev cls (w : Word 5) : FreeGroup (Fin 5) ⧸ relations := (FreeGroup.mk w : _ ⧸ relations)

private theorem mk_eq_mk_iff {x y : FreeGroup (Fin 5)} :
    (x : FreeGroup (Fin 5) ⧸ relations) = y ↔
      ∀ n j, Settled n j → factor n j x = factor n j y := by
  rw [QuotientGroup.eq, mem_relations]
  simp only [map_mul, map_inv, inv_mul_eq_one]

section

variable {n k : ℕ}

private theorem cls_probe_two_ne_one (hk : reply n k ≠ none) : cls (probe 2 n) ≠ 1 := by
  intro h
  have h₁ := mem_relations.mp ((QuotientGroup.eq_one_iff _).mp h) n k (settled_of_ne_none hk)
  rw [walk_probe _ _ _ _ (by decide) (by decide)] at h₁
  simpa [weight, Motion.one_def] using congrFun (congrArg Motion.trans h₁) n

private theorem cls_probe_two_pow (hk : reply n k ≠ none) :
    cls (probe 2 n) ^ 2 ^ stage n k = cls (probe 3 n) := by
  rw [← QuotientGroup.mk_pow, mk_eq_mk_iff]
  intro n' j hj
  rw [map_pow, walk_probe _ _ _ _ (by decide) (by decide),
    walk_probe _ _ _ _ (by decide) (by decide), Motion.trans_pow, Motion.mk.injEq]
  refine ⟨rfl, rfl, funext fun p => ?_⟩
  split_ifs with h
  · obtain ⟨-, rfl⟩ := h
    simp [weight, (settled_eq hj hk).1]
  · simp

private theorem cls_probe_three_pow (hk : reply n k ≠ none) :
    cls (probe 3 n) ^ (kind n k * 2 ^ stage n k) = cls (probe 4 n) := by
  rw [← QuotientGroup.mk_pow, mk_eq_mk_iff]
  intro n' j hj
  rw [map_pow, walk_probe _ _ _ _ (by decide) (by decide),
    walk_probe _ _ _ _ (by decide) (by decide), Motion.trans_pow, Motion.mk.injEq]
  refine ⟨rfl, rfl, funext fun p => ?_⟩
  split_ifs with h
  · obtain ⟨-, rfl⟩ := h
    simp [weight, (settled_eq hj hk).1, (settled_eq hj hk).2, sq, mul_assoc]
  · simp

private theorem cls_double_conj (hk : reply n k ≠ none) :
    cls (double n true) ^ stage n k * cls (probe 2 n) * (cls (double n true) ^ stage n k)⁻¹ =
      cls (probe 3 n) := by
  rw [mul_inv_eq_iff_eq_mul, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, mk_eq_mk_iff]
  intro n' j hj
  rw [map_mul, map_mul, map_pow, walk_probe _ _ _ _ (by decide) (by decide),
    walk_probe _ _ _ _ (by decide) (by decide), walk_double, Motion.scale_pow]
  ext p
  · simp [Motion.mul_def]
  · simp [Motion.mul_def]
  · by_cases h : p = n ∧ n = n'
    · obtain ⟨rfl, rfl⟩ := h
      simp [Motion.mul_def, weight, (settled_eq hj hk).1, sgn]
    · simp [Motion.mul_def, h]

end

/-! ### The refutation -/

private theorem computable_probe (i : Fin 5) : Computable fun e : ℕ => probe i (2 * e) := by
  have hr (a : Fin 5 × Bool) : Primrec fun n : ℕ => List.replicate n a :=
    (Primrec.list_map Primrec.list_range (Primrec.const a).to₂).of_eq fun n => by
      rw [List.map_const', List.length_range]
  have hd (b : Bool) : Primrec fun n : ℕ => double n b :=
    Primrec.list_append.comp (hr _) (Primrec.list_cons.comp (Primrec.const _) (hr _))
  have hp : Primrec (probe i) := Primrec.list_append.comp (hd true) (Primrec.list_cons.comp
    (Primrec.const _) (Primrec.list_append.comp (hd false) (Primrec.const _)))
  exact (hp.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp

/--
Resolved false: Darbinyan (Invent. Math. 224 (2021), 987-997, abstract) shows that there are
finitely presented torsion-free groups with decidable word problem that embed in no finitely
generated group with decidable conjugacy problem; the Kourovka Archive answers 5.21 in the negative
(not read; unverified).
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.21 (D. J.
Collins) (not read; unverified); resolution: A. Darbinyan, Groups with decidable word problem that
do not embed in groups with decidable conjugacy problem, Invent. Math. 224 (2021), 987-997,
abstract: there exist finitely presented torsion-free groups with decidable word problem that cannot
be embedded in any finitely generated group with decidable conjugacy problem, answering Collins'
question; Kourovka Archive, Problem 5.21: answered in the negative (not read; unverified),
https://doi.org/10.1007/s00222-020-01022-0.
-/
theorem torsionFreeSolvableWordProblemEmbeds_refuted :
    ¬ torsionFreeSolvableWordProblemEmbeds := by
  classical
  intro h
  obtain ⟨m, N, hN, hconj, f, hf⟩ := h 5 relations not_isOfFinOrder wordProblemSolvable_relations
  obtain ⟨tr, htr, hspec⟩ := exists_computable_word_translation
    (f.comp (QuotientGroup.mk' relations)) (QuotientGroup.mk'_surjective N)
  let π (w : Word m) : FreeGroup (Fin m) ⧸ N := (FreeGroup.mk w : _ ⧸ N)
  have hπ (w : Word 5) : π (tr w) = f (cls w) := hspec w
  have π_toWord (x : FreeGroup (Fin m)) : π x.toWord = x := by simp only [π, FreeGroup.mk_toWord]
  -- The conjugacy test, and the test of a given conjugator that it contains.
  let conj (u v : Word m) : Bool :=
    decide (∃ x : FreeGroup (Fin m), x * FreeGroup.mk u * x⁻¹ * (FreeGroup.mk v)⁻¹ ∈ N)
  have hconj' : Computable₂ conj := hconj.decide
  have conj_iff (u v : Word m) : conj u v = true ↔ ∃ t, π t * π u * (π t)⁻¹ = π v := by
    simp only [conj, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x.toWord, mul_inv_eq_one.mp ?_⟩
      rw [π_toWord]
      exact (QuotientGroup.eq_one_iff _).mpr hx
    · rintro ⟨t, ht⟩
      exact ⟨FreeGroup.mk t, (QuotientGroup.eq_one_iff _).mp (mul_inv_eq_one.mpr ht)⟩
  let test (t u v : Word m) : Bool :=
    conj (t ++ u ++ FreeGroup.invRev t ++ FreeGroup.invRev v) []
  have test_iff (t u v : Word m) : test t u v = true ↔ π t * π u * (π t)⁻¹ = π v := by
    have hw : π (t ++ u ++ FreeGroup.invRev t ++ FreeGroup.invRev v) =
        π t * π u * (π t)⁻¹ * (π v)⁻¹ := rfl
    have h1 : π [] = 1 := rfl
    simp only [test, conj_iff, hw, h1, mul_inv_eq_one, mul_eq_left, exists_const]
  -- Decide whether the first two probes are conjugate. If they are, find a conjugator and test
  -- whether it takes the second probe to the third.
  let search (e k : ℕ) : Option Bool :=
    bif conj (tr (probe 2 (2 * e))) (tr (probe 3 (2 * e))) then
      (Encodable.decode k : Option (Word m)).bind fun t =>
        bif test t (tr (probe 2 (2 * e))) (tr (probe 3 (2 * e))) then
          some (test t (tr (probe 3 (2 * e))) (tr (probe 4 (2 * e)))) else none
    else some false
  have hprobe (i : Fin 5) : Computable fun e : ℕ => tr (probe i (2 * e)) :=
    htr.comp (computable_probe i)
  have htest (i j : Fin 5) : Computable fun q : (ℕ × ℕ) × Word m =>
      test q.2 (tr (probe i (2 * q.1.1))) (tr (probe j (2 * q.1.1))) := by
    have happ := (Primrec.list_append (α := Fin m × Bool)).to_comp
    have hinv : Computable (FreeGroup.invRev (α := Fin m)) :=
      (Primrec.list_reverse.comp (Primrec.list_map .id ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂)).to_comp
    have he : Computable fun q : (ℕ × ℕ) × Word m => q.1.1 :=
      Computable.fst.comp Computable.fst
    exact hconj'.comp (happ.comp (happ.comp (happ.comp Computable.snd ((hprobe i).comp he))
      (hinv.comp Computable.snd)) (hinv.comp ((hprobe j).comp he))) (Computable.const [])
  have hsearch : Computable₂ search :=
    Computable.cond (hconj'.comp ((hprobe 2).comp Computable.fst) ((hprobe 3).comp Computable.fst))
      (Computable.option_bind (Computable.decode.comp Computable.snd) (Computable.cond (htest 2 3)
        (Computable.option_some.comp (htest 3 4)) (Computable.const none)).to₂)
      (Computable.const (some false))
  -- Let `e` be the number of the program that runs this search, and run it on `e`.
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp
    ((Partrec.rfindOpt hsearch).map (Computable.encode.comp Computable.snd).to₂))
  let e := Encodable.encode c
  let n := 2 * e
  obtain ⟨b, hb⟩ : ∃ b, b ∈ Nat.rfindOpt (search e) := by
    refine Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr ?_)
    by_cases hcj : conj (tr (probe 2 (2 * e))) (tr (probe 3 (2 * e))) = true
    · obtain ⟨t, ht⟩ := (conj_iff _ _).mp hcj
      refine ⟨Encodable.encode t, test t (tr (probe 3 (2 * e))) (tr (probe 4 (2 * e))), ?_⟩
      simp [search, hcj, Encodable.encodek, (test_iff _ _ _).mpr ht]
    · exact ⟨0, false, by simp [search, hcj]⟩
  obtain ⟨k, hk⟩ : ∃ k, reply n k = some (Encodable.encode b) := by
    have hmem : Encodable.encode b ∈ c.eval e := by
      rw [hc]
      exact Part.mem_map _ hb
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hmem
    exact ⟨k, by simpa [reply, n, e] using hk⟩
  have hne : reply n k ≠ none := by simp [hk]
  have hAB : f (cls (probe 2 n)) ^ 2 ^ stage n k = f (cls (probe 3 n)) := by
    rw [← map_pow, cls_probe_two_pow hne]
  have hBC : f (cls (probe 3 n)) ^ (kind n k * 2 ^ stage n k) = f (cls (probe 4 n)) := by
    rw [← map_pow, cls_probe_three_pow hne]
  have hcj : conj (tr (probe 2 n)) (tr (probe 3 n)) = true := by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (f (cls (double n true) ^ stage n k))
    refine (conj_iff _ _).mpr ⟨x.toWord, ?_⟩
    rw [π_toWord, hx, hπ, hπ, ← cls_double_conj hne, map_mul, map_mul, map_inv]
  obtain ⟨l, hl⟩ := Nat.rfindOpt_spec hb
  simp only [search, show 2 * e = n from rfl, hcj, Bool.cond_true, Option.mem_def,
    Option.bind_eq_some_iff] at hl
  obtain ⟨t, -, ht⟩ := hl
  cases htest₁ : test t (tr (probe 2 n)) (tr (probe 3 n)) with
  | false => simp [htest₁] at ht
  | true =>
    rw [htest₁, Bool.cond_true, Option.some_inj] at ht
    have h₁ := (test_iff _ _ _).mp htest₁
    rw [hπ, hπ] at h₁
    -- Every conjugator from the first probe to the second acts on the second as the same power.
    have h₂ : π t * f (cls (probe 3 n)) * (π t)⁻¹ = f (cls (probe 3 n)) ^ 2 ^ stage n k := by
      rw [← hAB, ← conj_pow, h₁, hAB]
    have h₃ : b = true ↔ f (cls (probe 3 n)) ^ 2 ^ stage n k = f (cls (probe 4 n)) := by
      rw [← ht, test_iff, hπ, hπ, h₂]
    cases b with
    | false =>
      have hkind : kind n k = 1 := by simp [kind, hk]
      rw [hkind, one_mul] at hBC
      exact Bool.false_ne_true (h₃.mpr hBC)
    | true =>
      have hkind : kind n k = 2 := by simp [kind, hk]
      have h₄ := h₃.mp rfl
      rw [← hBC, hkind, two_mul, pow_add, left_eq_mul, ← hAB, ← pow_mul, ← map_pow] at h₄
      refine not_isOfFinOrder _ (cls_probe_two_ne_one hne) (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨2 ^ stage n k * 2 ^ stage n k, by positivity, hf ?_⟩)
      rw [h₄, map_one]

end MathlibExt.GroupTheory.TorsionFreeWordProblemConjugacyEmbeddingKourovka5Problem21Wanted
