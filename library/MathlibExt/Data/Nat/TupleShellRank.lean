/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Lex
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Polynomially bounded codes for natural tuples

Order tuples first by their largest entry, then lexicographically within a tie. The number
of earlier tuples is computable: all of them fit in the same finite cube as the input.
Enlarging a cube never inserts a new tuple before one already ranked. For pairs we can
instead use Mathlib's arithmetic pairing function directly.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The bounded shell-rank encoding and its
image on each finite cube are proved here.
-/

public section

namespace Nat

variable {k : ℕ}

private abbrev cube (k h : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ ↦ Finset.range (h + 1)

private def shellKey (x : Fin k → ℕ) : ℕ ×ₗ List ℕ :=
  toLex (Finset.univ.sup x, List.ofFn x)

private def predecessors (x : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  (cube k (Finset.univ.sup x)).filter fun y ↦ shellKey y < shellKey x

private theorem mem_cube {h : ℕ} {x : Fin k → ℕ} :
    x ∈ cube k h ↔ Finset.univ.sup x ≤ h := by
  simp [cube, Fintype.mem_piFinset, Finset.sup_le_iff, Nat.lt_succ_iff]

private theorem card_cube (k h : ℕ) : (cube k h).card = (h + 1) ^ k := by
  rw [cube, Fintype.card_piFinset_const, Finset.card_range]

private theorem mem_predecessors {x y : Fin k → ℕ} :
    y ∈ predecessors x ↔ shellKey y < shellKey x := by
  rw [predecessors, Finset.mem_filter, mem_cube]
  exact ⟨And.right, fun h ↦ ⟨Prod.Lex.monotone_fst _ _ h.le, h⟩⟩

/-- **Shell rank of a natural tuple.** Count all tuples with a smaller maximum entry, plus those
with equal maximum whose coordinate lists precede the input lexicographically. The maximum of
the empty tuple is taken to be zero. The count uses finite enumeration.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The maximum-first, lexicographic shell rank
is defined here. -/
def tupleShellRank (x : Fin k → ℕ) : ℕ := (predecessors x).card

private theorem rank_lt_of_key_lt {x y : Fin k → ℕ} (h : shellKey x < shellKey y) :
    tupleShellRank x < tupleShellRank y := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (fun _ hz ↦
    mem_predecessors.2 ((mem_predecessors.1 hz).trans h))).2
  exact ⟨x, mem_predecessors.2 h, fun hx ↦ (lt_irrefl _) (mem_predecessors.1 hx)⟩

/-- **Distinct tuples have distinct shell ranks.** At every fixed arity, equality of the two
natural-number ranks forces equality at every coordinate.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Injectivity of the shell rank at fixed arity
is proved here. -/
theorem tupleShellRank_injective (k : ℕ) : Function.Injective (tupleShellRank (k := k)) := by
  intro x y h
  rcases lt_trichotomy (shellKey x) (shellKey y) with hlt | heq | hgt
  · exact ((rank_lt_of_key_lt hlt).ne h).elim
  · exact List.ofFn_inj.mp (congrArg (fun p ↦ (ofLex p).2) heq)
  · exact ((rank_lt_of_key_lt hgt).ne h.symm).elim

/-- **Strict cube bound.** The rank of a `k`-tuple whose entries are all at most `h` lies
strictly below `(h + 1) ^ k`.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The strict bound on the rank of a tuple in a
finite cube is proved here. -/
theorem tupleShellRank_lt_pow {x : Fin k → ℕ} {h : ℕ} (hx : ∀ i, x i ≤ h) :
    tupleShellRank x < (h + 1) ^ k := by
  rw [← card_cube]
  apply Finset.card_lt_card
  have hmax : Finset.univ.sup x ≤ h := Finset.sup_le fun i _ ↦ hx i
  have hsub : predecessors x ⊆ cube k h := fun _ hy ↦
    mem_cube.2 ((Prod.Lex.monotone_fst _ _ (mem_predecessors.1 hy).le).trans hmax)
  exact (Finset.ssubset_iff_of_subset hsub).2 ⟨x, mem_cube.2 hmax,
    fun hh ↦ (lt_irrefl _) (mem_predecessors.1 hh)⟩

/-- **Ranks fill every finite cube without gaps.** Applying the single global rank map to
the tuples with each coordinate in `{0, …, h}` gives precisely the first `(h + 1) ^ k`
natural numbers, starting at zero.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The exact interval filled by a finite cube
is proved here. -/
theorem image_tupleShellRank_cube (k h : ℕ) :
    (Fintype.piFinset (fun _ : Fin k ↦ Finset.range (h + 1))).image tupleShellRank =
      Finset.range ((h + 1) ^ k) := by
  apply Finset.eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (tupleShellRank_lt_pow fun i ↦
      Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hx i)))
  · rw [Finset.card_range, Finset.card_image_of_injective _ (tupleShellRank_injective k), card_cube]

/-- **Polynomial bound for encoding tuples.** For each arity `k` there is a single injection
`F` into the naturals. Its value on `x` is at most `100 * ((∑ i, x i) + 100 * k) ^ k`.
Arity zero is included.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The polynomially bounded injection with the
displayed constants is proved here. -/
theorem exists_injective_tuple_polynomial_bound (k : ℕ) :
    ∃ F : (Fin k → ℕ) → ℕ, Function.Injective F ∧
      ∀ x, F x ≤ 100 * ((∑ i, x i) + 100 * k) ^ k := by
  refine ⟨tupleShellRank, tupleShellRank_injective k, fun x ↦ ?_⟩
  cases k with
  | zero =>
    have h := tupleShellRank_lt_pow (x := x) (h := 0) (fun i ↦ i.elim0)
    simpa using h.le.trans (by decide : (0 + 1) ^ 0 ≤ 100)
  | succ k =>
    have hx (i : Fin (k + 1)) : x i ≤ ∑ j, x j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x j)) (Finset.mem_univ i)
    have hbase : (∑ i, x i) + 1 ≤ (∑ i, x i) + 100 * (k + 1) := by omega
    exact (tupleShellRank_lt_pow hx).le.trans
      ((Nat.pow_le_pow_left hbase _).trans (by omega))

/-- **Quadratic bound for encoding pairs.** There exists an injection on ordered pairs of naturals
whose output at `(x, y)` is at most `100 * max(x, y)^2 + 100`.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The quadratic bound for an injection of
natural pairs is proved here. -/
theorem exists_injective_pair_quadratic_bound :
    ∃ F : ℕ × ℕ → ℕ, Function.Injective F ∧
      ∀ p, F p ≤ 100 * max p.1 p.2 ^ 2 + 100 := by
  refine ⟨pairEquiv, pairEquiv.injective, fun ⟨a, b⟩ ↦ ?_⟩
  change pair a b ≤ 100 * max a b ^ 2 + 100
  have h := pair_lt_max_add_one_sq a b
  nlinarith [Nat.le_mul_self (max a b)]

end Nat
