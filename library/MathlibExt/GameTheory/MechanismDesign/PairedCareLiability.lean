/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Sharing prevention incentives by damage severity -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedCareLiability
open Finset

/-- **Social cost of the care induced by a two-party damage split.** There are $n$
equal-weight pairs of opportunities. In pair $i$, loss $2i+2$ can be prevented by
the renter; loss $2i+3$ by the owner. For the care interpretation assume
$0\le D(s)\le s$ at each severity $s$; the renter pays $D(s)$, the owner the remainder.
Use common units $M=2n+1$: care $e$ from zero to $M$ leaves
failure probability $1-e/M$ and costs $e^2/(2M)$. Take the private care response to
be the acting party's own loss exposure. In units of $M$, count both the expected loss
and private effort cost in every opportunity, without counting transfers as costs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares an agent's
own choices. The care responses and the loss-pair environment are specified here. -/
def total (n : ℕ) (D : ℕ → ℝ) := ∑ i ∈ range n,
  let l := 2 * i + 2; let h := l + 1; let M : ℝ := 2 * n + 1
  let e := D l; let f := (h : ℝ) - D h
  (l : ℝ) * (M - e) + e ^ 2 / 2 + (h : ℝ) * (M - f) + f ^ 2 / 2

/-- **Efficient monotone liability needs a new plateau at each severity pair.** Take
at least two pairs. Compare all nondecreasing real renter charges on nonnegative
integer losses, from zero to the full loss at each severity. The smallest social
cost is attained by charging half the loss rounded down to the integer below. Every
optimal schedule, even a fractional one, charges exactly $i+1$ for *both* severities
of each observed pair $i$; unobserved charges need not be unique. Consequently every
single deductible, at any nonnegative real cap, has strictly higher cost, although
it too charges monotonically and never exceeds the loss.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns individual
incentives. The welfare-minimizing severity plateaus are derived here. -/
theorem pool (n : ℕ) (many : 2 ≤ n) :
    let K := fun s : ℕ => ((s / 2 : ℕ) : ℝ)
    let legal := fun (D : ℕ → ℝ) => Monotone D ∧ ∀ s, 0≤D s ∧ D s≤s
    legal K ∧ (∀ D, legal D → total n K≤total n D ∧ (total n D=total n K ↔
      ∀ i<n, D (2 * i + 2)=i + 1 ∧ D (2 * i + 3)=i + 1)) ∧
      ∀ c : ℝ, 0≤c → total n K<total n (fun s => min (s : ℝ) c) := by
  intro K legal
  have ok : legal K := by
    constructor
    · intro i j ij; dsimp [K]; exact_mod_cast (show i / 2≤j / 2 by omega)
    · intro s; exact ⟨by dsimp [K]; positivity, by dsimp [K]; exact_mod_cast Nat.div_le_self s 2⟩
  have opt (D : ℕ → ℝ) (adm : legal D) : total n K≤total n D ∧ (total n D=total n K ↔
      ∀ i<n, D (2 * i + 2)=i + 1 ∧ D (2 * i + 3)=i + 1) := by
    let G := fun i : ℕ => let z : ℝ := i + 1; let a := D (2 * i + 2); let b := D (2 * i + 3)
      (a - z) ^ 2 / 2 + (b - z) ^ 2 / 2 + z * (b - a)
    have diff : total n D - total n K=∑ i ∈ range n, G i := by
      dsimp [total]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
      have l : (2 * i + 2) / 2=i + 1 := by omega
      have h : (2 * i + 3) / 2=i + 1 := by omega
      dsimp [G, K]; rw [l, h]; push_cast; ring
    have one i : 0≤G i ∧ (G i=0 ↔ D (2 * i + 2)=i + 1 ∧ D (2 * i + 3)=i + 1) := by
      have order := adm.1 (show 2 * i + 2 ≤ 2 * i + 3 by omega)
      have m := mul_nonneg (show (0 : ℝ) ≤ i + 1 by positivity) (sub_nonneg.mpr order)
      have f := sq_nonneg (D (2 * i + 2) - (i + 1)); have g := sq_nonneg (D (2 * i + 3) - (i + 1))
      dsimp [G]; refine ⟨by linarith only [m, f, g], ?_⟩; constructor
      · intro eq; constructor <;> by_contra ne <;>
          nlinarith only [eq, m, f, g, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · rintro ⟨a, b⟩; rw [a, b]; ring
    have nn := sum_nonneg (s := range n) (fun i _ => (one i).1)
    refine ⟨by linarith only [diff, nn], ?_⟩; constructor
    · intro eq i hi; apply (one i).2.1
      have v := single_le_sum (fun j _ => (one j).1) (mem_range.mpr hi)
      linarith only [v, diff, eq, (one i).1]
    · intro given; have z : (∑ i ∈ range n, G i)=0 := sum_eq_zero (fun i hi =>
          (one i).2.2 (given i (mem_range.mp hi)))
      linarith only [diff, z]
  refine ⟨ok, opt, ?_⟩; intro c nc; let D := fun s : ℕ => min (s : ℝ) c
  have good : legal D := ⟨fun _ _ h => min_le_min_right _ (by exact_mod_cast h),
      fun s => ⟨le_min (Nat.cast_nonneg _) nc, min_le_left ..⟩⟩
  refine lt_of_le_of_ne (opt D good).1 ?_; intro eq
  have f := (opt D good).2.1 eq.symm; have u := (f 0 (by omega)).1; have v := (f 1 (by omega)).1
  norm_num [D] at u v; rcases le_total c 2 with h | h
  · rw [min_eq_right h] at u; subst c; norm_num at v
  · rw [min_eq_left h] at u; norm_num at u

end MathlibExt.GameTheory.PairedCareLiability
