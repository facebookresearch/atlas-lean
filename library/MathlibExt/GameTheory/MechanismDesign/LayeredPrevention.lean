/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Prevention financed by several separated retained-loss bands -/

@[expose] public section
namespace MathlibExt.GameTheory.LayeredPrevention
open Finset

/-- **Out-of-pocket liability at a nonnegative integer loss.** A finite set $S$ of
nonnegative dollar indices specifies the dollars retained by the insured, with the
rest reimbursed. Index $j$ covers the marginal dollar from $j$ to $j+1$. Thus the
liability at loss $x$ counts retained indices strictly below $x$. Overlapping retained
intervals are not charged twice: only their union determines $S$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
choices by their payoffs. The retained marginal dollars and prevention decision are defined here. -/
def paid (S : Finset ℕ) (x : ℕ) : ℤ := ((range x).filter (fun j => j ∈ S)).card

/-- **A prevention incentive can require any number of separated retention bands.**
Fix any positive integer $n$. The $n$ risk blocks are equally likely. In block $i<n$
no effort yields losses $2i$ or $2i+2$ with equal chance, while effort makes the loss
$2i+1$ certain. There is one strictly positive effort cost, the same for every contract.
For any finite set of retained dollars, effort strictly pays just when the first $2n$
dollars alternate from reimbursed to retained in every block. Such a contract has at
least $n$ separate band starts, and exactly $n$ suffice. Liability beyond all possible
losses is unrestricted. Costs and savings below use units of $1/(4n)$ dollars.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns incentive
comparisons. The sharp retention-band requirement for a mean-preserving change is proved here. -/
theorem bands (n : ℕ) (many : 0 < n) : ∃ c : ℤ, 0<c ∧
    let saves := fun S =>
      2*∑ i ∈ range n, (paid S (2 * i) + paid S (2 * i + 2) - 2 * paid S (2 * i + 1))
    let starts := fun S : Finset ℕ => S.filter (fun j => j=0 ∨ j - 1 ∉ S)
    (∀ S, saves S>c ↔ ∀ i<n, 2 * i ∉ S ∧ 2 * i + 1 ∈ S) ∧
      IsLeast {k : ℕ | ∃ S, saves S>c ∧ (starts S).card=k} n := by
  let c : ℤ := 2 * n - 1; refine ⟨c, by dsimp [c]; omega, ?_⟩; intro saves starts
  let z := fun (S : Finset ℕ) (j : ℕ) => if j ∈ S then (1:ℤ) else 0
  have step S j : paid S (j + 1)=paid S j + z S j := by
    dsimp [paid, z]; rw [range_add_one, filter_insert]; by_cases mem : j ∈ S
    · rw [ite_eq_left mem, ite_eq_left mem, card_insert_of_notMem (by simp)]; push_cast; rfl
    · rw [ite_eq_right mem, ite_eq_right mem, add_zero]
  have calcGain S i : paid S (2 * i) + paid S (2 * i + 2) - 2 * paid S (2 * i + 1)=
      z S (2 * i + 1) - z S (2 * i) := by
    rw [step S (2 * i + 1), step S (2 * i)]; ring
  let gap := fun S i => 1 - (z S (2 * i + 1) - z S (2 * i))
  have nn S i : 0≤gap S i := by dsimp [gap, z]; split_ifs <;> omega
  have id S : saves S=2 * ((n:ℤ)-∑ i ∈ range n, gap S i) := by
    simp only [saves, calcGain, gap, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    ring
  have cond S : c<saves S ↔ ∀ i<n, 2 * i ∉ S ∧ 2 * i + 1 ∈ S := by
    constructor
    · intro better i hi; rw [id] at better; dsimp [c] at better
      have lo := single_le_sum (s := range n) (f := gap S) (fun j _ => nn S j) (mem_range.mpr hi)
      have zero : gap S i=0 := by have non := nn S i; omega
      dsimp [gap, z] at zero; split_ifs at zero <;> first | omega | tauto
    · intro good; have zero : (∑ i ∈ range n, gap S i)=0 := by
        apply sum_eq_zero; intro i hi; have p := good i (mem_range.mp hi)
        simp only [gap, z, ite_eq_left p.2, ite_eq_right p.1]; norm_num
      rw [id, zero]; dsimp [c]; omega
  let O := (range n).image (fun i => 2 * i + 1)
  have inj : Function.Injective (fun i : ℕ => 2 * i + 1) := by
    intro i j eq; change 2 * i + 1=2 * j + 1 at eq; omega
  have num : O.card=n := by dsimp [O]; rw [card_image_of_injective _ inj, card_range]
  have good : c<saves O := (cond O).2 (by
    intro i hi; constructor
    · intro mem; obtain ⟨j, _, eq⟩ := mem_image.mp mem; omega
    · exact mem_image_of_mem _ (mem_range.mpr hi))
  have mark S (earn : c<saves S) : O ⊆ starts S := by
    intro j mem; obtain ⟨i, hi, rfl⟩ := mem_image.mp mem
    have pair := (cond S).1 earn i (mem_range.mp hi)
    exact mem_filter.mpr ⟨pair.2, Or.inr (by simpa using pair.1)⟩
  refine ⟨cond,⟨⟨O, good, ?_⟩, ?_⟩⟩
  · have eq : starts O=O := Subset.antisymm (filter_subset ..) (mark O good); rw [eq, num]
  · rintro k ⟨S, ok, rfl⟩; exact num ▸ card_le_card (mark S ok)

end MathlibExt.GameTheory.LayeredPrevention
