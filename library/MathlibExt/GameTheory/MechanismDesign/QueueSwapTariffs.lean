/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Posted prices for consensual priority exchanges -/

@[expose] public section
namespace MathlibExt.GameTheory.QueueSwapTariffs
open Finset

/-- **Both customers retain a required fraction of their priority-exchange gain.**
Two adjacent jobs have positive durations and nonnegative delay costs per unit time. Write $i,j$
for delay cost divided by own duration. If the lower ratio is served first, reversing
the pair saves a total of $j-i$ in units of the product of the durations. A transfer
priced at $p$ per such unit leaves the demoted customer $p-i$ and the promoted one
$j-p$. Both must keep at least fraction $a$ of the gain. Equality is acceptable.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
payoff comparisons. The priority-swap and compensation rules are specified here. -/
def clears (a i j p : ℝ) := a * (j - i)≤p - i ∧ a * (j - i)≤j - p

/-- **Raising the gain guarantee above one third changes the minimum menu size from $m$ to $2m-1$.**
For cost-to-duration ratios at every integer from zero through $m≥1$, post a finite
menu of real unit prices. Each ordered low-before-high pair may choose its own menu
entry, and both sides require the same share $0<a≤1/2$ of that pair's gain. If
$a≤1/3$ exactly $m$ prices suffice and are necessary. They can be placed two thirds
of the way across successive unit gaps. For $a>1/3$ the minimum is $2m-1$, attained
by the successive half steps between the extreme ratios. The middle equality belongs
to the smaller menu, since a price at a participation boundary is accepted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
choices. The price menu and the change in its smallest size are established here. -/
theorem resolution (m : ℕ) (live : 0 < m) (a : ℝ) (share : a ∈ Set.Ioc 0 (1 / 2)) :
    let ok := fun S : Finset ℝ => ∀ i j : ℕ, i<j → j≤m → ∃ p ∈ S, clears a i j p
    IsLeast {n : ℕ | ∃ S, ok S ∧ S.card=n} (if 3 * a≤1 then m else 2 * m - 1) := by
  classical
  intro ok
  have adj S (h : ok S) : ∀ i<m,∃ p ∈ S, clears a i (i + 1 : ℝ) p := by
    intro i hi; simpa only [Nat.cast_add_one] using h i (i + 1) (by omega) (by omega)
  have countN (N : ℕ) (S : Finset ℝ) (f : ℕ → ℝ) (mem : ∀ i<N, f i ∈ S)
      (rise : ∀ i, i + 1<N → f i<f (i + 1)) : N≤S.card := by
    have inc i j (ij : i<j) (jn : j<N) : f i<f j := by
      induction j, ij using Nat.le_induction with
      | base => exact rise i jn
      | succ j le ih => exact (ih (by omega)).trans (rise j jn)
    rw [← card_range N]; apply card_le_card_of_injOn f (fun i hi => mem i (mem_range.mp hi))
    intro i hi j hj e; have l := mem_range.mp hi; have r := mem_range.mp hj
    rcases lt_trichotomy i j with a|a|a
    exacts [(inc i j a r).ne e |>.elim, a, (inc j i a l).ne e.symm |>.elim]
  by_cases modest : 3 * a≤1
  · simp only [modest,↓reduceIte]; constructor
    · let f := fun k : ℕ => (k : ℝ) + 2 / 3; let S := (range m).image f
      have fi : Function.Injective f := by
        intro i j eq; dsimp [f] at eq; exact_mod_cast (add_right_cancel eq)
      refine ⟨S, ?_, by dsimp [S]; rw [card_image_of_injective _ fi, card_range]⟩
      intro i j ij jm; let k := (i + j - 1) / 2
      have kn : k<m := by dsimp [k]; omega
      have l : 2 * i + j≤3 * k + 2 := by dsimp [k]; omega
      have r : 3 * k + 2 ≤ i + 2 * j := by dsimp [k]; omega
      have low : 2 * (i : ℝ) + j≤3 * k + 2 := by exact_mod_cast l
      have hi : 3 * (k : ℝ) + 2 ≤ i + 2 * j := by exact_mod_cast r
      have pos : 0≤(j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast ij.le)
      have eq := mul_nonneg (sub_nonneg.mpr modest) pos
      exact ⟨f k, mem_image.mpr ⟨k, mem_range.mpr kn, rfl⟩, by
        dsimp [f, clears]; constructor <;> nlinarith only [low, hi, eq]⟩
    · rintro k ⟨S, h, rfl⟩; choose f inside rules using adj S h
      let p := fun i => if hi : i<m then f i hi else 0
      apply countN m S p (fun i hi => by simpa [p, hi] using inside i hi)
      intro i hi; have l : i<m := by omega
      have u := (rules i l).2; have v := (rules (i + 1) hi).1
      dsimp [p]; simp only [l, hi,↓reduceDIte, Nat.cast_add_one] at *; linarith only [u, v, share.1]
  · simp only [modest,↓reduceIte]; constructor
    · let f := fun k : ℕ => ((k : ℝ) + 1) / 2; let S := (range (2 * m - 1)).image f
      have inj : Function.Injective f := by
        intro i j eq; dsimp [f] at eq; exact_mod_cast (show (i : ℝ)=j by linarith)
      refine ⟨S, ?_, by dsimp [S]; rw [card_image_of_injective _ inj, card_range]⟩
      intro i j ij jm; let k := i + j - 1; have ke : k + 1=i + j := by dsimp [k]; omega
      have eq : (k : ℝ) + 1=i + j := by exact_mod_cast ke
      have g := mul_nonneg (sub_nonneg.mpr share.2)
        (show 0≤(j : ℝ) - i from sub_nonneg.mpr (by exact_mod_cast ij.le))
      refine ⟨f k, mem_image.mpr ⟨k, mem_range.mpr (by dsimp [k]; omega), rfl⟩, ?_⟩
      dsimp [clears, f]; constructor <;> nlinarith only [eq, g]
    · rintro k ⟨S, h, rfl⟩; choose f sf hf using adj S h
      have wide : ∀ i, i + 1<m → ∃ p ∈ S, clears a i ((i : ℝ) + 2) p := by
        intro i hi
        simpa only [Nat.cast_add, Nat.cast_ofNat] using h i (i + 2) (by omega) (by omega)
      choose g sg hg using wide
      let p := fun z : ℕ => if l : z / 2<m then if z % 2=0 then f (z / 2) l else
        if r : z / 2 + 1<m then g (z / 2) r else 0 else 0
      have odd i (hi : i + 1<m) : p (2 * i + 1)=g i hi := by
        simp [p, show (2 * i + 1) / 2=i by omega, hi, show i<m by omega]
      have even i (hi : i<m) : p (2 * i)=f i hi := by simp [p, hi]
      apply countN (2 * m - 1) S p
      · intro z zn; let i := z / 2; have l : i<m := by dsimp [i]; omega
        by_cases e : z % 2=0
        · have zz : z=2 * i := by dsimp [i]; omega
          rw [zz, even i l]; exact sf i l
        · have zz : z=2 * i + 1 := by dsimp [i]; omega
          have hi : i + 1<m := by dsimp [i]; omega
          rw [zz, odd i hi]; exact sg i hi
      · intro z zn; let i := z / 2; have hi : i + 1<m := by dsimp [i]; omega
        by_cases e : z % 2=0
        · have zz : z=2 * i := by dsimp [i]; omega
          rw [zz, even i (by omega), odd i hi]; have u := (hf i (by omega)).2; have v := (hg i hi).1
          nlinarith only [u, v, lt_of_not_ge modest]
        · have zz : z=2 * i + 1 := by dsimp [i]; omega
          rw [zz, odd i hi, show 2 * i + 1 + 1=2 * (i + 1) by omega, even (i + 1) hi]
          have u := (hg i hi).2; have v := (hf (i + 1) hi).1
          push_cast at v; nlinarith only [u, v, lt_of_not_ge modest]

end MathlibExt.GameTheory.QueueSwapTariffs
