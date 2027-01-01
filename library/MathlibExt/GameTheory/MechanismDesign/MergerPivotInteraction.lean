/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Payment changes on merging additive reports in a pivot mechanism -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MergerPivotInteraction

open Finset

/-- **Optimized reported welfare.** For a fixed finite nonempty outcome menu, take the
largest aggregate reported welfare. The feasible outcomes do not change when reports are
removed or combined. A background score may include all reports other than those compared.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 16.2.3, p. 290, optimizes reported
social surplus. This maximum notation is defined here. -/
def best {I : Type*} [Fintype I] [Nonempty I] (r : I → ℝ) := univ.sup' univ_nonempty r

private theorem increment {I : Type*} [Fintype I] [Nonempty I] (r a : I → ℝ) (l h : ℝ)
    (box : ∀ i, a i ∈ Set.Icc l h) : best (r + a) - best r ∈ Set.Icc l h := by
  obtain ⟨i, _, e⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty r
  have low : (r + a) i ≤ best (r + a) := le_sup' _ (mem_univ _)
  have high : best (r + a) ≤ best r + h := by
    apply sup'_le; intro j _; exact add_le_add (le_sup' r (mem_univ _)) (box j).2
  change best r = r i at e; change r i + a i ≤ _ at low
  exact ⟨by linarith [(box i).1], by linarith⟩

/-- **Interaction of two pivot payments.** Two reports $a,b$ can instead be submitted as
one report $a+b$. Both comparisons use the same efficient outcome $z$ under the same
background welfare $r$. The sum of the two separate pivot charges minus the merged charge
is $W(r+a)+W(r+b)-W(r)-W(r+a+b)$, where $W$ takes the maximum over outcomes. It is
independent of which common maximizer is selected. If the reports range over intervals
of widths $h_a-l_a$ and $h_b-l_b$, its absolute value is at most the smaller width. This
compares exact additive reports, not arbitrary reports on a changed feasible set.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 16.2.3 and equation (16.1), p. 290,
give the pivot payment. The merger identity and oscillation bound are proved here. -/
theorem difference {I : Type*} [Fintype I] [Nonempty I] (r a b : I → ℝ) (z : I)
    (efficient : best (r + a + b) = (r + a + b) z) (la ha lb hb : ℝ)
    (A : ∀ i, a i ∈ Set.Icc la ha) (B : ∀ i, b i ∈ Set.Icc lb hb) :
    let charge := fun others : I → ℝ => best others - others z
    let D := charge (r + b) + charge (r + a) - charge r
    D = best (r + a) + best (r + b) - best r - best (r + a + b) ∧
      |D| ≤ min (ha - la) (hb - lb) := by
  intro charge D
  have eq : D = best (r + a) + best (r + b) - best r - best (r + a + b) := by
    dsimp only [D, charge, Pi.add_apply] at *; linarith
  refine ⟨eq, ?_⟩; rw [eq]; apply le_min
  · have x := increment r a la ha A; have y := increment (r + b) a la ha A
    rw [add_right_comm r b a] at y
    exact abs_le.mpr ⟨by linarith [x.1, y.2], by linarith [x.2, y.1]⟩
  · have x := increment r b lb hb B; have y := increment (r + a) b lb hb B
    exact abs_le.mpr ⟨by linarith [x.1, y.2], by linarith [x.2, y.1]⟩

/-- **Both extremes occur with two outcomes.** For any nonnegative width $w$, there are
two-outcome reports in $[0,w]$ for which separate minus joint charges equal $w$, and other
such reports for which the difference equals $-w$. The background welfare can be chosen
nonnegative in each example. Thus neither the sign of the merger effect nor a smaller
universal bound follows from the pivot rule alone.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (16.1), p. 290, defines the externality
charged at a given outcome. The sharp two-outcome examples are proved here. -/
theorem extremes (w : ℝ) (nw : 0 ≤ w) (positive : Bool) :
    ∃ r a b : Bool → ℝ, (∀ i, 0 ≤ r i ∧ a i ∈ Set.Icc 0 w ∧ b i ∈ Set.Icc 0 w) ∧
      best (r + a) + best (r + b) - best r - best (r + a + b) = if positive then w else -w := by
  let U := fun i : Bool => if i then w else 0; let V := fun i : Bool => if i then 0 else w
  have peak (f : Bool → ℝ) : best f = max (f false) (f true) := by
    apply le_antisymm
    · apply sup'_le; intro i _; cases i <;> simp
    · apply max_le <;> exact le_sup' f (mem_univ _)
  cases positive
  · refine ⟨V, U, U, ?_, ?_⟩
    · intro i; cases i <;> simp [U, V, nw]
    · simp only [peak, Pi.add_apply, U, V, ite_true, Bool.false_eq_true, ite_false]; grind
  · refine ⟨0, U, V, ?_, ?_⟩
    · intro i; cases i <;> simp [U, V, nw]
    · simp only [peak, Pi.add_apply, U, V, ite_true, Bool.false_eq_true, ite_false, Pi.zero_apply]
      grind

end MathlibExt.GameTheory.MergerPivotInteraction
