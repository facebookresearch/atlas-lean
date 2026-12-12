/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sticky readouts of hidden double witnesses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan distinguishes a first satisfied clause. Randomizing
and reusing the scan order and inverting the resulting witness census are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.StickyClauseWitnessCensus
open Finset

/-- **Off-diagonal witness-pair mass at a named retry lag.** A latent doubleton has
mass $m$. In the scan interpretation, start with a fair order of the pair. At each
step, independently retain the previous order with probability $r$ or draw a fresh,
independent fair order otherwise. Conditional on this doubleton and at least one fresh
draw, a specified pair of distinct reports in a specified order has probability one quarter.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan selects the first satisfied clause. The random-scan
retention readout is defined here. -/
noncomputable def discord (r m : ℝ) (lag : ℕ) := (1-r^lag)*m/4

/-- **One delayed pair and all adjacent discordances identify hidden witness sets.**
On a finite label set let $s_i$ be the singleton masses and let $d_{ij}$ be symmetric
unordered doubleton masses with zero diagonal. The marginal of a first report is the
singleton mass plus half its incident doubleton mass. Compare two inventories at reuse
rates below one. For a specified off-diagonal pair of nonzero reference mass, the ratio of
lag-two to lag-one discordance is $1+r$. This identifies the reuse rate; the lag-one
discordances then recover all doubleton masses, and the first-report marginals recover
the singleton masses. The algebra also holds for signed entries
without symmetry; a truly probabilistic census uses nonnegative normalized masses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan distinguishes assignments by a satisfied clause.
The scan readout is defined here; its algebraic reconstruction is proved here. -/
theorem identify {I : Type*} [Fintype I] (s S : I → ℝ) (d D : I → I → ℝ) (r R : ℝ)
    (hr : r < 1) (hR : R < 1) (zero : ∀ i, d i i = 0 ∧ D i i = 0) (a b : I) (ab : a ≠ b)
    (active : d a b ≠ 0) :
    let marginal := fun (x : I → ℝ) (y : I → I → ℝ) i ↦ x i+(∑ j,y i j)/2
    (discord r (d a b) 2/discord r (d a b) 1=1+r) ∧
      (((∀ i,marginal s d i=marginal S D i) ∧
        (∀ i j,i≠j → discord r (d i j) 1=discord R (D i j) 1) ∧
        discord r (d a b) 2=discord R (D a b) 2) ↔ r=R ∧ d=D ∧ s=S) := by
  intro marginal
  have ratio (t m : ℝ) (rate : t<1) (nz : m≠0) : discord t m 2/discord t m 1=1+t := by
    have den : discord t m 1≠0 := by simp [discord,(sub_pos.mpr rate).ne',nz]
    apply (div_eq_iff den).mpr; simp only [discord,pow_one]; ring
  refine ⟨ratio r _ hr active,?_⟩; constructor
  · rintro ⟨mar,pairs,two⟩; have one := pairs a b ab
    have dn : D a b≠0 := by
      intro z; rw [z] at one; simp [discord,(sub_pos.mpr hr).ne',active] at one
    have e := ratio r _ hr active; rw [one,two,ratio R _ hR dn] at e
    have rr : R=r := by linarith
    subst R
    have dd : d=D := by
      funext i j; by_cases same : i=j
      · subst j; exact (zero i).1.trans (zero i).2.symm
      · have h := pairs i j same; dsimp only [discord] at h
        apply mul_left_cancel₀ (sub_pos.mpr hr).ne'; linear_combination 4*h
    subst D; refine ⟨rfl,rfl,?_⟩; funext i; exact add_right_cancel (mar i)
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨fun _ ↦ rfl,fun _ _ _ ↦ rfl,rfl⟩

end MathlibExt.Probability.StickyClauseWitnessCensus
