/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
import Domains.Chemistry.ProcessBalances.MixerSplitter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Scalar recycle, purge and bypass loop

These steady-flow balances describe one conserved quantity in a recycle loop,
an inert species whose only exit is through a purge, and the ideal mixing of
nonnegative species flows after a bypass. The unit outlet is an independent inlet
to the downstream mixer; its total need not equal the total sent to the unit.

## References

* *Introduction to Chemical Engineering Processes*, Wikibooks,
  [How to Analyze a Recycle System][recycle]: “Differences between Recycle and
  non-Recycle systems” (balances on the splitting and the recombination points), with
  its subsections “Assumptions at the Splitting Point” (the split streams have equal
  composition, and the split ratio is a common further specification) and
  “Assumptions at the Recombination Point”, and the section “Suggested Solving Method”
  (start from overall system balances). The chapter covers neither purge nor bypass:
  the purge, the bypass and the closed forms, such as the loop flow `f₀ / (1 - r)`,
  the case `r = 1` and the mixture composition as a convex combination, are derived here.

[recycle]: https://en.wikibooks.org/wiki/Introduction_to_Chemical_Engineering_Processes/How_to_Analyze_a_Recycle_System
-/

open scoped BigOperators

namespace Domains.Chemistry.ProcessBalances

/-- **Scalar recycle, purge and bypass balances.** At steady flow:

* For fresh feed `f₀ ≥ 0` and returned fraction `0 ≤ r < 1`, the recycle equation
  `f = f₀ + r * f` has exactly the solution `f₀ / (1 - r)`. At `r = 1`, the
  equation is equivalent to `f₀ = 0`: every real `f` solves it for zero fresh
  feed, and none does for positive fresh feed.
* For inert fresh feed `a ≥ 0` and purge fraction `0 < p ≤ 1`, the steady balance
  with the purge as the only exit is `a - purge = 0`. The split sends `p * f`
  to the purge and `(1 - p) * f` back. Thus the loop flow is `a / p`, the purge
  is `a`, and the return is `(1 - p) * a / p`.
* For finitely many species, a nonselective bypass with `0 ≤ b ≤ 1` carries
  `b` times the nonnegative feed vector. Mix that vector with the nonnegative
  unit outlet, whose flow is otherwise unrestricted. The outlet species flows
  add componentwise, and its total is the sum of the inlet totals. Only if the
  outlet total is positive is its composition asserted: the flow vector divided
  by its total is the convex combination of the positive-flow inlet compositions,
  with weights given by their shares of the outlet total. Zero-total inlets
  are omitted and are not assigned a composition.

Source for the splitting, recombination and overall balances: *Introduction to Chemical
Engineering Processes*, Wikibooks,
[How to Analyze a Recycle System](https://en.wikibooks.org/wiki/Introduction_to_Chemical_Engineering_Processes/How_to_Analyze_a_Recycle_System),
“Differences between Recycle and non-Recycle systems”, with its subsections “Assumptions at the
Splitting Point” (split streams have equal composition; the split ratio is often specified) and
“Assumptions at the Recombination Point”, and the section “Suggested Solving Method” (start from
overall system balances). The chapter covers neither purge nor bypass: the purge, the bypass and
the closed forms above (`f₀ / (1 - r)`, the case `r = 1`, the purge values and the mixture
composition as a convex combination) are derived here. -/
public theorem scalar_recycle_purge_bypass :
    (∀ f₀ r f : ℝ, 0 ≤ f₀ → 0 ≤ r → r < 1 →
      (f = f₀ + r * f ↔ f = f₀ / (1 - r))) ∧
    (∀ f₀ f : ℝ, f = f₀ + 1 * f ↔ f₀ = 0) ∧
    (∀ a p f purge returned : ℝ, 0 ≤ a → 0 < p → p ≤ 1 →
      a - purge = 0 → purge = p * f → returned = (1 - p) * f →
      f = a / p ∧ purge = a ∧ returned = (1 - p) * a / p) ∧
    (∀ {S : Type*} [Fintype S] (feed unitOut : S → ℝ) (b : ℝ),
      (∀ s, 0 ≤ feed s) → (∀ s, 0 ≤ unitOut s) → 0 ≤ b → b ≤ 1 →
      let total (q : S → ℝ) := ∑ s, q s
      let inlet (i : Fin 2) (s : S) := if i = 0 then b * feed s else unitOut s
      let mixed (s : S) := b * feed s + unitOut s
      let positive := Finset.univ.filter (fun i => 0 < total (inlet i))
      total mixed = ∑ i, total (inlet i) ∧
      (0 < total mixed →
        (∀ i ∈ positive, 0 ≤ total (inlet i) / total mixed) ∧
        (∑ i ∈ positive, total (inlet i) / total mixed) = 1 ∧
        ∀ s, mixed s / total mixed = ∑ i ∈ positive,
          (total (inlet i) / total mixed) * (inlet i s / total (inlet i)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f₀ r f _ _ hr
    rw [eq_div_iff (sub_pos.mpr hr).ne']
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  · intro f₀ f
    simp [eq_comm (a := f), add_comm f₀ f]
  · intro a p f purge returned _ hp _ hbalance hpurge hreturn
    have hpa : purge = a := (sub_eq_zero.mp hbalance).symm
    have hf : f = a / p := (eq_div_iff hp.ne').mpr (by rw [mul_comm, ← hpurge, hpa])
    exact ⟨hf, hpa, by rw [hreturn, hf, mul_div_assoc]⟩
  · intro S _ feed unitOut b hfeed hunit hb hb' total inlet mixed positive
    have hi : ∀ i s, 0 ≤ inlet i s := by
      intro i s
      by_cases h : i = 0
      · simpa [inlet, h] using mul_nonneg hb (hfeed s)
      · simpa [inlet, h] using hunit s
    let fraction (i : Fin 2) : ℝ := if i = 0 then b else 1 - b
    have hfractions : ∀ i, 0 ≤ fraction i := by
      intro i
      by_cases h : i = 0
      · simpa [fraction, h] using hb
      · simpa [fraction, h] using sub_nonneg.mpr hb'
    have hshares : ∑ i, fraction i = 1 := by
      simp [Fin.sum_univ_two, fraction]
    have hmix : (fun s => ∑ i, inlet i s) = mixed := by
      funext s
      simp [Fin.sum_univ_two, inlet, mixed]
    obtain ⟨htotal, hcomp, _, _⟩ :=
      MixerSplitter.mixer_splitter_balances inlet feed fraction hi hfeed hfractions hshares
    rw [hmix] at htotal hcomp
    exact ⟨htotal, hcomp⟩

end Domains.Chemistry.ProcessBalances
