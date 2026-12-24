/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Least nonnegative subsidies on a cycle of comparisons -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CyclicEnvySubsidies

/-- **Greedy propagated subsidy along a chain.** Each directed comparison requires the next
subsidy to be at least the current one plus a real gain $g$, and every subsidy must be
nonnegative. For example, the next owner values the current owner's assigned object $g$
more than its own before transfers. Starting at $t$, propagate the smallest permitted
amount in chronological edge order. Only the listed envy comparisons are imposed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §17.3, pp. 304–305, compares assigned rooms at
different charges. This directed model uses nonnegative subsidies rather than rent prices. -/
def run (g : List ℝ) (t : ℝ) := g.foldl (fun s a => max 0 (s + a)) t

/-- **Feasible endpoint subsidy.** Starting with subsidy $t$, there is a schedule along the
specified edges ending at $y$ if every edge can choose a nonnegative next value at least
its predecessor plus that edge's gain. An empty path leaves its initial subsidy unchanged.
For a cycle the same boundary subsidy must be used at both ends.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §17.3, pp. 304–305, studies envy at monetary
transfers. Path feasibility for the directed subsidy problem is defined here. -/
def Walk : List ℝ → ℝ → ℝ → Prop
  | [], t, y => t=y
  | a::as, t, y => ∃ z, 0 ≤ z ∧ t + a ≤ z ∧ Walk as z y

private theorem mono_run (as : List ℝ) : Monotone (run as) := by
  induction as with
  | nil => exact monotone_id
  | cons a as ih => intro x y h; exact ih (max_le_max_left _ (by linarith : x + a ≤ y + a))

/-- **The greedy endpoint is the least feasible endpoint.** Along any finite list of gains
and from any real starting subsidy $t$, the greedy endpoint `run as t` is the least $y$ such
that some schedule along those gains leads from $t$ to $y$.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §17.3, pp. 304–305, uses pairwise price comparisons.
The least endpoint for nonnegative subsidies along directed comparisons is proved here. -/
theorem least_end (as : List ℝ) (t : ℝ) : IsLeast {y | Walk as t y} (run as t) := by
  induction as generalizing t with
  | nil => exact ⟨rfl, fun _ h => le_of_eq h⟩
  | cons a as ih =>
    let z := max 0 (t + a)
    refine ⟨⟨z, le_max_left .., le_max_right .., (ih z).1⟩, ?_⟩
    rintro y ⟨v, hv, lower, path⟩
    exact (mono_run as (max_le hv lower)).trans ((ih v).2 path)

/-- **Exact one-lap transfer function.** For a nonnegative starting subsidy $t$ and any
finite list of gains, the propagated endpoint `run g t` equals the larger of `run g 0` and
$t$ plus the sum of the gains. In particular memory of the boundary subsidy is lost when the
start-plus-sum term does not exceed the zero-start endpoint.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §17.3, pp. 304–305, uses pairwise price comparisons.
The transfer formula for nonnegative subsidies along directed comparisons is proved here. -/
theorem lap (g : List ℝ) (t : ℝ) (ht : 0 ≤ t) : run g t = max (run g 0) (t + g.sum) := by
  induction g using List.reverseRecOn with
  | nil => simp [run, ht]
  | append_singleton as a ih =>
    have append (s : ℝ) : run (as++[a]) s = max 0 (run as s + a) := by simp [run, List.foldl_append]
    rw [append, append, ih, List.sum_append, List.sum_singleton]
    simp only [max_def]; split_ifs <;> linarith

/-- **When the cycle is feasible and which subsidies are least.** A nonnegative closed
schedule exists exactly when the cycle's total gain is nonpositive. In that case let $u$
be the endpoint of a single lap from zero. Some closed schedule starts and ends at $u$,
and $u$ is the least possible boundary subsidy. Replaying any prefix from $u$ gives a subsidy
no larger than the end of that prefix for any feasible starting value of a closed schedule.
The empty cycle has least boundary zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §17.3, pp. 304–305, concerns feasible rent division.
The closure test, constructive least boundary and prefix minimality for this directed subsidy
problem are proved here. -/
theorem cycle (g : List ℝ) : let u := run g 0
    ((∃ t, 0 ≤ t ∧ Walk g t t) ↔ g.sum ≤ 0) ∧
      (g.sum ≤ 0 → IsLeast {t | 0 ≤ t ∧ Walk g t t} u ∧ ∀ pre post : List ℝ,
        g=pre++post → ∀ t y, 0 ≤ t → Walk g t t → Walk pre t y → run pre u ≤ y) := by
  intro u
  have nn (xs : List ℝ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ run xs t := by
    induction xs generalizing t with | nil => exact ht | cons x xs ih => exact ih _ (le_max_left ..)
  have mk (tot : g.sum ≤ 0) : Walk g u u := by
    have fix : run g u=u := by rw [lap g u (nn g 0 le_rfl)]; exact max_eq_left (by linarith)
    have path : Walk g u (run g u) := (least_end g u).1
    rwa [fix] at path
  have lower (t : ℝ) (ht : 0 ≤ t) (w : Walk g t t) : u ≤ t :=
    (mono_run g ht).trans ((least_end g t).2 w)
  refine ⟨⟨?_, fun tot => ⟨u, nn g 0 le_rfl, mk tot⟩⟩, ?_⟩
  · rintro ⟨t, ht, w⟩; have bound := (least_end g t).2 w; rw [lap g t ht] at bound
    linarith [(max_le_iff.mp bound).2]
  · intro tot; refine ⟨⟨⟨nn g 0 le_rfl, mk tot⟩, fun t h => lower t h.1 h.2⟩, ?_⟩
    intro pre _ _ t y ht w pw; exact (mono_run pre (lower t ht w)).trans ((least_end pre t).2 pw)

end MathlibExt.GameTheory.CyclicEnvySubsidies
