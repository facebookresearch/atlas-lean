/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.DatalogMTL.StableModel
public import MathlibExt.Probability.KolmogorovContinuity

/-!
# Time intervals and metric ranges in real-time datalogMTL

Real-time datalogMTL attaches facts to intervals of the real line whose finite bounds are dyadic
rationals, and its metric temporal operators take ranges, intervals with nonnegative bounds. A
`DyadicInterval` is a datalogMTL `Interval` whose finite bounds are dyadic rationals, and
`DyadicInterval.toSet` is its set of real time points, which is nonempty
(`DyadicInterval.toSet_nonempty`); equal finite bounds give a closed singleton
(`DyadicInterval.toSet_eq_singleton`). A `MetricRange` is a dyadic interval with nonnegative
bounds, and it contains the delay `0` exactly when its lower bound is `0` and closed
(`MetricRange.zero_mem_toSet_iff`).

## Implementation notes

* Bounds are those of `Interval`: a finite bound is a rational with a flag, `true` for closed, and
  `none` stands for `-∞` as a lower bound and for `+∞` as an upper bound, so neither infinity is a
  time point. A dyadic interval requires its finite bounds to lie in `dyadicRationals`; their
  binary notation is not modelled.
* Every interval of the page contains a rational time point, as `Interval` requires.
* The source writes an interval as a nonempty set of dyadic rationals between two bounds, and it
  evaluates facts and ranges at real moments of time; the page reads an interval as a set of
  reals, as this module does.

## References

* [S. Brandt, E. G. Kalaycı, V. Ryzhikov, G. Xiao and M. Zakharyaschev, *Querying log data with
  metric temporal logic* (arXiv:1703.08982v3, Section 2, p. 6)][brandt2018querying]
* The ATLAS roadmap page *Time intervals and metric ranges in real-time datalogMTL*.
-/

public section

namespace Cslib.Databases.DatalogMTL

open MathlibExt.Probability.KolmogorovContinuity (dyadicRationals)

-- A nonempty set of reals between two rational bounds contains a rational: the common bound when
-- the bounds are equal, and otherwise a rational strictly inside it, by density.
/-- **Interval of real-time datalogMTL.** A datalogMTL `Interval`, with its open, closed or
infinite bounds and a rational time point between them, whose finite bounds are dyadic rationals.

Source: [S. Brandt, E. G. Kalaycı, V. Ryzhikov, G. Xiao and M. Zakharyaschev, *Querying log data
with metric temporal logic* (arXiv:1703.08982v3, Section 2, p. 6)][brandt2018querying]; the ATLAS
roadmap page *Time intervals and metric ranges in real-time datalogMTL*, which reads an interval as
a set of reals. -/
structure DyadicInterval extends Interval where
  /-- A finite lower bound is a dyadic rational. -/
  lower_dyadic : ∀ e ∈ lower, (e.1 : ℝ) ∈ dyadicRationals
  /-- A finite upper bound is a dyadic rational. -/
  upper_dyadic : ∀ e ∈ upper, (e.1 : ℝ) ∈ dyadicRationals

namespace DyadicInterval

/-- **Time points of an interval.** The reals `t` that pass both bounds of `I`: for a finite lower
bound `l`, `l < t`, or `l = t` with `l` closed; for a finite upper bound `u`, `t < u`, or `t = u`
with `u` closed.

Source: the ATLAS roadmap page *Time intervals and metric ranges in real-time datalogMTL*, which
reads an interval as a subset of the real line. -/
def toSet (I : DyadicInterval) : Set ℝ :=
  {t | (∀ e ∈ I.lower, (e.1 : ℝ) < t ∨ (e.2 = true ∧ (e.1 : ℝ) = t)) ∧
    ∀ e ∈ I.upper, t < e.1 ∨ (e.2 = true ∧ t = e.1)}

/-- `t` is a time point of `I` exactly when it passes the lower bound and the upper bound of
`I`.

Source: the ATLAS roadmap page *Time intervals and metric ranges in real-time datalogMTL*, which
reads an interval as a subset of the real line. -/
theorem mem_toSet_iff {I : DyadicInterval} {t : ℝ} :
    t ∈ I.toSet ↔ (∀ e ∈ I.lower, (e.1 : ℝ) < t ∨ (e.2 = true ∧ (e.1 : ℝ) = t)) ∧
      ∀ e ∈ I.upper, t < e.1 ∨ (e.2 = true ∧ t = e.1) :=
  Iff.rfl

/-- The time points of a dyadic interval form a nonempty set of reals.

Source: [S. Brandt, E. G. Kalaycı, V. Ryzhikov, G. Xiao and M. Zakharyaschev, *Querying log data
with metric temporal logic* (arXiv:1703.08982v3, Section 2, p. 6)][brandt2018querying], where an
interval is nonempty. Derived here. -/
theorem toSet_nonempty (I : DyadicInterval) : I.toSet.Nonempty := by
  obtain ⟨t, hl, hu⟩ := I.nonempty
  refine ⟨t, fun e he => ?_, fun e he => ?_⟩
  · rw [Option.mem_def] at he
    rw [he] at hl
    obtain ⟨l, c⟩ := e
    rcases hl with h | ⟨hc, h⟩
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr ⟨hc, by exact_mod_cast h⟩
  · rw [Option.mem_def] at he
    rw [he] at hu
    obtain ⟨u, c⟩ := e
    rcases hu with h | ⟨hc, h⟩
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr ⟨hc, by exact_mod_cast h⟩

/-- If both bounds of `I` are finite and equal to `a`, both are closed and `a` is the only time
point of `I`.

Source: the ATLAS roadmap page *Time intervals and metric ranges in real-time datalogMTL*, which
allows equal finite bounds only for the singleton `[a, a]`. Derived here. -/
theorem toSet_eq_singleton {I : DyadicInterval} {a : ℚ} {cl cu : Bool}
    (hl : I.lower = some (a, cl)) (hu : I.upper = some (a, cu)) :
    cl = true ∧ cu = true ∧ I.toSet = {(a : ℝ)} := by
  obtain ⟨t, htl, htu⟩ := I.nonempty
  rw [hl] at htl
  rw [hu] at htu
  have hcl : cl = true := by
    rcases htl with h | ⟨hc, -⟩
    · rcases htu with h' | ⟨-, h'⟩
      · exact absurd (h.trans h') (lt_irrefl _)
      · exact absurd (h'.symm ▸ h) (lt_irrefl _)
    · exact hc
  have hcu : cu = true := by
    rcases htu with h | ⟨hc, -⟩
    · rcases htl with h' | ⟨-, h'⟩
      · exact absurd (h.trans h') (lt_irrefl _)
      · exact absurd (h' ▸ h) (lt_irrefl _)
    · exact hc
  refine ⟨hcl, hcu, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun s hs => ?_⟩⟩
  · rw [mem_toSet_iff, hl, hu]
    exact ⟨fun e he => Or.inr ⟨by rw [Option.mem_def] at he; cases he; exact hcl, by
        rw [Option.mem_def] at he; cases he; rfl⟩,
      fun e he => Or.inr ⟨by rw [Option.mem_def] at he; cases he; exact hcu, by
        rw [Option.mem_def] at he; cases he; rfl⟩⟩
  · rw [mem_toSet_iff, hl, hu] at hs
    obtain ⟨hs₁, hs₂⟩ := hs
    rcases hs₁ (a, cl) rfl with h₁ | ⟨-, h₁⟩ <;> rcases hs₂ (a, cu) rfl with h₂ | ⟨-, h₂⟩
    · exact absurd (h₁.trans h₂) (lt_irrefl _)
    · exact h₂
    · exact h₁.symm
    · exact h₂

end DyadicInterval

/-- **Metric range.** A dyadic interval with nonnegative bounds: its lower bound is a finite
`l ≥ 0`, and its upper bound is `+∞` or a finite `u ≥ 0`.

Source: [S. Brandt, E. G. Kalaycı, V. Ryzhikov, G. Xiao and M. Zakharyaschev, *Querying log data
with metric temporal logic* (arXiv:1703.08982v3, Section 2, p. 6)][brandt2018querying], where
ranges are the intervals whose endpoints are nonnegative. -/
structure MetricRange extends DyadicInterval where
  /-- The lower bound is finite and nonnegative. -/
  lower_nonneg : ∃ e ∈ lower, 0 ≤ e.1
  /-- A finite upper bound is nonnegative. -/
  upper_nonneg : ∀ e ∈ upper, 0 ≤ e.1

/-- A metric range contains the delay `0` exactly when its lower bound is `0` and closed.

Source: the ATLAS roadmap page *Time intervals and metric ranges in real-time datalogMTL*. Derived
here. -/
theorem MetricRange.zero_mem_toSet_iff (R : MetricRange) :
    (0 : ℝ) ∈ R.toSet ↔ R.lower = some (0, true) := by
  obtain ⟨⟨l, c⟩, hlmem, hl0⟩ := R.lower_nonneg
  rw [Option.mem_def] at hlmem
  constructor
  · intro h
    rw [DyadicInterval.mem_toSet_iff] at h
    rcases h.1 (l, c) hlmem with h' | ⟨hc, h'⟩
    · exact absurd (by exact_mod_cast h' : l < 0) (not_lt.mpr hl0)
    · have hl : l = 0 := by exact_mod_cast h'
      rw [hlmem, hl, show c = true from hc]
  · intro h
    rw [DyadicInterval.mem_toSet_iff]
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rw [Option.mem_def, h] at he
      cases he
      exact Or.inr ⟨rfl, by simp⟩
    · obtain ⟨u, cu⟩ := e
      have hu0 : 0 ≤ u := R.upper_nonneg (u, cu) he
      rcases hu0.lt_or_eq with hu | hu
      · exact Or.inl (by exact_mod_cast hu)
      · -- With lower bound `0` closed and upper bound `0`, the rational time point is `0`.
        subst hu
        obtain ⟨t, htl, htu⟩ := R.nonempty
        rw [show R.lower = some (0, true) from h] at htl
        rw [Option.mem_def] at he
        rw [show R.upper = some (0, cu) from he] at htu
        rcases htu with ht | ⟨hc, -⟩
        · rcases htl with ht' | ⟨-, ht'⟩
          · exact absurd (ht'.trans ht) (lt_irrefl _)
          · exact absurd (ht'.symm ▸ ht) (lt_irrefl _)
        · exact Or.inr ⟨hc, by simp⟩

end Cslib.Databases.DatalogMTL
