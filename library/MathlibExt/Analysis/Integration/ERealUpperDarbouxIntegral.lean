/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Integration.RiemannPartition
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The upper Darboux integral of extended-real data

For `a < b` and data `v : [a, b] → [-∞, ∞)` bounded above, the upper Darboux integral is the
infimum of `∫ₐᵇ s` over the real step functions `s` with `v ≤ s` at every point of `[a, b]`; it
can be `-∞`.

## Main definitions

* `MathlibExt.Analysis.Integration.IsStepOn s a b`: `s` is constant on the open pieces of some
  partition of `[a, b]`.
* `MathlibExt.Analysis.Integration.erealUpperDarbouxIntegral v a b`: the infimum, in `EReal`, of
  the integrals of the real step majorants of `v` on `[a, b]`.

## Main results

* `MathlibExt.Analysis.Integration.IsStepOn.intervalIntegrable`: step functions are interval
  integrable.
* `MathlibExt.Analysis.Integration.erealUpperDarbouxIntegral_le`: the integral of a step majorant
  bounds the upper Darboux integral.

## Implementation notes

The partitions are main's `Partition a b` (`RiemannPartition.lean`). This is a different
construction from main's real-valued `upperDarbouxIntegral`, an infimum of upper Darboux sums of a
real function; no comparison between the two is proved here.

## References

* [J. Lebl, *Guide to Cultivating Complex Analysis* (§7.4.1) (not read;
  unverified)][lebl2026gcca]
-/

open MeasureTheory Set

@[expose] public section

namespace MathlibExt.Analysis.Integration

/-- **Step function on an interval.** A function $s : \mathbb{R} \to \mathbb{R}$ is a step
function on $[a, b]$ if there is a partition $a = x_0 < x_1 < \dots < x_n = b$ of $[a, b]$ such
that $s$ is constant on each open piece $(x_{k-1}, x_k)$, $1 \le k \le n$. The values of $s$ at the
partition points are unrestricted, and its values outside $[a, b]$ are not used. For $a > b$ there
is no partition, so no function is a step function on $[a, b]$; for $a = b$ the one-point partition
has no open pieces, so every function is.

Source: derived here. -/
def IsStepOn (s : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ P : Partition a b, ∀ k : Fin P.n, ∃ c : ℝ,
    ∀ t ∈ Ioo (P.points k.castSucc) (P.points k.succ), s t = c

/-- **Upper Darboux integral for bounded-above interval data.** For $a < b$ and a function
$v : [a, b] \to [-\infty, \infty)$ that is bounded above, the upper Darboux integral of $v$ is the
infimum of $\int_a^b s(t)\,dt$ over the real step functions $s$ on $[a, b]$ (constant on the open
pieces of a finite partition $a = x_0 < x_1 < \dots < x_n = b$) with $v(t) \le s(t)$ at every
point $t \in [a, b]$, partition points included. The infimum is taken in $[-\infty, \infty]$ and
can be $-\infty$. Only the values of $v$ and $s$ on $[a, b]$ enter.

The same formula is used for every $v : \mathbb{R} \to [-\infty, \infty]$ and all $a, b$. If $v$
has no real step majorant on $[a, b]$ (for instance, if it is not bounded above there), the
infimum is over the empty set and equals $\infty$; for $a > b$ there are no step functions, so
the value is $\infty$; for $a = b$ the value is $0$ if $v(a) < \infty$ and $\infty$ otherwise.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis* (§7.4.1, paragraph following
Theorem 7.4.3, p. 189) (not read; unverified)][lebl2026gcca]. -/
noncomputable def erealUpperDarbouxIntegral (v : ℝ → EReal) (a b : ℝ) : EReal :=
  ⨅ (s : ℝ → ℝ)
    (_ : ∃ P : Partition a b, ∀ k : Fin P.n, ∃ c : ℝ,
      ∀ t ∈ Ioo (P.points k.castSucc) (P.points k.succ), s t = c)
    (_ : ∀ t ∈ Icc a b, v t ≤ (s t : EReal)),
    ((∫ t in a..b, s t : ℝ) : EReal)

/-- **Step functions are interval integrable.** If $s$ is a step function on $[a, b]$, then $s$
is integrable on $[a, b]$: on each piece of the partition it agrees with a constant except at the
two endpoints.

Source: derived here. -/
theorem IsStepOn.intervalIntegrable {s : ℝ → ℝ} {a b : ℝ} (hs : IsStepOn s a b) :
    IntervalIntegrable s volume a b := by
  obtain ⟨P, hP⟩ := hs
  -- The partition points, extended to all of `ℕ`.
  set x : ℕ → ℝ := fun k => if h : k ≤ P.n then P.points ⟨k, Nat.lt_succ_of_le h⟩ else b with hx
  have hx0 : x 0 = a := by simp [hx, ← P.first]
  have hxn : x P.n = b := by
    simp only [hx, le_refl, dite_true, ← P.last]
    rfl
  have hpiece (k : ℕ) (hk : k < P.n) : IntervalIntegrable s volume (x k) (x (k + 1)) := by
    have hk1 : x k = P.points (Fin.castSucc ⟨k, hk⟩) := by
      simp [hx, hk.le]
    have hk2 : x (k + 1) = P.points (Fin.succ ⟨k, hk⟩) := by
      simp [hx, Nat.succ_le_of_lt hk]
    obtain ⟨c, hc⟩ := hP ⟨k, hk⟩
    have hlt : P.points (Fin.castSucc ⟨k, hk⟩) < P.points (Fin.succ ⟨k, hk⟩) :=
      P.ordered Fin.castSucc_lt_succ
    rw [hk1, hk2, intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le]
    exact ((continuous_const (y := c)).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun t ht => (hc t ht).symm) measurableSet_Ioo
  have h := IntervalIntegrable.trans_iterate hpiece
  rwa [hx0, hxn] at h

/-- **A step majorant bounds the upper Darboux integral.** If $s$ is a step function on $[a, b]$
with $v(t) \le s(t)$ for every $t \in [a, b]$, then the upper Darboux integral of $v$ on $[a, b]$
is at most $\int_a^b s(t)\,dt$.

Source: derived here. -/
theorem erealUpperDarbouxIntegral_le {v : ℝ → EReal} {s : ℝ → ℝ} {a b : ℝ}
    (hs : IsStepOn s a b) (hv : ∀ t ∈ Icc a b, v t ≤ (s t : EReal)) :
    erealUpperDarbouxIntegral v a b ≤ ((∫ t in a..b, s t : ℝ) : EReal) :=
  (iInf_le _ s).trans ((iInf_le _ hs).trans (iInf_le _ hv))

end MathlibExt.Analysis.Integration
