/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.OrderIsoNat

/-!
# Monotone subsequences from tail maxima

An index is a peak if its value dominates its whole tail. Peaks recurring arbitrarily
late supply a nonincreasing subsequence; beyond the last peak every selected term can
be followed by a strictly larger one. Neither case assumes the terms are distinct.
-/

public section

open Filter Topology Set

namespace Subsequence

variable {α : Type*} [LinearOrder α]

/-- **A nonincreasing subsequence of tail maxima.**
Let $(x_n)_{n\ge0}$ take values in a linearly ordered set. Suppose that arbitrarily far
out there is an index $r$ such that $x_m\le x_r$ whenever $m\ge r$. There is a strictly
increasing index map $i:\mathbb N\to\mathbb N$ for which every $i(n)$ has this property
and the sequence $(x_{i(n)})$ is nonincreasing.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.10(a), p. 81, https://www.jirka.org/ra/. The hint splits the real case
according to the number of peaks; the explicit selection in a linearly ordered set is derived
here. -/
theorem exists_antitone_subsequence_of_frequent_tail_max {x : ℕ → α}
    (h : ∃ᶠ n in atTop, ∀ m ≥ n, x m ≤ x n) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ (∀ n, ∀ m ≥ i n, x m ≤ x (i n)) ∧ Antitone (x ∘ i) := by
  obtain ⟨i, hi, hp⟩ := extraction_of_frequently_atTop h
  exact ⟨i, hi, hp, fun j k hjk ↦ hp j (i k) (hi.monotone hjk)⟩

/-- **A strictly increasing subsequence starting on a peak-free tail.**
Let $(x_n)_{n\ge0}$ be a sequence in a linearly ordered set. Suppose no term at or
after index $N$ dominates its entire tail. There exists a strictly increasing index map
$i:\mathbb N\to\mathbb N$ with $i(0)=N$ for which $(x_{i(n)})$ is strictly increasing.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.10(a), p. 81, https://www.jirka.org/ra/. The hint suggests the case of
finitely many peaks. The precise starting index and the linearly ordered target are derived
here. -/
theorem exists_strictMono_subsequence_from_of_no_tail_max {x : ℕ → α} {N : ℕ}
    (h : ∀ n ≥ N, ¬ ∀ m ≥ n, x m ≤ x n) :
    ∃ i : ℕ → ℕ, i 0 = N ∧ StrictMono i ∧ StrictMono (x ∘ i) := by
  classical
  let S := {i : ℕ // N ≤ i}
  have hnext (n : S) : ∃ m : S, n.val < m.val ∧ x n.val < x m.val := by
    have hn := h n.val n.property
    push Not at hn
    obtain ⟨m, hm, hgt⟩ := hn
    exact ⟨⟨m, n.property.trans hm⟩, lt_of_le_of_ne hm (fun he ↦ hgt.ne (congrArg x he)), hgt⟩
  choose step hstep using hnext
  let path : ℕ → S := Nat.rec ⟨N, le_rfl⟩ (fun _ n ↦ step n)
  let i (n : ℕ) : ℕ := (path n).val
  exact ⟨i, rfl, strictMono_nat_of_lt_succ fun k ↦ (hstep (path k)).1,
    strictMono_nat_of_lt_succ fun k ↦ (hstep (path k)).2⟩

/-- **A convergent monotone subsequence of a bounded real sequence.**
Let $(x_n)_{n\ge0}$ be a real sequence with bounded range. There are a strictly
increasing map $i:\mathbb N\to\mathbb N$ and a real number $a$ such that $(x_{i(n)})$
is nondecreasing or nonincreasing and converges to $a$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.10(b), p. 81, https://www.jirka.org/ra/. Part (b) asks for
Bolzano–Weierstrass. Keeping monotonicity for the same convergent subsequence is derived here. -/
theorem exists_monotone_convergent_subsequence_of_bounded {x : ℕ → ℝ}
    (h : Bornology.IsBounded (range x)) : ∃ (i : ℕ → ℕ) (a : ℝ), StrictMono i ∧
      (Monotone (x ∘ i) ∨ Antitone (x ∘ i)) ∧ Tendsto (x ∘ i) atTop (𝓝 a) := by
  obtain ⟨i, hinc | hnoninc⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) x
  · have hm : StrictMono (x ∘ i) := fun _ _ hjk ↦ hinc _ _ hjk
    exact ⟨i, _, i.strictMono, .inl hm.monotone,
      tendsto_atTop_ciSup hm.monotone (h.bddAbove.mono (range_comp_subset_range i x))⟩
  · have ha : Antitone (x ∘ i) := by
      intro j k hjk
      obtain rfl | hlt := eq_or_lt_of_le hjk
      · exact le_rfl
      · exact le_of_not_gt (hnoninc j k hlt)
    exact ⟨i, _, i.strictMono, .inr ha,
      tendsto_atTop_ciInf ha (h.bddBelow.mono (range_comp_subset_range i x))⟩

end Subsequence
