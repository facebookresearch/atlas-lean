/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Signpost sequences, rounding rules and the divisor apportionment set

A divisor method of apportionment scales nonnegative weights `v₁, …, v_ℓ` (votes, populations)
by a common multiplier `μ > 0` and rounds each scaled weight `μ vⱼ` with a rounding rule. The
rounding rule is given by a signpost sequence `s`: For a positive input strictly between $s(n)$ and
$s(n+1)$ the unique rounded value is $n$. At a positive signpost $s(n)$ the two values are $n-1$ and
$n$; zero always rounds to zero, even when $s(1)=0$. Gaffke and Pukelsheim describe the resulting
apportionment set `A_v(h)` of seat vectors with `h` seats in all, the max–min inequality and the
goal function whose minimizers among the feasible vectors are the apportionments.

## Main definitions

* `IsSignpostSeq s`: `s` is a signpost sequence.
* `roundingRule s t`: the values to which `t` rounds.
* `IsFeasible s v h x`: `x` is a feasible seat vector for the weights `v` and the house size `h`.
* `apportionmentSet s v h`: the apportionment set `A_v(h)`.
* `MaxMinIneq s v x`: the max–min inequality.
* `goalFunction s v x`: the goal function `F_v`.

## Main results

* `IsSignpostSeq.roundingRule_eq`: the rounding rule of a signpost sequence takes one value or
  two consecutive values at every `t ≥ 0`.

## Implementation notes

* The parties form a finite type `ι`, the weights a real vector `v : ι → ℝ`, and the support of
  `v` is the set of parties with `0 < v j`; the source's weights are nonnegative and not all zero.
* A signpost sequence is nondecreasing, since `s(n) ≤ n ≤ s(n + 1)`. Two elements `m + 2 ≤ m'` of
  `⟦t⟧` would give `s(m' - 1) = s(m') = m' - 1`: one signpost at its upper bound and another at its
  lower bound, which the definition excludes.

## References

* N. Gaffke and F. Pukelsheim, *Divisor methods for proportional representation systems: An
  optimization approach to vector and matrix apportionment problems*, Mathematical Social Sciences
  56 (2008), 166–184 (the version read: the published version, deposited on F. Pukelsheim's
  University of Augsburg page), Sections 2–5.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.DivisorApportionment

open Finset

/-- **Signpost sequence.** A sequence `s : ℕ → ℝ` is a signpost sequence when `s(0) = 0`,
`n - 1 ≤ s(n) ≤ n` for every `n ≥ 1`, and there are no `n ≥ 1` and `m ≥ 2` with `s(n) = n` and
`s(m) = m - 1`: no signpost lies at its upper bound while another lies at its lower bound. It is
pervious when `s(1) > 0` and impervious when `s(1) = 0`.

Source: introduced here, for the signpost sequences of N. Gaffke and F. Pukelsheim, *Divisor
methods for proportional representation systems: An optimization approach to vector and matrix
apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184 (the version read: the
published version, deposited on F. Pukelsheim's University of Augsburg page), Section 2, where they
are defined with the convention `s(0) = 0`. -/
structure IsSignpostSeq (s : ℕ → ℝ) : Prop where
  zero : s 0 = 0
  mem : ∀ n : ℕ, 1 ≤ n → (n : ℝ) - 1 ≤ s n ∧ s n ≤ n
  not_upper_and_lower : ¬ ∃ n m : ℕ, 1 ≤ n ∧ 2 ≤ m ∧ s n = n ∧ s m = (m : ℝ) - 1

/-- **Rounding rule of a signpost sequence.** For `s : ℕ → ℝ` and a real number `t`,
`roundingRule s t` is `{0}` when `t = 0`, and otherwise the set of natural numbers `n` with
`s(n) ≤ t ≤ s(n + 1)`.

Source: introduced here, for the rounding rule `⟦·⟧` of N. Gaffke and F. Pukelsheim, *Divisor
methods for proportional representation systems: An optimization approach to vector and matrix
apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184 (the version read: the
published version, deposited on F. Pukelsheim's University of Augsburg page), Section 2, which is
stated there for signpost sequences and `t ≥ 0`. -/
noncomputable def roundingRule (s : ℕ → ℝ) (t : ℝ) : Set ℕ :=
  if t = 0 then {0} else {n | s n ≤ t ∧ t ≤ s (n + 1)}

variable {ι : Type*} [Fintype ι]

/-- **Feasible seat vector.** For `s : ℕ → ℝ`, weights `v : ι → ℝ` on a finite set of parties, a
house size `h` and a seat vector `x : ι → ℕ`, `IsFeasible s v h x` holds when the seats sum to
`h` and `x` lies in `ℕ^ℓ_v`: when `s(1) > 0`, every party with a seat has positive weight, and
otherwise exactly the parties of positive weight have seats.

Source: introduced here, for the feasible vectors of N. Gaffke and F. Pukelsheim, *Divisor methods
for proportional representation systems: An optimization approach to vector and matrix
apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184 (the version read: the
published version, deposited on F. Pukelsheim's University of Augsburg page), Section 3, which is
stated there for signpost sequences, nonnegative weights that are not all zero and house sizes
with the house size assumption (`h ≥ 0` when `s(1) > 0`, and `h` at least the number of parties of
positive weight when `s(1) = 0`). -/
def IsFeasible (s : ℕ → ℝ) (v : ι → ℝ) (h : ℕ) (x : ι → ℕ) : Prop :=
  ∑ j, x j = h ∧ if 0 < s 1 then ∀ j, 0 < x j → 0 < v j else ∀ j, 0 < x j ↔ 0 < v j

/-- **Divisor apportionment set.** For `s : ℕ → ℝ`, weights `v : ι → ℝ` on a finite set of parties
and a house size `h`, `apportionmentSet s v h` is the set `A_v(h)` of seat vectors `x : ι → ℕ` with
`∑ⱼ xⱼ = h` for which some multiplier `μ > 0` has `xⱼ ∈ roundingRule s (μ vⱼ)` for every party
`j`.

Source: introduced here, for the apportionment set `A_v(h)` of N. Gaffke and F. Pukelsheim,
*Divisor methods for proportional representation systems: An optimization approach to vector and
matrix apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184 (the version
read: the published version, deposited on F. Pukelsheim's University of Augsburg page), Section 4,
which is stated there for signpost sequences, nonnegative weights that are not all zero and house
sizes with the house size assumption of Section 3. -/
def apportionmentSet (s : ℕ → ℝ) (v : ι → ℝ) (h : ℕ) : Set (ι → ℕ) :=
  {x | ∑ j, x j = h ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ j, x j ∈ roundingRule s (μ * v j)}

/-- **Max–min inequality.** For `s : ℕ → ℝ`, weights `v : ι → ℝ` and a seat vector `x : ι → ℕ`,
`MaxMinIneq s v x` holds when `s(xⱼ) / vⱼ ≤ s(xₖ + 1) / vₖ` for all parties `j` and `k` of positive
weight: the inequality `max_{j ∈ supp v} s(xⱼ)/vⱼ ≤ min_{j ∈ supp v} s(xⱼ + 1)/vⱼ`, written for
each pair of parties.

Source: introduced here, for the max–min inequality of N. Gaffke and F. Pukelsheim, *Divisor
methods for proportional representation systems: An optimization approach to vector and matrix
apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184 (the version read: the
published version, deposited on F. Pukelsheim's University of Augsburg page), Section 4, which is
stated there for signpost sequences, nonnegative weights that are not all zero and feasible
seat vectors. -/
def MaxMinIneq (s : ℕ → ℝ) (v : ι → ℝ) (x : ι → ℕ) : Prop :=
  ∀ j k, 0 < v j → 0 < v k → s (x j) / v j ≤ s (x k + 1) / v k

/-- **Goal function.** For `s : ℕ → ℝ`, weights `v : ι → ℝ` and a seat vector `x : ι → ℕ`,
`goalFunction s v x` is `F_v(x) = ∏_{j : vⱼ > 0} ∏_{n ≤ xⱼ, s(n) > 0} s(n) / vⱼ`, the inner
product running over the natural numbers `n ≤ xⱼ` with `s(n) > 0`; an empty product is `1`.

Source: introduced here, for the goal function `F_v` of problem (V) of N. Gaffke and
F. Pukelsheim, *Divisor methods for proportional representation systems: An optimization approach
to vector and matrix apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184 (the
version read: the published version, deposited on F. Pukelsheim's University of Augsburg page),
Section 5, which is stated there on `ℕ^ℓ_v` for signpost sequences and nonnegative weights that
are not all zero. -/
noncomputable def goalFunction (s : ℕ → ℝ) (v : ι → ℝ) (x : ι → ℕ) : ℝ :=
  ∏ j ∈ univ.filter (fun j => 0 < v j), ∏ n ∈ (range (x j + 1)).filter (fun n => 0 < s n),
    s n / v j

namespace IsSignpostSeq

variable {s : ℕ → ℝ}

private lemma le_succ (hs : IsSignpostSeq s) (n : ℕ) : s n ≤ s (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hs.zero]
    have := (hs.mem 1 le_rfl).1
    norm_num at this
    exact this
  · have h1 := (hs.mem n hn).2
    have h2 := (hs.mem (n + 1) (Nat.le_add_left 1 n)).1
    push_cast at h2
    linarith

private lemma monotone (hs : IsSignpostSeq s) : Monotone s :=
  monotone_nat_of_le_succ hs.le_succ

private lemma exists_lt (hs : IsSignpostSeq s) (t : ℝ) : ∃ m, t < s m := by
  obtain ⟨m, hm⟩ := exists_nat_gt (t + 1)
  refine ⟨m + 1, ?_⟩
  have := (hs.mem (m + 1) (Nat.le_add_left 1 m)).1
  push_cast at this
  linarith

-- Two elements of the rounding set differ by at most one.
private lemma le_add_one_of_mem (hs : IsSignpostSeq s) {t : ℝ} (ht : 0 < t) {m m' : ℕ}
    (hm : m ∈ roundingRule s t) (hm' : m' ∈ roundingRule s t) : m' ≤ m + 1 := by
  simp only [roundingRule, ht.ne', ↓reduceIte, Set.mem_ofPred_eq] at hm hm'
  by_contra hlt
  push Not at hlt
  -- `m + 2 ≤ m'`: the signposts `s(m + 1) ≤ s(m' - 1) ≤ s(m')` are all equal to `t`
  obtain ⟨k, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
  have h1 : s (m + 1) ≤ s k := hs.monotone (by omega)
  have h2 : s k ≤ s (k + 1) := hs.le_succ k
  have hk : 1 ≤ k := by omega
  have e1 : s k = t := by linarith [hm.2, hm'.1]
  have e2 : s (k + 1) = t := by linarith [hm.2, hm'.1]
  have hu := (hs.mem k hk).2
  have hl := (hs.mem (k + 1) (Nat.le_add_left 1 k)).1
  push_cast at hl
  -- `s(k) ≤ k ≤ s(k + 1)` forces `s(k) = k` and `s(k + 1) = k`
  have hsk : s k = k := by linarith
  have hsk1 : s (k + 1) = ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  exact hs.not_upper_and_lower ⟨k, k + 1, hk, by omega, hsk, hsk1⟩

/-- **The rounding rule takes one value or two consecutive values.** Let `s` be a signpost
sequence. For every `t ≥ 0` there is a natural number `n` such that `roundingRule s t` is `{n}` or
`{n, n + 1}`.

Source: N. Gaffke and F. Pukelsheim, *Divisor methods for proportional representation systems: An
optimization approach to vector and matrix apportionment problems*, Mathematical Social Sciences
56 (2008), 166–184 (the version read: the published version, deposited on F. Pukelsheim's
University of Augsburg page), Section 2, where the rounding rule maps `[0, ∞)` into one-element or
two-element sets of integers, the two-element sets being `{n - 1, n}` at the ties `t = s(n) > 0`. -/
theorem roundingRule_eq (hs : IsSignpostSeq s) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, roundingRule s t = {n} ∨ roundingRule s t = {n, n + 1} := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨0, Or.inl (by simp [roundingRule])⟩
  -- the least index whose signpost exceeds `t`
  have hex : ∃ m, t < s m := hs.exists_lt t
  set m₀ := Nat.find hex with hm₀
  have hm₀spec : t < s m₀ := Nat.find_spec hex
  have hm₀pos : 0 < m₀ := by
    rcases Nat.eq_zero_or_pos m₀ with h | h
    · rw [h, hs.zero] at hm₀spec
      linarith
    · exact h
  obtain ⟨n, hn⟩ : ∃ n, m₀ = n + 1 := ⟨m₀ - 1, by omega⟩
  have hsn : s n ≤ t := by
    have := Nat.find_min hex (show n < m₀ by omega)
    push Not at this
    exact this
  have hnmem : n ∈ roundingRule s t := by
    simp only [roundingRule, ht.ne', ↓reduceIte, Set.mem_ofPred_eq]
    exact ⟨hsn, by rw [← hn]; exact hm₀spec.le⟩
  -- every element of the rounding set is `n - 1` or `n`
  have hle : ∀ m ∈ roundingRule s t, m ≤ n := by
    intro m hm
    simp only [roundingRule, ht.ne', ↓reduceIte, Set.mem_ofPred_eq] at hm
    by_contra hlt
    push Not at hlt
    have : s (n + 1) ≤ s m := hs.monotone (by omega)
    rw [← hn] at this
    linarith [hm.1]
  by_cases hprev : ∃ m ∈ roundingRule s t, m < n
  · obtain ⟨m, hm, hmn⟩ := hprev
    have h1 := hs.le_add_one_of_mem ht hm hnmem
    have hmn' : m + 1 = n := by omega
    refine ⟨m, Or.inr (Set.ext fun k => ⟨fun hk => ?_, fun hk => ?_⟩)⟩
    · have hk1 := hle k hk
      have hk2 := hs.le_add_one_of_mem ht hk hm
      rcases Nat.lt_or_ge k n with h | h
      · have := hs.le_add_one_of_mem ht hk hnmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        left
        omega
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        right
        omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl
      · exact hm
      · rw [hmn']
        exact hnmem
  · push Not at hprev
    refine ⟨n, Or.inl (Set.ext fun k => ⟨fun hk => ?_, fun hk => ?_⟩)⟩
    · have := hle k hk
      have := hprev k hk
      simp only [Set.mem_singleton_iff]
      omega
    · rw [Set.mem_singleton_iff] at hk
      rw [hk]
      exact hnmem

end IsSignpostSeq

end MathlibExt.GameTheory.SocialChoice.DivisorApportionment
