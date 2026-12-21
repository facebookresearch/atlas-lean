/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm
public import CSLibExt.Bioinformatics.Assembly.LanderWaterman
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Sequence assembly from corrupted shotgun reads

Ganguly, Mossel and Rácz study shotgun sequencing in which every read is corrupted
adversarially, up to a bound on its edit distance from the true read. A sequence `X` of length
`n` over a finite alphabet `α` is drawn uniformly; `N` reads of length `L` start at positions
drawn independently and uniformly from `{1, …, n - L + 1}`; and instead of the read
`R_i = X[T_i, T_i + L - 1]` one receives an arbitrary word `R̃_i` with `ed(R_i, R̃_i) ≤ ε L`.
An approximate reconstruction algorithm for error rate `ε` with approximation factor `C`
outputs, from the multiset of corrupted reads, a word `X̂` with `ed(X, X̂) ≤ C ε n` with
probability at least `1 - δ` for all large `n`. This file defines that model.

Positions are `0`-based: a start `t : Fin (n - L + 1)` is the source's start `t + 1`, and the
read starting there is the window `X.extract t (t + L)`. The edit distance `ed(x, y)` is
`(editDistance x y).ret.distance`, the unit-cost Levenshtein distance computed by
`Cslib.Algorithms.Lean.editDistance` (`CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance`),
over an alphabet with decidable equality. A pair of a sequence and the read starts is an
`Outcome`, and `prob` is the uniform probability on outcomes. Coverage uses the start tuples and
the normalized count of `CSLibExt.Bioinformatics.Assembly.LanderWaterman`.

## Main definitions

* `Outcome α n L N`, `sequenceOf` and `read`: sequences, read starts and the uncorrupted reads.
* `prob`: the uniform probability of a set of outcomes.
* `Covers`, `coverProb` and `coverageNumber`: coverage of the sequence by the reads, its
  probability, and the number `N_cov(n, L, δ)` of reads needed to cover with probability at
  least `1 - δ`.
* `IsCorruption`, `received` and `Succeeds`: admissible corruptions, the multiset of received
  reads, and success of an algorithm on an outcome against every admissible corruption.
* `IsApproxReconstruction`: approximate reconstruction algorithms for error rate `ε` with
  approximation factor `C`.
* `readLength`: the read length `L = L̄ ln n`, rounded down.

## Main results

* `isApproxReconstruction_nil`: if `1 ≤ C ε` and `δ ≥ 0`, the algorithm that outputs the empty
  word is an approximate reconstruction algorithm for error rate `ε` with approximation factor
  `C`, since `ed(X, ∅) = n`; so the problem is interesting only for `ε < 1 / C`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the approximate reconstruction problem, (1) and (2)) and
Section 3 (the read length `L = L̄ ln (n)` and the coverage number `N_cov`).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.CorruptedReadAssembly

open Cslib.Algorithms.Lean Filter

variable {α : Type*}

/-- **Outcomes of shotgun sequencing.** `Outcome α n L N` is the type of pairs `(X, T)` of a
sequence `X : Fin n → α` and `0`-based starting positions `T : Fin N → Fin (n - L + 1)` of `N`
reads of length `L` (natural subtraction: for `L > n` the only start is `0`).

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the sequence `X ∈ Σⁿ` and the starting positions `T_i` of
the reads in `{1, 2, …, n - L + 1}`). -/
abbrev Outcome (α : Type*) (n L N : ℕ) : Type _ :=
  (Fin n → α) × (Fin N → Fin (n - L + 1))

/-- **The sequence of an outcome.** `sequenceOf ω = List.ofFn ω.1`, the sequence `X` as a list
of length `n`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the sequence of interest `X ∈ Σⁿ`). -/
def sequenceOf {n L N : ℕ} (ω : Outcome α n L N) : List α :=
  List.ofFn ω.1

/-- **Uncorrupted reads.** `read ω i = (sequenceOf ω).extract (ω.2 i) (ω.2 i + L)`: the letters
of `X` at the `0`-based positions `T i, …, T i + L - 1`, the read `R_i = X[T_i, T_i + L - 1]` of
the source with `1`-based start `T_i = T i + 1` (all of `X` when `L > n`).

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2, the uncorrupted reads `R_i = X [T_i, T_i + L - 1]`. -/
def read {n L N : ℕ} (ω : Outcome α n L N) (i : Fin N) : List α :=
  (sequenceOf ω).extract (ω.2 i) (ω.2 i + L)

/-- **Uniform probability of a set of outcomes.** For a set `S` of outcomes,
`prob S = Nat.card S / Fintype.card (Outcome α n L N)`, the fraction of the pairs `(X, T)` of a
sequence and read starts that lie in `S`, as a real number (`0` when there are no outcomes).

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (`X` uniform on `Σⁿ`, and the starts `T_i` i.i.d. uniform
in `{1, 2, …, n - L + 1}`). -/
noncomputable def prob [Fintype α] {n L N : ℕ} (S : Set (Outcome α n L N)) : ℝ :=
  (Nat.card S : ℝ) / Fintype.card (Outcome α n L N)

/-- **Coverage of a sequence by reads.** For starts `T : Fin N → Fin (n - L + 1)` of reads of
length `L`, `Covers L T` holds when every position `p : Fin n` lies in some read:
`T i ≤ p < T i + L` for some `i`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 3 (the randomly located reads cover the entire original
sequence). -/
abbrev Covers {n N : ℕ} (L : ℕ) (T : Fin N → Fin (n - L + 1)) : Prop :=
  ∀ p : Fin n, ∃ i, (T i : ℕ) ≤ p ∧ (p : ℕ) < T i + L

/-- **Coverage probability.** `coverProb n L N` is the normalized count
`Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount` of the start tuples
`T : Fin N → Fin (n - L + 1)` with `Covers L T`: their number divided by `(n - L + 1) ^ N`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 3 (the probability that the randomly located reads cover the
entire original sequence). -/
noncomputable def coverProb (n L N : ℕ) : ℝ :=
  Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount
    (Finset.univ.filter fun T : Fin N → Fin (n - L + 1) => Covers L T)

/-- **Number of reads needed for coverage.** For a sequence length `n`, a read length `L` and
`δ : ℝ`, `coverageNumber n L δ = sInf {N | 1 - δ ≤ coverProb n L N}`, the source's
`N_cov(n, L, δ)`: the least number of reads of length `L` that cover a sequence of length `n`
with probability at least `1 - δ` (`sInf ∅ = 0` in `ℕ`).

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 3, the definition of `N_cov = N_cov (n, L, δ)`. -/
noncomputable def coverageNumber (n L : ℕ) (δ : ℝ) : ℕ :=
  sInf {N | 1 - δ ≤ coverProb n L N}

/-- **Admissible corruptions of the reads.** `IsCorruption ε ω R` holds when every received
word is within edit distance `ε L` of the true read:
`(editDistance (read ω i) (R i)).ret.distance ≤ ε L` for every `i : Fin N`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2, condition (1). -/
def IsCorruption [DecidableEq α] {n L N : ℕ} (ε : ℝ) (ω : Outcome α n L N)
    (R : Fin N → List α) : Prop :=
  ∀ i, ((editDistance (read ω i) (R i)).ret.distance : ℝ) ≤ ε * L

/-- **The received multiset of reads.** `received R = Finset.univ.val.map R`, the multiset of
the words `R i` for `i : Fin N`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2 (the multiset of corrupted reads `R̃`). -/
def received {N : ℕ} (R : Fin N → List α) : Multiset (List α) :=
  Finset.univ.val.map R

/-- **Reconstruction succeeds on an outcome.** `Succeeds ε C A ω` holds when, for every
admissible corruption `R` of the reads of `ω` (`IsCorruption ε ω R`), the output of `A` on the
received multiset satisfies `(editDistance (sequenceOf ω) (A (received R))).ret.distance ≤ C ε n`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2, conditions (1) and (2). -/
def Succeeds [DecidableEq α] {n L N : ℕ} (ε C : ℝ) (A : Multiset (List α) → List α)
    (ω : Outcome α n L N) : Prop :=
  ∀ R : Fin N → List α, IsCorruption ε ω R →
    ((editDistance (sequenceOf ω) (A (received R))).ret.distance : ℝ) ≤ C * ε * n

/-- **Approximate reconstruction algorithms.** For read lengths `L n`, numbers of reads `N n`,
an error rate `ε`, an approximation factor `C` and a failure probability `δ`, a family `A n` of
maps from multisets of words to words is an approximate reconstruction algorithm when, for all
large `n`, `1 - δ ≤ prob {ω | Succeeds ε C (A n) ω}` on `Outcome α n (L n) (N n)`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2, the goal (2) and the definition of an approximate
reconstruction algorithm for error rate `ε` with approximation factor `C`. -/
def IsApproxReconstruction (α : Type*) [Fintype α] [DecidableEq α] (L N : ℕ → ℕ) (ε C δ : ℝ)
    (A : ℕ → Multiset (List α) → List α) : Prop :=
  ∀ᶠ n in atTop, 1 - δ ≤ prob {ω : Outcome α n (L n) (N n) | Succeeds ε C (A n) ω}

/-- **Logarithmic read length.** `readLength L̄ n = ⌊L̄ * Real.log n⌋₊`, the read length
`L = L̄ ln (n)` rounded down to a natural number (`Real.log 0 = 0`, and `⌊r⌋₊ = 0` for
`r < 0`).

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 3, `L = L̄ ln (n)`, and footnote 3 on non-integer values that
are meant to be integers. -/
noncomputable def readLength (Lbar : ℝ) (n : ℕ) : ℕ :=
  ⌊Lbar * Real.log n⌋₊

/-- **The empty output when `1 ≤ C ε`.** Let `α` be a finite nonempty alphabet with decidable
equality, `L` and `N` read lengths and numbers of reads, and `ε`, `C`, `δ` real numbers with
`1 ≤ C ε` and `0 ≤ δ`. Then the algorithm that always outputs the empty word is an
approximate reconstruction algorithm for error rate `ε` with approximation factor `C` and
failure probability `δ`: its output is at edit distance `n ≤ C ε n` from every sequence of
length `n`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 2, the remark after (2) that `ed (X, ∅) = n`, so that for a
given approximation factor `C` the problem is interesting only for `ε < 1 / C`. -/
theorem isApproxReconstruction_nil [Fintype α] [DecidableEq α] [Nonempty α] (L N : ℕ → ℕ)
    {ε C δ : ℝ}
    (h : 1 ≤ C * ε) (hδ : 0 ≤ δ) :
    IsApproxReconstruction α L N ε C δ fun _ _ => [] := by
  refine Eventually.of_forall fun n => ?_
  have hS : {ω : Outcome α n (L n) (N n) | Succeeds ε C (fun _ => []) ω} = Set.univ := by
    refine Set.eq_univ_of_forall fun ω R _ => ?_
    rw [editDistance_nil_right, sequenceOf, List.length_ofFn]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  rw [hS, prob, Nat.card_univ, Nat.card_eq_fintype_card,
    div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  linarith

end Domains.Biology.ComputationalBiology.CorruptedReadAssembly
