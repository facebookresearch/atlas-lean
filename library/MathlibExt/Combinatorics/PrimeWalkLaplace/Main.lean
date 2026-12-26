/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 2-accessibility of primes

`OPG-1797` (Open Problem Garden, node 1797): is the set of prime
numbers 2-accessible?
UnsolvedMath record `OPG-1797`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Basic
import MathlibExt.Combinatorics.PrimeWalkLaplace.BinaryLabels
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# The primes are 2-accessible

Label each natural number by the maximum number of steps in a monochromatic prime
walk ending there, capped at the requested length. If there is no sequence of that
length, the labels are strictly increasing on monochromatic prime steps. The theorem
on unbounded labels for two colors then gives a contradiction.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PrimeTwoAccessibilityWanted

/-- **Monochromatic finite sequences.** Given a colouring $c : \mathbb{N} \to \{0, \dots, r - 1\}$
of the natural numbers with $r$ colours, a finite sequence $x_0, \dots, x_{k-1}$ of natural
numbers is monochromatic when all its terms have the same colour: $c(x_i) = c(x_j)$ for all
$i, j < k$.

Source: `OPG-1797` (Open Problem Garden, node 1797,
http://www.openproblemgarden.org/op/2_accessibility_of_primes):
the definition of `r`-accessible. -/
def IsMonochromatic {r k : ℕ} (c : ℕ → Fin r) (x : Fin k → ℕ) : Prop :=
  ∀ i j, c (x i) = c (x j)

/-- **Finite $S$-diffsequences.** For a set $S$ of natural numbers, a finite sequence
$x_0, \dots, x_{k-1}$ of natural numbers is an $S$-diffsequence when each term is the previous
one plus an element of $S$: for every $i$ with $i + 1 < k$ there is $d \in S$ with
$x_{i+1} = x_i + d$.

Source: `OPG-1797` (Open Problem Garden, node 1797,
http://www.openproblemgarden.org/op/2_accessibility_of_primes):
`x_{i+1} - x_i ∈ S`,
stated additively as `x (i+1) = x i + d` with `d ∈ S`. -/
def IsSDiffSequence (S : Set ℕ) {k : ℕ} (x : Fin k → ℕ) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < k), ∃ d ∈ S, x ⟨i + 1, h⟩ = x ⟨i, Nat.lt_of_succ_lt h⟩ + d

/-- **$r$-accessible sets of natural numbers.** A set $S \subseteq \mathbb{N}$ is $r$-accessible
when for every colouring $c : \mathbb{N} \to \{0, \dots, r - 1\}$ with $r$ colours and every
length $k \ne 1$ there is a sequence $x_0, \dots, x_{k-1}$ of natural numbers that is
monochromatic for $c$ and is an $S$-diffsequence: for each $i$ with $i + 1 < k$ there is
$d \in S$ with $x_{i+1} = x_i + d$.

Source: `OPG-1797` (Open Problem Garden, node 1797,
http://www.openproblemgarden.org/op/2_accessibility_of_primes):
`S` is `r`-accessible if for every `r`-coloring of `ℕ` and every
`k ∈ ℕ \ {1}` there is a monochromatic `S`-diffsequence of length `k`. -/
def IsRAccessible (r : ℕ) (S : Set ℕ) : Prop :=
  ∀ (c : ℕ → Fin r) (k : ℕ), k ≠ 1 → ∃ x : Fin k → ℕ,
    IsMonochromatic c x ∧ IsSDiffSequence S x

/-- **2-accessibility of the primes.** The statement that the set of prime numbers is
$2$-accessible: for every colouring $c : \mathbb{N} \to \{0, 1\}$ of the natural numbers with two
colours and every length $k \ne 1$ there is a sequence $x_0, \dots, x_{k-1}$ of natural numbers,
all of the same colour, such that each difference $x_{i+1} - x_i$ is a prime number. Open Problem
Garden question OPG-1797 asks whether this holds.

Source: `OPG-1797` (Open Problem Garden, node 1797,
http://www.openproblemgarden.org/op/2_accessibility_of_primes). -/
def conjecture : Prop :=
  IsRAccessible 2 { n | Nat.Prime n }

private def EndsAt (c : ℕ → Fin 2) (x n : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, f n = x ∧ (∀ i ≤ n, c (f i) = c x) ∧
    ∀ i < n, ∃ p : ℕ, p.Prime ∧ f (i + 1) = f i + p

private lemma EndsAt.extend {c : ℕ → Fin 2} {x n p : ℕ} (h : EndsAt c x n)
    (hp : p.Prime) (hc : c x = c (x + p)) : EndsAt c (x + p) (n + 1) := by
  obtain ⟨f, hf, he, hs⟩ := h
  let g (i : ℕ) := if i ≤ n then f i else x + p
  refine ⟨g, by simp [g], ?_, ?_⟩
  · intro i _
    unfold g
    split
    · exact (he i ‹_›).trans hc
    rfl
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
  · obtain ⟨q, hq, hq'⟩ := hs i hlt
    exact ⟨q, hq, by simp [g, hlt.le, show i + 1 ≤ n from hlt, hq']⟩
  exact ⟨p, hp, by simp [g, hf]⟩

/--
**The primes are 2-accessible.** The set of prime numbers is $2$-accessible: for every colouring
$c : \mathbb{N} \to \{0, 1\}$ of the natural numbers with two colours and every length $k \ne 1$
there is a sequence $x_0, \dots, x_{k-1}$ of natural numbers, all of the same colour, such that
each difference $x_{i+1} - x_i$ is a prime number.

Quester proves this as a special case of Theorem 1 of the paper, using the
Frantzikinakis–Host–Kra recurrence theorem along shifted primes.

Source: Oscar Quester, The
Primes are 2-Accessible, arXiv preprint (2026), arXiv:2606.00410,
https://arxiv.org/abs/2606.00410; Nikos Frantzikinakis, Bernard Host, Bryna Kra, The polynomial
multidimensional Szemeredi theorem along shifted primes, Israel J. Math. 194 (2013), 331-348,
arXiv:1009.1484, https://arxiv.org/abs/1009.1484. Moved from
`OpenConjectures/Combinatorics/PrimeTwoAccessibility`.
-/
public theorem conjecture_holds : conjecture := by
  classical
  intro c k _
  by_contra h
  have small (x n : ℕ) (hn : EndsAt c x n) : n < k := by
    by_contra! hnk
    obtain ⟨f, _, he, hs⟩ := hn
    apply h
    refine ⟨fun i => f i.val, ?_, ?_⟩
    · exact fun i j => (he i (i.isLt.le.trans hnk)).trans (he j (j.isLt.le.trans hnk)).symm
    intro i hi
    exact hs i (by omega)
  let L (x) := Nat.findGreatest (EndsAt c x) k
  have hL (x : ℕ) : EndsAt c x (L x) :=
    Nat.findGreatest_spec (Nat.zero_le k)
      ⟨fun _ => x, rfl, fun _ _ => rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have inc (x p : ℕ) (hp : p.Prime) (hc : c x = c (x + p)) : L x < L (x + p) := by
    have he := (hL x).extend hp hc
    exact Nat.le_findGreatest (small _ _ he).le he
  obtain ⟨x, hx⟩ := PrimeWalk.unbounded_labels inc k
  exact hx.not_gt (small _ _ (hL x))

end MathlibExt.Combinatorics.PrimeTwoAccessibilityWanted
