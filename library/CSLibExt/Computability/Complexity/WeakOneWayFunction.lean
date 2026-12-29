/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes

/-!
# Weak one-way functions

This module defines `Cslib.Complexity.Classes.IsWeakOneWayFunction`, weak one-way functions on
bitstrings, and proves `Cslib.Complexity.Classes.isWeakOneWayFunction_of_negligible`: a
polynomial-time computable function that every polynomial-time inverter inverts with negligible
probability is weakly one-way.
-/

public section

namespace Cslib.Complexity.Classes

open MetaMathlibExt.ComplexityTheory

-- The inversion success probability of an inverter `inv` against a function `f` on bitstrings at
-- length `n` with `m` coins: the fraction of the pairs `(x, r)` of an `n`-bit string and an
-- `m`-bit string with `f (inv (n, f x, r)) = f x`, where the whole output of `inv` is the
-- candidate preimage, whatever its length.
@[nolint docBlame]
noncomputable def funInvertSucc (f : List Bool → List Bool)
    (inv : ℕ × List Bool × List Bool → List Bool) (n m : ℕ) : ℚ :=
  (Set.ncard {p : (Fin n → Bool) × (Fin m → Bool) |
    f (inv (n, f (List.ofFn p.1), List.ofFn p.2)) = f (List.ofFn p.1)} : ℚ) / (2 : ℚ) ^ (n + m)

theorem funInvertSucc_eq (f : List Bool → List Bool)
    (inv : ℕ × List Bool × List Bool → List Bool) (n m : ℕ) :
    funInvertSucc f inv n m =
      (Set.ncard {p : (Fin n → Bool) × (Fin m → Bool) |
        f (inv (n, f (List.ofFn p.1), List.ofFn p.2)) = f (List.ofFn p.1)} : ℚ) /
        (2 : ℚ) ^ (n + m) := by
  simp only [funInvertSucc]

/-- **Weak one-way functions.** A function $f$ from bitstrings to bitstrings is weakly one-way
when it is computable in polynomial time and there is a polynomial $p$ with natural-number
coefficients such that, for every polynomial $q$ with natural-number coefficients and every
polynomial-time computable inverter $A$ on triples $(n, y, r)$ of a natural number and two
bitstrings, there is $N \in \mathbb{N}$ such that for every $n \ge N$ we have $p(n) \ge 1$ and
the inversion success probability of $A$ against $f$ at length $n$ with $q(n)$ coins is at most
$1 - 1/p(n)$. Here the inversion success probability is the fraction of pairs $(x, r)$ of an
$n$-bit string $x$ and a $q(n)$-bit string $r$ such that $f(A(n, f(x), r)) = f(x)$: any preimage
of $f(x)$, of any length, counts as a success.

As for one-way function families, a probabilistic polynomial-time inverter is a polynomial-time
computable function of the length $n$, the output and $q(n)$ uniformly random coins, for any
polynomial $q$.

Source: as defined on the repository page
[Weak one-way function](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/pseudorandomness-and-one-way-functions/one-way-function-transformations/weak-one-way-function.md),
which gives no full reference for its second source and credits [O. Goldreich, *Foundations of
Cryptography, Volume 1: Basic Tools*][goldreich2001foundations] (not read; unverified), and A. C.
Yao, *Theory and Application of Trapdoor Functions*, Proceedings of the 23rd Annual IEEE Symposium
on Foundations of Computer Science (FOCS), 1982 (not read; unverified). -/
def IsWeakOneWayFunction (f : List Bool → List Bool) : Prop :=
  IsPolyTime f ∧
    ∃ p : Polynomial ℕ, ∀ (q : Polynomial ℕ) (inv : ℕ × List Bool × List Bool → List Bool),
      IsPolyTime inv → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        1 ≤ p.eval n ∧ funInvertSucc f inv n (q.eval n) ≤ 1 - 1 / ((p.eval n : ℕ) : ℚ)

theorem isWeakOneWayFunction_iff (f : List Bool → List Bool) :
    IsWeakOneWayFunction f ↔ IsPolyTime f ∧
      ∃ p : Polynomial ℕ, ∀ (q : Polynomial ℕ) (inv : ℕ × List Bool × List Bool → List Bool),
        IsPolyTime inv → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          1 ≤ p.eval n ∧ funInvertSucc f inv n (q.eval n) ≤ 1 - 1 / ((p.eval n : ℕ) : ℚ) :=
  Iff.rfl

/-- **Strongly one-way functions are weakly one-way.** Let $f$ be a polynomial-time computable
function from bitstrings to bitstrings. Suppose that for every polynomial $q$ with
natural-number coefficients and every polynomial-time computable inverter $A$ on triples
$(n, y, r)$ of a natural number and two bitstrings, the inversion success probability of $A$
against $f$ at length $n$ with $q(n)$ coins is negligible in $n$: for every $c \in \mathbb{N}$ it
is at most $1/n^c$ for all large enough $n$. Here the inversion success probability is the
fraction of pairs $(x, r)$ of an $n$-bit string $x$ and a $q(n)$-bit string $r$ such that
$f(A(n, f(x), r)) = f(x)$. Then $f$ is weakly one-way: for some polynomial $p$, every such
inverter fails to invert $f$ with probability at least $1/p(n)$ at all large enough lengths $n$.

Source: Derived here from the repository page
[Weak one-way function](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/pseudorandomness-and-one-way-functions/one-way-function-transformations/weak-one-way-function.md),
which gives no full reference for its second source and credits [O. Goldreich, *Foundations of
Cryptography, Volume 1: Basic Tools*][goldreich2001foundations] (not read; unverified), and A. C.
Yao, *Theory and Application of Trapdoor Functions*, Proceedings of the 23rd Annual IEEE Symposium
on Foundations of Computer Science (FOCS), 1982 (not read; unverified). -/
theorem isWeakOneWayFunction_of_negligible {f : List Bool → List Bool} (hf : IsPolyTime f)
    (hneg : ∀ (q : Polynomial ℕ) (inv : ℕ × List Bool × List Bool → List Bool),
      IsPolyTime inv → Negligible (fun n => funInvertSucc f inv n (q.eval n))) :
    IsWeakOneWayFunction f := by
  -- A negligible success probability is at most `1 / n`, hence at most `1 / 2`, from some length
  -- on, so the constant polynomial `2` works.
  refine ⟨hf, Polynomial.C 2, fun q inv hinv => ?_⟩
  obtain ⟨N, hN⟩ := hneg q inv hinv 1
  refine ⟨max N 2, fun n hn => ⟨by simp, ?_⟩⟩
  have h := hN n (le_of_max_le_left hn)
  have h2 : (2 : ℚ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  rw [pow_one] at h
  calc funInvertSucc f inv n (q.eval n) ≤ 1 / (n : ℚ) := h
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    _ = 1 - 1 / (((Polynomial.C 2 : Polynomial ℕ).eval n : ℕ) : ℚ) := by norm_num

end Cslib.Complexity.Classes
