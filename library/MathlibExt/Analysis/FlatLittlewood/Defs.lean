/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Flat Littlewood polynomials: shared definitions

Definitions shared by the modules of the proof of the theorem of Balister, Bollobás, Morris,
Sahasrabudhe and Tiba (*Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020)) that some
Littlewood polynomial of each degree $n \ge 2$ has modulus between $\delta\sqrt n$ and
$\Delta\sqrt n$ on the unit circle. Theorem, lemma and equation numbers in these modules follow
the arXiv version of the paper, arXiv:1907.09464v1.

The proof writes the polynomial, multiplied by $z^{-2n}$, as
$1 + 2c(\theta) + 2i\,(s_e(\theta) + s_o(\theta))$, where $c$ is a cosine polynomial on a set of
even frequencies, $s_e$ a sine polynomial on the other even frequencies and $s_o$ a sine
polynomial on the odd frequencies. The cosine polynomial is small only on a family of short,
well-separated grid intervals (`BadFamily`); the odd sine polynomial is large there.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewood

open Real

/-- **Even frequencies.** The even integers $k$ with $1 \le k \le 2n$.

Source: defined here. -/
def evenRange (n : ℕ) : Finset ℕ := (Finset.Icc 1 (2 * n)).filter Even

/-- **Odd frequencies.** The odd integers $k$ with $k < 2n$, that is $1, 3, \ldots, 2n - 1$.

Source: Balister et al., *Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020),
Section 2 (the set $S_o$). -/
def oddRange (n : ℕ) : Finset ℕ := (Finset.range (2 * n)).filter Odd

/-- **Bad interval family.** A family of $N$ closed intervals $[a_i\pi/n, b_i\pi/n]$ in
$[0, \pi/2]$ with natural-number endpoints $a_i < b_i \le a_i + 6$, listed in increasing order
with gaps $a_j \ge b_i + 1$ for $i < j$, and with $100 \le a_i$ and $2 b_i + 200 \le n$, so that
every interval stays at distance at least $100\pi/n$ from $0$ and from $\pi/2$.

Source: a form of Balister et al., *Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020),
Definition 2.2: the intervals in $[0, \pi/2]$ of a suitable well-separated collection, without the
bound on their number. -/
structure BadFamily (n : ℕ) where
  /-- The number of intervals. -/
  N : ℕ
  /-- Left endpoints, in units of $\pi/n$. -/
  a : Fin N → ℕ
  /-- Right endpoints, in units of $\pi/n$. -/
  b : Fin N → ℕ
  a_lt_b : ∀ i, a i < b i
  b_le : ∀ i, b i ≤ a i + 6
  sep : ∀ i j : Fin N, i < j → b i + 1 ≤ a j
  hundred_le : ∀ i, 100 ≤ a i
  le_half : ∀ i, 2 * b i + 200 ≤ n

/-- **Membership in a bad family.** For a bad family of intervals $[a_i\pi/n, b_i\pi/n]$, $i < N$
(natural numbers $100 \le a_i < b_i \le a_i + 6$ with $2b_i + 200 \le n$ and $b_i + 1 \le a_j$ for
$i < j$), the real number $\theta$ lies in $[a_i\pi/n, b_i\pi/n]$ for some $i$.

Source: defined here. -/
def BadFamily.Mem {n : ℕ} (F : BadFamily n) (θ : ℝ) : Prop :=
  ∃ i, (F.a i : ℝ) * π / n ≤ θ ∧ θ ≤ (F.b i : ℝ) * π / n

end MathlibExt.Analysis.FlatLittlewood
