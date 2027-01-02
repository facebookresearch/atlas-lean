/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Bounds for the van der Waerden numbers `W(3, k)` (Erdős Problem 721)

Erdős Problem 721: let `W(3, k)` be the van der Waerden number defined as the minimum `n` such that
in any red/blue colouring of `{1, …, n}` there exists either a red `3`-term arithmetic progression
or a blue `k`-term arithmetic progression. Give reasonable bounds for `W(3, k)`. In particular, give
any non-trivial lower bounds for `W(3, k)` and prove that `W(3, k) < exp(k^c)` for some constant `c
< 1`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.VanDerWaerdenThreeKErdosProblem721Defs

@[expose] public section

namespace MathlibExt.Combinatorics.VanDerWaerdenThreeKErdosProblem721Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #721, https://www.erdosproblems.com/721 (status
SOLVED). UnsolvedMath record UM-30006993 (`EP-721`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Colourings are `c : ℕ → Bool` (`true` red) restricted to `{1, …, N}`; progressions have common
difference `d > 0`. Bounds on `W(3, k)` are stated through `ForcesThreeK N k` (every colouring of
`{1, …, N}` has a red `3`-term or blue `k`-term progression), which is monotone in `N`: `W(3, k) <
X` is 'some `N < X` forces' and `W(3, k) ≥ X` is 'no `N < X` forces'. The two specific challenges
are formalized: Schoen's upper bound is the target below, and Green's superpolynomial lower bound
is proved in `MathlibExt.Combinatorics.VanDerWaerdenThreeKErdosProblem721LowerBound`. The
open-ended 'reasonable bounds' is not formalized.
-/

/-- **Subexponential upper bound for $W(3, k)$ (statement).** Write $W(3, k)$ for the van der
Waerden number: the least $n$ such that every red/blue colouring of $\{1, \dots, n\}$ has a red
$3$-term or a blue $k$-term arithmetic progression (progressions have common difference
$d > 0$). Say that $N$ forces $W(3, k)$ if every red/blue colouring of $\{1, \dots, N\}$ has a red
$3$-term or a blue $k$-term arithmetic progression. This is the proposition that there is a real
constant $c < 1$ such that for all sufficiently large natural numbers $k$ some natural number
$N < \exp(k^c)$ forces $W(3, k)$. Equivalently, $W(3, k) < \exp(k^c)$ for all large $k$. -/
def vanDerWaerdenThreeSubexponential : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∀ᶠ k : ℕ in Filter.atTop,
    ∃ N : ℕ, (N : ℝ) < Real.exp ((k : ℝ) ^ c) ∧ ForcesThreeK N k

/--
**Schoen's subexponential upper bound for $W(3, k)$.** Write $W(3, k)$ for the van der Waerden
number: the least $n$ such that every red/blue colouring of $\{1, \dots, n\}$ has a red $3$-term
or a blue $k$-term arithmetic progression (progressions have common difference $d > 0$). Say that
$N$ forces $W(3, k)$ if every red/blue colouring of $\{1, \dots, N\}$ has a red $3$-term or a
blue $k$-term arithmetic progression. There is a real constant $c < 1$ such that for all
sufficiently large natural numbers $k$ some natural number $N < \exp(k^c)$ forces $W(3, k)$.
Equivalently, $W(3, k) < \exp(k^c)$ for all large $k$.

Schoen proved $W(3, k) \le \exp(O(k^{1-\delta}))$ for an absolute constant $\delta > 0$, which gives
this statement; erdosproblems.com/721 records Schoen as the first to show it. The best known bound
is now $\exp(O((\log k)^9))$, via Bloom and Sisask.

Source: T.
F. Bloom, Erdős Problems, Problem #721, https://www.erdosproblems.com/721 (status SOLVED);
resolution: T. Schoen, A subexponential upper bound for van der Waerden numbers W(3, k), Electron.
J. Combin. 28 (2021), Paper 2.34; B. Green, New lower bounds for van der Waerden numbers, Forum
Math. Pi 10 (2022), e18, Schoen's abstract: N ≤ exp(O(k^{1-c})) for an absolute c > 0 whenever {1,
…, N} splits into a 3-AP-free part and a k-AP-free part; abstract of arXiv:2102.01543 (Green): w(3,
k) ≥ k^{b(k)} with b(k) = c (log k / log log k)^{1/3}; erdosproblems.com/721: both specific
challenges of Erdős have been met,
https://www.combinatorics.org/ojs/index.php/eljc/article/view/v28i2p34.
-/
public theorem_wanted vanDerWaerdenThreeSubexponential_holds : vanDerWaerdenThreeSubexponential

end MathlibExt.Combinatorics.VanDerWaerdenThreeKErdosProblem721Wanted
