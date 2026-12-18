/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.BWTRuns
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import WantedExt.ComputerScience.LZ77FactorizationSizeWanted

/-!
# The BWT-runs conjecture

This module states, as a proposition, the conjecture that the number of runs in the
Burrows–Wheeler transform of a string is at most the number of phrases of a greedy LZ77
factorization of the string times a factor that is polylogarithmic in the length of the string.
The run count is that of the transform of the string followed by a sentinel letter, and the
factorization is that of the string itself; the bound is required of every greedy factorization.

The string is required to be nonempty. The transform of the empty string followed by the sentinel
is the sentinel alone, which forms one run, while the only greedy factorization of the empty
string has no phrases, so no factor makes the bound hold there.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing

/-- **The BWT-runs conjecture.** The proposition that there are a function $f$ from the natural
numbers to the real numbers and a natural number $k$ such that $f(n) = O\big((\log n)^k\big)$ as
$n \to \infty$ and
$$r(T) \le z \cdot f(|T|)$$
for every linearly ordered alphabet $\Sigma$, every nonempty string $T$ over $\Sigma$, of length
$|T|$, and every greedy LZ77 factorization of $T$, with $z$ its number of phrases. Here $\log$ is
the natural logarithm, and $f(n) = O\big((\log n)^k\big)$ means that some real number $C$ satisfies
$|f(n)| \le C (\log n)^k$ for all sufficiently large $n$.

The number $r(T)$ is defined as follows. Let $\bot$ be a new letter, smaller than every letter of
$\Sigma$, and let $T\bot$ be the string $T$ followed by $\bot$. The Burrows–Wheeler transform of
$T\bot$ is the string of the last letters of the $|T| + 1$ cyclic rotations of $T\bot$, taken in
increasing lexicographic order, and $r(T)$ is the number of maximal blocks of equal consecutive
letters in this string, the block formed by $\bot$ included.

A greedy LZ77 factorization of $T$ writes $T$ as a concatenation of nonempty strings, its phrases,
in which each phrase, starting at a position $p$ of $T$, is chosen as follows: if some nonempty
prefix of the suffix of $T$ starting at $p$ also occurs in $T$ starting at a position before $p$,
where the two occurrences may overlap, then the phrase is a longest such prefix; otherwise the
phrase is the single letter at position $p$.

Source: derived here, after [D. Kempa and T. Kociumaka, *Resolution of the Burrows-Wheeler
Transform Conjecture* (§1, p. 2; §2, pp. 3–4)][kempa2020bwtconjecture] and [T. Gagie, G. Navarro
and N. Prezza, *Fully-Functional Suffix Trees and Optimal Text Searching in BWT-runs Bounded
Space* (§2, p. 7; §2.5, p. 9)][gagie2019fullyfunctional]. In both works the text ends with a
letter that is smaller than all others and occurs nowhere else, so it is never empty, and in the
first the number $z$ counts the phrases of the greedy LZ77 factorization of the text with that
letter. Here the letter $\bot$ enters only the transform, the factorization is that of $T$
itself, and $T$ is nonempty.

Source claims: Kempa and Kociumaka prove that $r = O(z \log^2 n)$ for every text of length $n$
that ends with such a letter (Theorem 3.2, p. 5), and they describe this as settling the
Burrows–Wheeler transform conjecture (§1, p. 2). According to them, the relation
$r = O(z \,\mathrm{polylog}\, n)$ had generally been believed false, and no nontrivial upper
bound on $r$ was known (abstract; §1, pp. 1–2), whereas almost all other compressors had been
shown either to stay always within a polylogarithmic factor of $z$ or to exceed $z$ by a
polynomial factor $n^{\varepsilon}$ on some texts (abstract; §1, p. 2). -/
def BWTRunsConjecture : Prop :=
  ∃ (f : ℕ → ℝ) (k : ℕ), (f =O[Filter.atTop] fun n => Real.log n ^ k) ∧
    ∀ (α : Type) [LinearOrder α] (T : List α), T ≠ [] →
      ∀ phrases : List (List α), Cslib.Algorithms.Lean.LZ77.IsGreedyFactorization T phrases →
        (BWT.runCount T : ℝ) ≤ phrases.length * f T.length

end Cslib.Bioinformatics.Indexing
