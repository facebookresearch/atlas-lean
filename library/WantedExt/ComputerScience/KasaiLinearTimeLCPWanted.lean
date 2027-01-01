/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.KasaiWordRAM
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray

/-!
# Linear-time LCP construction from the predecessor of each suffix

The target concerns a word over any linearly ordered alphabet, its supplied suffix array and
any permutation of the machine words used to name the letters. Both costs refer to the same
execution, including the pass that inverts the suffix array.
-/

namespace Cslib.Algorithms.Lean.SuffixArray

open Cslib.Computability.Machines.WordRAM KasaiRAM

universe u

/-- **Kasai's predecessor algorithm computes the LCP array in linear time.** There is a
constant `C` such that for every list `s` of length `n` over a linearly ordered alphabet and
every permutation `ρ` of the machine words, `KasaiRAM.program` halts in at most `C * (n + 1)`
word-RAM instructions and makes at most `C * n` letter comparisons. Its output is exactly the
`n - 1` longest-common-prefix lengths of adjacent suffixes in lexicographic order, an empty
list for `n` zero or one.

The `m = 2n + 1` input words give `n`, the letters named by their first-occurrence indices
permuted by `ρ`, and the zero-based suffix array of `s` without an empty suffix. The machine
has `2m` cells of `width m` bits. It builds the inverse array, then visits positions in text
order. At positive rank `r` it compares with the suffix of rank `r - 1`, starting at the
previous length minus one truncated at zero, and records the length in output slot `r - 1`.
The initial length and the length at rank zero are zero. Comparisons include mismatches.

Source: ATLAS, *Kasai et al.: the LCP array in linear time*, statement. The instruction-level
implementation and encoding are specified here. The page credits T. Kasai, G. Lee, H. Arimura,
S. Arikawa and K. Park, *Linear-Time Longest-Common-Prefix Computation in Suffix Arrays and Its
Applications*, CPM 2001, LNCS 2089 (not read; unverified). -/
public theorem_wanted kasai_linear_time_lcp :
    ∃ C : ℕ, ∀ {α : Type u} [ord : LinearOrder α] (s : List α)
      (ρ : Equiv.Perm (BitVec (width (2 * s.length + 1)))),
      let x := input s (suffixArray s) ρ
      ∃ t z, RunsIn program width (2 * ·) x t z ∧
        output s.length z = lcpArray s ∧
        comparisons t (start x) ≤ C * s.length ∧ t ≤ C * (s.length + 1)

end Cslib.Algorithms.Lean.SuffixArray
