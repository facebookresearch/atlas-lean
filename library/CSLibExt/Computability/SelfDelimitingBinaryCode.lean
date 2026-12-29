/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/VariableWL.lean`, lines 101–102
(`openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`).
The source file and the repository's license file name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
Adapted portion: `selfDelimitingBinaryCode` (named `integerCode` in the source).
-/

module

public import Mathlib.Data.Nat.Bits
public import MathlibExt.InformationTheory.PrefixFree
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size

/-!
# Self-delimiting binary code of a natural number

The self-delimiting binary code of a natural number $n$ writes the bit-length $\ell$ of $n$ in
unary as $\ell$ ones followed by a zero, then the $\ell$ binary digits of $n$ from least
significant to most significant (`Nat.bits n`). In particular, $0$ is coded by the single bit $0$.

## Main definitions

* `CSLibExt.Computability.selfDelimitingBinaryCode`: the self-delimiting binary code
  $1^{\ell}\,0\,b_0 b_1 \cdots b_{\ell-1}$ of a natural number $n$.

## Main statements

* `CSLibExt.Computability.length_selfDelimitingBinaryCode`: the code of $n$ has length
  $2 \cdot \operatorname{size}(n) + 1$.
* `CSLibExt.Computability.selfDelimitingBinaryCode_append_inj`: equal concatenations
  `selfDelimitingBinaryCode m ++ u = selfDelimitingBinaryCode n ++ v` imply `m = n` and `u = v`.
* `CSLibExt.Computability.isPrefixFree_selfDelimitingBinaryCode`: the code is prefix-free.
* `CSLibExt.Computability.selfDelimitingBinaryCode_injective`: the code is injective.

## References

* [OpenAI, *openai/math*, revision 3344da59 (`lean/ComparatorChallenges/VariableWL.lean`,
  `integerCode`, lines 101–102)][openai2026math3344da59]
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.Computability

/-- **Self-delimiting binary code of a natural number.** For a natural number $n$, let $\ell$ be
the number of its binary digits and let $b_0, b_1, \dots, b_{\ell-1} \in \{0, 1\}$ be these
digits from the least significant to the most significant, so that
$n = \sum_{i < \ell} b_i 2^i$, with $\ell = 0$ (no digits) when $n = 0$ and $b_{\ell-1} = 1$ when
$n > 0$. Writing `false` as $0$ and `true` as $1$, the self-delimiting binary code of $n$ is the
bit word

$$1^{\ell}\,0\,b_0 b_1 \cdots b_{\ell-1},$$

that is, $\ell$ ones, then a zero, then the digits of $n$ from the least significant to the most
significant. For example, $0$ is coded by the single bit $0$, and $6$, whose digits from the least
significant are $0, 1, 1$, by $1110011$.

Source: [OpenAI, *openai/math*, revision 3344da59 (`lean/ComparatorChallenges/VariableWL.lean`,
`integerCode`, lines 101–102)][openai2026math3344da59]. -/
def selfDelimitingBinaryCode (n : ℕ) : List Bool :=
  List.replicate (Nat.bits n).length true ++ [false] ++ Nat.bits n

/-- **Length of the self-delimiting binary code.** For every natural number $n$, letting $\ell$ be
its binary bit-length (`Nat.size n`, equal to $0$ when $n = 0$ and $\lfloor \log_2 n \rfloor + 1$
when $n > 0$), the self-delimiting binary code of $n$ has length $2\ell + 1$.

Source: derived here for the code of [OpenAI, *openai/math*, revision 3344da59
(`lean/ComparatorChallenges/VariableWL.lean`, `integerCode`,
lines 101–102)][openai2026math3344da59]. -/
theorem length_selfDelimitingBinaryCode (n : ℕ) :
    (selfDelimitingBinaryCode n).length = 2 * n.size + 1 := by
  simp only [selfDelimitingBinaryCode, List.length_append, List.length_replicate,
    List.length_singleton, Nat.size_eq_bits_len]
  omega

/-- **Unique prefix parsing of the self-delimiting binary code.** For all natural numbers $m, n$
and all bit words $u, v$, if the self-delimiting binary code of $m$ followed by $u$ equals the
self-delimiting binary code of $n$ followed by $v$, then $m = n$ and $u = v$.

Source: derived here for the code of [OpenAI, *openai/math*, revision 3344da59
(`lean/ComparatorChallenges/VariableWL.lean`, `integerCode`,
lines 101–102)][openai2026math3344da59]. -/
theorem selfDelimitingBinaryCode_append_inj {m n : ℕ} {u v : List Bool}
    (h : selfDelimitingBinaryCode m ++ u = selfDelimitingBinaryCode n ++ v) :
    m = n ∧ u = v := by
  simp only [selfDelimitingBinaryCode, List.append_assoc, List.singleton_append] at h
  have htake := congrArg (List.takeWhile id) h
  have hdrop := congrArg (List.dropWhile id) h
  simp only [List.takeWhile_append, List.dropWhile_append, List.takeWhile_replicate,
    List.dropWhile_replicate, id_eq, ↓reduceIte, List.nil_append, List.takeWhile_cons,
    List.dropWhile_cons, Bool.false_eq_true] at htake hdrop
  have hlen : (Nat.bits m).length = (Nat.bits n).length := by
    have := congrArg List.length htake
    simpa using this
  have hrest : Nat.bits m ++ u = Nat.bits n ++ v := List.cons.inj hdrop |>.2
  obtain ⟨hbits, huv⟩ := List.append_inj hrest hlen
  refine ⟨Nat.eq_of_testBit_eq fun i => ?_, huv⟩
  rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, hbits]

/-- **Prefix-freeness of the self-delimiting binary code.** For all distinct natural numbers
$m \ne n$, the self-delimiting binary code of $m$ is not a prefix of the self-delimiting binary
code of $n$.

Source: derived here for the code of [OpenAI, *openai/math*, revision 3344da59
(`lean/ComparatorChallenges/VariableWL.lean`, `integerCode`,
lines 101–102)][openai2026math3344da59]. -/
theorem isPrefixFree_selfDelimitingBinaryCode :
    MathlibExt.InformationTheory.IsPrefixFree selfDelimitingBinaryCode := by
  rintro m n hne ⟨rest, h⟩
  have h' : selfDelimitingBinaryCode m ++ rest = selfDelimitingBinaryCode n ++ [] := by
    simpa using h
  exact hne (selfDelimitingBinaryCode_append_inj h').1

/-- **Injectivity of the self-delimiting binary code.** Distinct natural numbers have distinct
self-delimiting binary codes.

Source: derived here for the code of [OpenAI, *openai/math*, revision 3344da59
(`lean/ComparatorChallenges/VariableWL.lean`, `integerCode`,
lines 101–102)][openai2026math3344da59]. -/
theorem selfDelimitingBinaryCode_injective : Function.Injective selfDelimitingBinaryCode :=
  isPrefixFree_selfDelimitingBinaryCode.injective

end CSLibExt.Computability
