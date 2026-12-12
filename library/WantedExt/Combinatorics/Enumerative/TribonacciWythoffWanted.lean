/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.ExtraTribLeftExtension
public import MathlibExt.Combinatorics.Enumerative.ExtraTribReversal
public import MathlibExt.Combinatorics.Enumerative.FibternarySums
public import MathlibExt.Combinatorics.Enumerative.TribDigitMultiples
public import MathlibExt.Combinatorics.Enumerative.TribonacciCanonization
public import MathlibExt.Combinatorics.Enumerative.TribonacciCanonizationTermination
public import MathlibExt.Combinatorics.Enumerative.TribonacciRootError
public import MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccSubMulSignChanges
public import MathlibExt.Combinatorics.Enumerative.TribonacciSuccessorRecordIndices
public import MathlibExt.Combinatorics.Enumerative.TribonacciWordDigits
public import MathlibExt.Combinatorics.Enumerative.TrithoffPrecolumns
public import MathlibExt.Combinatorics.Enumerative.TrithoffPrecolumnMultiplicities
public import MathlibExt.Combinatorics.Enumerative.TrithoffRowDifference
public import MathlibExt.Combinatorics.Enumerative.TrithoffRowNumber
public import MathlibExt.Combinatorics.Enumerative.TrithoffColumnGaps
public import MathlibExt.Combinatorics.InfiniteWord.Tribonacci
public import MathlibExt.NumberTheory.TribonacciSequenceWithInitialValues001
public import MathlibExt.Combinatorics.Enumerative.ExtraTribFiniteInversion
public import MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTendstoTrithoffFirstColumnDiv
public import MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccRecordOfPartialSum
public import MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccRecordEventuallyContains
public import MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciLeftmostCarryBoundaryWeight
public import MathlibExt.Combinatorics.Enumerative.TribonacciWythoffExistsFibternaryMultiple

/-!
# Tribonacci analogues of Wythoff-array facts (statements)

Statement-only targets from Chen, Ge, Kalashnikov, Kim, Liang, Lubashev, Qian, Raghavan,
Taycher, Wang and Khovanova, *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*. The theorem `MetaMathlibExt.tendsto_trithoff_first_column_div` is proved
in `MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTendstoTrithoffFirstColumnDiv`.
The theorem `MetaMathlibExt.tribonacci_succ_sub_mul_sign_changes` is proved in
`MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccSubMulSignChanges`.
The theorem `MetaMathlibExt.tribonacciSucc_record_of_partial_sum` is proved in
`MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccRecordOfPartialSum`.
The theorem `MetaMathlibExt.tribonacciSucc_record_eventually_contains` is proved in
`MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccRecordEventuallyContains`.
The theorem `MetaMathlibExt.exists_fibternary_multiple` is proved in
`MathlibExt.Combinatorics.Enumerative.TribonacciWythoffExistsFibternaryMultiple`.
Tribonacci numbers are `MetaMathlibExt.tribonacci`
(`T₀ = T₁ = 0`, `T₂ = 1`), the Tribonacci word is `InfiniteWord.tribonacciWord`
(0-indexed), and a Tribonacci representation is a digit list written least significant
digit first, digit `i` carrying weight `T_{i+3}` (so the last printed digit has weight `1`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The empty word represents zero.** The empty digit list is a Tribonacci representation
of $0$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Section 2.3. -/
public theorem isTribonacciRepr_nil : IsTribonacciRepr [] 0 := by
  simp [IsTribonacciRepr]

/-- **A Tribonacci representation of nine.** The digit list $(0, 1, 0, 1)$, read least
significant digit first (the word $1010$ written most significant digit first), is a
Tribonacci representation of $9$.

With $T_n$ the Tribonacci numbers ($T_0 = T_1 = 0$, $T_2 = 1$), this is
$9 = T_6 + T_4 = 7 + 2$, the paper's example $(9)_T = 1010$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Section 2.3. -/
public theorem isTribonacciRepr_nine : IsTribonacciRepr [0, 1, 0, 1] 9 := by
  unfold IsTribonacciRepr
  decide

-- The letter at a given Tribonacci representation is determined in `TribonacciWordDigits`.

/-! ## Tribonacci successor, Trithoff rows and precolumns -/

/-- **The empty digit word has Tribonacci value zero.** The Tribonacci value of the empty
digit word is $0$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Section 2.3. -/
public theorem tribonacciValue_nil : tribonacciValue [] = 0 := by
  simp [tribonacciValue]

/-- **The non-canonical Tribonacci word $1110$ has value $13$.** The digit word $1110$, written
most significant digit first, whose digits weigh the Tribonacci numbers $T_6 = 7$, $T_5 = 4$,
$T_4 = 2$ and $T_3 = 1$, has Tribonacci value $7 + 4 + 2 = 13$. It is the paper's example of a
non-canonical representation: its digits are $0$ and $1$ but it has three consecutive ones.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Section 5. -/
public theorem tribonacciValue_one_one_one_zero : tribonacciValue [0, 1, 1, 1] = 13 := by
  decide

/-- **The improper Tribonacci word $1030$ has value $13$.** The digit word $1030$, written most
significant digit first, whose digits weigh the Tribonacci numbers $T_6 = 7$, $T_5 = 4$,
$T_4 = 2$ and $T_3 = 1$, has Tribonacci value $1 \cdot 7 + 3 \cdot 2 = 13$. It is the paper's
example of an improper representation, with a digit larger than $1$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Section 6.1. -/
public theorem tribonacciValue_one_zero_three_zero : tribonacciValue [0, 3, 0, 1] = 13 := by
  decide

/-! ## ExtraTribs -/

/-- **The zero sequence is not an extraTrib.** The constant sequence $n \mapsto 0$ on
$\mathbb{Z}$ is not an extraTrib.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Section 4. -/
public theorem not_isExtraTrib_zero : ¬ IsExtraTrib (fun _ => 0) := by
  rintro ⟨-, N, hN⟩
  exact lt_irrefl 0 (hN N le_rfl)

/-! ## Canonization of improper representations

Words in this section are written most significant digit first, as in the paper; the
procedure pads a word with a `0` on the left before each step. -/

/-- **Weight of the improper word $010113$.** The word $010113$, written most significant digit
first, has weight $1 + 1 + 3 = 5$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Section 6.1. -/
public theorem tribonacciImproperWeight_example : tribonacciImproperWeight [0, 1, 0, 1, 1,
    3] = 5 := by
  decide

end

end MetaMathlibExt
