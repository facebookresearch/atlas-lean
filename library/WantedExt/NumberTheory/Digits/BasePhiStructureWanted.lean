/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.List.Destutter
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
public import MathlibExt.NumberTheory.Digits.BasePhiStructureGeneralizedBeattyDiffEqFibInf
public import MathlibExt.NumberTheory.Digits.BasePhiEndBlocksOne
public import MathlibExt.NumberTheory.Digits.BasePhiLucasFib
public import MathlibExt.NumberTheory.Digits.BasePhiRepresentationsComplete
public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
public import MathlibExt.NumberTheory.Digits.BasePhiLucasSplitting
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiNoEndBlockOneZerosOne
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiShortEndBlocks
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiEndBlocksLucasWythoff
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructure
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiLucasBorderCodes
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiNegativePartsSurject
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiNoBlockOneZerosDot
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructureLucasIntervals
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructureGamma
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiPropagationPrinciple
public import MathlibExt.NumberTheory.Digits.BeattySetComplement
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiDigitsDotOne

/-!
# The structure of base phi expansions

Statements from F. Michel Dekking, *The Structure of Base Phi Expansions*,
INTEGERS 24 (2024), Article A24 (arXiv:2305.08349).

The base phi expansion `β(N)` of a natural number `N` is its unique finite
expansion `N = ∑ dᵢ φ ^ i` with digits `0, 1` and no two adjacent digits `1`.
It is encoded, as in `BasePhiRepresentationsWanted`, by the finite set
`S : Finset ℤ` of positions of its digits `1`. Statements about `β(N)` are stated
for every `S` with `IsBasePhiExpansion N S`; existence and uniqueness of `S` are
Bergman's theorem and are not assumed. The positive part `β⁺(N)` is
`S.filter (0 ≤ ·)` and the negative part `β⁻(N)` is `S.filter (· < 0)`.
-/

open scoped goldenRatio

namespace MetaMathlibExt

@[expose] public section

/-- **Generalized Beatty sequence at zero.** Let $\varphi$ be the golden ratio. For all integers
$p, q, r$, the generalized Beatty sequence $V(p, q, r)(n) = p\lfloor n\varphi \rfloor + qn + r$
takes the value $V(p, q, r)(0) = r$ at $n = 0$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 6 (`V₀`). -/
theorem generalizedBeatty_zero (p q r : ℤ) : generalizedBeatty p q r 0 = r := by
  simp [generalizedBeatty]

/-- **Generalized Beatty sequence at one.** Let $\varphi$ be the golden ratio. For all integers
$p, q, r$, the generalized Beatty sequence $V(p, q, r)(n) = p\lfloor n\varphi \rfloor + qn + r$
takes the value $V(p, q, r)(1) = p + q + r$ at $n = 1$, since $\lfloor \varphi \rfloor = 1$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 5. -/
theorem generalizedBeatty_one (p q r : ℤ) : generalizedBeatty p q r 1 = p + q + r := by
  have h : ⌊φ⌋ = 1 := by
    rw [Int.floor_eq_iff]
    exact ⟨by simpa using Real.one_lt_goldenRatio.le, by
      simpa [one_add_one_eq_two] using Real.goldenRatio_lt_two⟩
  simp [generalizedBeatty, h]

/-- **The value at one is a term of a generalized Beatty sequence.** Let $\varphi$ be the golden
ratio. For all integers $p, q, r$, the number $p + q + r$ is a term
$p \lfloor n \varphi \rfloor + q n + r$, $n \ge 1$, of the generalized Beatty sequence
$V(p, q, r)$; it is the term at $n = 1$, since $\lfloor \varphi \rfloor = 1$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 5. -/
theorem add_add_mem_beattySet (p q r : ℤ) : p + q + r ∈ beattySet p q r :=
  ⟨1, le_rfl, (generalizedBeatty_one p q r).symm⟩

/-- **The initial term of a generalized Beatty set.** For all integers $p$, $q$ and $r$, the
integer $r$ belongs to the set $V_0(p, q, r)$ of terms $p \lfloor n\varphi \rfloor + qn + r$,
$n \ge 0$, of the generalized Beatty sequence, where $\varphi$ is the golden ratio; indeed $r$
is its term at $n = 0$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 6. -/
theorem mem_beattySet₀_self (p q r : ℤ) : r ∈ beattySet₀ p q r :=
  ⟨0, generalizedBeatty_zero p q r⟩

/-- **Generalized Beatty sequences composed with the Wythoff sequences.** Let $\varphi$ be the
golden ratio and, for integers $a$, $b$, $c$ and natural numbers $n$, let
$V(a, b, c)(n) = a \lfloor n\varphi \rfloor + bn + c$. Let $A(n) = \lfloor n\varphi \rfloor$ and
$B(n) = \lfloor n\varphi \rfloor + n$ be the lower and upper Wythoff sequences. For all integers
$p$, $q$, $r$ and every natural number $n \ge 1$,
$V(p, q, r)(A(n)) = V(p + q, p, r - p)(n)$ and $V(p, q, r)(B(n)) = V(2p + q, p + q, r)(n)$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Lemma 3 (`integers-2024-A24-lem-3`). -/
public theorem_wanted generalizedBeatty_comp_wythoff (p q r : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    generalizedBeatty p q r ⌊(n : ℝ) * φ⌋₊ = generalizedBeatty (p + q) p (r - p) n ∧
      generalizedBeatty p q r (⌊(n : ℝ) * φ⌋₊ + n) =
        generalizedBeatty (2 * p + q) (p + q) r n


end

end MetaMathlibExt
