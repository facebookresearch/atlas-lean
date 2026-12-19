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


/-- **Recursive structure of the negative parts of base phi expansions.** Let $n \ge 1$, let $L_k$
be the Lucas numbers, and for $j \ge 0$ let $\Lambda_{2j}$ be the set of natural numbers in
$[L_{2j}, L_{2j+1}]$ and $\Lambda_{2j+1}$ the set of natural numbers in
$[L_{2j+1} + 1, L_{2j+2} - 1]$. Let $T$ be a base phi expansion of a natural number $M$ and $S$ a
base phi expansion of a natural number $N$, both given as sets of positions of digits $1$. Write
$S^- = \{i \in S : i < 0\}$ and, for an integer $a$, $T_a = \{i \in T : a \le i < 0\}$. Then:
(A)(a) if $M \in \Lambda_{2n-1}$ and $N = M + L_{2n}$, then $S^- = T_{2-2n} \cup \{1-2n, -2n-2\}$;
(A)(b) if $M \in \Lambda_{2n-2}$ and $N = M + L_{2n+1}$, then $S^- = T_{4-2n} \cup \{1-2n, -2n-2\}$;
(A)(c) if $M \in \Lambda_{2n-1}$ and $N = M + L_{2n+1}$, then $S^- = T_{2-2n} \cup \{-2n-2\}$;
(B)(a) if $M \in \Lambda_{2n}$ and $N = M + L_{2n+1}$, then $S^- = T_{2-2n} \cup \{-2n-2\}$;
(B)(b) if $M \in \Lambda_{2n-1}$ and $N = M + L_{2n+2}$, then $S^- = T_{2-2n} \cup \{-2n, -2n-2\}$;
(B)(c) if $M \in \Lambda_{2n}$ and $N = M + L_{2n+2}$, then $S^- = T_{2-2n} \cup \{-2n, -2n-2\}$.

These are the paper's identities for the words $\gamma^-(N)$, the negative part of the expansion of
$N$ with its final digits $01$ removed; for example (A)(a) is
$\gamma^-(M + L_{2n}) = \gamma^-(M)\,10$. In (B)(c) the source writes $\gamma^-(N - L_{2n+1})$ for
$N \in \Lambda_{2n} + L_{2n+2}$; the shift $L_{2n+2}$ is used here, since as printed $n = 1$ and
$N = 10$ give $\gamma^-(6)\,01 = 0001$ while $\gamma^-(10) = 01$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Theorem 10 (`integers-2024-A24-thm-10`). -/
public theorem_wanted basePhi_recursive_structure_gamma (n : ℕ) (hn : 1 ≤ n)
    (M : ℕ) (T S : Finset ℤ) (hT : IsBasePhiExpansion M T) :
    (M ∈ Finset.Icc (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n) - 1) →
      IsBasePhiExpansion (M + lucasNumber (2 * n)) S →
        S.filter (· < 0) = insert (1 - 2 * n : ℤ) (insert (-2 * n - 2 : ℤ)
          (T.filter (fun i => (2 - 2 * n : ℤ) ≤ i ∧ i < 0)))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n - 2)) (lucasNumber (2 * n - 1)) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 1)) S →
        S.filter (· < 0) = insert (1 - 2 * n : ℤ) (insert (-2 * n - 2 : ℤ)
          (T.filter (fun i => (4 - 2 * n : ℤ) ≤ i ∧ i < 0)))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n) - 1) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 1)) S →
        S.filter (· < 0) = insert (-2 * n - 2 : ℤ) (T.filter (fun i => (2 - 2 * n : ℤ) ≤ i ∧ i < 0))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n)) (lucasNumber (2 * n + 1)) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 1)) S →
        S.filter (· < 0) = insert (-2 * n - 2 : ℤ) (T.filter (fun i => (2 - 2 * n : ℤ) ≤ i ∧ i < 0))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n) - 1) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 2)) S →
        S.filter (· < 0) = insert (-(2 * n : ℤ)) (insert (-2 * n - 2 : ℤ)
          (T.filter (fun i => (2 - 2 * n : ℤ) ≤ i ∧ i < 0)))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n)) (lucasNumber (2 * n + 1)) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 2)) S →
        S.filter (· < 0) = insert (-(2 * n : ℤ)) (insert (-2 * n - 2 : ℤ)
          (T.filter (fun i => (2 - 2 * n : ℤ) ≤ i ∧ i < 0))))

end

end MetaMathlibExt
