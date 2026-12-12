/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwoPrimeDCarmichael
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Primary 5-Carmichael numbers with prescribed Jacobi signs

The extended digit sum and primary D-Carmichael predicate accompany the theorem that
prime k-tuples give infinitely many primary 5-Carmichael numbers of each three-term signature.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 6 (`integers-2026-A102-thm-6`).
-/

namespace MetaMathlibExt

@[expose] public section

/-! ## Absolute Lucas pseudoprimes -/

/-- **Extended digit sum.** Let $D$ be an integer and let $p \ge 2$ and $n$ be natural numbers, with
base-$p$ expansion $n = \sum_i c_i p^i$, $0 \le c_i < p$. With
$\varepsilon_p = \left(\frac{D}{p}\right)$ the Jacobi symbol, the extended digit sum of $n$ is
$s_p(n) = \sum_i c_i \varepsilon_p^i$.

For $p \le 1$ the definition gives $s_p(n) = n$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
equation (6). -/
def lucasDigitSum (D : ℤ) (p n : ℕ) : ℤ :=
  ((Nat.digits p n).mapIdx fun i c => (c : ℤ) * jacobiSym D p ^ i).sum

/-- **Primary $D$-Carmichael number.** Let $D$ be an integer. A natural number $n$ is a primary
$D$-Carmichael number when $n$ is a $D$-Carmichael number and
$|s_p(n) - \varepsilon_n| \le p - \varepsilon_p$ for every prime $p \mid n$, where
$\varepsilon_m = \left(\frac{D}{m}\right)$ is the Jacobi symbol and $s_p(n) = \sum_i c_i
\varepsilon_p^i$ is the extended digit sum of the base-$p$ expansion $n = \sum_i c_i p^i$.

In the paper's terms, $n$ has degree at most one: the number $d_p$ with
$s_p(n) = \varepsilon_n + d_p (p - \varepsilon_p)$ satisfies $|d_p| \le 1$ for every prime
$p \mid n$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Definition 3. -/
def IsPrimaryDCarmichael (D : ℤ) (n : ℕ) : Prop :=
  IsDCarmichael D n ∧ ∀ p ∈ n.primeFactors,
    |lucasDigitSum D p n - jacobiSym D n| ≤ p - jacobiSym D p

private def coefficients (i : Fin 8) : Fin 3 → ℕ × ℕ :=
  match i.val with
  | 0 => ![(30, 91), (60, 181), (90, 271)]
  | 1 => ![(330, 779), (1980, 4669), (3630, 8557)]
  | 2 => ![(330, 829), (990, 2483), (3630, 9109)]
  | 3 => ![(120, 299), (360, 893), (960, 2383)]
  | 4 => ![(70, 143), (140, 289), (490, 1009)]
  | 5 => ![(70, 143), (140, 289), (490, 1007)]
  | 6 => ![(10, 23), (20, 47), (50, 121)]
  | _ => ![(70, 193), (140, 387), (490, 1357)]

private def signs (i : Fin 8) : Fin 3 → ℤ :=
  match i.val with
  | 0 => ![1, 1, 1]
  | 1 => ![1, 1, -1]
  | 2 => ![1, -1, 1]
  | 3 => ![1, -1, -1]
  | 4 => ![-1, 1, 1]
  | 5 => ![-1, 1, -1]
  | 6 => ![-1, -1, 1]
  | _ => ![-1, -1, -1]

private def factor (i : Fin 8) (j : Fin 3) (x : ℕ) : ℕ :=
  (coefficients i j).1 * x + (coefficients i j).2

private def number (i : Fin 8) (x : ℕ) : ℕ :=
  factor i 0 x * factor i 1 x * factor i 2 x

private def signature (i : Fin 8) : List ℤ :=
  [signs i 0, signs i 1, signs i 2]

private def forms (i : Fin 8) : List (ℤ × ℤ) :=
  [((coefficients i 0).1, (coefficients i 0).2),
    ((coefficients i 1).1, (coefficients i 1).2),
    ((coefficients i 2).1, (coefficients i 2).2)]

private def digitData (i : Fin 8) : Fin 3 → (ℕ × ℕ) × (ℕ × ℕ) × ℕ :=
  match i.val with
  | 0 => ![((0, 2), (30, 84), 5), ((15, 45), (45, 136), 0), ((70, 211), (20, 60), 0)]
  | 1 => ![((0, 60), (330, 652), 65), ((1375, 3240), (605, 1427), 0), ((180, 426), (180, 425), 0)]
  | 2 => ![((0, 40), (330, 755), 32), ((220, 558), (220, 558), 1), ((3540, 8882), (90, 225), 0)]
  | 3 => ![((0, 36), (120, 240), 23), ((320, 796), (320, 797), 0), ((45, 111), (45, 112), 0)]
  | 4 => ![((0, 24), (0, 37), 14), ((35, 76), (105, 210), 1), ((470, 967), (20, 40), 0)]
  | 5 => ![((0, 18), (0, 33), 14), ((35, 79), (105, 209), 1), ((20, 40), (20, 41), 0)]
  | 6 => ![((0, 6), (0, 17), 10), ((5, 10), (5, 12), 1), ((46, 113), (4, 8), 0)]
  | _ => ![((0, 6), (0, 19), 14), ((105, 289), (105, 289), 1), ((20, 56), (20, 55), 0)]

private def digitList (i : Fin 8) (j : Fin 3) (x : ℕ) : List ℕ :=
  let d := digitData i j
  if d.2.2 = 0 then [0, d.1.1 * x + d.1.2, d.2.1.1 * x + d.2.1.2]
  else [0, d.1.1 * x + d.1.2, d.2.1.1 * x + d.2.1.2, d.2.2]

private def quotientData (i : Fin 8) : Fin 3 → ℤ × ℤ × ℤ :=
  match i.val with
  | 0 => ![(5400, 32730, 49596), (2700, 16365, 24798), (1800, 10910, 16532)]
  | 1 => ![(7187400, 33913110, 40003986), (1197900, 5652185, 6667331), (653400, 3083010, 3636726)]
  | 2 => ![(3593700, 18042090, 22644963), (1197900, 6014030, 7548321), (326700, 1640190, 2058633)]
  | 3 => ![(345600, 1718040, 2135160), (115200, 572680, 711720), (43200, 214755, 266895)]
  | 4 => ![(68600, 281890, 289576), (34300, 140945, 144788), (9800, 40270, 41368)]
  | 5 => ![(68600, 281610, 289002), (34300, 140805, 144501), (9800, 40230, 41286)]
  | 6 => ![(1000, 4670, 5450), (500, 2335, 2725), (200, 934, 1090)]
  | _ => ![(68600, 378630, 522452), (34300, 189315, 261226), (9800, 54090, 74636)]

private def localQuotient (i : Fin 8) (j : Fin 3) (x : ℕ) : ℤ :=
  (quotientData i j).1 * (x : ℤ) ^ 2 +
    (quotientData i j).2.1 * x + (quotientData i j).2.2

private lemma factor_bounds (i : Fin 8) (j : Fin 3) (x : ℕ) :
    5 < factor i j x := by
  fin_cases i <;> fin_cases j <;> simp [factor, coefficients]

private lemma factors_ordered (i : Fin 8) (x : ℕ) :
    factor i 0 x < factor i 1 x ∧ factor i 1 x < factor i 2 x := by
  fin_cases i <;> simp [factor, coefficients] <;> omega

private lemma local_identity (i : Fin 8) (j : Fin 3) (x : ℕ) :
    (number i x : ℤ) - signs i 0 * signs i 1 * signs i 2 =
      ((factor i j x : ℤ) - signs i j) * localQuotient i j x := by
  fin_cases i <;> fin_cases j <;>
    dsimp [number, factor, coefficients, signs, localQuotient, quotientData] <;>
    push_cast <;> ring

private lemma digits_identity (i : Fin 8) (j : Fin 3) (x : ℕ) :
    Nat.ofDigits (factor i j x) (digitList i j x) = number i x := by
  fin_cases i <;> fin_cases j
  · change Nat.ofDigits (30 * x + 91) [0, 0 * x + 2, 30 * x + 84, 5] =
      (30 * x + 91) * (60 * x + 181) * (90 * x + 271)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (60 * x + 181) [0, 15 * x + 45, 45 * x + 136] =
      (30 * x + 91) * (60 * x + 181) * (90 * x + 271)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (90 * x + 271) [0, 70 * x + 211, 20 * x + 60] =
      (30 * x + 91) * (60 * x + 181) * (90 * x + 271)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (330 * x + 779) [0, 0 * x + 60, 330 * x + 652, 65] =
      (330 * x + 779) * (1980 * x + 4669) * (3630 * x + 8557)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (1980 * x + 4669) [0, 1375 * x + 3240, 605 * x + 1427] =
      (330 * x + 779) * (1980 * x + 4669) * (3630 * x + 8557)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (3630 * x + 8557) [0, 180 * x + 426, 180 * x + 425] =
      (330 * x + 779) * (1980 * x + 4669) * (3630 * x + 8557)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (330 * x + 829) [0, 0 * x + 40, 330 * x + 755, 32] =
      (330 * x + 829) * (990 * x + 2483) * (3630 * x + 9109)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (990 * x + 2483) [0, 220 * x + 558, 220 * x + 558, 1] =
      (330 * x + 829) * (990 * x + 2483) * (3630 * x + 9109)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (3630 * x + 9109) [0, 3540 * x + 8882, 90 * x + 225] =
      (330 * x + 829) * (990 * x + 2483) * (3630 * x + 9109)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (120 * x + 299) [0, 0 * x + 36, 120 * x + 240, 23] =
      (120 * x + 299) * (360 * x + 893) * (960 * x + 2383)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (360 * x + 893) [0, 320 * x + 796, 320 * x + 797] =
      (120 * x + 299) * (360 * x + 893) * (960 * x + 2383)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (960 * x + 2383) [0, 45 * x + 111, 45 * x + 112] =
      (120 * x + 299) * (360 * x + 893) * (960 * x + 2383)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (70 * x + 143) [0, 0 * x + 24, 0 * x + 37, 14] =
      (70 * x + 143) * (140 * x + 289) * (490 * x + 1009)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (140 * x + 289) [0, 35 * x + 76, 105 * x + 210, 1] =
      (70 * x + 143) * (140 * x + 289) * (490 * x + 1009)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (490 * x + 1009) [0, 470 * x + 967, 20 * x + 40] =
      (70 * x + 143) * (140 * x + 289) * (490 * x + 1009)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (70 * x + 143) [0, 0 * x + 18, 0 * x + 33, 14] =
      (70 * x + 143) * (140 * x + 289) * (490 * x + 1007)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (140 * x + 289) [0, 35 * x + 79, 105 * x + 209, 1] =
      (70 * x + 143) * (140 * x + 289) * (490 * x + 1007)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (490 * x + 1007) [0, 20 * x + 40, 20 * x + 41] =
      (70 * x + 143) * (140 * x + 289) * (490 * x + 1007)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (10 * x + 23) [0, 0 * x + 6, 0 * x + 17, 10] =
      (10 * x + 23) * (20 * x + 47) * (50 * x + 121)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (20 * x + 47) [0, 5 * x + 10, 5 * x + 12, 1] =
      (10 * x + 23) * (20 * x + 47) * (50 * x + 121)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (50 * x + 121) [0, 46 * x + 113, 4 * x + 8] =
      (10 * x + 23) * (20 * x + 47) * (50 * x + 121)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (70 * x + 193) [0, 0 * x + 6, 0 * x + 19, 14] =
      (70 * x + 193) * (140 * x + 387) * (490 * x + 1357)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (140 * x + 387) [0, 105 * x + 289, 105 * x + 289, 1] =
      (70 * x + 193) * (140 * x + 387) * (490 * x + 1357)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (490 * x + 1357) [0, 20 * x + 56, 20 * x + 55] =
      (70 * x + 193) * (140 * x + 387) * (490 * x + 1357)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring

private lemma digits_bounds (i : Fin 8) (j : Fin 3) (x : ℕ) :
    (∀ d ∈ digitList i j x, d < factor i j x) ∧
      (∀ h : digitList i j x ≠ [],
        (digitList i j x).getLast h ≠ 0) := by
  fin_cases i <;> fin_cases j
  · change (∀ d ∈ ([0, 0 * x + 2, 30 * x + 84, 5] : List ℕ), d < 30 * x + 91) ∧
      (∀ h : ([0, 0 * x + 2, 30 * x + 84, 5] : List ℕ) ≠ [],
        ([0, 0 * x + 2, 30 * x + 84, 5] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 5 ≠ 0
      omega
  · change (∀ d ∈ ([0, 15 * x + 45, 45 * x + 136] : List ℕ), d < 60 * x + 181) ∧
      (∀ h : ([0, 15 * x + 45, 45 * x + 136] : List ℕ) ≠ [],
        ([0, 15 * x + 45, 45 * x + 136] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 45 * x + 136 ≠ 0
      omega
  · change (∀ d ∈ ([0, 70 * x + 211, 20 * x + 60] : List ℕ), d < 90 * x + 271) ∧
      (∀ h : ([0, 70 * x + 211, 20 * x + 60] : List ℕ) ≠ [],
        ([0, 70 * x + 211, 20 * x + 60] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 20 * x + 60 ≠ 0
      omega
  · change (∀ d ∈ ([0, 0 * x + 60, 330 * x + 652, 65] : List ℕ), d < 330 * x + 779) ∧
      (∀ h : ([0, 0 * x + 60, 330 * x + 652, 65] : List ℕ) ≠ [],
        ([0, 0 * x + 60, 330 * x + 652, 65] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 65 ≠ 0
      omega
  · change (∀ d ∈ ([0, 1375 * x + 3240, 605 * x + 1427] : List ℕ), d < 1980 * x + 4669) ∧
      (∀ h : ([0, 1375 * x + 3240, 605 * x + 1427] : List ℕ) ≠ [],
        ([0, 1375 * x + 3240, 605 * x + 1427] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 605 * x + 1427 ≠ 0
      omega
  · change (∀ d ∈ ([0, 180 * x + 426, 180 * x + 425] : List ℕ), d < 3630 * x + 8557) ∧
      (∀ h : ([0, 180 * x + 426, 180 * x + 425] : List ℕ) ≠ [],
        ([0, 180 * x + 426, 180 * x + 425] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 180 * x + 425 ≠ 0
      omega
  · change (∀ d ∈ ([0, 0 * x + 40, 330 * x + 755, 32] : List ℕ), d < 330 * x + 829) ∧
      (∀ h : ([0, 0 * x + 40, 330 * x + 755, 32] : List ℕ) ≠ [],
        ([0, 0 * x + 40, 330 * x + 755, 32] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 32 ≠ 0
      omega
  · change (∀ d ∈ ([0, 220 * x + 558, 220 * x + 558, 1] : List ℕ), d < 990 * x + 2483) ∧
      (∀ h : ([0, 220 * x + 558, 220 * x + 558, 1] : List ℕ) ≠ [],
        ([0, 220 * x + 558, 220 * x + 558, 1] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 1 ≠ 0
      omega
  · change (∀ d ∈ ([0, 3540 * x + 8882, 90 * x + 225] : List ℕ), d < 3630 * x + 9109) ∧
      (∀ h : ([0, 3540 * x + 8882, 90 * x + 225] : List ℕ) ≠ [],
        ([0, 3540 * x + 8882, 90 * x + 225] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 90 * x + 225 ≠ 0
      omega
  · change (∀ d ∈ ([0, 0 * x + 36, 120 * x + 240, 23] : List ℕ), d < 120 * x + 299) ∧
      (∀ h : ([0, 0 * x + 36, 120 * x + 240, 23] : List ℕ) ≠ [],
        ([0, 0 * x + 36, 120 * x + 240, 23] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 23 ≠ 0
      omega
  · change (∀ d ∈ ([0, 320 * x + 796, 320 * x + 797] : List ℕ), d < 360 * x + 893) ∧
      (∀ h : ([0, 320 * x + 796, 320 * x + 797] : List ℕ) ≠ [],
        ([0, 320 * x + 796, 320 * x + 797] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 320 * x + 797 ≠ 0
      omega
  · change (∀ d ∈ ([0, 45 * x + 111, 45 * x + 112] : List ℕ), d < 960 * x + 2383) ∧
      (∀ h : ([0, 45 * x + 111, 45 * x + 112] : List ℕ) ≠ [],
        ([0, 45 * x + 111, 45 * x + 112] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 45 * x + 112 ≠ 0
      omega
  · change (∀ d ∈ ([0, 0 * x + 24, 0 * x + 37, 14] : List ℕ), d < 70 * x + 143) ∧
      (∀ h : ([0, 0 * x + 24, 0 * x + 37, 14] : List ℕ) ≠ [],
        ([0, 0 * x + 24, 0 * x + 37, 14] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 14 ≠ 0
      omega
  · change (∀ d ∈ ([0, 35 * x + 76, 105 * x + 210, 1] : List ℕ), d < 140 * x + 289) ∧
      (∀ h : ([0, 35 * x + 76, 105 * x + 210, 1] : List ℕ) ≠ [],
        ([0, 35 * x + 76, 105 * x + 210, 1] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 1 ≠ 0
      omega
  · change (∀ d ∈ ([0, 470 * x + 967, 20 * x + 40] : List ℕ), d < 490 * x + 1009) ∧
      (∀ h : ([0, 470 * x + 967, 20 * x + 40] : List ℕ) ≠ [],
        ([0, 470 * x + 967, 20 * x + 40] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 20 * x + 40 ≠ 0
      omega
  · change (∀ d ∈ ([0, 0 * x + 18, 0 * x + 33, 14] : List ℕ), d < 70 * x + 143) ∧
      (∀ h : ([0, 0 * x + 18, 0 * x + 33, 14] : List ℕ) ≠ [],
        ([0, 0 * x + 18, 0 * x + 33, 14] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 14 ≠ 0
      omega
  · change (∀ d ∈ ([0, 35 * x + 79, 105 * x + 209, 1] : List ℕ), d < 140 * x + 289) ∧
      (∀ h : ([0, 35 * x + 79, 105 * x + 209, 1] : List ℕ) ≠ [],
        ([0, 35 * x + 79, 105 * x + 209, 1] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 1 ≠ 0
      omega
  · change (∀ d ∈ ([0, 20 * x + 40, 20 * x + 41] : List ℕ), d < 490 * x + 1007) ∧
      (∀ h : ([0, 20 * x + 40, 20 * x + 41] : List ℕ) ≠ [],
        ([0, 20 * x + 40, 20 * x + 41] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 20 * x + 41 ≠ 0
      omega
  · change (∀ d ∈ ([0, 0 * x + 6, 0 * x + 17, 10] : List ℕ), d < 10 * x + 23) ∧
      (∀ h : ([0, 0 * x + 6, 0 * x + 17, 10] : List ℕ) ≠ [],
        ([0, 0 * x + 6, 0 * x + 17, 10] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 10 ≠ 0
      omega
  · change (∀ d ∈ ([0, 5 * x + 10, 5 * x + 12, 1] : List ℕ), d < 20 * x + 47) ∧
      (∀ h : ([0, 5 * x + 10, 5 * x + 12, 1] : List ℕ) ≠ [],
        ([0, 5 * x + 10, 5 * x + 12, 1] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 1 ≠ 0
      omega
  · change (∀ d ∈ ([0, 46 * x + 113, 4 * x + 8] : List ℕ), d < 50 * x + 121) ∧
      (∀ h : ([0, 46 * x + 113, 4 * x + 8] : List ℕ) ≠ [],
        ([0, 46 * x + 113, 4 * x + 8] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 4 * x + 8 ≠ 0
      omega
  · change (∀ d ∈ ([0, 0 * x + 6, 0 * x + 19, 14] : List ℕ), d < 70 * x + 193) ∧
      (∀ h : ([0, 0 * x + 6, 0 * x + 19, 14] : List ℕ) ≠ [],
        ([0, 0 * x + 6, 0 * x + 19, 14] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 14 ≠ 0
      omega
  · change (∀ d ∈ ([0, 105 * x + 289, 105 * x + 289, 1] : List ℕ), d < 140 * x + 387) ∧
      (∀ h : ([0, 105 * x + 289, 105 * x + 289, 1] : List ℕ) ≠ [],
        ([0, 105 * x + 289, 105 * x + 289, 1] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 1 ≠ 0
      omega
  · change (∀ d ∈ ([0, 20 * x + 56, 20 * x + 55] : List ℕ), d < 490 * x + 1357) ∧
      (∀ h : ([0, 20 * x + 56, 20 * x + 55] : List ℕ) ≠ [],
        ([0, 20 * x + 56, 20 * x + 55] : List ℕ).getLast h ≠ 0)
    constructor
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
        and_true]
      omega
    · intro h
      change 20 * x + 55 ≠ 0
      omega

private lemma factors_odd (i : Fin 8) (j : Fin 3) (x : ℕ) : Odd (factor i j x) := by
  rw [Nat.odd_iff]
  fin_cases i <;> fin_cases j <;>
    norm_num [factor, coefficients, Nat.add_mod, Nat.mul_mod]

private lemma factor_jacobi (i : Fin 8) (j : Fin 3) (x : ℕ) :
    jacobiSym 5 (factor i j x) = signs i j := by
  change jacobiSym ((5 : ℕ) : ℤ) (factor i j x) = signs i j
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by decide) (factors_odd i j x),
    jacobiSym.mod_left]
  fin_cases i <;> fin_cases j <;>
    norm_num [factor, coefficients, signs, Int.add_emod, Int.mul_emod]

private lemma number_jacobi (i : Fin 8) (x : ℕ) :
    jacobiSym 5 (number i x) = signs i 0 * signs i 1 * signs i 2 := by
  have h0 := factor_bounds i 0 x
  have h1 := factor_bounds i 1 x
  have h2 := factor_bounds i 2 x
  rw [number, jacobiSym.mul_right' 5 (by positivity) (by omega),
    jacobiSym.mul_right' 5 (by omega) (by omega),
    factor_jacobi, factor_jacobi, factor_jacobi]

private lemma number_digits (i : Fin 8) (j : Fin 3) (x : ℕ) :
    Nat.digits (factor i j x) (number i x) = digitList i j x := by
  rw [← digits_identity i j x]
  exact Nat.digits_ofDigits _ (by have := factor_bounds i j x; omega) _
    (digits_bounds i j x).1 (digits_bounds i j x).2

private lemma primary_bound (i : Fin 8) (j : Fin 3) (x : ℕ) :
    |lucasDigitSum 5 (factor i j x) (number i x) - jacobiSym 5 (number i x)| ≤
      (factor i j x : ℤ) - jacobiSym 5 (factor i j x) := by
  simp only [lucasDigitSum, number_digits, factor_jacobi, number_jacobi]
  fin_cases i <;> fin_cases j <;>
    norm_num [digitList, digitData, signs, factor, coefficients, List.mapIdx_cons,
      List.mapIdx_nil]
  all_goals first | omega | (rw [abs_lt]; omega) | (rw [abs_le]; omega)

private lemma slopes_positive (i : Fin 8) (j : Fin 3) : 1 ≤ (coefficients i j).1 := by
  fin_cases i <;> fin_cases j <;> norm_num [coefficients]

private lemma forms_positive (i : Fin 8) : ∀ ab ∈ forms i, 1 ≤ ab.1 := by
  intro ab hab
  simp only [forms, List.mem_cons, List.not_mem_nil, or_false] at hab
  rcases hab with rfl | rfl | rfl
  · change (1 : ℤ) ≤ ((coefficients i 0).1 : ℤ)
    exact_mod_cast slopes_positive i 0
  · change (1 : ℤ) ≤ ((coefficients i 1).1 : ℤ)
    exact_mod_cast slopes_positive i 1
  · change (1 : ℤ) ≤ ((coefficients i 2).1 : ℤ)
    exact_mod_cast slopes_positive i 2

private lemma forms_eval (i : Fin 8) (x : ℕ) :
    ((forms i).map fun ab => ab.1 * (x : ℤ) + ab.2).prod = (number i x : ℤ) := by
  simp [forms, number, factor, Nat.cast_mul, Nat.cast_add, mul_assoc]

private lemma samples_gcd (i : Fin 8) :
    Nat.gcd (Nat.gcd (number i 0) (number i 1))
      (Nat.gcd (number i 2) (number i 3)) = 1 := by
  fin_cases i <;> norm_num [number, factor, coefficients]

private lemma forms_admissible (i : Fin 8) (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ ((forms i).map fun ab => ab.1 * x + ab.2).prod := by
  by_contra! h
  have hd (x : ℕ) : ℓ ∣ number i x := by
    have hx := h (x : ℤ)
    rw [forms_eval] at hx
    exact_mod_cast hx
  have hg := Nat.dvd_gcd (Nat.dvd_gcd (hd 0) (hd 1)) (Nat.dvd_gcd (hd 2) (hd 3))
  rw [samples_gcd] at hg
  exact hℓ.ne_one (Nat.dvd_one.mp hg)

private lemma primes_of_values (i : Fin 8) (x : ℕ)
    (hx : ∀ ab ∈ forms i, 0 < ab.1 * (x : ℤ) + ab.2 ∧
      (ab.1 * (x : ℤ) + ab.2).natAbs.Prime) :
    ∀ j : Fin 3, (factor i j x).Prime := by
  intro j
  have hj : j ∈ ([0, 1, 2] : List (Fin 3)) := by fin_cases j <;> decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · have h := (hx ((coefficients i 0).1, (coefficients i 0).2) (by simp [forms])).2
    simpa only [← Nat.cast_mul, ← Nat.cast_add, Int.natAbs_natCast, factor] using h
  · have h := (hx ((coefficients i 1).1, (coefficients i 1).2) (by simp [forms])).2
    simpa only [← Nat.cast_mul, ← Nat.cast_add, Int.natAbs_natCast, factor] using h
  · have h := (hx ((coefficients i 2).1, (coefficients i 2).2) (by simp [forms])).2
    simpa only [← Nat.cast_mul, ← Nat.cast_add, Int.natAbs_natCast, factor] using h

private lemma factor_strictMono (i : Fin 8) (j : Fin 3) : StrictMono (factor i j) := by
  intro x y hxy
  dsimp [factor]
  exact Nat.add_lt_add_right
    (mul_lt_mul_of_pos_left hxy (by have := slopes_positive i j; omega)) _

private lemma number_strictMono (i : Fin 8) : StrictMono (number i) := by
  intro x y hxy
  have h0 := factor_strictMono i 0 hxy
  have h1 := factor_strictMono i 1 hxy
  have h2 := factor_strictMono i 2 hxy
  have hx1 := factor_bounds i 1 x
  have hx2 := factor_bounds i 2 x
  dsimp [number]
  exact mul_lt_mul (mul_lt_mul h0 h1.le (by omega) (Nat.zero_le _)) h2.le
    (by omega) (Nat.zero_le _)

private lemma family_mem (i : Fin 8) (x : ℕ) (hp : ∀ j : Fin 3, (factor i j x).Prime) :
    IsPrimaryDCarmichael 5 (number i x) ∧
      (number i x).primeFactorsList.map (fun p => jacobiSym 5 p) = signature i := by
  have b0 := factor_bounds i 0 x
  have b1 := factor_bounds i 1 x
  have b2 := factor_bounds i 2 x
  have hord := factors_ordered i x
  have cp01 := (Nat.coprime_primes (hp 0) (hp 1)).mpr hord.1.ne
  have cp12 := (Nat.coprime_primes (hp 1) (hp 2)).mpr hord.2.ne
  have cp02 := (Nat.coprime_primes (hp 0) (hp 2)).mpr (lt_trans hord.1 hord.2).ne
  have cp (j : Fin 3) : IsCoprime (5 : ℤ) (factor i j x) :=
    ((Nat.coprime_primes (by decide : Nat.Prime 5) (hp j)).mpr
      (by have := factor_bounds i j x; omega)).isCoprime
  have hn1 : 1 < number i x := by
    apply lt_of_lt_of_le (by omega : 1 < factor i 0 x)
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < factor i 1 x)).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0 < factor i 2 x))
  have hj := number_jacobi i x
  have signs_bound (j : Fin 3) : -1 ≤ signs i j ∧ signs i j ≤ 1 := by
    fin_cases i <;> fin_cases j <;> norm_num [signs]
  have product_sign : -1 ≤ signs i 0 * signs i 1 * signs i 2 ∧
      signs i 0 * signs i 1 * signs i 2 ≤ 1 := by
    fin_cases i <;> norm_num [signs]
  have hd (j : Fin 3) : ((factor i j x : ℤ) - jacobiSym 5 (factor i j x)).toNat ∣
      ((number i x : ℤ) - jacobiSym 5 (number i x)).toNat := by
    rw [factor_jacobi, hj]
    have hpos : 0 ≤ (factor i j x : ℤ) - signs i j := by
      have := factor_bounds i j x
      have := signs_bound j
      omega
    have hnpos : 0 ≤ (number i x : ℤ) - signs i 0 * signs i 1 * signs i 2 := by
      omega
    have hdiv : ((factor i j x : ℤ) - signs i j) ∣
        (number i x : ℤ) - signs i 0 * signs i 1 * signs i 2 :=
      ⟨localQuotient i j x, local_identity i j x⟩
    have hcast : (((factor i j x : ℤ) - signs i j).toNat : ℤ) ∣
        (((number i x : ℤ) - signs i 0 * signs i 1 * signs i 2).toNat : ℤ) := by
      simpa only [Int.toNat_of_nonneg hpos, Int.toNat_of_nonneg hnpos] using hdiv
    exact_mod_cast hcast
  have hD : IsDCarmichael 5 (number i x) := by
    refine ⟨by norm_num, ((factors_odd i 0 x).mul (factors_odd i 1 x)).mul
      (factors_odd i 2 x), hn1, ?_, ?_, ?_⟩
    · simp [number, Nat.prime_mul_iff, (hp 0).ne_one, (hp 1).ne_one, (hp 2).ne_one]
    · simpa only [number, Nat.cast_mul] using ((cp 0).mul_right (cp 1)).mul_right (cp 2)
    · intro params _ hdisc hQ
      simp only [number, Nat.cast_mul, IsCoprime.mul_right_iff] at hQ ⊢
      apply (cp02.mul_left cp12).isCoprime.mul_dvd
      · apply cp01.isCoprime.mul_dvd
        · exact threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd (hp 0)
            (by omega) (cp 0) params hdisc hQ.1.1 (hd 0)
        · exact threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd (hp 1)
            (by omega) (cp 1) params hdisc hQ.1.2 (hd 1)
      · exact threeQR_isDCarmichael_iff.dvd_lucas_of_local_order_dvd (hp 2)
          (by omega) (cp 2) params hdisc hQ.2 (hd 2)
  have hfac : (number i x).primeFactorsList = [factor i 0 x, factor i 1 x, factor i 2 x] := by
    have hperm := Nat.primeFactorsList_unique (n := number i x)
      (l := [factor i 0 x, factor i 1 x, factor i 2 x])
      (by simp [number, mul_assoc]) (by
        intro p hpmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpmem
        rcases hpmem with rfl | rfl | rfl
        · exact hp 0
        · exact hp 1
        · exact hp 2)
    have hsort : List.Pairwise (· ≤ ·) [factor i 0 x, factor i 1 x, factor i 2 x] := by
      simp [List.pairwise_cons, hord.1.le, hord.2.le, (lt_trans hord.1 hord.2).le]
    exact (List.Perm.eq_of_pairwise' hsort (Nat.primeFactorsList_sorted _).pairwise hperm).symm
  refine ⟨⟨hD, ?_⟩, ?_⟩
  · intro p hpmem
    rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, hfac] at hpmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpmem
    rcases hpmem with rfl | rfl | rfl
    · exact primary_bound i 0 x
    · exact primary_bound i 1 x
    · exact primary_bound i 2 x
  · simp [hfac, signature, factor_jacobi]

private lemma signature_index (σ : List ℤ) (hσ : ∀ e ∈ σ, e = 1 ∨ e = -1)
    (hlen : σ.length = 3) : ∃ i : Fin 8, signature i = σ := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen
  have ha := hσ a (by simp)
  have hb := hσ b (by simp)
  have hc := hσ c (by simp)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩

/-! ## Results -/

/-- **Prime $k$-tuples give primary $5$-Carmichael numbers of every three-term signature.**
Suppose the prime $k$-tuples conjecture holds in the following form: for every finite list of
integer pairs $(a_1, b_1), \dots, (a_k, b_k)$ with all $a_i \ge 1$ such that for every prime
$\ell$ there is an integer $x$ with $\ell \nmid \prod_i (a_i x + b_i)$, there are infinitely many
natural numbers $x$ for which every $a_i x + b_i$ is a positive prime. Then for all signs
$\sigma_1, \sigma_2, \sigma_3 \in \{1, -1\}$ there are infinitely many primary $5$-Carmichael
numbers $n$ that have exactly three prime factors $p_1 \le p_2 \le p_3$ counted with multiplicity
and satisfy $\left(\frac{5}{p_i}\right) = \sigma_i$ for $i = 1, 2, 3$, where
$\left(\frac{5}{p}\right)$ is the Jacobi symbol.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 6 (`integers-2026-A102-thm-6`). -/
public theorem infinite_primary_fiveCarmichael_of_primeKTuples
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite)
    (σ : List ℤ) (hσ : ∀ e ∈ σ, e = 1 ∨ e = -1) (hlen : σ.length = 3) :
    {n : ℕ | IsPrimaryDCarmichael 5 n ∧
      n.primeFactorsList.map (fun p => jacobiSym 5 p) = σ}.Infinite
    := by
  obtain ⟨i, rfl⟩ := signature_index σ hσ hlen
  have hinf := hk (forms i) (forms_positive i) (forms_admissible i)
  have himage := Set.Infinite.image (number_strictMono i).injective.injOn hinf
  apply himage.mono
  rintro n ⟨x, hx, rfl⟩
  exact family_mem i x (primes_of_values i x hx)

end

end MetaMathlibExt
