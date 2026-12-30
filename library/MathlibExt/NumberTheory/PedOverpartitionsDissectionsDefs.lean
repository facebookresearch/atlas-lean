/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct

/-!
# `[j, k]`-overpartitions with even parts distinct: definitions and first values

The generating series and partition functions `ped_{9,9}` and `ped_{9,18}` of Harishkumar T,
Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with Even Parts Distinct*,
INTEGERS 25 (2025), Article A69, with their generating function identities and values at `0`,
and Chan's matrix with the cubic coefficient vectors built from it. Here `f_k = qEulerProduct k`,
written `𝔣 k`, and the quotients are taken in `ℤ⟦X⟧`, whose denominators have constant
coefficient `1`. The five congruences of Theorem 7 are proved in
`MathlibExt.NumberTheory.PedNineEighteenCongruences`. The remaining congruence targets are
stated in `WantedExt.NumberTheory.PedOverpartitionsDissectionsWanted`.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section


local notation "𝔣" => qEulerProduct

/-- **The generating series for $\mathrm{ped}_{9,9}$.** For $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, an integer power series in $q$ with constant coefficient $1$.
This is the integer power series
$$\frac{f_4 f_{18}}{f_1 f_9},$$
where the inverse of $f_1 f_9$ is taken in the ring of integer power series. For a natural number
$n$, its coefficient of $q^n$ is denoted $\mathrm{ped}_{9,9}(n)$.

By the source's equation (2), this is the generating function of the $[9, 9]$-overpartitions with
even parts distinct: partitions whose even parts are distinct, in which the first occurrence of
each part divisible by $9$ may be overlined.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, equations (2) and (22). -/
noncomputable def pedNineNineSeries : ℤ⟦X⟧ :=
  𝔣 4 * 𝔣 18 * invOfUnit (𝔣 1 * 𝔣 9) 1

/-- **The partition function $\mathrm{ped}_{9,9}$.** For $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, an integer power series in $q$ with constant coefficient $1$.
For a natural number $n$, $\mathrm{ped}_{9,9}(n)$ is the integer coefficient of $q^n$ in the power
series $f_4 f_{18} / (f_1 f_9)$.

By the source's equation (2), $\mathrm{ped}_{9,9}(n)$ is the number of $[9, 9]$-overpartitions of
$n$ with even parts distinct.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, equations (2) and (22). -/
noncomputable def pedNineNine (n : ℕ) : ℤ :=
  coeff n pedNineNineSeries

/-- **The generating series for $\mathrm{ped}_{9,18}$.** For $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, an integer power series in $q$ with constant coefficient $1$.
This is the integer power series
$$\frac{f_4 f_{18}^2}{f_1 f_9 f_{36}},$$
where the inverse of $f_1 f_9 f_{36}$ is taken in the ring of integer power series. For a
natural number $n$, its coefficient of $q^n$ is denoted $\mathrm{ped}_{9,18}(n)$.

By the source's equation (2), this is the generating function of the $[9, 18]$-overpartitions with
even parts distinct: partitions whose even parts are distinct, in which the first occurrence of
each part congruent to $9$ modulo $18$ may be overlined.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, equations (2) and (77). -/
noncomputable def pedNineEighteenSeries : ℤ⟦X⟧ :=
  𝔣 4 * 𝔣 18 ^ 2 * invOfUnit (𝔣 1 * 𝔣 9 * 𝔣 36) 1

/-- **The partition function $\mathrm{ped}_{9,18}$.** For $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, an integer power series in $q$ with constant coefficient $1$.
For a natural number $n$, $\mathrm{ped}_{9,18}(n)$ is the integer coefficient of $q^n$ in the power
series $f_4 f_{18}^2 / (f_1 f_9 f_{36})$.

By the source's equation (2), $\mathrm{ped}_{9,18}(n)$ is the number of $[9, 18]$-overpartitions of
$n$ with even parts distinct.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, equations (2) and (77). -/
noncomputable def pedNineEighteen (n : ℕ) : ℤ :=
  coeff n pedNineEighteenSeries

/-- **Generating function identity for $\mathrm{ped}_{9,9}$.** For $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, an integer power series in $q$, and let
$\mathrm{ped}_{9,9}(n)$ be the coefficient of $q^n$ in $f_4 f_{18} / (f_1 f_9)$. Then, as integer
power series in $q$,
$$f_1 f_9 \sum_{n \ge 0} \mathrm{ped}_{9,9}(n) q^n = f_4 f_{18}.$$

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, equation (22). -/
theorem pedNineNine_generatingFunction :
    𝔣 1 * 𝔣 9 * PowerSeries.mk pedNineNine = 𝔣 4 * 𝔣 18 := by
  have hmk : PowerSeries.mk pedNineNine = pedNineNineSeries := by
    ext n
    simp [pedNineNine]
  have hc : constantCoeff (𝔣 1 * 𝔣 9) = ((1 : ℤˣ) : ℤ) := by
    simp [constantCoeff_qEulerProduct (le_refl 1),
      constantCoeff_qEulerProduct (by norm_num : 1 ≤ 9)]
  rw [hmk, pedNineNineSeries, mul_left_comm, mul_invOfUnit _ _ hc, mul_one]

/-- **Product identity for the [9, 18]-overpartition generating function.** Let
$\mathrm{ped}_{9,18}(n)$ be the number of $[9, 18]$-overpartitions of $n$ with even parts
distinct, and let $f_k = \prod_{m \ge 1} (1 - q^{km})$. Then, as integer power series in $q$,
$f_1 f_9 f_{36} \sum_{n \ge 0} \mathrm{ped}_{9,18}(n) q^n = f_4 f_{18}^2$.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, equation (77). -/
theorem pedNineEighteen_generatingFunction :
    𝔣 1 * 𝔣 9 * 𝔣 36 * PowerSeries.mk pedNineEighteen = 𝔣 4 * 𝔣 18 ^ 2 := by
  have hmk : PowerSeries.mk pedNineEighteen = pedNineEighteenSeries := by
    ext n
    simp [pedNineEighteen]
  have hc : constantCoeff (𝔣 1 * 𝔣 9 * 𝔣 36) = ((1 : ℤˣ) : ℤ) := by
    simp [constantCoeff_qEulerProduct (le_refl 1),
      constantCoeff_qEulerProduct (by norm_num : 1 ≤ 9),
      constantCoeff_qEulerProduct (by norm_num : 1 ≤ 36)]
  rw [hmk, pedNineEighteenSeries, mul_left_comm, mul_invOfUnit _ _ hc, mul_one]

/-- **Values of $\mathrm{ped}_{9,9}$ and $\mathrm{ped}_{9,18}$ at $0$.** For $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, an integer power series in $q$, and let
$\mathrm{ped}_{9,9}(n)$ and $\mathrm{ped}_{9,18}(n)$ be the coefficients of $q^n$ in
$f_4 f_{18} / (f_1 f_9)$ and in $f_4 f_{18}^2 / (f_1 f_9 f_{36})$. Then
$\mathrm{ped}_{9,9}(0) = \mathrm{ped}_{9,18}(0) = 1$.

Both values count the empty overpartition.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, equations (22) and (77). -/
theorem pedNineNine_zero_and_pedNineEighteen_zero :
    pedNineNine 0 = 1 ∧ pedNineEighteen 0 = 1 := by
  have h1 := congrArg (coeff 0) pedNineNine_generatingFunction
  have h2 := congrArg (coeff 0) pedNineEighteen_generatingFunction
  simp only [coeff_zero_eq_constantCoeff, map_mul, map_pow,
    constantCoeff_qEulerProduct (le_refl 1), constantCoeff_qEulerProduct (by norm_num : 1 ≤ 4),
    constantCoeff_qEulerProduct (by norm_num : 1 ≤ 9),
    constantCoeff_qEulerProduct (by norm_num : 1 ≤ 18),
    constantCoeff_qEulerProduct (by norm_num : 1 ≤ 36), one_pow, one_mul] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- **Chan's matrix.** Chan's matrix $(m_{i,j})_{i,j \ge 1}$ is the integer matrix with first
column $m_{1,1} = 3$, $m_{2,1} = 2$, $m_{3,1} = 1$ and $m_{i,1} = 0$ for $i \ge 4$, and with
$m_{i,j} = 9 m_{i-1,j-1} + 3 m_{i-2,j-1} + m_{i-3,j-1}$ for $i \ge 1$ and $j \ge 2$, where
entries with row index $\le 0$ are taken to be $0$.

The formalization indexes the matrix by all natural numbers, with row $0$ and column $0$ equal
to $0$.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Section 2 (from H. C. Chan, Int. J. Number
Theory 6 (2010), (11)-(19)). -/
def chanCubicMatrix : ℕ → ℕ → ℤ
  | _, 0 => 0
  | i, 1 => if i = 1 then 3 else if i = 2 then 2 else if i = 3 then 1 else 0
  | i, j + 2 =>
      9 * chanCubicMatrix (i - 1) (j + 1) + 3 * chanCubicMatrix (i - 2) (j + 1) +
        chanCubicMatrix (i - 3) (j + 1)

/-- **First six rows of Chan's matrix.** The upper left $6 \times 6$ block of Chan's matrix
$(m_{i,j})_{i,j \ge 1}$ is lower triangular, and its rows up to the diagonal are $(3)$,
$(2, 27)$, $(1, 27, 243)$, $(0, 18, 324, 2187)$, $(0, 5, 270, 3645, 19683)$ and
$(0, 1, 126, 3645, 39366, 177147)$: for $1 \le j \le i \le 6$, $m_{i,j}$ is the $j$th entry of
the $i$th listed row, and $m_{i,j} = 0$ for $1 \le i < j \le 6$.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Section 2. -/
theorem chanCubicMatrix_first_rows :
    (List.range 6).map (fun i => (List.range 6).map fun j => chanCubicMatrix (i + 1) (j + 1)) =
      [[3, 0, 0, 0, 0, 0], [2, 27, 0, 0, 0, 0], [1, 27, 243, 0, 0, 0],
        [0, 18, 324, 2187, 0, 0], [0, 5, 270, 3645, 19683, 0],
        [0, 1, 126, 3645, 39366, 177147]] := by
  decide

/-- **Coefficient vectors from Chan's matrix.** Let $(m_{i,j})_{i,j \ge 1}$ be Chan's matrix, and
for $i, j \ge 1$ let $a_{i,j} = m_{4i-3,i+j-1}$ and $b_{i,j} = m_{4i-1,i+j-1}$ be the entries of
the infinite matrices $A$ and $B$. The coefficient vectors
$X_\alpha = (x_{\alpha,1}, x_{\alpha,2}, \dots)$ of integers, for $\alpha \ge 0$, are defined by
$X_0 = (1, 0, 0, \dots)$ and, for $j \ge 1$, $x_{\alpha+1,j} = \sum_{i=1}^{3^\alpha} x_{\alpha,i}
a_{i,j}$ if $\alpha$ is even and $x_{\alpha+1,j} = \sum_{i=1}^{3^\alpha} x_{\alpha,i} b_{i,j}$ if
$\alpha$ is odd.

Since Chan's matrix is lower triangular, row $i$ of $A$ or $B$ vanishes beyond column $3i$, so by
induction $x_{\alpha,i} = 0$ for $i > 3^\alpha$; hence $X_{\alpha+1} = X_\alpha A$ for even
$\alpha$ and $X_{\alpha+1} = X_\alpha B$ for odd $\alpha$.

The formalization indexes the vectors from $0$: its value at $(\alpha, i)$ is $x_{\alpha,i+1}$.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Section 2, equations (3)-(4), and
Theorem 8. -/
def cubicCoeffVector : ℕ → ℕ → ℤ
  | 0, i => if i = 0 then 1 else 0
  | α + 1, j => ∑ i ∈ Finset.range (3 ^ α), cubicCoeffVector α i *
      (if Even α then chanCubicMatrix (4 * i + 1) (i + j + 1)
        else chanCubicMatrix (4 * i + 3) (i + j + 1))

/-- **Initial values of the cubic coefficient vectors.** The coefficient vectors
$X_\alpha = (x_{\alpha,1}, x_{\alpha,2}, \dots)$ built from Chan's matrix satisfy
$(x_{1,1}, \dots, x_{1,5}) = (3, 0, 0, 0, 0)$ and
$(x_{2,1}, \dots, x_{2,5}) = (3, 81, 729, 0, 0)$.

Source: Harishkumar T, Shruthi Menezes, and M. S. Mahadeva Naika, *On [j, k]-Overpartitions with
Even Parts Distinct*, INTEGERS 25 (2025), Article A69, Theorem 8. -/
theorem cubicCoeffVector_one_two :
    (List.range 5).map (cubicCoeffVector 1) = [3, 0, 0, 0, 0] ∧
      (List.range 5).map (cubicCoeffVector 2) = [3, 81, 729, 0, 0] := by
  decide

end

end MetaMathlibExt
