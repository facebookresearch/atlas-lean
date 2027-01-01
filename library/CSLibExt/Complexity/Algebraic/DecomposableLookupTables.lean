/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MultilinearExtension
public import CSLibExt.Complexity.Algebraic.ArithmeticCircuit
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Decomposable lookup tables

The field-valued multilinear extension of a table on `{0, 1} ^ m`, and `c`-decomposability into
`k` small subtables of a family of lookup tables and of a single lookup table with given cost
constants, as in the Lasso and Jolt lookup arguments.

Sources: S. Setty, J. Thaler and R. Wahby, "Unlocking the Lookup Singularity with Lasso",
EUROCRYPT (2024), IACR ePrint 2023/1216; A. Arun, S. Setty and J. Thaler, "Jolt: SNARKs for
Virtual Machines via Lookups", EUROCRYPT (2024), IACR ePrint 2023/1217.
-/

@[expose] public section

namespace Cslib.Complexity.DecomposableLookupTables

open Cslib.Complexity.Algebraic

/-- The field-valued multilinear extension obtained by linearly combining the Boolean
singleton indicators using the existing Boolean multilinear extension. -/
noncomputable def tableMultilinearExt {F : Type*} [Field F] {m : ℕ}
    (T : (Fin m → Bool) → F) (x : Fin m → F) : F :=
  ∑ a : Fin m → Bool, T a *
    MetaMathlibExt.Complexity.KeyTheorems.Algebrization.multilinearExt
      (fun b => decide (b = a)) x

/-- **Decomposability of lookup-table families into small subtables.** For fixed `c > 0` and `k`, a
family of tables `T m` of size `N = 2^(c*m)` is `c`-decomposable with `k` subtables when each `T m`
can be reconstructed from `k` tables of size `2^m = N^(1/c)` by a multilinear polynomial in `k`
variables of total degree at most `k`, using fixed chunk assignments for that size, and each
subtable's multilinear extension can be evaluated in `O(log N)` scalar operations.

Indices are `c` chunks of `m` bits. The runtime clause is interpreted for a
size family: constants `C` and `D` may depend on the field, `c`, `k` and the family,
but are independent of `m`, the subtable and the evaluation point. Circuit size
counts additions, subtractions and multiplications; constants and input access
are free, and circuit construction and bit operations are outside this model.
Circuits may depend on the size and subtable, but not on the evaluation point.
The additive constant includes `m = 0` (`N = 1`); `c = 0` is excluded.

Sources: S. Setty, J. Thaler and R. Wahby, "Unlocking the Lookup Singularity with
Lasso", EUROCRYPT (2024), IACR ePrint 2023/1216; A. Arun, S. Setty and J. Thaler,
"Jolt: SNARKs for Virtual Machines via Lookups", EUROCRYPT (2024), IACR ePrint
2023/1217. -/
def cDecomposable (F : Type*) [Field F] (c k : ℕ) :
    { P : (∀ m : ℕ, (Fin c → Fin m → Bool) → F) → Prop //
      ∀ T, P T ↔ 0 < c ∧
        ∃ (S : ∀ m : ℕ, Fin k → (Fin m → Bool) → F)
          (E : ∀ m : ℕ, Fin k → ArithmeticCircuit F (Fin m) Unit)
          (g : ℕ → MvPolynomial (Fin k) F)
          (chunk : ℕ → Fin k → Fin c) (C D : ℕ),
          (∀ (m : ℕ) (j : Fin k) (x : Fin m → F),
            (E m j).evaluate x () = tableMultilinearExt (S m j) x) ∧
          (∀ (m : ℕ) (j : Fin k), (E m j).size ≤ C * (c * m) + D) ∧
          (∀ (m : ℕ) (j : Fin k), (g m).degreeOf j ≤ 1) ∧
          (∀ m : ℕ, (g m).totalDegree ≤ k) ∧
          (∀ (m : ℕ) (r : Fin c → Fin m → Bool),
            T m r = MvPolynomial.eval (fun j => S m j (r (chunk m j))) (g m)) } :=
  ⟨_, fun _ => Iff.rfl⟩

/-- **Decomposable lookup tables.** Let $F$ be a field and let $c, k, C, D, m \in \mathbb{N}$
with $c \ge 1$. Let $\mathbf{T}$ be a table of size $N = 2^{cm}$ with entries in $F$, each index
written as $c$ chunks $r = (r_1, \dots, r_c)$ with $r_i \in \{0,1\}^m$, so that
$\log_2 N = cm$ and each chunk has $\log_2 N / c = m$ bits. Then $\mathbf{T}$ is
$c$-decomposable with $k$ subtables and cost constants $C$ and $D$ when there are tables
$T_1, \dots, T_k$ indexed by $\{0,1\}^m$, so each of size $2^m = N^{1/c}$, chunk assignments
$i_1, \dots, i_k \in \{1, \dots, c\}$ and a polynomial $g \in F[y_1, \dots, y_k]$ of degree at
most $1$ in each variable and of total degree at most $k$ such that

$$\mathbf{T}[r] = g\bigl(T_1[r_{i_1}], \dots, T_k[r_{i_k}]\bigr)$$

for every index $r$, and, for each $j$, some arithmetic circuit over $F$ with inputs
$x_1, \dots, x_m$, one output and at most $C \log_2 N + D = Ccm + D$ gates evaluates at every
$x \in F^m$ to the multilinear extension
$\widetilde{T_j}(x) = \sum_{a \in \{0,1\}^m} T_j[a] \prod_{i=1}^{m} \ell_{a_i}(x_i)$, where
$\ell_1(t) = t$ and $\ell_0(t) = 1 - t$.

The requirement that each subtable's multilinear extension be evaluable in $O(\log N)$ time is
read for one table as this circuit bound, with the constants $C$ and $D$ given in advance as
parameters of the definition (this definition's convention). Circuit size counts additions,
subtractions and multiplications; constants and input access are free, and a circuit may depend
on its subtable but not on the evaluation point. Requiring one pair $C, D$ for every $m$ gives
$c$-decomposability of a family of tables $(\mathbf{T}_m)_{m \in \mathbb{N}}$ (derived here).
For $m = 0$ ($N = 1$) the bound is $D$; for $k = 0$, $g$ is a constant, so $\mathbf{T}$ is
constant; $c = 0$ is excluded.

Sources: [S. Setty, J. Thaler and R. Wahby, *Unlocking the Lookup Singularity with Lasso*,
EUROCRYPT 2024, LNCS 14656 (not read; unverified)][setty2024lasso], and its version
IACR ePrint 2023/1216 (not read; unverified); A. Arun, S. Setty and J. Thaler,
*Jolt: SNARKs for Virtual Machines via Lookups*, EUROCRYPT 2024, and its version
IACR ePrint 2023/1217 (not read; unverified). -/
def IsDecomposableTable (F : Type*) [Field F] (c k C D : ℕ) {m : ℕ}
    (T : (Fin c → Fin m → Bool) → F) : Prop :=
  0 < c ∧
    ∃ (S : Fin k → (Fin m → Bool) → F) (E : Fin k → ArithmeticCircuit F (Fin m) Unit)
      (g : MvPolynomial (Fin k) F) (chunk : Fin k → Fin c),
      (∀ (j : Fin k) (x : Fin m → F), (E j).evaluate x () = tableMultilinearExt (S j) x) ∧
      (∀ j : Fin k, (E j).size ≤ C * (c * m) + D) ∧
      (∀ j : Fin k, g.degreeOf j ≤ 1) ∧
      g.totalDegree ≤ k ∧
      ∀ r : Fin c → Fin m → Bool, T r = MvPolynomial.eval (fun j => S j (r (chunk j))) g

end Cslib.Complexity.DecomposableLookupTables

end
