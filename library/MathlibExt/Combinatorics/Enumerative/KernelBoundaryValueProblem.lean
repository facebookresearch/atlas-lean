/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.UpperLower.Basic

/-!
# Boundary-value problems for constant-coefficient recurrences

A constant-coefficient recurrence on $\mathbb N^d$ with a finite set of shifts
$E \subset \mathbb Z^d$ has a valley and a kernel polynomial, and a boundary-value problem
prescribes the values of an array on a boundary set $B$ and the recurrence on its complement $Z$.
The boundary, interior, known and unknown series are the generating functions of the kernel method
for such problems.

## Conventions

* Vectors of $\mathbb Z^d$ and $\mathbb N^d$ are functions `Fin d → ℤ` and `Fin d → ℕ`, compared
  coordinatewise, and an array is a function `(Fin d → ℕ) → ℂ`.
* A boundary set is a `B : Set (Fin d → ℕ)` closed downwards (Mathlib's `IsLowerSet`), with
  $d \ge 1$, as in `IsBoundaryValueSolution`; the other definitions accept any `B` and any $d$.
* An array is read as $0$ off $\mathbb N^d$ through `Function.extend` along the inclusion of
  $\mathbb N^d$ in $\mathbb Z^d$.

Related declarations: `LinearRecurrence`.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several
  Variables*][pemantle2024acsv] (not read; unverified)
-/

@[expose] public section

namespace MetaMathlibExt.KernelMethod

variable {d : ℕ}

/-- **The valley of a set of shifts.** Let $d \in \mathbb N$ and let $E \subset \mathbb Z^d$ be a
finite set of shifts. The valley of $E$ is the vector $p \in \mathbb Z^d$ with
$p_j = \min(\{0\} \cup \{s_j : s \in E\})$ for each $j$. The definition does not need $d \ge 1$.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§2.3, printed p. 49) (not read; unverified)][pemantle2024acsv]. -/
def valley (E : Finset (Fin d → ℤ)) : Fin d → ℤ :=
  fun j => (insert 0 (E.image fun s => s j)).min' (Finset.insert_nonempty _ _)

/-- **The kernel polynomial.** Let $d \in \mathbb N$, let $E \subset \mathbb Z^d$ be a finite set
of shifts with valley $p$, and let $(c_s)_{s \in E}$ be complex constants. Writing
$z^t = z_1^{t_1} \cdots z_d^{t_d}$ for $t \in \mathbb Z^d$, the kernel polynomial is

$$
Q(z) = z^{-p}\Bigl(1 - \sum_{s \in E} c_s z^s\Bigr) \in \mathbb C[z_1, \dots, z_d].
$$

The definition does not need $d \ge 1$.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§2.3, printed p. 49) (not read; unverified)][pemantle2024acsv]. -/
noncomputable def kernelPolynomial (E : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    MvPolynomial (Fin d) ℂ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (-valley E j).toNat) 1 -
    ∑ s ∈ E, MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun j => (s j - valley E j).toNat) (c s)

/-- **Solutions of a boundary-value problem.** Let $d \in \mathbb N$, let $E \subset \mathbb Z^d$
be a finite set of shifts with complex constants $(c_s)_{s \in E}$, let $B \subseteq \mathbb N^d$
with complement $Z = \mathbb N^d \setminus B$, and let $(b_r)_{r \in B}$ be complex boundary
values. An array $(a_r)_{r \in \mathbb N^d}$ of complex numbers, read as $a_t = 0$ for every
$t \in \mathbb Z^d \setminus \mathbb N^d$, is a solution of the boundary-value problem
$(E, c, B, b)$ when $a_r = b_r$ for all $r \in B$ and

$$
a_r = \sum_{s \in E} c_s a_{r - s} \qquad (r \in Z).
$$

Either of $B$ and $Z$ may be empty. The definition does not need $d \ge 1$ or $B$ to be closed
downwards. The extension of the boundary setup to zero valley is introduced here.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§2.3, (2.4), printed p. 48, for the recurrence, and (2.6), printed pp. 50–51, for the boundary
setup with nonzero valley) (not read; unverified)][pemantle2024acsv]. -/
def IsSolution (E : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (B : Set (Fin d → ℕ))
    (b a : (Fin d → ℕ) → ℂ) : Prop :=
  (∀ r ∈ B, a r = b r) ∧
    ∀ r ∉ B, a r = ∑ s ∈ E, c s *
      Function.extend (fun q : Fin d → ℕ => fun j => (q j : ℤ)) a 0 ((fun j => (r j : ℤ)) - s)

/-- **Solutions of the boundary-value problem with a boundary set.** Let $d \ge 1$, let
$E \subset \mathbb Z^d$ be a finite set of shifts with complex constants $(c_s)_{s \in E}$, let
$B \subseteq \mathbb N^d$ be a boundary set, that is, closed downwards: $r' \in B$ whenever
$r \in B$, $r' \in \mathbb N^d$ and $r' \le r$ coordinatewise, and let $(b_r)_{r \in B}$ be
complex boundary values. An array $(a_r)_{r \in \mathbb N^d}$ of complex numbers, read as $a_t = 0$
for every $t \in \mathbb Z^d \setminus \mathbb N^d$, is a solution of the boundary-value problem
$(E, c, B, b)$ when $a_r = b_r$ for all $r \in B$ and
$a_r = \sum_{s \in E} c_s a_{r - s}$ for all $r \in \mathbb N^d \setminus B$ (`IsSolution`).

The extension of the boundary setup to zero valley is introduced here.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§2.3, (2.4), printed p. 48, for the recurrence, and (2.6), printed pp. 50–51, for the boundary
setup with nonzero valley) (not read; unverified)][pemantle2024acsv]. -/
def IsBoundaryValueSolution (E : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (B : Set (Fin d → ℕ)) (b a : (Fin d → ℕ) → ℂ) : Prop :=
  1 ≤ d ∧ IsLowerSet B ∧ IsSolution E c B b a

/-- **The boundary series.** Let $d \in \mathbb N$, let $B \subseteq \mathbb N^d$ and let
$(b_r)_{r \in B}$ be complex boundary values. Writing $z^r = z_1^{r_1} \cdots z_d^{r_d}$, the
boundary series is

$$
F_B = \sum_{r \in B} b_r z^r \in \mathbb C[[z_1, \dots, z_d]].
$$

The definition does not need $d \ge 1$ or $B$ to be closed downwards.
The extension of the boundary setup to zero valley is introduced here.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§2.3, (2.6) and the definitions of $F_Z$, $F_B$, $K$ and $U$, printed pp. 50–51, for the boundary
setup with nonzero valley) (not read; unverified)][pemantle2024acsv]. -/
noncomputable def boundarySeries (B : Set (Fin d → ℕ)) (b : (Fin d → ℕ) → ℂ) :
    MvPowerSeries (Fin d) ℂ :=
  fun m => B.indicator b ⇑m

/-- **The interior series.** Let $d \in \mathbb N$, let $B \subseteq \mathbb N^d$ with complement
$Z = \mathbb N^d \setminus B$, and let $(a_r)_{r \in \mathbb N^d}$ be an array of complex numbers.
Writing $z^r = z_1^{r_1} \cdots z_d^{r_d}$, the interior series is

$$
F_Z = \sum_{r \in Z} a_r z^r \in \mathbb C[[z_1, \dots, z_d]].
$$

The definition does not need $d \ge 1$, $B$ to be closed downwards or the array to be a solution.
The extension of the boundary setup to zero valley is introduced here.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§2.3, (2.6) and the definitions of $F_Z$, $F_B$, $K$ and $U$, printed pp. 50–51, for the boundary
setup with nonzero valley) (not read; unverified)][pemantle2024acsv]. -/
noncomputable def interiorSeries (B : Set (Fin d → ℕ)) (a : (Fin d → ℕ) → ℂ) :
    MvPowerSeries (Fin d) ℂ :=
  fun m => Bᶜ.indicator a ⇑m

/-- **The known series.** Let $d \in \mathbb N$, let $E \subset \mathbb Z^d$ be a finite set of
shifts with valley $p$ and complex constants $(c_s)_{s \in E}$, let $B \subseteq \mathbb N^d$ with
complement $Z = \mathbb N^d \setminus B$, and let $(b_r)_{r \in B}$ be complex boundary values.
Writing $z^t = z_1^{t_1} \cdots z_d^{t_d}$ for $t \in \mathbb Z^d$, the known series is

$$
K(z) = \sum_{r \in Z} \sum_{\substack{s \in E \\ r - s \in B}} c_s b_{r - s} z^{r - p}.
$$

The definition does not need $d \ge 1$ or $B$ to be closed downwards.
The extension of the boundary setup to zero valley is introduced here.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§2.3, (2.6) and the definitions of $F_Z$, $F_B$, $K$ and $U$, printed pp. 50–51, for the boundary
setup with nonzero valley) (not read; unverified)][pemantle2024acsv]. -/
noncomputable def knownSeries (E : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (B : Set (Fin d → ℕ)) (b : (Fin d → ℕ) → ℂ) : MvPowerSeries (Fin d) ℂ :=
  fun m => ((fun q : Fin d → ℕ => fun j => (q j : ℤ)) '' Bᶜ).indicator
    (fun r => ∑ s ∈ E, c s *
      Function.extend (fun q : Fin d → ℕ => fun j => (q j : ℤ)) (B.indicator b) 0 (r - s))
    (fun j => (m j : ℤ) + valley E j)

/-- **The unknown series.** Let $d \in \mathbb N$, let $E \subset \mathbb Z^d$ be a finite set of
shifts with valley $p$ and complex constants $(c_s)_{s \in E}$, let $B \subseteq \mathbb N^d$
with complement $Z = \mathbb N^d \setminus B$, and let $(a_r)_{r \in \mathbb N^d}$ be an array of
complex numbers. Writing $z^t = z_1^{t_1} \cdots z_d^{t_d}$ for $t \in \mathbb Z^d$, the unknown
series is

$$
U(z) = \sum_{r \in \mathbb Z^d \setminus Z} \sum_{\substack{s \in E \\ r - s \in Z}} c_s a_{r - s}
z^{r - p}.
$$

The index $r$ runs over $B$ and over the lattice points with a negative coordinate. The definition
does not need $d \ge 1$, $B$ to be closed downwards or the array to be a solution.
The extension of the boundary setup to zero valley is introduced here.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§2.3, (2.6) and the definitions of $F_Z$, $F_B$, $K$ and $U$, printed pp. 50–51, for the boundary
setup with nonzero valley) (not read; unverified)][pemantle2024acsv]. -/
noncomputable def unknownSeries (E : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (B : Set (Fin d → ℕ)) (a : (Fin d → ℕ) → ℂ) : MvPowerSeries (Fin d) ℂ :=
  fun m => ((fun q : Fin d → ℕ => fun j => (q j : ℤ)) '' Bᶜ)ᶜ.indicator
    (fun r => ∑ s ∈ E, c s *
      Function.extend (fun q : Fin d → ℕ => fun j => (q j : ℤ)) (Bᶜ.indicator a) 0 (r - s))
    (fun j => (m j : ℤ) + valley E j)

end MetaMathlibExt.KernelMethod
