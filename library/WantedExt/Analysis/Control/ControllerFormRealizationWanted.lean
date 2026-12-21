/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.ControlTheory.Realization.TransferMatrixFractions
public import MathlibExt.LinearAlgebra.LinearRecurrence.CompanionDynamics

/-!
# Wanted: controller-form realization of a proper rational transfer matrix

Two wanted theorems over `ℝ` or `ℂ` (modelled by `RCLike`), the transfer identities of the
controller form:

* `ControlTheory.ControllerForm.block_realization`: for `G = D + N / d`, with a monic common
  denominator `d` of degree `r ≥ 1` and a polynomial matrix `N` whose entries have degree less
  than `r`, the block controller form `(A, B, C, D)` has rational transfer matrix
  (`ControlTheory.RatMatrix.rationalTransferMatrix`) equal to `G`, and its resolvent formula at a
  complex point `s` with `d(s) ≠ 0` gives the values of `G`. The state matrix is the companion
  matrix of `d` (`MetaMathlibExt.LinearRecurrence.companionMatrix`) Kronecker-multiplied with the
  identity, and `C` lists the coefficient matrices of `N`.
* `ControlTheory.ControllerForm.siso_realization`: the scalar case `π / q`, with the companion
  matrix of `q`, for `n ≥ 1`.

Only these two transfer identities are wanted. The other clauses of the page are proved in
`MathlibExt/Analysis/Control/ControllerFormBlock.lean`: the characteristic polynomial `d ^ m`
(`ControlTheory.ControllerForm.charpoly_eq_pow`), the invertibility of `sI - A`
(`ControlTheory.ControllerForm.isUnit_scalar_sub_iff`), controllability
(`ControlTheory.ControllerForm.exists_tvTraj_eq`), the degree-zero cases
(`ControlTheory.ControllerForm.realization_of_natDegree_eq_zero`,
`ControlTheory.ControllerForm.siso_realization_of_natDegree_eq_zero`), the degree of the remainder
in the scalar case (`ControlTheory.ControllerForm.degree_sub_C_coeff_mul_lt`), and the page's
example showing that the realization need not be observable or minimal: with one input, one
state and numerator zero, distinct initial states give the same outputs, and the realization
without states has the same transfer matrix
(`ControlTheory.ControllerForm.not_observable_not_minimal_of_numerator_zero`).

Values at a complex point `s` apply the canonical embedding `RCLike.map K ℂ` to matrix entries
and to polynomial coefficients; a polynomial `f` is then evaluated as
`f.sum fun i x => RCLike.map K ℂ x * s ^ i`.

## References

* [S. S. Kia, *Linear Systems I*, Lecture 4 (slides 5–10)][kia2018linear]
* [T. Başar, S. Meyn and W. R. Perkins, *Lecture Notes on Control System Theory and Design*
  (arXiv version 2: §1.6, p. 13)][basar2024lecture]
* [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
  (author's PDF of the 2nd edition: Definition 5.1.5, p. 184; (6.24) and Lemma 6.6.4, p. 292;
  Proposition 6.7.1, p. 298; Remark 6.7.4, p. 299)][sontag1998mathematical]
-/

open Matrix
open scoped Polynomial Kronecker

namespace ControlTheory.ControllerForm

/-- **Controller-form realization of a proper rational transfer matrix.** Let $\mathbb{K}$ be
$\mathbb{R}$ or $\mathbb{C}$, and let $p$, $m$ and $r$ be natural numbers with $r \ge 1$. Let $D$
be a $p \times m$ matrix over $\mathbb{K}$. Let $d$ be a monic polynomial over $\mathbb{K}$ of
degree $r$, written $d(s) = s^r + d_{r-1} s^{r-1} + \dots + d_1 s + d_0$. Let $N$ be a
$p \times m$ matrix of polynomials over $\mathbb{K}$, each of degree less than $r$ (zero entries
allowed), written $N(s) = N_0 + N_1 s + \dots + N_{r-1} s^{r-1}$ with
$N_0, \dots, N_{r-1} \in \mathbb{K}^{p \times m}$. Let $G$ be the $p \times m$ matrix of rational
functions over $\mathbb{K}$ with entries $G_{kl} = D_{kl} + N_{kl}/d$.

Index the $rm$ state coordinates by the pairs $(j, a)$ with $0 \le j < r$ and $0 \le a < m$, in
$r$ consecutive blocks of $m$ coordinates, and write $I_m$ for the $m \times m$ identity matrix.
Let $A$ be the $rm \times rm$ matrix whose $(j, j')$ block is $I_m$ if $j < r - 1$ and
$j' = j + 1$, is $-d_{j'} I_m$ if $j = r - 1$, and is zero otherwise. Let $B$ be the
$rm \times m$ matrix whose last block is $I_m$ and whose other blocks are zero, and let
$C = [N_0 \; N_1 \; \cdots \; N_{r-1}]$, a $p \times rm$ matrix. Write $I$ for the
$rm \times rm$ identity matrix, $\operatorname{adj}$ for the adjugate matrix, and
$C(sI - A)^{-1}B + D$ for the $p \times m$ matrix of rational functions in the indeterminate $s$
whose $(k, l)$ entry is
$\bigl((C \operatorname{adj}(sI - A) B)_{kl} + D_{kl} \det(sI - A)\bigr) / \det(sI - A)$. Let
$\varphi$ be the embedding of $\mathbb{K}$ into $\mathbb{C}$ given by
$\varphi(\xi) = \operatorname{Re} \xi + \operatorname{Im} \xi \cdot \mathrm{i}$, where
$\operatorname{Re}$ and $\operatorname{Im}$ are the real and imaginary parts and $\mathrm{i}$ is
the imaginary unit (the inclusion if $\mathbb{K} = \mathbb{R}$, the identity if
$\mathbb{K} = \mathbb{C}$). For a matrix $M$ over $\mathbb{K}$ write $M^\varphi$ for the complex
matrix with entries $\varphi(M_{kl})$, and for a polynomial $f = \sum_k f_k s^k$ over
$\mathbb{K}$ and a complex number $s$ write $f^\varphi(s) = \sum_k \varphi(f_k) s^k$.

Then $C(sI - A)^{-1}B + D = G$, and for every $s \in \mathbb{C}$ with $d^\varphi(s) \ne 0$ the
complex matrix $C^\varphi (sI - A^\varphi)^{-1} B^\varphi + D^\varphi$, with
$(sI - A^\varphi)^{-1}$ the inverse matrix, has $(k, l)$ entry
$\varphi(D_{kl}) + N_{kl}^\varphi(s) / d^\varphi(s)$.

Sources:
- [S. S. Kia, *Linear Systems I*, Lecture 4 (slides 5–10)][kia2018linear], for this realization
  with the blocks of $A$, $B$ and $C$ in the reverse order: slide 5 writes $G - D$ over its
  monic least common denominator, and the proof on slides 7–10 uses only that the coefficients
  of $d$ are those in $A$.
- [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
  (author's PDF of the 2nd edition: (6.24) and Lemma 6.6.4, p. 292; Proposition 6.7.1, p. 298;
  Remark 6.7.4, p. 299)][sontag1998mathematical], where (6.24) is a block state matrix of this
  form, in a realization of a Markov sequence with other input and output matrices. This source
  does not prove the identities above. -/
public theorem_wanted block_realization {K : Type*} [RCLike K] {p m r : ℕ} (hr : 1 ≤ r)
    (D : Matrix (Fin p) (Fin m) K) (d : K[X]) (hd : d.Monic) (hdr : d.natDegree = r)
    (N : Matrix (Fin p) (Fin m) K[X]) (hN : ∀ a b, (N a b).degree < r)
    (G : Matrix (Fin p) (Fin m) (RatFunc K))
    (hG : ∀ a b, G a b = algebraMap K (RatFunc K) (D a b) +
      algebraMap K[X] (RatFunc K) (N a b) / algebraMap K[X] (RatFunc K) d) :
    let A : Matrix (Fin r × Fin m) (Fin r × Fin m) K :=
      MetaMathlibExt.LinearRecurrence.companionMatrix ⟨r, fun i => -d.coeff i⟩ ⊗ₖ 1
    let B : Matrix (Fin r × Fin m) (Fin m) K :=
      Matrix.of fun i b => if (i.1 : ℕ) + 1 = r ∧ i.2 = b then 1 else 0
    let C : Matrix (Fin p) (Fin r × Fin m) K := Matrix.of fun c j => (N c j.2).coeff j.1
    let φ : K → ℂ := RCLike.map K ℂ
    let ev : K[X] → ℂ → ℂ := fun f s => f.sum fun i x => φ x * s ^ i
    ControlTheory.RatMatrix.rationalTransferMatrix A B C D = G ∧
      ∀ s : ℂ, ev d s ≠ 0 →
        C.map φ * (scalar (Fin r × Fin m) s - A.map φ)⁻¹ * B.map φ + D.map φ =
          Matrix.of fun a b => φ (D a b) + ev (N a b) s / ev d s

/-- **Controller form of a scalar proper rational function.** Let $\mathbb{K}$ be $\mathbb{R}$
or $\mathbb{C}$ and let $n \ge 1$ be a natural number. Let $q$ be a monic polynomial over
$\mathbb{K}$ of degree $n$, written $q(s) = s^n + q_{n-1} s^{n-1} + \dots + q_1 s + q_0$, and let
$\pi$ be a polynomial over $\mathbb{K}$ of degree at most $n$ (the zero polynomial allowed). Let
$\delta$ be the coefficient of $s^n$ in $\pi$, let $\rho = \pi - \delta q$, and let
$\rho_0, \dots, \rho_{n-1}$ be the coefficients of $1, s, \dots, s^{n-1}$ in $\rho$.

Number rows and columns from $0$ to $n - 1$. Let $A$ be the companion matrix of $q$: the
$n \times n$ matrix with $(j, j + 1)$ entry $1$ for $j < n - 1$, last row
$(-q_0, \dots, -q_{n-1})$, and all other entries $0$. Let $b$ be the $n \times 1$ column with
last entry $1$ and all other entries $0$, and let $c = (\rho_0, \dots, \rho_{n-1})$, a
$1 \times n$ row. Write $I$ for the $n \times n$ identity matrix, $\operatorname{adj}$ for the
adjugate matrix, and $c(sI - A)^{-1}b + \delta$ for the $1 \times 1$ matrix whose entry is the
rational function
$\bigl(c \operatorname{adj}(sI - A) b + \delta \det(sI - A)\bigr) / \det(sI - A)$ in the
indeterminate $s$. Let $\varphi$ be the embedding of $\mathbb{K}$ into $\mathbb{C}$ given by
$\varphi(\xi) = \operatorname{Re} \xi + \operatorname{Im} \xi \cdot \mathrm{i}$, where
$\operatorname{Re}$ and $\operatorname{Im}$ are the real and imaginary parts and $\mathrm{i}$ is
the imaginary unit (the inclusion if $\mathbb{K} = \mathbb{R}$, the identity if
$\mathbb{K} = \mathbb{C}$). For a matrix $M$ over $\mathbb{K}$ write $M^\varphi$ for the complex
matrix with entries $\varphi(M_{kl})$, and for a polynomial $f = \sum_k f_k s^k$ over
$\mathbb{K}$ and a complex number $s$ write $f^\varphi(s) = \sum_k \varphi(f_k) s^k$.

Then $c(sI - A)^{-1}b + \delta$ is the $1 \times 1$ matrix with entry $\pi / q$, and for every
$s \in \mathbb{C}$ with $q^\varphi(s) \ne 0$ the $1 \times 1$ complex matrix
$c^\varphi (sI - A^\varphi)^{-1} b^\varphi + \varphi(\delta)$, with $(sI - A^\varphi)^{-1}$ the
inverse matrix, has entry $\pi^\varphi(s) / q^\varphi(s)$.

Sources:
- [T. Başar, S. Meyn and W. R. Perkins, *Lecture Notes on Control System Theory and Design*
  (arXiv version 2: §1.6, p. 13)][basar2024lecture], for the coordinate order of this realization
  of $\rho / q$ only: where the entries of $A$, $b$ and $c$ sit. The matrix printed there shows the
  last-row entries for $q_3$ and $q_{n-1}$ without a minus sign, an apparent misprint; the signs
  follow Kia, below.
- [S. S. Kia, *Linear Systems I*, Lecture 4 (slides 5–10)][kia2018linear], for one input and one
  output, with the coordinates in the reverse order, for the realization of $\pi / q$ with
  constant term $\delta$, including the signs: every coefficient of $q$ enters $A$ negated.
  Slide 5 writes $\pi / q - \delta$ over its monic least common denominator, and the proof on
  slides 7–10 uses only that the coefficients of $q$ are those in $A$.
- [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
  (author's PDF of the 2nd edition: Definition 5.1.5, p. 184)][sontag1998mathematical], for the
  pair $(A, b)$, the controller form built from the coefficients of $q$. This source does not
  prove the identities above. -/
public theorem_wanted siso_realization {K : Type*} [RCLike K] {n : ℕ} (hn : 1 ≤ n) (q : K[X])
    (hq : q.Monic) (hqn : q.natDegree = n) (π : K[X]) (hπ : π.natDegree ≤ n) :
    let δ := π.coeff n
    let ρ := π - Polynomial.C δ * q
    let A : Matrix (Fin n) (Fin n) K :=
      MetaMathlibExt.LinearRecurrence.companionMatrix ⟨n, fun i => -q.coeff i⟩
    let b : Matrix (Fin n) (Fin 1) K := Matrix.of fun i _ => if (i : ℕ) + 1 = n then 1 else 0
    let c : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ j => ρ.coeff j
    let φ : K → ℂ := RCLike.map K ℂ
    let ev : K[X] → ℂ → ℂ := fun f s => f.sum fun i x => φ x * s ^ i
    ControlTheory.RatMatrix.rationalTransferMatrix A b c (Matrix.of fun _ _ => δ) =
        Matrix.of (fun _ _ => algebraMap K[X] (RatFunc K) π / algebraMap K[X] (RatFunc K) q) ∧
      ∀ s : ℂ, ev q s ≠ 0 →
        c.map φ * (scalar (Fin n) s - A.map φ)⁻¹ * b.map φ + Matrix.of (fun _ _ => φ δ) =
          Matrix.of fun _ _ => ev π s / ev q s

end ControlTheory.ControllerForm
