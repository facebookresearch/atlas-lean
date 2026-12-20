/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Multivariate autoregressive processes and their companion form

A $d$-channel multivariate autoregressive process of order $p$, an $\mathrm{MVAR}(p)$ process,
is a process $(X_t)_{t \in \mathbb{Z}}$ in $\mathbb{R}^d$ with
$X_t = \sum_{k=1}^p A_k X_{t-k} + \varepsilon_t$, where the innovations $\varepsilon_t$ are white
noise with a positive definite covariance matrix. Stacking $p$ consecutive values turns this
recursion into a first-order recursion driven by the $dp \times dp$ companion matrix.

## Main definitions

* `MathlibExt.Probability.TimeSeries.IsMVAR`: $\mathrm{MVAR}(p)$ processes.
* `MathlibExt.Probability.TimeSeries.MVAR.charMatrix`: the characteristic matrix polynomial
  $A(z) = I_d - \sum_{k=1}^p A_k z^k$.
* `MathlibExt.Probability.TimeSeries.MVAR.companion`: the companion matrix.

## Main results

* `MathlibExt.Probability.TimeSeries.MVAR.stack_eq_companion_mulVec_add`: sequences that satisfy
  the order-$p$ recursion satisfy the first-order recursion of their stacked vectors.

## Implementation notes

Vectors in $\mathbb{R}^d$ are functions `Fin d → ℝ`, and the coefficient matrix $A_k$ is
`A ⟨k - 1, _⟩` for `A : Fin p → Matrix (Fin d) (Fin d) ℝ`. The companion matrix and the stacked
vectors are indexed by `Fin p × Fin d`: block `j` holds the lag `j`.

## References

* A. Shojaie and E. B. Fox, *Granger causality: a review and recent advances*,
  arXiv:2105.02675v1, 2021, Sections 2 and 3.1.
* E. Herbst, *ECON 616: Lecture Four: VARs*, lecture notes, Georgetown University, 2025.
* H. Lütkepohl, *New Introduction to Multiple Time Series Analysis*, Springer, 2005, Section 2.1
  (not read; unverified).
* P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer, 1991,
  Section 11.3 (not read; unverified).
-/

@[expose] public section

open MeasureTheory Matrix

namespace MathlibExt.Probability.TimeSeries

variable {Ω : Type*} [MeasurableSpace Ω] {d p : ℕ}

/-- **Multivariate autoregressive process of order $p$.** Let $(\Omega, \mu)$ be a measure space,
let $d$ and $p$ be natural numbers, let $A_1, \dots, A_p$ and $\Sigma$ be real $d \times d$
matrices, and let $(\varepsilon_t)_{t \in \mathbb{Z}}$ and $(X_t)_{t \in \mathbb{Z}}$ be families of
maps from $\Omega$ to $\mathbb{R}^d$. Then $X$ is a $d$-channel multivariate autoregressive
process of order $p$, an $\mathrm{MVAR}(p)$ process, with coefficient matrices
$A_1, \dots, A_p$, innovations $\varepsilon$ and innovation covariance $\Sigma$, when $\mu$ is a
probability measure, $\Sigma$ is symmetric and positive definite, the innovations are white
noise (every coordinate of every $\varepsilon_t$ is square integrable,
$\mathbb{E}[\varepsilon_t] = 0$ and
$\mathbb{E}[\varepsilon_t \varepsilon_s^{\mathsf{T}}] = \delta_{ts}\,\Sigma$ for all
$t, s \in \mathbb{Z}$), every $X_t$ is measurable, and

$$
X_t = \sum_{k=1}^p A_k X_{t-k} + \varepsilon_t
$$

for every $t \in \mathbb{Z}$, at every point of $\Omega$.

Source: introduced here, for the VAR model of A. Shojaie and E. B. Fox, *Granger causality: a
review and recent advances*, arXiv:2105.02675v1 (the version read), (2) and (6), which is stated
there for white-noise innovations with a covariance matrix $\Sigma$, with an order that may be
finite or infinite and with no positivity condition on $\Sigma$.

Source: H. Lütkepohl, *New Introduction to Multiple Time Series Analysis*, Springer, 2005,
Section 2.1 (not read; unverified).

Source: P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer,
1991, Section 11.3 (not read; unverified). -/
structure IsMVAR (μ : Measure Ω) (A : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (ε X : ℤ → Ω → Fin d → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  posDef : S.PosDef
  memLp : ∀ t i, MemLp (fun ω => ε t ω i) 2 μ
  integral_eq_zero : ∀ t i, ∫ ω, ε t ω i ∂μ = 0
  integral_mul : ∀ t s i j, ∫ ω, ε t ω i * ε s ω j ∂μ = if t = s then S i j else 0
  measurable : ∀ t, Measurable (X t)
  recursion : ∀ t ω, X t ω = ∑ k : Fin p, A k *ᵥ X (t - ((k : ℕ) + 1 : ℤ)) ω + ε t ω

namespace MVAR

-- The characteristic matrix polynomial `A(z) = I_d - ∑_{k=1}^p A_k z^k` at `z : ℂ`.
@[nolint docBlame]
noncomputable def charMatrix (A : Fin p → Matrix (Fin d) (Fin d) ℝ) (z : ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  1 - ∑ k : Fin p, z ^ ((k : ℕ) + 1) • (A k).map (algebraMap ℝ ℂ)

/-- **Companion matrix of $\mathrm{MVAR}(p)$ coefficients.** Let $d$ and $p$ be natural numbers and
let $A_1, \dots, A_p$ be real $d \times d$ matrices. Their companion matrix is the $dp \times dp$
real matrix $\mathbf{A}$ whose first block row, in $d \times d$ blocks, is
$(A_1, A_2, \dots, A_p)$, and whose $i$-th block row, for $2 \le i \le p$, has the identity matrix
$I_d$ in block column $i - 1$ and zeros elsewhere.

Source: introduced here, for the matrix $F_1$ of the companion form of E. Herbst, *ECON 616:
Lecture Four: VARs*, lecture notes, Georgetown University, last updated March 13, 2025 (the
version read), pp. 4–5, https://edherbst.net/teaching/georgetown/lectures/lecture-four-vars.pdf,
which is stated there for a vector autoregression with an intercept. -/
def companion (A : Fin p → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ :=
  of fun i j => if (i.1 : ℕ) = 0 then A j.1 i.2 j.2
    else if (j.1 : ℕ) + 1 = i.1 then (1 : Matrix (Fin d) (Fin d) ℝ) i.2 j.2 else 0

-- The stacked vector `(x_t, x_{t-1}, …, x_{t-p+1})`, whose block `j` is `x_{t-j}`.
@[nolint docBlame]
def stack (p : ℕ) (x : ℤ → Fin d → ℝ) (t : ℤ) : Fin p × Fin d → ℝ :=
  fun i => x (t - (i.1 : ℕ)) i.2

-- The stacked innovation `(e_t, 0, …, 0)`.
@[nolint docBlame]
def stackInnovation (p : ℕ) (e : ℤ → Fin d → ℝ) (t : ℤ) : Fin p × Fin d → ℝ :=
  fun i => if (i.1 : ℕ) = 0 then e t i.2 else 0

/-- **Companion form of the order-$p$ recursion.** Let $d$ and $p$ be natural numbers, let
$A_1, \dots, A_p$ be real $d \times d$ matrices, and let $\mathbf{A}$ be their $dp \times dp$
companion matrix: in $d \times d$ blocks, its first block row is $(A_1, A_2, \dots, A_p)$, and for
$2 \le i \le p$ its $i$-th block row has the identity matrix $I_d$ in block column $i - 1$ and
zeros elsewhere. If sequences $(x_t)_{t \in \mathbb{Z}}$ and $(e_t)_{t \in \mathbb{Z}}$ in
$\mathbb{R}^d$ satisfy $x_t = \sum_{k=1}^p A_k x_{t-k} + e_t$ for every $t \in \mathbb{Z}$, then
the stacked vectors $\mathbf{x}_t = (x_t, x_{t-1}, \dots, x_{t-p+1})$ and
$\mathbf{e}_t = (e_t, 0, \dots, 0)$ in $\mathbb{R}^{dp}$ satisfy
$\mathbf{x}_t = \mathbf{A}\mathbf{x}_{t-1} + \mathbf{e}_t$ for every $t \in \mathbb{Z}$.

Source: derived here, for the companion form of E. Herbst, *ECON 616: Lecture Four: VARs*,
lecture notes, Georgetown University, last updated March 13, 2025 (the version read), pp. 4–5,
https://edherbst.net/teaching/georgetown/lectures/lecture-four-vars.pdf, which is stated there for
a vector autoregression with an intercept. -/
theorem stack_eq_companion_mulVec_add (A : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (x e : ℤ → Fin d → ℝ)
    (h : ∀ t, x t = ∑ k : Fin p, A k *ᵥ x (t - ((k : ℕ) + 1 : ℤ)) + e t) (t : ℤ) :
    stack p x t = companion A *ᵥ stack p x (t - 1) + stackInnovation p e t := by
  funext ⟨k, i⟩
  simp only [stack, stackInnovation, companion, mulVec, dotProduct, of_apply, Pi.add_apply,
    Fintype.sum_prod_type]
  by_cases hk : (k : ℕ) = 0
  · simp only [hk, ite_true, Nat.cast_zero, sub_zero]
    rw [h t]
    simp only [Pi.add_apply, Finset.sum_apply, mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
    congr 2
    ring
  · simp only [hk, ite_false, add_zero]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hm' : m < p := by omega
    rw [Finset.sum_eq_single ⟨m, hm'⟩]
    · rw [Finset.sum_eq_single i]
      · simp only [one_apply_eq, one_mul, hm, Nat.succ_eq_add_one, ite_true]
        rw [show t - ((m + 1 : ℕ) : ℤ) = t - 1 - (m : ℤ) by push_cast; ring]
      · intro b _ hb
        simp [one_apply_ne' hb]
      · simp
    · intro j _ hj
      have : (j : ℕ) + 1 ≠ k := by
        intro hjk
        apply hj
        ext
        simp only
        omega
      simp [this]
    · simp

end MVAR

end MathlibExt.Probability.TimeSeries
