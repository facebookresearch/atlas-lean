/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Fourier.FourierTransform

/-!
# Objects for large values of Dirichlet polynomials

This file fixes the objects shared by the proof of the Guth–Maynard large values
estimate: a smooth weight supported on $[1, 2]$, the smoothed Dirichlet polynomial,
the Gram kernel of the matrix $(w(n/N) n^{it})_{t, n}$, the functions
$h_t(u) = w(u)^2 u^{it}$ whose Fourier transforms govern that kernel, separated
sets of reals with the packing bound for them, their additive energy and their exponential sums
$R$, together with the trivial bound for $R$ and three identities for imaginary powers of
positive reals used throughout.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex

/-- **Smooth weight on $[1, 2]$.** The function
$w(x) = \psi(5(x - 1))\,\psi(5(2 - x))$, where $\psi$ is the standard smooth transition
function, equal to $0$ on $(-\infty, 0]$ and to $1$ on $[1, \infty)$. It is smooth,
takes values in $[0, 1]$, vanishes outside $[1, 2]$ and equals $1$ on $[6/5, 9/5]$. -/
@[expose] public def weight (x : ℝ) : ℝ :=
  Real.smoothTransition (5 * (x - 1)) * Real.smoothTransition (5 * (2 - x))

/-- **Smoothed Dirichlet polynomial.** For a natural number $N$, coefficients $b_n$ and
real $t$, the sum $D_N(t) = \sum_{N \le n \le 2N} w(n/N)\, b_n\, n^{it}$, where $w$ is the
smooth weight on $[1, 2]$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§4, (4.1))][guth2024largevalues]. -/
@[expose] public def smoothedPoly (N : ℕ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc N (2 * N), (weight ((n : ℝ) / N) : ℂ) * b n * (n : ℂ) ^ (I * t)

/-- **The functions $h_t$.** For real $t$ and $u$, $h_t(u) = w(u)^2 u^{it}$, where $w$ is
the smooth weight on $[1, 2]$; it vanishes unless $1 \le u \le 2$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§4, (4.4))][guth2024largevalues]. -/
@[expose] public def hFun (t : ℝ) (u : ℝ) : ℂ :=
  ((weight u ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ (I * t)

/-- **Gram kernel.** For a natural number $N$ and real $t$, the sum
$G_N(t) = \sum_{N \le n \le 2N} h_t(n/N) = N^{-it} \sum_{N \le n \le 2N} w(n/N)^2 n^{it}$.
The Gram matrix of the rows $(w(n/N) n^{it})_n$, $t \in W$, is
$(N^{i(t_1 - t_2)} G_N(t_1 - t_2))_{t_1, t_2}$, whose traces of powers are those of
$(G_N(t_1 - t_2))_{t_1, t_2}$. -/
@[expose] public def gramKernel (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc N (2 * N), hFun t ((n : ℝ) / N)

/-- **Separated set.** A finite set $W$ of reals is $\delta$-separated when
$|s - t| \ge \delta$ for all distinct $s, t \in W$. -/
@[expose] public def Separated (W : Finset ℝ) (δ : ℝ) : Prop :=
  ∀ s ∈ W, ∀ t ∈ W, s ≠ t → δ ≤ |s - t|

/-! ### Packing of separated sets -/

/-- **Packing.** A $\delta$-separated finite set ($\delta > 0$) contained in $[a, b]$ has at most
$\lfloor (b - a)/\delta \rfloor + 1$ elements. -/
public theorem card_le_floor_of_separated {S : Finset ℝ} {a b δ : ℝ} (hδ : 0 < δ)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ b) (hsep : Separated S δ) :
    S.card ≤ ⌊(b - a) / δ⌋₊ + 1 := by
  rw [← Finset.card_range (⌊(b - a) / δ⌋₊ + 1)]
  refine Finset.card_le_card_of_injOn (fun x => ⌊(x - a) / δ⌋₊) (fun x hx => ?_) ?_
  · simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right (by linarith [(hS x hx).2]) hδ.le))
  · intro x hx y hy hxy
    by_contra hne
    have h1 := hsep x hx y hy hne
    have hx0 : 0 ≤ (x - a) / δ := div_nonneg (by linarith [(hS x hx).1]) hδ.le
    have hy0 : 0 ≤ (y - a) / δ := div_nonneg (by linarith [(hS y hy).1]) hδ.le
    have ex := (Nat.floor_eq_iff hx0).1 (rfl : ⌊(x - a) / δ⌋₊ = _)
    have ey := (Nat.floor_eq_iff hy0).1 (rfl : ⌊(y - a) / δ⌋₊ = _)
    simp only at hxy
    rw [hxy] at ex
    have hlt : |(x - a) / δ - (y - a) / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, show x - a - (y - a) = x - y by ring, abs_div, abs_of_pos hδ,
      div_lt_one hδ] at hlt
    linarith

/-- **Packing in an interval.** A $\delta$-separated finite set ($\delta > 0$) contained in
$[a, b]$ with $a \le b$ has at most $(b - a)/\delta + 1$ elements. -/
public theorem card_le_of_separated {S : Finset ℝ} {a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ b) (hsep : Separated S δ) :
    (S.card : ℝ) ≤ (b - a) / δ + 1 := by
  have h := card_le_floor_of_separated hδ hS hsep
  have h2 : (⌊(b - a) / δ⌋₊ : ℝ) ≤ (b - a) / δ :=
    Nat.floor_le (div_nonneg (by linarith) hδ.le)
  have h3 : (S.card : ℝ) ≤ (⌊(b - a) / δ⌋₊ : ℝ) + 1 := by exact_mod_cast h
  linarith

/-- **Size of a $1$-separated set.** A $1$-separated finite set of reals contained in an
interval $[a, a + L]$ with $L \ge 0$ has at most $L + 1$ elements. -/
public theorem card_le_add_one_of_separated {W : Finset ℝ} {a L : ℝ} (hL : 0 ≤ L)
    (hW : ∀ t ∈ W, t ∈ Set.Icc a (a + L)) (hsep : Separated W 1) : (W.card : ℝ) ≤ L + 1 := by
  simpa using card_le_of_separated one_pos (by linarith : a ≤ a + L) (fun t ht => hW t ht) hsep

/-! ### Energy and exponential sums -/

/-- **Additive energy.** For a finite set $W$ of reals, $E(W)$ is the number of quadruples
$(t_1, t_2, t_3, t_4) \in W^4$ with $|t_1 + t_2 - t_3 - t_4| \le 1$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§1, (1.7))][guth2024largevalues]. -/
@[expose] public def energy (W : Finset ℝ) : ℕ :=
  ((W ×ˢ W ×ˢ W ×ˢ W).filter fun q => |q.1 + q.2.1 - q.2.2.1 - q.2.2.2| ≤ 1).card

/-- **Exponential sum of a set.** For a finite set $W$ of reals and real $v$,
$R_W(v) = \sum_{t \in W} |v|^{it}$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§7, (7.2))][guth2024largevalues]. -/
@[expose] public def expSum (W : Finset ℝ) (v : ℝ) : ℂ :=
  ∑ t ∈ W, ((|v| : ℝ) : ℂ) ^ (I * t)

/-- **Trivial bound for the exponential sum at every point.** For a finite set $W$ of reals and
every real $v$, $|R_W(v)| \le |W|$. -/
public theorem norm_expSum_le_card (W : Finset ℝ) (v : ℝ) : ‖expSum W v‖ ≤ W.card := by
  have h1 (t : ℝ) : ‖((|v| : ℝ) : ℂ) ^ (I * t)‖ ≤ 1 := by
    have h := Complex.norm_cpow_le (((|v| : ℝ)) : ℂ) (I * t)
    rw [Complex.arg_ofReal_of_nonneg (abs_nonneg v)] at h
    simpa using h
  refine (norm_sum_le _ _).trans ?_
  calc ∑ t ∈ W, ‖((|v| : ℝ) : ℂ) ^ (I * t)‖ ≤ ∑ _t ∈ W, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ => h1 t
    _ = W.card := by simp

/-! ### Imaginary powers of positive reals -/

/-- **Product of an imaginary power with a conjugate one.** For real $x > 0$ and real $s, t$,
$x^{is}\, \overline{x^{it}} = x^{i(s - t)}$. -/
public theorem cpow_I_mul_conj_same {x : ℝ} (hx : 0 < x) (s t : ℝ) :
    (x : ℂ) ^ (I * s) * (starRingEnd ℂ) ((x : ℂ) ^ (I * t)) = (x : ℂ) ^ (I * (s - t)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hx0, ← exp_conj,
    ← exp_add, ← ofReal_log hx.le]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I]
  ring

/-- **Quotients of imaginary powers.** For reals $a, b > 0$ and real $\tau$,
$a^{i\tau}\, \overline{b^{i\tau}} = (a/b)^{i\tau}$. -/
public theorem cpow_I_mul_conj_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (τ : ℝ) :
    (a : ℂ) ^ (I * τ) * (starRingEnd ℂ) ((b : ℂ) ^ (I * τ)) = ((a / b : ℝ) : ℂ) ^ (I * τ) := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hb0 : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hab0 : ((a / b : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (div_pos ha hb).ne'
  rw [cpow_def_of_ne_zero ha0, cpow_def_of_ne_zero hb0, cpow_def_of_ne_zero hab0, ← exp_conj,
    ← exp_add, ← ofReal_log ha.le, ← ofReal_log hb.le, ← ofReal_log (div_pos ha hb).le,
    Real.log_div ha.ne' hb.ne']
  congr 1
  simp only [map_mul, conj_ofReal, conj_I]
  push_cast
  ring

/-- **Squared modulus as a product with the conjugate.** For complex $z$,
$|z|^2 = z \bar z$, as complex numbers. -/
public theorem ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
