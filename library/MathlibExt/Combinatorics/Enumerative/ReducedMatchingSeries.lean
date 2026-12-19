/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordinary series for reduced matching shapes

An outer coefficient may itself be a polynomial: its exponent marks short arcs, so setting the
marker to one involves only a finite sum in each outer degree. The univariate series use rational
coefficients; their singularities concern the corresponding complex sums.

## References

* [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures* (§§2–3)][reidys2009shapes].
-/

@[expose] public section

set_option autoImplicit false

namespace ReducedMatchingShape

open PowerSeries
open scoped BigOperators

noncomputable section

/-- **Ordinary counting series.** For counts $a_n\in\mathbb N$, form
$\sum_{n\ge0}a_n x^n$ with rational coefficients.

Source: introduced here for the matching and shape counts. -/
def ordinary (a : ℕ → ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)

/-- **Counting series with a polynomial marker.** Given counts $a_{n,m}$, the coefficient
of $x^n$ is $\sum_{m=0}^n a_{n,m}u^m$ in $\mathbb Q[u]$. Counts outside $m\le n$ are not used.

Source: introduced here for the bivariate series of [C. M. Reidys and R. R. Wang,
*Shapes of RNA pseudoknot structures* (§2, Lemma 2.2; §3, Theorem 3.1)][reidys2009shapes]. -/
def marked (a : ℕ → ℕ → ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (a n m : ℚ)

/-- **Coefficient of a marked series.** For any array $a$, the coefficient of $x^n u^m$
in its triangular counting series is $a_{n,m}$ if $m\le n$ and zero otherwise.

Source: derived here. -/
theorem coeff_marked (a : ℕ → ℕ → ℕ) (n m : ℕ) :
    (PowerSeries.coeff n (marked a)).coeff m = if m ≤ n then (a n m : ℚ) else 0 := by
  classical
  simp [marked, Polynomial.coeff_monomial, Finsupp.single_apply]

/-- **Short-arc marker.** Embed $u\in\mathbb Q[u]$ as the constant series in the outer
variable $x$; all its positive-degree coefficients in $x$ vanish.

Source: introduced here for polynomial marking. -/
def marker : PowerSeries (Polynomial ℚ) := PowerSeries.C Polynomial.X

/-- **Formal denominator inverse.** For $t,u\in R[[x]]$ over a commutative ring $R$, apply
formal inversion to $1+2t-tu$ with prescribed constant unit $1$. When $t(0)=0$, this gives
$(1+2t-tu)^{-1}$, without any field assumption on $R$.

Source: introduced here for the substitutions in [C. M. Reidys and R. R. Wang,
*Shapes of RNA pseudoknot structures* (§3, Theorems 3.1–3.2)][reidys2009shapes]. -/
def denomInv {R : Type*} [CommRing R] (t u : PowerSeries R) : PowerSeries R :=
  (1 + 2 * t - t * u).invOfUnit 1

/-- **Denominator cancellation.** Let $t,u\in R[[x]]$ over a commutative ring with $t(0)=0$.
If $v$ is the formal inverse constructed with constant unit $1$, then $(1+2t-tu)v=1$.

Source: derived here. -/
theorem denom_mul_denomInv {R : Type*} [CommRing R] {t : PowerSeries R}
    (ht : constantCoeff t = 0) (u : PowerSeries R) :
    (1 + 2 * t - t * u) * denomInv t u = 1 := by
  apply mul_invOfUnit
  simp [ht]

/-- **Inner series for shape enumeration.** For $t,u\in R[[x]]$ over a commutative ring,
form $t(1+t)v^2$ with $v$ obtained by formal inversion of $1+2t-tu$ with constant unit $1$.
When $t(0)=0$ the result is $t(1+t)/(1+2t-tu)^2$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, Theorems 3.1–3.2)][reidys2009shapes]. -/
def inner {R : Type*} [CommRing R] (t u : PowerSeries R) : PowerSeries R :=
  t * (1 + t) * denomInv t u ^ 2

/-- **Admissibility of the shape substitution.** For series $t,u$ over a commutative ring,
if $t(0)=0$, then $t(1+t)/(1+2t-tu)^2$ admits formal substitution into a power series.

Source: derived here. -/
theorem inner_hasSubst {R : Type*} [CommRing R] {t : PowerSeries R}
    (ht : constantCoeff t = 0) (u : PowerSeries R) : HasSubst (inner t u) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [inner, ht]

/-- **Complex sum of a counting series.** For $f=\sum a_n x^n$ with $a_n\in\mathbb Q$ and
$z\in\mathbb C$, take the sum of $a_n z^n$, with value zero if the series is not summable.

Source: introduced here for analytic continuation from a convergence disc. -/
def seriesValue (f : PowerSeries ℚ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff n f : ℚ) : ℂ) * z ^ n

/-- **Disc of absolute convergence.** The radius $r$ is positive, and for each $z\in\mathbb C$
with $|z|<r$, the series of absolute values $\sum_{n\ge0}|a_n z^n|$ converges, where $a_n$
is the coefficient of $x^n$ in $f$.

Source: introduced here for analytic extension of a counting series. -/
def ConvergesOnDisc (f : PowerSeries ℚ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ z : ℂ, ‖z‖ < r → Summable (fun n : ℕ => ‖((PowerSeries.coeff n f : ℚ) : ℂ) * z ^ n‖)

/-- **Holomorphic extension across a boundary point.** The radius $r$ is positive, $f$ converges
absolutely throughout $|z|<r$, and $|w|=r$. For some $\varepsilon>0$ there is a holomorphic
function on $B(w,\varepsilon)$ equal to the sum of $f$ on its intersection with $|z|<r$.

Source: introduced here for boundary singularities. -/
def ExtendsAcross (f : PowerSeries ℚ) (r : ℝ) (w : ℂ) : Prop :=
  ConvergesOnDisc f r ∧ ‖w‖ = r ∧
    ∃ (ε : ℝ) (g : ℂ → ℂ), 0 < ε ∧ DifferentiableOn ℂ g (Metric.ball w ε) ∧
      ∀ z ∈ Metric.ball w ε, ‖z‖ < r → g z = seriesValue f z

/-- **Unique positive dominant singularity.** The radius $r$ is positive, the series $f$
converges absolutely at each complex $z$ with $|z|<r$, and at each $w$ with $|w|=r$ its sum
extends holomorphically across $w$ if and only if $w\ne r$.

Source: introduced here for the singularities in [C. M. Reidys and R. R. Wang,
*Shapes of RNA pseudoknot structures* (§2; §3, proofs of Theorems 3.1–3.2)][reidys2009shapes]. -/
def UniqueDominant (f : PowerSeries ℚ) (r : ℝ) : Prop :=
  ConvergesOnDisc f r ∧ ∀ w : ℂ, ‖w‖ = r → (ExtendsAcross f r w ↔ w ≠ (r : ℂ))

/-- **Matching scale.** Put $\rho_k=1/(2k-2)$. For $k\ge2$ the matching series indexed by
pairs uses the squared scale $\rho_k^2$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§2, matching asymptotics following Table 1)][reidys2009shapes]. -/
def rho (k : ℕ) : ℝ := 1 / (2 * (k : ℝ) - 2)

/-- **Subexponential decay exponent.** Put $\alpha_k=(k-1)^2+(k-1)/2$, so the polynomial
factor in the counting asymptotics is $n^{-\alpha_k}$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§2, matching asymptotics following Table 1)][reidys2009shapes]. -/
def exponent (k : ℕ) : ℝ := ((k : ℝ) - 1) ^ 2 + ((k : ℝ) - 1) / 2

/-- **Ratio asymptotic for shape counts.** There is $c>0$ such that
$a_n/(c n^{-\alpha_k}(r^{-1})^n)\to1$ as $n\to\infty$, with
$\alpha_k=(k-1)^2+(k-1)/2$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, Theorems 3.1(b) and 3.2(b))][reidys2009shapes]. -/
def HasShapeAsymptotic (a : ℕ → ℕ) (k : ℕ) (r : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Filter.Tendsto
    (fun n : ℕ => (a n : ℝ) / (c * (n : ℝ) ^ (-exponent k) * (r⁻¹) ^ n))
    Filter.atTop (nhds 1)

/-- **Unmarked shape scale.** Set $\mu_k=\rho_k^2/(1-\rho_k^2)$, where
$\rho_k=1/(2k-2)$. For $k\ge2$ this solves $z/(1+z)=\rho_k^2$.

Source: introduced here for the root in [C. M. Reidys and R. R. Wang,
*Shapes of RNA pseudoknot structures* (§3, Theorem 3.1(b))][reidys2009shapes]. -/
def mu (k : ℕ) : ℝ := rho k ^ 2 / (1 - rho k ^ 2)

/-- **Fixed-length denominator.** For real $x$ set
$d_\sigma(x)=1+2x^{2\sigma}-x^{2\sigma+1}$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, Theorem 3.2)][reidys2009shapes]. -/
def lengthDenom (σ : ℕ) (x : ℝ) : ℝ := 1 + 2 * x ^ (2 * σ) - x ^ (2 * σ + 1)

/-- **Positive roots of the fixed-length substitution.** Take $x>0$ with $d_\sigma(x)\ne0$
and $x^{2\sigma}(1+x^{2\sigma})/d_\sigma(x)^2=\rho_k^2$, where
$d_\sigma(x)=1+2x^{2\sigma}-x^{2\sigma+1}$ and $\rho_k=1/(2k-2)$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, Theorem 3.2(b))][reidys2009shapes]. -/
def lengthRoots (k σ : ℕ) : Set ℝ :=
  {x | 0 < x ∧ lengthDenom σ x ≠ 0 ∧
    x ^ (2 * σ) * (1 + x ^ (2 * σ)) / lengthDenom σ x ^ 2 = rho k ^ 2}

/-- **Least positive root for unmarked shapes.** For $k\ge2$, the least $z>0$ satisfying
$z/(1+z)=\rho_k^2$ is $\mu_k=\rho_k^2/(1-\rho_k^2)$.

Source: derived here. -/
theorem mu_isLeast (k : ℕ) (hk : 2 ≤ k) :
    IsLeast {z : ℝ | 0 < z ∧ z / (1 + z) = rho k ^ 2} (mu k) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 1 < 2 * (k : ℝ) - 2 := by linarith
  have hr : 0 < rho k := by unfold rho; positivity
  have hr' : rho k < 1 := (div_lt_one (by linarith : 0 < 2 * (k : ℝ) - 2)).2 hden
  have hs : 0 < 1 - rho k ^ 2 := by nlinarith [mul_pos hr (sub_pos.mpr hr')]
  have hm : 0 < mu k := div_pos (sq_pos_of_pos hr) hs
  refine ⟨⟨hm, (div_eq_iff (by linarith : 1 + mu k ≠ 0)).2 ?_⟩, ?_⟩
  · unfold mu
    field_simp [hs.ne']
    ring
  · rintro z ⟨hz, he⟩
    have he' := (div_eq_iff (by linarith : 1 + z ≠ 0)).1 he
    exact (div_le_iff₀ hs).2 (by nlinarith)

end

end ReducedMatchingShape
