/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.RCLike.Basic

/-!
# Higher derivatives of real-variable power series

For one real input, evaluating a derivative on the unit vector converts its multilinear
series to ordinary coefficients. The reverse radius inequality uses that multiplying the
shifted coefficient by a positive integer cannot decrease its norm in a real normed space.
-/

@[expose] public section

open FormalMultilinearSeries

namespace FormalMultilinearSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Coefficient series for repeated real differentiation.** Let a formal power series in
one real variable have coefficients $c_n$ in a real normed vector space $E$. For each
nonnegative integer $k$, its $k$-fold formal derivative is the series whose coefficient at
index $n\ge0$ is $(n+k)(n+k-1)\cdots(n+1)c_{n+k}$. The empty product for $k=0$ is one.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, §11.3, p. 156, gives the iterated coefficient
formula for scalar coefficients in a real variable. The real normed-space definition is derived
here. https://www.jirka.org/ra/. -/
noncomputable def iteratedRealDerivSeries (p : FormalMultilinearSeries ℝ ℝ E) (k : ℕ) :
    FormalMultilinearSeries ℝ ℝ E := fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n)
      ((n + k).descFactorial k • p.coeff (n + k))

private noncomputable def scalarD (p : FormalMultilinearSeries ℝ ℝ E) :=
  (ContinuousLinearMap.apply ℝ E (1 : ℝ)).compFormalMultilinearSeries p.derivSeries

private lemma scalarD_coeff (p : FormalMultilinearSeries ℝ ℝ E) (n : ℕ) :
    (scalarD p).coeff n = (n + 1) • p.coeff (n + 1) := p.derivSeries_coeff_one n

private lemma scalarD_radius (p : FormalMultilinearSeries ℝ ℝ E) :
    (scalarD p).radius = p.radius := by
  refine le_antisymm ?_ (p.radius_le_radius_derivSeries.trans
    (p.derivSeries.radius_le_radius_continuousLinearMap_comp _))
  rw [← p.radius_shift]
  apply radius_le_of_le
  intro n
  simp only [shift, ContinuousMultilinearMap.curryRight_norm, norm_apply_eq_norm_coef,
    scalarD_coeff, RCLike.norm_nsmul ℝ, nsmul_eq_mul, Nat.cast_add_one]
  nlinarith [norm_nonneg (p.coeff (n + 1)), Nat.cast_nonneg (α := ℝ) n]

private lemma scalar_coeff (p : FormalMultilinearSeries ℝ ℝ E) (k n : ℕ) :
    (p.iteratedRealDerivSeries k).coeff n = (n + k).descFactorial k • p.coeff (n + k) := by
  change ContinuousMultilinearMap.mkPiRing ℝ (Fin n) _ (fun _ ↦ 1) = _
  simp only [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const_one, one_smul]

private lemma eq_of_coeff {p q : FormalMultilinearSeries ℝ ℝ E}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  apply FormalMultilinearSeries.ext
  intro n
  rw [← p.mkPiRing_coeff_eq n, ← q.mkPiRing_coeff_eq n, h n]

private lemma derivSeries_zero_iter (p : FormalMultilinearSeries ℝ ℝ E) :
    p.iteratedRealDerivSeries 0 = p := eq_of_coeff fun n ↦ by simp [scalar_coeff]

private lemma derivSeries_succ_iter (p : FormalMultilinearSeries ℝ ℝ E) (k : ℕ) :
    p.iteratedRealDerivSeries (k + 1) = scalarD (p.iteratedRealDerivSeries k) := by
  refine eq_of_coeff fun n ↦ ?_
  rw [scalarD_coeff, scalar_coeff, scalar_coeff, ← mul_smul, Nat.descFactorial_succ]
  rw [show n + 1 + k = n + (k + 1) by omega, show n + (k + 1) - k = n + 1 by omega]

/-- **Unchanged radius after any number of real differentiations.** Let $\sum_{n\ge0}c_n t^n$
be a formal series with coefficients in a real normed vector space $E$. For every $k\ge0$,
the series with coefficients $(n+k)(n+k-1)\cdots(n+1)c_{n+k}$ has the same radius of
convergence as the original series. The radii may be zero or infinite.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Corollary 6.2.13, p. 242, and
*Basic Analysis II*, v6.3, §11.3, p. 156, https://www.jirka.org/ra/. The scalar result
for positive radius is iterated there. The normed-space formulation, including radius
zero, is derived here. -/
theorem radius_iteratedRealDerivSeries (p : FormalMultilinearSeries ℝ ℝ E) (k : ℕ) :
    (p.iteratedRealDerivSeries k).radius = p.radius := by
  induction k with
  | zero => rw [derivSeries_zero_iter]
  | succ k ih => rw [derivSeries_succ_iter, scalarD_radius, ih]

/-- **Termwise higher derivatives on a real interval.** Suppose a power series with
coefficients $c_n$ in a real Banach space represents $f$ about $a\in\mathbb R$ on the
open interval of positive radius $r$ (the whole real line if $r=+\infty$); the series has
radius of convergence at least $r$. For every nonnegative integer $k$ and real increment
$h$ with $|h|<r$, the series with terms $h^n(n+k)(n+k-1)\cdots(n+1)c_{n+k}$ sums to
$f^{(k)}(a+h)$. The zeroth derivative is $f$ and its coefficient multiplier is one.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, §11.3, p. 156, the iterated derivative series
immediately before (11.1), https://www.jirka.org/ra/. The real-variable formula there allows
complex coefficients. The Banach-space version is derived here. -/
theorem hasSum_iteratedRealDeriv_of_power_series [CompleteSpace E]
    {p : FormalMultilinearSeries ℝ ℝ E} {f : ℝ → E} {a h : ℝ} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall f p a r) (k : ℕ) (hh : h ∈ Metric.eball 0 r) :
    HasSum (fun n ↦ h ^ n • ((n + k).descFactorial k • p.coeff (n + k)))
      (iteratedDeriv k f (a + h)) := by
  have hd (j : ℕ) :
      HasFPowerSeriesOnBall (iteratedDeriv j f) (p.iteratedRealDerivSeries j) a r := by
    induction j with
    | zero => simpa [derivSeries_zero_iter] using hp
    | succ j ih =>
      rw [iteratedDeriv_succ, derivSeries_succ_iter]
      exact (ContinuousLinearMap.apply ℝ E (1 : ℝ)).comp_hasFPowerSeriesOnBall ih.fderiv
  simpa only [apply_eq_pow_smul_coeff, scalar_coeff] using (hd k).hasSum hh

/-- **Real power series differentiated term by term.** Let a real power series with
coefficients $c_n$, center $a$, and radius of convergence $R$ represent $f$ on the open
interval of some positive radius $r$ about $a$ (possibly $r=+\infty$); then $r\le R$.
At every real increment $h$ with $|h|<r$, $f$ is differentiable at $a+h$ and its
derivative there is the sum of $\sum_{n\ge0}(n+1)c_{n+1}h^n$. The radius of this
derivative series is $R$, including when $R=+\infty$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Corollary 6.2.13, p. 242, and
*Basic Analysis II*, v6.3, §11.3, p. 156, https://www.jirka.org/ra/. The cited result,
where the series represents $f$ on its full open interval of convergence, is the special
case $r=R$. -/
theorem differentiableAt_and_hasSum_real_derivative
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {f : ℝ → ℝ} {a h : ℝ} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall f p a r) (hh : h ∈ Metric.eball 0 r) :
    DifferentiableAt ℝ f (a + h) ∧
      HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) * p.coeff (n + 1)) * h ^ n) (deriv f (a + h)) ∧
      (p.iteratedRealDerivSeries 1).radius = p.radius := by
  refine ⟨(hp.analyticAt_of_mem ?_).differentiableAt, ?_, p.radius_iteratedRealDerivSeries 1⟩
  · simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hh
  · simpa [Nat.descFactorial_one, nsmul_eq_mul, smul_eq_mul, mul_comm] using
      hasSum_iteratedRealDeriv_of_power_series hp 1 hh

end FormalMultilinearSeries
