/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Lagrange

/-! # Division- and label-structured population model

Proliferation assays with a dilutable dye such as CFSE record the label concentration $x \ge 0$
of each cell, while the number $i$ of divisions it has undergone stays hidden. The division- and
label-structured population model follows the label density $N_i(t, x)$ of the cells that have
divided $i$ times: with division rates $\alpha_i(t)$, death rates $\beta_i(t)$, a label that
decays at the rate $\nu(t, x) = -k(t)\,x$ and is divided by $\gamma$ at each division,
$\partial_t N_0 + \partial_x(\nu N_0) = -(\alpha_0 + \beta_0) N_0$ and
$\partial_t N_i + \partial_x(\nu N_i) = -(\alpha_i + \beta_i) N_i + 2\gamma\,\alpha_{i-1}(t)\,
N_{i-1}(t, \gamma x)$ for $i \ge 1$, with $N_0(0, \cdot) = N_{0,\mathrm{init}}$ and
$N_i(0, \cdot) = 0$ for $i \ge 1$. When $\gamma > 0$, $k$ is continuous and the initial profile
is differentiable on $(0, \infty)$ with a nonzero integral, the product of functions that solve
a lower-triangular chain of linear ODEs (the subpopulation sizes) and of label densities obtained
from the normalized initial profile by the label decay and one dilation by $\gamma$ per division
is a solution for $t \ge 0$ and $x > 0$.

## Main definitions

- `labelDensity`: the label density
  $n_i(t, x) = \gamma^i e^{K(t)}\, n_{0,\mathrm{init}}(\gamma^i e^{K(t)} x)$ of generation $i$
  built from an initial profile $n_{0,\mathrm{init}}$, with $K(t) = \int_0^t k(\tau)\,d\tau$.

## Main results

- `factored_solves`: for $\gamma > 0$, a continuous $k$ and an initial profile
  $N_{0,\mathrm{init}}$ differentiable on $(0, \infty)$ with a nonzero integral,
  $N_i(t, x) = \bar N_i(t)\,n_i(t, x)$, with $\bar N_i$ any solution of the size chain and $n_i$
  built from the normalized profile, solves the model, and
  $\int_0^\infty N_i(t, x)\,dx = \bar N_i(t)$.
- `labelDensity_transport`: for $\gamma > 0$, a continuous $k$ and $n_{0,\mathrm{init}}$
  differentiable on $(0, \infty)$, each $n_i$ solves
  $\partial_t n_i - k(t)\,\partial_x(x\,n_i) = 0$ with
  $n_i(0, x) = \gamma^i n_{0,\mathrm{init}}(\gamma^i x)$.
- `labelDensity_isProbabilityDensity`: for $\gamma > 0$, each $n_i(t, \cdot)$ is a probability
  density on $(0, \infty)$ when $n_{0,\mathrm{init}}$ is.
- `solvesSizeChain_const_iff`, `solvesSizeChain_distinct_iff`: the solution of the size chain
  on $[0, \infty)$ in closed form, for rates constant in division number and time, and for rates
  constant in time with pairwise distinct $\alpha_i + \beta_i$.

## Notes

`SolvesSizeChain α β N₀ Nbar` says that the functions $\bar N_i$ solve the size chain
$\bar N_0' = -(\alpha_0 + \beta_0)\bar N_0$, $\bar N_i' = -(\alpha_i + \beta_i)\bar N_i +
2\alpha_{i-1}\bar N_{i-1}$ on $[0, \infty)$, with derivatives taken within $[0, \infty)$, and
$\bar N_0(0) = \bar N_{0,\mathrm{init}}$ (the argument `N₀`), $\bar N_i(0) = 0$ for $i \ge 1$. It
has no docstring, so that it gets no page of its own. The model is read for $t \ge 0$, with time
derivatives taken within $[0, \infty)$, and for $x > 0$. The rates may be any functions of time,
the decay rate $k$ any continuous function and $\gamma$ any positive number.

Not stated here: that the model has only one solution, so that every solution has this form;
that the factorization holds only for a label loss rate linear in $x$; the overall label
density $\sum_i N_i$; and the existence of a solution of the size chain for rates that vary in
time.

## References

- J. Hasenauer, D. Schittler and F. Allgöwer, "A computational model for proliferation dynamics
  of division- and label-structured populations", arXiv:1202.4923v1 (2012): Section 2,
  Eqs. (1)–(4); Section 3.1, Eqs. (9)–(13) and Theorem 1; Section 3.2, Lemmas 1 and 2,
  Eqs. (23)–(24); Appendix A, Eqs. (54)–(55). Published as J. Hasenauer, D. Schittler and
  F. Allgöwer, "Analysis and simulation of division- and label-structured population models",
  Bulletin of Mathematical Biology 74(11) (2012), 2692–2732 (not read).
-/

@[expose] public section

namespace Domains.Biology.Dynamics.DivisionLabelStructuredPopulation

open Real Set Finset MeasureTheory
open scoped Nat

/-- **Label density of the cells that have divided $i$ times.** For real $\gamma$, functions
$k, n_{0,\mathrm{init}} : \mathbb R \to \mathbb R$ (a label decay rate and an initial label
profile), $i \in \mathbb N$ and real $t$, $x$,
$n_i(t, x) = \gamma^i e^{K(t)}\, n_{0,\mathrm{init}}(\gamma^i e^{K(t)} x)$ with
$K(t) = \int_0^t k(\tau)\,d\tau$, where the integral of a function that is not integrable on the
interval is read as $0$.

Source: J. Hasenauer, D. Schittler and F. Allgöwer, "A computational model for proliferation
dynamics of division- and label-structured populations", arXiv:1202.4923v1 (2012),
Section 3.1, Theorem 1 (ii) (the transport equation (13) with the initial densities
$\gamma^i n_{0,\mathrm{init}}(\gamma^i x)$) and Appendix A, Eqs. (54)–(55) (its characteristics),
stated there for the model of Section 2, with $\gamma \in (1, 2]$ and the label loss rate
$-k(t)\,x$. The explicit formula is derived here from these characteristics. -/
noncomputable def labelDensity (γ : ℝ) (k n₀ : ℝ → ℝ) (i : ℕ) (t x : ℝ) : ℝ :=
  γ ^ i * exp (∫ τ in (0 : ℝ)..t, k τ) * n₀ (γ ^ i * exp (∫ τ in (0 : ℝ)..t, k τ) * x)

-- One division dilutes the label by the factor `γ`: `n_{i+1}(t, x) = γ n_i(t, γ x)`.
theorem labelDensity_succ (γ : ℝ) (k n₀ : ℝ → ℝ) (i : ℕ) (t x : ℝ) :
    labelDensity γ k n₀ (i + 1) t x = γ * labelDensity γ k n₀ i t (γ * x) := by
  simp only [labelDensity, pow_succ]
  ring_nf

-- The label density integrates over `(0, ∞)` to the integral of the initial profile.
theorem integral_labelDensity {γ : ℝ} (hγ : 0 < γ) (k n₀ : ℝ → ℝ) (i : ℕ) (t : ℝ) :
    ∫ x in Ioi 0, labelDensity γ k n₀ i t x = ∫ x in Ioi 0, n₀ x := by
  set c := γ ^ i * exp (∫ τ in (0 : ℝ)..t, k τ) with hc
  have hcpos : 0 < c := mul_pos (pow_pos hγ i) (exp_pos _)
  change ∫ x in Ioi 0, c * n₀ (c * x) = _
  rw [integral_const_mul, integral_comp_mul_left_Ioi n₀ 0 hcpos, mul_zero, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

/-- **The label densities solve the decoupled transport equations.** Let $\gamma > 0$, let
$k : \mathbb R \to \mathbb R$ be continuous, let $n_{0,\mathrm{init}} : \mathbb R \to \mathbb R$ be
differentiable at every $y > 0$, and let
$n_i(t, x) = \gamma^i e^{K(t)}\, n_{0,\mathrm{init}}(\gamma^i e^{K(t)} x)$ with
$K(t) = \int_0^t k(\tau)\,d\tau$ (`labelDensity`). Then for every $i \in \mathbb N$,
$n_i(0, x) = \gamma^i n_{0,\mathrm{init}}(\gamma^i x)$ for every real $x$, and at every real $t$
and every
$x > 0$ the partial derivatives $\partial_t n_i(t, x)$ and $\partial_x (x\, n_i)(t, x)$ exist and
satisfy $\partial_t n_i - k(t)\,\partial_x (x\, n_i) = 0$.

Source: J. Hasenauer, D. Schittler and F. Allgöwer, "A computational model for proliferation
dynamics of division- and label-structured populations", arXiv:1202.4923v1 (2012),
Section 3.1, Theorem 1 (ii), Eq. (13) with its initial condition, and Appendix A,
Eqs. (54)–(55) (the characteristics of (13)), stated there for the model of Section 2, with
$\gamma \in (1, 2]$ and the label loss rate $-k(t)\,x$. That the explicit densities solve (13) is
derived here. -/
theorem labelDensity_transport {γ : ℝ} {k n₀ : ℝ → ℝ} (hk : Continuous k) (hγ : 0 < γ)
    (hn₀ : ∀ y, 0 < y → DifferentiableAt ℝ n₀ y) (i : ℕ) :
    (∀ x, labelDensity γ k n₀ i 0 x = γ ^ i * n₀ (γ ^ i * x)) ∧
    ∀ t x, 0 < x → ∃ dt dx : ℝ, HasDerivAt (fun s => labelDensity γ k n₀ i s x) dt t ∧
      HasDerivAt (fun y => y * labelDensity γ k n₀ i t y) dx x ∧ dt - k t * dx = 0 := by
  refine ⟨fun x => by simp [labelDensity], fun t x hx => ?_⟩
  set K : ℝ → ℝ := fun s => ∫ τ in (0 : ℝ)..s, k τ with hKdef
  have hK : HasDerivAt K (k t) t := (hk.integral_hasStrictDerivAt 0 t).hasDerivAt
  set c : ℝ → ℝ := fun s => γ ^ i * exp (K s) with hcdef
  have hc : HasDerivAt c (γ ^ i * (exp (K t) * k t)) t := hK.exp.const_mul _
  have hcpos : 0 < c t := mul_pos (pow_pos hγ i) (exp_pos _)
  have hd : HasDerivAt n₀ (deriv n₀ (c t * x)) (c t * x) :=
    (hn₀ _ (mul_pos hcpos hx)).hasDerivAt
  have ht : HasDerivAt (fun s => c s * n₀ (c s * x))
      (γ ^ i * (exp (K t) * k t) * n₀ (c t * x) +
        c t * (deriv n₀ (c t * x) * (γ ^ i * (exp (K t) * k t) * x))) t :=
    hc.mul (hd.comp t (hc.mul_const x))
  have hxd : HasDerivAt (fun y => y * (c t * n₀ (c t * y)))
      (1 * (c t * n₀ (c t * x)) + x * (c t * (deriv n₀ (c t * x) * (c t * 1)))) x :=
    (hasDerivAt_id x).mul ((hd.comp x ((hasDerivAt_id x).const_mul (c t))).const_mul (c t))
  refine ⟨_, _, ht, hxd, ?_⟩
  simp only [hcdef]
  ring

/-- **The label densities stay probability densities.** Let $\gamma > 0$, let
$k : \mathbb R \to \mathbb R$ be any function, and let
$n_{0,\mathrm{init}} : \mathbb R \to \mathbb R$ be a probability density on $(0, \infty)$:
$n_{0,\mathrm{init}}(x) \ge 0$ for every $x > 0$ and $\int_0^\infty n_{0,\mathrm{init}}(x)\,dx = 1$.
Then for every $i \in \mathbb N$ and every real $t$, the label density
$n_i(t, x) = \gamma^i e^{K(t)}\, n_{0,\mathrm{init}}(\gamma^i e^{K(t)} x)$ of `labelDensity`, with
$K(t) = \int_0^t k(\tau)\,d\tau$ (read as $0$ when $k$ is not integrable on the interval), is a
probability density on $(0, \infty)$: $n_i(t, x) \ge 0$ for every $x > 0$, $n_i(t, \cdot)$ is
integrable on $(0, \infty)$, and $\int_0^\infty n_i(t, x)\,dx = 1$.

Source: J. Hasenauer, D. Schittler and F. Allgöwer, "A computational model for proliferation
dynamics of division- and label-structured populations", arXiv:1202.4923v1 (2012),
Section 2, Eqs. (4)–(5) (the normalized label density of a subpopulation as a probability
density in $x$) and Section 3.1, Theorem 1, stated there for a subpopulation of positive size in
the model of Section 2, with $\gamma \in (1, 2]$. The computation for the explicit densities is
derived here. -/
theorem labelDensity_isProbabilityDensity {γ : ℝ} (hγ : 0 < γ) (k : ℝ → ℝ) {n₀ : ℝ → ℝ}
    (hn₀ : ∀ x, 0 < x → 0 ≤ n₀ x) (h1 : ∫ x in Ioi 0, n₀ x = 1) (i : ℕ) (t : ℝ) :
    (∀ x, 0 < x → 0 ≤ labelDensity γ k n₀ i t x) ∧
      IntegrableOn (labelDensity γ k n₀ i t) (Ioi 0) ∧
      ∫ x in Ioi 0, labelDensity γ k n₀ i t x = 1 := by
  set c := γ ^ i * exp (∫ τ in (0 : ℝ)..t, k τ) with hc
  have hcpos : 0 < c := mul_pos (pow_pos hγ i) (exp_pos _)
  have hint : IntegrableOn n₀ (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  refine ⟨fun x hx => mul_nonneg hcpos.le (hn₀ _ (mul_pos hcpos hx)), ?_,
    (integral_labelDensity hγ k n₀ i t).trans h1⟩
  have : IntegrableOn (fun x => n₀ (c * x)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff n₀ 0 hcpos, mul_zero]
    exact hint
  exact this.const_mul c

-- `Nbar` solves the division-number chain on `[0, ∞)` with rates `α`, `β` and initial size `N₀`.
-- It is left without a docstring on purpose, so that it gets no page of its own; the theorems
-- that use it spell the chain out.
@[nolint docBlame]
def SolvesSizeChain (α β : ℕ → ℝ → ℝ) (N₀ : ℝ) (Nbar : ℕ → ℝ → ℝ) : Prop :=
  Nbar 0 0 = N₀ ∧ (∀ i, Nbar (i + 1) 0 = 0) ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt (Nbar 0) (-(α 0 t + β 0 t) * Nbar 0 t) (Ici 0) t ∧
      ∀ i, HasDerivWithinAt (Nbar (i + 1))
        (-(α (i + 1) t + β (i + 1) t) * Nbar (i + 1) t + 2 * α i t * Nbar i t) (Ici 0) t

/-- **A factored solution of the division- and label-structured population model.** Let
$\alpha_i, \beta_i : \mathbb R \to \mathbb R$ ($i \in \mathbb N$) be division and death rates, let
$k : \mathbb R \to \mathbb R$ be a continuous label decay rate, $\nu(t, x) = -k(t)\,x$, and let
$\gamma > 0$. Let $N_{0,\mathrm{init}} : \mathbb R \to \mathbb R$ be differentiable at every
$x > 0$ with $\bar N_{0,\mathrm{init}} = \int_0^\infty N_{0,\mathrm{init}}(x)\,dx \ne 0$, and let
$n_i$ be the label densities of `labelDensity` built from
$n_{0,\mathrm{init}} = N_{0,\mathrm{init}} / \bar N_{0,\mathrm{init}}$:
$n_i(t, x) = \gamma^i e^{K(t)}\, n_{0,\mathrm{init}}(\gamma^i e^{K(t)} x)$ with
$K(t) = \int_0^t k(\tau)\,d\tau$.
Let the functions $\bar N_i : \mathbb R \to \mathbb R$ solve the size chain on $[0, \infty)$:
$\bar N_0(0) = \bar N_{0,\mathrm{init}}$, $\bar N_i(0) = 0$ for $i \ge 1$, and at every $t \ge 0$,
with derivatives taken within $[0, \infty)$, $\bar N_0' = -(\alpha_0 + \beta_0)\bar N_0$ and
$\bar N_i' = -(\alpha_i + \beta_i)\bar N_i + 2\alpha_{i-1}\bar N_{i-1}$ for $i \ge 1$. Let
$N_i(t, x) = \bar N_i(t)\, n_i(t, x)$. Then:
- $N_0(0, x) = N_{0,\mathrm{init}}(x)$ and $N_i(0, x) = 0$ for $i \ge 1$, for every real $x$;
- at every $t \ge 0$ and $x > 0$, with the time derivative taken within $[0, \infty)$, the
  partial derivatives below exist and
  $\partial_t N_0 + \partial_x(\nu N_0) = -(\alpha_0 + \beta_0) N_0$ and, for $i \ge 1$,
  $\partial_t N_i + \partial_x(\nu N_i) = -(\alpha_i + \beta_i) N_i + R_i$ with
  $R_i(t, x) = 2\gamma\,\alpha_{i-1}(t)\,N_{i-1}(t, \gamma x)$;
- $\int_0^\infty N_i(t, x)\,dx = \bar N_i(t)$ for every $i$ and every real $t$.

Source: J. Hasenauer, D. Schittler and F. Allgöwer, "A computational model for proliferation
dynamics of division- and label-structured populations", arXiv:1202.4923v1 (2012),
Section 2, Eqs. (1)–(3), and Section 3.1, Eqs. (9)–(12) and Theorem 1, stated there for division
and death rates in $C^1$ with values in $[0, \infty)$ and for $\gamma \in (1, 2]$. The statement
for arbitrary rates, a continuous decay rate and every $\gamma > 0$ is derived here. -/
theorem factored_solves {α β : ℕ → ℝ → ℝ} {k : ℝ → ℝ} (hk : Continuous k) {γ : ℝ} (hγ : 0 < γ)
    {N₀ : ℝ → ℝ} (hN₀ : ∀ y, 0 < y → DifferentiableAt ℝ N₀ y)
    (hN₀int : ∫ x in Ioi 0, N₀ x ≠ 0) {Nbar : ℕ → ℝ → ℝ}
    (hNbar : SolvesSizeChain α β (∫ x in Ioi 0, N₀ x) Nbar) {N : ℕ → ℝ → ℝ → ℝ}
    (hN : ∀ i t x,
      N i t x = Nbar i t * labelDensity γ k (fun y => N₀ y / ∫ x in Ioi 0, N₀ x) i t x) :
    (∀ x, N 0 0 x = N₀ x) ∧ (∀ i x, N (i + 1) 0 x = 0) ∧
    (∀ t x, 0 ≤ t → 0 < x → ∃ dt dx : ℝ, HasDerivWithinAt (fun s => N 0 s x) dt (Ici 0) t ∧
      HasDerivAt (fun y => -k t * y * N 0 t y) dx x ∧ dt + dx = -(α 0 t + β 0 t) * N 0 t x) ∧
    (∀ i t x, 0 ≤ t → 0 < x → ∃ dt dx : ℝ,
      HasDerivWithinAt (fun s => N (i + 1) s x) dt (Ici 0) t ∧
      HasDerivAt (fun y => -k t * y * N (i + 1) t y) dx x ∧
      dt + dx = -(α (i + 1) t + β (i + 1) t) * N (i + 1) t x + 2 * γ * α i t * N i t (γ * x)) ∧
    ∀ i t, ∫ x in Ioi 0, N i t x = Nbar i t := by
  set I := ∫ x in Ioi 0, N₀ x with hI
  set n₀ : ℝ → ℝ := fun y => N₀ y / I with hn₀def
  have hn₀ : ∀ y, 0 < y → DifferentiableAt ℝ n₀ y := fun y hy => (hN₀ y hy).div_const I
  obtain ⟨h0, hinit, hd⟩ := hNbar
  -- The PDE at `(t, x)`, for a generation whose size has the given right derivative.
  have pde : ∀ i t x (d : ℝ), 0 < x → HasDerivWithinAt (Nbar i) d (Ici 0) t →
      ∃ dt dx : ℝ, HasDerivWithinAt (fun s => N i s x) dt (Ici 0) t ∧
        HasDerivAt (fun y => -k t * y * N i t y) dx x ∧
        dt + dx = d * labelDensity γ k n₀ i t x := by
    intro i t x d hx hNd
    obtain ⟨-, htr⟩ := labelDensity_transport hk hγ hn₀ i
    obtain ⟨dt, dx, hdt, hdx, hrel⟩ := htr t x hx
    have hfun' : (fun y => -k t * y * N i t y) =
        fun y => (-k t * Nbar i t) * (y * labelDensity γ k n₀ i t y) := by
      funext y
      rw [hN i t y]
      ring
    have h2 : HasDerivAt (fun y => -k t * y * N i t y) ((-k t * Nbar i t) * dx) x := by
      rw [hfun']
      exact hdx.const_mul _
    refine ⟨_, _, (hNd.mul hdt.hasDerivWithinAt).congr (fun s _ => hN i s x) (hN i t x), h2,
      ?_⟩
    linear_combination Nbar i t * hrel
  refine ⟨fun x => ?_, fun i x => ?_, fun t x ht hx => ?_, fun i t x ht hx => ?_, fun i t => ?_⟩
  · rw [hN, h0]
    simp only [labelDensity, intervalIntegral.integral_same, exp_zero, pow_zero, one_mul, hn₀def]
    field_simp
  · rw [hN, hinit, zero_mul]
  · obtain ⟨dt, dx, h1, h2, h3⟩ := pde 0 t x _ hx (hd t ht).1
    refine ⟨dt, dx, h1, h2, ?_⟩
    rw [h3, hN]
    ring
  · obtain ⟨dt, dx, h1, h2, h3⟩ := pde (i + 1) t x _ hx ((hd t ht).2 i)
    refine ⟨dt, dx, h1, h2, ?_⟩
    rw [h3, hN, hN, labelDensity_succ]
    ring
  · simp only [hN]
    rw [integral_const_mul, integral_labelDensity hγ, hn₀def, integral_div, div_self hN₀int,
      mul_one]

-- A solution on `[0, ∞)` of `f' = -c f + h` is determined by its value at `0`.
private theorem eq_of_hasDerivWithinAt {c : ℝ} {f g h : ℝ → ℝ} (h0 : f 0 = g 0)
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (-c * f t + h t) (Ici 0) t)
    (hg : ∀ t, 0 ≤ t → HasDerivWithinAt g (-c * g t + h t) (Ici 0) t) :
    ∀ t, 0 ≤ t → f t = g t := by
  intro t ht
  set E : ℝ → ℝ := fun s => exp (c * s) * (f s - g s) with hE
  have hEd : ∀ s, 0 ≤ s → HasDerivWithinAt E 0 (Ici 0) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => exp (c * s)) (exp (c * s) * c) s := by
      simpa using ((hasDerivAt_id s).const_mul c).exp
    exact (h1.hasDerivWithinAt.mul ((hf s hs).sub (hg s hs))).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  have hcont : ContinuousOn E (Icc 0 t) := fun s hs =>
    (hEd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun s hs => (hEd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩
  simp only [hE, mul_zero, exp_zero, h0, sub_self] at hconst
  rcases mul_eq_zero.1 hconst with h | h
  · exact absurd h (exp_pos _).ne'
  · linarith

-- With rates constant in time, the size chain has at most one solution on `[0, ∞)`.
private theorem solvesSizeChain_unique {a b : ℕ → ℝ} {N₀ : ℝ} {Nbar C : ℕ → ℝ → ℝ}
    (hN : SolvesSizeChain (fun i _ => a i) (fun i _ => b i) N₀ Nbar)
    (hC : SolvesSizeChain (fun i _ => a i) (fun i _ => b i) N₀ C) :
    ∀ i t, 0 ≤ t → Nbar i t = C i t := by
  intro i
  induction i with
  | zero =>
    exact eq_of_hasDerivWithinAt (c := a 0 + b 0) (h := fun _ => 0) (hN.1.trans hC.1.symm)
      (fun t ht => ((hN.2.2 t ht).1).congr_deriv (by ring))
      (fun t ht => ((hC.2.2 t ht).1).congr_deriv (by ring))
  | succ i ih =>
    refine eq_of_hasDerivWithinAt (c := a (i + 1) + b (i + 1)) (h := fun t => 2 * a i * C i t)
      ((hN.2.1 i).trans (hC.2.1 i).symm) (fun t ht => ?_)
      (fun t ht => ((hC.2.2 t ht).2 i).congr_deriv (by ring))
    have := (hN.2.2 t ht).2 i
    rw [ih t ht] at this
    exact this.congr_deriv (by ring)

-- A family equal on `[0, ∞)` to a solution of the size chain (rates constant in time) is a
-- solution, and conversely.
private theorem solvesSizeChain_iff_of_solves {a b : ℕ → ℝ} {N₀ : ℝ} {C : ℕ → ℝ → ℝ}
    (hC : SolvesSizeChain (fun i _ => a i) (fun i _ => b i) N₀ C) {Nbar : ℕ → ℝ → ℝ} :
    SolvesSizeChain (fun i _ => a i) (fun i _ => b i) N₀ Nbar ↔
      ∀ i t, 0 ≤ t → Nbar i t = C i t := by
  refine ⟨fun hN => solvesSizeChain_unique hN hC, fun h => ?_⟩
  refine ⟨(h 0 0 le_rfl).trans hC.1, fun i => (h (i + 1) 0 le_rfl).trans (hC.2.1 i),
    fun t ht => ⟨?_, fun i => ?_⟩⟩
  · have := (hC.2.2 t ht).1
    rw [← h 0 t ht] at this
    exact this.congr_of_mem (fun s hs => h 0 s hs) ht
  · have := (hC.2.2 t ht).2 i
    rw [← h (i + 1) t ht, ← h i t ht] at this
    exact this.congr_of_mem (fun s hs => h (i + 1) s hs) ht

/-- **Subpopulation sizes for constant rates.** Let the division and death rates be constant,
$\alpha_i(t) = \alpha$ and $\beta_i(t) = \beta$ for every $i \in \mathbb N$ and every real $t$, with
$\alpha$, $\beta$ real, and let $\bar N_{0,\mathrm{init}}$ be real. Functions
$\bar N_i : \mathbb R \to \mathbb R$ ($i \in \mathbb N$) solve the size chain on $[0, \infty)$,
that is $\bar N_0(0) = \bar N_{0,\mathrm{init}}$, $\bar N_i(0) = 0$ for $i \ge 1$, and at every
$t \ge 0$, with derivatives taken within $[0, \infty)$, $\bar N_0' = -(\alpha + \beta)\bar N_0$
and $\bar N_i' = -(\alpha + \beta)\bar N_i + 2\alpha\bar N_{i-1}$ for $i \ge 1$, if and only if
$\bar N_i(t) = \frac{(2\alpha t)^i}{i!} e^{-(\alpha + \beta) t}\, \bar N_{0,\mathrm{init}}$ for
every $i \in \mathbb N$ and every $t \ge 0$, with $0^0 = 1$.

Source: J. Hasenauer, D. Schittler and F. Allgöwer, "A computational model for proliferation
dynamics of division- and label-structured populations", arXiv:1202.4923v1 (2012),
Section 3.2, Lemma 1, Eq. (23), and Appendix B, stated there for $\alpha \ge 0$ and $\beta > 0$.
The statement for all real $\alpha$ and $\beta$, and the uniqueness of the solution on
$[0, \infty)$, are derived here. -/
theorem solvesSizeChain_const_iff {a b N₀ : ℝ} {Nbar : ℕ → ℝ → ℝ} :
    SolvesSizeChain (fun _ _ => a) (fun _ _ => b) N₀ Nbar ↔
      ∀ i t, 0 ≤ t → Nbar i t = (2 * a * t) ^ i / i ! * exp (-(a + b) * t) * N₀ := by
  apply solvesSizeChain_iff_of_solves (a := fun _ => a) (b := fun _ => b)
  have he : ∀ t, HasDerivAt (fun s => exp (-(a + b) * s)) (exp (-(a + b) * t) * (-(a + b))) t :=
    fun t => by simpa using ((hasDerivAt_id t).const_mul (-(a + b))).exp
  refine ⟨by simp, fun i => by simp, fun t _ => ⟨?_, fun i => ?_⟩⟩
  · have := ((he t).mul_const N₀).hasDerivWithinAt (s := Ici 0)
    refine (this.congr (fun s _ => by simp) (by simp)).congr_deriv ?_
    simp
    ring
  · have h2a : HasDerivAt (fun s => 2 * a * s) (2 * a) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * a)
    have hp : HasDerivAt (fun s => (2 * a * s) ^ (i + 1)) ((i + 1 : ℕ) * (2 * a * t) ^ i * (2 * a))
        t := by
      simpa using HasDerivAt.fun_pow h2a (i + 1)
    have := (((hp.div_const ((i + 1 : ℕ)! : ℝ)).mul (he t)).mul_const N₀).hasDerivWithinAt
      (s := Ici 0)
    refine this.congr_deriv ?_
    beta_reduce
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

-- For distinct `c`, `∑_{j ≤ i+1} 1 / ∏_{l ≤ i+1, l ≠ j} (c_l - c_j) = 0`.
private theorem sum_one_div_prod_sub_eq_zero {c : ℕ → ℝ} (hc : Function.Injective c) (i : ℕ) :
    ∑ j ∈ range (i + 1 + 1), 1 / ∏ l ∈ (range (i + 1 + 1)).erase j, (c l - c j) = 0 := by
  set s := range (i + 1 + 1) with hs
  have hinj : Set.InjOn c s := hc.injOn
  have hne : s.Nonempty := ⟨0, by simp [hs]⟩
  have hcard : #s - 1 = i + 1 := by simp [hs]
  have key := congrArg (fun p : Polynomial ℝ => p.coeff (#s - 1)) (Lagrange.sum_basis hinj hne)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_one, hcard] at key
  have hterm : ∀ j ∈ s, (Lagrange.basis s c j).coeff (i + 1) =
      (∏ l ∈ s.erase j, (c j - c l))⁻¹ := by
    intro j hj
    rw [← Lagrange.leadingCoeff_basis hinj hj, Polynomial.leadingCoeff,
      Lagrange.natDegree_basis hinj hj, hcard]
  rw [Finset.sum_congr rfl hterm] at key
  have hflip : ∀ j ∈ s, 1 / ∏ l ∈ s.erase j, (c l - c j) =
      (-1) ^ (i + 1) * (∏ l ∈ s.erase j, (c j - c l))⁻¹ := by
    intro j hj
    have hpow : (-1 : ℝ) ^ (i + 1) = (-1) ^ #(s.erase j) := by
      rw [card_erase_of_mem hj, hcard]
    have : ∏ l ∈ s.erase j, (c l - c j) = (-1) ^ (i + 1) * ∏ l ∈ s.erase j, (c j - c l) := by
      rw [hpow, ← Finset.prod_neg]
      exact Finset.prod_congr rfl fun l _ => by ring
    rw [this, one_div, mul_inv, ← inv_pow, inv_neg, inv_one]
  rw [Finset.sum_congr rfl hflip, ← Finset.mul_sum, key]
  simp

-- `D_i(t) = ∑_{j ≤ i} e^{-c_j t} / ∏_{l ≤ i, l ≠ j} (c_l - c_j)`.
private noncomputable def expSum (c : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range (i + 1), exp (-c j * t) / ∏ l ∈ (range (i + 1)).erase j, (c l - c j)

private theorem expSum_zero (c : ℕ → ℝ) (t : ℝ) : expSum c 0 t = exp (-c 0 * t) := by
  simp [expSum]

private theorem expSum_succ_zero {c : ℕ → ℝ} (hc : Function.Injective c) (i : ℕ) :
    expSum c (i + 1) 0 = 0 := by
  simpa [expSum] using sum_one_div_prod_sub_eq_zero hc i

-- For distinct `c`, `D_{i+1}' = -c_{i+1} D_{i+1} + D_i`.
private theorem hasDerivAt_expSum {c : ℕ → ℝ} (hc : Function.Injective c) (i : ℕ) (t : ℝ) :
    HasDerivAt (expSum c (i + 1)) (-c (i + 1) * expSum c (i + 1) t + expSum c i t) t := by
  have hd : HasDerivAt (expSum c (i + 1)) (∑ j ∈ range (i + 1 + 1), exp (-c j * t) * (-c j) /
      ∏ l ∈ (range (i + 1 + 1)).erase j, (c l - c j)) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h : HasDerivAt (fun t => exp (-c j * t)) (exp (-c j * t) * (-c j)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-c j)).exp
    exact h.div_const _
  refine hd.congr_deriv ?_
  have hsplit : ∀ j ∈ range (i + 1), ∏ l ∈ (range (i + 1 + 1)).erase j, (c l - c j) =
      (c (i + 1) - c j) * ∏ l ∈ (range (i + 1)).erase j, (c l - c j) := by
    intro j hj
    have hj' : i + 1 ≠ j := by
      rw [Finset.mem_range] at hj
      omega
    rw [range_add_one (n := i + 1), erase_insert_of_ne hj', prod_insert (by simp)]
  have hne : ∀ j ∈ range (i + 1), c (i + 1) - c j ≠ 0 := by
    intro j hj h
    have := hc (sub_eq_zero.1 h)
    rw [Finset.mem_range] at hj
    omega
  have key : ∑ j ∈ range (i + 1 + 1), (c (i + 1) - c j) * exp (-c j * t) /
      ∏ l ∈ (range (i + 1 + 1)).erase j, (c l - c j) = expSum c i t := by
    rw [sum_range_succ, sub_self, zero_mul, zero_div, add_zero, expSum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hsplit j hj, mul_div_mul_left _ _ (hne j hj)]
  rw [← key, expSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Subpopulation sizes for rates constant in time.** Let the division and death rates be
constant in time, $\alpha_i(t) = \alpha_i$ and $\beta_i(t) = \beta_i$ for every $i \in \mathbb N$
and every real $t$, with real $\alpha_i$, $\beta_i$ and pairwise distinct sums
$\alpha_i + \beta_i$, and let $\bar N_{0,\mathrm{init}}$ be real. Functions
$\bar N_i : \mathbb R \to \mathbb R$ ($i \in \mathbb N$) solve the size chain on $[0, \infty)$,
that is $\bar N_0(0) = \bar N_{0,\mathrm{init}}$, $\bar N_i(0) = 0$ for $i \ge 1$, and at every
$t \ge 0$, with derivatives taken within $[0, \infty)$,
$\bar N_0' = -(\alpha_0 + \beta_0)\bar N_0$ and
$\bar N_i' = -(\alpha_i + \beta_i)\bar N_i + 2\alpha_{i-1}\bar N_{i-1}$ for $i \ge 1$, if and only
if for every $i \in \mathbb N$ and every $t \ge 0$

$$\bar N_i(t) = 2^i \Bigl(\prod_{j=1}^{i} \alpha_{j-1}\Bigr) \bar N_{0,\mathrm{init}}
\sum_{j=0}^{i} \frac{e^{-(\alpha_j + \beta_j) t}}{\prod_{l=0,\, l \ne j}^{i}
\bigl((\alpha_l + \beta_l) - (\alpha_j + \beta_j)\bigr)},$$

an empty product being $1$; for $i = 0$ this is
$\bar N_0(t) = e^{-(\alpha_0 + \beta_0) t}\, \bar N_{0,\mathrm{init}}$.

Source: J. Hasenauer, D. Schittler and F. Allgöwer, "A computational model for proliferation
dynamics of division- and label-structured populations", arXiv:1202.4923v1 (2012),
Section 3.2, Lemma 2, Eq. (24), and Appendix C, stated there for $\alpha_i \ge 0$ and
$\beta_i > 0$ with pairwise distinct $\alpha_i + \beta_i$. The statement for all real rates with
pairwise distinct sums, and the uniqueness of the solution on $[0, \infty)$, are derived
here. -/
theorem solvesSizeChain_distinct_iff {a b : ℕ → ℝ} (hab : Function.Injective fun i => a i + b i)
    {N₀ : ℝ} {Nbar : ℕ → ℝ → ℝ} :
    SolvesSizeChain (fun i _ => a i) (fun i _ => b i) N₀ Nbar ↔
      ∀ i t, 0 ≤ t → Nbar i t = 2 ^ i * (∏ j ∈ range i, a j) * N₀ *
        ∑ j ∈ range (i + 1), exp (-(a j + b j) * t) /
          ∏ l ∈ (range (i + 1)).erase j, ((a l + b l) - (a j + b j)) := by
  have hC : SolvesSizeChain (fun i _ => a i) (fun i _ => b i) N₀
      (fun i t => 2 ^ i * (∏ j ∈ range i, a j) * N₀ * expSum (fun i => a i + b i) i t) := by
    refine ⟨by simp [expSum_zero], fun i => by simp [expSum_succ_zero hab], fun t _ => ⟨?_,
      fun i => ?_⟩⟩
    · have h : HasDerivAt (fun s => exp (-(a 0 + b 0) * s)) (exp (-(a 0 + b 0) * t) *
          (-(a 0 + b 0))) t := by
        simpa using ((hasDerivAt_id t).const_mul (-(a 0 + b 0))).exp
      have := (h.const_mul N₀).hasDerivWithinAt (s := Ici 0)
      refine (this.congr (fun s _ => by simp [expSum_zero]) (by simp [expSum_zero])).congr_deriv
        ?_
      simp [expSum_zero]
      ring
    · have := ((hasDerivAt_expSum hab i t).const_mul (2 ^ (i + 1) *
        (∏ j ∈ range (i + 1), a j) * N₀)).hasDerivWithinAt (s := Ici 0)
      refine this.congr_deriv ?_
      beta_reduce
      rw [prod_range_succ]
      ring
  exact solvesSizeChain_iff_of_solves hC

end Domains.Biology.Dynamics.DivisionLabelStructuredPopulation
