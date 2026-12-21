/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MathlibExt.Analysis.ODE.ThetaMethod
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Topology.Order.Compact

/-!
# Global error bound for the θ-method

Let $f$ be $L$-Lipschitz in its second argument on $[x_0, X] \times \mathbb{R}$, with $L > 0$, and
let $y$ be a solution of $y' = f(x, y)$ of class $C^3$ on $[x_0, X]$. For a run $y_0, \dots, y_N$ of
the θ-method `MetaMathlibExt.ODE.IsThetaMethodRun` with step $h = (X - x_0)/N$ and
$\theta L h < 1$, the global error $e_n = y(x_n) - y_n$ at the mesh points $x_n = x_0 + nh$
satisfies
$$|e_n| \le |e_0| \exp\Big(L\, \frac{x_n - x_0}{1 - \theta L h}\Big)
  + \frac{h}{L}\Big(\Big|\frac12 - \theta\Big| M_2 + \frac{h}{3} M_3\Big)
    \Big[\exp\Big(L\, \frac{x_n - x_0}{1 - \theta L h}\Big) - 1\Big],$$
where $M_2$ and $M_3$ are the suprema of $|y''|$ and $|y'''|$ on $[x_0, X]$.

## Main statements

* `MathlibExt.Analysis.ODE.thetaMethod_global_error_le`: the bound.

## Implementation notes

Expanding $y$ and $y'$ about the midpoint of a step, by Taylor's theorem with the Lagrange
remainder, bounds the defect of one step of the exact solution by
$|\frac12 - \theta| h^2 M_2 + \frac{h^3}{6} M_3$. The errors then satisfy
$(1 - \theta L h)|e_{n+1}| \le (1 + (1 - \theta) L h)|e_n|$ plus that defect bound, and Mathlib's
discrete Grönwall inequality in product form, `discrete_gronwall_prod_general`, with a geometric
sum gives the bound. The continuity of $f$, which the source assumes, is not needed.

## References

* [E. Süli, *Numerical Solution of Ordinary Differential Equations*][suli2022numerical]
-/

open Set Filter Topology

namespace MathlibExt.Analysis.ODE

/-- Taylor's theorem with the Lagrange remainder to order two, about a point $m$ inside $(a, b)$,
for a function $y$ of class $C^3$ on $[a, b]$: for $z \in [a, b]$ with $z \ne m$, some $\xi$
strictly between $m$ and $z$ gives
$y(z) = y(m) + (z - m) y'(m) + \frac{(z - m)^2}{2} y''(m) + \frac{(z - m)^3}{6} y'''(\xi)$. -/
private theorem exists_taylor_two {y : ℝ → ℝ} {a b m z : ℝ} (hy : ContDiffOn ℝ 3 y (Icc a b))
    (hm : m ∈ Ioo a b) (hz : z ∈ Icc a b) (hne : m ≠ z) :
    ∃ ξ ∈ uIoo m z, y z = y m + (z - m) * deriv y m + (z - m) ^ 2 / 2 * iteratedDeriv 2 y m +
      (z - m) ^ 3 / 6 * iteratedDeriv 3 y ξ := by
  have hu := uniqueDiffOn_uIcc hne
  have hsub : uIcc m z ⊆ Icc a b := uIcc_subset_Icc (Ioo_subset_Icc_self hm) hz
  have hfy : ContDiffOn ℝ 3 y (uIcc m z) := hy.mono hsub
  have hd := hfy.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num) hu
  obtain ⟨ξ, hξ, ht⟩ := taylor_mean_remainder_lagrange hne hfy.of_succ
    (hd.mono Ioo_subset_Icc_self)
  have hmA : ContDiffAt ℝ 3 y m := hy.contDiffAt (Icc_mem_nhds hm.1 hm.2)
  have atM (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ 3) :
      iteratedDerivWithin k y (uIcc m z) m = iteratedDeriv k y m :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hmA.of_le hk) left_mem_uIcc
  have hξI : ξ ∈ Ioo a b := uIoo_subset_Ioo (Ioo_subset_Icc_self hm) hz hξ
  have atξ : iteratedDerivWithin 3 y (uIcc m z) ξ = iteratedDeriv 3 y ξ :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hy.contDiffAt (Icc_mem_nhds hξI.1 hξI.2))
      (Ioo_subset_Icc_self hξ)
  refine ⟨ξ, hξ, ?_⟩
  norm_num [taylorWithinEval_succ, atM 1 (by norm_num), atM 2 (by norm_num), iteratedDeriv_one,
    atξ, smul_eq_mul, Nat.factorial] at ht
  linear_combination ht

/-- Taylor's theorem with the Lagrange remainder to order one for the derivative of $y$ within
$[a, b]$, about a point $m$ inside $(a, b)$, for $y$ of class $C^3$ on $[a, b]$: for $z \in [a, b]$
with $z \ne m$ (an endpoint included), some $\eta$ strictly between $m$ and $z$ gives
$y'(z) = y'(m) + (z - m) y''(m) + \frac{(z - m)^2}{2} y'''(\eta)$, where $y'(z)$ is the derivative
within $[a, b]$. -/
private theorem exists_taylor_one_derivWithin {y : ℝ → ℝ} {a b m z : ℝ}
    (hy : ContDiffOn ℝ 3 y (Icc a b)) (hab : a < b) (hm : m ∈ Ioo a b) (hz : z ∈ Icc a b)
    (hne : m ≠ z) :
    ∃ η ∈ uIoo m z, derivWithin y (Icc a b) z =
      deriv y m + (z - m) * iteratedDeriv 2 y m + (z - m) ^ 2 / 2 * iteratedDeriv 3 y η := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  set g := derivWithin y (Icc a b) with hg
  have hgC : ContDiffOn ℝ 2 g (Icc a b) := hy.derivWithin hU (by norm_num)
  have hu := uniqueDiffOn_uIcc hne
  have hsub : uIcc m z ⊆ Icc a b := uIcc_subset_Icc (Ioo_subset_Icc_self hm) hz
  have hgz : ContDiffOn ℝ 2 g (uIcc m z) := hgC.mono hsub
  have hd := hgz.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hu
  obtain ⟨η, hη, ht⟩ := taylor_mean_remainder_lagrange hne hgz.of_succ
    (hd.mono Ioo_subset_Icc_self)
  have hηI : η ∈ Ioo a b := uIoo_subset_Ioo (Ioo_subset_Icc_self hm) hz hη
  -- Near interior points, the derivative within `[a, b]` is the derivative.
  have heq (w : ℝ) (hw : w ∈ Ioo a b) : g =ᶠ[𝓝 w] deriv y := by
    filter_upwards [Ioo_mem_nhds hw.1 hw.2] with v hv
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hv.1 hv.2)
  have hgm : g m = deriv y m := (heq m hm).eq_of_nhds
  have atM : iteratedDerivWithin 1 g (uIcc m z) m = iteratedDeriv 2 y m := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hgC.contDiffAt (Icc_mem_nhds hm.1 hm.2)).of_le
      (by norm_num)) left_mem_uIcc, (heq m hm).iteratedDeriv_eq, ← iteratedDeriv_succ']
  have atη : iteratedDerivWithin 2 g (uIcc m z) η = iteratedDeriv 3 y η := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hgC.contDiffAt (Icc_mem_nhds hηI.1 hηI.2))
      (Ioo_subset_Icc_self hη), (heq η hηI).iteratedDeriv_eq, ← iteratedDeriv_succ']
  refine ⟨η, hη, ?_⟩
  norm_num [taylorWithinEval_succ, atM, atη, hgm, smul_eq_mul, Nat.factorial] at ht
  linear_combination ht

/-- The defect of one θ-step of a function $y$ of class $C^3$ on $[a, b]$, from $p$ to $q$ with
$a \le p < q \le b$ and $0 \le \theta \le 1$, is at most
$|\frac12 - \theta| (q - p)^2 M_2 + \frac{(q - p)^3}{6} M_3$ when $M_2$ and $M_3$ bound $|y''|$
and $|y'''|$ on $(a, b)$: that is,
$|y(q) - y(p) - (q - p)((1 - \theta) y'(p) + \theta y'(q))|$ is at most that, with the
derivatives at $p$ and $q$ taken within $[a, b]$. -/
private theorem abs_theta_defect_le {y : ℝ → ℝ} {a b p q θ M₂ M₃ : ℝ}
    (hy : ContDiffOn ℝ 3 y (Icc a b)) (hab : a < b) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b)
    (hpq : p < q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hM₂ : ∀ x ∈ Ioo a b, |iteratedDeriv 2 y x| ≤ M₂)
    (hM₃ : ∀ x ∈ Ioo a b, |iteratedDeriv 3 y x| ≤ M₃) :
    |y q - y p - (q - p) * ((1 - θ) * derivWithin y (Icc a b) p +
        θ * derivWithin y (Icc a b) q)| ≤
      |1 / 2 - θ| * (q - p) ^ 2 * M₂ + (q - p) ^ 3 / 6 * M₃ := by
  set m := (p + q) / 2 with hmdef
  have hm : m ∈ Ioo a b := ⟨by linarith [hp.1], by linarith [hq.2]⟩
  have hmq : m ≠ q := by linarith
  have hmp : m ≠ p := by linarith
  obtain ⟨ξ₁, hξ₁, e1⟩ := exists_taylor_two hy hm hq hmq
  obtain ⟨ξ₂, hξ₂, e2⟩ := exists_taylor_two hy hm hp hmp
  obtain ⟨η₁, hη₁, e3⟩ := exists_taylor_one_derivWithin hy hab hm hq hmq
  obtain ⟨η₂, hη₂, e4⟩ := exists_taylor_one_derivWithin hy hab hm hp hmp
  have hA₁ := hM₃ ξ₁ (uIoo_subset_Ioo (Ioo_subset_Icc_self hm) hq hξ₁)
  have hA₂ := hM₃ ξ₂ (uIoo_subset_Ioo (Ioo_subset_Icc_self hm) hp hξ₂)
  have hB₁ := hM₃ η₁ (uIoo_subset_Ioo (Ioo_subset_Icc_self hm) hq hη₁)
  have hB₂ := hM₃ η₂ (uIoo_subset_Ioo (Ioo_subset_Icc_self hm) hp hη₂)
  have hD := hM₂ m hm
  rw [e1, e2, e3, e4]
  set k := (q - p) / 2 with hk
  have hk0 : 0 < k := by rw [hk]; linarith
  have key : y m + (q - m) * deriv y m + (q - m) ^ 2 / 2 * iteratedDeriv 2 y m +
        (q - m) ^ 3 / 6 * iteratedDeriv 3 y ξ₁ -
      (y m + (p - m) * deriv y m + (p - m) ^ 2 / 2 * iteratedDeriv 2 y m +
        (p - m) ^ 3 / 6 * iteratedDeriv 3 y ξ₂) -
      (q - p) * ((1 - θ) * (deriv y m + (p - m) * iteratedDeriv 2 y m +
          (p - m) ^ 2 / 2 * iteratedDeriv 3 y η₂) +
        θ * (deriv y m + (q - m) * iteratedDeriv 2 y m +
          (q - m) ^ 2 / 2 * iteratedDeriv 3 y η₁)) =
      (1 / 2 - θ) * (q - p) ^ 2 * iteratedDeriv 2 y m +
        k ^ 3 / 6 * (iteratedDeriv 3 y ξ₁ + iteratedDeriv 3 y ξ₂) -
        k ^ 3 * ((1 - θ) * iteratedDeriv 3 y η₂ + θ * iteratedDeriv 3 y η₁) := by
    rw [hk, hmdef]
    ring
  rw [key]
  have h1 : |(1 / 2 - θ) * (q - p) ^ 2 * iteratedDeriv 2 y m| ≤ |1 / 2 - θ| * (q - p) ^ 2 * M₂ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (q - p))]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have h2 : |k ^ 3 / 6 * (iteratedDeriv 3 y ξ₁ + iteratedDeriv 3 y ξ₂)| ≤ k ^ 3 / 6 * (2 * M₃) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    linarith [abs_add_le (iteratedDeriv 3 y ξ₁) (iteratedDeriv 3 y ξ₂)]
  have h3 : |k ^ 3 * ((1 - θ) * iteratedDeriv 3 y η₂ + θ * iteratedDeriv 3 y η₁)| ≤ k ^ 3 * M₃ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    calc |(1 - θ) * iteratedDeriv 3 y η₂ + θ * iteratedDeriv 3 y η₁|
        ≤ |(1 - θ) * iteratedDeriv 3 y η₂| + |θ * iteratedDeriv 3 y η₁| := abs_add_le _ _
      _ = (1 - θ) * |iteratedDeriv 3 y η₂| + θ * |iteratedDeriv 3 y η₁| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
      _ ≤ (1 - θ) * M₃ + θ * M₃ := by gcongr
      _ = M₃ := by ring
  calc |(1 / 2 - θ) * (q - p) ^ 2 * iteratedDeriv 2 y m +
          k ^ 3 / 6 * (iteratedDeriv 3 y ξ₁ + iteratedDeriv 3 y ξ₂) -
          k ^ 3 * ((1 - θ) * iteratedDeriv 3 y η₂ + θ * iteratedDeriv 3 y η₁)|
      ≤ |(1 / 2 - θ) * (q - p) ^ 2 * iteratedDeriv 2 y m| +
          |k ^ 3 / 6 * (iteratedDeriv 3 y ξ₁ + iteratedDeriv 3 y ξ₂)| +
          |k ^ 3 * ((1 - θ) * iteratedDeriv 3 y η₂ + θ * iteratedDeriv 3 y η₁)| :=
        by
          rw [sub_eq_add_neg]
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg]
          exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |1 / 2 - θ| * (q - p) ^ 2 * M₂ + k ^ 3 / 6 * (2 * M₃) + k ^ 3 * M₃ :=
        add_le_add (add_le_add h1 h2) h3
    _ = |1 / 2 - θ| * (q - p) ^ 2 * M₂ + (q - p) ^ 3 / 6 * M₃ := by
        rw [hk]
        ring

/-- **Global error bound for the θ-method.** Let $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
satisfy $|f(x, a) - f(x, b)| \le L |a - b|$ for all $x \in [x_0, X]$ and all real $a, b$, with
$L > 0$, and let $y$ be of class $C^3$ on $[x_0, X]$ with $y'(x) = f(x, y(x))$ for
$x \in [x_0, X]$, the derivative taken within $[x_0, X]$. Let $0 \le \theta \le 1$, $x_0 < X$ and
$N \ge 1$, let $h = (X - x_0)/N$ and $x_n = x_0 + nh$, and let $u_0, \dots, u_N$ be computed by the
θ-method from $y_0$: $u_0 = y_0$ and
$u_{n+1} = u_n + h\big((1 - \theta) f(x_n, u_n) + \theta f(x_{n+1}, u_{n+1})\big)$ for $n < N$.
Suppose $\theta L h < 1$. Let
$M_2 = \sup_{[x_0, X]} |y''|$ and $M_3 = \sup_{[x_0, X]} |y'''|$, the derivatives taken within
$[x_0, X]$. Then the global error at the mesh point $x_n$ satisfies
$$|y(x_n) - u_n| \le |y(x_0) - y_0| \exp\Big(L\, \frac{x_n - x_0}{1 - \theta L h}\Big)
  + \frac{h}{L}\Big(\Big|\frac12 - \theta\Big| M_2 + \frac{h}{3} M_3\Big)
    \Big[\exp\Big(L\, \frac{x_n - x_0}{1 - \theta L h}\Big) - 1\Big]$$
for every $n = 0, \dots, N$, with $x_n - x_0$ written as $nh$.

Source: [E. Süli, *Numerical Solution of Ordinary Differential Equations* (§2.2, (21),
p. 9)][suli2022numerical], which states the bound with $\frac12 - \theta$ and leaves its proof
to the reader; the proof, and the absolute value, which the bound needs for $\theta > \frac12$, are
derived here. The source assumes $f$ continuous, and its Lipschitz condition (3) only on a
rectangle $|y - y_0| \le Y_M$, which its argument for $\theta = 0$ assumes the iterates do not
leave; here, as on the page, the Lipschitz condition is asked for all real values, and continuity
is not used. -/
public theorem thetaMethod_global_error_le {f : ℝ → ℝ → ℝ} {θ x₀ X L h y₀ : ℝ} {N : ℕ}
    {u : Fin (N + 1) → ℝ} {y : ℝ → ℝ}
    (hrun : MetaMathlibExt.ODE.IsThetaMethodRun f θ x₀ X N y₀ u) (hh : h = (X - x₀) / N)
    (hL : 0 < L) (hLip : ∀ x ∈ Icc x₀ X, ∀ a b : ℝ, |f x a - f x b| ≤ L * |a - b|)
    (hy : ContDiffOn ℝ 3 y (Icc x₀ X))
    (hsol : ∀ x ∈ Icc x₀ X, HasDerivWithinAt y (f x (y x)) (Icc x₀ X) x)
    (hθLh : θ * L * h < 1) (n : Fin (N + 1)) :
    |y (x₀ + n * h) - u n| ≤
      |y x₀ - y₀| * Real.exp (L * ((n : ℝ) * h / (1 - θ * L * h))) +
        h / L * (|1 / 2 - θ| *
            sSup ((fun x => |iteratedDerivWithin 2 y (Icc x₀ X) x|) '' Icc x₀ X) +
          h / 3 * sSup ((fun x => |iteratedDerivWithin 3 y (Icc x₀ X) x|) '' Icc x₀ X)) *
          (Real.exp (L * ((n : ℝ) * h / (1 - θ * L * h))) - 1) := by
  obtain ⟨hθ0, hθ1, hx₀X, hN, hu0, hstep⟩ := hrun
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hh0 : 0 < h := by rw [hh]; exact div_pos (by linarith) hNpos
  have hNh : (N : ℝ) * h = X - x₀ := by rw [hh]; field_simp
  have hU : UniqueDiffOn ℝ (Icc x₀ X) := uniqueDiffOn_Icc hx₀X
  have hmesh (k : ℕ) (hk : k ≤ N) : x₀ + k * h ∈ Icc x₀ X := by
    have hkh : (k : ℝ) * h ≤ N * h := by gcongr
    exact ⟨by nlinarith [hh0.le, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)], by linarith⟩
  set M₂ := sSup ((fun x => |iteratedDerivWithin 2 y (Icc x₀ X) x|) '' Icc x₀ X) with hM₂def
  set M₃ := sSup ((fun x => |iteratedDerivWithin 3 y (Icc x₀ X) x|) '' Icc x₀ X) with hM₃def
  have hMk (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ 3) (x : ℝ) (hx : x ∈ Ioo x₀ X) :
      |iteratedDeriv k y x| ≤
        sSup ((fun x => |iteratedDerivWithin k y (Icc x₀ X) x|) '' Icc x₀ X) := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv hU
      ((hy.contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le hk) (Ioo_subset_Icc_self hx)]
    exact le_csSup (isCompact_Icc.bddAbove_image (hy.continuousOn_iteratedDerivWithin hk hU).abs)
      ⟨x, Ioo_subset_Icc_self hx, rfl⟩
  have hM₂0 : 0 ≤ M₂ := Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact abs_nonneg _)
  have hM₃0 : 0 ≤ M₃ := Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact abs_nonneg _)
  have hderiv (x : ℝ) (hx : x ∈ Icc x₀ X) : derivWithin y (Icc x₀ X) x = f x (y x) :=
    (hsol x hx).derivWithin (hU x hx)
  set c := 1 - θ * L * h with hcdef
  have hc : 0 < c := by linarith
  set T := |1 / 2 - θ| * h ^ 2 * M₂ + h ^ 3 / 6 * M₃ with hTdef
  have hT0 : 0 ≤ T := by positivity
  set a := (1 + (1 - θ) * L * h) / c with hadef
  have ha1 : a - 1 = L * h / c := by
    rw [hadef]
    field_simp
    ring
  have ha : 1 < a := by
    have : 0 < L * h / c := by positivity
    linarith
  set b := T / c with hbdef
  -- The error sequence on `ℕ`, set to `0` past the last mesh point.
  let v : ℕ → ℝ := fun k => if hk : k ≤ N then |y (x₀ + k * h) - u ⟨k, by omega⟩| else 0
  have hv_nonneg (k : ℕ) : 0 ≤ v k := by
    simp only [v]
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  have hvstep (k : ℕ) : v (k + 1) ≤ a * v k + b := by
    by_cases hk : k + 1 ≤ N
    · have hk' : k ≤ N := by omega
      simp only [v, hk, hk', dite_true]
      have hp := hmesh k hk'
      have hq := hmesh (k + 1) hk
      have hpq : x₀ + ((k + 1 : ℕ) : ℝ) * h = x₀ + k * h + h := by push_cast; ring
      have hst := hstep ⟨k, by omega⟩
      simp only [MetaMathlibExt.ODE.IsThetaStep, smul_eq_mul, Fin.castSucc_mk, Fin.succ_mk] at hst
      rw [← hh, ← hpq] at hst
      have hdef := abs_theta_defect_le hy hx₀X hp hq (by linarith) hθ0 hθ1
        (hMk 2 (by norm_num)) (hMk 3 (by norm_num))
      rw [hderiv _ hp, hderiv _ hq, show x₀ + ((k + 1 : ℕ) : ℝ) * h - (x₀ + k * h) = h by
        push_cast; ring] at hdef
      set p := x₀ + (k : ℝ) * h with hpdef
      set q := x₀ + ((k + 1 : ℕ) : ℝ) * h with hqdef
      set u₀ := u ⟨k, by omega⟩ with hu₀
      set u₁ := u ⟨k + 1, by omega⟩ with hu₁
      have hE : y q - u₁ = (y q - y p - h * ((1 - θ) * f p (y p) + θ * f q (y q))) +
          (y p - u₀) + h * (1 - θ) * (f p (y p) - f p u₀) + h * θ * (f q (y q) - f q u₁) := by
        linear_combination (-1 : ℝ) * hst
      have hl1 := hLip p hp (y p) u₀
      have hl2 := hLip q hq (y q) u₁
      have h1θ : 0 ≤ h * (1 - θ) := mul_nonneg hh0.le (by linarith)
      have hθh : 0 ≤ h * θ := mul_nonneg hh0.le hθ0
      have hA : |h * (1 - θ) * (f p (y p) - f p u₀)| ≤ h * (1 - θ) * (L * |y p - u₀|) := by
        rw [abs_mul, abs_of_nonneg h1θ]
        exact mul_le_mul_of_nonneg_left hl1 h1θ
      have hB : |h * θ * (f q (y q) - f q u₁)| ≤ h * θ * (L * |y q - u₁|) := by
        rw [abs_mul, abs_of_nonneg hθh]
        exact mul_le_mul_of_nonneg_left hl2 hθh
      have htri : |y q - u₁| ≤ |y q - y p - h * ((1 - θ) * f p (y p) + θ * f q (y q))| +
          |y p - u₀| + |h * (1 - θ) * (f p (y p) - f p u₀)| + |h * θ * (f q (y q) - f q u₁)| := by
        rw [hE]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      have key : |y q - u₁| * c ≤ (1 + (1 - θ) * L * h) * |y p - u₀| + T := by
        rw [hcdef]
        nlinarith [htri, hdef, hA, hB]
      calc |y q - u₁| ≤ ((1 + (1 - θ) * L * h) * |y p - u₀| + T) / c := by
            rw [le_div_iff₀ hc]
            exact key
        _ = a * |y p - u₀| + b := by
            rw [hadef, hbdef]
            field_simp
    · simp only [v, hk, dite_false]
      have := hv_nonneg k
      have hb0 : 0 ≤ b := div_nonneg hT0 hc.le
      nlinarith
  -- The product form of the discrete Grönwall inequality, with constant coefficients.
  have hg : v n ≤ v 0 * a ^ (n : ℕ) + b / (a - 1) * (a ^ (n : ℕ) - 1) := by
    have h := discrete_gronwall_prod_general (n₀ := 0) (u := v) (b := fun _ => b)
      (c := fun _ => a) (fun k _ => hvstep k) (fun _ _ => by linarith) (Nat.zero_le n)
    simp only [Finset.prod_const, Nat.card_Ico, tsub_zero] at h
    have hsum : ∑ k ∈ Finset.Ico 0 (n : ℕ), b * a ^ ((n : ℕ) - (k + 1)) =
        b / (a - 1) * (a ^ (n : ℕ) - 1) := by
      rw [← Finset.mul_sum, ← Finset.range_eq_Ico]
      rw [show ∑ k ∈ Finset.range (n : ℕ), a ^ ((n : ℕ) - (k + 1)) =
          ∑ k ∈ Finset.range (n : ℕ), a ^ k from by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk => ?_
        congr 1
        have := Finset.mem_range.mp hk
        omega]
      rw [geom_sum_eq ha.ne']
      field_simp
    linarith [h, hsum.le, hsum.ge]
  have hvn : v n = |y (x₀ + n * h) - u n| := by
    simp [v, Nat.lt_succ_iff.mp n.isLt]
  have hv0 : v 0 = |y x₀ - y₀| := by
    simp [v, ← hu0]
  rw [hvn, hv0] at hg
  have hB : b / (a - 1) = h / L * (|1 / 2 - θ| * M₂ + h / 6 * M₃) := by
    rw [hbdef, ha1, hTdef]
    field_simp
  have hexp : a ^ (n : ℕ) ≤ Real.exp (L * ((n : ℝ) * h / (1 - θ * L * h))) := by
    have h1 : a ≤ Real.exp (a - 1) := by linarith [Real.add_one_le_exp (a - 1)]
    calc a ^ (n : ℕ) ≤ Real.exp (a - 1) ^ (n : ℕ) := pow_le_pow_left₀ (by linarith) h1 _
      _ = Real.exp ((n : ℕ) * (a - 1)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (L * ((n : ℝ) * h / (1 - θ * L * h))) := by
          rw [ha1, hcdef]
          congr 1
          ring
  have hpow1 : 1 ≤ a ^ (n : ℕ) := one_le_pow₀ ha.le
  have hcoef : 0 ≤ h / L * (|1 / 2 - θ| * M₂ + h / 6 * M₃) := by positivity
  calc |y (x₀ + n * h) - u n|
      ≤ |y x₀ - y₀| * a ^ (n : ℕ) + h / L * (|1 / 2 - θ| * M₂ + h / 6 * M₃) *
          (a ^ (n : ℕ) - 1) := by rw [← hB]; exact hg
    _ ≤ |y x₀ - y₀| * Real.exp (L * ((n : ℝ) * h / (1 - θ * L * h))) +
          h / L * (|1 / 2 - θ| * M₂ + h / 6 * M₃) *
            (Real.exp (L * ((n : ℝ) * h / (1 - θ * L * h))) - 1) := by
        gcongr
    _ ≤ |y x₀ - y₀| * Real.exp (L * ((n : ℝ) * h / (1 - θ * L * h))) +
          h / L * (|1 / 2 - θ| * M₂ + h / 3 * M₃) *
            (Real.exp (L * ((n : ℝ) * h / (1 - θ * L * h))) - 1) := by
        have he1 : 0 ≤ Real.exp (L * ((n : ℝ) * h / (1 - θ * L * h))) - 1 := by linarith
        gcongr
        linarith

end MathlibExt.Analysis.ODE
