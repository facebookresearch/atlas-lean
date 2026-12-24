/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.PartialMigrationEggPools
public import MathlibExt.Dynamics.FixedPointStability

/-!
# Wanted: nonsingular threshold dynamics of density-dependent partial-migration models

Wanted statements: nonsingular variants of Theorems 3.6, 3.7 and 3.8 of Mohapatra, Ohms, Lytle and
De Leenheer for the density-dependent stage-structured models of
`Domains.Biology.Ecology.PartialMigrationEggPools` (an isolated life history, and migrants and
residents coupled through one or two egg pools), under the added condition `t_n(0) < 1` on the last
stage of every life history, which makes `I - T` at the origin nonsingular. Each states that if the
reproduction number of the linearization at the origin is below `1`, the origin is the only
nonnegative fixed point, Lyapunov stable and attracting every nonnegative orbit, and if it is above
`1`, a unique fixed point with all coordinates positive is Lyapunov stable and attracts every
nonzero nonnegative orbit. The (A1) of Mohapatra, Ohms, Lytle and De Leenheer allows `t_n(0) = 1`;
that case is excluded here.

States lie in the nonnegative orthant, with the sup distance; stability is relative to the
nonnegative orthant, as in `MathlibExt.Dynamics.FixedPointStability`. "Strongly sublinear on `ℝ₊`"
for `s(x) = x t(x)` is Definition 3.2 of Mohapatra, Ohms, Lytle and De Leenheer for maps of one
variable: `λ s(x) < s(λ x)` for `0 < λ < 1` and `x > 0`.

## References

* [A. Mohapatra, H. A. Ohms, D. A. Lytle and P. De Leenheer, *Population models with partial
  migration* (§3)][mohapatra2015partialmigration]
-/

public section

open Set Filter Topology MathlibExt.Dynamics.FixedPointStability
  Domains.Biology.Ecology.PartialMigrationEggPools

namespace WantedExt.Biology.Ecology.PartialMigrationEggPoolsWanted

/-- **Threshold dynamics of a Leslie-type population, nonsingular case.** Let $n$ stages have
fecundities $f_1, \dots, f_n$ with $f_1 = 0$ (the first stage does not reproduce) and with
$f_j \ge 0$ and $f_n > 0$ (A3), so $n \ge 2$, and transition functions $t_1, \dots, t_n$ satisfying
(A1)–(A2): each $t_i$ is continuously differentiable on $\mathbb{R}_+ = [0, \infty)$, takes values
in $(0, 1]$ there and is strictly decreasing there, and $s_i(x) = x \, t_i(x)$ is strictly
increasing and bounded above on $\mathbb{R}_+$. Let the last stage satisfy $t_n(0) < 1$, so that
$I - T$ below is invertible, and let every $s_i$ be strongly sublinear on $\mathbb{R}_+$:
$\lambda s_i(x) < s_i(\lambda x)$ for $0 < \lambda < 1$ and $x > 0$. Consider the map
$x \mapsto A(x) x$ of $\mathbb{R}^n_+$, where $A(x)$ has first row $(f_1, \dots, f_n)$, the entry
$t_i(x_i)$ in position $(i + 1, i)$ for $i < n$ and $t_n(x_n)$ in position $(n, n)$, and let
$R_0 = \rho(F (I - T)^{-1})$ be the basic reproduction number of its linearization $A(0)$ at the
origin, for the fecundity part $F$, the transition part $T$ and the spectral radius $\rho$. If
$R_0 < 1$, the origin is the only fixed point of the map in $\mathbb{R}^n_+$, it is Lyapunov stable
relative to $\mathbb{R}^n_+$, and every orbit starting in $\mathbb{R}^n_+$ converges to it. If
$R_0 > 1$, the map has a fixed point $q$ with all coordinates positive, the only fixed point with
all coordinates positive, $q$ is Lyapunov stable relative to $\mathbb{R}^n_+$, and every orbit
starting at a nonzero point of $\mathbb{R}^n_+$ converges to $q$.

Source: a variant, under the added condition $t_n(0) < 1$, of [A. Mohapatra, H. A. Ohms, D. A.
Lytle and P. De Leenheer, *Population models with partial migration* (§3.2, Theorem 3.6,
p. 8)][mohapatra2015partialmigration], which the authors state under (A1)–(A3); their (A1) allows
$t_n(0) = 1$. -/
public theorem_wanted stageMap_threshold {k : ℕ} {f : Fin (k + 1) → ℝ}
    {t : Fin (k + 1) → ℝ → ℝ} (ht : SurvivalAssumptions t) (htn : t (Fin.last k) 0 < 1)
    (hf0 : f 0 = 0) (hf : 0 ≤ f) (hfn : 0 < f (Fin.last k))
    (hsub : ∀ i, ∀ c ∈ Ioo (0 : ℝ) 1, ∀ x, 0 < x → c * (x * t i x) < c * x * t i (c * x)) :
    (reproductionNumber f (fun i => t i 0) < 1 →
      (∀ x ∈ Ici (0 : Fin (k + 1) → ℝ), stageMap f t x = x → x = 0) ∧
        IsLyapunovStableOn (stageMap f t) (Ici 0) 0 ∧
        ∀ x ∈ Ici (0 : Fin (k + 1) → ℝ),
          Tendsto (fun j => (stageMap f t)^[j] x) atTop (𝓝 0)) ∧
    (1 < reproductionNumber f (fun i => t i 0) →
      ∃ q : Fin (k + 1) → ℝ, (∀ i, 0 < q i) ∧ stageMap f t q = q ∧
        (∀ q' : Fin (k + 1) → ℝ, (∀ i, 0 < q' i) → stageMap f t q' = q' → q' = q) ∧
        IsLyapunovStableOn (stageMap f t) (Ici 0) q ∧
        ∀ x ∈ Ici (0 : Fin (k + 1) → ℝ), x ≠ 0 →
          Tendsto (fun j => (stageMap f t)^[j] x) atTop (𝓝 q))

/-- **Threshold dynamics with a single egg pool, nonsingular case.** Let a migrant life history with
$n$ stages and a resident one with $m$ stages each have fecundities with $f_1 = 0$ (the first stage
does not reproduce) and with $f_j \ge 0$ and $f_n > 0$ (A3), so $n, m \ge 2$, and transition
functions $t_i$ satisfying (A1)–(A2): each $t_i$ is continuously differentiable on
$\mathbb{R}_+ = [0, \infty)$, with values in $(0, 1]$ there and strictly decreasing there, with
$s_i(x) = x \, t_i(x)$ strictly increasing and bounded above on $\mathbb{R}_+$. Let the last stages
satisfy $t^s_n(0) < 1$ and $t^r_m(0) < 1$, so that $I - T_1$ below is invertible, let every $s^s_i$
and $s^r_j$ be strongly sublinear on $\mathbb{R}_+$ ($\lambda s(x) < s(\lambda x)$ for
$0 < \lambda < 1$ and $x > 0$), and let $0 < \phi < 1$. Consider the map $X \mapsto A_1(X) X$ of the
nonnegative states of the common egg pool, the migrant stages $2, \dots, n$ and the resident stages
$2, \dots, m$, where $A_1(X)$ has first row $(0, f^s_2, \dots, f^s_n, f^r_2, \dots, f^r_m)$, entries
$\phi t^s_1(x)$ and $(1 - \phi) t^r_1(x)$ from the egg pool, of density $x$, to migrant and resident
stage $2$, and within each life history the entry $t_i(y)$ from stage $i \ge 2$, of density $y$, to
stage $i + 1$ and $t_n(y)$ for the last stage on the diagonal. Let
$R^{c1}_0 = \rho(F_1 (I - T_1)^{-1})$ be the reproduction number of its linearization $A_1(0)$ at
the origin, for its fecundity part $F_1$, its transition part $T_1$ and the spectral radius $\rho$.
If $R^{c1}_0 < 1$, the origin is the only nonnegative fixed point, it is Lyapunov stable relative to
the nonnegative states, and every nonnegative orbit converges to it. If $R^{c1}_0 > 1$, there is a
fixed point $q$ with all coordinates positive, the only one, $q$ is Lyapunov stable relative to the
nonnegative states, and every orbit starting at a nonzero nonnegative state converges to $q$.

Source: a variant, under the added conditions $t^s_n(0) < 1$ and $t^r_m(0) < 1$, of [A. Mohapatra,
H. A. Ohms, D. A. Lytle and P. De Leenheer, *Population models with partial migration* (§3.3,
Theorem 3.7, p. 9)][mohapatra2015partialmigration], which the authors state under (A1)–(A3) for both
life histories; their (A1) allows $t_n(0) = 1$. -/
public theorem_wanted singlePoolMap_threshold {k l : ℕ} {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1)
    {fs : Fin (k + 1) → ℝ} {ts : Fin (k + 1) → ℝ → ℝ} {fr : Fin (l + 1) → ℝ}
    {tr : Fin (l + 1) → ℝ → ℝ} (hts : SurvivalAssumptions ts) (htsn : ts (Fin.last k) 0 < 1)
    (hfs0 : fs 0 = 0) (hfs : 0 ≤ fs) (hfsn : 0 < fs (Fin.last k)) (htr : SurvivalAssumptions tr)
    (htrm : tr (Fin.last l) 0 < 1) (hfr0 : fr 0 = 0) (hfr : 0 ≤ fr) (hfrm : 0 < fr (Fin.last l))
    (hsubs : ∀ i, ∀ c ∈ Ioo (0 : ℝ) 1, ∀ x, 0 < x → c * (x * ts i x) < c * x * ts i (c * x))
    (hsubr : ∀ j, ∀ c ∈ Ioo (0 : ℝ) 1, ∀ x, 0 < x → c * (x * tr j x) < c * x * tr j (c * x)) :
    (singlePoolReproductionNumber φ fs (fun i => ts i 0) fr (fun j => tr j 0) < 1 →
      (∀ X ∈ Ici (0 : Fin (k + 1) ⊕ Fin l → ℝ), singlePoolMap φ fs ts fr tr X = X → X = 0) ∧
        IsLyapunovStableOn (singlePoolMap φ fs ts fr tr) (Ici 0) 0 ∧
        ∀ X ∈ Ici (0 : Fin (k + 1) ⊕ Fin l → ℝ),
          Tendsto (fun j => (singlePoolMap φ fs ts fr tr)^[j] X) atTop (𝓝 0)) ∧
    (1 < singlePoolReproductionNumber φ fs (fun i => ts i 0) fr (fun j => tr j 0) →
      ∃ q : Fin (k + 1) ⊕ Fin l → ℝ, (∀ i, 0 < q i) ∧ singlePoolMap φ fs ts fr tr q = q ∧
        (∀ q' : Fin (k + 1) ⊕ Fin l → ℝ, (∀ i, 0 < q' i) → singlePoolMap φ fs ts fr tr q' = q' →
          q' = q) ∧
        IsLyapunovStableOn (singlePoolMap φ fs ts fr tr) (Ici 0) q ∧
        ∀ X ∈ Ici (0 : Fin (k + 1) ⊕ Fin l → ℝ), X ≠ 0 →
          Tendsto (fun j => (singlePoolMap φ fs ts fr tr)^[j] X) atTop (𝓝 q))

/-- **Threshold dynamics with two egg pools, nonsingular case.** Let a migrant life history with $n$
stages and a resident one with $m$ stages each have fecundities with $f_1 = 0$ (the first stage does
not reproduce) and with $f_j \ge 0$ and $f_n > 0$ (A3), so $n, m \ge 2$, and transition functions
$t_i$ satisfying (A1)–(A2): each $t_i$ is continuously differentiable on
$\mathbb{R}_+ = [0, \infty)$, with values in $(0, 1]$ there and strictly decreasing there, with
$s_i(x) = x \, t_i(x)$ strictly increasing and bounded above on $\mathbb{R}_+$. Let the last stages
satisfy $t^s_n(0) < 1$ and $t^r_m(0) < 1$, so that $I - T_2$ below is invertible, let every $s^s_i$
and $s^r_j$ be strongly sublinear on $\mathbb{R}_+$ ($\lambda s(x) < s(\lambda x)$ for
$0 < \lambda < 1$ and $x > 0$), and let $0 < \phi_s < 1$ and $0 < \phi_r < 1$. Consider the map
$X \mapsto A_2(X) X$ of the nonnegative states of the $n + m$ stages, the first migrant stage being
the pool of eggs that become migrants and the first resident stage that of eggs that become
residents, where $A_2(X)$ has migrant-pool row
$(\phi_s f^s_1, \dots, \phi_s f^s_n, (1 - \phi_r) f^r_1, \dots, (1 - \phi_r) f^r_m)$, resident-pool
row $((1 - \phi_s) f^s_1, \dots, (1 - \phi_s) f^s_n, \phi_r f^r_1, \dots, \phi_r f^r_m)$, and within
each life history the entry $t_i(y)$ from stage $i$, of density $y$, to stage $i + 1$ and $t_n(y)$
for the last stage on the diagonal. Let $R^{c2}_0 = \rho(F_2 (I - T_2)^{-1})$ be the reproduction
number of its linearization $A_2(0)$ at the origin, for its fecundity part $F_2$, its transition
part $T_2$ and the spectral radius $\rho$. If $R^{c2}_0 < 1$, the origin is the only nonnegative
fixed point, it is Lyapunov stable relative to the nonnegative states, and every nonnegative orbit
converges to it. If $R^{c2}_0 > 1$, there is a fixed point $q$ with all coordinates positive, the
only one, $q$ is Lyapunov stable relative to the nonnegative states, and every orbit starting at a
nonzero nonnegative state converges to $q$.

Source: a variant, under the added conditions $t^s_n(0) < 1$ and $t^r_m(0) < 1$, of [A. Mohapatra,
H. A. Ohms, D. A. Lytle and P. De Leenheer, *Population models with partial migration* (§3.4,
Theorem 3.8, p. 10)][mohapatra2015partialmigration], which the authors state under (A1)–(A3) for
both life histories; their (A1) allows $t_n(0) = 1$. -/
public theorem_wanted twoPoolMap_threshold {k l : ℕ} {φs φr : ℝ} (hφs : φs ∈ Ioo (0 : ℝ) 1)
    (hφr : φr ∈ Ioo (0 : ℝ) 1) {fs : Fin (k + 1) → ℝ} {ts : Fin (k + 1) → ℝ → ℝ}
    {fr : Fin (l + 1) → ℝ} {tr : Fin (l + 1) → ℝ → ℝ} (hts : SurvivalAssumptions ts)
    (htsn : ts (Fin.last k) 0 < 1) (hfs0 : fs 0 = 0) (hfs : 0 ≤ fs) (hfsn : 0 < fs (Fin.last k))
    (htr : SurvivalAssumptions tr) (htrm : tr (Fin.last l) 0 < 1) (hfr0 : fr 0 = 0) (hfr : 0 ≤ fr)
    (hfrm : 0 < fr (Fin.last l))
    (hsubs : ∀ i, ∀ c ∈ Ioo (0 : ℝ) 1, ∀ x, 0 < x → c * (x * ts i x) < c * x * ts i (c * x))
    (hsubr : ∀ j, ∀ c ∈ Ioo (0 : ℝ) 1, ∀ x, 0 < x → c * (x * tr j x) < c * x * tr j (c * x)) :
    (twoPoolReproductionNumber φs φr fs (fun i => ts i 0) fr (fun j => tr j 0) < 1 →
      (∀ X ∈ Ici (0 : Fin (k + 1) ⊕ Fin (l + 1) → ℝ), twoPoolMap φs φr fs ts fr tr X = X →
          X = 0) ∧
        IsLyapunovStableOn (twoPoolMap φs φr fs ts fr tr) (Ici 0) 0 ∧
        ∀ X ∈ Ici (0 : Fin (k + 1) ⊕ Fin (l + 1) → ℝ),
          Tendsto (fun j => (twoPoolMap φs φr fs ts fr tr)^[j] X) atTop (𝓝 0)) ∧
    (1 < twoPoolReproductionNumber φs φr fs (fun i => ts i 0) fr (fun j => tr j 0) →
      ∃ q : Fin (k + 1) ⊕ Fin (l + 1) → ℝ, (∀ i, 0 < q i) ∧
        twoPoolMap φs φr fs ts fr tr q = q ∧
        (∀ q' : Fin (k + 1) ⊕ Fin (l + 1) → ℝ, (∀ i, 0 < q' i) →
          twoPoolMap φs φr fs ts fr tr q' = q' → q' = q) ∧
        IsLyapunovStableOn (twoPoolMap φs φr fs ts fr tr) (Ici 0) q ∧
        ∀ X ∈ Ici (0 : Fin (k + 1) ⊕ Fin (l + 1) → ℝ), X ≠ 0 →
          Tendsto (fun j => (twoPoolMap φs φr fs ts fr tr)^[j] X) atTop (𝓝 q))

end WantedExt.Biology.Ecology.PartialMigrationEggPoolsWanted
