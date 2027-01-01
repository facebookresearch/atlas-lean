/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.MatingPreferenceTwoPatch
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.Real.Sqrt

/-!
# Equilibria and convergence in the two-patch mating-preference model (wanted)

Three claims of the repository page on the two-patch mating-preference model, in which two types
`A` and `a` differ only in mating preference
(`Domains.Biology.PopulationGenetics.MatingPreferenceTwoPatch.Params.field`, on the state
`(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})`):

* `noPreference_equilibria`: without preference (`β = 1`), the nonzero nonnegative equilibria are
  the four states with a single type in a single patch and the points of two segments;
* `noPreference_tendsto`: without preference, the solution from
  `(w - x, x, x, w - x)` converges to the point `(ζ - ζ x / w, ζ x / w, ζ x / w, ζ - ζ x / w)` of
  the line of equilibria, so the limit depends on the initial condition; for `0 < x < w` isolation
  does not occur;
* `tendsto_isolated`: for `β > 1` and a migration rate `p` below the threshold `p₀`, every
  solution from the region `D` in which type `A` is in the majority in patch 1 and type `a` in
  patch 2 converges to the isolated state `(ζ, 0, 0, ζ)`, and the subset `K_p` of `D` on which both
  patch totals lie in a given interval is invariant.

## Implementation notes

* The trajectories are the forward solutions (`MathlibExt.Analysis.ODE.IsForwardSolution`) of
  `z' = F(z)`, with `F` the field of the model.
* The densities are nonnegative on the page. The statement reads "starting in `D`" as
  starting at a nonnegative state of `D`, and the segment start `(w - x, x, x, w - x)` as having
  `w > 0` and `0 ≤ x ≤ w`.
* The page also states that the convergence to `(ζ, 0, 0, ζ)` is exponentially fast from `K_p`,
  with constants `k₁` and `k₂`; it does not say whether they may depend on the initial condition,
  and that bound is not stated here.

## References

* [C. Coron, M. Costa, H. Leman and C. Smadi, *A stochastic model for speciation by mating
  preferences* (Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1, in the
  numbering of the preprint arXiv:1603.01027)][coron2018stochastic] (not read; unverified)
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.MatingPreferenceTwoPatchWanted

open Domains.Biology.PopulationGenetics.MatingPreferenceTwoPatch
open MathlibExt.Analysis.ODE (IsForwardSolution)
open Filter Topology

/-- **Nonnegative equilibria of the two-patch mating-preference model without preference.** Let
$(b, \beta, d, c, p)$ be a parameter set with $b > 0$, $\beta = 1$, $0 \le d < b$, $c > 0$ and
$p > 0$, and let $\zeta = (b - d)/c$. The repository page states that the nonzero states
$(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})$ with nonnegative coordinates at which the two-patch
mating-preference field vanishes are exactly the four states with a single type in a single patch,
$(\zeta, 0, 0, 0)$, $(0, \zeta, 0, 0)$, $(0, 0, \zeta, 0)$ and $(0, 0, 0, \zeta)$, and the points of
the two segments $\{(\zeta - x, x, x, \zeta - x) : 0 \le x \le \zeta\}$ and
$\{(\zeta - x, x, \zeta - x, x) : 0 \le x \le \zeta\}$.

Source: as stated on the repository page `graph/roadmap/Biology/population-genetics/`
`selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/`
`speciation-by-mating-preference/`
`equilibria-and-isolation-in-the-two-patch-mating-preference-model.md`,
which credits [C. Coron, M. Costa, H. Leman and C. Smadi, *A stochastic model for speciation by
mating preferences* (Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1,
in the numbering of the preprint arXiv:1603.01027)][coron2018stochastic] (not read;
unverified). -/
theorem_wanted noPreference_equilibria {P : Params} (hP : P.Admissible) (hβ : P.β = 1) :
    {y : Fin 4 → ℝ | 0 ≤ y ∧ y ≠ 0 ∧ P.field y = 0} =
      ({![P.zeta, 0, 0, 0], ![0, P.zeta, 0, 0], ![0, 0, P.zeta, 0], ![0, 0, 0, P.zeta]} ∪
        (fun x => ![P.zeta - x, x, x, P.zeta - x]) '' Set.Icc 0 P.zeta) ∪
        (fun x => ![P.zeta - x, x, P.zeta - x, x]) '' Set.Icc 0 P.zeta

/-- **Convergence to the lines of equilibria without mating preference.** Let $(b, \beta, d, c, p)$
be a parameter set with $b > 0$, $\beta = 1$, $0 \le d < b$, $c > 0$ and $p > 0$, let
$\zeta = (b - d)/c$, and let $w$ and $x$ be real numbers. The repository page states that the
solution of the two-patch mating-preference model whose state $(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})$
starts at $(w - x, x, x, w - x)$ converges, as $t \to \infty$, to
$(\zeta - \zeta x/w, \zeta x/w, \zeta x/w, \zeta - \zeta x/w)$, and adds that the types then do not
become isolated and that the limit depends on the initial condition.

The following readings are introduced here. The page does not restrict $w$ and $x$; the statement
takes $w > 0$ and $0 \le x \le w$, so that the densities start nonnegative, and makes the claim for
every forward solution with that initial state. The page's remark that the types do not become
isolated is restricted here to $0 < x < w$, where every coordinate of the limit is positive; at
$x = 0$ and $x = w$ the limit is the isolated state $(\zeta, 0, 0, \zeta)$, respectively
$(0, \zeta, \zeta, 0)$.

Source: as stated on the repository page `graph/roadmap/Biology/population-genetics/`
`selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/`
`speciation-by-mating-preference/`
`equilibria-and-isolation-in-the-two-patch-mating-preference-model.md`,
which credits [C. Coron, M. Costa, H. Leman and C. Smadi, *A stochastic model for speciation by
mating preferences* (Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1,
in the numbering of the preprint arXiv:1603.01027)][coron2018stochastic] (not read;
unverified). -/
theorem_wanted noPreference_tendsto {P : Params} (hP : P.Admissible) (hβ : P.β = 1) {w x : ℝ}
    (hw : 0 < w) (hx₀ : 0 ≤ x) (hxw : x ≤ w) {z : ℝ → Fin 4 → ℝ}
    (hz : IsForwardSolution P.field z) (h₀ : z 0 = ![w - x, x, x, w - x]) :
    Tendsto z atTop
      (𝓝 ![P.zeta - P.zeta * x / w, P.zeta * x / w, P.zeta * x / w, P.zeta - P.zeta * x / w])

/-- **Convergence to reproductive isolation in the two-patch mating-preference model.** Let
$(b, \beta, d, c, p)$ be a parameter set with $b > 0$, $\beta > 1$, $0 \le d < b$, $c > 0$ and
$p > 0$, let $\zeta = (\beta b - d)/c$, and assume

$$p < p_0 = \frac{\sqrt{b(\beta - 1)\,[\,b(3\beta + 1) - 4d\,]} - b(\beta - 1)}{2}.$$

Let $D$ be the set of states $(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})$ with nonnegative coordinates,
$z_{A,1} > z_{a,1}$ and $z_{a,2} > z_{A,2}$ (type $A$ is in the majority in patch 1, type $a$ in
patch 2), and $K_p$ the set of states of $D$ whose patch totals $z_{A,1} + z_{a,1}$ and
$z_{A,2} + z_{a,2}$ both lie in $[(b(\beta + 1) - 2d - p)/(2c), (2b\beta - 2d + p)/(2c)]$. The
repository page states that:

1. every solution of the two-patch mating-preference model that starts in $D$ converges, as
   $t \to \infty$, to the isolated state $(\zeta, 0, 0, \zeta)$;
2. $K_p$ is invariant: every solution that starts in $K_p$ stays in $K_p$ for all $t \ge 0$.

The following readings are introduced here. The page takes the densities nonnegative and writes
$D$ by the two inequalities; the statement includes the nonnegativity in $D$, and makes both claims
for the forward solutions. The page also states that the convergence is exponentially fast from
$K_p$, $\lVert z(t) - (\zeta, 0, 0, \zeta) \rVert \le k_1 e^{-k_2 t}$, without saying whether $k_1$
and $k_2$ may depend on the initial condition; that bound is not stated here.

Source: as stated on the repository page `graph/roadmap/Biology/population-genetics/`
`selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/`
`speciation-by-mating-preference/`
`equilibria-and-isolation-in-the-two-patch-mating-preference-model.md`,
which credits [C. Coron, M. Costa, H. Leman and C. Smadi, *A stochastic model for speciation by
mating preferences* (Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1,
in the numbering of the preprint arXiv:1603.01027)][coron2018stochastic] (not read;
unverified). -/
theorem_wanted tendsto_isolated {P : Params} (hP : P.Admissible) (hβ : 1 < P.β)
    (hp : P.p < (√(P.b * (P.β - 1) * (P.b * (3 * P.β + 1) - 4 * P.d)) - P.b * (P.β - 1)) / 2) :
    (∀ z : ℝ → Fin 4 → ℝ, IsForwardSolution P.field z → 0 ≤ z 0 → z 0 1 < z 0 0 →
        z 0 2 < z 0 3 → Tendsto z atTop (𝓝 ![P.zeta, 0, 0, P.zeta])) ∧
      ∀ z : ℝ → Fin 4 → ℝ, IsForwardSolution P.field z →
        z 0 ∈ {y : Fin 4 → ℝ | 0 ≤ y ∧ y 1 < y 0 ∧ y 2 < y 3 ∧
          y 0 + y 1 ∈ Set.Icc ((P.b * (P.β + 1) - 2 * P.d - P.p) / (2 * P.c))
            ((2 * P.b * P.β - 2 * P.d + P.p) / (2 * P.c)) ∧
          y 2 + y 3 ∈ Set.Icc ((P.b * (P.β + 1) - 2 * P.d - P.p) / (2 * P.c))
            ((2 * P.b * P.β - 2 * P.d + P.p) / (2 * P.c))} →
        ∀ t, 0 ≤ t → z t ∈ {y : Fin 4 → ℝ | 0 ≤ y ∧ y 1 < y 0 ∧ y 2 < y 3 ∧
          y 0 + y 1 ∈ Set.Icc ((P.b * (P.β + 1) - 2 * P.d - P.p) / (2 * P.c))
            ((2 * P.b * P.β - 2 * P.d + P.p) / (2 * P.c)) ∧
          y 2 + y 3 ∈ Set.Icc ((P.b * (P.β + 1) - 2 * P.d - P.p) / (2 * P.c))
            ((2 * P.b * P.β - 2 * P.d + P.p) / (2 * P.c))}

end WantedExt.Biology.PopulationGenetics.MatingPreferenceTwoPatchWanted
