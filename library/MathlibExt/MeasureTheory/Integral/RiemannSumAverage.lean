/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Integral.TorusRiemannSums

/-!
# Lower bounds on averaged Riemann sums pass to the integrals

Let `f_1, …, f_s` be continuous real functions on the torus `(ℝ / ℤ)ᵈ`, written
`UnitAddTorus (Fin d)`, with its Haar measure of total mass `1`, and let `a, X` be real numbers. If
the averages of their Riemann sums over the grids `I_N = {0, 1, …, N - 1}ᵈ` satisfy

`(1 / s) ∑_l N⁻ᵈ ∑_{i ∈ I_N} f_l(i / N) ≥ a (1 - ε_N) - X ε_N`

for all large `N`, with `ε_N → 0`, then `a ≤ (1 / s) ∑_l ∫ f_l`
(`UnitAddTorus.le_average_integral_of_riemannSum_lower_bound`).

This is the limit argument of Gaudron and Rémond in the proof of Bost's inequality for the
truncated logarithm: there `d = 2g`, the `f_l` are the truncated logarithms `f_{X, σ}` of the
normalized theta functions, one for each complex embedding `σ` of the number field, and
`ε_N = t_N / N^{2g}` is the proportion of the `N`-torsion points that lie on the theta divisor,
which tends to `0`.

## Proof

By `UnitAddTorus.tendsto_riemannSum`, each Riemann sum `N⁻ᵈ ∑_{i ∈ I_N} f_l(i / N)` tends to
`∫ f_l`, so the right-hand side tends to `(1 / s) ∑_l ∫ f_l`, while the left-hand side tends to
`a (1 - 0) - X · 0 = a`; limits preserve the inequality. (Gaudron and Rémond fix `ε > 0` and use a
common `N₀` for the finitely many functions, as in
`UnitAddTorus.eventually_riemannSum_le_integral_add`, then let `N → ∞` and `ε → 0`; the limit of
the average gives the same bound directly.)

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Théorème 8.1, p. 399.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace UnitAddTorus

/-- **Lower bounds on averaged Riemann sums with a vanishing exceptional proportion bound the
averaged integrals.** Let `f_l`, for `l` in a finite set of `s` elements, be continuous real
functions on the torus `(ℝ / ℤ)ᵈ` with its Haar measure of total mass `1`, let `a, X ∈ ℝ`, and let
`ε_N → 0`. If for all large `N`
`a (1 - ε_N) - X ε_N ≤ (1 / s) ∑_l N⁻ᵈ ∑_{i ∈ {0, …, N - 1}ᵈ} f_l(i / N)`, then
`a ≤ (1 / s) ∑_l ∫ f_l`.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Théorème 8.1, p. 399. -/
public theorem le_average_integral_of_riemannSum_lower_bound {d : ℕ} {ι : Type*}
    [Fintype ι] (f : ι → UnitAddTorus (Fin d) → ℝ) (hf : ∀ l, Continuous (f l)) (a X : ℝ)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ N : ℕ in atTop, a * (1 - ε N) - X * ε N ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ l, ((N : ℝ) ^ d)⁻¹ *
        ∑ i : Fin d → Fin N, f l (fun k => (((i k : ℕ) / N : ℝ) : UnitAddCircle))) :
    a ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ l, ∫ u, f l u := by
  have hR : ∀ l, Tendsto (fun N : ℕ => ((N : ℝ) ^ d)⁻¹ *
      ∑ i : Fin d → Fin N, f l (fun k => (((i k : ℕ) / N : ℝ) : UnitAddCircle)))
      atTop (𝓝 (∫ u, f l u)) := fun l => by
    simpa only [smul_eq_mul] using tendsto_riemannSum (f l) (hf l)
  have hRHS := (tendsto_const_nhds (x := (Fintype.card ι : ℝ)⁻¹)).mul
    (tendsto_finsetSum Finset.univ fun l _ => hR l)
  have hLHS : Tendsto (fun N => a * (1 - ε N) - X * ε N) atTop (𝓝 (a * (1 - 0) - X * 0)) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub hε)).sub (tendsto_const_nhds.mul hε)
  have := le_of_tendsto_of_tendsto hLHS hRHS h
  simpa using this

end UnitAddTorus
