/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Passage from palette estimates to the five-sixths limit

The lower bound starts at four vertices. An eventual upper bound may use any feasible palette,
not necessarily a minimum one; the infimum supplies the corresponding bound on the minimum.
-/

@[expose] public section

namespace FourFiveColouring

namespace PaletteLimit

open Filter

/-- **Passing from feasible palettes to a limit.** Write $f(n)$ for the infimum over palette sizes
satisfying a predicate. Suppose $5(n-1)\leq6f(n)$ for $n\geq4$ and that, for every $\delta>0$,
eventually some feasible $k\leq(5/6+\delta)n$ exists. Then $f(n)/n\to5/6$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§1, equation (2))][joosMubayi2024] for the application; the formulation here is derived. -/
theorem of_eventual_upper (P : ℕ → ℕ → Prop)
    (hlow : ∀ n ≥ 4, 5 * (n - 1) ≤ 6 * sInf {k : ℕ | P n k})
    (hupper : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, P n k ∧ (k:ℝ) ≤ (5 / 6 + δ) * n) :
    Tendsto (fun n : ℕ => ((sInf {k : ℕ | P n k} : ℕ) : ℝ) / n) atTop (nhds (5 / 6)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop (max N 4), hupper (ε / 2) (by linarith)] with n hn hup
  obtain ⟨k,hk,hupper'⟩ := hup
  have hn₄ : 4 ≤ n := (le_max_right _ _).trans hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hεn : 1 < (n:ℝ) * ε := (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast hnN))
  have hmin : sInf {k : ℕ | P n k} ≤ k := Nat.sInf_le hk
  have hmin' : ((sInf {k : ℕ | P n k} : ℕ) : ℝ) ≤ k := by exact_mod_cast hmin
  have hlo : (5:ℝ) * ((n:ℝ) - 1) ≤ 6 * ((sInf {k : ℕ | P n k} : ℕ) : ℝ) := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hlow n hn₄
  rw [Real.dist_eq,abs_lt]
  constructor
  · apply lt_sub_iff_add_lt.mpr
    apply (lt_div_iff₀ hn₀).mpr
    nlinarith only [hlo,hεn]
  · apply sub_lt_iff_lt_add.mpr
    apply (div_lt_iff₀ hn₀).mpr
    nlinarith only [hupper', hmin', hεn]

end PaletteLimit

end FourFiveColouring
