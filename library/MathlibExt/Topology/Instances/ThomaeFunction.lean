/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# The Dirichlet and Thomae functions

Both vanish on the irrational numbers. The rational values of the Dirichlet function are
constant, while those of the Thomae function decay with the reduced denominator.
-/

@[expose] public section

open Filter Set Topology

namespace Real

/-- **Dirichlet function.** The value at a real argument is $1$ when the argument belongs to
$\mathbb Q$ and $0$ otherwise.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §3.2,
Example 3.2.11, p. 126. -/
noncomputable def dirichletFunction (x : ℝ) : ℝ := by
  classical
  exact if Irrational x then 0 else 1

private theorem continuousAt_eq_of_dense_const {f : ℝ → ℝ} {c a : ℝ} {s : Set ℝ}
    (hc : ContinuousAt f c) (hs : Dense s) (heq : EqOn f (fun _ => a) s) : f c = a := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (hs c)
  exact tendsto_nhds_unique hc.continuousWithinAt.tendsto
    (tendsto_const_nhds.congr' (heq.eventuallyEq_nhdsWithin (a := c)).symm)

/-- **The Dirichlet function is nowhere continuous.** At every real point, the function taking
value $1$ on rationals and $0$ on irrationals is discontinuous.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §3.2,
Example 3.2.11, p. 126. -/
theorem not_continuousAt_dirichletFunction (x : ℝ) : ¬ ContinuousAt dirichletFunction x := by
  intro h
  have hzero : dirichletFunction x = 0 := continuousAt_eq_of_dense_const h dense_irrational
    (fun y hy => ite_eq_left (show Irrational y from hy))
  have hone : dirichletFunction x = 1 := continuousAt_eq_of_dense_const h Rat.denseRange_cast
    (fun y hy => ite_eq_right (show ¬ Irrational y from fun h => h hy))
  exact zero_ne_one (hzero.symm.trans hone)

/-- **Thomae's function.** At an irrational real number the value is $0$. At a rational number
$m/d$ in lowest terms, with $m$ an integer and $d$ a positive integer, the value is $1/d$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §3.2,
Example 3.2.12, pp. 126–127, defines the function on $(0,1)$; the same formula is used here on
all of $\mathbb R$. -/
noncomputable def thomaeFunction : ℝ → ℝ :=
  Function.extend ((↑) : ℚ → ℝ) (fun q => 1 / (q.den : ℝ)) (fun _ => 0)

private theorem thomae_rat (q : ℚ) : thomaeFunction q = 1 / (q.den : ℝ) :=
  Rat.cast_injective.extend_apply _ _ q

private theorem thomae_irr {x : ℝ} (h : Irrational x) : thomaeFunction x = 0 :=
  Function.extend_apply' _ _ x h

/-- **Continuity points of Thomae's function.** The function that is zero at irrationals and the
reciprocal of the reduced positive denominator at rationals is continuous at a real number $x$
if and only if $x$ is irrational.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §3.2,
Example 3.2.12, pp. 126–127, treats $(0,1)$; the statement on the whole real line is derived
here. -/
theorem continuousAt_thomaeFunction_iff_irrational (x : ℝ) :
    ContinuousAt thomaeFunction x ↔ Irrational x := by
  constructor
  · intro hc hx
    obtain ⟨q, rfl⟩ := hx
    have hzero : thomaeFunction q = 0 :=
      continuousAt_eq_of_dense_const hc dense_irrational (fun _ hy => thomae_irr hy)
    rw [thomae_rat] at hzero
    exact (one_div_pos.mpr (Nat.cast_pos.mpr q.den_pos)).ne' hzero
  · intro hx
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    obtain ⟨δ, hδ, hsep⟩ := (hx.eventually_forall_le_dist_cast_rat_of_den_le N).exists_gt
    refine ⟨δ, hδ, fun {y} hy => ?_⟩
    rw [thomae_irr hx]
    by_cases hyr : Irrational y
    · simpa [thomae_irr hyr] using hε
    · obtain ⟨q, rfl⟩ := not_not.mp hyr
      have hden : N < q.den := lt_of_not_ge fun hle =>
        (hsep q hle).not_gt (by rwa [dist_comm])
      rw [thomae_rat, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hden :
        (N : ℝ) + 1 ≤ q.den)).trans_lt hN

end Real
