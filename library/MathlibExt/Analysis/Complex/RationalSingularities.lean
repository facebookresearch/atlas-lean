/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.Analysis.Meromorphic.RiemannSphere
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Finite and infinite poles of complex rational functions -/

public section

open Filter Bornology Polynomial
open scoped Topology

namespace RatFunc

private lemma eval_id_eq (r : RatFunc ℂ) (z : ℂ) :
    r.eval (RingHom.id ℂ) z = r.num.eval z / r.denom.eval z := by simp [RatFunc.eval]

/-- **Finite poles are the zeros of the reduced denominator.** Let $r$ be a complex rational
function and $z$ a complex number. Either its reduced denominator is nonzero at $z$ and its
reduced evaluation is analytic there, or the denominator vanishes there and the modulus of
$r(w)$ tends to infinity as $w$ tends to $z$ with $w\ne z$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/),
v6.3, §11.5, Exercise 11.5.6, p. 171, for the removable-or-pole alternative at an isolated
singularity of a rational function. The criterion using the reduced denominator is derived here. -/
theorem analyticAt_eval_or_pole (r : RatFunc ℂ) (z : ℂ) :
    (r.denom.eval z ≠ 0 ∧ AnalyticAt ℂ (fun w => r.eval (RingHom.id ℂ) w) z) ∨
    (r.denom.eval z = 0 ∧ Tendsto (fun w => r.eval (RingHom.id ℂ) w) (𝓝[≠] z) (cobounded ℂ)) := by
  by_cases hz : r.denom.eval z = 0
  · right; refine ⟨hz, tendsto_cobounded_of_meromorphicOrderAt_neg ?_⟩
    have hnum : r.num.eval z ≠ 0 := (r.isCoprime_num_denom.map (evalRingHom z)).ne_zero_or_ne_zero
      |>.resolve_right (not_not.mpr hz)
    have hp : r.num ≠ 0 := by intro h; simp [h] at hnum
    have hpos := (rootMultiplicity_pos r.denom_ne_zero).mpr (show r.denom.IsRoot z from hz)
    simp_rw [eval_id_eq]
    rw [meromorphicOrderAt_eval_div hp r.denom_ne_zero, rootMultiplicity_eq_zero hnum]
    exact_mod_cast (show (0 : ℤ) - (r.denom.rootMultiplicity z : ℤ) < 0 by omega)
  · left; refine ⟨hz, ?_⟩
    simp_rw [eval_id_eq]
    exact (AnalyticOnNhd.eval_polynomial r.num _ (Set.mem_univ _)).div
      (AnalyticOnNhd.eval_polynomial r.denom _ (Set.mem_univ _)) hz

/-- **A rational function has a finite limit precisely when it has a regular quotient.**
At a complex number $z$, a complex rational function $r$ has a finite punctured limit if and
only if it can be represented by complex polynomials $p/q$ with $q(z)\ne0$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/),
v6.3, §11.5, Exercise 11.5.5, p. 171, for finding a denominator nonzero at a removable
singularity. The equivalence at arbitrary finite points is derived here. -/
theorem exists_limit_eval_iff_exists_regular_quotient (r : RatFunc ℂ) (z : ℂ) :
    (∃ v : ℂ, Tendsto (fun w => r.eval (RingHom.id ℂ) w) (𝓝[≠] z) (𝓝 v)) ↔
      ∃ p q : ℂ[X], q.eval z ≠ 0 ∧
        r = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := by
  rcases r.analyticAt_eval_or_pole z with ⟨hreg, ha⟩ | ⟨hroot, hpole⟩
  · exact ⟨fun _ => ⟨r.num, r.denom, hreg, r.num_div_denom.symm⟩,
      fun _ => ⟨_, ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
  · constructor
    · rintro ⟨v, hv⟩
      exact False.elim (hv.not_tendsto (Metric.disjoint_nhds_cobounded v) hpole)
    · rintro ⟨p, q, hq, heq⟩
      have hq0 : q ≠ 0 := by intro h; simp [h] at hq
      obtain ⟨s, hs⟩ := (denom_dvd hq0).mpr ⟨p, heq⟩
      exact False.elim (hq (by simp [hs, hroot]))

/-- **Nonconstant polynomials among complex rational functions.** A complex rational function
is represented by a polynomial of positive degree if and only if it has a finite punctured
limit at every finite point and its modulus tends to infinity as the modulus of its argument
tends to infinity.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/),
v6.3, §11.5, Exercise 11.5.7, p. 171, in terms of agreement off the singular set, removable
finite singularities and a pole at infinity. -/
theorem exists_nonconstant_polynomial_iff_limits (r : RatFunc ℂ) :
    (∃ p : ℂ[X], 0 < p.natDegree ∧ r = algebraMap ℂ[X] (RatFunc ℂ) p) ↔
      (∀ z : ℂ, ∃ v : ℂ, Tendsto (fun w => r.eval (RingHom.id ℂ) w) (𝓝[≠] z) (𝓝 v)) ∧
      Tendsto (fun w => ‖r.eval (RingHom.id ℂ) w‖) (cobounded ℂ) atTop := by
  constructor
  · rintro ⟨p, hpos, rfl⟩
    simp only [eval_id_eq, num_algebraMap, denom_algebraMap, Polynomial.eval_one, div_one]
    exact ⟨fun z => ⟨p.eval z, p.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩,
      p.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp hpos) tendsto_norm_cobounded_atTop⟩
  · rintro ⟨hfin, hinf⟩
    have hden : r.denom = 1 := by
      apply eq_one_of_monic_natDegree_zero r.monic_denom
      by_contra! h
      obtain ⟨z, hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h))
      obtain ⟨v, hv⟩ := hfin z
      rcases r.analyticAt_eval_or_pole z with ⟨hreg, _⟩ | ⟨_, hpole⟩
      · exact hreg hz
      · exact hv.not_tendsto (Metric.disjoint_nhds_cobounded v) hpole
    have heq : r = algebraMap ℂ[X] (RatFunc ℂ) r.num := by
      simpa only [hden, map_one, div_one] using r.num_div_denom.symm
    refine ⟨r.num, ?_, heq⟩
    by_contra! hz
    have hconst := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
    have hval (w : ℂ) : r.eval (RingHom.id ℂ) w = r.num.coeff 0 := by
      rw [eval_id_eq, hden, Polynomial.eval_one, div_one]
      conv_lhs => rw [hconst]
      simp
    simp_rw [hval] at hinf
    exact (not_tendsto_const_atTop _ _) hinf

end RatFunc
