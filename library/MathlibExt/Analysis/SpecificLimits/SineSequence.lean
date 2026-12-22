/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Instances.Irrational

/-!
# Convergence points of $\sin(nx)$

The addition formulas determine all convergence points without an equidistribution theorem.
-/

public section

open Filter Set Topology

namespace Real

private theorem sin_nat_mul_eq_zero {x : ℝ} (hx : sin x = 0) (n : ℕ) : sin (n * x) = 0 := by
  obtain ⟨k, rfl⟩ := sin_eq_zero_iff.mp hx
  simpa only [Int.cast_mul, Int.cast_natCast, mul_assoc] using sin_int_mul_pi ((n : ℤ) * k)

private theorem sin_step_bound (n : ℕ) (x : ℝ) :
    |sin x| ≤ |sin ((n + 1 : ℕ) * x)| + |sin (n * x)| := by
  let a := ((n + 1 : ℕ) : ℝ) * x
  let b := (n : ℝ) * x
  have e : a - b = x := by simp [a, b, add_mul]
  calc
    |sin x| = |sin a * cos b - cos a * sin b| := by rw [← sin_sub, e]
    _ ≤ |sin a * cos b| + |cos a * sin b| := abs_sub _ _
    _ ≤ |sin a| + |sin b| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
        (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

/-- **Limits of the integer-frequency sine sequence at a point.** For real $x,L$, the sequence
$\sin(nx)$ tends to $L$ as $n\to\infty$ if and only if $x$ is an integer multiple of $\pi$ and
$L=0$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §6.1,
Example 6.1.4, p. 229, gives examples of convergence points and excludes pointwise convergence
on intervals; the full classification of points and limits is derived here. -/
theorem tendsto_sin_nat_mul_iff {x L : ℝ} :
    Tendsto (fun n : ℕ => sin (n * x)) atTop (𝓝 L) ↔ (∃ k : ℤ, (k : ℝ) * π = x) ∧ L = 0 := by
  constructor
  · intro h
    have hs : sin x = 0 := by
      by_contra hn
      have hc : cos x ≠ 1 := fun h1 => hn (sin_eq_zero_iff_cos_eq.mpr (Or.inl h1))
      have shift (k : ℕ) := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => sin (n * x)) k).mpr h
      have hsum := h.add (shift 2)
      have hmul := ((shift 1).const_mul 2).mul_const (cos x)
      have hid (n : ℕ) : 2 * sin ((n + 1 : ℕ) * x) * cos x =
          sin (n * x) + sin ((n + 2 : ℕ) * x) := by
        rw [two_mul_sin_mul_cos]
        push_cast
        congr 2 <;> ring
      have he := tendsto_nhds_unique (hmul.congr (fun n => hid n)) hsum
      have hL : L = 0 := (mul_eq_zero.mp (show L * (cos x - 1) = 0 by linarith)).resolve_right
        (sub_ne_zero.mpr hc)
      subst L
      have hle := ge_of_tendsto' ((shift 1).abs.add h.abs) (fun n => sin_step_bound n x)
      exact hn (by simpa using hle)
    refine ⟨sin_eq_zero_iff.mp hs, tendsto_nhds_unique h ?_⟩
    simpa only [sin_nat_mul_eq_zero hs] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
  · rintro ⟨h, rfl⟩
    simp only [sin_nat_mul_eq_zero (sin_eq_zero_iff.mpr h)]
    exact tendsto_const_nhds

/-- **Uniform convergence of the sine sequence on its convergence sets.** For a subset $S$ of
the real line, the functions $x\mapsto\sin(nx)$, $n\in\mathbb N$, converge uniformly to zero on
$S$ as $n\to\infty$ exactly when every $x\in S$ is an integer multiple of $\pi$. This includes
the empty set.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §6.1,
Example 6.1.4, p. 229, discusses pointwise convergence; the setwise uniform criterion is derived
here from the convergence-point classification. -/
theorem tendstoUniformlyOn_sin_nat_mul_zero_iff (S : Set ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => sin (n * x)) (fun _ => 0) atTop S ↔
      ∀ x ∈ S, ∃ k : ℤ, (k : ℝ) * π = x := by
  constructor
  · intro h x hx
    exact (tendsto_sin_nat_mul_iff.mp (h.tendsto_at hx)).1
  · intro h
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun n x hx => ?_
    simpa only [sin_nat_mul_eq_zero (sin_eq_zero_iff.mpr (h x hx)), dist_self] using hε

/-- **Failure of pointwise convergence on every nondegenerate interval.** For real $a<b$ there
is $x\in(a,b)$ at which the sequence $\sin(nx)$ has no finite real limit.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §6.1,
Example 6.1.4, p. 229. Lebl states this and leaves its proof as an exercise. -/
theorem exists_sine_divergence_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => sin (n * x)) atTop (𝓝 L) := by
  obtain ⟨y, hy, hay, hyb⟩ := exists_irrational_btwn (div_lt_div_of_pos_right hab pi_pos)
  refine ⟨y * π, ⟨(div_lt_iff₀ pi_pos).mp hay, (lt_div_iff₀ pi_pos).mp hyb⟩, ?_⟩
  rintro ⟨L, hL⟩
  obtain ⟨⟨k, hk⟩, -⟩ := tendsto_sin_nat_mul_iff.mp hL
  have he : (k : ℝ) = y := mul_right_cancel₀ pi_ne_zero hk
  exact hy ⟨(k : ℚ), by exact_mod_cast he⟩

end Real
