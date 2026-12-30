/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Polynomial limits of bounded degree

Evaluation of polynomials of bounded degree has finite-dimensional image even in a space of
arbitrary functions with its product topology. Closedness of this image distinguishes bounded
degrees from degrees tending to infinity.
-/

public section

open Filter Set Topology Polynomial

namespace Polynomial

/-- **Pointwise closedness of polynomial values of bounded degree.**
Let $z_i$ be any family of complex sample points indexed by a set $T$, and let $d\ge 0$ be an
integer. The functions $i\mapsto p(z_i)$ for complex polynomials $p$ of degree at most $d$,
including the zero polynomial, form a closed subset of $\mathbb C^T$ in the pointwise topology.
The sample points need not be distinct, and $T$ may be empty.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.3, p. 189, treats uniform limits on the unit interval; closedness for pointwise
convergence on an arbitrary sample family is derived here. -/
theorem isClosed_boundedDegree_values {T : Type*} (z : T → ℂ) (d : ℕ) :
    IsClosed {g : T → ℂ | ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ i, p.eval (z i) = g i} := by
  let E : degreeLT ℂ (d + 1) →ₗ[ℂ] (T → ℂ) := LinearMap.pi fun i =>
    (leval (z i)).comp (degreeLT ℂ (d + 1)).subtype
  have hmem (p : ℂ[X]) : p ∈ degreeLT ℂ (d + 1) ↔ p.natDegree ≤ d := by
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, natDegree_le_iff_degree_le]
  convert E.range.isClosed_of_finiteDimensional using 1
  ext g
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨⟨p, (hmem p).mpr hp⟩, ?_⟩
    funext i
    exact h i
  · rintro ⟨p, rfl⟩
    exact ⟨p, (hmem p).mp p.2, fun _ => rfl⟩

/-- **A pointwise limit of polynomials of bounded degree has the same degree bound.**
Let $p_n$ be complex polynomials, infinitely many of which have degree at most $d$, where $d$ is
a nonnegative integer and the zero polynomial is allowed. If $p_n(x)$ converges to $f(x)$ at
every point $x$ of the real unit interval, there is a complex polynomial $q$ of degree at most
$d$ with $q(x)=f(x)$ on that interval. The cited statement, in which every $p_n$ has degree at
most $d$ and the convergence is uniform on the interval, is a special case.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.3, p. 189, first assertion; the pointwise, frequent-degree-bound form is derived
here. -/
theorem exists_polynomial_of_uniformLimit_degree_le {f : ℝ → ℂ} {d : ℕ} {p : ℕ → ℂ[X]}
    (hd : ∃ᶠ n in atTop, (p n).natDegree ≤ d)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => (p n).eval (x : ℂ)) atTop (𝓝 (f x))) :
    ∃ q : ℂ[X], q.natDegree ≤ d ∧ ∀ x ∈ Icc (0 : ℝ) 1, q.eval (x : ℂ) = f x := by
  let z (x : Icc (0 : ℝ) 1) : ℂ := (x.1 : ℂ)
  have hpt : Tendsto (fun n (x : Icc (0 : ℝ) 1) => (p n).eval (z x)) atTop
      (𝓝 (fun x => f x.1)) := tendsto_pi_nhds.mpr fun x => hu x.1 x.2
  obtain ⟨q,hq,he⟩ := (isClosed_boundedDegree_values z d).mem_of_frequently_of_tendsto
    (hd.mono fun n hn => ⟨p n, hn, fun _ => rfl⟩) hpt
  exact ⟨q, hq, fun x hx => he ⟨x,hx⟩⟩

/-- **Pointwise polynomial approximation of a nonpolynomial requires degrees tending to infinity.**
Let $p_n$ be complex polynomials whose evaluations converge pointwise to $f$ on the real unit
interval. If no complex polynomial agrees with $f$ throughout the interval, then for every
integer $d\ge 0$ all sufficiently late $p_n$ have degree at least $d$, counting the zero
polynomial as having natural degree zero. The cited statement, with uniform convergence on the
interval, is a special case.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.3, p. 189, second assertion; the pointwise form is derived here. -/
theorem tendsto_natDegree_atTop_of_nonpolynomial_uniformLimit {f : ℝ → ℂ} {p : ℕ → ℂ[X]}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => (p n).eval (x : ℂ)) atTop (𝓝 (f x)))
    (hn : ¬ ∃ q : ℂ[X], ∀ x ∈ Icc (0 : ℝ) 1, q.eval (x : ℂ) = f x) :
    Tendsto (fun n => (p n).natDegree) atTop atTop := by
  let z (x : Icc (0 : ℝ) 1) : ℂ := (x.1 : ℂ)
  have ht : Tendsto (fun n (x : Icc (0 : ℝ) 1) => (p n).eval (z x)) atTop
      (𝓝 (fun x => f x.1)) := tendsto_pi_nhds.mpr fun x => hu x.1 x.2
  refine tendsto_atTop.mpr fun d => ?_
  by_contra h
  have hfreq := not_eventually.mp h
  obtain ⟨q, _, he⟩ := (isClosed_boundedDegree_values z d).mem_of_frequently_of_tendsto
    (hfreq.mono (fun n hlt => ⟨p n, (lt_of_not_ge hlt).le, fun _ => rfl⟩)) ht
  exact hn ⟨q, fun x hx => he ⟨x,hx⟩⟩

end Polynomial
