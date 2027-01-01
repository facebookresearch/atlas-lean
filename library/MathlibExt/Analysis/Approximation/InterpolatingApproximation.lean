/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Uniform polynomial approximation with fixed interpolation values

Correct a Weierstrass approximant by adding the Lagrange interpolant of its errors at the
prescribed nodes. The correction tends uniformly to zero because the interpolation nodes are
fixed and finite.
-/

public section

open Filter Set Topology Polynomial

namespace Polynomial

/-- **Uniform stability of Lagrange interpolation at fixed nodes.**
Let $S$ be a finite set of real nodes. If $v_n(t)\to v(t)$ for each $t\in S$, then the
Lagrange interpolating polynomials for $v_n$ converge uniformly on every closed bounded real
interval to the interpolating polynomial for $v$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.14(b) (posed as an exercise), p. 191, asks for interpolation at finitely many
points; the stability assertion is derived here. -/
theorem tendstoUniformlyOn_lagrange_fixed_nodes (s : Finset ℝ) {v : ℕ → s → ℝ} {w : s → ℝ}
    (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (w i))) (a b : ℝ) :
    TendstoUniformlyOn
      (fun n x => (Lagrange.interpolate Finset.univ (Subtype.val : s → ℝ) (v n)).eval x)
      (fun x => (Lagrange.interpolate Finset.univ (Subtype.val : s → ℝ) w).eval x)
      atTop (Icc a b) := by
  let A := (toContinuousMapOnAlgHom (Icc a b)).toLinearMap.comp
    (Lagrange.interpolate Finset.univ (Subtype.val : s → ℝ))
  have hA := (A.continuous_of_finiteDimensional.tendsto w).comp (tendsto_pi_nhds.mpr hv)
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hA)

/-- **Uniform polynomial approximants interpolating a finite set.**
If $f:[a,b]\to\mathbb R$ is continuous and $S\subseteq\mathbb R$ is finite, there are real
polynomials $p_n$ converging uniformly to $f$ on $[a,b]$ such that $p_n(t)=f(t)$ for every
$n$ and every $t\in S$. The nodes need not lie in $[a,b]$: the approximation is made on the
compact set $[a,b]\cup S$, on which $f$ is continuous because $S$ is finite.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.14(a,b) (posed as an exercise), p. 191, asks for agreement at two or finitely many
prescribed points of $[a,b]$; that case $S\subseteq[a,b]$ is the special case. Uniform
approximation in addition to that agreement is derived here using Theorem 11.7.1, p. 179, and
the Stone–Weierstrass theorem on $[a,b]\cup S$. Lebl also mentions finite-node corrections after
Corollary 11.7.4, p. 183. -/
theorem exists_tendstoUniformlyOn_polynomial_interpolating {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (s : Finset ℝ) :
    ∃ p : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (p n).eval x) f atTop (Icc a b) ∧
      ∀ n x, x ∈ s → (p n).eval x = f x := by
  -- Approximate on the compact set `[a, b] ∪ s`; `f` is continuous there since `s` is finite.
  let K : Set ℝ := Icc a b ∪ (s : Set ℝ)
  have hK : IsCompact K := isCompact_Icc.union s.finite_toSet.isCompact
  have hfK : ContinuousOn f K := hf.union_of_isClosed (s.finite_toSet.continuousOn f)
    isClosed_Icc s.finite_toSet.isClosed
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : C(K, ℝ) := ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hfK⟩
  have hm : g ∈ (polynomialFunctions K).topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (polynomialFunctions_separatesPoints K)]
    trivial
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, polynomialFunctions_coe,
    mem_closure_iff_seq_limit] at hm
  obtain ⟨G, hG, hlim⟩ := hm
  choose q hq using hG
  have hqK : TendstoUniformlyOn (fun n x => (q n).eval x) f atTop K := by
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    convert ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim using 1
    · ext n x
      exact DFunLike.congr_fun (hq n) x
    · rfl
  have hq' : TendstoUniformlyOn (fun n x => (q n).eval x) f atTop (Icc a b) :=
    hqK.mono subset_union_left
  let v (n : ℕ) (i : s) := f i - (q n).eval (i : ℝ)
  let A := Lagrange.interpolate Finset.univ (Subtype.val : s → ℝ)
  have hv (i : s) : Tendsto (fun n => v n i) atTop (𝓝 ((0 : s → ℝ) i)) := by
    simpa only [Pi.zero_apply, sub_self] using
      (tendsto_const_nhds (x := f i)).sub (hqK.tendsto_at (Or.inr i.2))
  have hc := tendstoUniformlyOn_lagrange_fixed_nodes s hv a b
  refine ⟨fun n => q n + A (v n), ?_, ?_⟩
  · have hzero : A 0 = 0 := map_zero A
    change TendstoUniformlyOn (fun n x => (A (v n)).eval x) (fun x => (A 0).eval x) _ _ at hc
    rw [hzero] at hc
    have hadd := hq'.add hc
    change TendstoUniformlyOn (fun n x => (q n).eval x + (A (v n)).eval x)
      (fun x => f x + (0 : ℝ[X]).eval x) atTop (Icc a b) at hadd
    simpa only [eval_add, eval_zero, add_zero] using hadd
  · intro n x hx
    have he := Lagrange.eval_interpolate_at_node (v n) Subtype.val_injective.injOn
      (Finset.mem_univ (⟨x, hx⟩ : s))
    rw [eval_add, show (A (v n)).eval x = f x - (q n).eval x from he]
    ring

/-- **Uniform approximation of absolute value by polynomials vanishing at the origin.**
For every real $a$ there are real polynomials $p_n$ converging uniformly to $x\mapsto|x|$ on
$[-a,a]$ and satisfying $p_n(0)=0$ for every $n$ (for $a<0$ the interval is empty).

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Corollary 11.7.4, p. 183; the case $a\ge0$ treated there is the special case. -/
theorem exists_tendstoUniformlyOn_abs_eval_zero {a : ℝ} :
    ∃ p : ℕ → ℝ[X], TendstoUniformlyOn (fun n x => (p n).eval x) abs atTop (Icc (-a) a) ∧
      ∀ n, (p n).eval 0 = 0 := by
  obtain ⟨p, hu, hp⟩ := exists_tendstoUniformlyOn_polynomial_interpolating
    continuous_abs.continuousOn {0}
  exact ⟨p, hu, fun n => by simpa using hp n 0 (by simp)⟩

end Polynomial
