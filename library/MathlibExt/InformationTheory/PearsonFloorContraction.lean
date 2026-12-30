/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FDivergence
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace InformationTheory

open Real Finset Filter Set
universe u
open scoped Topology
open MathlibExt.InformationTheory.FDivergence (fDiv)

/-- **Local curvature puts a Pearson floor on fixed-prior divergence contraction.**
Let a finite matrix $W$ have rows summing to $1$, and let a strictly positive
reference input law $q$ induce a strictly positive output law. Assume a generator has the
expansion $f(1+h)=ah+h^2g(h)$, with $g$ continuous at zero and $g(0)>0$. If a real factor
$c$ bounds the output $f$-divergence by $c$ times input divergence from $q$ for every input
law, the identical bound holds for Pearson divergence. Here $D_f(p\Vert q)=\sum qf(p/q)$
and Pearson uses the generator $(u-1)^2$.
Only the behavior near one drives the comparison.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.4, (33.13), p. 638, states the fixed-input Pearson coefficient bound for
twice continuously differentiable divergence generators with positive second derivative at one.
For finite matrices `W` with row sums `1` and positive reference input and output masses, this
formalization proves the comparison from the stated quadratic expansion, without assuming
entrywise nonnegativity of `W`, global smoothness, or convexity (Polyanskiy and Wu assume a
Markov channel `0 ≤ W x y`; the statement without entrywise nonnegativity is derived here).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem pearson_floor_contraction {X Y : Type u} [Fintype X] [Fintype Y] (q : X → ℝ)
    (W : X → Y → ℝ) (q0 : ∀ x, 0 < q x) (qn : ∑ x, q x = 1)
    (wn : ∀ x, ∑ y, W x y = 1)
    (f g : ℝ → ℝ) (a c : ℝ) (expansion : ∀ h, f (1 + h) = a * h + h ^ 2 * g h)
    (cg : ContinuousAt g 0) (g0 : 0 < g 0) :
    let out := fun (p : X → ℝ) y => ∑ x, p x * W x y
    (∀ y, 0 < out q y) →
      (∀ p, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 → fDiv f (out p) (out q) ≤ c * fDiv f p q) →
      ∀ p, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
        fDiv (fun u => (u - 1) ^ 2) (out p) (out q) ≤ c * fDiv (fun u => (u - 1) ^ 2) p q := by
  intro out oq hyp p p0 pn
  have norm (p : X → ℝ) (h : ∑ x, p x=1) : ∑ y, out p y=1 := by
    dsimp only [out]; rw [sum_comm]; simp_rw [← mul_sum,wn,mul_one,h]
  have limit {I : Type u} [Fintype I] (p q : I → ℝ) (hq : ∀ i, 0<q i)
      (h : ∑ i, p i = ∑ i, q i) :
      Tendsto (fun t : ℝ => fDiv f (fun i => q i+t*(p i-q i)) q/t^2) (𝓝[>] 0)
        (𝓝 (g 0*fDiv (fun u => (u-1)^2) p q)) := by
    let z := fun i => p i/q i-1
    have ze i : q i*z i=p i-q i := by dsimp [z]; field_simp [(hq i).ne']
    have sumzero : ∑ i, q i*z i=0 := by simp_rw [ze,sum_sub_distrib,h,sub_self]
    have id t i : (q i+t*(p i-q i))/q i=1+t*z i := by dsimp [z]; field_simp [(hq i).ne']
    have ev (t : ℝ) (ht : t≠0) : fDiv f (fun i => q i+t*(p i-q i)) q/t^2 =
        ∑ i, q i*(z i)^2*g (t*z i) := by
      dsimp only [fDiv]; simp_rw [id,expansion]
      have e i : q i*(a*(t*z i)+(t*z i)^2*g (t*z i)) = a*t*(q i*z i)+
          t^2*(q i*(z i)^2*g (t*z i)) := by ring
      simp_rw [e,sum_add_distrib,← mul_sum,sumzero,mul_zero,zero_add]; field_simp
    have td i : Tendsto (fun t : ℝ => t*z i) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).mul_const (z i))
    have actual := tendsto_finsetSum univ (fun i _ =>
      (cg.tendsto.comp (td i)).const_mul (q i*(z i)^2))
    have sum : (∑ i, q i*(z i)^2*g 0)=g 0*fDiv (fun u => (u-1)^2) p q := by
      dsimp [fDiv,z]; rw [← sum_mul,mul_comm]
    rw [← sum]; apply actual.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht using (ev t (ne_of_gt ht)).symm
  have qo := norm q qn; have po := norm p pn
  have li := limit p q q0 (pn.trans qn.symm)
  have lo := limit (out p) (out q) oq (po.trans qo.symm)
  have bnd := le_of_tendsto_of_tendsto lo (li.const_mul c) (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t ht
    let m := fun x => q x+t*(p x-q x)
    have nn x : 0≤m x := by
      dsimp [m]; linarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (q0 x).le,mul_nonneg ht.1.le (p0 x)]
    have mn : ∑ x, m x=1 := by dsimp [m]; rw [sum_add_distrib,← mul_sum,sum_sub_distrib,pn,qn]; ring
    have lin y : out m y = out q y+t*(out p y-out q y) := by
      dsimp [m,out]; simp only [add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum]
    have H := div_le_div_of_nonneg_right (hyp m nn mn) (sq_nonneg t)
    rw [funext lin,mul_div_assoc] at H; exact H)
  rw [mul_left_comm c (g 0)] at bnd; exact le_of_mul_le_mul_left bnd g0

end InformationTheory
