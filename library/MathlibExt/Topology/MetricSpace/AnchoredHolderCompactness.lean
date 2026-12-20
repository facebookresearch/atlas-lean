/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Compactness of Hölder families with a fixed value at one point

A common Hölder estimate provides equicontinuity. Fixing the value at one point bounds the
whole image in one ball; compactness of that ball then permits Arzelà–Ascoli.
-/

public section

open Set Filter Metric Topology
open scoped BoundedContinuousFunction NNReal

namespace Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- **A common Hölder bound implies uniform equicontinuity.**
Let $F_i:X\to Y$ be maps between metric spaces. If for some $C\ge0$ and $r>0$ every map
satisfies $d(F_i(x),F_i(y))\le C d(x,y)^r$ for all $x,y$, then the family is uniformly
equicontinuous.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6, Exercise 11.6.3, p. 176; this
equicontinuity criterion for arbitrary index sets and metric targets is derived here. -/
theorem uniformEquicontinuous_of_common_holder_bound {ι : Type*} {F : ι → X → Y} {C : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (h : ∀ i x y, dist (F i x) (F i y) ≤ C * dist x y ^ r) :
    UniformEquicontinuous F := by
  apply uniformEquicontinuous_of_continuity_modulus (fun t => (C : ℝ) * t ^ r) _ F
    (fun x y i => h i x y)
  have hc : Continuous (fun t : ℝ => (C : ℝ) * t ^ r) :=
    continuous_const.mul (Real.continuous_rpow_const hr.le)
  simpa only [Real.zero_rpow hr.ne', mul_zero] using hc.continuousAt.tendsto (x := (0 : ℝ))

/-- **Compactness of Hölder maps with a prescribed value at one point.**
Let $X$ be a compact metric space and $Y$ a proper metric space, so its closed balls are compact.
Fix $p\in X$, $q\in Y$, $C\ge0$ and $r>0$. The bounded continuous maps $f:X\to Y$ satisfying
$f(p)=q$ and $d(f(x),f(y))\le C d(x,y)^r$ for all $x,y$ form a compact set in the uniform metric.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6,
Exercise 11.6.3 (posed as an exercise), p. 176, gives the subsequence problem for complex-valued
functions anchored at zero; the compact-set formulation for proper metric targets is derived here. -/
theorem isCompact_anchored_holder [CompactSpace X] [ProperSpace Y] (p : X) (q : Y)
    (C : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    IsCompact {f : X →ᵇ Y | f p = q ∧ ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ r} := by
  let A := {f : X →ᵇ Y | f p = q ∧ ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ r}
  let R := (C : ℝ) * diam (univ : Set X) ^ r
  have ev (x : X) : Continuous (fun f : X →ᵇ Y => f x) :=
    (continuous_apply x).comp BoundedContinuousFunction.continuous_coe
  apply BoundedContinuousFunction.arzela_ascoli₂ (closedBall q R) (isCompact_closedBall q R) A
  · dsimp [A]
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_eq (ev p) continuous_const).inter (isClosed_iInter fun x =>
      isClosed_iInter fun y => isClosed_le ((ev x).dist (ev y)) continuous_const)
  · intro f x hf
    change dist (f x) q ≤ R
    rw [← hf.1]
    exact (hf.2 x p).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
      (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ p)) hr.le) C.2)
  · exact (uniformEquicontinuous_of_common_holder_bound (F := fun f : A => (f.1 : X → Y)) hr
      (fun f x y => f.2.2 x y)).equicontinuous

/-- **A uniformly convergent subsequence with the same anchored Hölder bound.**
Let $X$ be a compact metric space, $p\in X$, $C>0$ and $0<r\le1$. Suppose $f_n:X\to\mathbb C$
vanishes at $p$ and satisfies $|f_n(x)-f_n(y)|\le C d(x,y)^r$ for all $x,y$ and all $n$.
Some subsequence converges uniformly to a function $g$ with $g(p)=0$ and
$|g(x)-g(y)|\le C d(x,y)^r$ for all $x,y$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6, Exercise 11.6.3, p. 176. -/
theorem exists_uniform_subsequence_anchored_holder [CompactSpace X] (p : X) {C r : ℝ}
    (hC : 0 < C) (hr : r ∈ Ioc (0 : ℝ) 1) (F : ℕ → X → ℂ) (hp : ∀ n, F n p = 0)
    (h : ∀ n x y, ‖F n x - F n y‖ ≤ C * dist x y ^ r) :
    ∃ (φ : ℕ → ℕ) (g : X → ℂ), StrictMono φ ∧ TendstoUniformly (fun n => F (φ n)) g atTop ∧
      g p = 0 ∧ ∀ x y, ‖g x - g y‖ ≤ C * dist x y ^ r := by
  let K : ℝ≥0 := ⟨C, hC.le⟩
  have hK : (K : ℝ) = C := rfl
  have H (n x y) : dist (F n x) (F n y) ≤ (K : ℝ) * dist x y ^ r := by
    simpa only [Complex.dist_eq, hK] using h n x y
  have hu := uniformEquicontinuous_of_common_holder_bound hr.1 H
  let B (n : ℕ) : X →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨F n, (hu.uniformContinuous n).continuous⟩
  obtain ⟨g, hg, φ, hφ, ht⟩ := (isCompact_anchored_holder p (0 : ℂ) K hr.1).tendsto_subseq
    (x := B) (fun n => ⟨hp n, H n⟩)
  refine ⟨φ, g, hφ, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht, hg.1, ?_⟩
  simpa only [Complex.dist_eq, hK] using hg.2

end Metric
