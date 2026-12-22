/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Normed.Series.NormalConvergence
public import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The uniform norm and the uniform Cauchy criterion

Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Propositions 6.1.10 and 6.1.13, and *Basic Analysis II*,
v6.3, §11.2, Proposition 11.2.3. Taking the supremum in the extended nonnegative reals permits
unbounded functions, without assuming continuity or a topology on the domain.
-/

public section

open Filter Topology
open scoped ENNReal

namespace UniformApproximation

variable {X E : Type*} [SeminormedAddCommGroup E] {S : Set X}

/-- **Uniform convergence as convergence of the supremum errors.** Let $S$ be a subset of a set
$X$, let $E$ be a seminormed abelian group, and let $F_i,f:X\to E$ be functions indexed by $i$
along a filter $p$. Uniform convergence of $F_i$ to $f$ on $S$ along $p$ is equivalent to
$\sup_{x\in S}\|F_i(x)-f(x)\|\to 0$ along $p$. The supremum is taken in $[0,\infty]$, with
empty supremum zero.

Source: Jiří Lebl, [*Basic Analysis I*, v6.3](https://www.jirka.org/ra/), §6.1, Proposition 6.1.10,
p. 231, treats sequences of bounded real-valued functions; the filter version allowing unbounded
group-valued functions is derived here. -/
theorem tendstoUniformlyOn_iff_tendsto_supNormOn_sub {ι : Type*} {p : Filter ι}
    {F : ι → X → E} {f : X → E} : TendstoUniformlyOn F f p S ↔
    Tendsto (fun i => supNormOn (F i - f) S) p (𝓝 0) := by
  have hdist (i : ι) (x : X) : edist (f x) (F i x) = ENNReal.ofReal ‖(F i - f) x‖ := by
    rw [edist_comm, edist_dist, dist_eq_norm_sub]; rfl
  rw [EMetric.tendstoUniformlyOn_iff]
  constructor
  · intro h
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    filter_upwards [h ε hε] with i hi
    exact iSup_le fun x : S => (hdist i x ▸ hi x x.property).le
  · intro h ε hε
    filter_upwards [h.eventually_lt_const hε] with i hi x hx
    rw [hdist]
    exact (le_iSup (fun y : S => ENNReal.ofReal ‖(F i - f) y‖) ⟨x, hx⟩).trans_lt hi

/-- **Uniform Cauchy criterion in the extended supremum norm.** Let $F_n:X\to E$ be a sequence
of functions into a seminormed abelian group and let $S\subseteq X$. The sequence is uniformly
Cauchy on $S$ exactly when $\sup_{x\in S}\|F_m(x)-F_n(x)\|$ tends to zero as both $m$ and $n$
tend independently to infinity. The supremum may be infinite and is zero on the empty set.

Source: Jiří Lebl, [*Basic Analysis I*, v6.3](https://www.jirka.org/ra/), §6.1, Definition 6.1.12,
p. 231, and [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §11.2, p. 145, the definition
of uniformly Cauchy before Proposition 11.2.3 and the remark there identifying the real-valued
notion with Definition 6.1.12; the version for unbounded group-valued functions is derived here. -/
theorem uniformCauchySeqOn_iff_tendsto_supNormOn_sub {F : ℕ → X → E} :
    UniformCauchySeqOn F atTop S ↔
      Tendsto (fun p : ℕ × ℕ => supNormOn (F p.2 - F p.1) S) (atTop ×ˢ atTop) (𝓝 0) := by
  rw [SeminormedAddGroup.uniformCauchySeqOn_iff_tendstoUniformlyOn_zero,
    tendstoUniformlyOn_iff_tendsto_supNormOn_sub]
  simp only [sub_eq_neg_add, neg_zero, zero_add]
  rfl

/-- **Existence of a uniform limit from supremum errors.** For a sequence $F_n:X\to E$ with
values in a complete seminormed abelian group, and a set $S\subseteq X$, there exists a function
$f:X\to E$ to which $F_n$ converges uniformly on $S$ if and only if the extended supremum
$\sup_{x\in S}\|F_m(x)-F_n(x)\|$ tends to zero as $m,n\to\infty$ independently (zero if $S$ is
empty).

Source: Jiří Lebl, [*Basic Analysis I*, v6.3](https://www.jirka.org/ra/), §6.1, Proposition 6.1.13,
pp. 231–232 (bounded real functions), and [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§11.2, Proposition 11.2.3, p. 145 (complete metric targets); the extended-norm formulation for
unbounded functions into complete seminormed groups is derived here. -/
theorem exists_uniformLimit_iff_tendsto_supNormOn_sub [CompleteSpace E] {F : ℕ → X → E} :
    (∃ f, TendstoUniformlyOn F f atTop S) ↔
      Tendsto (fun p : ℕ × ℕ => supNormOn (F p.2 - F p.1) S) (atTop ×ˢ atTop) (𝓝 0) := by
  rw [← uniformCauchySeqOn_iff_tendsto_supNormOn_sub]
  constructor
  · rintro ⟨f, hf⟩
    exact hf.uniformCauchySeqOn
  · intro h
    exact ⟨fun x => atTop.limUnder (fun i => F i x), h.tendstoUniformlyOn_of_tendsto fun _ hx =>
      tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (h.cauchy_map hx))⟩

end UniformApproximation
