/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Tactic.Linarith

/-!
# Limiting increments under translation at positive infinity

Uniform continuity controls increments at nearby shifts uniformly in the base point. Thus
shifts admitting a limit form a closed subgroup. When these shifts are dense, the limit is
additive and continuous in the shift, hence linear, and convergence is uniform on compact
sets of shifts. Two shifts with irrational ratio already suffice.
-/

public section

open Set Filter Topology Metric

namespace Real

variable {E : Type*} [NormedAddCommGroup E]

private abbrev inc (f : ℝ → E) (x h : ℝ) := f (x + h) - f x

private lemma add_limit {f : ℝ → E} {a b : ℝ} {A B : E}
    (ha : Tendsto (fun x ↦ inc f x a) atTop (𝓝 A)) (hb : Tendsto (fun x ↦ inc f x b) atTop (𝓝 B)) :
    Tendsto (fun x ↦ inc f x (a+b)) atTop (𝓝 (A+B)) := by
  have H := (hb.comp (tendsto_atTop_add_const_right atTop a tendsto_id)).add ha
  simpa only [Function.comp_apply, id_eq, inc, add_assoc, sub_add_sub_cancel, add_comm B A] using H

/-- **Subgroup of real shifts with a limiting increment.**
For $f$ on the real line, collect the shifts $h$ for which $f(x+h)-f(x)$ has a limit in
the target as $x\to+\infty$. These shifts form an additive subgroup of $\mathbb R$.

Source: defined here. -/
@[expose] def shiftLimitSubgroup (f : ℝ → E) : AddSubgroup ℝ where
  carrier := {h | ∃ v, Tendsto (fun x ↦ f (x + h) - f x) atTop (𝓝 v)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro a b ⟨A,ha⟩ ⟨B,hb⟩; exact ⟨A+B, add_limit ha hb⟩
  neg_mem' := by
    rintro a ⟨A,ha⟩; refine ⟨-A, ?_⟩
    have H := (ha.comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id)).neg
    simpa [inc, Function.comp_def] using H

private lemma equi {f : ℝ → E} (hf : UniformContinuous f) : UniformEquicontinuous (inc f) := by
  apply uniformEquicontinuous_iff.mpr; intro ε hε
  obtain ⟨δ,hδ,H⟩ := uniformContinuous_iff.mp hf ε hε
  refine ⟨δ,hδ,fun a b hab x ↦ ?_⟩
  simpa only [inc, dist_sub_right] using H (show dist (x+a) (x+b) < δ by simpa using hab)

/-- **Closedness of the shifts with a limiting increment.**
If $f:\mathbb R\to E$ is uniformly continuous and $E$ is a complete normed additive
group, the set of real $h$ for which $f(x+h)-f(x)$ converges as $x\to+\infty$ is closed.

Source: proved here. -/
theorem isClosed_shiftLimitSubgroup [CompleteSpace E] {f : ℝ → E} (hf : UniformContinuous f) :
    IsClosed (shiftLimitSubgroup f : Set ℝ) := by
  apply closure_subset_iff_isClosed.mp; intro h hh
  apply CompleteSpace.complete
  apply Metric.cauchy_iff.mpr; refine ⟨inferInstance, fun ε hε ↦ ?_⟩
  obtain ⟨δ,hδ,H⟩ := uniformEquicontinuous_iff.mp (equi hf) (ε/4) (by linarith)
  obtain ⟨k,hk,hclose⟩ := mem_closure_iff.mp hh δ hδ
  obtain ⟨v,hv⟩ := hk
  obtain ⟨N,hN⟩ := tendsto_atTop.mp hv (ε/4) (by linarith)
  refine ⟨(fun x ↦ inc f x h) '' Ici N, image_mem_map (eventually_ge_atTop N), ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hx' := H h k hclose x
  have hy' := H h k hclose y
  have hmid := dist_triangle_right (inc f x k) (inc f y k) v
  linarith only [dist_triangle4 (inc f x h) (inc f x k) (inc f y k) (inc f y h),
    hx', dist_comm (inc f y k) (inc f y h), hy', hmid, hN x hx, hN y hy, hε]

/-- **Limiting shifts fill the real line or form an integer lattice.**
For a uniformly continuous map from the real line to a complete normed additive group,
either every real shift admits a limiting increment at positive infinity, or those shifts
are precisely the integer multiples of one real number. The latter includes the zero subgroup.

Source: proved here. -/
theorem shiftLimitSubgroup_eq_top_or_zmultiples [CompleteSpace E] {f : ℝ → E}
    (hf : UniformContinuous f) : shiftLimitSubgroup f = ⊤ ∨
      ∃ p : ℝ, shiftLimitSubgroup f = AddSubgroup.zmultiples p := by
  rcases (shiftLimitSubgroup f).dense_or_isCyclic with hd | hc
  · left; apply top_unique; intro h _; exact (isClosed_shiftLimitSubgroup hf).closure_subset (hd h)
  · obtain ⟨p,hp⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp hc
    exact Or.inr ⟨p,hp.symm⟩

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- **Dense limiting shifts force a unique linear drift, uniformly on compact shift sets.**
Let $f:\mathbb R\to E$ be uniformly continuous into a real Banach space. If the shifts
$h$ for which $f(x+h)-f(x)$ has a limit at positive infinity are dense, then there is a
unique vector $v$ such that these increments converge to $hv$ uniformly for $h$ in each
compact subset of the real line.

Source: proved here. -/
theorem existsUnique_compact_shift_drift {f : ℝ → E} (hf : UniformContinuous f)
    (hd : Dense (shiftLimitSubgroup f : Set ℝ)) : ∃! v : E, ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun x h ↦ f (x+h) - f x) (fun h ↦ h • v) atTop K := by
  have hall (h : ℝ) : h ∈ shiftLimitSubgroup f :=
    (isClosed_shiftLimitSubgroup hf).closure_subset (hd h)
  choose L hL using (show ∀ h : ℝ, ∃ v, Tendsto (fun x ↦ inc f x h) atTop (𝓝 v) from hall)
  have hAdd (a b : ℝ) : L (a+b) = L a + L b := tendsto_nhds_unique (hL _) (add_limit (hL a) (hL b))
  let A : ℝ →+ E := ⟨⟨L, by simpa using hAdd 0 0⟩, hAdd⟩
  have hT : Tendsto (inc f) atTop (𝓝 L) := tendsto_pi_nhds.mpr hL
  have hc := (hT.uniformContinuous_of_uniformEquicontinuous (equi hf)).continuous
  have hlin (h : ℝ) : L h = h • L 1 := by
    simpa [A] using map_real_smul A hc h (1 : ℝ)
  refine ⟨L 1, ?_, ?_⟩
  · intro K hK
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let F (x : ℝ) (k : K) := inc f x k
    have hEq : UniformEquicontinuous F := by
      apply uniformEquicontinuous_iff.mpr; intro ε hε
      obtain ⟨δ,hδ,H⟩ := uniformEquicontinuous_iff.mp (equi hf) ε hε
      exact ⟨δ,hδ,fun k l hkl ↦ H k l hkl⟩
    have hpt : Tendsto F atTop (𝓝 (fun k : K ↦ (k : ℝ) • L 1)) :=
      tendsto_pi_nhds.mpr (fun k ↦ hlin k ▸ hL k)
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    exact UniformFun.tendsto_iff_tendstoUniformly.mp
      ((hEq.equicontinuous.tendsto_uniformFun_iff_pi _ _).mpr hpt)
  · intro v H
    have h₁ := (H {1} (isCompact_singleton)).tendsto_at (mem_singleton (1 : ℝ))
    simpa using tendsto_nhds_unique h₁ (hL 1)

/-- **Two incommensurable shifts determine all limiting increments.**
Suppose $a/b$ is irrational and the increments of a uniformly continuous $f:\mathbb R\to E$
at the two shifts $a,b$ converge to $A,B$, respectively, as $x\to+\infty$. Then for some
vector $v$, $A=av$ and $B=bv$, and the increments at every shift $h$ converge to $hv$,
uniformly on compact sets of shifts. Here $E$ is any real Banach space.

Source: proved here. -/
theorem compact_shift_drift_of_irrational_ratio {f : ℝ → E} (hf : UniformContinuous f)
    {a b : ℝ} {A B : E} (hirr : Irrational (a / b))
    (ha : Tendsto (fun x ↦ f (x + a) - f x) atTop (𝓝 A))
    (hb : Tendsto (fun x ↦ f (x + b) - f x) atTop (𝓝 B)) :
    ∃ v : E, A = a • v ∧ B = b • v ∧ ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun x h ↦ f (x+h) - f x) (fun h ↦ h • v) atTop K := by
  have hcl : AddSubgroup.closure {a,b} ≤ shiftLimitSubgroup f :=
    (AddSubgroup.closure_le _).mpr (pair_subset_iff.mpr ⟨⟨A,ha⟩, ⟨B,hb⟩⟩)
  obtain ⟨v,H,_⟩ := existsUnique_compact_shift_drift hf
    ((dense_addSubgroupClosure_pair_iff.mpr hirr).mono hcl)
  exact ⟨v, tendsto_nhds_unique ha ((H {a} isCompact_singleton).tendsto_at (mem_singleton a)),
    tendsto_nhds_unique hb ((H {b} isCompact_singleton).tendsto_at (mem_singleton b)), H⟩

end Real
