/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The dual distance formula

For a subspace `S` of a normed space `E` and a point `x : E`, the distance
from `x` to `S` is the supremum of `‖f x‖` over the continuous linear
functionals `f` of norm at most `1` that vanish on `S`, and the supremum is
attained: there is such an `f` with `f x = infDist x S`, and if the distance
is positive, `f` can be chosen with `‖f‖ = 1`. No closedness hypothesis on
`S` is needed: a functional vanishing on `S` vanishes on its closure, and
the quotient seminorm on `E ⧸ S` is the distance to `S` whether or not `S`
is closed.

The proof is the quotient form of Hahn–Banach: apply the norming functional
(`exists_dual_vector''`) to the class of `x` in `E ⧸ S`, whose seminorm is
`infDist x S`, and pull the resulting functional back along the quotient
map `S.mkQL`, which has norm at most `1`.

This is a derived supporting result for the Hahn–Banach material in
`v1/Atlas/IntroductionToFunctionalAnalysis/code/HahnBanach.lean`.
The audited archive and its 72-target inventory provide related extension
and norming-functional statements. The distance formula is constructed
here from Mathlib's seminormed quotient and `exists_dual_vector''`.

## Main declarations

* `norm_mkQL_apply` : `‖S.mkQL x‖ = infDist x S`.
* `norm_mkQL_le` : `‖S.mkQL‖ ≤ 1`.
* `exists_annihilating_apply_eq_infDist` : there is `f` of norm at most `1`,
  vanishing on `S`, with `f x = infDist x S`.
* `exists_annihilating_norm_one` : if `0 < infDist x S`, the `f` above can
  be chosen with `‖f‖ = 1`.
* `exists_annihilating_of_notMem` : the norm-one form for a point outside a
  closed subspace.
* `infDist_eq_sSup_norm_apply` : `infDist x S` is the supremum of `‖f x‖`
  over functionals of norm at most `1` vanishing on `S`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Normed.Module.DualDistanceFormula

open Metric

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Quotient seminorm equals distance to the subspace.** Let $E$ be a normed space over
$\mathbb{K}$, where $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, let $S$ be a linear subspace of
$E$, and give $E/S$ the quotient seminorm. Then for every $x \in E$ the class $q(x)$ of $x$ under
the quotient map $q \colon E \to E/S$ satisfies $\|q(x)\| = d(x, S)$, where
$d(x, S) = \inf_{s \in S} \|x - s\|$ is the distance from $x$ to $S$. -/
theorem norm_mkQL_apply (S : Submodule 𝕜 E) (x : E) :
    ‖S.mkQL x‖ = Metric.infDist x (S : Set E) :=
  QuotientAddGroup.norm_mk x

/-- **The quotient map has norm at most one.** Let $E$ be a normed space over $\mathbb{K}$,
where $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, let $S$ be a linear subspace of $E$, and give
$E/S$ the quotient seminorm. Then the quotient map $q \colon E \to E/S$, a continuous linear map,
has operator norm $\|q\| \le 1$. -/
theorem norm_mkQL_le (S : Submodule 𝕜 E) : ‖S.mkQL‖ ≤ 1 := by
  refine S.mkQL.opNorm_le_bound zero_le_one fun y => ?_
  rw [norm_mkQL_apply, one_mul]
  calc Metric.infDist y (S : Set E) ≤ dist y 0 :=
        Metric.infDist_le_dist_of_mem (zero_mem S)
    _ = ‖y‖ := by simp [dist_eq_norm]

/-- **Hahn–Banach distance formula, attainment form.** Let $E$ be a normed space over
$\mathbb{K}$, where $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, let $S$ be a linear subspace of
$E$, not necessarily closed, and let $x \in E$. Then there is a continuous linear functional
$f \colon E \to \mathbb{K}$ with $\|f\| \le 1$ that vanishes on $S$ and satisfies
$f(x) = d(x, S)$, where $d(x, S) = \inf_{s \in S} \|x - s\|$ is the distance from $x$ to $S$. -/
theorem exists_annihilating_apply_eq_infDist (S : Submodule 𝕜 E) (x : E) :
    ∃ f : E →L[𝕜] 𝕜, (∀ s ∈ S, f s = 0) ∧ ‖f‖ ≤ 1 ∧
      f x = (Metric.infDist x (S : Set E) : 𝕜) := by
  obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector'' 𝕜 (S.mkQL x)
  refine ⟨g.comp S.mkQL, ?_, ?_, ?_⟩
  · intro s hs
    have h0 : S.mkQL s = 0 := by
      rw [Submodule.mkQL_apply]
      exact (Submodule.Quotient.mk_eq_zero S).mpr hs
    simp [h0]
  · calc ‖g.comp S.mkQL‖ ≤ ‖g‖ * ‖S.mkQL‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hg_norm (norm_mkQL_le S) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [ContinuousLinearMap.comp_apply, hg_val, norm_mkQL_apply]

/-- **Bound for a functional vanishing on a subspace.** Let $E$ be a normed space over
$\mathbb{K}$, where $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, let $S$ be a linear subspace of
$E$, and let $f \colon E \to \mathbb{K}$ be a continuous linear functional that vanishes on $S$.
Then $|f(x)| \le \|f\| \, d(x, S)$ for every $x \in E$, since $f$ factors through $E/S$. -/
private lemma norm_apply_le_opNorm_mul_infDist (S : Submodule 𝕜 E) (f : E →L[𝕜] 𝕜)
    (hf : ∀ s ∈ S, f s = 0) (x : E) : ‖f x‖ ≤ ‖f‖ * Metric.infDist x (S : Set E) := by
  let g := f.toLinearMap.toAddMonoidHom.mkNormedAddGroupHom ‖f‖ f.le_opNorm
  calc ‖f x‖ = ‖QuotientAddGroup.lift S.toAddSubgroup g.toAddMonoidHom hf
        (x : E ⧸ S.toAddSubgroup)‖ := rfl
    _ ≤ ‖g‖ * ‖(x : E ⧸ S.toAddSubgroup)‖ := QuotientAddGroup.norm_lift_apply_le g hf _
    _ ≤ ‖f‖ * Metric.infDist x (S : Set E) := by
        rw [QuotientAddGroup.norm_mk]
        exact mul_le_mul_of_nonneg_right
          (AddMonoidHom.mkNormedAddGroupHom_norm_le _ (norm_nonneg f) f.le_opNorm)
          Metric.infDist_nonneg

/-- **Norm-one annihilating functional at positive distance.** Let $E$ be a normed space over
$\mathbb{K}$, where $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, let $S$ be a linear subspace of
$E$, and let $x \in E$ have positive distance $d(x, S) = \inf_{s \in S} \|x - s\| > 0$ from $S$.
Then there is a continuous linear functional $f \colon E \to \mathbb{K}$ with $\|f\| = 1$ that
vanishes on $S$ and satisfies $f(x) = d(x, S)$.

A functional with $\|f\| \le 1$ that vanishes on $S$ and satisfies $f(x) = d(x, S)$ has norm
exactly $1$: for $s \in S$ we have $d(x, S) = |f(x - s)| \le \|f\| \, \|x - s\|$, and $s$ can be
chosen with $\|x - s\|$ arbitrarily close to $d(x, S) > 0$. -/
theorem exists_annihilating_norm_one (S : Submodule 𝕜 E) {x : E}
    (hx : 0 < Metric.infDist x (S : Set E)) :
    ∃ f : E →L[𝕜] 𝕜, (∀ s ∈ S, f s = 0) ∧ ‖f‖ = 1 ∧
      f x = (Metric.infDist x (S : Set E) : 𝕜) := by
  obtain ⟨f, hfvan, hf_norm, hf_val⟩ := exists_annihilating_apply_eq_infDist S x
  refine ⟨f, hfvan, le_antisymm hf_norm ?_, hf_val⟩
  have hle : Metric.infDist x (S : Set E) ≤ ‖f‖ * Metric.infDist x (S : Set E) :=
    calc Metric.infDist x (S : Set E) = ‖f x‖ := by
          rw [hf_val, RCLike.norm_ofReal, abs_of_nonneg Metric.infDist_nonneg]
      _ ≤ ‖f‖ * Metric.infDist x (S : Set E) := norm_apply_le_opNorm_mul_infDist S f hfvan x
  exact one_le_of_le_mul_right₀ hx hle

/-- **Norm-one annihilating functional outside a closed subspace.** Let $E$ be a normed space
over $\mathbb{K}$, where $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, let $S$ be a closed linear
subspace of $E$ and let $x \in E$ with $x \notin S$. Then there is a continuous linear functional
$f \colon E \to \mathbb{K}$ with $\|f\| = 1$ that vanishes on $S$ and satisfies
$f(x) = d(x, S)$, where $d(x, S) = \inf_{s \in S} \|x - s\|$ is the distance from $x$ to $S$.

Since $S$ is closed and $x \notin S$, the distance $d(x, S)$ is positive. -/
theorem exists_annihilating_of_notMem (S : Submodule 𝕜 E) (hS : IsClosed (S : Set E))
    {x : E} (hx : x ∉ S) :
    ∃ f : E →L[𝕜] 𝕜, (∀ s ∈ S, f s = 0) ∧ ‖f‖ = 1 ∧
      f x = (Metric.infDist x (S : Set E) : 𝕜) :=
  exists_annihilating_norm_one S ((hS.notMem_iff_infDist_pos ⟨0, zero_mem S⟩).mp hx)

/-- **Hahn–Banach distance formula.** Let $E$ be a normed space over $\mathbb{K}$, where
$\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, let $S$ be a linear subspace of $E$, not
necessarily closed, and let $x \in E$. Then the distance $d(x, S) = \inf_{s \in S} \|x - s\|$
from $x$ to $S$ equals the supremum of $|f(x)|$ over all continuous linear functionals
$f \colon E \to \mathbb{K}$ with $\|f\| \le 1$ that vanish on $S$.

The supremum is attained, by the attainment form of the distance formula. -/
theorem infDist_eq_sSup_norm_apply (S : Submodule 𝕜 E) (x : E) :
    Metric.infDist x (S : Set E) =
      sSup { r : ℝ | ∃ f : E →L[𝕜] 𝕜, ‖f‖ ≤ 1 ∧ (∀ s ∈ S, f s = 0) ∧ ‖f x‖ = r } := by
  have hbound : ∀ r ∈ { r : ℝ | ∃ f : E →L[𝕜] 𝕜, ‖f‖ ≤ 1 ∧ (∀ s ∈ S, f s = 0) ∧
      ‖f x‖ = r }, r ≤ Metric.infDist x (S : Set E) := by
    intro r hr
    obtain ⟨f, hf_norm, hfvan, hfr⟩ := hr
    rw [← hfr]
    calc ‖f x‖ ≤ ‖f‖ * Metric.infDist x (S : Set E) :=
          norm_apply_le_opNorm_mul_infDist S f hfvan x
      _ ≤ 1 * Metric.infDist x (S : Set E) :=
          mul_le_mul_of_nonneg_right hf_norm Metric.infDist_nonneg
      _ = Metric.infDist x (S : Set E) := one_mul _
  have hmem : Metric.infDist x (S : Set E) ∈
      { r : ℝ | ∃ f : E →L[𝕜] 𝕜, ‖f‖ ≤ 1 ∧ (∀ s ∈ S, f s = 0) ∧ ‖f x‖ = r } := by
    obtain ⟨f, hfvan, hf_norm, hf_val⟩ := exists_annihilating_apply_eq_infDist S x
    refine ⟨f, hf_norm, hfvan, ?_⟩
    rw [hf_val, RCLike.norm_ofReal, abs_of_nonneg Metric.infDist_nonneg]
  apply le_antisymm
  · exact le_csSup ⟨Metric.infDist x (S : Set E), hbound⟩ hmem
  · exact csSup_le ⟨0, ⟨0, by simp, fun s _ => by simp, by simp⟩⟩ hbound

/-- **Normalized closed-subspace separator with exact norm.**
Let `E` be a real or complex normed space, `S` a closed subspace, and `x ∉ S`.
There is a continuous linear functional that vanishes on `S`, takes value one at `x`,
and has operator norm exactly the reciprocal of the distance from `x` to `S`.
No completeness or dimension assumption on `E` is needed. -/
theorem exists_annihilating_apply_eq_one_norm_eq_inv_infDist
    (S : Submodule 𝕜 E) (hS : IsClosed (S : Set E)) {x : E} (hx : x ∉ S) :
    ∃ f : E →L[𝕜] 𝕜, (∀ s ∈ S, f s = 0) ∧ f x = 1 ∧
      ‖f‖ = (Metric.infDist x (S : Set E))⁻¹ := by
  obtain ⟨g, hgS, hgnorm, hgx⟩ := exists_annihilating_of_notMem S hS hx
  have hd : 0 < Metric.infDist x (S : Set E) :=
    (hS.notMem_iff_infDist_pos ⟨0, zero_mem S⟩).mp hx
  refine ⟨((Metric.infDist x (S : Set E) : 𝕜)⁻¹) • g, ?_, ?_, ?_⟩
  · intro s hs
    simp only [smul_apply, hgS s hs, smul_zero]
  · rw [smul_apply, hgx, smul_eq_mul,
      inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hd.ne')]
  · rw [norm_smul, hgnorm, mul_one, norm_inv, RCLike.norm_ofReal, abs_of_pos hd]

end MathlibExt.Analysis.Normed.Module.DualDistanceFormula
