/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.PathConnected

/-!
# Gluing two potentials

The obstruction to matching two potentials by a single additive shift is a difference that takes
distinct values on different components of their overlap. On a connected overlap, equality of
the differentials makes that difference constant.
-/

public section

open Set
open scoped ContDiff
namespace PotentialGluing

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] {U V : Set E} {f g : E → A}

/-- **Pasting two potentials after an additive shift.**
Let $U,V$ be open in a real normed space and let $f,g$ with values in another real normed space
be $C^k$ on $U,V$, respectively. If $f=g+c$ on their overlap for a fixed $c$, there is a $C^k$
function on $U\cup V$ equal to $f$ on $U$ and to $g+c$ on $V$. Its Fréchet derivative agrees
with the corresponding derivative on each patch (the derivative operator is zero at points of
nondifferentiability).

Source: The two-potential gluing problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise 9.3.6, p. 89. Pasting
with a specified shift, real normed-space values and arbitrary smoothness is derived here. -/
theorem exists_potential_of_shift {k : ℕ∞ω} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g V) {c : A}
    (hfg : EqOn f (fun x => g x + c) (U ∩ V)) :
    ∃ F : E → A, ContDiffOn ℝ k F (U ∪ V) ∧ EqOn F f U ∧ EqOn F (fun x => g x + c) V ∧
      EqOn (fderiv ℝ F) (fderiv ℝ f) U ∧ EqOn (fderiv ℝ F) (fderiv ℝ g) V := by
  classical
  let F := U.piecewise f (fun x => g x + c)
  have h₁ : EqOn F f U := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have h₂ : EqOn F (fun x => g x + c) V := by
    intro x hx
    by_cases hu : x ∈ U
    · exact (h₁ hu).trans (hfg ⟨hu, hx⟩)
    · exact piecewise_eq_of_notMem _ _ _ hu
  exact ⟨F, (hf.congr fun _ hx => h₁ hx).union_of_isOpen
      ((hg.add contDiffOn_const).congr fun _ hx => h₂ hx) hU hV, h₁, h₂,
    fun _ hx => (h₁.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq,
    fun _ hx => (h₂.eventuallyEq_of_mem (hV.mem_nhds hx)).fderiv_eq.trans (fderiv_add_const c)⟩

/-- **Criterion for gluing differentials on two connected open sets.**
Suppose $U,V$ are open and preconnected in a real normed space, and $f,g$ are $C^k$ on the
respective sets with values in a real normed space, $k\ge1$. There exists a $C^k$ function on
$U\cup V$ with differentials $df$ on $U$ and $dg$ on $V$ if and only if a single constant $c$
satisfies $f=g+c$ on all of $U\cap V$. No connectedness of the overlap is assumed.

Source: The connected-overlap sufficiency problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise 9.3.6, p. 89.
The necessary and sufficient constant-shift criterion for preconnected patches is derived here. -/
theorem exists_potential_iff_constant_shift {k : ℕ∞ω} (hk : k ≠ 0) (hU : IsOpen U)
    (hV : IsOpen V) (hUc : IsPreconnected U) (hVc : IsPreconnected V)
    (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g V) :
    (∃ F : E → A, ContDiffOn ℝ k F (U ∪ V) ∧ EqOn (fderiv ℝ F) (fderiv ℝ f) U ∧
      EqOn (fderiv ℝ F) (fderiv ℝ g) V) ↔ ∃ c : A, EqOn f (fun x => g x + c) (U ∩ V) := by
  constructor
  · rintro ⟨F, hF, h₁, h₂⟩
    obtain ⟨a, ha⟩ := hU.exists_eq_add_of_fderiv_eq
      hUc ((hF.mono subset_union_left).differentiableOn hk) (hf.differentiableOn hk) h₁
    obtain ⟨b, hb⟩ := hV.exists_eq_add_of_fderiv_eq
      hVc ((hF.mono subset_union_right).differentiableOn hk) (hg.differentiableOn hk) h₂
    refine ⟨b - a, fun x hx => ?_⟩
    have h := (ha hx.1).symm.trans (hb hx.2)
    change f x + a = g x + b at h
    change f x = g x + (b - a); rw [← add_sub_assoc, ← h]; simp
  · rintro ⟨c, hc⟩
    obtain ⟨F, hF, -, -, h₁, h₂⟩ := exists_potential_of_shift hU hV hf hg hc
    exact ⟨F, hF, h₁, h₂⟩

/-- **Gluing twice differentiable potentials on a preconnected overlap.**
Suppose $U,V\subseteq\mathbb R^n$ are open with preconnected (possibly empty) intersection. Let
$f,g$ be real-valued and $C^2$ on $U,V$, respectively, with identical differentials on the
intersection. There is a $C^2$ potential on the union whose differential is $df$ on $U$ and
$dg$ on $V$.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.3, Exercise 9.3.6, p. 89, for a nonempty path-connected intersection; that setting is a
special case, since a path-connected set is preconnected. The exercise asks for a twice
differentiable potential; the continuity of its second derivative is derived here. -/
theorem exists_twice_differentiable_potential {n : ℕ} {U V : Set (Fin n → ℝ)}
    {f g : (Fin n → ℝ) → ℝ} (hU : IsOpen U) (hV : IsOpen V) (hc : IsPreconnected (U ∩ V))
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g V)
    (hfg : EqOn (fderiv ℝ f) (fderiv ℝ g) (U ∩ V)) :
    ∃ F : (Fin n → ℝ) → ℝ, ContDiffOn ℝ 2 F (U ∪ V) ∧
      EqOn (fderiv ℝ F) (fderiv ℝ f) U ∧ EqOn (fderiv ℝ F) (fderiv ℝ g) V := by
  obtain ⟨c, h⟩ := (hU.inter hV).exists_eq_add_of_fderiv_eq hc
    ((hf.mono inter_subset_left).differentiableOn (by decide))
    ((hg.mono inter_subset_right).differentiableOn (by decide)) hfg
  obtain ⟨F, hF, -, -, h₁, h₂⟩ := exists_potential_of_shift hU hV hf hg h
  exact ⟨F, hF, h₁, h₂⟩

end PotentialGluing
