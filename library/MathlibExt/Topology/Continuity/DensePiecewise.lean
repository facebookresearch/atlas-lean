/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.RatLemmas

/-!
# Continuity where two pieces meet densely

At a boundary point, every neighborhood meets both pieces. If their formulas are
continuous at that point, a continuous splice must have the limit of both formulas.
For the rational and irrational pieces of the real line, this test applies everywhere.
-/

public section

open Set Filter Topology

namespace Function

open Classical in
/-- **Agreement of two continuous formulas at a boundary point.**
Let $S$ be a subset of a topological space $X$ and $a$ a point of its boundary. Suppose
$f,g:X\to Y$ are continuous at $a$, with $Y$ Hausdorff. The function equal to $f$ on
$S$ and to $g$ off $S$ is continuous at $a$ if and only if $f(a)=g(a)$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.2, Exercise 3.2.3, p. 127, https://www.jirka.org/ra/. The exercise treats two particular real
formulas. The boundary-point criterion with Hausdorff target is derived here. -/
theorem continuousAt_piecewise_iff_eq_on_frontier {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {s : Set X} {f g : X → Y} {a : X}
    (ha : a ∈ frontier s) (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (s.piecewise f g) a ↔ f a = g a := by
  rw [frontier_eq_closure_inter_closure] at ha
  constructor
  · intro hp
    have h₁ := tendsto_nhds_unique_of_frequently_eq hp.tendsto hf.tendsto
      ((mem_closure_iff_frequently.mp ha.1).mono fun x hx ↦ s.piecewise_eq_of_mem f g hx)
    have h₂ := tendsto_nhds_unique_of_frequently_eq hp.tendsto hg.tendsto
      ((mem_closure_iff_frequently.mp ha.2).mono fun x hx ↦ s.piecewise_eq_of_notMem f g hx)
    exact h₁.symm.trans h₂
  · intro he
    have hval : s.piecewise f g a = g a := by
      by_cases hs : a ∈ s
      · exact (s.piecewise_eq_of_mem f g hs).trans he
      · exact s.piecewise_eq_of_notMem f g hs
    change Tendsto (s.piecewise f g) (𝓝 a) (𝓝 (s.piecewise f g a))
    rw [hval]
    apply Tendsto.piecewise _ (hg.tendsto.mono_left inf_le_left)
    rw [← he]
    exact hf.tendsto.mono_left inf_le_left

private lemma mem_frontier_rationals (a : ℝ) : a ∈ frontier (range (Rat.cast : ℚ → ℝ)) := by
  rw [frontier_eq_closure_inter_closure]
  exact ⟨Rat.denseRange_cast a, dense_irrational a⟩

open Classical in
/-- **Continuity points of the rational identity and irrational square splice.**
Let $F(x)=x$ for rational $x$ and $F(x)=x^2$ for irrational $x$. For any $a\in\mathbb R$,
$F$ is continuous at $a$ if and only if $a=0$ or $a=1$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.2, Exercise 3.2.3, p. 127, https://www.jirka.org/ra/. The exercise asks about $1$ and $2$;
the classification at all real points is derived here. -/
theorem continuousAt_rat_id_irrational_sq_iff (a : ℝ) :
    ContinuousAt ((range (Rat.cast : ℚ → ℝ)).piecewise id (fun x : ℝ ↦ x ^ 2)) a ↔
      a = 0 ∨ a = 1 := by
  have hs : ContinuousAt (fun x : ℝ ↦ x ^ 2) a := continuousAt_id.pow 2
  rw [continuousAt_piecewise_iff_eq_on_frontier (mem_frontier_rationals a) continuousAt_id hs]
  change a = a ^ 2 ↔ _
  constructor
  · intro h
    have hz : a * (a - 1) = 0 := by nlinarith
    exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp
  · rintro (rfl | rfl) <;> norm_num

open Classical in
/-- **The identity–square splice at one and two.**
The real function taking the value $x$ on rational inputs $x$ and $x^2$ on irrational
inputs is continuous at $1$ and discontinuous at $2$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.2, Exercise 3.2.3, p. 127, https://www.jirka.org/ra/. -/
theorem rat_id_irrational_sq_continuousAt_one_not_two :
    let F := (range (Rat.cast : ℚ → ℝ)).piecewise id (fun x : ℝ ↦ x ^ 2)
    ContinuousAt F 1 ∧ ¬ ContinuousAt F 2 := by
  exact ⟨(continuousAt_rat_id_irrational_sq_iff 1).mpr (Or.inr rfl), fun h ↦ by
    have hh := (continuousAt_rat_id_irrational_sq_iff 2).mp h
    norm_num at hh⟩

/-- **Decomposition of a prescribed continuous function into nowhere continuous summands.**
For every continuous $h:\mathbb R\to\mathbb R$ there exist real functions $f,g$,
neither continuous at any real point, such that $f+g=h$ pointwise.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.2, Exercise 3.2.9, p. 128, https://www.jirka.org/ra/. The exercise asks for an example with
continuous sum; the decomposition of an arbitrary prescribed continuous function is derived
here. -/
theorem exists_nowhere_continuous_summands (h : ℝ → ℝ) (hc : Continuous h) :
    ∃ f g : ℝ → ℝ, (∀ a, ¬ ContinuousAt f a) ∧ (∀ a, ¬ ContinuousAt g a) ∧ f + g = h := by
  classical
  let f : ℝ → ℝ := (range (Rat.cast : ℚ → ℝ)).piecewise (fun _ ↦ 0) (fun _ ↦ 1)
  let g (y : ℝ) := h y - f y
  have hbad (a : ℝ) : ¬ ContinuousAt f a := fun hh ↦ zero_ne_one
    ((continuousAt_piecewise_iff_eq_on_frontier (mem_frontier_rationals a)
      continuousAt_const continuousAt_const).mp hh)
  refine ⟨f, g, hbad, ?_, ?_⟩
  · intro a hga
    have hadd := hc.continuousAt.sub hga
    apply hbad a
    have heq : h - g = f := funext fun _ ↦ sub_sub_cancel _ _
    rwa [heq] at hadd
  · ext x
    change f x + (h x - f x) = h x
    ring

/-- **Two nowhere continuous real functions with continuous sum.**
There exist $f,g:\mathbb R\to\mathbb R$ such that both are discontinuous at every
real point and their pointwise sum is continuous.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.2, Exercise 3.2.9, p. 128, https://www.jirka.org/ra/. -/
theorem exists_nowhere_continuous_continuous_add :
    ∃ f g : ℝ → ℝ, (∀ a, ¬ ContinuousAt f a) ∧ (∀ a, ¬ ContinuousAt g a) ∧
      Continuous (f + g) := by
  obtain ⟨f, g, hf, hg, he⟩ := exists_nowhere_continuous_summands id continuous_id
  exact ⟨f, g, hf, hg, he ▸ continuous_id⟩

end Function
