/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Mathlib.Topology.UnitInterval

@[expose] public section

namespace MathlibExt.Complexity
open Set MeasureTheory Finset
open scoped symmDiff

/-- **One uniform threshold minimizes all pairwise rounding disagreements simultaneously.**
Let $I$ be a finite index set with nonnegative weights $w_i$ and two real scores $a_i$, $b_i$
for each index. Clip a score $x$ to $c(x)=\max(-1,\min(1,x))$ and set its rank
$r(x)=(1+c(x))/2$. A threshold $t$ in $(0,1]$ makes the bit of $x$ true exactly on the event
$0<t\le r(x)$. Let $\nu$ be Lebesgue measure restricted to $(0,1]$, and let the cost be
$\frac12\sum_i w_i|c(a_i)-c(b_i)|$. Then $\nu$ is a probability measure and each event
$0<t\le r(x)$ has $\nu$-measure $r(x)$. The $\nu$-integral of
$\sum_i w_i$ times the indicator that the bits of $a_i$ and $b_i$ differ equals the cost. For
every probability measure $\mu$ and measurable events $A_i$, $B_i$ with $\mu(A_i)=r(a_i)$ and
$\mu(B_i)=r(b_i)$, the cost is at most $\sum_i w_i\,\mu(A_i\mathbin{\triangle}B_i)$. If every
$a_i$ is $1$ or $-1$, the cost is at most $\frac12\sum_i w_i|a_i-b_i|$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.34, p. 89, which asks for an expected sign-classification
error bound after a uniform random threshold. The exact disagreement identity for two arbitrary
clipped scores, optimality against other couplings of their Bernoulli outputs, and the resulting
simultaneous finite average are proved here. -/
theorem shared_threshold_rounding {I : Type*} [Fintype I] (w a b : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let clip := fun x : ℝ => max (-1) (min 1 x)
    let rank := fun x : ℝ => (1+clip x)/2
    let E := fun x => Set.Ioc 0 (rank x)
    let cost := (∑ i,w i*|clip (a i)-clip (b i)|)/2
    (IsProbabilityMeasure (volume.restrict (Set.Ioc (0:ℝ) 1)) ∧
      ∀ x, (volume.restrict (Set.Ioc (0:ℝ) 1)).real (E x) = rank x) ∧
    (∫ t in Set.Ioc (0:ℝ) 1, ∑ i,w i*(E (a i) ∆ E (b i)).indicator (fun _ => (1:ℝ)) t) = cost ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A B : I → Set Ω), (∀ i,MeasurableSet (A i)) → (∀ i,MeasurableSet (B i)) →
        (∀ i,μ.real (A i)=rank (a i)) → (∀ i,μ.real (B i)=rank (b i)) →
        cost ≤ ∑ i,w i*μ.real (A i ∆ B i)) ∧
      ((∀ i,a i=1 ∨ a i= -1) → cost ≤ (∑ i,w i*|a i-b i|)/2) := by
  classical
  intro clip rank E cost
  have bounds x : rank x∈Set.Icc (0:ℝ) 1 := by
    have l : -1 ≤ clip x := le_max_left ..
    have u : clip x ≤ 1 := max_le (by norm_num) (min_le_left ..)
    dsimp only [rank]; constructor <;> linarith
  have meas i : MeasurableSet (E (a i) ∆ E (b i)) := measurableSet_Ioc.symmDiff measurableSet_Ioc
  have subset x y : E x ∆ E y ⊆ Set.Ioc (0:ℝ) 1 := by
    intro t ht; rcases ht with ⟨h,_⟩|⟨h,_⟩ <;> exact ⟨h.1,h.2.trans (bounds _).2⟩
  have length x y : volume.real (E x ∆ E y)=|rank x-rank y| := by
    wlog h : rank x ≤ rank y generalizing x y
    · rw [symmDiff_comm,abs_sub_comm]; exact this y x (le_of_not_ge h)
    have eq : E x ∆ E y=Set.Ioc (rank x) (rank y) := by
      ext t; simp only [E,Set.mem_symmDiff,Set.mem_Ioc]; have := (bounds x).1; grind
    rw [eq,Real.volume_real_Ioc_of_le h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  have diff x y : |rank x-rank y|=|clip x-clip y|/2 := by
    rw [show rank x-rank y=(clip x-clip y)/2 by dsimp [rank]; ring,abs_div]; norm_num
  have prob i : (volume.restrict (Set.Ioc (0:ℝ) 1)).real (E (a i) ∆ E (b i))=
      |clip (a i)-clip (b i)|/2 := by
    rw [measureReal_restrict_apply (meas i),Set.inter_eq_left.mpr (subset _ _),length,diff]
  refine ⟨⟨⟨by simp⟩,fun x => ?_⟩,?_⟩
  · rw [measureReal_restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (bounds x).2),
      Real.volume_real_Ioc_of_le (bounds x).1,sub_zero]
  constructor
  · rw [integral_finsetSum]
    · dsimp only [cost]; rw [sum_div]; apply sum_congr rfl; intro i _
      rw [integral_const_mul,integral_indicator_const 1 (meas i),prob,smul_eq_mul,mul_one]; ring
    · intro i _; apply Integrable.const_mul; apply Integrable.indicator _ (meas i)
      exact integrable_const _
  refine ⟨?_,?_⟩
  · intro Ω _ μ _ A B ma mb pa pb; dsimp only [cost]; rw [sum_div]; apply sum_le_sum; intro i _
    rw [mul_div_assoc,← diff,← pa,← pb]
    exact mul_le_mul_of_nonneg_left
      (abs_measureReal_sub_le_measureReal_symmDiff (ma i).nullMeasurableSet
        (mb i).nullMeasurableSet) (hw i)
  · -- Clipping is the projection onto `[-1,1]`, which is 1-Lipschitz.
    intro _; dsimp only [cost]; apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_left _ (hw i)
    have h : (-1:ℝ) ≤ 1 := by norm_num
    have e x : clip x = projIcc (-1) 1 h x := (coe_projIcc (-1) 1 h x).symm
    rw [e,e]; exact abs_projIcc_sub_projIcc h

end MathlibExt.Complexity
