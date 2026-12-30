/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Covariance of ranks against overlapping reference panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle samples, p. 24; §3.5.4, variance and independence in sampling, pp. 68–69. Vadhan
analyzes independent oracle samples and pairwise cancellations. The two-target panel-rank design
and its overlap inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedPanelRankCovariance
open Finset
variable {I Ω A X : Type*} [Fintype Ω] [Fintype A] [Fintype X] [DecidableEq I]

/-- **Rank count against a reference panel.** Score each included reference against
one target. An indicator for the strict order counts strict wins; ties and other conventions
can instead be specified by the comparison function.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle samples, p. 24; §3.5.4, variance and independence in sampling, pp. 68–69. Vadhan
samples finite scores and averages them. This panel records an additive comparison statistic. -/
noncomputable def rank (S : Finset I) (score : A → X → ℝ) (x : I → X) (a : A) :=
  ∑ i ∈ S,score a (x i)

/-- **Overlap recovered from two panel ranks.** Assume a common reference marginal
and independent pairs at distinct slots, specified by their finite marginal identities.
Draw two targets independently of each other and the references from the same law. The
cross-covariance of the ranks equals the number of reused slots times the reference variance
of the target-averaged comparison. A positive variance permits exact division to recover the
overlap. No assumption that all reference slots are jointly independent is necessary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle samples, p. 24; §3.5.4, variance and independence in sampling, pp. 68–69. Vadhan
expands sampling variance into pair moments. The shared-reference rank formula and overlap
recovery are proved here. -/
theorem overlap (S T : Finset I) (p : Ω → ℝ) (w : X → ℝ) (v : A → ℝ)
    (R : Ω → I → X) (score : A → X → ℝ) (unit : (∑ x, w x) = 1)
    (one : ∀ i (f : X → ℝ), (∑ s, p s * f (R s i)) = ∑ x, w x * f x)
    (two : ∀ i j, i ≠ j → ∀ f g : X → ℝ, (∑ s, p s * (f (R s i) * g (R s j))) =
      (∑ x, w x * f x) * (∑ x, w x * g x)) :
    let F := fun x ↦ ∑ a,v a*score a x; let m := ∑ x,w x*F x
    let V := ∑ x,w x*(F x-m)^2
    let avg := fun U ↦ ∑ s,p s*(∑ a,v a*rank U score (R s) a)
    let joint := ∑ s,p s*(∑ a,v a*(∑ b,v b*(rank S score (R s) a*rank T score (R s) b)))
    avg S=S.card*m ∧ avg T=T.card*m ∧ joint-avg S*avg T=(S ∩ T).card*V ∧
      (0<V → ((S ∩ T).card:ℝ)=(joint-avg S*avg T)/V) := by
  classical
  intro F m V avg joint
  have pass (U : Finset I) s : (∑ a,v a*rank U score (R s) a)=∑ i ∈ U,F (R s i) := by
    dsimp [rank,F]; simp_rw [mul_sum]; rw [sum_comm]
  have mean U : avg U=U.card*m := by
    dsimp only [avg]; simp_rw [pass,mul_sum]; rw [sum_comm]; simp_rw [one]; simp [m]
  have factor s : (∑ a,v a*(∑ b,v b*(rank S score (R s) a*rank T score (R s) b)))=
      (∑ i ∈ S,F (R s i))*(∑ j ∈ T,F (R s j)) := by
    rw [← pass,← pass,sum_mul]; apply sum_congr rfl; intro a _
    rw [mul_sum,mul_sum]; apply sum_congr rfl; intro b _; ring
  have square : (∑ x,w x*(F x)^2)=m*m+V := by
    have cell x : w x*(F x-m)^2=w x*(F x)^2-2*m*(w x*F x)+m^2*w x := by ring
    dsimp only [V]; simp_rw [cell,sum_add_distrib,sum_sub_distrib,← mul_sum,unit]
    change _=m*m+(_-2*m*m+_); ring
  have ij i j : (∑ s,p s*(F (R s i)*F (R s j)))=m*m+(if i=j then V else 0) := by
    by_cases e : i=j
    · subst j; simp only [ite_true]; simpa only [← sq] using (one i (fun x ↦ (F x)^2)).trans square
    · rw [ite_eq_right e,add_zero]; exact two i j e F F
  have expand : joint=∑ i ∈ S,∑ j ∈ T,∑ s,p s*(F (R s i)*F (R s j)) := by
    dsimp only [joint]; simp_rw [factor,sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl
    intro i _; rw [sum_comm]
  have moment : joint=(S.card:ℝ)*T.card*(m*m)+(S ∩ T).card*V := by
    rw [expand]; simp_rw [ij,sum_add_distrib]; simp
    ring
  refine ⟨mean S,mean T,?_,?_⟩
  · rw [moment,mean,mean]; ring
  · intro pos; apply (eq_div_iff pos.ne').mpr; rw [moment,mean,mean]; ring

end MathlibExt.Probability.SharedPanelRankCovariance
