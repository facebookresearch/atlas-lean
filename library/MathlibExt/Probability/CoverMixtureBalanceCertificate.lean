/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.AlternatingPhaseStationaryLaws
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Balancing proposal weights for union counting

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30, for the clause-then-uniform-witness sampler,
which is the mixture `density` with uniform rows and weights proportional to witness counts. The
reciprocal-density estimator, the exact comparison and the certificate are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CoverMixtureBalanceCertificate
open Finset
variable {R I : Type*} [Fintype R] [Fintype I]

/-- **Point density of a row mixture.** A proposal first selects a row and then samples
one of its points. Each row may be uniform on its own subset, but the calculation allows
arbitrary nonnegative probability rows. The point space here is the covered union itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30: its sampler picks a clause with weight
proportional to its number of satisfying assignments, then a uniform satisfying assignment of that
clause, which is this mixture with uniform rows. Arbitrary row weights are derived here. The formula
is the row transport `AlternatingPhaseStationaryLaws.send`. -/
noncomputable abbrev density (P : R → I → ℝ) (u : R → ℝ) (x : I) :=
  AlternatingPhaseStationaryLaws.send P u x

/-- **Row sensitivity at a proposal.** Sum the row probabilities weighted by the inverse
squares of the current point densities: the value at row $r$ is
$\sum_x P_r(x)/d_u(x)^2$, where $d_u$ is the mixture density of the weights $u$. It is the
coefficient of $u_r-v_r$ in the exact expansion that `certify` states.

Source: derived here. -/
noncomputable def slope (P : R → I → ℝ) (u : R → ℝ) (r : R) := ∑ x,P r x/(density P u x)^2

/-- **Global certificate for a count mixture.** In a finite cover let two mixtures give
strictly positive density to every covered point, with both weight tables summing to $1$ and the
rival weights $v$ nonnegative. When sampling the point law of $u$, its reciprocal density has
mean the union size. Write $J(a)$ for the sum over points of the inverse mixture density of the
weights $a$. An exact comparison splits $J(v)-J(u)$ into a row-weight term and a nonnegative
quadratic remainder. If every row sensitivity is at most a common threshold attained on all rows
with nonzero weight in $u$, then $J(u)\le J(v)$, with equality exactly when the two point
densities agree everywhere. For the counting interpretation the rows and both row
weight tables are probability laws; the displayed comparison uses only the stated mass and
positivity hypotheses.

Source: derived here. -/
theorem certify (P : R → I → ℝ) (u v : R → ℝ) (pu : ∀ x, 0 < density P u x)
    (pv : ∀ x, 0 < density P v x) (nv : ∀ r, 0 ≤ v r) (su : ∑ r, u r = 1) (sv : ∑ r, v r = 1) :
    let J := fun a ↦ ∑ x,1/density P a x
    let rem := ∑ x,(density P v x-density P u x)^2 / ((density P u x)^2*density P v x)
    (∑ x,density P u x*(1/density P u x))=Fintype.card I ∧
      J v-J u=(∑ r,(u r-v r)*slope P u r)+rem ∧
      (∀ c : ℝ,(∀ r,slope P u r ≤ c) → (∀ r,u r ≠ 0 → slope P u r=c) →
        J u ≤ J v ∧ (J u=J v ↔ ∀ x,density P u x=density P v x)) := by
  intro J rem
  have lin : (∑ x,(density P u x-density P v x)/(density P u x)^2)=∑ r,(u r-v r)*slope P u r := by
    have diff x : density P u x-density P v x=∑ r,(u r-v r)*P r x := by
      simp only [density,AlternatingPhaseStationaryLaws.send,sub_mul,sum_sub_distrib]
    simp_rw [diff,sum_div]
    rw [sum_comm]; apply sum_congr rfl; intro r _; unfold slope; rw [mul_sum]
    apply sum_congr rfl; intro x _; ring
  have ex : J v-J u=(∑ r,(u r-v r)*slope P u r)+rem := by
    rw [← lin]; dsimp [J,rem]; rw [← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl; intro x _; field_simp [(pu x).ne',(pv x).ne']; ring
  refine ⟨by simp [(pu _).ne'],ex,?_⟩
  intro c cap used
  have atU : (∑ r,u r*slope P u r)=c := by
    conv_lhs => arg 2; ext r; rw [show u r*slope P u r=u r*c by by_cases h : u r=0 <;> simp_all]
    rw [← sum_mul,su,one_mul]
  have atV : (∑ r,v r*slope P u r) ≤ c := calc
    _ ≤ ∑ r,v r*c := sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (cap r) (nv r)
    _ = c := by rw [← sum_mul,sv,one_mul]
  have linear : 0 ≤ ∑ r,(u r-v r)*slope P u r := by simp_rw [sub_mul,sum_sub_distrib,atU]; linarith
  have pos x : 0 ≤ (density P v x-density P u x)^2 / ((density P u x)^2*density P v x) := by
    exact div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (pv x).le)
  have nn : 0 ≤ rem := sum_nonneg fun x _ ↦ pos x
  refine ⟨by linarith,⟨?_,?_⟩⟩
  · intro eq x; have z : rem=0 := by linarith
    have localZ := (sum_eq_zero_iff_of_nonneg (fun x _ ↦ pos x)).mp z x (mem_univ _)
    have den : 0 < (density P u x)^2*density P v x := mul_pos (sq_pos_of_pos (pu x)) (pv x)
    have sq := (div_eq_zero_iff.mp localZ).resolve_right den.ne'
    nlinarith [sq_nonneg (density P u x-density P v x)]
  · intro all; dsimp [J]; simp_rw [all]

end MathlibExt.Probability.CoverMixtureBalanceCertificate
