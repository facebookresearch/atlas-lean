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
# Two-step detection of persistent walk randomness

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions and powers, pp. 35–37. Vadhan describes finite walk transition
powers. The persistent-versus-fresh environment model and its diagonal identification criterion
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FrozenStepEnvironmentDefect
open Finset
variable {I S : Type*} [Fintype I] [Fintype S]

/-- **Two-step return mass.** Use the first table for the outward step and the
second for the return. Sum over the intermediate state. The tables may coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions and powers, pp. 35–37. Vadhan uses powers of a finite walk
matrix. This readout allows the environment to change between the two steps. -/
noncomputable def back (P Q : I → I → ℝ) (i : I) := ∑ j,P i j*Q j i

/-- **Persistent-environment return premium.** Let finitely many transition tables
satisfy detailed balance for the same positive state masses. Draw an environment from
a nonnegative normalized law. At each start the return probability using that table
twice exceeds or equals the fresh-environment return probability. The gap is a sum of
entry variances with weights $m_i/m_j$. Equality at that start means its outgoing row
is constant on the environment support. Equality at every start identifies every
supported table with the mean table. The identity itself needs neither nonnegative
entries nor stochastic rows; both are needed for the walk interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions and powers, pp. 35–37. Vadhan gives the matrix evolution of graph
walks. The comparison between frozen and refreshed environments is proved here. -/
theorem detect (p : S → ℝ) (nn : ∀ s, 0 ≤ p s) (unit : ∑ s, p s = 1)
    (m : I → ℝ) (pos : ∀ i, 0 < m i) (P : S → I → I → ℝ)
    (rev : ∀ s i j, m i * P s i j = m j * P s j i) :
    let A := fun i j ↦ ∑ s,p s*P s i j
    let gap := fun i ↦ (∑ s,p s*back (P s) (P s) i)-back A A i
    (∀ i,gap i=∑ j,∑ s,p s*(m i/m j)*(P s i j-A i j)^2) ∧
      (∀ i,0≤gap i ∧ (gap i=0 ↔ ∀ s,0<p s → P s i=A i)) ∧
      ((∀ i,gap i=0) ↔ ∀ s,0<p s → P s=A) := by
  intro A gap
  have reverse s i j : P s j i=(m i/m j)*P s i j := by
    have z := rev s i j; field_simp [(pos j).ne']; linarith
  have avg i j : A j i=(m i/m j)*A i j := by
    dsimp only [A]; rw [mul_sum]; apply sum_congr rfl; intro s _; rw [reverse s i j]; ring
  have cell i j : (∑ s,p s*(P s i j*P s j i))-A i j*A j i=
      ∑ s,p s*(m i/m j)*(P s i j-A i j)^2 := by
    have term s : p s*(m i/m j)*(P s i j-A i j)^2=p s*(P s i j*P s j i)-
        (2*(m i/m j)*A i j)*(p s*P s i j)+p s*((m i/m j)*(A i j)^2) := by rw [reverse s i j]; ring
    simp_rw [term,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,unit]; rw [avg i j]
    change _=_-2*(m i/m j)*A i j*A i j+_; ring
  have id i : gap i=∑ j,∑ s,p s*(m i/m j)*(P s i j-A i j)^2 := by
    dsimp only [gap,back]; simp_rw [mul_sum]; rw [sum_comm,← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ cell i j
  have ge i j s : 0≤p s*(m i/m j)*(P s i j-A i j)^2 := by positivity [nn s,pos i,pos j]
  have test i : 0≤gap i ∧ (gap i=0 ↔ ∀ s,0<p s → P s i=A i) := by
    rw [id]; refine ⟨sum_nonneg (fun j _ ↦ sum_nonneg (fun s _ ↦ ge i j s)),⟨?_,?_⟩⟩
    · intro z s ps; funext j
      have r := (sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ sum_nonneg (fun s _ ↦ ge i j s))).mp z j (mem_univ _)
      have v := (sum_eq_zero_iff_of_nonneg (fun s _ ↦ ge i j s)).mp r s (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp v).resolve_left
        (mul_pos ps (div_pos (pos _) (pos _))).ne'))
    · intro flat; apply sum_eq_zero; intro j _; apply sum_eq_zero; intro s _
      by_cases z : p s=0; · simp [z]
      rw [congrFun (flat s (lt_of_le_of_ne (nn s) (Ne.symm z))) j]; simp
  refine ⟨id,test,⟨?_,?_⟩⟩
  · intro z s ps; funext i; exact (test i).2.mp (z i) s ps
  · intro all i; exact (test i).2.mpr (fun s ps ↦ congrFun (all s ps) i)

end MathlibExt.Probability.FrozenStepEnvironmentDefect
