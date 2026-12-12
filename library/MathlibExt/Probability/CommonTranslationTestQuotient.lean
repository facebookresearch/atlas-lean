/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Testing after a shared group translation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, translations of finite sets, pp. 57–58; §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan
uses translations on bit strings and defines statistical difference. The finite abelian pair law
and exact test comparison are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CommonTranslationTestQuotient
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- **Difference masses of an ordered pair.** The entry at $d$ is the total mass
of all pairs whose second component minus the first equals $d$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, translations of finite sets, pp. 57–58; §6.1.1, Definition 6.2 and Lemma 6.3, p. 169.
Vadhan uses translations on finite bit strings. The present coordinate is the relative
displacement in a finite abelian group. -/
noncomputable def diff (p : G → G → ℝ) (d : G) := ∑ x,p x (x+d)

/-- **Pair law after one shared uniform translation.** Add the same independently
chosen uniform group element to both coordinates. The average below gives the mass at
one observed pair; it is not the law from translating the coordinates independently.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, translations of finite sets, pp. 57–58; §6.1.1, Definition 6.2 and Lemma 6.3, p. 169.
Vadhan defines statistical distance on a finite range. This experiment randomizes a pair by the
diagonal action of its group. -/
noncomputable def masked (p : G → G → ℝ) (x y : G) := (∑ t,p (x-t) (y-t))/(Fintype.card G:ℝ)

/-- **The relative displacement retains all translated testing information.** Given
two pair laws on the same finite abelian group, their translated mass is constant within
each difference class. Their half absolute-sum discrepancy equals that of their two
difference laws. Every real-valued pair test has exactly the expected acceptance of its
class average on differences; unit-interval tests stay in that interval. A test originally
depending only on the difference is unchanged by this averaging. The linear identities
also hold for signed input tables, without normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, translations of finite sets, pp. 57–58; §6.1.1, Definition 6.2 and Lemma 6.3, p. 169.
Vadhan gives a finite-event definition of statistical difference. The shared-translation
identities are proved here. -/
theorem tests (p q : G → G → ℝ) :
    let N : ℝ := Fintype.card G; let avg := fun (T : G → G → ℝ) d ↦ (∑ x,T x (x+d))/N
    (∀ x y,masked p x y=diff p (y-x)/N) ∧
      (∑ x,∑ y,|masked p x y-masked q x y|)/2=(∑ d,|diff p d-diff q d|)/2 ∧
      (∀ T,(∑ x,∑ y,masked p x y*T x y)=∑ d,diff p d*avg T d) ∧
      (∀ T,(∀ x y,T x y ∈ Set.Icc (0:ℝ) 1) → ∀ d,avg T d ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ T : G → ℝ,∀ d,avg (fun x y ↦ T (y-x)) d=T d := by
  classical
  intro N avg; have pos : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := G)
  have form (w : G → G → ℝ) (x y : G) : masked w x y=diff w (y-x)/N := by
    have e : (∑ t,w (x-t) ((x-t)+(y-x)))=∑ z,w z (z+(y-x)) := by
      simpa only [Equiv.trans_apply,Equiv.neg_apply,Equiv.coe_addLeft,sub_eq_add_neg] using
        Equiv.sum_comp ((Equiv.neg G).trans (Equiv.addLeft x)) (fun z ↦ w z (z+(y-x)))
    have h t : x-t+(y-x)=y-t := by abel
    simpa only [masked,diff,h,N] using congrArg (·/N) e
  have reindex (f : G → G → ℝ) : (∑ x,∑ y,f x y)=∑ d,∑ x,f x (x+d) := by
    rw [sum_comm (s := (univ : Finset G)) (t := univ) (f := fun d x ↦ f x (x+d))]
    apply sum_congr rfl; intro x _; exact (Equiv.sum_comp (Equiv.addLeft x) (f x)).symm
  refine ⟨form p,?_,?_,?_,?_⟩
  · rw [reindex (fun x y ↦ |masked p x y-masked q x y|)]
    simp_rw [form,add_sub_cancel_left,← sub_div,abs_div,abs_of_pos pos,sum_const,
      card_univ,nsmul_eq_mul]
    have cancel d : N*(|diff p d-diff q d|/N)=|diff p d-diff q d| := by field_simp
    simp only [show (Fintype.card G:ℝ)=N from rfl,cancel]
  · intro T; rw [reindex (fun x y ↦ masked p x y*T x y)]
    simp_rw [form,add_sub_cancel_left,← mul_sum]
    apply sum_congr rfl; intro d _; dsimp [avg]; ring
  · intro T ok d; dsimp only [avg]; refine ⟨div_nonneg (sum_nonneg (fun x _ ↦ (ok ..).1)) pos.le,?_⟩
    apply (div_le_one pos).mpr; have h := sum_le_sum (s := univ) (fun x _ ↦ (ok x (x+d)).2)
    simpa [N] using h
  · intro T d; simp only [avg,add_sub_cancel_left,sum_const,card_univ,nsmul_eq_mul]
    change N*T d/N=_; field_simp

end MathlibExt.Probability.CommonTranslationTestQuotient
