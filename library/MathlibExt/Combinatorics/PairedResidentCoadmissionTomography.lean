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
# Hidden simultaneous writes in paired resident slots

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary writes and collisions, pp. 66–67. Vadhan describes dictionary writes and hash
collisions. The paired-slot admission scheme and identification from stationary residents are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PairedResidentCoadmissionTomography
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Stationary pair balance for two write-admission slots.** The slot marginals
are $p,q$ and their total write rates are $A,B$. Each round is idle, writes just one slot, or
writes the same key to both. A unilateral admission leaves the other key unchanged. The
simultaneous write rate for key $i$ is $z_i$. The update type and incoming keys are jointly
independent of the prior residents.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary writes and collisions, pp. 66–67. Vadhan discusses dictionary writes and
address collisions. This pair of admission slots and its balance equation are defined here. -/
def balance (p q : I → ℝ) (A B : ℝ) (z : I → ℝ) (K : I → I → ℝ) :=
  ∀ i j,(A+B-∑ v,z v)*K i j=(A*p i-z i)*q j+p i*(B*q j-z j)+(if i=j then z i else 0)

/-- **Joint residents identify unobserved coadmission rates.** Assume positive key
weights in both slot marginals and for each key choose two comparison keys different from
it and each other. For given marginal write rates and a positive union rate, the reported
stationary pair table gives each simultaneous-write mass divided by the union rate. Their
sum identifies the union rate and hence all simultaneous masses. Only one stationary pair
table is needed, not a write log. In the probabilistic interpretation rates and state masses
are valid probabilities; the identification uses the displayed balance alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary writes and collisions, pp. 66–67. Vadhan describes hashed dictionary writes.
The paired-slot model and diagonal-event recovery formula are proved here. -/
theorem recover (p q : I → ℝ) (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i) (A B : ℝ)
    (K : I → I → ℝ) (s t : I → I) (sj : ∀ i, s i ≠ i) (tj : ∀ i, t i ≠ i) (apart : ∀ i, s i ≠ t i) :
    let u := fun z : I → ℝ ↦ A+B-∑ i,z i
    let c := fun i ↦ K i i-(p i/p (s i))*K (s i) i-(q i/q (t i))*K i (t i)+
      (p i/p (s i))*(q i/q (t i))*K (s i) (t i)
    let good := fun z ↦ balance p q A B z K ∧ 0 < u z
    (∀ z,good z → (∀ i,u z*c i=z i) ∧ u z*(1+∑ i,c i)=A+B) ∧
      ((∃ z,good z) → 0 < A+B → ∃! z,good z) ∧
      (∀ z,good z → 0 < A+B → u z=(A+B)/(1+∑ i,c i) ∧ ∀ i,z i=(A+B)*c i/(1+∑ j,c j)) := by
  intro u c good
  have data (z : I → ℝ) (ok : good z) : (∀ i,u z*c i=z i) ∧ u z*(1+∑ i,c i)=A+B := by
    have row i j : u z*K i j=(A*p i-z i)*q j+p i*(B*q j-z j)+(if i=j then z i else 0) := ok.1 i j
    have hit i : u z*c i=z i := by
      have a := row i i; have b := row (s i) i; have d := row i (t i); have e := row (s i) (t i)
      rw [ite_eq_left rfl] at a; rw [ite_eq_right (sj i),add_zero] at b
      rw [ite_eq_right (Ne.symm (tj i)),add_zero] at d; rw [ite_eq_right (apart i),add_zero] at e
      let l := p i/p (s i); let r := q i/q (t i)
      have x : l*p (s i)=p i := div_mul_cancel₀ _ (pp _).ne'
      have y : r*q (t i)=q i := div_mul_cancel₀ _ (pq _).ne'
      change u z*(K i i-l*K (s i) i-r*K i (t i)+l*r*K (s i) (t i))=z i
      calc u z*(K i i-l*K (s i) i-r*K i (t i)+l*r*K (s i) (t i))=
              u z*K i i-l*(u z*K (s i) i)-r*(u z*K i (t i))+l*r*(u z*K (s i) (t i)) := by ring
           _ = z i := by rw [a,b,d,e,← x,← y]; ring
    refine ⟨hit,?_⟩; have sum := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ ↦ hit i)
    rw [← mul_sum] at sum; dsimp only [u] at sum ⊢; linarith only [sum]
  have inverse (z : I → ℝ) (ok : good z) (positive : 0 < A+B) :
      u z=(A+B)/(1+∑ i,c i) ∧ ∀ i,z i=(A+B)*c i/(1+∑ j,c j) := by
    obtain ⟨per,total⟩ := data z ok; have den : 1+(∑ i,c i)≠0 := by
      intro falseEq; rw [falseEq,mul_zero] at total; linarith
    refine ⟨(eq_div_iff den).mpr total,?_⟩; intro i; rw [← per,← total]; field_simp [den]
  refine ⟨data,?_,inverse⟩; rintro ⟨z,ok⟩ pos; refine ⟨z,ok,?_⟩
  intro alt works; funext i; exact ((inverse _ works pos).2 i).trans ((inverse _ ok pos).2 i).symm

end MathlibExt.Combinatorics.PairedResidentCoadmissionTomography
