/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Fair retention on peelable bundles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan describes uniform laws on finite supports. The simultaneous
balance and retention criterion for an incidence family is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PeelableSourceBundleAbstention
open Finset

/-- **Balanced retained counts on every source.** Each source is a set of disjoint
bundle identifiers. A bundle has separate counts of tickets emitting the two bit
values; its remaining tickets abstain. Fairness on nonaborting tickets of a uniform
source means the two sums are equal. An all-abstaining source also satisfies this
unconditional mass equality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan discusses uniform finite supports. The shared-bundle
fairness condition is defined here. -/
def balanced {V E : Type*} (inc : V → Finset E) (r b : E → ℕ) :=
  ∀ v, (∑ i∈inc v,r i) = ∑ i∈inc v,b i

/-- **Peelable incidence forces exact per-bundle balance and a parity loss.** Take a
finite bundle family with integral ticket capacities. Suppose every nonempty selection
has a source meeting it at just one bundle. Fairness on all sources is then equivalent
to equality of the two counts in each bundle. Under the capacity constraints the
maximum total number retained is twice the sum of the half-capacities rounded down.
It is attained exactly when each of the two counts equals that rounded half. Thus
one abstention per odd bundle suffices and is necessary at the optimum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan describes flat sources. The incidence condition and exact
retained-count optimum are proved here. -/
theorem optimum {V E : Type*} [Fintype E] (inc : V → Finset E) (cap : E → ℕ)
    (peel : ∀ S : Finset E, S.Nonempty → ∃ v i, i∈inc v ∧ i∈S ∧ ∀ j∈inc v, j∈S → j=i) :
    let full := fun i ↦ cap i/2
    let total := fun (r b : E → ℕ) ↦ ∑ i : E, (r i+b i)
    let ok := fun (r b : E → ℕ) ↦ balanced inc r b ∧ ∀ i,r i+b i≤cap i
    (∀ r b,balanced inc r b ↔ r=b) ∧ ok full full ∧
      ∀ r b,ok r b → total r b≤total full full ∧
        (total r b=total full full ↔ r=full ∧ b=full) := by
  classical
  intro full total ok
  have iffEq (r b : E → ℕ) : balanced inc r b ↔ r=b := by
    constructor
    · intro bal; by_contra unequal; let S := univ.filter (fun i ↦ r i≠b i)
      have exists' : ∃ i,r i≠b i := by by_contra! h; exact unequal (funext h)
      obtain ⟨j,hj⟩ := exists'; have jS : j∈S := by simpa [S] using hj
      obtain ⟨v,i,iv,iS,one⟩ := peel S ⟨j,jS⟩
      have rest : (∑ k∈(inc v).erase i,r k)=∑ k∈(inc v).erase i,b k := by
        apply sum_congr rfl; intro k hk; by_contra diff
        exact (mem_erase.mp hk).1 (one k (mem_erase.mp hk).2 (by simpa [S] using diff))
      have h := bal v; rw [← sum_erase_add _ r iv,← sum_erase_add _ b iv,rest] at h
      exact (mem_filter.mp iS).2 (add_left_cancel h)
    · rintro rfl v; rfl
  refine ⟨iffEq,⟨(iffEq ..).mpr rfl,fun i ↦ by dsimp [full]; omega⟩,?_⟩
  rintro r b ⟨fair,lim⟩; have rb := (iffEq r b).mp fair; subst b
  have row i : r i+r i≤full i+full i := by dsimp [full]; have := lim i; omega
  refine ⟨sum_le_sum (fun i _ ↦ row i),?_⟩; constructor
  · intro eq; have e : r=full := by
      funext i; by_contra ne; have lt : r i+r i<full i+full i := by have := row i; omega
      have s : total r r<total full full := sum_lt_sum (fun j _ ↦ row j) ⟨i,mem_univ _,lt⟩
      exact s.ne eq
    exact ⟨e,e⟩
  · rintro ⟨rfl,_⟩; rfl

end MathlibExt.InformationTheory.PeelableSourceBundleAbstention
