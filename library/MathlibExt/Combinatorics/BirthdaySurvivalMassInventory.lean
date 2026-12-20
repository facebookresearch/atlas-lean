/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Bucket mass identification from collision-free prefixes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random address functions and collisions, pp. 64–67. Vadhan studies hash addresses
and collisions. The first-repeat survival inversion is proved here: for one weight function used
at every draw (as for independent addresses with a common categorical law), the collision-free
sums through the alphabet size determine the multiset of weights, and conversely; the formal
statement allows arbitrary real weights.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BirthdaySurvivalMassInventory
open Finset Polynomial
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Collision-free address set after a given number of keys.** Sum over the
possible last addresses in the specified final set. Its earlier keys must have used
every other member of that set, each once. With no keys only the empty set qualifies.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random address functions and collisions, pp. 64–67. Vadhan models sequences of
addresses by finite functions. The model here uses one weight function at every draw, as for
independent addresses with a common categorical law: `reach` gives the weight of each
collision-free final set, and its sum over all sets is the first-repeat survival value. -/
noncomputable def reach (p : I → ℝ) : ℕ → Finset I → ℝ
  | 0,S => if S=∅ then 1 else 0
  | k+1,S => ∑ i ∈ S,p i*reach p k (S.erase i)

/-- **The birthday survival curve determines the whole mass multiset.** On a
known finite alphabet, the mass of any reached set of size $k$ is its product of
bucket probabilities times $k!$, and every other set has zero mass. Thus two iid
address laws give identical collision-free probabilities through the alphabet size
exactly when their multisets of probabilities agree. This recovers repeated and zero
masses on that fixed alphabet, but not the names attached to them. The identities are
polynomial, so the formal statement also allows arbitrary real entries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random address functions and collisions, pp. 64–67. Vadhan discusses independent
hash addresses and collisions. Reconstruction from collision-free prefix masses via their
coefficient polynomial is proved here. -/
theorem identify (p q : I → ℝ) :
    let masses := fun (f : I → ℝ) ↦ (univ : Finset I).val.map f
    let surv := fun f k ↦ ∑ S : Finset I,reach f k S
    (∀ f k (S : Finset I),reach f k S=if S.card=k then (k.factorial:ℝ)*∏ i ∈ S,f i else 0) ∧
      ((∀ k≤Fintype.card I,surv p k=surv q k) ↔ masses p=masses q) := by
  classical
  intro masses surv
  have exactSet (f : I → ℝ) k (S : Finset I) :
      reach f k S=if S.card=k then (k.factorial:ℝ)*∏ i ∈ S,f i else 0 := by
    induction k generalizing S with
    | zero => by_cases h : S=∅ <;> simp_all [reach]
    | succ k ih =>
      dsimp only [reach]; by_cases sz : S.card=k+1
      · rw [ite_eq_left sz]
        have cell i (hi : i ∈ S) : f i*reach f k (S.erase i)=(k.factorial:ℝ)*∏ j ∈ S,f j := by
          rw [ih,card_erase_of_mem hi,sz]; simp only [Nat.add_sub_cancel,ite_true]
          rw [← mul_prod_erase S f hi]; ring
        rw [sum_congr rfl cell,sum_const,nsmul_eq_mul,sz,Nat.factorial_succ]; push_cast; ring
      · rw [ite_eq_right sz]; apply sum_eq_zero; intro i hi
        have pos := card_pos.mpr ⟨i,hi⟩
        rw [ih,ite_eq_right (show (S.erase i).card≠k by rw [card_erase_of_mem hi]; omega),mul_zero]
  have es f k : surv f k=(k.factorial:ℝ)*(masses f).esymm k := by
    dsimp only [surv,masses]; simp_rw [exactSet]; rw [← sum_filter,Finset.esymm_map_val,mul_sum]
    congr 1; ext S; simp [mem_powersetCard]
  refine ⟨exactSet,?_⟩; constructor
  · intro h; let n := Fintype.card I
    have symm k (hk : k≤n) : (masses p).esymm k=(masses q).esymm k := by
      have eq := h k hk; rw [es,es] at eq
      exact (mul_right_inj' (by positivity : (k.factorial:ℝ)≠0)).mp eq
    let poly := fun s : Multiset ℝ ↦ (s.map fun t ↦ X-C t).prod
    have pol : poly (masses p)=poly (masses q) := by
      dsimp only [poly]; rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm]
      have card (f : I → ℝ) : (masses f).card=n := by simp [masses,n]
      rw [card,card]; apply sum_congr rfl; intro k hk
      rw [symm k (by have m := mem_range.mp hk; omega)]
    simpa [poly,roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots pol
  · intro eq k _; rw [es,es,eq]

end MathlibExt.Combinatorics.BirthdaySurvivalMassInventory
