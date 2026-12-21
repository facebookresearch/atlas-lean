/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Tactic.Linarith

/-!
# The integer lower bound on additive energy

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §3.5, Proposition 3.12.
-/

namespace Finset
open scoped Pointwise

private lemma balanced {ι : Type*} (S : Finset ι) (f : ι → ℕ) {t r : ℕ} (hr : r ≤ S.card)
    (hm : ∑ i ∈ S, f i = S.card * t + r) :
    let L := (S.card - r) * t ^ 2 + r * (t + 1) ^ 2
    L ≤ ∑ i ∈ S, f i ^ 2 ∧ ((∑ i ∈ S, f i ^ 2) = L ↔ ∀ i ∈ S, f i = t ∨ f i = t + 1) := by
  intro L
  let d (i : ι) : ℤ := (f i - (t : ℤ)) * (f i - (t : ℤ) - 1)
  have hd (i : ι) : 0 ≤ d i := by
    dsimp [d]; rcases le_or_gt (f i) t with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hM : (∑ i ∈ S, (f i : ℤ)) = (S.card : ℤ) * t + r := by exact_mod_cast hm
  have eqn : (∑ i ∈ S, d i) = (∑ i ∈ S, ((f i : ℤ)^2)) - L := by
    have term (i : ι) : d i = (f i : ℤ)^2 - (2*t+1 : ℤ)*f i + t*(t+1 : ℤ) := by dsimp [d]; ring
    simp_rw [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, hM, sum_const,nsmul_eq_mul]
    dsimp [L]; push_cast [Nat.cast_sub hr]; ring
  have hnonneg := sum_nonneg (s := S) fun i _ => hd i
  have hcast : (∑ i ∈ S, ((f i : ℤ)^2)) = ↑(∑ i ∈ S, f i^2) := by push_cast; rfl
  rw [hcast] at eqn
  rw [eqn] at hnonneg
  constructor
  · omega
  · have hzero : (∑ i ∈ S, d i) = 0 ↔ _ := sum_eq_zero_iff_of_nonneg (fun i _ => hd i)
    have heq : (∑ i ∈ S, f i^2) = L ↔ (∑ i ∈ S, d i) = 0 := by
      rw [eqn,sub_eq_zero]; exact_mod_cast Iff.rfl
    rw [heq,hzero]; apply forall_congr'; intro i; apply forall_congr'; intro _
    simp only [d,mul_eq_zero]; omega

/-- **Sharp additive-energy bound from integer representation counts.**
Let $A,B$ be nonempty finite subsets of a commutative additive monoid, $m=|A||B|$, and
$s=|A+B|$. Write $m=st+r$ with $0\le r<s$. If $E$ counts ordered quadruples in $A^2\times B^2$
with equal pair sums, then $E\ge(s-r)t^2+r(t+1)^2$. Equality holds precisely when every
sum in $A+B$ has either $t$ or $t+1$ representations in $A\times B$.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §3.5, Proposition 3.12 and proof, pp. 15–16, for the representation-count method. The integer bound and equality criterion are derived here. -/
public theorem energy_minimum_at_balanced_fibers {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    let s := (A + B).card
    let m := A.card * B.card
    let t := m / s
    let r := m % s
    let L := (s - r) * t ^ 2 + r * (t + 1) ^ 2
    L ≤ A.addEnergy B ∧ (A.addEnergy B = L ↔ ∀ z ∈ A+B,
      let c := ((A ×ˢ B).filter fun u => u.1 + u.2 = z).card
      c = t ∨ c = t + 1) := by
  intro s m t r L
  have hs : 0 < s := (hA.add hB).card_pos
  have hmass : ∑ z ∈ A+B, ((A ×ˢ B).filter fun u => u.1+u.2=z).card = s*t+r := by
    have hm : ((A ×ˢ B : Finset _) : Set _).MapsTo (fun u : G × G => u.1+u.2) (↑(A+B) : Set G) :=
      fun _ hu => add_mem_add (mem_product.mp hu).1 (mem_product.mp hu).2
    rw [← card_eq_sum_card_fiberwise hm, card_product]; exact (Nat.div_add_mod m s).symm
  rw [addEnergy_eq_sum_sq']; exact balanced _ _ (Nat.mod_lt m hs).le hmass

end Finset
