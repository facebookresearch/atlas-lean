/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Integer sets with both large energy and a large sumset

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), example after Proposition 3.12.
-/

namespace Finset
open scoped Pointwise

/-- **A large additive energy does not force a small doubling constant.**
For a natural number $m$, let $I=\{1,\ldots,m\}\subset\mathbb Z$ and let
$H=\{(m+1)2^j:0\le j<m\}$. Then $A=I\cup H$ has $2m$ elements, $|A+A|\ge m^2$, and
$2E(A,A)\ge m^3$, where $E(A,A)$ counts ordered quadruples in $A$ with equal pair sums.
The interval supplies the energy and the mixed sums from $I+H$ supply the sumset bound.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §3.5, example after Proposition 3.12, p. 16, for combining an interval with separated powers. The precise family and the constants here are derived independently. -/
public theorem large_energy_large_sumset_family (m : ℕ) :
    let I := Icc (1 : ℤ) m
    let H := (range m).image fun j => ((m : ℤ) + 1) * 2 ^ j
    let A := I ∪ H
    A.card = 2 * m ∧ m ^ 2 ≤ (A + A).card ∧ m ^ 3 ≤ 2 * A.addEnergy A := by
  intro I H A
  let b : ℤ := m+1
  have hb : 0 < b := by dsimp [b]; omega
  have hi : I.card = m := by simp [I, Int.card_Icc]
  have hh : H.card = m := by
    change ((range m).image fun j => b*2^j).card = m
    rw [card_image_of_injective,card_range]
    intro i j e; exact (pow_right_strictMono₀ (by decide : (1 : ℤ) < 2)).injective
      (mul_left_cancel₀ hb.ne' e)
  have disj : Disjoint I H := by
    rw [disjoint_left]; intro x hx hxx
    obtain ⟨j,-,rfl⟩ := mem_image.mp hxx
    have := (mem_Icc.mp hx).2
    have hp : 1 ≤ (2 : ℤ)^j := one_le_pow₀ (by decide)
    dsimp [b] at hb; nlinarith
  have ha : I ⊆ A := subset_union_left
  have hha : H ⊆ A := subset_union_right
  refine ⟨by rw [card_union_of_disjoint disj,hi,hh]; omega,?_,?_⟩
  · let g (u : ℤ × ℕ) := u.1+b*2^u.2
    calc m^2 = (I ×ˢ range m).card := by rw [card_product,hi,card_range,pow_two]
         _ ≤ _ := by
          apply card_le_card_of_injOn g
          · rintro ⟨x,j⟩ h
            obtain ⟨hx,hj⟩ := mem_product.mp h
            exact add_mem_add (ha hx) (hha (mem_image.mpr ⟨j,hj,rfl⟩))
          · rintro ⟨x,i⟩ hx ⟨y,j⟩ hy e
            obtain ⟨xl,xu⟩ := mem_Icc.mp (mem_product.mp hx).1
            obtain ⟨yl,yu⟩ := mem_Icc.mp (mem_product.mp hy).1
            change x+b*2^i = y+b*2^j at e
            have e' := congrArg (· % b) e
            simp only [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega : 0 ≤ x)
              (by dsimp [b]; omega : x < b), Int.emod_eq_of_lt (by omega : 0 ≤ y)
              (by dsimp [b]; omega : y < b)] at e'
            subst y; apply congrArg (Prod.mk x)
            exact (pow_right_strictMono₀ (by decide : (1 : ℤ) < 2)).injective
              (mul_left_cancel₀ hb.ne' (add_left_cancel e))
  · have hbound : (I+I).card ≤ 2*m := calc
      _ ≤ (Icc (1 : ℤ) (2*m)).card := by
        apply card_le_card; intro x hx; obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
        have := mem_Icc.mp hy; have := mem_Icc.mp hz; apply mem_Icc.mpr; omega
      _ = _ := by rw [Int.card_Icc]; omega
    have hE := le_card_add_mul_addEnergy I I
    rw [hi] at hE
    have hE' := hE.trans (Nat.mul_le_mul_right (I.addEnergy I) hbound)
    have hsup := addEnergy_mono ha ha
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · apply Nat.le_of_mul_le_mul_left _ hm
      calc m*m^3 = m^2*m^2 := by ring
           _ ≤ _ := hE'
           _ ≤ m*(2*A.addEnergy A) := by nlinarith

end Finset
