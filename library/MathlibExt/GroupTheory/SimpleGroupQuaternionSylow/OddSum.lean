/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.BlockColumns

/-!
# The sum on odd-order elements detects the principal two-block

The odd-order indicator lies in the principal block, by the odd/even column orthogonality.
The class scalars give the converse nonvanishing since there are an odd number of odd elements.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb

open Classical in
private theorem sum_character_all {G : Type} [Group G] [Fintype G] (c : Irr G) :
    ∑ g : G, Irr.charFun G c g = if c = Irr.triv G then (Fintype.card G : ℂ) else 0 := by
  classical
  have h := charInner_orth G c (Irr.triv G)
  simp only [Irr.charFun_triv, mul_one, Nat.card_eq_fintype_card] at h
  have hne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hc : c = Irr.triv G
  · simpa [hc] using congrArg ((Fintype.card G : ℂ) * ·) h
  · simpa [hc, hne] using congrArg ((Fintype.card G : ℂ) * ·) h

open Classical in
private theorem odd_character_expansion {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    (g : G) :
    ∑ c ∈ principalCongruenceClass G I, (∑ x : G with Odd (orderOf x), Irr.charFun G c x) *
      Irr.charFun G c g = if Odd (orderOf g) then (Fintype.card G : ℂ) else 0 := by
  classical
  let B := principalCongruenceClass G I
  let χ := Irr.charFun G
  let K (x : G) := ∑ c ∈ B, χ c x * χ c g
  have hsum : (∑ x : G, K x) = Fintype.card G := by
    unfold K
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, χ, sum_character_all, ite_mul, zero_mul]
    simp [B, trivial_mem_principalCongruenceClass, Irr.charFun_triv]
  have hcross (x : G) (hx : ¬ Odd (orderOf x)) (hg : Odd (orderOf g)) : K x = 0 := by
    simpa only [K, B, χ, mul_comm] using principal_odd_even_columns I hg
      (Nat.not_odd_iff_even.mp hx)
  change ∑ c ∈ B, (∑ x : G with Odd (orderOf x), χ c x) * χ c g = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  change (∑ x : G with Odd (orderOf x), K x) = _
  by_cases hg : Odd (orderOf g)
  · rw [ite_eq_left hg, ← hsum]
    exact Finset.sum_subset (Finset.filter_subset ..) (fun x _ hx ↦
      hcross x (fun ho ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩)) hg)
  · rw [ite_eq_right hg]
    exact Finset.sum_eq_zero fun x hx ↦ principal_odd_even_columns I (Finset.mem_filter.mp hx).2
      (Nat.not_odd_iff_even.mp hg)

open Classical in
/-- **Odd-order sums vanish off the principal two-block.** For a finite group $G$, a maximal
ideal of the complex algebraic integers above two, and an ordinary irreducible character $\psi$
outside the corresponding principal block, $\sum_{g:\,|g|\ {\rm odd}}\psi(g)=0$. The identity
is included in the sum. This is the vanishing direction of the detection criterion.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§12, block orthogonality, Theorem 12.13)][dade1971simple]. -/
public theorem odd_character_sum_eq_zero_of_notMem {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    {d : Irr G} (hd : d ∉ principalCongruenceClass G I) :
    ∑ g : G with Odd (orderOf g), Irr.charFun G d g = 0 := by
  classical
  let χ := Irr.charFun G
  let B := principalCongruenceClass G I
  let A (c : Irr G) := ∑ g : G with Odd (orderOf g), χ c g
  have horth (c : Irr G) (hc : c ∈ B) : ∑ x : G, χ c x⁻¹ * χ d x = 0 := by
    have h := charInner_orth G d c
    rw [ite_eq_right (show d ≠ c from fun he ↦ hd (he ▸ hc))] at h
    simpa only [χ, mul_comm] using (mul_eq_zero.mp h).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  have hsum : ∑ x : G, (∑ c ∈ B, A c * χ c x⁻¹) * χ d x = 0 := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero fun c hc ↦ ?_
    rw [← Finset.mul_sum, horth c hc, mul_zero]
  have hex (x : G) : ∑ c ∈ B, A c * χ c x⁻¹ = if Odd (orderOf x) then (Fintype.card G : ℂ)
      else 0 := by simpa only [orderOf_inv] using odd_character_expansion I x⁻¹
  simp_rw [hex, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
