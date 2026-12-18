/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiTwoSquareCount
import Mathlib.Tactic.LinearCombination

/-!
# Separate two-square representations by their coordinate gcd

## References

* [OEIS A193138](https://oeis.org/A193138), Comments and Formula, W. Lang, 18 April 2013.
-/

namespace SumSquares

private abbrev Rep (n : ℕ) := {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = n}
private abbrev Prim (n : ℕ) := {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = n ∧ z.1.gcd z.2 = 1}

private instance (m : ℕ) : Finite (Prim m) := Finite.of_injective
  (fun z : Prim m ↦ (⟨z.val, z.prop.1⟩ : Rep m))
  (fun _ _ h ↦ Subtype.ext (congrArg (fun z : Rep m ↦ z.val) h))

/-- **Representations with prescribed gcd.** For $g>0$, multiplying both coordinates by $g$
bijects primitive signed representations of $m$ with signed representations of $g^2m$ whose
coordinate gcd is $g$.

Source: [OEIS A193138](https://oeis.org/A193138), Comments, 18 April 2013, for the signed primitive
representation convention. The fixed-gcd bijection is derived by rescaling. -/
public theorem two_square_fixed_gcd {g : ℕ} (hg : 0 < g) (m : ℕ) :
    Nat.card {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = ((g ^ 2 * m : ℕ) : ℤ) ∧ z.1.gcd z.2 = g} =
      Nat.card {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = m ∧ z.1.gcd z.2 = 1} := by
  let scale (z : Prim m) : {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = ((g ^ 2 * m : ℕ) : ℤ) ∧
      z.1.gcd z.2 = g} := ⟨(g * z.val.1, g * z.val.2), by
    constructor
    · push_cast; linear_combination (g : ℤ)^2 * z.prop.1
    · simp [Int.gcd_mul_left, z.prop.2]⟩
  have hn : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  apply (Nat.card_congr (Equiv.ofBijective scale ?_)).symm
  constructor
  · intro x y h
    exact Subtype.ext (Prod.ext (mul_left_cancel₀ hn (congrArg (fun z ↦ z.val.1) h))
      (mul_left_cancel₀ hn (congrArg (fun z ↦ z.val.2) h)))
  · rintro ⟨⟨x,y⟩, he, hd⟩
    change x.gcd y = g at hd
    obtain ⟨a,ha⟩ := hd ▸ Int.gcd_dvd_left x y
    obtain ⟨b,hb⟩ := hd ▸ Int.gcd_dvd_right x y
    subst x y
    refine ⟨⟨(a,b), ?_, ?_⟩, rfl⟩
    · apply mul_left_cancel₀ (pow_ne_zero 2 hn); push_cast at he; dsimp at he ⊢
      linear_combination he
    · rw [Int.gcd_mul_left, Int.natAbs_natCast] at hd; exact (Nat.mul_eq_left hg.ne').mp hd

/-- **Square-divisor decomposition of the two-square count.** For $n>0$, $r_2(n)$ is the sum
over $g^2\mid n$ of the signed primitive representation counts of $n/g^2$. Signs and order
are kept throughout, including points on the axes.

Source: [OEIS A193138](https://oeis.org/A193138), Comments and Formula, 18 April 2013, for the
primitive counting convention; the square-divisor decomposition is derived here by gcd
normalization. -/
public theorem representationNumber_two_by_gcd {n : ℕ} (hn : 0 < n) :
    representationNumber 2 n = ∑ g ∈ n.divisors with g ^ 2 ∣ n,
      Nat.card {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = ((n / g ^ 2 : ℕ) : ℤ) ∧ z.1.gcd z.2 = 1} := by
  classical
  let D := n.divisors.filter (fun g ↦ g ^ 2 ∣ n)
  have dvd_sq (z : Rep n) : z.val.1.gcd z.val.2 ^ 2 ∣ n := by
    have ha := Int.gcd_dvd_left z.val.1 z.val.2
    have hb := Int.gcd_dvd_right z.val.1 z.val.2
    have hh := dvd_add (pow_dvd_pow_of_dvd ha 2) (pow_dvd_pow_of_dvd hb 2)
    rw [z.prop, ← Nat.cast_pow] at hh; exact_mod_cast hh
  let idx (z : Rep n) : D := ⟨z.val.1.gcd z.val.2, Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨(dvd_pow_self _ two_ne_zero).trans (dvd_sq z), hn.ne'⟩, dvd_sq z⟩⟩
  have H (g : D) : Nat.card {z : Rep n // idx z = g} = Nat.card (Prim (n / g.val^2)) := by
    obtain ⟨hdiv,hsq⟩ := Finset.mem_filter.mp g.prop
    have hg := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdiv).1 hn
    have e : {z : Rep n // idx z = g} ≃
        {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = (n : ℤ) ∧ z.1.gcd z.2 = g.val} :=
      ⟨fun z ↦ ⟨z.val.val, z.val.prop, congrArg Subtype.val z.prop⟩,
        fun z ↦ ⟨⟨z.val,z.prop.1⟩, Subtype.ext z.prop.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hprod : g.val ^ 2 * (n / g.val ^ 2) = n := Nat.mul_div_cancel' hsq
    have Hfix := two_square_fixed_gcd (g := g.val) hg (n / g.val ^ 2)
    rw [hprod] at Hfix
    exact (Nat.card_congr e).trans Hfix
  rw [representationNumber_two_eq, Fintype.card_eq_nat_card,
    ← Nat.card_congr (Equiv.sigmaFiberEquiv idx),
    Nat.card_sigma, Finset.sum_congr rfl (fun g _ ↦ H g)]
  exact Finset.sum_coe_sort D (fun g ↦ Nat.card (Prim (n / g ^ 2)))

end SumSquares
