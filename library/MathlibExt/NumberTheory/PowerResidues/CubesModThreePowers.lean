/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cubes modulo powers of three

## References

* Keith Conrad, [*Hensel’s lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf), §4, Example 4.3 and Theorem 4.7, pp. 7–8.
-/

namespace ZMod

/-- **Unit cubes modulo powers of three.** For $k\ge2$, a unit modulo $3^k$ has exactly three
cube roots if it reduces to $1$ or $-1$ modulo $9$, and none otherwise.

Source: K. Conrad, [*Hensel’s lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf),
§4, Example 4.3, Theorem 4.7 and Remark 4.8, pp. 7–8, for the modulo-nine test on $3$-adic units;
the finite-level count modulo $3^k$ is derived here from the index of the cubes in the cyclic unit
group. -/
public theorem card_unit_cubes_three_pow (n : ℕ) (a : (ZMod (3 ^ (n + 2)))ˣ) :
    let π := unitsMap (show 9 ∣ 3 ^ (n + 2) from pow_dvd_pow 3 (by omega : 2 ≤ n + 2))
    Nat.card {x : (ZMod (3 ^ (n + 2)))ˣ // x^3 = a} = if π a = 1 ∨ π a = -1 then 3 else 0 := by
  classical
  let G := (ZMod (3 ^ (n + 2)))ˣ
  let f := powMonoidHom (α := G) 3
  let f₉ := powMonoidHom (α := (ZMod 9)ˣ) 3
  let π := unitsMap (show 9 ∣ 3 ^ (n + 2) from pow_dvd_pow 3 (by omega : 2 ≤ n + 2))
  have : IsCyclic G := isCyclic_units_of_prime_pow 3 Nat.prime_three (by decide) _
  have : IsCyclic (ZMod 9)ˣ := isCyclic_units_of_prime_pow 3 Nat.prime_three (by decide) 2
  have H₉ : f₉.range.index = 3 := by
    rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, card_units_eq_totient]; decide
  have H : f.range.index = 3 := by
    rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, card_units_eq_totient,
      Nat.totient_prime_pow_succ Nat.prime_three, Nat.gcd_eq_right_iff_dvd]
    exact (dvd_pow_self 3 (by omega : n+1 ≠ 0)).trans (dvd_mul_right _ _)
  have Hπ := (f₉.range).index_comap_of_surjective (unitsMap_surjective (show 9 ∣ 3 ^ (n + 2) from
    pow_dvd_pow 3 (by omega : 2 ≤ n + 2)))
  change (f₉.range.comap π).index = _ at Hπ
  have leq : f.range ≤ f₉.range.comap π := by
    rintro _ ⟨x, rfl⟩; exact ⟨π x, (π.map_pow x 3).symm⟩
  have heq : f.range = f₉.range.comap π := by
    apply Subgroup.eq_of_le_of_card_ge leq
    have h₁ := f.range.card_mul_index; have h₂ := (f₉.range.comap π).card_mul_index
    rw [H] at h₁; rw [Hπ, H₉] at h₂
    exact (Nat.mul_right_cancel (by decide : 0 < 3) (h₂.trans h₁.symm)).le
  have finiteTest (u : (ZMod 9)ˣ) : u ∈ f₉.range ↔ u = 1 ∨ u = -1 := by
    change (∃ v : (ZMod 9)ˣ, v^3=u) ↔ _; revert u; decide
  have hm : a ∈ f.range ↔ π a = 1 ∨ π a = -1 := by rw [heq]; exact finiteTest _
  dsimp only
  by_cases ha : π a = 1 ∨ π a = -1
  · rw [ite_eq_left ha]; obtain ⟨x,hx⟩ := hm.mpr ha
    change Nat.card (f ⁻¹' {a}) = 3
    rw [← hx, Nat.card_congr (f.fiberEquivKer x), ← Subgroup.index_range, H]
  · rw [ite_eq_right ha]
    have : IsEmpty {x : G // x^3 = a} := ⟨fun x ↦ ha (hm.mp ⟨x.val,x.prop⟩)⟩
    exact Nat.card_of_isEmpty

end ZMod
