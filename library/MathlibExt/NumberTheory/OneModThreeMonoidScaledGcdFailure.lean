/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic

/-!
# A gcd lost under common multiplication in a congruence monoid

## References

* F. Lemmermeyer, [*Elementary Number Theory*, Homework 2 solutions](http://www.fen.bilkent.edu.tr/~franz/nth06/hwnt02a.pdf),
  Spring 2006, remark after problem 1, p. 2.
-/

namespace MetaMathlibExt

/-- **The multiplicative monoid of positive integers congruent to one modulo three.**
The elements are the natural numbers $n$ such that $n\equiv1\pmod3$, with ordinary
multiplication. Divisibility in this monoid requires the quotient to belong to it as well.

Source: F. Lemmermeyer, [*Elementary Number Theory*, Homework 2 solutions](http://www.fen.bilkent.edu.tr/~franz/nth06/hwnt02a.pdf),
remark after problem 1, p. 2, considers this monoid. -/
@[expose] public def oneModThreeMonoid : Submonoid ℕ where
  carrier := {n | n % 3 = 1}
  one_mem' := rfl
  mul_mem' := by intro a b ha hb; change a*b%3=1; rw [Nat.mul_mod,ha,hb]

private abbrev M := oneModThreeMonoid
private lemma forget {a b : M} (h : a ∣ b) : a.val ∣ b.val :=
  let ⟨k,hk⟩ := h; ⟨k.val,congrArg Subtype.val hk⟩

/-- **Multiplying four and ten by twenty-two destroys their gcd in the one-mod-three monoid.**
Let $M$ be the positive integers congruent to one modulo three. Under divisibility in $M$,
$4$ and $10$ have just one common divisor, $1$. After multiplying both by $22$, the common
divisors are $1,4,22$; neither $4$ nor $22$ divides the other, so $88$ and $220$ have no gcd.

Source: F. Lemmermeyer, [*Elementary Number Theory*, Homework 2 solutions](http://www.fen.bilkent.edu.tr/~franz/nth06/hwnt02a.pdf),
remark after problem 1, p. 2, gives the gcd, the failure after scaling, and the two incomparable
common divisors. The exhaustive list of common divisors is derived here. -/
public theorem one_mod_three_monoid_scaled_gcd_failure :
    let a : oneModThreeMonoid := ⟨4,rfl⟩
    let b : oneModThreeMonoid := ⟨10,rfl⟩
    let c : oneModThreeMonoid := ⟨22,rfl⟩
    (∀ d, d ∣ a ∧ d ∣ b ↔ d=1) ∧
      (∀ d, d ∣ c*a ∧ d ∣ c*b ↔ d=1 ∨ d=a ∨ d=c) ∧
      ¬ ∃ g, g ∣ c*a ∧ g ∣ c*b ∧ ∀ d, d ∣ c*a → d ∣ c*b → d ∣ g := by
  let a : M := ⟨4,rfl⟩; let b : M := ⟨10,rfl⟩; let c : M := ⟨22,rfl⟩
  have first (d : M) : d ∣ a ∧ d ∣ b ↔ d=1 := by
    constructor
    · rintro ⟨ha,hb⟩; apply Subtype.ext
      have hd := Nat.dvd_gcd (forget ha) (forget hb)
      change d.val ∣ Nat.gcd 4 10 at hd; rw [show Nat.gcd 4 10=2 by decide] at hd
      have hm : d.val%3=1 := d.property
      have := Nat.le_of_dvd (by decide : 0<2) hd; change d.val=1; omega
    · rintro rfl; exact ⟨one_dvd _,one_dvd _⟩
  have scaled (d : M) : d ∣ c*a ∧ d ∣ c*b ↔ d=1 ∨ d=a ∨ d=c := by
    constructor
    · rintro ⟨ha,hb⟩; have hd := Nat.dvd_gcd (forget ha) (forget hb)
      change d.val ∣ Nat.gcd 88 220 at hd; rw [show Nat.gcd 88 220=44 by decide] at hd
      have hm : d.val%3=1 := d.property; have h := Nat.le_of_dvd (by decide : 0<44) hd
      have H : ∀ i : Fin 45, i.val ∣ 44 → i.val%3=1 → i.val=1 ∨ i.val=4 ∨ i.val=22 := by decide
      rcases H ⟨d.val,by omega⟩ hd hm with he|he|he
      · exact Or.inl (Subtype.ext he)
      · exact Or.inr (Or.inl (Subtype.ext he))
      · exact Or.inr (Or.inr (Subtype.ext he))
    · rintro (he|he|he) <;> rw [he]
      · exact ⟨one_dvd _,one_dvd _⟩
      · refine ⟨dvd_mul_left a c,?_⟩
        let z : M := ⟨55,rfl⟩; exact ⟨z,Subtype.ext (show 22*10=4*55 by decide)⟩
      · exact ⟨dvd_mul_right ..,dvd_mul_right ..⟩
  refine ⟨first,scaled,?_⟩; rintro ⟨g,hg,hg',h⟩
  have ha := (scaled a).mpr (Or.inr (Or.inl rfl)); have hc := (scaled c).mpr (Or.inr (Or.inr rfl))
  have da := forget (h a ha.1 ha.2); have dc := forget (h c hc.1 hc.2)
  rcases (scaled g).mp ⟨hg,hg'⟩ with he|he|he <;> rw [he] at da dc
  · exact (by decide : ¬22 ∣ 1) dc
  · exact (by decide : ¬22 ∣ 4) dc
  · exact (by decide : ¬4 ∣ 22) da

end MetaMathlibExt
