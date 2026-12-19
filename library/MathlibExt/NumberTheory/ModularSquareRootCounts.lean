/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Square roots of odd residues and of unity

## References

* K. Conrad, *Hensel's lemma*, Theorem 4.5; *The Chinese remainder theorem*, Theorem 4.8.
-/

namespace ZMod
open Finset

private noncomputable def squareFiberEquiv {R : Type*} [CommRing R] (u : Rˣ) :
    {x : Rˣ // x ^ 2 = u} ≃ {x : R // x ^ 2 = (u : R)} where
  toFun x := ⟨x.val, by simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val x.property⟩
  invFun x := by
    have hx : IsUnit x.val := (isUnit_pow_iff two_ne_zero).mp (by rw [x.property]; exact u.isUnit)
    exact ⟨hx.unit, Units.ext (by simp [x.property])⟩
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl

private lemma dyadic {k : ℕ} :
    let G := (ZMod (2 ^ (k+3)))ˣ
    let res := ZMod.unitsMap (show 8 ∣ 2 ^ (k+3) by rw [pow_add]; exact dvd_mul_left ..)
    let f : G →* G := powMonoidHom 2
    f.range = res.ker ∧ Nat.card f.ker = 4 := by
  let G := (ZMod (2 ^ (k+3)))ˣ
  have hd : 8 ∣ 2 ^ (k+3) := by rw [pow_add]; exact dvd_mul_left ..
  let res := ZMod.unitsMap hd
  let f : G →* G := powMonoidHom 2
  change f.range = res.ker ∧ Nat.card f.ker = 4
  have h8 : Nat.card (ZMod 8)ˣ = 4 := by
    rw [Nat.card_eq_fintype_card, card_units_eq_totient]; decide
  have hG : Nat.card G = 4 * 2^k := by
    change Nat.card (ZMod (2^(k+3)))ˣ = _
    rw [Nat.card_eq_fintype_card, card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two,
      pow_add]; simp; ring
  have hker : Nat.card res.ker = 2^k := by
    have h := Subgroup.card_ker_mul_card_of_surjective (ZMod.unitsMap_surjective hd)
    change Nat.card res.ker * Nat.card (ZMod 8)ˣ = Nat.card G at h
    rw [h8, hG] at h; omega
  have hin : f.range ≤ res.ker := by
    rintro _ ⟨x,rfl⟩
    change res (x^2) = 1
    rw [map_pow]; exact (by decide : ∀ b : (ZMod 8)ˣ, b^2=1) _
  have hlow : 2^k ≤ Nat.card f.range := by
    let v : G := unitFive
    have h₁ : Subgroup.zpowers (f v) ≤ f.range := Subgroup.zpowers_le_of_mem ⟨v, rfl⟩
    have H := Subgroup.card_le_of_le h₁
    rw [Nat.card_zpowers] at H
    have hord : orderOf v = 2^(k+1) := by
      change orderOf (unitFive : (ZMod (2^(k+3)))ˣ) = _
      rw [orderOf_unitFive]; congr 1
    change orderOf (v^2) ≤ _ at H
    rw [orderOf_pow_of_dvd two_ne_zero (by rw [hord, pow_succ]; exact dvd_mul_left ..), hord,
      pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)] at H
    exact H
  have heq := Subgroup.eq_of_le_of_card_ge hin (hker ▸ hlow)
  refine ⟨heq, ?_⟩
  have H := Subgroup.card_ker_mul_card_range f
  rw [heq, hker, hG] at H
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) k) H

/-- **Four or no square roots modulo a power of two.** For $k\ge0$ and odd $a$, the congruence
$x^2=a\pmod{2^{k+3}}$ has exactly four solution classes if $a\equiv1\pmod8$, and none otherwise.

Source: K. Conrad, [*Hensel's lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf), §4, Theorem 4.5, p. 7, for the mod-eight criterion in the 2-adic units. The finite multiplicity is derived here from the squaring map. -/
public theorem card_sq_eq_odd_two_pow (k a : ℕ) (ha : Odd a) :
    Nat.card {x : ZMod (2 ^ (k + 3)) // x ^ 2 = (a : ZMod (2 ^ (k + 3)))} =
      if a ≡ 1 [MOD 8] then 4 else 0 := by
  let u := unitOfCoprime a (ha.coprime_two_right.pow_right (k+3))
  let G := (ZMod (2^(k+3)))ˣ
  let f : G →* G := powMonoidHom 2
  have hd : 8 ∣ 2^(k+3) := by rw [pow_add]; exact dvd_mul_left ..
  let res := unitsMap hd
  obtain ⟨hr, hk⟩ := dyadic (k := k)
  change f.range = res.ker at hr
  have htest : u ∈ f.range ↔ a ≡ 1 [MOD 8] := by
    rw [hr, MonoidHom.mem_ker, Units.ext_iff]
    change castHom hd (ZMod 8) (a : ZMod (2^(k+3))) = 1 ↔ _
    rw [map_natCast]; simpa only [Nat.cast_one] using natCast_eq_natCast_iff a 1 8
  rw [← coe_unitOfCoprime a (ha.coprime_two_right.pow_right (k+3)),
    ← Nat.card_congr (squareFiberEquiv u)]
  change Nat.card {x : G // f x = u} = _
  by_cases h : a ≡ 1 [MOD 8]
  · rw [ite_eq_left h]; obtain ⟨b, hb⟩ := htest.mpr h
    rw [← hb]
    exact (Nat.card_congr (f.fiberEquivKer b)).trans hk
  · rw [ite_eq_right h]
    have : IsEmpty {x : G // f x = u} := ⟨fun x => h (htest.mp ⟨x.val, x.property⟩)⟩
    exact Nat.card_of_isEmpty

private lemma odd_local {p j : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hj : j ≠ 0) :
    Nat.card {x : ZMod (p^j) // x^2=1} = 2 := by
  let G := (ZMod (p^j))ˣ
  have : IsCyclic G := isCyclic_units_of_prime_pow p hp hp₂ j
  have : NeZero (p^j) := ⟨pow_ne_zero j hp.ne_zero⟩
  have he := Nat.card_congr (squareFiberEquiv (1 : G))
  change Nat.card (powMonoidHom 2 : G →* G).ker = Nat.card {x : ZMod (p^j) // x^2=1} at he
  rw [← he, IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, card_units_eq_totient]
  apply Nat.gcd_eq_right
  exact even_iff_two_dvd.mp (Nat.totient_even (by
    have := Nat.le_self_pow hj p; have := hp.two_le; omega))

/-- **Number of square roots of unity modulo $n$.** For $n>0$, each distinct odd prime divisor
contributes a factor of two. The factor from $2^e\parallel n$ is one for $e=0,1$, two for
$e=2$, and four for $e\ge3$.

Source: K. Conrad, [*The Chinese remainder theorem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf), §4, Theorem 4.8 and Example 4.9, p. 7, for the product of local counts. The prime-power factors are evaluated here. -/
public theorem card_sq_eq_one_all {n : ℕ} (hn : n ≠ 0) :
    Nat.card {x : ZMod n // x ^ 2 = 1} =
      (if n.factorization 2 ≤ 1 then 1 else if n.factorization 2 = 2 then 2 else 4) *
        2 ^ (n.primeFactors.erase 2).card := by
  classical
  let e := ZMod.equivPi n hn
  have hprod : Nat.card {x : ZMod n // x ^ 2 = 1} =
      ∏ p : n.primeFactors, Nat.card {x : ZMod (p ^ n.factorization p) // x^2=1} := by
    rw [← Nat.card_pi]; apply Nat.card_congr
    let P (p : n.primeFactors) (x : ZMod (p ^ n.factorization p)) := x^2=1
    refine (e.toEquiv.subtypeEquiv (q := fun y => ∀ p, P p (y p)) ?_).trans
      (Equiv.subtypePiEquivPi (p := P))
    intro x; change x^2=1 ↔ ∀ p : n.primeFactors, (e x p)^2=1
    rw [← e.injective.eq_iff, map_pow, map_one, funext_iff]; rfl
  rw [hprod, Finset.prod_coe_sort n.primeFactors
    (fun p : ℕ => Nat.card {x : ZMod (p ^ n.factorization p) // x^2=1})]
  let D (j : ℕ) := if j ≤ 1 then 1 else if j = 2 then 2 else 4
  have hodd (p : ℕ) (hp : p ∈ n.primeFactors.erase 2) :
      Nat.card {x : ZMod (p ^ n.factorization p) // x^2=1} = 2 := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    exact odd_local (Nat.prime_of_mem_primeFactors hmem) hne
      (by simpa only [← n.support_factorization, Finsupp.mem_support_iff] using hmem)
  change (∏ p ∈ n.primeFactors, Nat.card {x : ZMod (p ^ n.factorization p) // x^2=1}) =
    D (n.factorization 2) * _
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← prod_erase_mul _ _ h2, prod_congr rfl hodd, prod_const, mul_comm]
    congr 1
    have hlocal (j : ℕ) : Nat.card {x : ZMod (2^j) // x^2=1} = D j := by
      rcases j with _ | _ | _ | j
      · rw [Nat.card_eq_fintype_card]; decide
      · rw [Nat.card_eq_fintype_card]; decide
      · rw [Nat.card_eq_fintype_card]; decide
      · simpa [D, Nat.ModEq] using card_sq_eq_odd_two_pow j 1 (by decide)
    exact hlocal _
  · rw [← erase_eq_of_notMem h2, prod_congr rfl hodd, prod_const]
    have hj : n.factorization 2 = 0 := by
      simpa only [← n.support_factorization, Finsupp.notMem_support_iff] using h2
    simp [hj, D, h2]

end ZMod
