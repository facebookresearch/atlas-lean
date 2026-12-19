/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-!
# The universal half-exponent test on odd composite moduli

If every invertible residue has half-Fermat power equal to one of the two signs, reducing
at different prime factors rules out the negative sign. The resulting criterion uses half
the exponent in Korselt's criterion. No counts or probability bounds for witnesses enter.

## References

* Keith Conrad, *The Solovay–Strassen test*, Theorem 5.1, pp. 8–9,
  <https://kconrad.math.uconn.edu/blurbs/ugradnumthy/solovaystrassen.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **The universal half-exponent criterion for special Carmichael numbers.**
Let $n>1$ be odd and composite, and put $h=(n-1)/2$. All units modulo $n$ have $h$th power
in $\{1,-1\}$ if and only if $n$ is squarefree and $p-1$ divides $h$ for every prime divisor
$p$ of $n$. These conditions are also equivalent to every unit having $h$th power equal to $1$.

Source: Keith Conrad, *The Solovay–Strassen test*, Theorem 5.1 and proof, pp. 8–9,
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/solovaystrassen.pdf>. -/
public theorem half_exponent_carmichael (n : ℕ) (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime) :
    let h := (n-1)/2
    let signs := ∀ a : (ZMod n)ˣ, a^h = 1 ∨ a^h = -1
    let square := Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p-1 ∣ h
    let positive := ∀ a : (ZMod n)ˣ, a^h = 1
    (signs ↔ square) ∧ (square ↔ positive) := by
  intro h signs square positive
  have nz : NeZero n := ⟨by omega⟩
  have two : h*2 = n-1 := by obtain ⟨j,hj⟩ := ho; dsimp [h]; omega
  have imp (H : signs) : square := by
    have car : n.IsCarmichael := by
      refine ⟨by obtain ⟨j,hj⟩ := ho; omega,hc,?_⟩
      intro b hb
      have hnz : b ≠ 0 := fun h ↦ by simp [h] at hb; omega
      rw [Nat.probablePrime_iff_zmod_one n hnz,← ZMod.coe_unitOfCoprime b hb,
        ← Units.val_pow_eq_pow_val,← two,pow_mul]
      rcases H (ZMod.unitOfCoprime b hb) with hh|hh <;> rw [hh] <;> simp
    refine ⟨car.squarefree,?_⟩; intro p hp hpn
    let q := n/p
    have he : p*q=n := Nat.mul_div_cancel' hpn
    have cop : p.Coprime q := Nat.coprime_of_squarefree_mul (he ▸ car.squarefree)
    have qodd := ho.of_dvd_nat (show q ∣ n from he ▸ dvd_mul_left ..)
    have q1 : q ≠ 1 := fun hq ↦ hc (by rw [← he,hq,mul_one]; exact hp)
    have q2 : q ≠ 2 := by intro hq; rw [hq] at qodd; exact (by decide : ¬Odd 2) qodd
    have Hneg : (1:ZMod q) ≠ -1 := fun hh ↦ (ZMod.neg_one_eq_one_iff.mp hh.symm).elim q1 q2
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨v,hv⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (ZMod p)ˣ)
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp] at hv
    let e := (ZMod.ringEquivCongr he.symm).trans (ZMod.chineseRemainder cop)
    let u : (ZMod n)ˣ := (Units.mapEquiv e.symm.toMulEquiv)
      ((MulEquiv.prodUnits : (ZMod p × ZMod q)ˣ ≃* _).symm (v,1))
    have e1 : e u.val = (v.val,1) := by simp [u,e]; rfl
    have eq1 : (v.val)^h = 1 := by
      rcases H u with hu|hu
      · have E := congrArg (fun a : (ZMod n)ˣ ↦ (e a.val).1) hu
        simpa [Units.val_pow_eq_pow_val,map_pow,e1] using E
      · have E := congrArg (fun a : (ZMod n)ˣ ↦ (e a.val).2) hu
        exact (Hneg (by simpa [Units.val_pow_eq_pow_val,map_pow,e1] using E)).elim
    rw [← hv]; exact orderOf_dvd_of_pow_eq_one (Units.ext eq1)
  have back (H : square) : positive := by
    obtain ⟨sf,H⟩ := H
    have hd : ArithmeticFunction.carmichael n ∣ h := by
      rw [ArithmeticFunction.carmichael_factorization n]; apply Finset.lcm_dvd; intro p hp
      obtain ⟨hpr,hpn,-⟩ := Nat.mem_primeFactors.mp hp
      rw [Nat.factorization_eq_one_of_squarefree sf hpr hpn,pow_one,
        ArithmeticFunction.carmichael_of_prime hpr]
      exact H p hpr hpn
    intro a; obtain ⟨w,hw⟩ := hd; rw [hw,pow_mul,ArithmeticFunction.pow_carmichael,one_pow]
  have posSign (H : positive) : signs := fun a ↦ Or.inl (H a)
  exact ⟨⟨imp,fun H ↦ posSign (back H)⟩,⟨back,fun H ↦ imp (posSign H)⟩⟩

end MathlibExt.NumberTheory
