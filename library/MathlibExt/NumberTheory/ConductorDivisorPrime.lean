/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.OrderOfConductor
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# The prime of an order above a divisor of the conductor

## References

* K. Conrad, *The conductor ideal of an order*, §3.
-/

namespace NumberField
variable {K : Type*} [Field K] [NumberField K]

private lemma residue_integer {c p : ℕ} (hp : p ∣ c) (x : orderOfConductor K c) :
    ∃ m : ℤ, ∀ (Q : Ideal (orderOfConductor K c)), Q.IsPrime → (p : orderOfConductor K c) ∈ Q →
      x - m ∈ Q := by
  obtain ⟨m,y,hy,hx⟩ := x.property
  obtain ⟨k,hk⟩ := hp
  refine ⟨m, fun Q hQ hP => hQ.mem_of_pow_mem 2 ?_⟩
  let t : orderOfConductor K c := ⟨c*(k*y^2), 0, k*y^2,
    mul_mem (natCast_mem _ _) (pow_mem hy _), by simp⟩
  have he : (x-(m : orderOfConductor K c))^2 = t * p := by
    apply Subtype.ext
    change ((x : K) - m)^2 = ((c : K) * ((k : K)*y^2)) * p
    rw [hx]
    have H : (c : K) = p*k := by exact_mod_cast hk
    rw [H]; ring
  rw [he]; exact Q.mul_mem_left t hP

/-- **The prime above a conductor divisor.** Let $K$ be a number field of degree at least two,
$c>0$, and $p$ a prime dividing $c$. In the order $O=\mathbb Z+c\mathcal O_K$ there is just
one prime ideal containing $p$. Its quotient has $p$ elements and the ideal consists of
$p\mathbb Z+c\mathcal O_K$.

Source: K. Conrad, [*The conductor ideal of an order*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/conductor.pdf), §3, Theorem 3.15, p. 9. -/
public theorem prime_over_conductor_divisor {c p : ℕ} (hc : 0 < c) (hp : p.Prime) (hd : p ∣ c)
    (hK : 2 ≤ Module.finrank ℚ K) :
    ∃ P : Ideal (orderOfConductor K c), P.IsPrime ∧ (p : orderOfConductor K c) ∈ P ∧
      Nat.card ((orderOfConductor K c) ⧸ P) = p ∧
      (∀ Q : Ideal (orderOfConductor K c), Q.IsPrime → (p : orderOfConductor K c) ∈ Q → Q = P) ∧
      ∀ x : orderOfConductor K c, x ∈ P ↔ ∃ (m : ℤ) (y : K), y ∈ integralClosure ℤ K ∧
        (x : K) = (p : K) * m + (c : K) * y := by
  classical
  let O := orderOfConductor K c
  have : Fact p.Prime := ⟨hp⟩
  let e := RingEquiv.ofBijective _
    (quotientLift_intCastRingHom_bijective_orderOfConductor (K := K) c hc hK)
  let π : O →+* ZMod p := (ZMod.castHom hd (ZMod p)).comp
    (((e.symm.trans (Int.quotientSpanNatEquivZMod c)).toRingHom).comp (Ideal.Quotient.mk _))
  have hs : Function.Surjective π := fun a => by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a; exact ⟨m, map_intCast π m⟩
  let P := RingHom.ker π
  have hmax : P.IsMaximal := RingHom.ker_isMaximal_of_surjective π hs
  have hprime := hmax.isPrime
  have hpm : (p : O) ∈ P := by change π _ = 0; rw [map_natCast, ZMod.natCast_self]
  refine ⟨P, hprime, hpm, (Nat.card_congr (π.quotientKerEquivOfSurjective hs).toEquiv).trans
    (Nat.card_zmod p), ?_, ?_⟩
  · intro Q hQ hq
    apply Eq.symm; apply hmax.eq_of_le hQ.ne_top
    intro x hx
    obtain ⟨m, hm⟩ := residue_integer hd x
    have hmp : (m : O) ∈ P := (P.sub_mem_iff_right hx).mp (hm P hprime hpm)
    change π (m : O) = 0 at hmp
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hmp
    obtain ⟨b,hb⟩ := hmp
    have hmQ : (m : O) ∈ Q := by rw [hb]; push_cast; exact Q.mul_mem_right _ hq
    exact (Q.sub_mem_iff_left hmQ).mp (hm Q hQ hq)
  · intro x
    have vanish (m : ℤ) (y : K) (hy : y ∈ integralClosure ℤ K)
        (hxy : (x : K) = m + (c : K)*y) : π x = (m : ZMod p) := by
      let C := ((orderOfConductor K c).comap (integralClosure ℤ K).val).conductorIdeal.comap
        (Subalgebra.inclusion (isOrder_orderOfConductor (K := K) c hc).le_integralClosure).toRingHom
      have hmem : x-(m : O) ∈ C := by
        rw [Ideal.mem_comap, conductorIdeal_orderOfConductor c hK, Ideal.mem_span_singleton']
        refine ⟨⟨y,hy⟩, Subtype.ext ?_⟩
        change y * c = (x : K) - m; rw [hxy]; ring
      have heq := (Ideal.Quotient.eq (I := C)).mpr hmem
      calc π x = π (m : O) := congrArg
            ((ZMod.castHom hd (ZMod p)).comp
              (e.symm.trans (Int.quotientSpanNatEquivZMod c)).toRingHom) heq
           _ = _ := map_intCast _ _
    constructor
    · intro hx
      obtain ⟨m,y,hy,hxy⟩ := x.property
      have H := vanish m y hy hxy
      change π x = 0 at hx
      obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp (H.symm.trans hx)
      refine ⟨b,y,hy,?_⟩; rw [hxy,hb]; push_cast; rfl
    · rintro ⟨b,y,hy,hxy⟩
      change π x = 0
      rw [vanish ((p : ℤ)*b) y hy (by push_cast; exact hxy)]
      push_cast; simp

end NumberField
