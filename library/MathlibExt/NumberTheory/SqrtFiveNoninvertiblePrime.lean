/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.FractionalIdeal.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# A noninvertible prime in the quadratic order of radicand five

## References

* K. Conrad, *Ideal classes and the Kronecker bound*, Example 1.2.
-/

namespace Zsqrtd
open scoped nonZeroDivisors
private abbrev R := Zsqrtd 5
private abbrev w : R := ⟨1, 1⟩
private abbrev P : Ideal R := Ideal.span {2,w}
private abbrev J : Ideal R := Ideal.span {2}

private lemma generator_two : (2 : R) ∈ P := Ideal.subset_span (Set.mem_insert _ _)
private lemma generator_w : w ∈ P := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

private lemma isPrimeP : P.IsPrime := by
  let f : R →+* ZMod 2 := Zsqrtd.lift ⟨1, by decide⟩
  have he : P = RingHom.ker f := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro a ha; rcases ha with rfl | ha
      · exact (by decide : f 2 = 0)
      · obtain rfl := Set.mem_singleton_iff.mp ha; exact (by decide : f w = 0)
    · intro z hz
      change (z.re : ZMod 2) + z.im * 1 = 0 at hz
      have hh : (2 : ℤ) ∣ z.re-z.im := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re-z.im) 2).mp
        rw [Int.cast_sub]
        have he : (z.im : ZMod 2) + z.im = 0 := (by decide : ∀ t : ZMod 2, t+t=0) _
        linear_combination hz-he
      obtain ⟨k,hk⟩ := hh
      apply Ideal.mem_span_pair.mpr; refine ⟨(k : R), (z.im : R), ?_⟩
      ext <;> simp [w]; omega
  rw [he]; exact RingHom.ker_isPrime _

private lemma squareP : P * P = J * P := by
  apply le_antisymm
  · rw [show P * P = Ideal.span {(2 : R)*2, 2*w, w*2, w*w} from Ideal.span_pair_mul_span_pair ..]
    apply Ideal.span_le.mpr
    have ht : (2 : R) ∈ J := Ideal.mem_span_singleton_self _
    intro x hx; rcases hx with rfl | rfl | rfl | hx
    · exact Ideal.mul_mem_mul ht generator_two
    · exact Ideal.mul_mem_mul ht generator_w
    · rw [mul_comm w (2 : R)]; exact Ideal.mul_mem_mul ht generator_w
    · obtain rfl := Set.mem_singleton_iff.mp hx
      rw [show w*w = 2*(2+w) by decide]
      exact Ideal.mul_mem_mul ht (P.add_mem generator_two generator_w)
  · exact mul_le_mul_left (show J ≤ P from (Ideal.span_singleton_le_iff_mem _).mpr generator_two) P

/-- **A noninvertible prime of a nonmaximal quadratic order.** In $R=\mathbb Z[\sqrt5]$, the
ideal $P=(2,1+\sqrt5)$ is prime and satisfies $P^2=(2)P$ but $P\ne(2)$. In particular it is
not invertible as a fractional ideal of $R$.

Source: K. Conrad, [*Ideal classes and the Kronecker bound*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgroupKronecker.pdf), Example 1.2, p. 1. -/
public theorem sqrtFive_noninvertible_prime :
    let P : Ideal (Zsqrtd 5) := Ideal.span {2, (⟨1, 1⟩ : Zsqrtd 5)}
    let J : Ideal (Zsqrtd 5) := Ideal.span {2}
    P.IsPrime ∧ P ^ 2 = J * P ∧ P ≠ J ∧
      ¬ IsUnit (P : FractionalIdeal (Zsqrtd 5)⁰ (FractionRing (Zsqrtd 5))) := by
  have hne : P ≠ J := by
    intro he
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp (he ▸ generator_w : w ∈ J)
    have hi := congrArg Zsqrtd.im ha
    change a.re*0+a.im*2=1 at hi; omega
  refine ⟨isPrimeP, (pow_two P).trans squareP, hne, ?_⟩
  intro h
  let e := FractionalIdeal.coeIdealHom R⁰ (FractionRing R)
  have he := congrArg e squareP
  simp only [map_mul] at he
  exact hne ((FractionalIdeal.coeIdeal_injective' le_rfl) (h.mul_right_cancel he))

end Zsqrtd
