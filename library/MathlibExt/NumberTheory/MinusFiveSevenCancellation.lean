/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Cancellation at a prime of the integers of the minus-five quadratic field

We detect exact orders, not just a lower bound for the order of a sum. Reductions modulo
49 and 2401 give the upper bounds, and the lower bounds are explicit ideal memberships.

## References

* K. Conrad, *Ostrowski for number fields*, Example 2.2, p. 1,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskinumbfield.pdf>.
-/

namespace Zsqrtd

private instance mfscInst1 : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev R := Zsqrtd (-5)
private abbrev q : R := ⟨4,1⟩
private abbrev x : R := ⟨1,2⟩
private abbrev y : R := ⟨8,9⟩
private abbrev P : Ideal R := Ideal.span {7,q}

private def red {n : ℕ} (a : ZMod n) (h : a * a = ((-5 : ℤ) : ZMod n)) : R →+* ZMod n :=
  lift ⟨a,h⟩

private lemma pow_test {n : ℕ} (a : ZMod n) (h : a * a = ((-5 : ℤ) : ZMod n))
    (hc : (7 : ZMod n) ∣ red a h q) (k : ℕ) (hz : (7 : ZMod n) ^ k = 0) {b : R}
    (hb : b ∈ P ^ k) : red a h b = 0 := by
  let f := red a h
  have hm : Ideal.map f P ≤ Ideal.span {(7 : ZMod n)} := by
    apply Ideal.map_le_iff_le_comap.mpr; rw [Ideal.span_le]; rintro z (rfl | rfl)
    · change f 7 ∈ Ideal.span {(7 : ZMod n)}; rw [map_ofNat]; exact Ideal.mem_span_singleton_self _
    · exact Ideal.mem_span_singleton.mpr hc
  have hh := Ideal.mem_map_of_mem f hb
  rw [Ideal.map_pow] at hh
  have hle := Ideal.pow_right_mono hm k
  have H := hle hh
  rw [Ideal.span_singleton_pow,hz,Ideal.span_singleton_zero] at H; exact H

/-- **A jump in the valuation at seven in the minus-five quadratic field.**
In the ring $R=\mathbb Z[\sqrt{-5}]$ put $P=(7,4+\sqrt{-5})$, $x=1+2\sqrt{-5}$, and
$y=8+9\sqrt{-5}$. The ideal $P$ is prime. Both $x$ and $y$ have exact $P$-order one,
whereas their sum has exact $P$-order three; exact order $m$ means membership in $P^m$
but not in $P^{m+1}$.

Source: K. Conrad, *Ostrowski for number fields*, Example 2.2, p. 1,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskinumbfield.pdf>. -/
public theorem minus_five_seven_cancellation :
    let P := Ideal.span {(7 : Zsqrtd (-5)),⟨4,1⟩}
    let x : Zsqrtd (-5) := ⟨1,2⟩; let y : Zsqrtd (-5) := ⟨8,9⟩
    P.IsPrime ∧ x ∈ P ∧ x ∉ P^2 ∧ y ∈ P ∧ y ∉ P^2 ∧ x+y ∈ P^3 ∧ x+y ∉ P^4 := by
  change P.IsPrime ∧ _
  let f := red (3 : ZMod 7) (by decide)
  have h7 : (7 : R) ∈ P := Ideal.subset_span (by simp)
  have hq : q ∈ P := Ideal.subset_span (by simp)
  have hk : P = RingHom.ker f := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro z (rfl | rfl) <;> change f _ = 0 <;> decide +kernel
    · intro z hz
      have he : ((z.re - 4*z.im : ℤ) : ZMod 7) = 0 := by
        change (z.re : ZMod 7) + z.im*3 = 0 at hz
        push_cast; grind only
      obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he
      have H : z = (m:R)*7 + (z.im:R)*q := by
        ext <;> simp [q]; omega
      exact H ▸ P.add_mem (P.mul_mem_left _ h7) (P.mul_mem_left _ hq)
  have prime : P.IsPrime := hk ▸ RingHom.ker_isPrime f
  have hboth (z : R) (hn : z ∈ P^2) : red (17 : ZMod 49) (by decide) z = 0 :=
    pow_test _ _ ⟨3,by decide⟩ 2 (by decide) hn
  have hlast (hn : x+y ∈ P^4) : red (997 : ZMod 2401) (by decide) (x+y) = 0 :=
    pow_test _ _ ⟨143,by decide⟩ 4 (by decide) hn
  have h2x : x ∈ P := (show (2:R)*q-7 = x by decide +kernel) ▸ P.sub_mem (P.mul_mem_left _ hq) h7
  have h2y : y ∈ P := (show (9:R)*q-4*7 = y by decide +kernel) ▸
    P.sub_mem (P.mul_mem_left _ hq) (P.mul_mem_left _ h7)
  refine ⟨prime,h2x,fun h ↦ (by decide +kernel : red (17 : ZMod 49) (by decide) x ≠ 0) (hboth x h),
    h2y,fun h ↦ (by decide +kernel : red (17 : ZMod 49) (by decide) y ≠ 0) (hboth y h),?_,
    fun h ↦ (by decide +kernel : red (997 : ZMod 2401) (by decide) (x+y) ≠ 0) (hlast h)⟩
  have h7q : (7:R)^2*q ∈ P^3 := Ideal.mul_mem_mul (Ideal.pow_mem_pow h7 2) hq
  have hqq : q^2*(7:R) ∈ P^3 := Ideal.mul_mem_mul (Ideal.pow_mem_pow hq 2) h7
  have hv : (7:R)^3-7^2*q-2*(q^2*7)+4*q^3 = x+y := by decide +kernel
  rw [← hv]
  exact (P^3).add_mem ((P^3).sub_mem ((P^3).sub_mem (Ideal.pow_mem_pow h7 3) h7q)
    ((P^3).mul_mem_left _ hqq)) ((P^3).mul_mem_left _ (Ideal.pow_mem_pow hq 3))

end Zsqrtd
