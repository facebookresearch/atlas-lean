/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-! # A principal quotient and its two prime factors in the quadratic ring of two -/

namespace MetaMathlibExt
open Ideal
private abbrev R := Zsqrtd 2
private def ev (n : ℕ) (r : ℤ) (h : (r : ZMod n) * r = 2) : R →+* ZMod n :=
  Zsqrtd.lift ⟨r,by simpa using h⟩
private lemma sur {n r h} : Function.Surjective (ev n r h) := by
  intro y; obtain ⟨a,A⟩ := ZMod.intCast_surjective y; exact ⟨a,by rw [map_intCast,A]⟩
private lemma kernel (n : ℕ) (r : ℤ) (h : (r : ZMod n) * r = 2) (a b : ℤ)
    (Z : ev n r h ⟨a, b⟩ = 0) (div : ∀ k y : ℤ, (⟨a,b⟩:R)∣⟨n*k-r*y,y⟩) :
    span {(⟨a,b⟩:R)}=RingHom.ker (ev n r h) := by
  refine le_antisymm ((span_singleton_le_iff_mem _).mpr Z) ?_
  rintro ⟨x,y⟩ H; change (x:ZMod n)+y*r=0 at H
  have V : ((x+y*r:ℤ):ZMod n)=0 := by push_cast; exact H
  obtain ⟨k,E⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp V
  apply mem_span_singleton.mpr
  convert div k y using 2; linear_combination E

/-- **The quotient by four plus seven square roots of two is the residue ring modulo 82.**
The square root maps to $58$ modulo $82$. The two prime factors have residue cardinalities
$2$ and $41$; at the latter the marked root is $17$, not $-17$.

Source: K. Conrad, [*Unique factorization of ideals*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/idealfactor.pdf),
Example 7.3, p. 15. The quotient map, factorization and root orientation are derived here. -/
public theorem norm_eighty_two_quotient_and_oriented_prime_factors_in_sqrt_two :
    let A := Zsqrtd 2; let s : A := ⟨0,1⟩
    let I := span {(⟨4,7⟩:A)}; let P := span {s}; let Q := span {(⟨7,2⟩:A)}
    (∃ e : A ⧸ I ≃+* ZMod 82, e (Ideal.Quotient.mk I s)=58) ∧ I=P*Q ∧ P.IsPrime ∧ Q.IsPrime ∧
    (∃ e : A ⧸ P ≃+* ZMod 2, e (Ideal.Quotient.mk P s)=0) ∧
    (∃ e : A ⧸ Q ≃+* ZMod 41, e (Ideal.Quotient.mk Q s)=17) ∧
    (∃ e : A ⧸ span {(⟨7,-2⟩:A)} ≃+* ZMod 41, e (Ideal.Quotient.mk _ s)= -17) ∧
    span {(⟨7,-2⟩:A)}≠Q := by
  have K := kernel 82 58 (by decide) 4 7 (by decide +kernel) (by
    intro k y; refine ⟨⟨-4*k+3*y,7*k-5*y⟩,?_⟩; apply Zsqrtd.ext <;> dsimp <;> ring)
  have P := kernel 2 0 (by decide) 0 1 (by decide +kernel) (by
    intro k y; refine ⟨⟨y,k⟩,?_⟩; apply Zsqrtd.ext <;> dsimp <;> ring)
  have Q := kernel 41 17 (by decide) 7 2 (by decide +kernel) (by
    intro k y; refine ⟨⟨7*k-3*y,-2*k+y⟩,?_⟩; apply Zsqrtd.ext <;> dsimp <;> ring)
  have B := kernel 41 (-17) (by decide) 7 (-2) (by decide +kernel) (by
    intro k y; refine ⟨⟨7*k+3*y,2*k+y⟩,?_⟩; apply Zsqrtd.ext <;> dsimp <;> ring)
  let _ : Fact (Nat.Prime 41) := ⟨by decide⟩
  dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [K]; exact ⟨RingHom.quotientKerEquivOfSurjective sur,by rfl⟩
  · rw [span_singleton_mul_span_singleton]; rfl
  · rw [P]; exact RingHom.ker_isPrime _
  · rw [Q]; exact RingHom.ker_isPrime _
  · rw [P]; exact ⟨RingHom.quotientKerEquivOfSurjective sur,by rfl⟩
  · rw [Q]; exact ⟨RingHom.quotientKerEquivOfSurjective sur,by rfl⟩
  · rw [B]; exact ⟨RingHom.quotientKerEquivOfSurjective sur,by decide +kernel⟩
  · intro E; have V : (⟨7,-2⟩:R)∈span {(⟨7,2⟩:R)} := E ▸ subset_span (by simp)
    rw [Q,RingHom.mem_ker] at V; exact (by decide +kernel : ev 41 17 _ ⟨7,-2⟩≠0) V

end MetaMathlibExt
