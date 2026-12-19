/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiTwoSquareCount
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality

/-! # The first prime of the form two to n minus seven has a unique square pair -/

namespace MetaMathlibExt
open Finset SumSquares
private abbrev P : ℕ := 549755813881
private def rows : Fin 8 → ℤ × ℤ := ![
  (64045,738684),(64045,-738684),(-64045,738684),(-64045,-738684),
  (738684,64045),(738684,-64045),(-738684,64045),(-738684,-64045)]
private lemma pr : Nat.Prime P := by
  change Nat.Prime 549755813881
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2,3,5,7,13,19,37,73,109] }])
    [(by norm_num : Nat.Prime 13),(by norm_num : Nat.Prime 19),(by norm_num : Nat.Prime 37),
     (by norm_num : Nat.Prime 73),(by norm_num : Nat.Prime 109)]
private lemma before (n : ℕ) (lt : n < 39) : ¬Nat.Prime (2^n-7) := by
  by_cases h : n<4
  · interval_cases n <;> decide
  · have C : ∀ j : Fin 39, 4≤j.val → ∃ d : Fin 2700, 2≤d.val ∧ d.val<2^j.val-7 ∧
        d.val ∣ 2^j.val-7 := by decide +kernel
    obtain ⟨d,a,b,c⟩ := C ⟨n,lt⟩ (show 4≤n by omega); exact Nat.not_prime_of_dvd_of_lt c a b
private lemma divisors : P.divisors={1,P} := pr.divisors
private lemma pairs (a b : ℕ) (ord : a ≤ b) :
    a^2+b^2=P ↔ (a,b)=(64045,738684) := by
  constructor
  · intro H
    let T := {v : ℤ × ℤ // v.1^2+v.2^2=(P:ℤ)}
    let f (i : Fin 8) : T := ⟨rows i,(show ∀ i : Fin 8, (rows i).1^2+(rows i).2^2=(P:ℤ)
      by decide +kernel) i⟩
    have h := representationNumber_two_jacobi_count P (by decide); rw [divisors] at h
    have cnt : Fintype.card T=8 := by
      have J : (4 * ∑ d ∈ {1,P}, ZMod.χ₄ (d:ℕ) : ℤ)=8 := by decide +kernel
      rw [J,representationNumber_two_eq] at h; exact_mod_cast h
    have I : Function.Injective f := fun i j h ↦
      (show Function.Injective rows by decide +kernel) (congrArg Subtype.val h)
    have S := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨I,by simpa using cnt.symm⟩).2
    obtain ⟨i,E⟩ := S ⟨(a,b),by
      change (a:ℤ)^2+(b:ℤ)^2=(P:ℕ); exact_mod_cast H⟩; have V := congrArg Subtype.val E
    change rows i=((a:ℤ),(b:ℤ)) at V
    have K : ∀ i : Fin 8, 0≤(rows i).1 → (rows i).1≤(rows i).2 →
        rows i=(64045,738684) :=
      by decide +kernel
    have B := K i (by rw [V]; exact Nat.cast_nonneg _)
      (by rw [V]; change (a:ℤ)≤(b:ℤ); exact_mod_cast ord)
    rw [V] at B; simp only [Prod.mk.injEq] at B ⊢; exact_mod_cast B
  · rintro e; obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; decide

/-- **The first prime of the form two to n minus seven has a unique square pair.**
With subtraction truncated at zero, $2^n-7$ is not prime for any natural number $0\le n<39$.
The number $p=2^{39}-7=549755813881$ is prime. For nonnegative integers $a\le b$, $a^2+b^2=p$
if and only if $(a,b)=(64045,738684)$, and these two coordinates are coprime.

Source: K. Conrad, [*Patterns in primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/prime-patterns-1.pdf),
§4, p. 9. Conrad reports Kulikowski’s primality verification by primitive representations;
the coordinates, lower-exponent screen and independent base-eleven certificate are derived here. -/
public theorem kulikowski_prime_two_to_the_thirty_ninth_minus_seven_as_two_squares :
    let p : ℕ := 2^39-7
    p=549755813881 ∧ p.Prime ∧ (∀ n : ℕ, n<39 → ¬Nat.Prime (2^n-7)) ∧
    Nat.Coprime 64045 738684 ∧ ∀ a b : ℕ, a≤b →
      (a^2+b^2=p ↔ (a,b)=(64045,738684)) :=
  ⟨by decide,pr,before,by decide,fun a b h ↦ pairs a b h⟩

end MetaMathlibExt
